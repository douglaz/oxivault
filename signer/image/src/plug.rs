//! The Linux HID connection. Reopening uses the USB port and interface from sysfs.

use oxivault_signer_image::send::{self, REPORT};
use rustix::event::{poll, PollFd, PollFlags, Timespec};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use zeroize::Zeroizing;

/// Checking an image and trying a PIN each take several seconds.
const ANSWER_TIME: Timespec = Timespec {
    tv_sec: 60,
    tv_nsec: 0,
};
/// Leave time for the boot program's developer warning and for Linux to create the device node.
const RESTART_TIME: Duration = Duration::from_secs(150);

#[derive(PartialEq, Eq)]
struct UsbIdentity {
    port: PathBuf,
    vendor: String,
    product: String,
    interface: String,
    serial: Option<String>,
}

struct Device {
    identity: UsbIdentity,
    hid: PathBuf,
}

impl Device {
    fn at(class: &Path, node: &Path) -> io::Result<Self> {
        let hid = fs::canonicalize(class.join(node).join("device"))?;
        let missing = io::Error::new(io::ErrorKind::NotFound, "no USB interface");
        let interface = hid.parent().ok_or(missing)?;
        let port = interface.parent().ok_or(io::ErrorKind::NotFound)?;
        let identity = UsbIdentity {
            port: port.to_owned(),
            vendor: fs::read_to_string(port.join("idVendor"))?,
            product: fs::read_to_string(port.join("idProduct"))?,
            interface: fs::read_to_string(interface.join("bInterfaceNumber"))?,
            serial: fs::read_to_string(port.join("serial")).ok(),
        };
        Ok(Self { identity, hid })
    }
}

pub struct Plug {
    class: PathBuf,
    dev: PathBuf,
    current: Device,
    file: Option<File>,
}

impl Plug {
    pub fn open(path: &str) -> Result<Self, String> {
        Self::open_at(
            Path::new(path),
            Path::new("/sys/class/hidraw"),
            Path::new("/dev"),
        )
        .map_err(|e| format!("{path}: {e}"))
    }

    fn open_at(path: &Path, class: &Path, dev: &Path) -> io::Result<Self> {
        let path = fs::canonicalize(path)?;
        let node = path.file_name().ok_or(io::ErrorKind::InvalidInput)?;
        let current = Device::at(class, Path::new(node))?;
        let file = open(&path)?;
        Ok(Self {
            class: class.to_owned(),
            dev: dev.to_owned(),
            current,
            file: Some(file),
        })
    }

    fn file(&mut self) -> Result<&mut File, String> {
        self.file
            .as_mut()
            .ok_or_else(|| "the device is disconnected".into())
    }

    fn reappeared(&self) -> io::Result<Option<(Device, File)>> {
        for entry in fs::read_dir(&self.class)? {
            let name = entry?.file_name();
            let node = Path::new(&name);
            let Ok(device) = Device::at(&self.class, node) else {
                continue;
            };
            if device.hid == self.current.hid || device.identity != self.current.identity {
                continue;
            }
            if let Ok(file) = open(&self.dev.join(node)) {
                // A name can change while it is being opened.
                if Device::at(&self.class, node).is_ok_and(|now| now.hid == device.hid) {
                    return Ok(Some((device, file)));
                }
            }
        }
        Ok(None)
    }
}

fn open(path: &Path) -> io::Result<File> {
    OpenOptions::new().read(true).write(true).open(path)
}

impl send::Plug for Plug {
    fn send(&mut self, report: &[u8; REPORT]) -> Result<(), String> {
        // The first byte is the number of the kind of report. There is only one kind, without a number.
        let mut bytes = Zeroizing::new([0; REPORT + 1]);
        bytes[1..].copy_from_slice(report);
        self.file()?
            .write_all(&bytes[..])
            .map_err(|e| e.to_string())
    }

    fn receive(&mut self) -> Result<[u8; REPORT], String> {
        let file = self.file()?;
        let mut wait = [PollFd::new(&*file, PollFlags::IN)];
        poll(&mut wait, Some(&ANSWER_TIME)).map_err(|e| e.to_string())?;
        if !wait[0].revents().contains(PollFlags::IN) {
            return Err("the device does not answer".into());
        }
        let mut report = [0; REPORT];
        file.read_exact(&mut report).map_err(|e| e.to_string())?;
        Ok(report)
    }

    fn again(&mut self) -> Result<(), String> {
        // Release the sole descriptor before waiting for re-enumeration.
        drop(self.file.take());
        let end = Instant::now() + RESTART_TIME;
        while Instant::now() < end {
            if let Some((device, file)) = self.reappeared().map_err(|e| e.to_string())? {
                self.current = device;
                self.file = Some(file);
                return Ok(());
            }
            std::thread::sleep(Duration::from_millis(100));
        }
        Err("the device has not started again".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use send::Plug as _;
    use std::fs;
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::symlink;

    struct Tree(std::path::PathBuf);

    impl Drop for Tree {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn attach(root: &Path, node: &str, port: &str, generation: u8, report: u8) {
        let usb = root.join("sys/devices").join(port);
        fs::create_dir_all(&usb).unwrap();
        fs::write(usb.join("idVendor"), "1209\n").unwrap();
        fs::write(usb.join("idProduct"), "0001\n").unwrap();
        let interface = usb.join(format!("{port}:1.0"));
        let hid = interface.join(format!("0003:1209:0001.{generation:04}"));
        fs::create_dir_all(&hid).unwrap();
        fs::write(interface.join("bInterfaceNumber"), "00\n").unwrap();
        let entry = root.join("sys/class/hidraw").join(node);
        fs::create_dir_all(&entry).unwrap();
        symlink(&hid, entry.join("device")).unwrap();
        fs::write(root.join("dev").join(node), [report; REPORT]).unwrap();
    }

    #[test]
    fn reconnects_on_the_same_port_when_the_old_name_is_reused() {
        let tree = Tree(std::env::temp_dir().join(format!("image-plug-{}", std::process::id())));
        fs::create_dir(&tree.0).unwrap();
        fs::create_dir(tree.0.join("dev")).unwrap();
        attach(&tree.0, "hidraw0", "1-2", 1, 1);
        let old = tree.0.join("dev/hidraw0");
        let mut plug =
            Plug::open_at(&old, &tree.0.join("sys/class/hidraw"), &tree.0.join("dev")).unwrap();
        let fd = plug.file().unwrap().as_raw_fd();
        fs::remove_file(&old).unwrap();
        fs::remove_dir_all(tree.0.join("sys/class/hidraw/hidraw0")).unwrap();
        let root = tree.0.clone();
        let reboot = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(250));
            let current = fs::read_link(format!("/proc/self/fd/{fd}"));
            assert!(!current.is_ok_and(|path| path
                .as_os_str()
                .as_encoded_bytes()
                .starts_with(old.as_os_str().as_encoded_bytes())));
            attach(&root, "hidraw0", "1-3", 2, 2);
            attach(&root, "hidraw1", "1-2", 3, 3);
        });
        let reconnected = plug.again();
        reboot.join().unwrap();
        reconnected.unwrap();
        assert_eq!(plug.receive().unwrap(), [3; REPORT]);
    }
}
