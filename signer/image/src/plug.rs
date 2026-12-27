//! The wire to a real device, as Linux gives it: a file that takes and gives reports.
//!
//! No test covers this file, because no device was there. The journeys test everything above it.

use oxivault_signer_image::send::{self, REPORT};
use std::fs::{File, OpenOptions};
use std::io::{Read, Write};
use std::path::Path;
use std::sync::mpsc::{channel, Receiver};
use std::time::{Duration, Instant};

/// Checking an image takes the device some seconds, and a login too.
const PATIENCE: Duration = Duration::from_secs(60);

pub struct Plug {
    path: String,
    device: File,
    reports: Receiver<[u8; REPORT]>,
}

impl Plug {
    pub fn open(path: &str) -> Result<Self, String> {
        let open = || OpenOptions::new().read(true).write(true).open(path);
        let device = open().map_err(|e| format!("{path}: {e}"))?;
        let mut reader = device.try_clone().map_err(|e| e.to_string())?;
        let (sender, reports) = channel();
        // A read waits for ever, so it gets a thread of its own. It ends when the device goes away.
        std::thread::spawn(move || {
            let mut report = [0; REPORT];
            while reader.read_exact(&mut report).is_ok() && sender.send(report).is_ok() {}
        });
        Ok(Plug {
            path: path.into(),
            device,
            reports,
        })
    }
}

impl send::Plug for Plug {
    fn send(&mut self, report: &[u8; REPORT]) -> Result<(), String> {
        // The first byte is the number of the kind of report. There is only one kind, without a number.
        let mut bytes = vec![0];
        bytes.extend(report);
        self.device.write_all(&bytes).map_err(|e| e.to_string())
    }

    fn receive(&mut self) -> Result<[u8; REPORT], String> {
        self.reports
            .recv_timeout(PATIENCE)
            .map_err(|_| "the device does not answer".into())
    }

    fn again(&mut self) -> Result<(), String> {
        let end = Instant::now() + PATIENCE;
        // First it goes away, and then it comes back.
        for there in [false, true] {
            while Path::new(&self.path).exists() != there {
                if Instant::now() > end {
                    return Err("the device has not started again".into());
                }
                std::thread::sleep(Duration::from_millis(100));
            }
        }
        std::thread::sleep(Duration::from_secs(1));
        *self = Plug::open(&self.path)?;
        Ok(())
    }
}
