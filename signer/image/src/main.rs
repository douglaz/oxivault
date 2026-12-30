mod plug;

use oxivault_signer_core::Model;
use oxivault_signer_image::send::{send, User};
use oxivault_signer_image::{check_for, image, program, wrap, Header};
use rustix::termios::{
    isatty, tcgetattr, tcsetattr, LocalModes, OptionalActions, SpecialCodeIndex, Termios,
};
use signal_hook::consts::signal::{SIGHUP, SIGINT, SIGQUIT, SIGTERM};
use signal_hook::iterator::Signals;
use signal_hook::low_level::emulate_default_handler;
use std::fs::File;
use std::io::{self, Read};
use std::os::fd::AsFd;
use std::process::exit;
use zeroize::Zeroizing;

const USAGE: &str = "usage: image [--mk4] make PROGRAM FILE.dfu VERSION YYYYMMDDHHMMSS | image [--mk4] check FILE.dfu | image [--mk4] send /dev/hidrawN FILE.dfu";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<_> = args.iter().map(String::as_str).collect();
    let (model, args) = match args.as_slice() {
        ["--mk4", rest @ ..] => (Model::Mk4, rest),
        args => (Model::Q, args),
    };
    match *args {
        ["make", from, to, version, date] => {
            let mut header = Header::new(letters(version), digits(date));
            header.devices = model.hardware_bit();
            let image = image(&program(&read(from)), &header);
            std::fs::write(to, wrap(&image)).unwrap_or_else(|e| stop(&format!("{to}: {e}")));
            tell(to, model);
        }
        ["check", file] => tell(file, model),
        ["send", device, file] => {
            tell(file, model);
            let mut plug = plug::Plug::open(device).unwrap_or_else(|e| stop(&e));
            let mut person = Person::open().unwrap_or_else(|e| stop(&e.to_string()));
            match send(&mut plug, &mut person, &read(file)) {
                Ok(()) => println!("The device installs it now, and starts again on its own."),
                Err(e) => stop(&e),
            }
        }
        _ => stop(USAGE),
    }
}

struct Person(File);

impl Person {
    fn open() -> io::Result<Self> {
        let input = File::from(io::stdin().as_fd().try_clone_to_owned()?);
        if isatty(&input) {
            let terminal = input.try_clone()?;
            let before = tcgetattr(&terminal)?;
            let mut signals = Signals::new([SIGHUP, SIGINT, SIGQUIT, SIGTERM])?;
            std::thread::spawn(move || {
                for signal in signals.forever() {
                    let _ = tcsetattr(&terminal, OptionalActions::Now, &before);
                    let _ = emulate_default_handler(signal);
                }
            });
        }
        Ok(Self(input))
    }

    /// Read directly into memory owned by the caller, without buffering later input.
    fn line<'a>(&mut self, room: &'a mut [u8]) -> Option<&'a str> {
        for n in 0..room.len() {
            if self.0.read(&mut room[n..n + 1]).ok()? == 0 || room[n] == b'\n' {
                return std::str::from_utf8(&room[..n]).ok().map(str::trim);
            }
        }
        None
    }
}

impl User for Person {
    fn agrees(&mut self, question: &str) -> bool {
        println!("{question} (yes or no)");
        let mut line = Zeroizing::new([0; 64]);
        self.line(&mut line[..]) == Some("yes")
    }

    fn pin(&mut self) -> Option<[Vec<u8>; 2]> {
        let hidden = isatty(&self.0)
            .then(|| NoEcho::new(&self.0))
            .transpose()
            .ok()?;
        println!("The PIN, for example 12-3456:");
        let mut line = Zeroizing::new([0; 64]);
        let pin = self.line(&mut line[..]);
        if hidden.is_some() {
            println!();
        }
        let (first, second) = pin?.split_once('-')?;
        Some([first.into(), second.into()])
    }
}

struct NoEcho {
    terminal: File,
    before: Termios,
}

impl NoEcho {
    fn new(terminal: &File) -> io::Result<Self> {
        let terminal = terminal.try_clone()?;
        let before = tcgetattr(&terminal)?;
        let mut silent = before.clone();
        silent.local_modes.remove(LocalModes::ECHO);
        silent.special_codes[SpecialCodeIndex::VSUSP] = 0;
        tcsetattr(&terminal, OptionalActions::Now, &silent)?;
        Ok(Self { terminal, before })
    }
}

impl Drop for NoEcho {
    fn drop(&mut self) {
        let _ = tcsetattr(&self.terminal, OptionalActions::Now, &self.before);
    }
}

#[cfg(test)]
#[test]
fn compatibility_is_checked_for_the_installing_device() {
    use oxivault_signer_core::{Problem, HEADER_AT, HEADER_SIZE};

    let program = vec![0; HEADER_AT + HEADER_SIZE];
    let mut header = Header::new(*b"trial\0\0\0", [0; 8]);
    for (devices, q, mk4) in [
        (0x10, true, false),
        (0x08, false, true),
        (0x28, false, true),
        (0x20, false, false),
        (0, false, false),
    ] {
        header.devices = devices;
        let file = wrap(&image(&program, &header));
        for (model, allowed) in [(Model::Q, q), (Model::Mk4, mk4)] {
            let checked = check_for(&file, model);
            if allowed {
                assert!(checked.is_ok());
            } else {
                assert!(matches!(checked, Err(Problem::OtherDevice)));
            }
        }
    }
}

#[cfg(test)]
#[test]
fn terminal_echo_is_hidden_and_restored() {
    use rustix::pty::{grantpt, ioctl_tiocgptpeer, openpt, unlockpt, OpenptFlags};

    let flags = OpenptFlags::RDWR | OpenptFlags::NOCTTY;
    let master = openpt(flags).unwrap();
    grantpt(&master).unwrap();
    unlockpt(&master).unwrap();
    let terminal = File::from(ioctl_tiocgptpeer(&master, flags).unwrap());
    let shows = || {
        tcgetattr(&terminal)
            .unwrap()
            .local_modes
            .contains(LocalModes::ECHO)
    };
    assert!(shows());
    let hidden = NoEcho::new(&terminal).unwrap();
    assert!(!shows());
    drop(hidden);
    assert!(shows());
}

fn read(file: &str) -> Vec<u8> {
    std::fs::read(file).unwrap_or_else(|e| stop(&format!("{file}: {e}")))
}

fn tell(file: &str, model: Model) {
    match check_for(&read(file), model) {
        Ok((image, _)) => println!(
            "{file}: version {}, {}, {} bytes, key {}",
            String::from_utf8_lossy(&image.version).trim_end_matches('\0'),
            image
                .date
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>(),
            image.length,
            image.key,
        ),
        Err(problem) => stop(&format!(
            "{file}: the updater refuses it, problem {}",
            problem as u8
        )),
    }
}

fn letters(version: &str) -> [u8; 8] {
    let mut bytes = [0; 8];
    if version.is_empty() || version.len() > 7 || !version.is_ascii() {
        stop("a version has 1 to 7 letters");
    }
    bytes[..version.len()].copy_from_slice(version.as_bytes());
    bytes
}

fn digits(date: &str) -> [u8; 8] {
    if date.len() != 14 || !date.bytes().all(|b| b.is_ascii_digit()) {
        stop("a date has 14 digits");
    }
    std::array::from_fn(|i| {
        let two = date.get(2 * i + 2..2 * i + 4).unwrap_or("00");
        u8::from_str_radix(two, 16).expect("digits")
    })
}

fn stop(why: &str) -> ! {
    eprintln!("{why}");
    exit(1)
}
