mod plug;

use oxivault_signer_image::send::{send, User};
use oxivault_signer_image::{check, image, program, wrap, Header};
use std::process::exit;

const USAGE: &str = "usage: image make PROGRAM FILE.dfu VERSION YYYYMMDDHHMMSS | image check FILE.dfu | image send /dev/hidrawN FILE.dfu";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["make", from, to, version, date] => {
            let header = Header::new(letters(version), digits(date));
            let image = image(&program(&read(from)), &header);
            std::fs::write(to, wrap(&image)).unwrap_or_else(|e| stop(&format!("{to}: {e}")));
            tell(to);
        }
        ["check", file] => tell(file),
        ["send", device, file] => {
            tell(file);
            let mut plug = plug::Plug::open(device).unwrap_or_else(|e| stop(&e));
            match send(&mut plug, &mut Person, &read(file)) {
                Ok(()) => println!("The device installs it now, and starts again on its own."),
                Err(e) => stop(&e),
            }
        }
        _ => stop(USAGE),
    }
}

struct Person;

impl Person {
    fn ask(question: &str) -> String {
        println!("{question}");
        let mut line = String::new();
        std::io::stdin()
            .read_line(&mut line)
            .unwrap_or_else(|e| stop(&e.to_string()));
        line.trim().to_string()
    }
}

impl User for Person {
    fn agrees(&mut self, question: &str) -> bool {
        Person::ask(&format!("{question} (yes or no)")) == "yes"
    }

    fn pin(&mut self) -> Option<[Vec<u8>; 2]> {
        let pin = Person::ask("The PIN, for example 12-3456:");
        let (first, second) = pin.split_once('-')?;
        Some([first.into(), second.into()])
    }
}

fn read(file: &str) -> Vec<u8> {
    std::fs::read(file).unwrap_or_else(|e| stop(&format!("{file}: {e}")))
}

fn tell(file: &str) {
    match check(&read(file)) {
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
