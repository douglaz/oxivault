//! The computer's side of the trial image's USB road: it sends an image and a PIN, and has the image
//! installed. The letters are explained in `updater/src/usb.rs`.

use zeroize::Zeroizing;

pub const REPORT: usize = 64;
type Report = [u8; REPORT];
/// The bytes of a file that fit in a report.
const PIECE: usize = REPORT - 2;

/// The wire to the device.
pub trait Plug {
    fn send(&mut self, report: &Report) -> Result<(), String>;
    /// Waits for the next report, but not for ever.
    fn receive(&mut self) -> Result<Report, String>;
    /// Waits until the device is there again after it has started anew.
    fn again(&mut self) -> Result<(), String>;
}

/// The user, who decides.
pub trait User {
    fn agrees(&mut self, question: &str) -> bool;
    /// Both parts of the PIN, each with 2 to 6 digits.
    fn pin(&mut self) -> Option<[Vec<u8>; 2]>;
}

/// Goes all the way. `Ok` says that the device has been asked to install, and has not refused.
pub fn send(plug: &mut impl Plug, user: &mut impl User, file: &[u8]) -> Result<(), String> {
    let mut hello = ask(plug, b'H', &[])?;
    if hello[0] == 0 {
        // This was the normal part. It starts the device again, in the updater.
        plug.again()?;
        hello = ask(plug, b'H', &[])?;
    }
    if hello[0] != 1 {
        return Err("the device is not in its updater".into());
    }
    if hello[2] != 0 {
        return Err("the device has no PIN yet, and installs nothing without one".into());
    }
    let size = u32::try_from(file.len()).map_err(|_| "the file is too large")?;
    ask(plug, b'O', &size.to_le_bytes())?;
    for piece in file.chunks(PIECE) {
        let mut report = [0; REPORT];
        report[0] = b'D';
        report[1] = piece.len() as u8;
        report[2..2 + piece.len()].copy_from_slice(piece);
        plug.send(&report)?;
    }
    let image = ask(plug, b'E', &[])?;
    if !user.agrees(&describe(&image)) {
        return Err("stopped".into());
    }
    let mut left = ask(plug, b'A', &[])?[0];
    loop {
        if u32::from(left) < oxivault_signer_core::FEW {
            return Err("Few PIN attempts left. Use the pages on the device.".into());
        }
        let [first, second] = user.pin().ok_or_else(|| stopped(plug))?.map(Zeroizing::new);
        if [&first, &second].iter().any(|part| part.len() > 6) {
            return Err("each part of the PIN has 2 to 6 digits".into());
        }
        let mut both = Zeroizing::new([0; 14]);
        both[0] = first.len() as u8;
        both[1..1 + first.len()].copy_from_slice(&first);
        both[7] = second.len() as u8;
        both[8..8 + second.len()].copy_from_slice(&second);
        let answer = ask(plug, b'P', &both[..])?;
        left = answer[1];
        if answer[0] == 1 {
            break;
        }
    }
    if !user.agrees("Install it now? Do not unplug the device before it has started again.") {
        return Err(stopped(plug));
    }
    let mut report = Zeroizing::new([0; REPORT]);
    report[0] = b'I';
    plug.send(&report)?;
    // Silence is good: the boot program is at work.
    match plug.receive() {
        Err(_) => Ok(()),
        Ok(answer) if answer[0] == b'I' => Err(refusal(&answer)),
        Ok(_) => Err("the device answers something else".into()),
    }
}

fn stopped(plug: &mut impl Plug) -> String {
    // Older trial images answer with an error. The user has stopped either way.
    let _ = ask(plug, b'C', &[]);
    "stopped".into()
}

fn describe(image: &[u8]) -> String {
    let version = image[2..10].split(|&b| b == 0).next().unwrap_or(&[]);
    let date: Vec<String> = image[10..13].iter().map(|b| format!("{b:02x}")).collect();
    format!(
        "This is {} firmware, version {}, made 20{}.{} Do you want it?",
        if image[0] == 1 {
            "the official"
        } else {
            "a developer's"
        },
        version.escape_ascii(),
        date.join("-"),
        if image[1] == 1 {
            " After it, no older one can ever be installed again."
        } else {
            ""
        },
    )
}

fn ask(plug: &mut impl Plug, letter: u8, with: &[u8]) -> Result<[u8; PIECE], String> {
    let mut report = Zeroizing::new([0; REPORT]);
    report[0] = letter;
    report[1..1 + with.len()].copy_from_slice(with);
    plug.send(&report)?;
    let answer = plug.receive()?;
    if answer[0] != letter {
        return Err("the device answers something else".into());
    }
    if answer[1] != 0 {
        return Err(refusal(&answer));
    }
    Ok(answer[2..].try_into().expect("the rest of a report"))
}

fn refusal(answer: &Report) -> String {
    let [_, kind, a, b, c, d, ..] = *answer;
    if kind == 2 {
        return format!(
            "the boot program refuses: {}",
            i32::from_le_bytes([a, b, c, d])
        );
    }
    let text = answer[2..].split(|&b| b == 0).next().unwrap_or(&[]);
    text.escape_ascii().to_string()
}
