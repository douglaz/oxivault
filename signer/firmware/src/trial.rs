//! The normal part of the trial image: a page for each piece of hardware that the updater needs, so that
//! somebody with a real device can look whether it does what this firmware takes for granted.

use crate::normal::{update, Normal};
use core::convert::Infallible;
use oxivault_signer_files::{CardError, WriteError};
use oxivault_signer_q as q;
use oxivault_signer_screen::{
    decimal, Choice, Color, End, Event, Frame, Line, Off, Panel, Press, Screen, Ui,
};
use q::{HEIGHT, WIDTH};

type Pages<'a, 'b> = Ui<'a, Normal<'b>>;

pub fn run(normal: &mut Normal<'_>, frame: &mut Frame) -> End {
    let mut ui = Ui {
        device: normal,
        frame,
    };
    let Err(Off) = menu(&mut ui);
    End::Off
}

fn menu(ui: &mut Pages<'_, '_>) -> Result<Infallible, Off> {
    loop {
        let rows: &[&[u8]] = &[
            b"Update",
            b"Test display and keys",
            b"Test the card",
            #[cfg(not(feature = "mk4"))]
            b"Test the scanner",
            b"Test a reset",
            b"Switch off",
        ];
        match ui.choose(b"oxivault trial", rows)? {
            Choice::Row(0) => update(),
            Choice::Row(1) => {
                display(ui)?;
                keys(ui)?;
            }
            Choice::Row(2) => card(ui)?,
            #[cfg(not(feature = "mk4"))]
            Choice::Row(3) => scanner(ui)?,
            Choice::Row(row) if row == rows.len() - 2 => reset(ui)?,
            Choice::Row(_) => {
                #[cfg(feature = "mk4")]
                page(
                    ui,
                    b"Switching off",
                    [b"Unplug the USB cable", b"to switch off.", b""],
                )?;
                return Err(Off);
            }
            Choice::Cancel => {}
        }
    }
}

/// All colors, and a line around the outermost points.
#[cfg(not(feature = "mk4"))]
#[inline(never)]
fn display(ui: &mut Pages<'_, '_>) -> Result<(), Off> {
    let colors = [
        (Color::White, b"White".as_slice()),
        (Color::Gray, b"Gray"),
        (Color::Amber, b"Amber"),
        (Color::Black, b"Black"),
    ];
    ui.frame.fill(0, 0, WIDTH, HEIGHT, Color::White);
    ui.frame.fill(1, 1, WIDTH - 2, HEIGHT - 2, Color::Black);
    let high = (HEIGHT - 4) / colors.len();
    for (i, (color, name)) in colors.into_iter().enumerate() {
        let y = 2 + i * high;
        ui.frame.fill(2, y, WIDTH - 4, high, color);
        let ink = if color == Color::Black {
            Color::White
        } else {
            Color::Black
        };
        let font = &oxivault_signer_screen::BODY;
        ui.frame.write(16, y + 8, font, name, ink);
    }
    ui.device.show(ui.frame);
    ui.key()?;
    Ok(())
}

/// Shows both pixel states and the four display edges.
#[cfg(feature = "mk4")]
fn display(ui: &mut Pages<'_, '_>) -> Result<(), Off> {
    ui.frame.fill(0, 0, WIDTH, HEIGHT, Color::White);
    ui.frame.fill(1, 1, WIDTH - 2, HEIGHT - 2, Color::Black);
    ui.frame
        .fill(WIDTH / 2, 2, WIDTH / 2 - 2, HEIGHT - 4, Color::White);
    ui.device.show(ui.frame);
    ui.key()?;
    Ok(())
}

/// Every key makes a mark at its place. The way out is Cancel, twice in a row.
#[inline(never)]
fn keys(ui: &mut Pages<'_, '_>) -> Result<(), Off> {
    let mut seen = 0u64;
    let mut cancelled = false;
    loop {
        let rows: [Line<10>; 6] = core::array::from_fn(|r| {
            let mut row = Line::new();
            if r < q::Keys::ROWS {
                for c in 0..q::Keys::COLUMNS {
                    let place = q::Keys::COLUMNS * r + c;
                    row.push(if seen >> place & 1 == 1 { b'#' } else { b'.' });
                }
            }
            row
        });
        ui.show(&Screen {
            title: b"Press every key",
            rows: core::array::from_fn(|r| rows[r].as_bytes()),
            left: b"Cancel twice: back",
            ..Screen::default()
        });
        let before = seen;
        while seen == before {
            let event = ui.device.wait()?;
            seen |= ui.device.keyboard.held();
            if let Event::Key(press) = event {
                if press == Press::Cancel && cancelled {
                    return Ok(());
                }
                cancelled = press == Press::Cancel;
            }
        }
    }
}

/// Reads the first blocks of the card, and says how many it has and whether they are there twice alike.
#[inline(never)]
fn card(ui: &mut Pages<'_, '_>) -> Result<(), Off> {
    let card = &mut ui.device.machine.card;
    let mut try_it = || -> Result<(), q::CardError> {
        card.start()?;
        let (mut one, mut two) = ([0; q::BLOCK], [0; q::BLOCK]);
        for number in 0..64 {
            card.read(number, &mut one)?;
            card.read(number, &mut two)?;
            if one != two {
                return Err(q::CardError::Broken);
            }
        }
        Ok(())
    };
    let result = try_it();
    let megabytes = decimal(card.blocks() / 2048);
    let mut size = Line::<22>::new();
    for &letter in megabytes.as_bytes().iter().chain(b" MB") {
        size.push(letter);
    }
    let (text, size): (&[u8], &[u8]) = match result {
        Ok(()) => (b"The card works.", size.as_bytes()),
        Err(q::CardError::Missing) if cfg!(feature = "mk4") => (b"No card in the slot.", b""),
        Err(q::CardError::Missing) => (b"The upper slot: none.", b""),
        Err(q::CardError::Strange) => (b"It does not answer.", b""),
        Err(q::CardError::Locked) => (b"It is locked.", b""),
        Err(q::CardError::Broken) => (b"It cannot be read.", b""),
    };
    page(ui, b"The card", [text, size, b""])?;
    if result.is_err() {
        return Ok(());
    }
    if let Choice::Row(0) = ui.choose(b"Write a file?", &[b"Yes", b"No"])? {
        let text = write(ui.device);
        page(ui, b"The card", [FILE, text, b""])?;
    }
    Ok(())
}

const FILE: &[u8] = b"oxivault-trial.txt";

/// Writes a new file of several blocks, which is read back.
#[inline(never)]
fn write(normal: &mut Normal<'_>) -> &'static [u8] {
    let (mut slot, volume) = match normal.open() {
        Ok(open) => open,
        Err(CardError::Format) => return b"No FAT on the card.",
        Err(_) => return b"It cannot be read.",
    };
    if slot.card.read_only() {
        return b"Write-protected card.";
    }
    let text = b"This file was written by the trial image of oxivault.\r\n";
    let text: [u8; 55 * 40] = core::array::from_fn(|i| text[i % 55]);
    match volume.create(&mut slot, FILE, &text) {
        Ok(()) => b"was written.",
        Err(WriteError::Exists) => b"is there already.",
        Err(WriteError::Full) => b"has no room.",
        Err(WriteError::Unsupported) => b"No way to write here.",
        Err(WriteError::TableTooLarge) => b"FAT32 table too large",
        Err(WriteError::Different) => b"came back different.",
        Err(WriteError::Card(_)) => b"was not written.",
    }
}

/// Shows how long each text from the scanner is, and its first letters.
#[inline(never)]
#[cfg(not(feature = "mk4"))]
fn scanner(ui: &mut Pages<'_, '_>) -> Result<(), Off> {
    let normal = &mut *ui.device;
    if !normal.machine.scanner.read(|| normal.food.earned(1)) {
        return page(ui, b"The scanner", [b"It does not answer.", b"", b""]);
    }
    let mut count = 0;
    let mut first = Line::<21>::new();
    let mut size = Line::<21>::new();
    loop {
        ui.show(&Screen {
            title: b"Hold it to a QR code",
            rows: [
                first.as_bytes(),
                size.as_bytes(),
                b"",
                b"Codes read:",
                decimal(count).as_bytes(),
                b"",
            ],
            left: b"Cancel: stop",
            ..Screen::default()
        });
        (first, size) = loop {
            match ui.device.wait() {
                Ok(Event::Scanned) => {
                    let text = ui.device.machine.scanner.text();
                    let mut first = Line::new();
                    for &letter in text.iter().take(21) {
                        first.push(letter);
                    }
                    let size = Line::of(&[decimal(text.len() as u32).as_bytes(), b" letters"]);
                    count += 1;
                    break (first, size.unwrap_or_default());
                }
                Ok(Event::Unreadable) => {
                    break (
                        Line::of(&[b"Not readable"]).unwrap_or_default(),
                        Line::new(),
                    )
                }
                Ok(Event::Key(Press::Cancel)) => {
                    ui.device.machine.scanner.stop(|| ());
                    return Ok(());
                }
                Ok(_) => {}
                Err(off) => {
                    ui.device.machine.scanner.stop(|| ());
                    return Err(off);
                }
            }
        };
    }
}

fn reset(ui: &mut Pages<'_, '_>) -> Result<(), Off> {
    let last: &[u8] = match q::cause() {
        q::Cause::Watchdog => b"Last: by the watchdog",
        q::Cause::Program => b"Last: by the program",
        q::Cause::Other => b"Last: by the power",
    };
    page(ui, b"Test a reset", [last, b"", b"Try both on next page"])?;
    match ui.choose(b"Which reset?", &[b"By the program", b"By the watchdog"])? {
        Choice::Row(0) => {
            // It comes back here.
            q::set_mark(q::Mark::None);
            q::reset()
        }
        Choice::Row(_) => {
            // A normal part that hangs: it comes back in the updater.
            loop {
                core::hint::spin_loop();
            }
        }
        Choice::Cancel => Ok(()),
    }
}

fn page(ui: &mut Pages<'_, '_>, title: &[u8], text: [&[u8]; 3]) -> Result<(), Off> {
    let [a, b, c] = text;
    ui.show(&Screen {
        title,
        rows: [a, b, c, b"", b"", b""],
        right: b"Any key: go on",
        ..Screen::default()
    });
    ui.key()?;
    Ok(())
}

impl Normal<'_> {
    /// If a computer says anything, the updater shall answer it. This part cannot install.
    pub fn listen(&mut self) {
        let mut report = [0; q::REPORT];
        if self.machine.usb.poll(&mut report) {
            // The answer has the same letter, and says that this is not the updater.
            report[1..].fill(0);
            self.machine.usb.send(&report);
            self.machine.usb.finish();
            update()
        }
    }
}
