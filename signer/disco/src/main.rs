#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use oxivault_signer_disco::{
    self as board,
    card::{Card, Fed},
    display::{Display, Panel},
    scanner::{ScanError, Scanner},
    touch::{Fingers, Touch},
};
use oxivault_signer_files::{CardError, Volume, WriteError};

const WHITE: u16 = 0xFFFF;
const BLACK: u16 = 0x0843;
const BLUE: u16 = 0x22DB;
const GREEN: u16 = 0x066C;
const RED: u16 = 0xE186;
const MUTED: u16 = 0xAD78;
const FONT: &[u8] = include_bytes!("../../screen/font/body.bin");
const TEST_NAME: &[u8] = b"trial.txt";
const TEST_CONTENT: &[u8] = b"STM32F469I-DISCO card trial\r\n";

#[derive(Clone, Copy, Eq, PartialEq)]
enum Page {
    Board,
    Colors,
    Touch,
    Card,
    Confirm,
    Scan,
    Random,
    Watchdog,
    Crash,
}

board::start!(main);

fn main() -> ! {
    let Ok(mut display) = Display::start() else {
        loop {
            board::idle();
        }
    };
    let touch = Touch::start();
    let mut page = Page::Board;
    let mut was_down = false;
    let mut last = None;
    let mut touch_failed = false;
    let mut scanner: Option<Scanner> = None;
    let mut corners = 0;
    let mut scanned = [0; 80];
    let mut scan_since = 0;
    draw(&mut display, page);
    if let Ok(chip) = &touch {
        let mut label = *b"Touch chip 0000";
        hex(
            u16::from_be_bytes([chip.address, chip.id]),
            &mut label[11..],
        );
        text(&mut display, 44, 306, &label, 1, WHITE);
        display.refresh();
    }
    loop {
        board::feed_watchdog();
        let finger = touch.as_ref().ok().and_then(|chip| chip.fingers().ok());
        if finger.is_none() && !touch_failed {
            notice(&mut display, b"Touch unavailable", RED);
        }
        touch_failed = finger.is_none();
        let point = match finger {
            Some(Fingers::One(x, y)) => Some((x, y)),
            _ => None,
        };
        if page == Page::Touch && point != last {
            tracking(&mut display, point, &mut corners);
        }
        last = point;
        if page == Page::Scan
            && let Some(active) = &mut scanner
        {
            let stop = match active.poll(&mut scanned) {
                Ok(Some(length)) => {
                    let bytes = &scanned[..length];
                    notice(&mut display, b"Scan received", GREEN);
                    text(
                        &mut display,
                        44,
                        238,
                        &bytes[..bytes.len().min(44)],
                        1,
                        WHITE,
                    );
                    if bytes.len() > 44 {
                        text(&mut display, 44, 276, &bytes[44..], 1, WHITE);
                    }
                    true
                }
                Ok(None) if board::millis().wrapping_sub(scan_since) < 5000 => false,
                other => {
                    let error = other.err().unwrap_or(ScanError::Timeout);
                    notice(&mut display, scanner_message(error), RED);
                    true
                }
            };
            if stop && let Some(active) = scanner.take() {
                active.stop();
            }
        }
        if let Some((x, y)) = point
            && !was_down
            && (338..450).contains(&y)
            && ((44..380).contains(&x) || (420..756).contains(&x))
        {
            let previous = page;
            page = match (page, x >= 400) {
                (Page::Board, true) => Page::Colors,
                (Page::Colors, true) => Page::Touch,
                (Page::Touch, true) => Page::Card,
                (Page::Card, true) => Page::Confirm,
                (Page::Card, false) => Page::Scan,
                (Page::Confirm, _) => Page::Scan,
                (Page::Scan, true) => Page::Random,
                (Page::Random, true) => Page::Watchdog,
                (Page::Watchdog, true) => board::test_watchdog(),
                (Page::Watchdog, false) => Page::Crash,
                (Page::Crash, true) => board::crash_now(),
                (Page::Crash, false) => Page::Board,
                (other, _) => other,
            };
            if page != previous {
                if let Some(active) = scanner.take() {
                    active.stop();
                }
                draw(&mut display, page);
                match page {
                    Page::Touch => tracking(&mut display, None, &mut corners),
                    Page::Card => card_list(&mut display),
                    Page::Scan => {
                        if previous == Page::Confirm && x >= 400 {
                            notice(&mut display, b"Writing trial.txt", WHITE);
                            let result = write_card();
                            draw(&mut display, page);
                            notice(&mut display, result, WHITE);
                            button(&mut display, 44, b"Scan");
                        } else {
                            begin_scan(&mut display, &mut scanner);
                            scan_since = board::millis();
                        }
                    }
                    Page::Random => {
                        let message = if board::random().is_some() {
                            b"Generator passed".as_slice()
                        } else {
                            b"Generator failed"
                        };
                        notice(&mut display, message, WHITE);
                    }
                    _ => {}
                }
            } else if page == Page::Scan && x < 400 {
                begin_scan(&mut display, &mut scanner);
                scan_since = board::millis();
            }
        }
        was_down = point.is_some();
        display.refresh();
        board::delay(16);
    }
}

fn draw(display: &mut Display, page: Page) {
    display.clear(BLACK);
    let (title, body, left, right): (&[u8], &[u8], &[u8], &[u8]) = match page {
        Page::Board => (b"Discovery trial", b"STM32F469I-DISCO", b"", b"Next"),
        Page::Colors => (b"Display", b"", b"", b"Next"),
        Page::Touch => (b"Touch", b"Trace the surface and corners", b"", b"Next"),
        Page::Card => (b"Card files", b"", b"Skip write", b"Write file"),
        Page::Confirm => (
            b"Write one file?",
            b"Create trial.txt on the card?",
            b"No",
            b"Yes",
        ),
        Page::Scan => (
            b"QR scanner",
            b"Show a short printed QR code",
            b"Scan",
            b"Next",
        ),
        Page::Random => (b"Random generator", b"Checking eight words", b"", b"Next"),
        Page::Watchdog => (
            b"Watchdog reset",
            b"Reset by letting the watchdog expire",
            b"Skip",
            b"Reset",
        ),
        Page::Crash => (
            b"Crash reset",
            b"Reset by causing a processor fault",
            b"Skip",
            b"Crash",
        ),
    };
    text(display, 44, 40, title, 2, WHITE);
    text(display, 44, 126, body, 1, MUTED);
    if !left.is_empty() {
        button(display, 44, left);
    }
    button(display, 420, right);
    match page {
        Page::Board => {
            let panel = match display.panel() {
                Panel::Otm8009a => b"OTM8009A".as_slice(),
                Panel::Nt35510 => b"NT35510",
            };
            text(display, 44, 180, panel, 1, WHITE);
            let mut rev = *b"Chip revision 0000";
            hex(board::revision(), &mut rev[14..]);
            text(display, 44, 222, &rev, 1, WHITE);
            let cause = match board::reset_cause() {
                board::ResetCause::Power => b"Power on".as_slice(),
                board::ResetCause::Watchdog => b"Reset by watchdog",
                board::ResetCause::Off => b"Reset after switching off",
                board::ResetCause::Crash => b"Reset after crash",
            };
            text(display, 44, 264, cause, 1, WHITE);
        }
        Page::Colors => {
            display.rect(0, 0, 800, 4, WHITE);
            display.rect(0, 476, 800, 4, WHITE);
            display.rect(0, 0, 4, 480, WHITE);
            display.rect(796, 0, 4, 480, WHITE);
            for (i, color) in [0xF800, 0x07E0, 0x001F, WHITE].into_iter().enumerate() {
                display.rect(44 + i as u32 * 178, 138, 178, 168, color);
            }
        }
        _ => {}
    }
    display.refresh();
}

fn tracking(display: &mut Display, point: Option<(u32, u32)>, corners: &mut u8) {
    display.rect(0, 0, 800, 354, BLACK);
    display.rect(0, 448, 800, 32, BLACK);
    text(display, 44, 40, b"Touch", 2, WHITE);
    text(display, 44, 126, b"Trace the surface and corners", 1, MUTED);
    for (i, (x, y)) in [(0, 0), (772, 0), (0, 452), (772, 452)]
        .into_iter()
        .enumerate()
    {
        if let Some((px, py)) = point
            && (x..x + 28).contains(&px)
            && (y..y + 28).contains(&py)
        {
            *corners |= 1 << i;
        }
        display.rect(
            x,
            y,
            28,
            28,
            if *corners & (1 << i) != 0 {
                GREEN
            } else {
                MUTED
            },
        );
    }
    button(display, 420, b"Next");
    if let Some((x, y)) = point {
        display.rect(x.saturating_sub(5), y.saturating_sub(5), 11, 11, RED);
    }
}

fn card_list(display: &mut Display) {
    let result = (|| {
        let mut card = Fed(Card::start()?, board::feed_watchdog);
        let volume = Volume::open(&mut card)?;
        let mut index = 0;
        notice(display, b"", WHITE);
        volume.each(&mut card, |entry| {
            let mut name = [0; 42];
            let mut len = 0;
            for (byte, dst) in entry.name().zip(&mut name) {
                *dst = byte;
                len += 1;
            }
            if index < 4 {
                text(display, 44, 158 + index * 36, &name[..len], 1, WHITE);
            }
            index += 1;
            index >= 5
        })?;
        if index == 0 {
            notice(display, b"No files", WHITE);
        } else if index >= 5 {
            text(display, 44, 302, b"More files on the card", 1, MUTED);
        }
        Ok::<(), CardError>(())
    })();
    if let Err(error) = result {
        notice(display, card_message(error), RED);
    }
}

fn write_card() -> &'static [u8] {
    let result = (|| {
        let mut card = Fed(Card::start()?, board::feed_watchdog);
        let volume = Volume::open(&mut card)?;
        volume.create(&mut card, TEST_NAME, TEST_CONTENT)
    })();
    match result {
        Ok(()) => b"Card: trial.txt saved and read back",
        Err(WriteError::Exists) => b"Card: trial.txt already exists",
        Err(WriteError::TableTooLarge) => b"Card too large. Use up to 256 GB.",
        Err(WriteError::Card(error)) => card_message(error),
        Err(_) => b"Card: could not save the file",
    }
}

fn card_message(error: CardError) -> &'static [u8] {
    match error {
        CardError::Missing => b"No card",
        CardError::Format => b"Card format not recognized",
        CardError::Locked => b"Card is locked",
        CardError::Strange | CardError::Broken => b"Card did not answer correctly",
    }
}

fn begin_scan(display: &mut Display, scanner: &mut Option<Scanner>) {
    if let Some(active) = scanner.take() {
        active.stop();
    }
    draw(display, Page::Scan);
    match Scanner::start() {
        Ok(active) => {
            *scanner = Some(active);
            notice(display, b"Waiting for a code", WHITE);
        }
        Err(error) => {
            notice(display, scanner_message(error), RED);
        }
    }
}

fn scanner_message(error: ScanError) -> &'static [u8] {
    match error {
        ScanError::Missing => b"No scanner",
        ScanError::BadText => b"Scan unreadable",
        ScanError::TooLong => b"Scan too long",
        ScanError::Timeout => b"Scan timed out",
    }
}

fn button(display: &mut Display, x: u32, label: &[u8]) {
    display.rect(x, 338, 336, 112, BLUE);
    text(display, x + 24, 378, label, 1, WHITE);
}

fn notice(display: &mut Display, label: &[u8], color: u16) {
    display.rect(44, 184, 712, 150, BLACK);
    text(display, 44, 194, label, 1, color);
}

fn text(display: &mut Display, x: u32, y: u32, text: &[u8], size: u32, color: u16) {
    for (index, &byte) in text.iter().enumerate() {
        let letter = if (32..=126).contains(&byte) {
            byte
        } else {
            b'?'
        };
        let start = usize::from(letter - 32) * 64;
        for row in 0..32 {
            let bits = u16::from_be_bytes([FONT[start + row * 2], FONT[start + row * 2 + 1]]);
            for column in 0..15 {
                if bits & (0x8000 >> column) != 0 {
                    display.rect(
                        x + (index as u32 * 15 + column) * size,
                        y + row as u32 * size,
                        size,
                        size,
                        color,
                    );
                }
            }
        }
    }
}

fn hex(value: u16, bytes: &mut [u8]) {
    for (i, dst) in bytes.iter_mut().enumerate() {
        *dst = b"0123456789ABCDEF"[usize::from(value >> (12 - i * 4)) & 15];
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    board::crash_now()
}
