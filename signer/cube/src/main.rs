#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use oxivault_signer_cube::{self as board, Buttons, Display, Reset, card::Card};
use oxivault_signer_files::{CardError, Fed, Volume, WriteError};

const WHITE: u16 = 0xffff;
const BLACK: u16 = 0;
const RED: u16 = 0xf800;
const GREEN: u16 = 0x07e0;
const BLUE: u16 = 0x001f;
const NAME: &[u8] = b"trial.txt";
const CONTENT: &[u8] = b"Sipeed Maix Cube card trial\r\n";
const PAGE_COUNT: u8 = 7;
const ENTER: u32 = 1;
const NEXT: u32 = 2;
const PREV: u32 = 4;

board::start!(main);

fn main() -> ! {
    let cause = board::start();
    let mut lcd = Display::open().unwrap_or_else(|| board::hang());
    let mut buttons = Buttons::open();
    let mut page = 0;
    let mut tested = 0;
    let mut confirm = false;
    let mut message: &[u8] = b"";
    draw(&mut lcd, cause, page, tested, confirm, message);
    loop {
        let pressed = buttons.pressed();
        if pressed.count_ones() == 1 {
            if page == 2 && tested != 7 {
                tested |= pressed;
            } else {
                match pressed {
                    NEXT | PREV => {
                        page = if pressed == NEXT {
                            (page + 1) % PAGE_COUNT
                        } else {
                            (page + PAGE_COUNT - 1) % PAGE_COUNT
                        };
                        tested = 0;
                        confirm = false;
                        message = b"";
                    }
                    ENTER if page == 3 && confirm => {
                        message = write_card();
                        confirm = false;
                    }
                    ENTER if page == 3 => {
                        confirm = true;
                        message = b"";
                    }
                    ENTER if page == 5 && confirm => board::hang(),
                    ENTER if page == 6 && confirm => board::crash(),
                    ENTER if page == 5 || page == 6 => {
                        confirm = true;
                    }
                    _ => (),
                }
            }
            draw(&mut lcd, cause, page, tested, confirm, message);
        }
        board::feed();
        board::wait(4);
    }
}

fn draw(lcd: &mut Display, cause: Reset, page: u8, tested: u32, confirm: bool, message: &[u8]) {
    if paint(lcd, cause, page, tested, confirm, message).is_none() {
        board::hang();
    }
}

fn paint(
    lcd: &mut Display,
    cause: Reset,
    page: u8,
    tested: u32,
    confirm: bool,
    message: &[u8],
) -> Option<()> {
    lcd.clear(BLACK)?;
    match page {
        0 => {
            say(lcd, 22, b"MAIX CUBE TRIAL")?;
            say(lcd, 65, b"K210 / ST7789 LCD")?;
            say(
                lcd,
                106,
                match cause {
                    Reset::Power => b"Power-on start",
                    Reset::Watchdog => b"Watchdog restarted",
                    Reset::Crash => b"Crash restarted",
                },
            )?;
            say(lcd, 149, b"Test device only")?;
        }
        1 => {
            say(lcd, 25, b"Colors and edges")?;
            lcd.fill(0, 0, 240, 2, WHITE)?;
            lcd.fill(0, 238, 240, 2, WHITE)?;
            lcd.fill(0, 0, 2, 240, WHITE)?;
            lcd.fill(238, 0, 2, 240, WHITE)?;
            lcd.fill(15, 73, 64, 60, RED)?;
            lcd.fill(88, 73, 64, 60, GREEN)?;
            lcd.fill(161, 73, 64, 60, BLUE)?;
            lcd.fill(15, 149, 48, 22, WHITE)?;
        }
        2 => {
            say(lcd, 22, b"Press every button")?;
            for (index, label) in [b"Enter".as_slice(), b"Next", b"Previous"]
                .into_iter()
                .enumerate()
            {
                lcd.text(
                    12,
                    65 + index as u16 * 40,
                    label,
                    if tested & (1 << index) == 0 {
                        WHITE
                    } else {
                        GREEN
                    },
                    BLACK,
                )?;
            }
        }
        3 => {
            say(lcd, 22, b"MicroSD card")?;
            if confirm {
                say(lcd, 73, b"Save trial.txt?")?;
                say(lcd, 137, b"Enter saves. Next skips.")?;
            } else if !message.is_empty() {
                say(lcd, 73, message)?;
            } else {
                list_card(lcd)?;
            }
        }
        4 => {
            say(lcd, 22, b"AXP173 power chip")?;
            if let Some((status, voltage)) = board::power_status() {
                say(
                    lcd,
                    65,
                    if status & 0x20 != 0 {
                        b"USB power detected"
                    } else {
                        b"USB power absent"
                    },
                )?;
                let mut text = *b"Battery: 0000 mV";
                let mut remaining = voltage;
                for digit in text[9..13].iter_mut().rev() {
                    *digit = b'0' + (remaining % 10) as u8;
                    remaining /= 10;
                }
                say(lcd, 105, &text)?;
            } else {
                say(lcd, 65, b"Power chip silent")?;
            }
        }
        5 => {
            say(lcd, 22, b"Watchdog and restart")?;
            say(
                lcd,
                65,
                if confirm {
                    b"Enter to stop feeding"
                } else {
                    b"Enter to prepare"
                },
            )?;
        }
        6 => {
            say(lcd, 22, b"Crash and restart")?;
            say(
                lcd,
                65,
                if confirm {
                    b"Enter to trigger crash"
                } else {
                    b"Enter to prepare"
                },
            )?;
        }
        _ => unreachable!(),
    }
    say(lcd, 209, b"Previous          Next")
}

fn say(lcd: &mut Display, y: u16, text: &[u8]) -> Option<()> {
    lcd.text(12, y, text, WHITE, BLACK)
}

fn list_card(lcd: &mut Display) -> Option<()> {
    let result = (|| {
        let mut card = Fed(Card::open()?, board::feed);
        let volume = Volume::open(&mut card)?;
        let mut count = 0;
        let mut displayed = Some(());
        volume.each(&mut card, |entry| {
            let mut name = [0; 24];
            let len = entry
                .name()
                .zip(&mut name)
                .map(|(byte, dst)| *dst = byte)
                .count();
            displayed = say(lcd, 55 + count * 24, &name[..len]);
            count += 1;
            count == 5 || displayed.is_none()
        })?;
        Ok((count, displayed))
    })();
    match result {
        Ok((0, _)) => say(lcd, 65, b"No files"),
        Ok((_, drawn)) => drawn,
        Err(error) => say(lcd, 65, card_error(error)),
    }
}

fn write_card() -> &'static [u8] {
    let result = (|| {
        let mut card = Fed(Card::open()?, board::feed);
        let volume = Volume::open(&mut card)?;
        volume.create(&mut card, NAME, CONTENT)
    })();
    match result {
        Ok(()) => b"trial.txt saved",
        Err(WriteError::Exists) => b"trial.txt exists",
        Err(WriteError::TableTooLarge) => b"Use up to 256 GB",
        Err(WriteError::Card(error)) => card_error(error),
        Err(_) => b"Could not save trial.txt",
    }
}

fn card_error(error: CardError) -> &'static [u8] {
    match error {
        CardError::Missing => b"No card",
        CardError::Format => b"Unrecognized card format",
        CardError::Locked => b"Card is locked",
        _ => b"Card did not answer",
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    board::crash()
}
