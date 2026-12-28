//! Reads and writes the card in the upper slot, one block at a time. After `catcard-hal`'s `sdmmc.rs` and
//! `catcard-sd`, cut down. The commands are those of the SD Physical Layer Simplified Specification,
//! chapter 4.

use crate::pins::{Pin, Pull};
use crate::reg::*;
use crate::time::Time;

pub const BLOCK: usize = 512;

/// Low for the upper slot, high for the lower one.
const SLOT: Pin = Pin(2, 13);
/// Low when a card is in the upper slot.
const DETECT: Pin = Pin(3, 3);
const CLOCK: Pin = Pin(2, 12);
const COMMAND_AND_DATA: [Pin; 5] = [Pin(3, 2), Pin(2, 8), Pin(2, 9), Pin(2, 10), Pin(2, 11)];

/// 48 MHz / (2 * 60) = 400 kHz until the card has told its address, and 12 MHz from then on.
const SLOW: u32 = 60;
const FAST: u32 = 2;
const FOUR_WIRES: u32 = 1 << 14;

/// Bits of the status register.
const BAD_ANSWER: u32 = 1 << 0;
const BAD_DATA: u32 = 1 << 1;
const NO_ANSWER: u32 = 1 << 2;
const NO_DATA: u32 = 1 << 3;
const TOO_SLOW: u32 = 1 << 4;
const TOO_LATE: u32 = 1 << 5;
const ANSWERED: u32 = 1 << 6;
const SENT: u32 = 1 << 7;
const DATA_END: u32 = 1 << 8;
const HALF_EMPTY: u32 = 1 << 14;
const EMPTY: u32 = 1 << 19;
const ALL: u32 = 0x1fe0_0fff;

/// How long to wait for the end of a command, for a block, and for a card to wake up, in microseconds.
/// The specification gives a card 100 ms for a block and 1 second to wake up.
const COMMAND_TIME: u32 = 10_000;
const BLOCK_TIME: u32 = 250_000;
const WAKE_TIME: u32 = 1_500_000;
/// How long a card may be busy with a block that it got: at most half a second (chapter 4.6.2.2).
const BUSY_TIME: u32 = 1_000_000;
const TRIES: u32 = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CardError {
    /// There is no card in the slot.
    Missing,
    /// It does not answer, or not as a memory card does.
    Strange,
    /// It wants a password.
    Locked,
    /// A block cannot be read.
    Broken,
}

#[derive(Clone, Copy)]
enum Answer {
    None = 0,
    Short = 1,
    Long = 3,
}

pub struct Card {
    time: Time,
    /// How many blocks it has, once it has been started.
    blocks: u32,
    /// A large card counts in blocks, and a small one in bytes.
    in_blocks: bool,
    /// By which the card is called.
    address: u32,
    /// The card says that nobody may write to it.
    read_only: bool,
}

/// The bits of a card's status that are errors (chapter 4.10.1).
const CARD_ERRORS: u32 = 0xfdf9_e008;

impl Card {
    pub(crate) fn new(time: Time) -> Self {
        DETECT.input(Pull::Up);
        Card {
            time,
            blocks: 0,
            in_blocks: false,
            address: 0,
            read_only: false,
        }
    }

    pub fn inserted(&self) -> bool {
        !DETECT.is_high()
    }

    /// How many blocks it has, once it has been started.
    #[cfg(feature = "usb")]
    pub fn blocks(&self) -> u32 {
        self.blocks
    }

    /// Wakes the card up.
    pub fn start(&mut self) -> Result<(), CardError> {
        self.blocks = 0;
        if !self.inserted() {
            return Err(CardError::Missing);
        }
        self.connect()?;
        self.command(0, 0, Answer::None)?;
        // A card that does not know command 8 is an old one.
        let new = matches!(self.command(8, 0x1aa, Answer::Short), Ok([0x1aa, ..]));
        let mut limit = self.time.limit(WAKE_TIME);
        let conditions = loop {
            self.command(55, 0, Answer::Short)?;
            let wants = 0x00ff_8000 | (new as u32) << 30;
            let [conditions, ..] = self.command(41, wants, Answer::Short)?;
            if conditions >> 31 == 1 {
                break conditions;
            }
            if limit.over() || !self.inserted() {
                return Err(CardError::Strange);
            }
            self.time.wait(1000);
        };
        self.in_blocks = conditions >> 30 & 1 == 1;
        self.command(2, 0, Answer::Long)?;
        let address = self.command(3, 0, Answer::Short)?[0] & 0xffff_0000;
        self.address = address;
        let about = self.command(9, address, Answer::Long)?;
        let blocks = capacity(about);
        // For good, or for now (chapter 5.3, PERM_WRITE_PROTECT and TMP_WRITE_PROTECT).
        self.read_only = about[3] >> 12 & 3 != 0;
        self.command(7, address, Answer::Short)?;
        if self.command(13, address, Answer::Short)?[0] >> 25 & 1 == 1 {
            return Err(CardError::Locked);
        }
        self.command(16, BLOCK as u32, Answer::Short)?;
        self.command(55, address, Answer::Short)?;
        self.command(6, 2, Answer::Short)?;
        SD_CLKCR.write(FOUR_WIRES | FAST);
        self.blocks = blocks;
        Ok(())
    }

    /// Reads a block. After an error the card must be started again.
    pub fn read(&mut self, block: u32, bytes: &mut [u8; BLOCK]) -> Result<(), CardError> {
        for _ in 0..TRIES {
            if !self.inserted() {
                self.blocks = 0;
            }
            if block >= self.blocks {
                break;
            }
            if self.read_once(block, bytes).is_ok() {
                return Ok(());
            }
        }
        Err(if self.inserted() {
            CardError::Broken
        } else {
            CardError::Missing
        })
    }

    pub fn read_only(&self) -> bool {
        self.read_only
    }

    /// Writes a block, and waits until the card has it for good.
    pub fn write(&mut self, block: u32, bytes: &[u8; BLOCK]) -> Result<(), CardError> {
        // A card that is busy for ever must not take so long that the watchdog comes. It gets nothing more
        // before it is started again.
        let mut patience = self.time.limit(BUSY_TIME);
        for _ in 0..TRIES {
            if !self.inserted() {
                self.blocks = 0;
            }
            if block >= self.blocks || self.read_only {
                break;
            }
            if self.write_once(block, bytes).is_ok() {
                return Ok(());
            }
            if patience.over() {
                self.blocks = 0;
            }
        }
        Err(if self.inserted() {
            CardError::Broken
        } else {
            CardError::Missing
        })
    }

    fn address(&self, block: u32) -> Result<u32, CardError> {
        if self.in_blocks {
            Ok(block)
        } else {
            block.checked_mul(BLOCK as u32).ok_or(CardError::Broken)
        }
    }

    fn write_once(&mut self, block: u32, bytes: &[u8; BLOCK]) -> Result<(), CardError> {
        let place = self.address(block)?;
        SD_DLEN.write(BLOCK as u32);
        SD_DCTRL.write(9 << 4);
        let asked = self.command(24, place, Answer::Short);
        let sent = match asked {
            Ok([status, ..]) if status & CARD_ERRORS == 0 => self.send(bytes),
            _ => Err(CardError::Broken),
        };
        SD_DCTRL.write(0);
        SD_ICR.write(ALL);
        // Even after an error the card must be done with it before anything else.
        self.settle()?;
        sent
    }

    fn send(&mut self, bytes: &[u8; BLOCK]) -> Result<(), CardError> {
        const ERRORS: u32 = BAD_DATA | NO_DATA | TOO_SLOW;
        let mut limit = self.time.limit(BUSY_TIME);
        let mut wait_for = |bit: u32| loop {
            let status = SD_STA.read();
            if status & ERRORS != 0 || limit.over() {
                return Err(CardError::Broken);
            }
            if status & bit != 0 {
                return Ok(());
            }
        };
        // There is room for 8 words whenever half of the 16 are gone.
        for words in bytes.chunks_exact(32) {
            wait_for(HALF_EMPTY)?;
            for word in words.as_chunks().0 {
                SD_FIFO.write(u32::from_le_bytes(*word));
            }
        }
        wait_for(DATA_END)
    }

    /// Waits until the card is ready for the next command, and asks whether it had an error.
    fn settle(&mut self) -> Result<(), CardError> {
        const READY: u32 = 1 << 8;
        const TRANSFER: u32 = 4;
        let mut limit = self.time.limit(BUSY_TIME);
        let mut errors = 0;
        loop {
            let [status, ..] = self.command(13, self.address, Answer::Short)?;
            errors |= status & CARD_ERRORS;
            if status & READY != 0 && status >> 9 & 15 == TRANSFER {
                break;
            }
            if limit.over() || !self.inserted() {
                return Err(CardError::Broken);
            }
            self.time.wait(100);
        }
        if errors == 0 {
            Ok(())
        } else {
            Err(CardError::Broken)
        }
    }

    fn read_once(&mut self, block: u32, bytes: &mut [u8; BLOCK]) -> Result<(), CardError> {
        // The data path must wait before the card is asked. Command 17 has the bit that starts it, so
        // the control register must not start it on its own.
        let place = self.address(block)?;
        SD_DLEN.write(BLOCK as u32);
        SD_DCTRL.write(1 << 1 | 9 << 4);
        let asked = self.command(17, place, Answer::Short);
        let result = asked.and_then(|_| self.receive(bytes));
        // Whatever is left must not become the start of the next block.
        for _ in 0..32 {
            if SD_STA.read() & EMPTY != 0 {
                break;
            }
            SD_FIFO.read();
        }
        SD_DCTRL.write(0);
        SD_ICR.write(ALL);
        result
    }

    fn receive(&mut self, bytes: &mut [u8; BLOCK]) -> Result<(), CardError> {
        let mut limit = self.time.limit(BLOCK_TIME);
        for word in bytes.chunks_exact_mut(4) {
            while SD_STA.read() & EMPTY != 0 {
                if SD_STA.read() & (BAD_DATA | NO_DATA | TOO_LATE) != 0 || limit.over() {
                    return Err(CardError::Broken);
                }
            }
            word.copy_from_slice(&SD_FIFO.read().to_le_bytes());
        }
        // The check sum comes after the last byte.
        let errors = BAD_DATA | NO_DATA | TOO_LATE;
        while SD_STA.read() & (DATA_END | errors) == 0 {
            if limit.over() {
                return Err(CardError::Broken);
            }
        }
        if SD_STA.read() & errors != 0 {
            return Err(CardError::Broken);
        }
        Ok(())
    }

    /// Joins the upper slot to the controller, and starts its clock.
    fn connect(&mut self) -> Result<(), CardError> {
        SLOT.output(false);
        CLOCK.function(12, Pull::None);
        for pin in COMMAND_AND_DATA {
            pin.function(12, Pull::Up);
        }
        self.time.clock_48();
        RCC_AHB2ENR.set(1 << 22);
        RCC_AHB2ENR.read();
        // Off and on again, so that a card which has been in use starts anew.
        SD_POWER.write(0);
        self.time.wait(2000);
        SD_CLKCR.write(SLOW);
        SD_POWER.write(3);
        SD_DTIMER.write(u32::MAX);
        SD_DCTRL.write(0);
        SD_ICR.write(ALL);
        // A card may want 74 cycles of the clock and a millisecond before the first command.
        self.time.wait(2000);
        if SD_POWER.read() & 3 == 3 {
            Ok(())
        } else {
            Err(CardError::Strange)
        }
    }

    fn command(&mut self, number: u32, value: u32, answer: Answer) -> Result<[u32; 4], CardError> {
        SD_ICR.write(ALL);
        SD_ARG.write(value);
        let with_data = matches!(number, 17 | 24) as u32;
        SD_CMD.write(number | with_data << 6 | (answer as u32) << 8 | 1 << 12);
        // Some answers have no valid check sum by design, and one is still an answer then.
        let done = match answer {
            Answer::None => SENT,
            _ => ANSWERED | BAD_ANSWER,
        };
        let mut limit = self.time.limit(COMMAND_TIME);
        while SD_STA.read() & done == 0 {
            if SD_STA.read() & NO_ANSWER != 0 || limit.over() {
                SD_ICR.write(ALL);
                return Err(CardError::Strange);
            }
        }
        // Only what belongs to the command: the data may have begun.
        SD_ICR.write(BAD_ANSWER | NO_ANSWER | ANSWERED | SENT);
        Ok(SD_RESP.map(Reg::read))
    }
}

/// How many blocks a card has, from its register CSD (chapter 5.3). Its first bit is number 127.
fn capacity(csd: [u32; 4]) -> u32 {
    if csd[0] >> 30 == 0 {
        let size = (csd[1] & 0x3ff) << 2 | csd[2] >> 30;
        let factor = csd[2] >> 15 & 7;
        let block = csd[1] >> 16 & 15;
        // Blocks have 512, 1024 or 2048 bytes. Anything else is no card.
        if (9..=11).contains(&block) {
            (size + 1) << (factor + 2 + block - 9)
        } else {
            0
        }
    } else {
        let size = (csd[1] & 0x3f) << 16 | csd[2] >> 16;
        // The largest number stands for 2 TB, which has one block more than fits here.
        (size + 1).saturating_mul(1024)
    }
}
