//! The QR scanner: a module of its own behind a serial line. It finds and reads the codes, and sends
//! their text.
//!
//! The commands are from CatCard's `catcard-qr`, and were compared with wltemu's model of the module.
//! There is no public data sheet.

use crate::lend::Lend;
use crate::pins::{Pin, Pull};
use crate::reg::{
    RCC_APB1ENR1, RCC_CCIPR, USART_BRR, USART_CR1, USART_CR2, USART_CR3, USART_ICR, USART_ISR,
    USART_RDR, USART_TDR,
};
use crate::time::{Limit, Time};

const TO_MODULE: Pin = Pin(0, 2);
const FROM_MODULE: Pin = Pin(0, 3);
const RESET: Pin = Pin(4, 0);

/// The largest QR code has 4296 letters.
const LONGEST: usize = 4296;
/// The speed for the codes, in bits per second.
const FAST: u32 = 57_600;
/// The module starts with the first of these. Somebody may have set it to one of the others.
const SPEEDS: [u32; 5] = [9600, FAST, 115_200, 38_400, 19_200];

/// How long things take, in microseconds. The first byte of an answer comes within `ANSWER`, and the
/// others follow without a break. After a reset the module needs up to two seconds.
const RESET_TIME: u32 = 10_000;
const ANSWER: u32 = 60_000;
const BREAK: u32 = 5_000;
const START: u32 = 2_500_000;
const BETWEEN_SLEEPS: u32 = 150_000;
/// A text that stops for so long was not finished.
const TORN: u32 = 100_000;
/// More than an answer, or the rest of a text, ever takes.
const NOISE: u32 = 1_000_000;

const VERSION: &[u8] = b"T_OUT_CVER";
const BE_FAST: &[u8] = b"S_CMD_H3BR57600";
const READ: &[u8] = b"S_CMD_020E";
const STOP: &[u8] = b"S_CMD_020D";
const DARK: &[u8] = b"S_CMD_03L0";
const WAKE: &[u8] = b"SRDF0051";
const SLEEP: &[u8] = b"SRDF0050";
const SETTINGS: [&[u8]; 14] = [
    // As it left the factory.
    b"S_CMD_FFFF",
    // Give up on a code after 5 seconds.
    b"S_CMD_MTRS5000",
    // What starts a reading: an edge, without a delay.
    b"S_CMD_MT11",
    b"S_CMD_MT30",
    // Sleep after half a second without work.
    b"S_CMD_MT20",
    b"S_CMD_MTRF500",
    // Every text ends with a new line.
    b"S_CMD_059A",
    DARK,
    b"S_CMD_0407",
    // Read one code after the other, without a break, but the same one only after 50 ms.
    b"S_CMD_MARS0000",
    b"S_CMD_MARR000",
    b"S_CMD_MA31",
    b"S_CMD_MARI0050",
    // From now on, no QR code can change these settings.
    b"S_CMD_0000",
];

static TEXT: Lend<[u8; LONGEST]> = Lend::new([0; LONGEST]);

pub struct Scanner {
    time: Time,
    /// The module has its settings, and listens at [`FAST`].
    ready: bool,
    reads: bool,
    text: &'static mut [u8; LONGEST],
    length: usize,
    /// Something of this text was lost.
    bad: bool,
    state: State,
    last: Limit,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    /// The text is not finished.
    Open,
    /// It is, and nobody knows yet.
    Finished,
    /// Somebody knows. The next letter begins the next text.
    Told,
}

/// What the scanner has read: a whole text, or something that is not one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reading {
    Text,
    Unreadable,
}

impl Scanner {
    pub(crate) fn start(time: Time) -> Self {
        RESET.open_output(true);
        TO_MODULE.function(7, Pull::Up);
        FROM_MODULE.function(7, Pull::Up);
        RCC_APB1ENR1.set(1 << 17);
        RCC_APB1ENR1.read();
        // Its clock is that of the bus, which is as fast as the core.
        RCC_CCIPR.change(3 << 2, 0);
        Scanner {
            time,
            ready: false,
            reads: false,
            text: TEXT.take(),
            length: 0,
            bad: false,
            state: State::Told,
            last: time.limit(0),
        }
    }

    /// Wakes the module up, and lets it read. Says whether it does. `tried` is called after each of the
    /// steps, of which there are not many.
    pub fn read(&mut self, tried: impl Fn()) -> bool {
        self.ready = self.ready && self.is_awake(FAST, &tried);
        self.ready = self.ready || self.find(&tried) && self.set_up(&tried);
        self.reads = self.ready && self.command(READ, NOISE);
        if !self.reads {
            self.stop(&tried);
        }
        self.length = 0;
        self.bad = false;
        self.state = State::Told;
        self.reads
    }

    /// Ends the reading, and lets the module sleep.
    pub fn stop(&mut self, tried: impl Fn()) {
        const TRIES: usize = 3;
        self.reads = false;
        let stopped = self.ready
            && (0..TRIES).any(|_| {
                tried();
                // The idle lock also goes through here. A noisy line must only delay it briefly.
                self.command(STOP, BREAK)
            });
        let speeds: &[u32] = if stopped { &[FAST] } else { &SPEEDS };
        self.ready = stopped;
        for &speed in speeds {
            self.set_speed(speed);
            if !stopped {
                self.send_framed(STOP);
            }
            self.send_framed(DARK);
            self.ignore(BREAK);
            // It sleeps in two steps.
            self.send(SLEEP);
            self.time.wait(BETWEEN_SLEEPS);
            self.send(SLEEP);
            tried();
        }
    }

    pub fn forget(&mut self) {
        self.text.fill(0);
        core::hint::black_box(&mut *self.text);
        self.length = 0;
        self.bad = false;
        self.state = State::Told;
    }

    /// Takes what has come from the module. The line keeps only eight letters, so this must be called
    /// every millisecond.
    pub fn listen(&mut self) {
        for _ in 0..8 {
            if !self.reads || self.state == State::Finished {
                return;
            }
            let Some(byte) = receive() else {
                if self.state == State::Open && self.last.over() {
                    self.bad = true;
                    self.state = State::Finished;
                }
                return;
            };
            self.last = self.time.limit(TORN);
            if self.state == State::Told {
                self.length = 0;
                self.bad = false;
            }
            match byte {
                Some(b'\r' | b'\n') => {
                    // The second letter of a new line is not another text.
                    if self.state == State::Open {
                        self.state = State::Finished;
                    }
                    continue;
                }
                Some(letter @ b' '..=b'~') if self.length < LONGEST => {
                    self.text[self.length] = letter;
                    self.length += 1;
                }
                _ => self.bad = true,
            }
            self.state = State::Open;
        }
    }

    /// Whether something was read since the last question.
    pub fn reading(&mut self) -> Option<Reading> {
        if self.state != State::Finished {
            return None;
        }
        self.state = State::Told;
        if self.bad {
            self.length = 0;
            return Some(Reading::Unreadable);
        }
        Some(Reading::Text)
    }

    /// The last text, until the next [`Scanner::listen`].
    pub fn text(&self) -> &[u8] {
        &self.text[..self.length]
    }

    /// Resets the module, and looks for it at every speed until it answers.
    fn find(&mut self, tried: &impl Fn()) -> bool {
        RESET.put(false);
        self.time.wait(RESET_TIME);
        RESET.put(true);
        let mut limit = self.time.limit(START);
        while !limit.over() {
            for speed in SPEEDS {
                if self.is_awake(speed, tried) {
                    if speed == FAST {
                        return true;
                    }
                    // It answers at the old speed, and then changes.
                    if self.command(BE_FAST, NOISE) && self.is_awake(FAST, tried) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn set_up(&mut self, tried: &impl Fn()) -> bool {
        const TRIES: usize = 3;
        SETTINGS.iter().all(|setting| {
            (0..TRIES).any(|_| {
                tried();
                self.command(setting, NOISE)
            })
        })
    }

    /// Whether the module answers at this speed. The first word to a sleeping one only wakes it up.
    fn is_awake(&mut self, speed: u32, tried: &impl Fn()) -> bool {
        self.set_speed(speed);
        self.send(WAKE);
        self.ignore(NOISE);
        self.send(WAKE);
        self.answer(&mut [0; 16]);
        self.send_framed(VERSION);
        let mut answer = [0; 64];
        let length = self.answer(&mut answer);
        tried();
        // The version begins with this letter.
        framed(&answer[..length]).is_some_and(|body| body.first() == Some(&b'V'))
    }

    fn command(&mut self, command: &[u8], drain: u32) -> bool {
        self.ignore(drain);
        self.send_framed(command);
        let mut answer = [0; 64];
        let length = self.answer(&mut answer);
        // Behind the answer to `READ` there may be a text already.
        framed(&answer[..length]) == Some(&[0x90, 0])
    }

    fn send_framed(&mut self, body: &[u8]) {
        // A mark, who speaks (0: we), the length, the text, all but the mark xored, and another mark.
        let length = body.len() as u8;
        self.send(&[0x5a, 0, 0, length]);
        self.send(body);
        self.send(&[body.iter().fold(length, |sum, byte| sum ^ byte), 0xa5]);
    }

    fn send(&mut self, bytes: &[u8]) {
        const ROOM: u32 = 1 << 7;
        const DONE: u32 = 1 << 6;
        for &byte in bytes {
            USART_ISR.wait(&self.time, ROOM, ROOM, BREAK);
            USART_TDR.write(byte as u32);
        }
        USART_ISR.wait(&self.time, DONE, DONE, 2 * BREAK);
    }

    /// Collects what comes until there is a break. Gives its length.
    fn answer(&mut self, answer: &mut [u8]) -> usize {
        let mut length = 0;
        let mut limit = self.time.limit(ANSWER);
        while !limit.over() && length < answer.len() {
            if let Some(byte) = receive() {
                answer[length] = byte.unwrap_or(0);
                length += 1;
                limit = self.time.limit(BREAK);
            }
        }
        length
    }

    /// Lets the module finish what it says.
    fn ignore(&mut self, drain: u32) {
        let mut noise = self.time.limit(drain);
        let mut quiet = self.time.limit(BREAK);
        while !quiet.over() && !noise.over() {
            if receive().is_some() {
                quiet = self.time.limit(BREAK);
            }
        }
    }

    fn set_speed(&mut self, speed: u32) {
        /// The part is on, sends, receives, and keeps eight letters.
        const ON: u32 = 1 << 29 | 1 << 3 | 1 << 2 | 1;
        USART_CR1.write(0);
        USART_CR2.write(0);
        USART_CR3.write(0);
        USART_BRR.write((self.time.cycles() * 1_000_000 + speed / 2) / speed);
        USART_CR1.write(ON);
        USART_ICR.write(LOST | WRONG);
    }
}

/// Letters came while there was no room.
const LOST: u32 = 1 << 3;
/// The next letter came with the wrong shape, as at another speed.
const WRONG: u32 = 7;

/// The next letter from the module, or `Some(None)` for one that was lost.
fn receive() -> Option<Option<u8>> {
    const HERE: u32 = 1 << 5;
    let state = USART_ISR.read();
    if state & LOST != 0 {
        USART_ICR.write(LOST);
        return Some(None);
    }
    if state & HERE == 0 {
        return None;
    }
    let letter = USART_RDR.read() as u8;
    if state & WRONG != 0 {
        USART_ICR.write(WRONG);
        return Some(None);
    }
    Some(Some(letter))
}

/// What the module said, if the answer begins with a whole and correct frame.
fn framed(answer: &[u8]) -> Option<&[u8]> {
    let [0x5a, 1, high, low, rest @ ..] = answer else {
        return None;
    };
    let length = u16::from_be_bytes([*high, *low]) as usize;
    let (body, [sum, 0xa5, ..]) = rest.split_at_checked(length)? else {
        return None;
    };
    let start = 1 ^ high ^ low;
    (body.iter().fold(start, |sum, byte| sum ^ byte) == *sum).then_some(body)
}
