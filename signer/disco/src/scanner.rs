//! The GM65 scanner on USART6. It is set up like Specter does it, with one difference: nothing is saved in
//! the scanner, so another firmware finds its own settings again after the power was off.
use core::sync::atomic::{AtomicU8, AtomicU16, Ordering};

use crate::{RCC, change, delay, gpio, millis, read, wait, write};

const UART: usize = 0x4001_1400;
const FAST: u32 = 115_200;
const BAUD: [u32; 3] = [FAST, 9600, 57_600];
const CONTROL: usize = UART + 0x0C;
const ENABLE_RX: u32 = (1 << 13) | (1 << 5) | 0x0C;
const ENABLE_IRQ: usize = 0xE000_E108;
const DISABLE_IRQ: usize = 0xE000_E188;
const CLEAR_PENDING_IRQ: usize = 0xE000_E288;
const USART6_IRQ: u32 = 1 << 7;
// 88 ms at the highest speed. The scanner stops after each code until it is asked for the next one.
const QUEUE: usize = 1024;
static BYTES: [AtomicU8; QUEUE] = [const { AtomicU8::new(0) }; QUEUE];
static HEAD: AtomicU16 = AtomicU16::new(0);
static TAIL: AtomicU16 = AtomicU16::new(0);
static ERROR: AtomicU8 = AtomicU8::new(0);

const OUTPUT: u8 = 0x0D;
const SCAN: u8 = 0x02;
const SETTINGS: [(u8, u8); 6] = [
    (0x00, 0xD1), // read when asked to, with aiming light and sound, without flashlight
    (0x06, 0x00), // no time limit for a read
    (0x05, 0x01), // 100 ms between two reads
    (0x13, 0x85), // the same code again only after 5 s
    (0x2C, 0x01), // no other codes
    (0x3F, 0x01), // but QR codes
];
const PAUSE: u32 = 100; // Specter's time between a code and the next request
const GAP: u32 = 500;
const ANSWER: u32 = 100;
const ACK: [u8; 7] = [2, 0, 0, 1, 0, 0x33, 0x31];

pub struct Scanner {
    baud: u32,
    length: usize,
    last: u32,
    state: State,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum State {
    Reading,
    // The code was taken, or the rest of an unreadable one runs out. Ask for the next one after a pause.
    Pause,
    Arming { tries: u8, matched: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScanError {
    Missing,
    BadText,
    TooLong,
    Timeout,
}

impl Scanner {
    pub fn start() -> Result<Self, ScanError> {
        gpio(6, 9, 2, 8, false, 1);
        gpio(6, 14, 2, 8, false, 1);
        change(RCC + 0x44, 0, 1 << 5);
        let scanner = Self::set_up();
        if scanner.is_none() {
            silence();
        }
        scanner.ok_or(ScanError::Missing)
    }

    fn set_up() -> Option<Self> {
        let (mut baud, output) = BAUD
            .into_iter()
            .find_map(|baud| Some((baud, get(baud, OUTPUT)?)))?;
        if output & 3 != 0 {
            set(baud, OUTPUT, output & 0xFC)?; // to the serial line instead of USB
        }
        for (address, value) in SETTINGS {
            set(baud, address, value)?;
        }
        if baud != FAST {
            query(&[8, 2, 0, 0x2A, 0x1A, 0]);
            delay(30);
            if get(FAST, OUTPUT).is_some() {
                baud = FAST;
            } else {
                get(baud, OUTPUT)?;
            }
        }
        set(baud, SCAN, 1)?;
        Some(Self {
            baud,
            length: 0,
            last: millis(),
            state: State::Reading,
        })
    }

    /// The length of a code that has arrived in full. After an error the rest is dropped, and the scanner
    /// goes on with the next code.
    pub fn poll(&mut self, text: &mut [u8]) -> Result<Option<usize>, ScanError> {
        let now = millis();
        match self.state {
            State::Pause => {
                // A scanner sending continuously must still give the other inputs a turn.
                for _ in 0..QUEUE {
                    match receive() {
                        Ok(None) => break,
                        Ok(Some(_)) => self.last = now,
                        Err(_) => {
                            self.last = now;
                            listen(self.baud);
                            break;
                        }
                    }
                }
                if now.wrapping_sub(self.last) >= PAUSE {
                    self.arm(now, 3)?;
                }
                return Ok(None);
            }
            State::Arming { tries, mut matched } => {
                while matched < ACK.len() {
                    match receive() {
                        Ok(Some(byte)) if byte == ACK[matched] => matched += 1,
                        Ok(None) if now.wrapping_sub(self.last) < ANSWER => {
                            self.state = State::Arming { tries, matched };
                            return Ok(None);
                        }
                        _ if tries > 1 => return self.arm(now, tries - 1).map(|()| None),
                        _ => return Err(ScanError::Missing),
                    }
                }
                self.state = State::Reading;
            }
            State::Reading => {}
        }
        let result = self.read(text, now);
        if result != Ok(None) {
            self.length = 0;
            self.last = now;
            self.state = State::Pause;
        }
        result
    }

    fn arm(&mut self, now: u32, tries: u8) -> Result<(), ScanError> {
        listen(self.baud);
        send(&[8, 1, 0, SCAN, 1]).ok_or(ScanError::Missing)?;
        self.last = now;
        self.state = State::Arming { tries, matched: 0 };
        Ok(())
    }

    fn read(&mut self, text: &mut [u8], now: u32) -> Result<Option<usize>, ScanError> {
        for _ in 0..QUEUE {
            let Some(byte) = receive()? else { break };
            self.last = now;
            match byte {
                b'\r' | b'\n' if self.length == 0 => {}
                b'\r' => return Ok(Some(self.length)),
                b' '..=b'~' => {
                    *text.get_mut(self.length).ok_or(ScanError::TooLong)? = byte;
                    self.length += 1;
                }
                _ => return Err(ScanError::BadText),
            }
        }
        if self.length != 0 && now.wrapping_sub(self.last) >= GAP {
            return Err(ScanError::Timeout);
        }
        Ok(None)
    }

    pub fn stop(self) {
        // Only the local UART needs to finish transmitting. The scanner need not answer.
        if send(&[8, 1, 0, SCAN, 0]).is_some() {
            wait(UART, 1 << 6, 1 << 6, 12);
        }
        silence();
    }
}

fn get(baud: u32, address: u8) -> Option<u8> {
    retry(baud, &[7, 1, 0, address, 1])
}

fn set(baud: u32, address: u8, value: u8) -> Option<()> {
    retry(baud, &[8, 1, 0, address, value]).map(|_| ())
}

fn retry(baud: u32, command: &[u8]) -> Option<u8> {
    (0..3).find_map(|_| {
        listen(baud);
        query(command)
    })
}

fn send(command: &[u8]) -> Option<()> {
    for &byte in [0x7E, 0].iter().chain(command).chain(&[0xAB, 0xCD]) {
        if !wait(UART, 1 << 7, 1 << 7, 12) {
            return None;
        }
        write(UART + 4, byte.into());
    }
    Some(())
}

fn query(command: &[u8]) -> Option<u8> {
    send(command)?;
    let mut response = [0; 7];
    let since = millis();
    for byte in &mut response {
        *byte = loop {
            if let Some(value) = receive().ok()? {
                break value;
            }
            if millis().wrapping_sub(since) >= ANSWER {
                return None;
            }
        };
    }
    let known = response[..4] == ACK[..4];
    let done = command[0] == 7 || response[4..] == ACK[4..];
    (known && done).then_some(response[4])
}

fn listen(baud: u32) {
    silence();
    write(UART + 8, (84_000_000 + baud / 2) / baud);
    write(ENABLE_IRQ, USART6_IRQ);
    write(CONTROL, ENABLE_RX);
}

fn silence() {
    write(CONTROL, 0);
    write(DISABLE_IRQ, USART6_IRQ);
    read(UART);
    read(UART + 4);
    write(CLEAR_PENDING_IRQ, USART6_IRQ);
    for byte in &BYTES {
        byte.store(0, Ordering::Relaxed);
    }
    HEAD.store(0, Ordering::Relaxed);
    TAIL.store(0, Ordering::Relaxed);
    ERROR.store(0, Ordering::Relaxed);
}

fn receive() -> Result<Option<u8>, ScanError> {
    match ERROR.load(Ordering::Acquire) {
        0 => {}
        1 => return Err(ScanError::BadText),
        _ => return Err(ScanError::TooLong),
    }
    let tail = TAIL.load(Ordering::Relaxed);
    if tail == HEAD.load(Ordering::Acquire) {
        return Ok(None);
    }
    let value = BYTES[usize::from(tail) % QUEUE].swap(0, Ordering::Relaxed);
    TAIL.store(tail.wrapping_add(1), Ordering::Release);
    Ok(Some(value))
}

// USART6 IRQ is the only writer to the queue while the IRQ is enabled.
#[unsafe(no_mangle)]
extern "C" fn ScannerByte() {
    let status = read(UART);
    if status & 0x2F == 0 {
        return;
    }
    let byte = read(UART + 4) as u8;
    let head = HEAD.load(Ordering::Relaxed);
    if status & 15 != 0 {
        ERROR.store(1, Ordering::Release);
    } else if usize::from(head.wrapping_sub(TAIL.load(Ordering::Acquire))) == QUEUE {
        ERROR.store(2, Ordering::Release);
    } else {
        BYTES[usize::from(head) % QUEUE].store(byte, Ordering::Relaxed);
        HEAD.store(head.wrapping_add(1), Ordering::Release);
    }
}
