//! The USB plug, in the trial image only: reports of 64 bytes to a computer and from it. After
//! `catcard-hal/src/otg.rs` and `catcard-usb/src/control.rs`, cut down to one interface.
//!
//! Nothing happens on its own: [`Usb::poll`] does whatever the plug has waiting. A computer asks again
//! when an answer is late. The registers are in RM0432, chapter "USB on-the-go full-speed".

use crate::pins::{Pin, Pull};
use crate::reg::usb::*;
use crate::reg::{Reg, PWR_CR2, RCC_AHB2ENR, RCC_APB1ENR1};
use crate::time::Time;
use core::hint::black_box;

/// The bytes of a report.
pub const REPORT: usize = 64;
pub type Report = [u8; REPORT];

/// The wires, and the number by which the pins get them.
const WIRES: [Pin; 2] = [Pin(0, 11), Pin(0, 12)];
const FUNCTION: u32 = 10;
/// The parts of the plug's memory, in words, of 320: for what comes, and for the answers of the two
/// endpoints.
const COMING: u32 = 128;
const CONTROL: u32 = 32;
const DATA: u32 = 64;
/// How long the plug may take to get ready, in microseconds.
const READY_TIME: u32 = 10_000;
/// How long the computer may take to fetch a report.
const FETCH_TIME: u32 = 1_000_000;

// Bits of an endpoint's control register.
const ENABLE: u32 = 1 << 31;
const EVEN: u32 = 1 << 28;
const REFUSE_DATA: u32 = 1 << 27;
const ACCEPT_DATA: u32 = 1 << 26;
const STALL: u32 = 1 << 21;
const INTERRUPT: u32 = 3 << 18;
const ACTIVE: u32 = 1 << 15;
/// These are orders and not states, so they are never written back.
const ORDERS: u32 = 15 << 26;

/// 0x1209:0x0001 is the number that pid.codes keeps for tests.
const DEVICE: [u8; 18] = [
    18, 1, 0x00, 0x02, 0, 0, 0, 64, 0x09, 0x12, 0x01, 0x00, 0x00, 0x01, 0, 0, 0, 1,
];
/// Reports of 64 bytes both ways, with no meaning that a computer knows.
const REPORTS: [u8; 25] = [
    0x06, 0x00, 0xff, 0x09, 0x01, 0xa1, 0x01, 0x15, 0x00, 0x26, 0xff, 0x00, 0x75, 0x08, 0x95, 0x40,
    0x09, 0x01, 0x81, 0x02, 0x09, 0x01, 0x91, 0x02, 0xc0,
];
const HID: [u8; 9] = [9, 0x21, 0x11, 0x01, 0, 1, 0x22, REPORTS.len() as u8, 0];
#[rustfmt::skip]
const CONFIGURATION: [u8; 41] = [
    9, 2, 41, 0, 1, 1, 0, 0x80, 50,
    9, 4, 0, 0, 2, 3, 0, 0, 0,
    HID[0], HID[1], HID[2], HID[3], HID[4], HID[5], HID[6], HID[7], HID[8],
    7, 5, 0x81, 3, 64, 0, 1,
    7, 5, 0x01, 3, 64, 0, 1,
];

/// What to do with a request of the computer.
enum Answer {
    Data(&'static [u8]),
    Done,
    Address(u8),
    Open(bool),
    /// Count the packets of this endpoint from the start again.
    Again(u8),
    Refuse,
}

pub struct Usb {
    time: Time,
    /// Whether the plug has got its power and its clock.
    works: bool,
    /// Whether the computer has chosen the configuration.
    open: bool,
    request: [u8; 8],
    report: Report,
    length: usize,
}

impl Usb {
    pub(crate) fn start(time: Time) -> Self {
        let mut usb = Usb {
            time,
            works: false,
            open: false,
            request: [0; 8],
            report: [0; REPORT],
            length: 0,
        };
        usb.works = usb.prepare().is_some();
        usb
    }

    /// Everything but showing the device to the computer. That waits for the first [`Usb::poll`],
    /// because a computer that gets no answer gives up.
    fn prepare(&mut self) -> Option<()> {
        let time = &self.time;
        time.clock_48().then_some(())?;
        // The plug's own supply counts only when this bit says so, and the bit needs its clock.
        RCC_APB1ENR1.set(1 << 28);
        RCC_APB1ENR1.read();
        PWR_CR2.set(1 << 10);
        PWR_CR2
            .wait(time, 1 << 10, 1 << 10, READY_TIME)
            .then_some(())?;
        RCC_AHB2ENR.set(1 << 12);
        RCC_AHB2ENR.read();
        for wire in WIRES {
            wire.function(FUNCTION, Pull::None);
        }
        // Reset, and wait until it is idle.
        GRSTCTL
            .wait(time, 1 << 31, 1 << 31, READY_TIME)
            .then_some(())?;
        GRSTCTL.set(1);
        GRSTCTL.wait(time, 1, 0, READY_TIME).then_some(())?;
        GRSTCTL
            .wait(time, 1 << 31, 1 << 31, READY_TIME)
            .then_some(())?;
        // Power for the wires, and no look at the computer's voltage: take it as present.
        GCCFG.change(1 << 21, 1 << 16);
        GOTGCTL.set(3 << 6);
        // Always the device's side, at full speed, with the turnaround for this clock.
        GUSBCFG.change(15 << 10, 1 << 30 | 6 << 10 | 1 << 6);
        PCGCCTL.write(0);
        DCTL.set(1 << 1);
        DCFG.write(1 << 2 | 3);
        GRXFSIZ.write(COMING);
        DIEPTXF0.write(CONTROL << 16 | COMING);
        DIEPTXF1.write(DATA << 16 | (COMING + CONTROL));
        self.empty(16);
        // No interrupts: the status register is looked at.
        GAHBCFG.write(0);
        GINTMSK.write(0);
        DAINTMSK.write(0);
        GINTSTS.write(u32::MAX);
        Some(())
    }

    /// Throws away what waits for the computer at this endpoint, or at all for 16, and then what came.
    fn empty(&self, endpoint: u32) {
        GRSTCTL.write(endpoint << 6 | 1 << 5);
        GRSTCTL.wait(&self.time, 1 << 5, 0, READY_TIME);
        if endpoint == 16 {
            GRSTCTL.write(1 << 4);
            GRSTCTL.wait(&self.time, 1 << 4, 0, READY_TIME);
        }
    }

    /// Does what is waiting. Gives a report when a whole one has come.
    pub fn poll(&mut self, report: &mut Report) -> bool {
        if !self.next() {
            return false;
        }
        report.copy_from_slice(&self.report);
        self.clear_report();
        true
    }

    fn clear_report(&mut self) {
        self.report.fill(0);
        black_box(&mut self.report);
    }

    fn next(&mut self) -> bool {
        if !self.works {
            return false;
        }
        // Here is somebody who answers.
        DCTL.change(1 << 1, 0);
        let status = GINTSTS.read();
        // Everything that is seen is taken back, or it hides what comes next.
        GINTSTS.write(status);
        if status >> 12 & 1 == 1 {
            self.restart();
            return false;
        }
        if status >> 13 & 1 == 1 {
            // The speed is agreed: endpoint 0 has packets of 64 bytes.
            DIEPCTL[0].change(3, 0);
            DCTL.set(1 << 10 | 1 << 8);
        }
        for register in [DIEPINT, DOEPINT].into_iter().flatten() {
            register.write(register.read());
        }
        if status >> 4 & 1 == 1 {
            return self.packet();
        }
        false
    }

    /// The computer has reset the wire.
    fn restart(&mut self) {
        self.open = false;
        self.length = 0;
        self.clear_report();
        DCTL.set(1 << 10 | 1 << 8);
        self.empty(16);
        DCFG.change(0x7f << 4, 0);
        await_request();
    }

    fn packet(&mut self) -> bool {
        const DATA_CAME: u32 = 2;
        const DATA_ENDS: u32 = 3;
        const REQUEST_ENDS: u32 = 4;
        const REQUEST_CAME: u32 = 6;
        let status = GRXSTSP.read();
        let (endpoint, kind) = (status & 15, status >> 17 & 15);
        let length = (status >> 4 & 0x7ff) as usize;
        match (kind, endpoint) {
            (REQUEST_CAME, _) => {
                take(&mut self.request, length);
            }
            (REQUEST_ENDS, _) => self.answer(),
            (DATA_CAME, 1) => self.length = take(&mut self.report, length),
            (DATA_ENDS, 1) => {
                let whole = self.length == REPORT;
                self.length = 0;
                await_report();
                if !whole {
                    self.clear_report();
                }
                return whole;
            }
            _ => {
                take(&mut [], length);
            }
        }
        false
    }

    fn answer(&mut self) {
        // An answer that the computer did not fetch would come before this one.
        self.empty(0);
        let room = u16::from_le_bytes([self.request[6], self.request[7]]) as usize;
        match decide(&self.request, self.open) {
            Answer::Data(data) => put(0, &data[..data.len().min(room)]),
            Answer::Done => put(0, &[]),
            Answer::Address(address) => {
                // This plug wants the address before the answer to the request.
                DCFG.change(0x7f << 4, (address as u32) << 4);
                put(0, &[]);
            }
            Answer::Open(open) => {
                put(0, &[]);
                self.open = open;
                self.length = 0;
                self.clear_report();
                // Also when they are open already: the computer starts to count again.
                let endpoint = ACTIVE | INTERRUPT | EVEN | REFUSE_DATA | REPORT as u32;
                DIEPCTL[1].write(if open { endpoint | 1 << 22 } else { 0 });
                DOEPCTL[1].write(if open { endpoint } else { 0 });
                if open {
                    await_report();
                }
            }
            Answer::Again(endpoint) => {
                put(0, &[]);
                let register = if endpoint >> 7 == 1 {
                    DIEPCTL[1]
                } else {
                    DOEPCTL[1]
                };
                register.change(ORDERS, EVEN);
            }
            Answer::Refuse => {
                DIEPCTL[0].change(ORDERS, STALL);
                DOEPCTL[0].change(ORDERS, STALL);
            }
        }
        await_request();
    }

    /// Whether a computer has set the device up.
    pub fn is_open(&self) -> bool {
        self.open
    }

    /// Gives a report to the computer. Says whether the plug took it: not if the computer has not
    /// fetched the last one for a second.
    pub fn send(&mut self, report: &Report) -> bool {
        let mut limit = self.time.limit(FETCH_TIME);
        while !self.works || !self.open || !free() {
            // Requests of the computer go on. It sends no report before it has its answer.
            if self.next() {
                self.clear_report();
            }
            if limit.over() {
                return false;
            }
        }
        put(1, report);
        true
    }

    /// Waits until the computer has fetched the last report, but no longer than a second.
    pub fn finish(&mut self) {
        let mut limit = self.time.limit(FETCH_TIME);
        while self.works && !free() && !limit.over() {
            if self.next() {
                self.clear_report();
            }
        }
    }
}

/// Whether the last report is gone, and there is room for another.
fn free() -> bool {
    DIEPCTL[1].read() & ENABLE == 0 && DTXFSTS[1].read() & 0xffff >= REPORT as u32 / 4
}

/// The answer to a request (USB 2.0, chapter 9.4; HID 1.11, chapter 7.2).
fn decide(request: &[u8; 8], open: bool) -> Answer {
    let [kind, number, low, high, part, ..] = *request;
    match (kind, number) {
        (0x80, 6) if high == 1 => Answer::Data(&DEVICE),
        (0x80, 6) if high == 2 => Answer::Data(&CONFIGURATION),
        (0x81, 6) if high == 0x21 => Answer::Data(&HID),
        (0x81, 6) if high == 0x22 => Answer::Data(&REPORTS),
        (0x00, 5) if low < 128 => Answer::Address(low),
        (0x00, 9) if low < 2 => Answer::Open(low == 1),
        (0x80, 8) => Answer::Data(if open { &[1] } else { &[0] }),
        // The state of the device or of a part of it: nothing to tell.
        (0x80..=0x82, 0) => Answer::Data(&[0, 0]),
        // The end of a stop. No endpoint ever stops, but the computer counts from the start again.
        (0x02, 1) if open && part & 0x7f == 1 => Answer::Again(part),
        (0x02, 1) => Answer::Done,
        // The interface has one setting, and repeats nothing on its own.
        (0x81, 10) => Answer::Data(&[0]),
        (0x01, 11) if low == 0 => Answer::Done,
        (0x21, 10) => Answer::Done,
        _ => Answer::Refuse,
    }
}

fn start(register: Reg) {
    register.change(ORDERS, ENABLE | ACCEPT_DATA);
}

/// Endpoint 0 takes the next request, up to three in a row.
fn await_request() {
    DOEPTSIZ[0].write(3 << 29 | 1 << 19 | 24);
    start(DOEPCTL[0]);
}

fn await_report() {
    DOEPTSIZ[1].write(1 << 19 | REPORT as u32);
    start(DOEPCTL[1]);
}

/// Gives one packet to the plug.
fn put(endpoint: usize, data: &[u8]) {
    DIEPTSIZ[endpoint].write(1 << 19 | data.len() as u32);
    start(DIEPCTL[endpoint]);
    for part in data.chunks(4) {
        let mut word = [0; 4];
        word[..part.len()].copy_from_slice(part);
        FIFO[endpoint].write(u32::from_le_bytes(word));
    }
}

/// Takes a packet of this length out of the plug, all of it, and keeps what there is room for.
fn take(bytes: &mut [u8], length: usize) -> usize {
    for i in 0..length.div_ceil(4) {
        let word = FIFO[0].read().to_le_bytes();
        for (to, from) in bytes.iter_mut().skip(4 * i).zip(word) {
            *to = from;
        }
    }
    length.min(bytes.len())
}
