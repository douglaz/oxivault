#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

use core::arch::{asm, global_asm};

pub mod card;
mod display;

pub use display::Display;
#[cfg(feature = "signer")]
mod camera;
#[cfg(feature = "signer")]
#[path = "../../q/src/lend.rs"]
mod lend;
#[cfg(feature = "signer")]
mod signer;
#[cfg(feature = "signer")]
pub use {
    camera::{Camera, HEIGHT, WIDTH, camera_off},
    lend::Lend,
    signer::{
        forget_everything, millis, power_off, stop_the_rest, wipe_after_crash, write_back_all,
        write_back_used,
    },
};

global_asm!(include_str!("start.s"));

const SYSCTL: usize = 0x5044_0000;
const GPIOHS: usize = 0x3800_1000;
const FPIOA: usize = 0x502b_0000;
const WDT: usize = 0x5040_0000;
const I2C: usize = 0x5028_0000;
const SPI0: usize = 0x5200_0000;
const SPI1: usize = 0x5300_0000;

#[macro_export]
macro_rules! start {
    ($main:path) => {
        #[unsafe(no_mangle)]
        extern "C" fn program() -> ! {
            let main: fn() -> ! = $main;
            main()
        }
    };
}

#[derive(Clone, Copy)]
pub enum Reset {
    Power,
    Watchdog,
    Crash,
}

pub fn start() -> Reset {
    let flags = read(SYSCTL, 0x60);
    write(SYSCTL, 0x60, 1);
    // FPIOA, GPIO, SPI0/SPI1, I2C0 and WDT0.
    change(
        SYSCTL,
        0x2c,
        0,
        (1 << 24) | (1 << 20) | (1 << 13) | (1 << 7) | (1 << 6) | (1 << 5),
    );
    change(SYSCTL, 0x3c, 0xffff, 0);
    change(SYSCTL, 0x50, 0xff, 0);
    // TOP is a power of two in watchdog clocks, starting at 2^16.
    let watchdog_hz = read(SYSCTL, 4) / 2;
    let top = (u32::BITS - (2 * watchdog_hz - 1).leading_zeros())
        .saturating_sub(16)
        .min(15);
    write(WDT, 4, (top << 4) | top);
    feed();
    write(WDT, 0, 1);
    if flags & (1 << 4) != 0 {
        Reset::Crash
    } else if flags & (1 << 2) != 0 {
        Reset::Watchdog
    } else {
        Reset::Power
    }
}

pub fn feed() {
    write(WDT, 0x0c, 0x76);
}

pub fn crash() -> ! {
    // The trap writes the soft-reset strobe before touching any stack.
    unsafe { asm!("unimp", options(noreturn)) }
}

fn pll0_hz() -> u32 {
    let pll = read(SYSCTL, 8);
    let reference = u64::from(read(SYSCTL, 4));
    if pll & (1 << 23) != 0 {
        return reference as u32;
    }
    let mul = u64::from(((pll >> 4) & 63) + 1);
    let div = u64::from((pll & 15) + 1) * u64::from(((pll >> 10) & 15) + 1);
    (reference * mul / div) as u32
}

fn spi_clock(base: usize) -> u32 {
    let index = u32::from(base == SPI1);
    if read(SYSCTL, 0x58) & (1 << (16 + index)) != 0 {
        return pll0_hz();
    }
    let threshold = (read(SYSCTL, 0x3c) >> (8 * index)) & 255;
    pll0_hz() / (2 * (threshold + 1))
}

fn timer_hz() -> u32 {
    let select = read(SYSCTL, 0x20);
    let aclk = if select & 1 == 0 {
        read(SYSCTL, 4)
    } else {
        pll0_hz() / (2 << ((select >> 1) & 3))
    };
    // The K210 CLINT runs at one fiftieth of ACLK.
    aclk / 50
}

fn ticks_for(milliseconds: u32) -> u64 {
    (u64::from(milliseconds) * u64::from(timer_hz())).div_ceil(1_000)
}

fn ticks() -> u64 {
    // CLINT mtime is a naturally aligned 64-bit timer on the K210.
    unsafe { core::ptr::read_volatile(0x0200_bff8 as *const u64) }
}

struct Deadline {
    start: u64,
    limit: u64,
}

impl Deadline {
    fn after(milliseconds: u32) -> Self {
        Self {
            start: ticks(),
            limit: ticks_for(milliseconds),
        }
    }

    fn pending(&self) -> bool {
        ticks().wrapping_sub(self.start) < self.limit
    }
}

pub fn wait(milliseconds: u32) {
    let deadline = Deadline::after(milliseconds);
    while deadline.pending() {
        let cycles: u64;
        // Step the busy wait in short CPU intervals so the CLINT bus stays free.
        unsafe { asm!("rdcycle {0}", out(reg) cycles, options(nomem, nostack)) };
        loop {
            let now: u64;
            unsafe { asm!("rdcycle {0}", out(reg) now, options(nomem, nostack)) };
            if now.wrapping_sub(cycles) >= 2_048 {
                break;
            }
        }
    }
}

pub fn hang() -> ! {
    loop {
        core::hint::spin_loop();
    }
}

pub struct Buttons {
    sample: u32,
    stable: u32,
    changed: u64,
    debounce: u64,
}

impl Buttons {
    pub fn open() -> Self {
        for (line, pad) in [10, 16, 11].into_iter().enumerate() {
            pin(pad, 24 + line as u32, 0x0011_0000);
        }
        change(GPIOHS, 0x08, 7, 0);
        change(GPIOHS, 0x04, 0, 7);
        Self {
            sample: 0,
            stable: 0,
            changed: ticks(),
            debounce: ticks_for(20),
        }
    }

    /// Bits 0, 1 and 2 correspond to Enter, Next and Previous.
    pub fn pressed(&mut self) -> u32 {
        let sample = !read(GPIOHS, 0) & 7;
        let now = ticks();
        if sample != self.sample {
            self.sample = sample;
            self.changed = now;
        }
        if now.wrapping_sub(self.changed) < self.debounce {
            return 0;
        }
        let pressed = sample & !self.stable;
        self.stable = sample;
        pressed
    }
}

pub fn power_status() -> Option<(u8, u16)> {
    pin(30, 126, 0x0099_1000);
    pin(31, 127, 0x0099_1000);
    i2c_open(I2C, 0x34, 8);
    let status = power_register(0)?;
    let high = u16::from(power_register(0x78)?);
    let low = u16::from(power_register(0x79)? & 15);
    Some((status, ((high << 4) | low) * 11 / 10))
}

fn power_register(register: u32) -> Option<u8> {
    read(I2C, 0x54);
    write(I2C, 0x10, register);
    write(I2C, 0x10, 0x700);
    i2c_reply(I2C)
}

/// `shift` is where the divider of this controller is in its register.
fn i2c_open(base: usize, address: u32, shift: u32) {
    write(base, 0x6c, 0);
    write(base, 0, 0x63);
    write(base, 4, address);
    let threshold = (read(SYSCTL, 0x4c) >> shift) & 255;
    let half_period = (pll0_hz() / (2 * (threshold + 1))).div_ceil(200_000).max(8);
    write(base, 0x14, half_period);
    write(base, 0x18, half_period);
    write(base, 0x6c, 1);
}

fn i2c_reply(base: usize) -> Option<u8> {
    i2c_ready(base, |state| state & 8 != 0)?;
    Some(read(base, 0x10) as u8)
}

fn i2c_ready(base: usize, ready: impl Fn(u32) -> bool) -> Option<()> {
    let deadline = Deadline::after(50);
    while deadline.pending() {
        if read(base, 0x80) != 0 {
            return None;
        }
        if ready(read(base, 0x70)) {
            return Some(());
        }
    }
    None
}

fn pin(pad: usize, function: u32, electrical: u32) {
    write(FPIOA, pad * 4, function | electrical);
}

fn output(pad: usize, line: u32, high: bool) {
    pin(pad, 24 + line, 0x0000_1f00);
    gpio(line, high);
    change(GPIOHS, 8, 0, 1 << line);
}

fn gpio(line: u32, high: bool) {
    change(GPIOHS, 0x0c, 1 << line, u32::from(high) << line);
}

fn spi_init(base: usize, divider: u32, frame: u32, format: u32) {
    write(base, 8, 0);
    write(base, 0x10, 0);
    write(base, 0, ((frame - 1) << 16) | (format << 21) | 0x100);
    write(base, 0xf4, 0);
    write(base, 0x14, divider.max(2) & !1);
}

fn retry(mut ready: impl FnMut() -> bool) -> bool {
    if ready() {
        return true;
    }
    let deadline = Deadline::after(20);
    while deadline.pending() {
        if ready() {
            return true;
        }
    }
    false
}

fn change(base: usize, offset: usize, clear: u32, set: u32) {
    write(base, offset, (read(base, offset) & !clear) | set);
}

fn read(base: usize, offset: usize) -> u32 {
    // All callers use aligned 32-bit registers of this board.
    unsafe { core::ptr::read_volatile((base + offset) as *const u32) }
}

fn write(base: usize, offset: usize, value: u32) {
    // The trial has no executable code in peripherals or access to flash and OTP.
    let limit = match base {
        SYSCTL => 0x6c,
        GPIOHS => 0x44,
        FPIOA => 0xc0,
        WDT => 0x18,
        I2C => 0xa4,
        #[cfg(feature = "signer")]
        camera::WIRES => 0xa4,
        #[cfg(feature = "signer")]
        camera::DVP => 0x2c,
        SPI0 | SPI1 => 0x11c,
        _ => crash(),
    };
    if offset >= limit || !offset.is_multiple_of(4) {
        crash();
    }
    unsafe { core::ptr::write_volatile((base + offset) as *mut u32, value) };
}
