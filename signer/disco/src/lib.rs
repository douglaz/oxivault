#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

use core::{
    arch::{asm, global_asm},
    sync::atomic::{AtomicU32, Ordering},
};

pub mod card;
pub mod display;
#[path = "../../q/src/lend.rs"]
mod lend;
mod panels;
pub mod scanner;
pub mod touch;

pub use lend::Lend;

global_asm!(include_str!("start.s"), options(raw));

const RCC: usize = 0x4002_3800;
const PWR: usize = 0x4000_7000;
const GPIO: usize = 0x4002_0000;
const IWDG: usize = 0x4000_3000;
const SYSTICK: usize = 0xE000_E010;
const RESET_NOTE: usize = 0x4002_4000;
const CRASH: u32 = 0x4352_4153;
const WATCHDOG: u32 = 0x5744_4F47;
const OFF: u32 = 0x4F46_4600;
static MILLIS: AtomicU32 = AtomicU32::new(0);

unsafe extern "C" {
    fn program() -> !;
}

/// Names the program that begins when the clocks and the watchdog run.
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
pub enum ResetCause {
    Power,
    Watchdog,
    Crash,
    /// The last program came to its end, by [`switch_off`].
    Off,
}

pub fn reset_cause() -> ResetCause {
    match read(RESET_NOTE + 4) {
        CRASH => ResetCause::Crash,
        WATCHDOG => ResetCause::Watchdog,
        OFF => ResetCause::Off,
        _ => ResetCause::Power,
    }
}

#[unsafe(no_mangle)]
extern "C" fn start() -> ! {
    protect_flash();
    // Enable backup SRAM and allow a reset reason across software and watchdog resets.
    change(RCC + 0x30, 0, 1 << 18);
    change(RCC + 0x40, 0, 1 << 28);
    change(PWR, 0, 1 << 8);
    let note = read(RESET_NOTE);
    let cause = if note == CRASH || note == OFF {
        note
    } else if note == WATCHDOG || read(RCC + 0x74) & (1 << 29) != 0 {
        WATCHDOG
    } else {
        0
    };
    write(RESET_NOTE, 0);
    write(RESET_NOTE + 4, cause);
    change(RCC + 0x74, 0, 1 << 24);
    clocks();
    // SAFETY: the binary defines the C entry with no arguments and no return.
    unsafe { program() }
}

/// Memory protection. Nothing can write to the flash, and nothing outside it is a program.
fn protect_flash() {
    const MPU: usize = 0xE000_ED90;
    for (index, address, power, attributes) in [
        (0, 0x0000_0000, 21, 0x1602_0000), // flash alias, read only, never execute
        (1, 0x0800_0000, 21, 0x0602_0000), // flash, read only
        (2, 0x4002_3C00, 10, 0x1005_0000), // flash controller
        (3, 0x1FFE_0000, 17, 0x1005_0000), // both banks' option bytes and OTP
        (4, 0x4247_8000, 15, 0x1005_0000), // flash-controller bit-band alias
        (5, 0x1000_0000, 16, 0x1302_0000), // stack
        (6, 0x2000_0000, 19, 0x1302_0000), // variables
        // At this address the core takes memory for a device, and refuses words on odd addresses.
        (7, 0xC000_0000, 24, 0x1308_0000), // outer memory, normal and without a cache
    ] {
        write(MPU + 8, index);
        write(MPU + 12, address);
        write(MPU + 16, attributes | ((power - 1) << 1) | 1);
    }
    write(MPU + 4, 7); // Enable, with the architectural background map for other privileged accesses.
    // SAFETY: the MPU configuration must take effect before executing the next memory access.
    unsafe { asm!("dsb", "isb", options(nostack, preserves_flags)) };
}

fn clocks() {
    write(SYSTICK + 4, 15_999);
    write(SYSTICK + 8, 0);
    write(SYSTICK, 7);
    // SAFETY: the reset stack and vector table are installed and all device IRQs remain disabled.
    unsafe { asm!("cpsie i", options(nostack, preserves_flags)) };

    start_watchdog();

    // HSI 16 MHz. Main PLL 336 MHz, /2 to the core and /7 to SDIO and RNG.
    change(PWR, 3 << 14, 3 << 14);
    write(RCC + 4, 16 | (336 << 6) | (7 << 24) | (2 << 28)); // PLLR is not used, but 0 and 1 are wrong.
    write(RCC + 8, (5 << 10) | (4 << 13)); // AHB /1, APB1 /4, APB2 /2.
    change(RCC, 0, (1 << 16) | (1 << 24));
    if !wait(RCC, 1 << 25, 1 << 25, 100) || !wait(RCC, 1 << 17, 1 << 17, 100) {
        fatal();
    }
    change(RCC + 8, 3, 2);
    // For the clock transition itself use a bounded number of reads.
    if !(0..4096).any(|_| read(RCC + 8) & 12 == 8) {
        fatal();
    }
    write(SYSTICK + 4, 167_999);
    write(SYSTICK + 8, 0);
    change(RCC + 0x30, 0, 0x1FF);
    change(RCC + 0x34, 0, 1 << 6);
    change(RCC + 0x38, 0, 1);
}

fn start_watchdog() {
    // This starts its clock too. Whatever is waited for from here on, it ends.
    write(IWDG, 0xCCCC);
    write(IWDG, 0x5555);
    write(IWDG + 4, 4); // LSI /64, about 4 s at 32 kHz.
    write(IWDG + 8, 1999);
    if !wait(IWDG + 12, 3, 0, 100) {
        fatal();
    }
    feed_watchdog();
}

pub fn feed_watchdog() {
    write(IWDG, 0xAAAA);
}

pub fn test_watchdog() -> ! {
    write(RESET_NOTE, WATCHDOG);
    fatal()
}

/// Forgets everything. The start wipes all memory, and then the program can say that it has ended.
pub fn switch_off() -> ! {
    write(RESET_NOTE, OFF);
    restart()
}

pub fn crash_now() -> ! {
    // SAFETY: this enters the fault handler, on purpose, and nothing after it runs.
    unsafe { asm!("udf #0", options(noreturn, nostack)) }
}

#[unsafe(no_mangle)]
extern "C" fn crash() -> ! {
    write(RESET_NOTE, CRASH);
    write(RESET_NOTE + 8, read(0xE000_ED28));
    restart()
}

fn restart() -> ! {
    write(0xE000_ED0C, 0x05FA_0004);
    fatal()
}

/// Does nothing any more, so the watchdog starts everything again.
pub fn fatal() -> ! {
    loop {
        idle();
    }
}

pub fn idle() {
    // SAFETY: wait does not change registers or memory. SysTick continues to interrupt.
    unsafe { asm!("wfi", options(nostack, preserves_flags)) }
}

#[unsafe(no_mangle)]
extern "C" fn Tick() {
    MILLIS.fetch_add(1, Ordering::Relaxed);
}

pub fn millis() -> u32 {
    MILLIS.load(Ordering::Relaxed)
}

pub fn delay(ms: u32) {
    let since = millis();
    while millis().wrapping_sub(since) < ms {
        idle();
    }
}

fn wait(address: usize, mask: u32, value: u32, ms: u32) -> bool {
    let since = millis();
    loop {
        if read(address) & mask == value {
            return true;
        }
        if millis().wrapping_sub(since) >= ms {
            return false;
        }
    }
}

pub fn revision() -> u16 {
    (read(0xE004_2000) >> 16) as u16
}

/// Words of the generator, unless it has a fault or says the same twice.
pub fn random() -> Option<[u32; 8]> {
    const RNG: usize = 0x5006_0800;
    write(RNG, 4);
    let next = || {
        let since = millis();
        while millis().wrapping_sub(since) < 50 {
            let status = read(RNG + 4);
            if status & 0x66 != 0 {
                return None;
            }
            if status & 1 != 0 {
                return Some(read(RNG + 8));
            }
        }
        None
    };
    let words = (|| {
        let mut last = next()?;
        let mut words = [0; 8];
        for word in &mut words {
            *word = next()?;
            if *word == last {
                return None;
            }
            last = *word;
        }
        Some(words)
    })();
    write(RNG, 0);
    words
}

fn gpio(port: usize, pin: u32, mode: u32, alternate: u32, open_drain: bool, pull: u32) {
    let base = GPIO + port * 0x400;
    let shift = (pin % 8) * 4;
    change(
        base + 0x20 + (pin as usize / 8) * 4,
        15 << shift,
        alternate << shift,
    );
    change(base + 4, 1 << pin, (open_drain as u32) << pin);
    let shift = pin * 2;
    change(base + 8, 3 << shift, 2 << shift);
    change(base + 12, 3 << shift, pull << shift);
    change(base, 3 << shift, mode << shift);
}

fn change(address: usize, clear: u32, set: u32) {
    write(address, (read(address) & !clear) | set);
}

fn read(address: usize) -> u32 {
    // SAFETY: callers in this crate supply aligned MMIO addresses from RM0386.
    unsafe { core::ptr::read_volatile(address as *const u32) }
}

fn write(address: usize, value: u32) {
    // SAFETY: callers in this crate supply aligned MMIO addresses from RM0386.
    unsafe { core::ptr::write_volatile(address as *mut u32, value) }
}
