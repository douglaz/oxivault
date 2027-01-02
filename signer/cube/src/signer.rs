//! What only the signer needs: the time, buttons that are held, and an end that leaves nothing in the memory.
//! Without the feature, the trial is compiled from the same code as before.

use core::arch::{asm, global_asm};

use crate::{
    Buttons, GPIOHS, I2C, SYSCTL, camera_off, change, power_register, power_status, read, ticks,
    timer_hz, write,
};

/// Milliseconds since the chip has power. The number begins again after seven weeks.
pub fn millis() -> u32 {
    (ticks() * 1_000 / u64::from(timer_hz())) as u32
}

/// Switches the camera off, and stops the clocks of everything that the signer does not use: the DMA, the neural
/// network's processor with its memory, SPI2, I2S, an I2C, the serial ports, the timers and the OTP. (Canaan,
/// kendryte-standalone-sdk, sysctl.h: `sysctl_clk_en_peri_t`.) Without a clock none of them can move bytes. The
/// camera's input and its I2C have one while the camera is open.
pub fn stop_the_rest() {
    /// GPIO, SPI0, SPI1, I2C0, the pins and the watchdog.
    const USED: u32 = 1 << 5 | 1 << 6 | 1 << 7 | 1 << 13 | 1 << 20 | 1 << 24;
    camera_off();
    change(SYSCTL, 0x2c, 0x2fff_ffff, USED);
}

impl Buttons {
    /// Bits as in [`Buttons::pressed`], for as long as the buttons are down.
    pub fn held(&self) -> u32 {
        self.stable
    }

    /// Whatever is down now went down before the user could see the page, so it is no press.
    pub fn ignore_held(&mut self) {
        self.sample = !read(GPIOHS, 0) & 7;
        self.stable = self.sample;
    }
}

global_asm!(include_str!("end.s"));

unsafe extern "C" {
    static __wipe_start: u64;
    static __variables_end: u64;
    static __stack_end: u64;
    fn write_back(from: usize, to: usize);
    fn wipe_and_go_on(then: extern "C" fn() -> !) -> !;
    fn wipe_and_restart() -> !;
}

/// Gives the memory itself all that the cache has, for the general memory behind the program. Nobody says whether
/// the cache does this for every write, and what it keeps for itself is lost in a restart. Then a loader finds
/// what was there before, also if the program has wiped it.
pub fn write_back_all() {
    copy_past_the_cache(&raw const __wipe_start, &raw const __stack_end as usize);
}

/// The same for the variables and so many KB of the stack, which is all that the program writes.
pub fn write_back_used(stack: usize) {
    copy_past_the_cache(&raw const __wipe_start, &raw const __variables_end as usize);
    let end = &raw const __stack_end;
    copy_past_the_cache(end.wrapping_byte_sub(stack * 1024), end as usize);
}

fn copy_past_the_cache(from: *const u64, to: usize) {
    // SAFETY: both ends are multiples of 8 in the general memory. Each word goes to the place that it came from,
    // so no value changes, for the program or for anybody else: the second core sleeps, and nobody uses the DMA,
    // which has no clock.
    unsafe { write_back(from as usize, to) }
}

/// From now on a crash wipes the memory before it restarts the chip, and not only the start behind it. If the
/// user holds Next meanwhile, that start may never come: its pin is the one that calls the chip's own loader.
pub fn wipe_after_crash() {
    // SAFETY: the address is a multiple of 4, and what runs there uses no stack and never returns.
    unsafe { asm!("csrw mtvec, {}", in(reg) wipe_and_restart as *const () as usize) }
}

/// Overwrites all general memory behind the program, through the cache and past it, and the registers. Then
/// `then` begins with an empty stack.
pub fn forget_everything(then: extern "C" fn() -> !) -> ! {
    // SAFETY: nothing after this uses the stack or a variable of the program before.
    unsafe { wipe_and_go_on(then) }
}

/// Asks the power chip to switch off all of its outputs but the one of its own clock (X-Powers, AXP173
/// datasheet 1.12, register 32H, bit 7). One of them enables the 5 V of the module (Sipeed, schematic of the
/// Maix Cube 2757, net EXTEN), so the memory and the display lose their power. If the chip does not obey,
/// this returns.
pub fn power_off() {
    const SHUTDOWN: u32 = 0x32;
    if power_status().is_some()
        && let Some(before) = power_register(SHUTDOWN)
    {
        write(I2C, 0x10, SHUTDOWN);
        write(I2C, 0x10, 0x200 | 0x80 | u32::from(before));
    }
}
