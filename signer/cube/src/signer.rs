//! What only the signer needs: the time, buttons that are held, and an end that leaves nothing in the memory.
//! Without the feature, the trial is compiled from the same code as before.

use core::arch::{asm, global_asm};

use crate::{
    Buttons, GPIOHS, I2C, SYSCTL, change, power_register, power_status, read, ticks, timer_hz,
    write,
};

/// Milliseconds since the chip has power. The number begins again after seven weeks.
pub fn millis() -> u32 {
    (ticks() * 1_000 / u64::from(timer_hz())) as u32
}

/// Stops the clocks of everything that the signer does not use: the DMA, the camera's input, the neural
/// network's processor with its memory, SPI2, I2S, the other I2C, the serial ports, the timers and the OTP.
/// (Canaan, kendryte-standalone-sdk, sysctl.h: `sysctl_clk_en_peri_t`.) Without a clock none of them can move
/// bytes.
pub fn stop_the_rest() {
    /// GPIO, SPI0, SPI1, I2C0, the pins and the watchdog.
    const USED: u32 = 1 << 5 | 1 << 6 | 1 << 7 | 1 << 13 | 1 << 20 | 1 << 24;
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
    fn wipe_and_go_on(then: extern "C" fn() -> !) -> !;
    fn wipe_and_restart() -> !;
}

/// From now on a crash wipes the memory before it restarts the chip, and not only the start behind it. If the
/// user holds Next meanwhile, that start may never come: its pin is the one that calls the chip's own loader.
pub fn wipe_after_crash() {
    // SAFETY: the address is a multiple of 4, and what runs there uses no stack and never returns.
    unsafe { asm!("csrw mtvec, {}", in(reg) wipe_and_restart as *const () as usize) }
}

/// Overwrites all general memory behind the program, and the registers. Then `then` begins with an empty stack.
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
