//! Every way out of this program: another start, and switching off. All of them wipe the inner memory
//! first, with everything that the program ever had in it.

use crate::boot;
use crate::display::Display;
use crate::keys::{Power, Source};
use crate::noise;
use crate::reg::AIRCR;
use crate::start::wipe;
use crate::time::Time;
use crate::watchdog::Watchdog;

/// Starts the chip again, and with it the boot program.
pub fn reset() -> ! {
    // SAFETY: nothing of this program is used after this, and `restart` needs none of its variables.
    unsafe { wipe(restart) }
}

/// Switches the device off.
///
/// On batteries the boot program cuts the power, after it has waited for words from the generator of random
/// numbers. If none come, the watchdog resets the chip, and maybe that wakes the generator up.
///
/// On a cable the boot program cannot cut the power, and would only stand still. So this program stays, with a
/// dark display and an empty memory. It goes on when the power button is pressed, or when the cable is
/// pulled out.
pub fn switch_off(display: &mut Display) -> ! {
    display.dark();
    // SAFETY: as in `reset`. What `stay_off` needs, it finds in registers.
    unsafe { wipe(stay_off) }
}

pub(crate) extern "C" fn restart() -> ! {
    AIRCR.write(0x05fa_0004);
    loop {
        core::hint::spin_loop();
    }
}

extern "C" fn stay_off() -> ! {
    /// How often this looks, in microseconds.
    const LOOK: u32 = 20_000;
    let time = Time::start();
    let power = Power::start();
    // The button that has switched the device off may still be down.
    let mut let_go = false;
    loop {
        if power.source() == Source::Batteries {
            // Whatever ran before, the updater too, which has no watchdog.
            noise::start(&time);
            Watchdog::start(&time);
            boot::power_off();
        }
        Watchdog::feed_if_running();
        time.wait(LOOK);
        if !power.pressed() {
            let_go = true;
        } else if let_go {
            restart();
        }
    }
}
