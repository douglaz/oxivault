//! Every way out of this program: another start, and switching off. All of them wipe the inner memory
//! first, with everything that the program ever had in it.

use crate::display::Display;
use crate::power::stay_off;
use crate::reg::AIRCR;
use crate::start::wipe;

/// Starts the chip again, and with it the boot program.
pub fn reset() -> ! {
    // SAFETY: nothing of this program is used after this, and `restart` needs none of its variables.
    unsafe { wipe(restart) }
}

/// Clears the screen and wipes memory before the board handles power.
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
