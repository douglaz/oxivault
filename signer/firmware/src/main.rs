//! What runs on a Coldcard: first the updater, at every start, and then the normal part.
//!
//! The updater decides at once whether it stays: if Cancel is held, if the user asked for it, or if the
//! normal part ended by a mistake last time, on its first screen or later. The normal part runs under a
//! watchdog, and without the calls that install firmware.
#![no_std]
#![no_main]
#![forbid(unsafe_code)]

#[cfg(broken)]
mod broken;
#[cfg_attr(feature = "mk4", path = "mk4/display.rs")]
mod display;
mod keyboard;
mod normal;
#[cfg(not(feature = "trial"))]
mod signer;
mod slot;
#[cfg(feature = "trial")]
mod trial;
mod updating;

use oxivault_signer_core::Model;
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_q as q;
use oxivault_signer_screen::Frame;
use oxivault_signer_updater::{run, Reason, Way};

static FRAME: q::Lend<Frame> = q::Lend::new(Frame::new());
#[cfg(not(feature = "mk4"))]
const MODEL: Model = Model::Q;
#[cfg(feature = "mk4")]
const MODEL: Model = Model::Mk4;

q::start!(main);

fn main(mut machine: q::Machine) -> ! {
    let mark = q::mark();
    // The next start is a new one, however this one ends.
    q::set_mark(q::Mark::None);
    let reason = if mark == q::Mark::Started {
        Some(Reason::Unfinished)
    } else if mark == q::Mark::Update {
        Some(Reason::Asked)
    } else if keyboard::cancel_held(&mut machine.keys, &machine.time) {
        Some(Reason::Held)
    } else {
        None
    };
    let frame = FRAME.take();
    let mut shown = display::Shown::new();
    if let Some(reason) = reason {
        let own = q::own_date();
        let mut updating = updating::Updating::new(machine, shown);
        let way = run(&mut updating, frame, &Secp256k1, MODEL, &own, reason);
        (machine, shown) = updating.end();
        // Clear the updater's stack, including PIN entry, before starting the normal part.
        oxivault_signer_screen::wipe_stack(24);
        if way == Way::Off {
            q::switch_off(&mut machine.display);
        }
    }
    q::set_mark(q::Mark::Started);
    normal::run(machine.guard(), frame, shown)
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    q::reset()
}
