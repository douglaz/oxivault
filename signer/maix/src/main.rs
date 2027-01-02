//! The signer on a Sipeed Maix Cube. The program is the same as on a Coldcard Q, and its pages are those of
//! `../buttons`. Here is what the hardware does for them.
//!
//! The chip has no generator of random numbers that Canaan documents. So new words come from dice only, as on
//! the other devices, and the curve library is not blinded.
#![no_std]
#![no_main]
#![forbid(unsafe_code)]

mod board {
    pub use oxivault_signer_cube::{feed as feed_watchdog, *};
}
mod device;
#[path = "../../specter/src/food.rs"]
mod food;

use board::{Display, Lend, Reset};
use device::Hardware;
use food::Food;
use oxivault_signer_buttons::Cube;
use oxivault_signer_core::{Joiner, MAX_INPUTS, MAX_OUTPUTS, Signature, WalletKey};
use oxivault_signer_curve::Telling;
use oxivault_signer_screen::{
    Face, Files, Frame, LARGEST, Memory, Painter, Unpacker, WALLET_FILE, run, wipe_stack,
};
use oxivault_signer_sight::Sight;

struct Inner {
    file: [u8; LARGEST],
    wallet_file: [u8; WALLET_FILE],
    joiner: Joiner,
    painter: Painter,
    files: Files,
    keys: [WalletKey; MAX_INPUTS + MAX_OUTPUTS],
    signatures: [Signature; MAX_INPUTS],
    unpacker: Unpacker,
    frame: Frame,
    shown: Frame,
    sight: Sight,
}

static INNER: Lend<Inner> = Lend::new(Inner {
    file: [0; LARGEST],
    wallet_file: [0; WALLET_FILE],
    joiner: Joiner::new(),
    painter: Painter::new(),
    files: Files::new(),
    keys: [WalletKey::EMPTY; MAX_INPUTS + MAX_OUTPUTS],
    signatures: [Signature::EMPTY; MAX_INPUTS],
    unpacker: Unpacker::new(),
    frame: Frame::new(),
    shown: Frame::new(),
    sight: Sight::new(),
});

/// More of the stack than the core and the curve libraries ever use, in KB.
const STACK: usize = 64;

/// See the same number for the Specter board. One of 64 bits is several times faster.
const OPERATION: u32 = 100;

board::start!(main);

fn main() -> ! {
    let cause = board::start();
    board::wipe_after_crash();
    // The start cleared general SRAM through the cache. Put those zeros in the underlying memory too.
    board::write_back_all();
    board::stop_the_rest();
    let food = Food::new();
    let inner = INNER.take();
    let mut hardware = Hardware::new(display(), &mut inner.shown, &mut inner.sight, &food);
    let mut face = Cube::new(&mut hardware, &mut inner.frame);
    if let Reset::Crash | Reset::Watchdog = cause {
        let text = "The signer stopped by a mistake. It has forgotten the words.";
        // Whatever the user does, or not, the first page comes next.
        let _ = face.tell(b"Started again", true, text);
    }
    let curve = Telling(|| food.earned(OPERATION));
    let memory = Memory {
        file: &mut inner.file,
        wallet_file: &mut inner.wallet_file,
        joiner: &mut inner.joiner,
        painter: &mut inner.painter,
        unpacker: &mut inner.unpacker,
        files: &mut inner.files,
        keys: &mut inner.keys,
        signatures: &mut inner.signatures,
        stack: STACK,
    };
    wipe_stack(STACK);
    run(&curve, &mut face, memory);
    // The panel keeps its picture without the chip.
    face.wipe();
    board::forget_everything(off)
}

/// A black display.
fn display() -> Display {
    let display = Display::open().and_then(|mut display| display.clear(0).map(|()| display));
    // The watchdog starts everything again.
    display.unwrap_or_else(|| board::hang())
}

/// All memory is as at the start. If the power chip does as it is told, the page is seen for a moment only.
extern "C" fn off() -> ! {
    let food = Food::new();
    let inner = INNER.take();
    let mut hardware = Hardware::new(display(), &mut inner.shown, &mut inner.sight, &food);
    let text = "Everything is forgotten. If this page stays, the power is still on.";
    Cube::new(&mut hardware, &mut inner.frame).note(b"Switched off", false, text, b"");
    board::wait(1_500);
    board::power_off();
    loop {
        board::feed_watchdog();
        board::wait(100);
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    board::crash()
}
