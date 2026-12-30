//! The signer on a Specter DIY board. The program is the same as on a Coldcard Q, and its pages are those of
//! `../touch`. Here is what the hardware does for them.
#![no_std]
#![no_main]
#![forbid(unsafe_code)]

mod device;
mod food;

use device::{Hardware, LONGEST_CODE};
use food::Food;
use oxivault_signer_core::{Joiner, MAX_INPUTS, MAX_OUTPUTS, Signature, WalletKey};
use oxivault_signer_curve::{Secp256k1, Telling};
use oxivault_signer_disco::{self as board, Lend, ResetCause, display::Display, touch};
use oxivault_signer_screen::{Face, Files, LARGEST, Memory, Painter, Unpacker, WALLET_FILE, run};
use oxivault_signer_touch::Touch;

/// The outer memory, beside the picture: the parts that are scanned, and later the signed file. Everything
/// else, and first of all the file that the core reads, stays inside the chip.
static OUTER: Lend<Joiner> = Lend::new(Joiner::new());

struct Inner {
    file: [u8; LARGEST],
    wallet_file: [u8; WALLET_FILE],
    painter: Painter,
    files: Files,
    keys: [WalletKey; MAX_INPUTS + MAX_OUTPUTS],
    signatures: [Signature; MAX_INPUTS],
    unpacker: Unpacker,
    code: [u8; LONGEST_CODE],
}

static INNER: Lend<Inner> = Lend::new(Inner {
    file: [0; LARGEST],
    wallet_file: [0; WALLET_FILE],
    painter: Painter::new(),
    files: Files::new(),
    keys: [WalletKey::EMPTY; MAX_INPUTS + MAX_OUTPUTS],
    signatures: [Signature::EMPTY; MAX_INPUTS],
    unpacker: Unpacker::new(),
    code: [0; LONGEST_CODE],
});

/// More of the stack than the core and the curve libraries ever use, in KB.
const STACK: usize = 24;

/// An operation on the curve is worth more than reading a block, so a program that makes keys for ever
/// ends sooner.
const OPERATION: u32 = 100;

board::start!(main);

fn main() -> ! {
    let Ok(display) = Display::start() else {
        // The watchdog starts everything again.
        board::fatal()
    };
    let food = Food::new();
    let inner = INNER.take();
    let mut hardware = Hardware::new(display, &food, &mut inner.code);
    let cause = board::reset_cause();
    if let ResetCause::Off = cause {
        let text = "Everything is forgotten. Now you can pull the cable.";
        Touch::new(&mut hardware).note(b"Switched off", false, text);
        rest()
    }
    let Ok(chip) = touch::Touch::start() else {
        let text = "It does not answer. Pull the cable and plug it in again.";
        Touch::new(&mut hardware).note(b"The touch screen", true, text);
        rest()
    };
    hardware.touch = Some(chip);
    blind();
    oxivault_signer_screen::wipe_stack(STACK);
    let mut face = Touch::new(&mut hardware);
    if let ResetCause::Crash | ResetCause::Watchdog = cause {
        let text = "The signer stopped by a mistake. It has forgotten the words.";
        // Whatever the user does, or not, the first page comes next.
        let _ = face.tell(b"Started again", true, text);
    }
    inner.painter.hurry();
    let curve = Telling(|| food.earned(OPERATION));
    let memory = Memory {
        file: &mut inner.file,
        wallet_file: &mut inner.wallet_file,
        joiner: OUTER.take(),
        painter: &mut inner.painter,
        unpacker: &mut inner.unpacker,
        files: &mut inner.files,
        keys: &mut inner.keys,
        signatures: &mut inner.signatures,
        stack: STACK,
    };
    run(&curve, &mut face, memory);
    board::switch_off()
}

#[inline(never)]
fn blind() {
    use oxivault_signer_screen::Secret;

    // If the generator does not work, the signer does all the same, and has nothing to say about it.
    if let Some(noise) = board::random() {
        let noise = Secret(noise);
        let mut bytes = Secret([0; 32]);
        for (place, word) in bytes
            .0
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(noise.0.iter())
        {
            *place = word.to_le_bytes();
        }
        Secp256k1.blind(&bytes.0);
    }
}

/// The page stays. There is nothing left to do, and nothing to watch.
fn rest() -> ! {
    loop {
        board::feed_watchdog();
        board::idle();
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    board::crash_now()
}
