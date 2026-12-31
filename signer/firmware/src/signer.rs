//! The signer on the hardware: the same screens as in the simulator, with the card, the scanner and the
//! memory of the device.

use crate::normal::Normal;
use oxivault_signer_card::file_error;
use oxivault_signer_core::{Joiner, Signature, WalletKey, MAX_INPUTS, MAX_OUTPUTS};
use oxivault_signer_curve::{Secp256k1, Telling};
use oxivault_signer_q::{Guarded, Lend};
use oxivault_signer_screen::{
    wipe_stack, Device, End, File, FileError, Files, Frame, Memory, Name, Painter, Secret,
    Unpacker, LARGEST, WALLET_FILE,
};

/// The large buffers. `../../q/link.x` puts this variable into the second and third inner memory.
struct Upper {
    joiner: Joiner,
    file: [u8; LARGEST],
    wallet_file: [u8; WALLET_FILE],
}

struct Lower {
    painter: Painter,
    files: Files,
    keys: [WalletKey; MAX_INPUTS + MAX_OUTPUTS],
    signatures: [Signature; MAX_INPUTS],
    unpacker: Unpacker,
}

static UPPER: Lend<Upper> = Lend::new(Upper {
    joiner: Joiner::new(),
    file: [0; LARGEST],
    wallet_file: [0; WALLET_FILE],
});
static LOWER: Lend<Lower> = Lend::new(Lower {
    painter: Painter::new(),
    files: Files::new(),
    keys: [WalletKey::EMPTY; MAX_INPUTS + MAX_OUTPUTS],
    signatures: [Signature::EMPTY; MAX_INPUTS],
    unpacker: Unpacker::new(),
});

/// More of the stack than the core and the curve libraries ever use, in KB. `../../scripts/firmware.py`
/// measures them.
const STACK: usize = 24;

pub fn run(normal: &mut Normal<'_>, frame: &mut Frame) -> End {
    blind(&mut normal.machine);
    wipe_stack(STACK);
    let upper = UPPER.take();
    let lower = LOWER.take();
    let food = normal.food;
    // It earns food for the watchdog with everything that it does.
    let curve = Telling(|| food.earned(OPERATION));
    let memory = Memory {
        file: &mut upper.file,
        wallet_file: &mut upper.wallet_file,
        joiner: &mut upper.joiner,
        painter: &mut lower.painter,
        unpacker: &mut lower.unpacker,
        files: &mut lower.files,
        keys: &mut lower.keys,
        signatures: &mut lower.signatures,
        stack: STACK,
    };
    #[cfg(feature = "mk4")]
    let run = oxivault_signer_screen::run_mk4;
    #[cfg(not(feature = "mk4"))]
    let run = oxivault_signer_screen::run_with_keys;
    run(&curve, normal, frame, memory)
}

#[inline(never)]
fn blind(machine: &mut Guarded) {
    // If the generator does not work, the signer does all the same, and has nothing to say about it.
    if let Some(noise) = machine.noise() {
        Secp256k1.blind(&Secret(noise).0);
    }
}

/// An operation on the curve is worth more than reading a block, so a program that makes keys for ever
/// ends sooner.
const OPERATION: u32 = 100;

impl Device for Normal<'_> {
    fn scan(&mut self) -> bool {
        #[cfg(not(feature = "mk4"))]
        return self.machine.scanner.read(|| self.food.earned(1));
        #[cfg(feature = "mk4")]
        false
    }

    fn stop_scanning(&mut self) {
        #[cfg(not(feature = "mk4"))]
        self.machine.scanner.stop(|| self.food.earned(1));
    }

    fn scanned(&self) -> &[u8] {
        #[cfg(not(feature = "mk4"))]
        return self.machine.scanner.text();
        #[cfg(feature = "mk4")]
        &[]
    }

    fn forget_scan(&mut self) {
        #[cfg(not(feature = "mk4"))]
        self.machine.scanner.forget();
    }

    fn list(&mut self, files: &mut Files) -> Result<(), FileError> {
        let (mut slot, volume) = self.open().map_err(file_error)?;
        oxivault_signer_card::list(&mut slot, &volume, files)
    }

    fn read(&mut self, file: &File, memory: &mut [u8]) -> Result<usize, FileError> {
        let (mut slot, volume) = self.open().map_err(file_error)?;
        oxivault_signer_card::read(&mut slot, &volume, file, memory)
    }

    fn save(&mut self, name: &Name, bytes: &[u8]) -> Result<(), FileError> {
        let (mut slot, volume) = self.open().map_err(file_error)?;
        if slot.card.read_only() {
            return Err(FileError::Locked);
        }
        oxivault_signer_card::save(&mut slot, &volume, name, bytes)
    }
}
