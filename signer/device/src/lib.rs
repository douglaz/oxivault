//! The core as firmware would call it. The core's own library has no code for what is generic over the
//! curve, so `../scripts/builds.sh` compiles and measures this. Nobody runs it.
#![no_std]

use oxivault_signer_core::{
    Answer, Key, Master, Page, PrivateKey, Psbt, Refusal, Review, Session, Signature, WalletKey,
};

#[cfg(feature = "whole")]
use oxivault_signer_curve::Secp256k1 as Library;

/// A curve from outside, which leaves out the size of the library.
#[cfg(not(feature = "whole"))]
struct Library;

#[cfg(not(feature = "whole"))]
mod outside {
    extern "Rust" {
        pub fn public_key(secret: &[u8; 32]) -> Option<[u8; 33]>;
        pub fn tweak_public(key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]>;
        pub fn negate(secret: &[u8; 32]) -> Option<[u8; 32]>;
        pub fn add(secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]>;
        pub fn sign_schnorr(secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]>;
        pub fn verify_schnorr(key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool;
        pub fn sign(secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]>;
        pub fn verify(public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool;
    }
}

#[cfg(not(feature = "whole"))]
impl oxivault_signer_core::Curve for Library {
    // SAFETY: nothing defines these functions, so nothing that calls them can be linked and run.
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        unsafe { outside::public_key(secret) }
    }
    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]> {
        unsafe { outside::tweak_public(key, tweak) }
    }
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        unsafe { outside::negate(secret) }
    }
    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        unsafe { outside::add(secret, tweak) }
    }
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        unsafe { outside::sign(secret, digest) }
    }
    fn verify(&self, public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        unsafe { outside::verify(public_key, digest, signature) }
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        unsafe { outside::sign_schnorr(secret, digest) }
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        unsafe { outside::verify_schnorr(key, digest, signature) }
    }
}

#[no_mangle]
pub fn device_wallet(words: &[u8], passphrase: &[u8]) -> Result<Master, Refusal> {
    Master::from_words(&Library, words, passphrase)
}

#[no_mangle]
pub fn device_account(master: &Master, number: u32) -> Result<PrivateKey, Refusal> {
    master.account(&Library, false, number)
}

#[cfg(not(feature = "whole"))]
#[no_mangle]
pub fn device_taproot(secret: &[u8; 32]) -> Option<[u8; 34]> {
    oxivault_signer_core::taproot_script(&Library, secret)
}

/// The user's part is outside: `ask` shows the page of the session and waits
/// for a key.
#[no_mangle]
pub fn device_sign(
    master: &Master,
    file: &[u8],
    keys: &mut [WalletKey],
    ask: fn(&Session<'_>) -> Key,
    signatures: &mut [Signature],
    out: &mut [u8],
) -> Result<usize, Refusal> {
    let review = Review::new(&Library, master, Psbt::parse(file)?, keys)?;
    let mut session = Session::new(review)?;
    loop {
        let key = ask(&session);
        session = match session.press(key) {
            Answer::Reading(session) => session,
            Answer::Approved(request) => return request.sign(&Library, signatures, out),
            Answer::Cancelled => return Err(Refusal::Rejected),
        };
    }
}

/// What the display asks for.
#[no_mangle]
pub fn device_page(session: &Session<'_>) -> Result<Page, Refusal> {
    session.page()
}

/// All screens, from the seed words to the signed file. The hardware is what firmware has to add.
#[cfg(feature = "whole")]
mod whole {
    use core::hint::black_box;
    use oxivault_signer_screen::{
        run_with_keys, Device, End, Event, File, FileError, Files, Frame, Memory, Name, Off,
        Painter, Panel, Unpacker,
    };

    /// It does nothing, but the compiler does not know that.
    struct Hardware;

    impl Panel for Hardware {
        fn show(&mut self, frame: &Frame) {
            black_box(frame);
        }
        fn wait(&mut self) -> Result<Event, Off> {
            black_box(Ok(Event::Tick))
        }
    }

    impl Device for Hardware {
        fn scanned(&self) -> &[u8] {
            black_box(&[])
        }
        fn scan(&mut self) -> bool {
            black_box(true)
        }
        fn stop_scanning(&mut self) {}
        fn forget_scan(&mut self) {}
        fn list(&mut self, files: &mut Files) -> Result<(), FileError> {
            black_box(files);
            black_box(Ok(()))
        }
        fn read(&mut self, file: &File, memory: &mut [u8]) -> Result<usize, FileError> {
            black_box((file, memory));
            black_box(Ok(0))
        }
        fn save(&mut self, name: &Name, bytes: &[u8]) -> Result<(), FileError> {
            black_box((name, bytes));
            black_box(Ok(()))
        }
    }

    #[no_mangle]
    pub fn device_run(frame: &mut Frame, memory: Memory<'_>) -> End {
        run_with_keys(&super::Library, &mut Hardware, frame, memory)
    }

    /// What firmware has to lend beside the files, to see how large it is.
    #[no_mangle]
    pub static DEVICE_MEMORY: [usize; 3] = [
        core::mem::size_of::<Frame>(),
        core::mem::size_of::<Painter>(),
        core::mem::size_of::<Unpacker>(),
    ];
}

#[cfg(feature = "whole")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
