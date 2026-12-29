//! Runs the hashes for keys with inputs that valgrind takes for uninitialized memory. Memcheck then
//! reports every branch and every memory index that depends on them. `scripts/secrets.sh` runs this,
//! and runs it again with the argument `leak` to see that a leak is reported.
//!
//! The idea is Adam Langley's `ctgrind`. It says something about this one build, for the inputs of
//! this one run, and nothing about how long a multiplication or an addition takes.

use std::arch::asm;
use std::hint::black_box;

use oxivault_signer_core as core;

/// Requests to memcheck, from valgrind's `memcheck.h`.
const MAKE_UNDEFINED: u64 = 0x4d43_0001;
const MAKE_DEFINED: u64 = 0x4d43_0002;

/// Asks memcheck for something about these bytes. Without valgrind this does nothing.
fn request(kind: u64, bytes: &mut [u8]) {
    let arguments = [kind, bytes.as_mut_ptr() as u64, bytes.len() as u64, 0, 0, 0];
    // SAFETY: this is the sequence that valgrind looks for. It changes no register but rdx.
    unsafe {
        asm!(
            "rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
            in("rax") arguments.as_ptr(),
            inout("rdx") 0u64 => _,
            // `rol` leaves rdi as it was after 128 places.
            inout("rdi") 0u64 => _,
        );
    }
}

fn secret<const N: usize>(byte: u8) -> [u8; N] {
    let mut bytes = [byte; N];
    request(MAKE_UNDEFINED, &mut bytes);
    black_box(bytes)
}

/// The result may be looked at.
fn show(what: &str, mut result: [u8; 64]) {
    request(MAKE_DEFINED, &mut result);
    println!("{what}: {:02x}{:02x}...", result[0], result[1]);
}

/// Keep both scalars and the tweak tainted across the curve boundary. The parity
/// byte is public. This tests control flow in the core, independently of the C library.
struct Parity(u8);

impl core::Curve for Parity {
    fn public_key(&self, scalar: &[u8; 32]) -> Option<[u8; 33]> {
        let mut point = [self.0; 33];
        point[1..].copy_from_slice(black_box(scalar));
        Some(point)
    }

    fn tweak_public(&self, _: &[u8; 33], _: &[u8; 32]) -> Option<[u8; 33]> {
        None
    }
    fn negate(&self, scalar: &[u8; 32]) -> Option<[u8; 32]> {
        Some(black_box(*scalar))
    }

    fn add(&self, scalar: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        black_box(tweak);
        let mut child = *scalar;
        request(MAKE_UNDEFINED, &mut child);
        Some(black_box(child))
    }

    fn sign(&self, _: &[u8; 32], _: &[u8; 32]) -> Option<[u8; 64]> {
        unreachable!()
    }

    fn verify(&self, _: &[u8; 33], _: &[u8; 32], _: &[u8; 64]) -> bool {
        unreachable!()
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        black_box((secret, digest));
        Some([7; 64])
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        let _ = (key, digest, signature);
        true
    }
}

/// Review a valid one-input payment with the real library. During signing,
/// taint every derived scalar and exercise both public parities. The boundary
/// returns a fixed public signature so this covers only the signing core.
fn signing(file: &[u8]) {
    let words = b"legal winner thank year wave sausage worth useful legal winner thank yellow";
    let curve = oxivault_signer_curve::Secp256k1;
    let master = core::Master::from_words(&curve, words, b"TREZOR")
        .ok()
        .unwrap();
    let psbt = core::Psbt::parse(file).ok().unwrap();
    let mut keys = [core::WalletKey::EMPTY; 2];
    let review = core::Review::new(&curve, &master, psbt, &mut keys)
        .ok()
        .unwrap();
    let mut session = core::Session::new(review).ok().unwrap();
    for _ in 1..session.page_count() {
        let core::Answer::Reading(next) = session.press(core::Key::Next) else {
            panic!()
        };
        session = next;
    }
    let core::Answer::Approved(request) = session.press(core::Key::Approve) else {
        panic!()
    };
    for parity in [2, 3] {
        let mut out = vec![0; file.len() + 128];
        let mut space = [core::Signature::EMPTY];
        let length = request
            .sign(&Parity(black_box(parity)), &mut space, &mut out)
            .ok()
            .unwrap();
        assert_eq!(length, file.len() + 67);
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("leak") {
        let table = black_box([7u8; 256]);
        let index = secret::<1>(9)[0];
        println!("{}", table[index as usize]);
        return;
    }
    for parity in [2, 3] {
        black_box(core::taproot_script(&Parity(black_box(parity)), &secret(9)).unwrap());
    }
    signing(&std::fs::read(std::env::args().nth(1).expect("Taproot file")).unwrap());
    show("SHA-512", core::sha512(&secret::<200>(1)));
    show(
        "HMAC",
        core::hmac_sha512(&secret::<64>(2), &secret::<200>(3)),
    );
    show(
        "HMAC, long key",
        core::hmac_sha512(&secret::<200>(4), &secret::<9>(5)),
    );
    let seed = core::pbkdf2_hmac_sha512(&secret::<100>(6), b"mnemonic", &secret::<20>(7), 20);
    show("PBKDF2", seed);
}
