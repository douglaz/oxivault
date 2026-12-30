//! An account without its private key, for a wallet that watches it.

use crate::line::{decimal, hex};
use crate::{Line, Secret};
use oxivault_signer_core::{descriptor_checksum, hash256, Curve, Master, Refusal};

const HARDENED: u32 = 1 << 31;

/// Room for the longest descriptor, which has 169 characters, or 178 with its checksum.
pub type Descriptor = Line<184>;

/// This device's BIP-48 origin and extended public key for a coordinator.
#[inline(never)]
pub fn shared_key<C: Curve>(
    curve: &C,
    master: &Master,
    account: u32,
) -> Result<Descriptor, Refusal> {
    let public = master.shared_public_key(curve, account)?;
    let key = base58check(&public);
    Descriptor::of(&[
        b"[",
        &hex(&master.fingerprint()),
        b"/48h/1h/",
        decimal(account).as_bytes(),
        b"h/2h]",
        key.as_bytes(),
    ])
    .ok_or(Refusal::OutputTooSmall)
}

/// `wpkh([fingerprint/84h/1h/account]tpub.../<0;1>/*)#checksum`: the receiving and the change
/// addresses of an account (BIP-380, BIP-382 and BIP-389). It holds no private key. Who has it can
/// see all payments of the account.
pub fn descriptor<C: Curve>(
    curve: &C,
    master: &Master,
    account: u32,
) -> Result<Descriptor, Refusal> {
    descriptor_for(curve, master, false, account)
}

/// BIP-386 uses tr(KEY) with the BIP-86 internal key. Both the key's
/// parent fingerprint and the origin must follow the selected purpose.
#[inline(never)]
pub fn descriptor_for<C: Curve>(
    curve: &C,
    master: &Master,
    taproot: bool,
    account: u32,
) -> Result<Descriptor, Refusal> {
    let key = public_key(curve, master, taproot, account)?;
    let text = Descriptor::of(&[
        if taproot { b"tr([" } else { b"wpkh([" },
        &hex(&master.fingerprint()),
        if taproot { b"/86h/1h/" } else { b"/84h/1h/" },
        decimal(account).as_bytes(),
        b"h]",
        key.as_bytes(),
        b"/<0;1>/*)",
    ]);
    let text = text.expect("there is room for it");
    let checksum = descriptor_checksum(text.as_bytes()).expect("all characters are allowed");
    Ok(Descriptor::of(&[text.as_bytes(), b"#", &checksum]).expect("there is room for it"))
}

/// The extended public key of an account, `tpub...`.
fn public_key<C: Curve>(
    curve: &C,
    master: &Master,
    taproot: bool,
    account: u32,
) -> Result<Line<112>, Refusal> {
    let key = Secret(master.account(curve, taproot, account)?);
    let parent = Secret(master.coin(curve, taproot)?).0.fingerprint(curve)?;
    // BIP-32, "Serialization format": version, depth, the parent's fingerprint, the number of this
    // child, the chain code and the public key.
    let mut public = [0; 78];
    public[..5].copy_from_slice(&[0x04, 0x35, 0x87, 0xcf, 3]);
    public[5..9].copy_from_slice(&parent);
    public[9..13].copy_from_slice(&(HARDENED + account).to_be_bytes());
    public[13..45].copy_from_slice(&key.0.chain_code());
    public[45..].copy_from_slice(&key.0.public_key(curve)?);
    Ok(base58check(&public))
}

/// The bytes with their checksum, as a number in base 58. The first byte must not be 0.
fn base58check(bytes: &[u8; 78]) -> Line<112> {
    const DIGITS: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    // The digits, lowest first. 58 to the 112th is more than 256 to the 82nd.
    let mut digits = [0u32; 112];
    for byte in bytes.iter().chain(&hash256(bytes)[..4]) {
        let mut carry = *byte as u32;
        for digit in &mut digits {
            carry += *digit * 256;
            *digit = carry % 58;
            carry /= 58;
        }
    }
    let mut text = Line::new();
    for digit in digits.iter().rev().skip_while(|digit| **digit == 0) {
        text.push(DIGITS[*digit as usize]);
    }
    text
}
