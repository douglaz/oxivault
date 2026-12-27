//! An account without its private key, for a wallet that watches it.

use crate::line::{decimal, hex};
use crate::{Line, Secret};
use oxivault_signer_core::{hash256, Curve, Master, Refusal};

const HARDENED: u32 = 1 << 31;

/// Room for the longest descriptor, which has 169 characters, or 178 with its checksum.
pub type Descriptor = Line<184>;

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
    let checksum = checksum(text.as_bytes()).expect("all characters are allowed");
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

/// The checksum of a descriptor (BIP-380, "Checksum"). Nothing if it has a character that descriptors
/// do not have.
pub fn checksum(descriptor: &[u8]) -> Option<[u8; 8]> {
    const INPUT: &[u8] = b"0123456789()[],'/*abcdefgh@:$%{}\
        IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~ijklmnopqrstuvwxyzABCDEFGH`#\"\\ ";
    const OUTPUT: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
    let mut sum = 1;
    // Three characters give one more symbol, from the groups of 32 that they are in.
    let (mut groups, mut count) = (0, 0);
    for character in descriptor {
        let at = INPUT.iter().position(|c| c == character)? as u64;
        sum = step(sum, at % 32);
        groups = groups * 3 + at / 32;
        count += 1;
        if count == 3 {
            sum = step(sum, groups);
            (groups, count) = (0, 0);
        }
    }
    if count > 0 {
        sum = step(sum, groups);
    }
    for _ in 0..8 {
        sum = step(sum, 0);
    }
    sum ^= 1;
    Some(core::array::from_fn(|i| {
        OUTPUT[(sum >> (5 * (7 - i)) & 31) as usize]
    }))
}

/// One step of the checksum: the remainder of a polynomial, with one more symbol of 5 bits.
fn step(sum: u64, symbol: u64) -> u64 {
    const GENERATOR: [u64; 5] = [
        0xf5dee51989,
        0xa9fdca3312,
        0x1bab10e32d,
        0x3706b1677a,
        0x644d626ffd,
    ];
    let top = sum >> 35;
    let shifted = ((sum % (1 << 35)) << 5) ^ symbol;
    let chosen = GENERATOR
        .iter()
        .enumerate()
        .filter(|(i, _)| (top >> i) % 2 == 1);
    chosen.fold(shifted, |sum, (_, g)| sum ^ g)
}
