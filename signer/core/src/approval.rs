//! A saved BIP-388 proof of registration, bound to this seed and passphrase.

use crate::descriptor::checksum;
use crate::hmac::Hmac;
use crate::{Curve, Master, Refusal, SharedWallet};

pub const APPROVAL_MAGIC: [u8; 7] = *b"OXIVW1\n";
const LABEL: [u8; 34] = *b"Oxivault shared wallet approval v1";

/// Writes the magic, name length, name, 64-byte code and BIP-380 descriptor.
/// Only a wallet which has already been approved can be saved.
#[inline(never)]
pub fn save_approval<C: Curve>(
    curve: &C,
    wallet: &SharedWallet<'_>,
    name: &[u8],
    out: &mut [u8],
) -> Result<usize, Refusal> {
    if !valid_name(name) {
        return Err(Refusal::ApprovalName);
    }
    let (name_at, code_at, body_at) = offsets(name.len());
    let body = wallet.descriptor.text;
    if out.len() < body_at + 9 || out.len() - body_at - 9 < body.len() {
        return Err(Refusal::OutputTooSmall);
    }
    let Some(check) = checksum(body) else {
        return Err(Refusal::DescriptorChecksum);
    };
    let code = approval_code(curve, wallet.master, name, body)?;
    let end = body_at + body.len();
    out[..APPROVAL_MAGIC.len()].copy_from_slice(&APPROVAL_MAGIC);
    out[name_at - 1] = name.len() as u8;
    out[name_at..code_at].copy_from_slice(name);
    out[code_at..body_at].copy_from_slice(&code);
    out[body_at..end].copy_from_slice(body);
    out[end] = b'#';
    out[end + 1..end + 9].copy_from_slice(&check);
    Ok(end + 9)
}

pub(crate) struct SavedApproval<'a> {
    pub(crate) name: &'a [u8],
    pub(crate) code: [u8; 64],
    pub(crate) descriptor: &'a [u8],
}

pub(crate) fn read_approval(file: &[u8]) -> Result<SavedApproval<'_>, Refusal> {
    let name_size_at = APPROVAL_MAGIC.len();
    if file.len() <= name_size_at || file[..name_size_at] != APPROVAL_MAGIC[..] {
        return Err(Refusal::ApprovalFile);
    }
    let (name_at, code_at, body_at) = offsets(file[name_size_at] as usize);
    if file.len() < body_at + 9 {
        return Err(Refusal::ApprovalFile);
    }
    let name = &file[name_at..code_at];
    if !valid_name(name) {
        return Err(Refusal::ApprovalName);
    }
    let mut code = [0; 64];
    code.copy_from_slice(&file[code_at..body_at]);
    Ok(SavedApproval {
        name,
        code,
        descriptor: &file[body_at..],
    })
}

fn offsets(name_length: usize) -> (usize, usize, usize) {
    let name = APPROVAL_MAGIC.len() + 1;
    let code = name + name_length;
    (name, code, code + 64)
}

fn valid_name(name: &[u8]) -> bool {
    if name.is_empty() || name.len() > 20 {
        return false;
    }
    for &byte in name {
        if !matches!(byte, 0x20..=0x7e) {
            return false;
        }
    }
    true
}

fn approval_code<C: Curve>(
    curve: &C,
    master: &Master,
    name: &[u8],
    body: &[u8],
) -> Result<[u8; 64], Refusal> {
    let key = master.approval_key(curve)?;
    let mut mac = Hmac::new(&key);
    mac.update(&LABEL);
    mac.update(&[name.len() as u8]);
    mac.update(name);
    mac.update(body);
    Ok(mac.finish())
}

pub(crate) fn valid_code<C: Curve>(
    curve: &C,
    master: &Master,
    name: &[u8],
    body: &[u8],
    supplied: &[u8; 64],
) -> Result<bool, Refusal> {
    let expected = approval_code(curve, master, name, body)?;
    Ok(same_code(&expected, supplied))
}

fn same_code(expected: &[u8; 64], supplied: &[u8; 64]) -> bool {
    let mut difference = 0;
    for i in 0..64 {
        difference |= expected[i] ^ supplied[i];
    }
    difference == 0
}
