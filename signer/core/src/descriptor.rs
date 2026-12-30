//! The checksummed part of a BIP-383 shared wallet descriptor.

use crate::derive::{halves, HARDENED};
use crate::hmac::Hmac;
use crate::{hash256, Curve, Refusal};

pub(crate) const MAX_SIGNERS: usize = 5;
const BASE58: [u8; 58] = *b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const CHECKSUM_INPUT: [u8; 95] = *b"0123456789()[],'/*abcdefgh@:$%{}\
    IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~ijklmnopqrstuvwxyzABCDEFGH`#\"\\ ";
const CHECKSUM_OUTPUT: [u8; 32] = *b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";

/// The descriptor as bytes and BIP-32 metadata. Wallet approval also checks the points and
/// matches one signer to the seed.
pub struct Descriptor<'a> {
    pub(crate) required: u8,
    pub(crate) count: usize,
    pub(crate) signers: [DescriptorSigner; MAX_SIGNERS],
    pub(crate) text: &'a [u8],
}

#[derive(Clone, Copy)]
pub(crate) struct DescriptorSigner {
    pub(crate) fingerprint: [u8; 4],
    origin_start: usize,
    origin_end: usize,
    pub(crate) key: ExtendedPublicKey,
}

#[derive(Clone, Copy)]
pub(crate) struct ExtendedPublicKey {
    pub(crate) point: [u8; 33],
    pub(crate) chain: [u8; 32],
}

impl ExtendedPublicKey {
    pub(crate) const EMPTY: Self = ExtendedPublicKey {
        point: [0; 33],
        chain: [0; 32],
    };

    /// BIP-32 CKDpub, for the unhardened branch and address number.
    pub(crate) fn child<C: Curve>(&self, curve: &C, number: u32) -> Result<Self, Refusal> {
        if number >= HARDENED {
            return Err(Refusal::UnexpectedPath);
        }
        let mut hash = Hmac::new(&self.chain);
        hash.update(&self.point);
        hash.update(&number.to_be_bytes());
        let (tweak, chain) = halves(&hash.finish());
        match curve.tweak_public(&self.point, &tweak) {
            Some(point) => Ok(ExtendedPublicKey { point, chain }),
            None => Err(Refusal::InvalidKey),
        }
    }
}

const EMPTY_SIGNER: DescriptorSigner = DescriptorSigner {
    fingerprint: [0; 4],
    origin_start: 0,
    origin_end: 0,
    key: ExtendedPublicKey::EMPTY,
};

impl<'a> Descriptor<'a> {
    /// Read `wsh(sortedmulti(m,[origin]tpub/<0;1>/*,...))#checksum`.
    pub fn read<C: Curve>(curve: &C, text: &'a [u8]) -> Result<Self, Refusal> {
        if text.len() < 9 {
            return Err(Refusal::DescriptorChecksum);
        }
        let (body, check) = text.split_at(text.len() - 9);
        let Some(sum) = checksum(body) else {
            return Err(Refusal::DescriptorChecksum);
        };
        if check[0] != b'#' || sum[..] != check[1..] {
            return Err(Refusal::DescriptorChecksum);
        }
        let start = expect(body, 0, b"wsh(sortedmulti(")?;
        let (required, start) = number(body, start)?;
        if required < 2 || required > MAX_SIGNERS as u32 {
            return Err(Refusal::DescriptorThreshold);
        }
        let (signers, count, next) = read_list(curve, body, start)?;
        if next > body.len()
            || body.len() - next != 2
            || body[next] != b')'
            || body[next + 1] != b')'
        {
            return Err(Refusal::DescriptorForm);
        }
        if count < required as usize {
            return Err(Refusal::DescriptorThreshold);
        }
        Ok(Descriptor {
            required: required as u8,
            count,
            signers,
            text: body,
        })
    }

    pub(crate) fn own_signer(&self, fingerprint: [u8; 4]) -> Result<usize, Refusal> {
        find_fingerprint(&self.signers[..self.count], fingerprint)
    }

    /// The threshold and the number of signers.
    pub fn threshold(&self) -> (u8, usize) {
        (self.required, self.count)
    }

    /// A signer's compressed child key at a receiving or change index.
    pub fn public_child<C: Curve>(
        &self,
        curve: &C,
        signer: usize,
        change: bool,
        index: u32,
    ) -> Result<[u8; 33], Refusal> {
        if signer >= self.count || signer >= MAX_SIGNERS {
            return Err(Refusal::OutOfRange);
        }
        Ok(self.signers[signer]
            .key
            .child(curve, change as u32)?
            .child(curve, index)?
            .point)
    }

    /// The original fingerprint, path (without brackets), and extended public key of a signer.
    pub fn signer(&self, position: usize) -> Option<([u8; 4], &'a [u8], &'a [u8])> {
        if position >= self.count || position >= MAX_SIGNERS {
            return None;
        }
        let signer = self.signers[position];
        let start = signer.origin_start;
        let end = signer.origin_end;
        if start > end || end >= self.text.len() || self.text.len() - end < 112 {
            return None;
        }
        Some((
            signer.fingerprint,
            &self.text[start..end],
            &self.text[end + 1..end + 112],
        ))
    }
}

#[allow(clippy::needless_range_loop)] // The translation does not model enumerate.
fn find_fingerprint(signers: &[DescriptorSigner], fingerprint: [u8; 4]) -> Result<usize, Refusal> {
    let mut found = None;
    for i in 0..signers.len() {
        if signers[i].fingerprint == fingerprint {
            if found.is_some() {
                return Err(Refusal::SignerRepeated);
            }
            found = Some(i);
        }
    }
    match found {
        Some(i) => Ok(i),
        None => Err(Refusal::SignerMissing),
    }
}

fn read_list<C: Curve>(
    curve: &C,
    body: &[u8],
    mut next: usize,
) -> Result<([DescriptorSigner; MAX_SIGNERS], usize, usize), Refusal> {
    let mut signers = [EMPTY_SIGNER; MAX_SIGNERS];
    let mut count = 0;
    while let Some((signer, end)) = next_signer(body, next)? {
        if count == MAX_SIGNERS {
            return Err(Refusal::DescriptorThreshold);
        }
        if curve.tweak_public(&signer.key.point, &[0; 32]).is_none() {
            return Err(Refusal::DescriptorExtendedKey);
        }
        distinct_from(&signers[..count], &signer.key.point)?;
        signers[count] = signer;
        count += 1;
        next = end;
    }
    Ok((signers, count, next))
}

fn distinct_from(signers: &[DescriptorSigner], point: &[u8; 33]) -> Result<(), Refusal> {
    for signer in signers {
        if signer.key.point == *point {
            return Err(Refusal::DuplicateSigner);
        }
    }
    Ok(())
}

fn next_signer(text: &[u8], start: usize) -> Result<Option<(DescriptorSigner, usize)>, Refusal> {
    if at(text, start) == b',' {
        Ok(Some(read_signer(text, start + 1)?))
    } else {
        Ok(None)
    }
}

fn read_signer(text: &[u8], start: usize) -> Result<(DescriptorSigner, usize), Refusal> {
    let origin_start = expect(text, start, b"[")?;
    if text.len() - origin_start < 8 {
        return Err(Refusal::DescriptorOrigin);
    }
    let fingerprint = fingerprint(&text[origin_start..origin_start + 8])?;
    let (depth, child, origin_end) = read_origin(text, origin_start + 8)?;
    if at(text, origin_end) != b']' {
        return Err(Refusal::DescriptorOrigin);
    }
    let key_start = origin_end + 1;
    if text.len() - key_start < 111 {
        return Err(Refusal::DescriptorExtendedKey);
    }
    let key_end = key_start + 111;
    let key = extended_key(&text[key_start..key_end], depth, child)?;
    let end = expect(text, key_end, b"/<0;1>/*")?;
    Ok((
        DescriptorSigner {
            fingerprint,
            origin_start,
            origin_end,
            key,
        },
        end,
    ))
}

fn read_origin(text: &[u8], start: usize) -> Result<(u8, u32, usize), Refusal> {
    let (mut depth, mut child, mut origin_end) = (0u8, 0u32, start);
    while let Some((number, end)) = next_origin_number(text, origin_end)? {
        if depth == u8::MAX {
            return Err(Refusal::DescriptorOrigin);
        }
        child = number;
        origin_end = end;
        depth += 1;
    }
    Ok((depth, child, origin_end))
}

fn fingerprint(digits: &[u8]) -> Result<[u8; 4], Refusal> {
    Ok([
        hex_pair(digits[0], digits[1])?,
        hex_pair(digits[2], digits[3])?,
        hex_pair(digits[4], digits[5])?,
        hex_pair(digits[6], digits[7])?,
    ])
}

fn hex_pair(high: u8, low: u8) -> Result<u8, Refusal> {
    Ok(16 * hex(high)? + hex(low)?)
}

fn hex(byte: u8) -> Result<u8, Refusal> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        b'A'..=b'F' => Ok(byte - b'A' + 10),
        _ => Err(Refusal::DescriptorOrigin),
    }
}

fn next_origin_number(text: &[u8], start: usize) -> Result<Option<(u32, usize)>, Refusal> {
    if at(text, start) == b'/' {
        Ok(Some(origin_number(text, start + 1)?))
    } else {
        Ok(None)
    }
}

pub(crate) fn origin_number(text: &[u8], start: usize) -> Result<(u32, usize), Refusal> {
    let (n, end) = number(text, start)?;
    let mark = at(text, end);
    if mark == b'h' || mark == b'\'' {
        Ok((n + HARDENED, end + 1))
    } else {
        Ok((n, end))
    }
}

fn number(text: &[u8], start: usize) -> Result<(u32, usize), Refusal> {
    let mut n = 0u64;
    let mut end = start;
    while end < text.len() {
        let byte = text[end];
        match byte {
            b'0'..=b'9' => {}
            _ => break,
        }
        n = n * 10 + (byte - b'0') as u64;
        if n >= HARDENED as u64 {
            return Err(Refusal::DescriptorOrigin);
        }
        end += 1;
    }
    if end == start {
        return Err(Refusal::DescriptorOrigin);
    }
    Ok((n as u32, end))
}

fn expect(text: &[u8], start: usize, prefix: &[u8]) -> Result<usize, Refusal> {
    if start > text.len() || prefix.len() > text.len() - start {
        return Err(Refusal::DescriptorForm);
    }
    let end = start + prefix.len();
    if &text[start..end] != prefix {
        return Err(Refusal::DescriptorForm);
    }
    Ok(end)
}

fn at(text: &[u8], i: usize) -> u8 {
    if i >= text.len() {
        0
    } else {
        text[i]
    }
}

fn position(alphabet: &[u8], byte: u8) -> Option<usize> {
    let mut i = 0;
    while i < alphabet.len() {
        if alphabet[i] == byte {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn extended_key(text: &[u8], depth: u8, child: u32) -> Result<ExtendedPublicKey, Refusal> {
    let mut bytes = [0u8; 82];
    for &byte in text {
        let Some(digit) = position(&BASE58, byte) else {
            return Err(Refusal::DescriptorExtendedKey);
        };
        bytes = push_base58(bytes, digit as u16)?;
    }
    if &bytes[..4] != [0x04, 0x35, 0x87, 0xcf].as_slice()
        || bytes[78..] != hash256(&bytes[..78])[..4]
    {
        return Err(Refusal::DescriptorExtendedKey);
    }
    if bytes[4] != depth
        || &bytes[9..13] != child.to_be_bytes().as_slice()
        || (depth == 0 && &bytes[5..9] != [0; 4].as_slice())
    {
        return Err(Refusal::DescriptorOrigin);
    }
    let mut point = [0; 33];
    point.copy_from_slice(&bytes[45..78]);
    let mut chain = [0; 32];
    chain.copy_from_slice(&bytes[13..45]);
    Ok(ExtendedPublicKey { point, chain })
}

fn push_base58(mut bytes: [u8; 82], mut carry: u16) -> Result<[u8; 82], Refusal> {
    for i in 0..82 {
        let j = 81 - i;
        carry += bytes[j] as u16 * 58;
        bytes[j] = (carry % 256) as u8;
        carry /= 256;
    }
    if carry != 0 {
        return Err(Refusal::DescriptorExtendedKey);
    }
    Ok(bytes)
}

/// The checksum of a descriptor body in the alphabet of BIP-380.
// The translation has no model of the question mark on Option.
#[allow(clippy::question_mark)]
pub fn checksum(body: &[u8]) -> Option<[u8; 8]> {
    let Some(mut sum) = checksum_body(body) else {
        return None;
    };
    for _ in 0..8 {
        sum = step(sum, 0);
    }
    Some(checksum_text(sum ^ 1))
}

fn checksum_text(mut sum: u64) -> [u8; 8] {
    let mut text = [0; 8];
    for i in 0..8 {
        text[7 - i] = CHECKSUM_OUTPUT[(sum % 32) as usize];
        sum >>= 5;
    }
    text
}

#[allow(clippy::question_mark)]
fn checksum_body(body: &[u8]) -> Option<u64> {
    let (mut sum, mut groups, mut count) = (1, 0, 0);
    for &byte in body {
        let Some(at) = position(&CHECKSUM_INPUT, byte) else {
            return None;
        };
        let at = at as u64;
        sum = step(sum, at % 32);
        groups = groups * 3 + at / 32;
        count += 1;
        if count == 3 {
            sum = step(sum, groups);
            groups = 0;
            count = 0;
        }
    }
    if count > 0 {
        sum = step(sum, groups);
    }
    Some(sum)
}

fn step(sum: u64, symbol: u64) -> u64 {
    let top = sum >> 35;
    let mut result = ((sum % (1 << 35)) << 5) ^ symbol;
    if top & 1 != 0 {
        result ^= 0xf5dee51989;
    }
    if top & 2 != 0 {
        result ^= 0xa9fdca3312;
    }
    if top & 4 != 0 {
        result ^= 0x1bab10e32d;
    }
    if top & 8 != 0 {
        result ^= 0x3706b1677a;
    }
    if top & 16 != 0 {
        result ^= 0x644d626ffd;
    }
    result
}
