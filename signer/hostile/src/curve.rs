//! The verifiers against two other libraries, on keys, digests and signatures of any kind.

use crate::input::Input;
use k256::ecdsa::signature::hazmat::PrehashVerifier;
use k256::elliptic_curve::group::Group;
use k256::elliptic_curve::ops::Reduce;
use k256::elliptic_curve::sec1::{FromSec1Point, ToSec1Point};
use k256::elliptic_curve::PrimeField;
use k256::{AffinePoint, ProjectivePoint, Scalar, Sec1Point};
use oxivault_signer_core::{Curve, Verifier};
use oxivault_signer_curve::Secp256k1;
use std::sync::LazyLock;

extern "C" {
    fn oxivault_schnorr(pk: *const u8, challenge: *const u8, signature: *const u8) -> bool;
}

static LIBRARY: LazyLock<bitcoin::secp256k1::Secp256k1<bitcoin::secp256k1::VerifyOnly>> =
    LazyLock::new(bitcoin::secp256k1::Secp256k1::verification_only);

const ORDER: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
    0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
];
const HALF: [u8; 32] = [
    0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0x5d, 0x57, 0x6e, 0x73, 0x57, 0xa4, 0x50, 0x1d, 0xdf, 0xe9, 0x2f, 0x46, 0x68, 0x1b, 0x20, 0xa0,
];
const FIELD: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xfc, 0x2f,
];

/// A number near one of the borders, or any.
fn number(input: &mut Input) -> [u8; 32] {
    let near = match input.below(8) {
        0 => [0; 32],
        1 => ORDER,
        2 => HALF,
        3 => FIELD,
        4 => [0xff; 32],
        _ => return input.array(),
    };
    let by = input.byte() as i8 as i32;
    let mut number = near;
    let mut carry = by;
    for digit in number.iter_mut().rev() {
        let sum = *digit as i32 + carry;
        *digit = sum as u8;
        carry = sum >> 8;
    }
    number
}

fn scalar(bytes: &[u8; 32]) -> Option<Scalar> {
    Scalar::from_repr((*bytes).into()).into()
}

fn change(input: &mut Input, parts: &mut [&mut [u8]]) {
    for _ in 0..input.below(4) {
        let part = input.below(parts.len());
        let part = &mut parts[part];
        let at = input.below(part.len());
        match input.below(3) {
            0 => part[at] ^= 1 << input.below(8),
            1 => part[at] = input.byte(),
            _ => {
                let half = at / 32 * 32;
                if let Some(place) = part.get_mut(half..half + 32) {
                    place.copy_from_slice(&number(input));
                }
            }
        }
    }
}

pub fn run(bytes: &[u8]) {
    let mut input = Input::new(bytes);
    match input.below(5) {
        0 => ecdsa(&mut input),
        1 => schnorr(&mut input),
        2 => equation(&mut input),
        3 => images(&mut input),
        _ => keys(&mut input),
    }
}

fn ecdsa(input: &mut Input) {
    let mut digest = number(input);
    let secret = number(input);
    let mut key: [u8; 33] = input.array();
    let mut signature: [u8; 64] = input.array();
    if let Some(public) = Secp256k1.public_key(&secret) {
        let unused = std::mem::replace(&mut key, public);
        if unused[0] & 1 == 1 {
            // No other first byte stands for a key.
            key[0] ^= unused[1];
        }
        signature = Secp256k1.sign(&secret, &digest).unwrap();
        if input.flag() {
            // The other S.
            let s: [u8; 32] = signature[32..].try_into().unwrap();
            let s = -scalar(&s).unwrap();
            signature[32..].copy_from_slice(&s.to_bytes());
        }
    }
    change(input, &mut [&mut digest, &mut key, &mut signature]);
    let ours = Curve::verify(&Secp256k1, &key, &digest, &signature);

    let low = signature[32..] <= HALF[..];
    let theirs = matches!(key[0], 2 | 3)
        && k256::ecdsa::VerifyingKey::from_sec1_bytes(&key).is_ok_and(|key| {
            k256::ecdsa::Signature::from_slice(&signature)
                .is_ok_and(|signature| key.verify_prehash(&digest, &signature).is_ok())
        });
    assert_eq!(ours, theirs && low, "k256");
    use bitcoin::secp256k1::{ecdsa::Signature, Message, PublicKey};
    let theirs = PublicKey::from_slice(&key).is_ok_and(|key| {
        Signature::from_compact(&signature).is_ok_and(|signature| {
            LIBRARY
                .verify_ecdsa(&Message::from_digest(digest), &signature, &key)
                .is_ok()
        })
    });
    assert_eq!(ours, theirs, "libsecp256k1");
}

fn schnorr(input: &mut Input) {
    let mut digest = number(input);
    let secret = number(input);
    let mut key: [u8; 32] = input.array();
    let mut signature: [u8; 64] = input.array();
    if let Some(public) = Secp256k1.public_key(&secret) {
        key.copy_from_slice(&public[1..]);
        signature = Secp256k1.sign_schnorr(&secret, &digest).unwrap();
    }
    change(input, &mut [&mut digest, &mut key, &mut signature]);
    let ours = Secp256k1.verify_schnorr(&key, &digest, &signature);
    let theirs = k256::schnorr::VerifyingKey::from_slice(&key).is_ok_and(|key| {
        k256::schnorr::Signature::from_slice(&signature)
            .is_ok_and(|signature| key.verify_raw(&digest, &signature).is_ok())
    });
    assert_eq!(ours, theirs, "k256");
    use bitcoin::secp256k1::{schnorr::Signature, Message, XOnlyPublicKey};
    let theirs = XOnlyPublicKey::from_slice(&key).is_ok_and(|key| {
        Signature::from_slice(&signature).is_ok_and(|signature| {
            LIBRARY
                .verify_schnorr(&signature, &Message::from_digest(digest), &key)
                .is_ok()
        })
    });
    assert_eq!(ours, theirs, "libsecp256k1");
    let short = Secp256k1.verify_schnorr(&key[..31], &digest, &signature);
    assert!(!short);
}

/// The C code with a challenge that no hash gives: s * G - e * P has x = r and an even y.
fn equation(input: &mut Input) {
    let challenge = number(input);
    let s = number(input);
    let d = number(input);
    let e = <Scalar as Reduce<k256::FieldBytes>>::reduce(&challenge.into());
    // A key with a known secret makes the sum hit the infinite point and doublings.
    let mut key: [u8; 32] = input.array();
    let mut s = s;
    if let Some(secret) = scalar(&d).filter(|d| !bool::from(d.is_zero())) {
        let point = (ProjectivePoint::GENERATOR * secret).to_affine();
        key.copy_from_slice(&point.to_sec1_point(true).as_bytes()[1..]);
        let odd = point.to_sec1_point(true).as_bytes()[0] == 3;
        let secret = if odd { -secret } else { secret };
        match input.below(6) {
            // The infinite point, two equal products, and two opposite ones with something small.
            0 => s = (e * secret).to_bytes().into(),
            1 => s = (-(e * secret)).to_bytes().into(),
            2 => {
                s = (e * secret + Scalar::from(input.byte() as u64))
                    .to_bytes()
                    .into()
            }
            _ => {}
        }
    }
    let point = |x: &[u8; 32]| -> Option<ProjectivePoint> {
        let bytes = [&[2][..], x].concat();
        let point = Sec1Point::from_bytes(&bytes[..]).ok()?;
        let point: Option<AffinePoint> = AffinePoint::from_sec1_point(&point).into();
        point.map(ProjectivePoint::from)
    };
    let result = point(&key).and_then(|p| Some(ProjectivePoint::GENERATOR * scalar(&s)? - p * e));
    let result = result.filter(|r| !bool::from(r.is_identity()));
    let result = result.map(|r| r.to_affine().to_sec1_point(true));
    let mut r: [u8; 32] = input.array();
    if let (Some(result), false) = (&result, input.byte() == 1) {
        r.copy_from_slice(&result.as_bytes()[1..]);
    }
    let expected = result.is_some_and(|p| p.as_bytes()[0] == 2 && p.as_bytes()[1..] == r);
    let signature = [r, s].concat();
    // SAFETY: the lengths are those of the C code.
    let ours = unsafe { oxivault_schnorr(key.as_ptr(), challenge.as_ptr(), signature.as_ptr()) };
    assert_eq!(ours, expected);
}

/// The verifier of the updater, which takes either S.
fn images(input: &mut Input) {
    let mut digest = number(input);
    let secret = number(input);
    let mut key: [u8; 64] = input.array();
    let mut signature: [u8; 64] = input.array();
    if let Some(d) = scalar(&secret).filter(|d| !bool::from(d.is_zero())) {
        let point = (ProjectivePoint::GENERATOR * d)
            .to_affine()
            .to_sec1_point(false);
        key.copy_from_slice(&point.as_bytes()[1..]);
        signature = Secp256k1.sign(&secret, &digest).unwrap();
    }
    change(input, &mut [&mut digest, &mut key, &mut signature]);
    let ours = <Secp256k1 as Verifier>::verify(&Secp256k1, &key, &digest, &signature);
    let bytes = [&[4][..], &key].concat();
    let theirs = k256::ecdsa::VerifyingKey::from_sec1_bytes(&bytes).is_ok_and(|key| {
        k256::ecdsa::Signature::from_slice(&signature)
            .is_ok_and(|signature| key.verify_prehash(&digest, &signature).is_ok())
    });
    assert_eq!(ours, theirs);
}

/// Keys, sums and opposites, and that every signature of a good key is accepted.
fn keys(input: &mut Input) {
    let (secret, other, digest) = (number(input), number(input), number(input));
    let good = scalar(&secret).filter(|d| !bool::from(d.is_zero()));
    let public = good.map(|d| {
        let point = (ProjectivePoint::GENERATOR * d)
            .to_affine()
            .to_sec1_point(true);
        <[u8; 33]>::try_from(point.as_bytes()).unwrap()
    });
    assert_eq!(Secp256k1.public_key(&secret), public);
    let bytes = |s: Scalar| -> [u8; 32] { s.to_bytes().into() };
    assert_eq!(Secp256k1.negate(&secret), good.map(|d| bytes(-d)));
    let sum = good.and_then(|d| Some(d + scalar(&other)?));
    let sum = sum.filter(|s| !bool::from(s.is_zero())).map(bytes);
    assert_eq!(Secp256k1.add(&secret, &other), sum);
    let ecdsa = Secp256k1.sign(&secret, &digest);
    let schnorr = Secp256k1.sign_schnorr(&secret, &digest);
    assert_eq!(
        (ecdsa.is_some(), schnorr.is_some()),
        (good.is_some(), good.is_some())
    );
    if let (Some(ecdsa), Some(schnorr), Some(public)) = (ecdsa, schnorr, public) {
        assert!(Curve::verify(&Secp256k1, &public, &digest, &ecdsa));
        assert!(Secp256k1.verify_schnorr(&public[1..], &digest, &schnorr));
    }
}
