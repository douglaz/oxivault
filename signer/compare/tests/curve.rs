//! The laws that the proofs assume about the curve library, tested on the library.

use k256::ecdsa::signature::hazmat::{PrehashSigner, PrehashVerifier};
use k256::elliptic_curve::sec1::ToSec1Point;
use num_bigint::BigUint;
use oxivault_signer_core::Curve;
use oxivault_signer_curve::Secp256k1;

mod common;
use common::Random;

/// The order of the curve (SEC 2, section 2.4.1).
fn order() -> BigUint {
    "115792089237316195423570985008687907852837564279074904382605163141518161494337"
        .parse()
        .unwrap()
}

fn bytes(number: &BigUint) -> [u8; 32] {
    let digits = number.to_bytes_be();
    let mut bytes = [0; 32];
    bytes[32 - digits.len()..].copy_from_slice(&digits);
    bytes
}

/// Numbers near 0, near the order and near 2^256, and numbers at random.
fn numbers(random: &mut Random) -> Vec<BigUint> {
    let top = BigUint::from(1u8) << 256;
    let mut numbers = vec![];
    for near in 0u8..4 {
        numbers.extend([
            near.into(),
            order() - near,
            order() + near,
            &top - 1u8 - near,
        ]);
    }
    for _ in 0..200 {
        let digits: Vec<u8> = (0..1 + random.below(32))
            .map(|_| random.next() as u8)
            .collect();
        numbers.push(BigUint::from_bytes_be(&digits));
    }
    numbers
}

/// `CurveLaws.add`: the sum modulo the order, for each private key and every tweak.
#[test]
fn law_of_addition() {
    let mut random = Random(4);
    let numbers = numbers(&mut random);
    let (zero, order) = (BigUint::ZERO, order());
    let (mut sums, mut refused) = (0, 0);
    for secret in numbers.iter().filter(|s| **s > zero && **s < order) {
        assert_eq!(
            Secp256k1.negate(&bytes(secret)),
            Some(bytes(&(&order - secret)))
        );
        // Its negative is a tweak that gives 0.
        for tweak in numbers.iter().chain([&(&order - secret)]) {
            let sum = (secret + tweak) % &order;
            let expected = (*tweak < order && sum != zero).then(|| bytes(&sum));
            assert_eq!(Secp256k1.add(&bytes(secret), &bytes(tweak)), expected);
            match expected {
                Some(_) => sums += 1,
                None => refused += 1,
            }
        }
    }
    println!("random sums of keys: {{sums: {sums}, refused: {refused}}}");
}

/// `CurveLaws.public_key`: nothing exactly if the number is no private key, and otherwise the point
/// that an implementation in another language and by other people gives.
#[test]
fn law_of_public_keys() {
    let mut random = Random(5);
    let (zero, order) = (BigUint::ZERO, order());
    let (mut keys, mut refused) = (0, 0);
    for secret in numbers(&mut random) {
        let answer = Secp256k1.public_key(&bytes(&secret));
        let expected = (secret > zero && secret < order).then(|| {
            let key = k256::SecretKey::from_slice(&bytes(&secret)).unwrap();
            key.public_key().to_compressed_point().to_vec()
        });
        assert_eq!(answer.map(|key| key.to_vec()), expected);
        match expected {
            Some(_) => keys += 1,
            None => refused += 1,
        }
    }
    println!("random public keys: {{keys: {keys}, refused: {refused}}}");
}

/// Signatures use the nonce of RFC 6979 and have a low S, as an independent implementation makes them,
/// and the verifier accepts them.
#[test]
fn signatures() {
    let mut random = Random(6);
    for _ in 0..500 {
        let (secret, digest) = (random.bytes(), random.bytes());
        let signature = Secp256k1.sign(&secret, &digest).unwrap();
        let key = k256::ecdsa::SigningKey::from_slice(&secret).unwrap();
        let expected: k256::ecdsa::Signature = key.sign_prehash(&digest).unwrap();
        assert_eq!(signature[..], expected.normalize_s().to_bytes()[..]);
        let public_key = Secp256k1.public_key(&secret).unwrap();
        assert!(Secp256k1.verify(&public_key, &digest, &signature));
    }
    for no_key in [[0; 32], [0xff; 32], bytes(&order())] {
        assert_eq!(Secp256k1.sign(&no_key, &[1; 32]), None);
    }
}

/// `CurveLaws.verify`: what the verifier accepts, `k256` accepts too, and S is low. Most of the
/// signatures here are wrong in some way.
#[test]
fn law_of_the_verifier() {
    let mut random = Random(7);
    let order = order();
    let (mut accepted, mut refused) = (0, 0);
    for case in 0..3_000 {
        let (secret, mut digest) = (random.bytes(), random.bytes());
        let mut public_key = Secp256k1.public_key(&secret).unwrap();
        let mut signature = Secp256k1.sign(&secret, &digest).unwrap();
        let s = BigUint::from_bytes_be(&signature[32..]);
        match case % 10 {
            0 => {}
            1 => digest[random.below(32)] ^= 1 << random.below(8),
            2 => signature[random.below(64)] ^= 1 << random.below(8),
            3 => public_key[1 + random.below(32)] ^= 1 << random.below(8),
            // The other key with the same x, and forms that are no compressed key.
            4 => public_key[0] ^= 1,
            5 => public_key[0] = random.next() as u8,
            // The other signature with the same r, which Bitcoin's nodes do not pass on.
            6 => signature[32..].copy_from_slice(&bytes(&(&order - &s))),
            7 => signature[32 * random.below(2)..][..32].copy_from_slice(&[0; 32]),
            8 => signature[32 * random.below(2)..][..32].copy_from_slice(&bytes(&order)),
            _ => public_key = Secp256k1.public_key(&random.bytes()).unwrap(),
        }
        let low = BigUint::from_bytes_be(&signature[32..]) <= &order / 2u8;
        let expected = low
            && matches!(public_key[0], 2 | 3)
            && k256::ecdsa::VerifyingKey::from_sec1_bytes(&public_key).is_ok_and(|key| {
                k256::ecdsa::Signature::from_slice(&signature)
                    .is_ok_and(|signature| key.verify_prehash(&digest, &signature).is_ok())
            });
        assert_eq!(Secp256k1.verify(&public_key, &digest, &signature), expected);
        match expected {
            true => accepted += 1,
            false => refused += 1,
        }
    }
    println!("random signatures: {{accepted: {accepted}, refused: {refused}}}");
    assert!(accepted >= 300);
}

/// `VerifierLaw` cannot be tested, because it is about who signed. This can: for the signatures of an
/// image, with either S, the two libraries agree, and any change is refused by both.
#[test]
fn verifiers_agree() {
    let verified = <Secp256k1 as oxivault_signer_core::Verifier>::verify;
    let verified = |k: &_, d: &_, s: &_| verified(&Secp256k1, k, d, s);
    let mut random = Random(9);
    let mut refused = 0;
    for _ in 0..100 {
        let secret = k256::ecdsa::SigningKey::from_slice(&random.bytes::<32>()).unwrap();
        let mut digest: [u8; 32] = random.bytes();
        let signature: k256::ecdsa::Signature = secret.sign_prehash(&digest).unwrap();
        let point = secret.verifying_key().to_sec1_point(false);
        let mut key: [u8; 64] = point.as_bytes()[1..].try_into().unwrap();
        let mut signature: [u8; 64] = signature.to_bytes().into();
        assert!(verified(&key, &digest, &signature));
        let s = order() - BigUint::from_bytes_be(&signature[32..]);
        signature[32..].copy_from_slice(&bytes(&s));
        assert!(verified(&key, &digest, &signature));
        let bit = random.below(8 * 160);
        let all = key.iter_mut().chain(&mut digest).chain(&mut signature);
        *all.into_iter().nth(bit / 8).unwrap() ^= 1 << (bit % 8);
        assert!(!verified(&key, &digest, &signature));
        refused += 1;
    }
    println!("random signatures of images: {{accepted: 200, refused: {refused}}}");
}

#[test]
fn random_schnorr() {
    use bitcoin::secp256k1::{Keypair, Message, Secp256k1 as Context, SecretKey};
    let mut random = Random(340);
    let secp = Context::new();
    for _ in 0..500 {
        let secret = random.bytes();
        let pair = Keypair::from_secret_key(&secp, &SecretKey::from_slice(&secret).unwrap());
        let mut key = pair.x_only_public_key().0.serialize();
        let mut digest = random.bytes();
        let mut sig = Secp256k1.sign_schnorr(&secret, &digest).unwrap();
        let expected =
            secp.sign_schnorr_with_aux_rand(&Message::from_digest(digest), &pair, &[0; 32]);
        assert_eq!(sig, *expected.as_ref());
        assert!(Secp256k1.verify_schnorr(&key, &digest, &sig));
        let bit = random.below(8 * 128);
        *key.iter_mut()
            .chain(&mut digest)
            .chain(&mut sig)
            .nth(bit / 8)
            .unwrap() ^= 1 << (bit % 8);
        assert!(!Secp256k1.verify_schnorr(&key, &digest, &sig));
    }
    println!("random schnorr: {{accepted: 500, refused: 500}}");
}

#[test]
fn public_tweak_matches_k256() {
    use k256::elliptic_curve::ff::PrimeField;
    use k256::{ProjectivePoint, PublicKey, Scalar};

    let mut random = Random(32);
    for case in 0..500 {
        let secret = random.bytes();
        let mut point = Secp256k1.public_key(&secret).unwrap();
        let mut tweak = random.bytes();
        match case % 8 {
            0 => tweak = [0; 32],
            1 => tweak = bytes(&order()),
            2 => tweak = Secp256k1.negate(&secret).unwrap(),
            3 => point[0] = random.next() as u8,
            4 => point[1..].fill(0xff),
            5 => point[1..].copy_from_slice(&random.bytes::<32>()),
            _ => {}
        }
        let expected = (|| {
            let base = PublicKey::from_sec1_bytes(&point).ok()?;
            let scalar = Option::<Scalar>::from(Scalar::from_repr(tweak.into()))?;
            let sum =
                ProjectivePoint::from(*base.as_affine()) + ProjectivePoint::GENERATOR * scalar;
            let key = PublicKey::from_affine(sum.to_affine()).ok()?;
            key.to_compressed_point().as_slice().try_into().ok()
        })();
        assert_eq!(Secp256k1.tweak_public(&point, &tweak), expected);
    }
}
