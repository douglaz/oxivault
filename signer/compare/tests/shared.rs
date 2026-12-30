//! Descriptor encoding and public child derivation against independent libraries.

use bitcoin::bip32::{ChildNumber, Xpriv, Xpub};
use bitcoin::secp256k1::Secp256k1 as Context;
use bitcoin::NetworkKind;
use miniscript::descriptor::checksum::Engine;
use oxivault_signer_core::{descriptor_checksum, Curve, Descriptor, Refusal};
use oxivault_signer_curve::Secp256k1;

mod common;
use common::{accepted, name, Random};

fn checksummed(body: &str) -> String {
    let mut engine = Engine::new();
    engine.input(body).unwrap();
    let check = engine.checksum();
    assert_eq!(
        descriptor_checksum(body.as_bytes())
            .as_ref()
            .map(|c| &c[..]),
        Some(check.as_bytes())
    );
    format!("{body}#{check}")
}

#[test]
fn descriptor_and_public_children() {
    let secp = Context::new();
    let mut random = Random(389);
    for i in 0..100 {
        let count = 2 + i % 4;
        let required = 2 + i % (count - 1);
        let keys: Vec<_> = (0..count)
            .map(|_| {
                Xpub::from_priv(
                    &secp,
                    &Xpriv::new_master(NetworkKind::Test, &random.bytes::<32>()).unwrap(),
                )
            })
            .collect();
        let signers = keys
            .iter()
            .map(|key| format!("[{}]{key}/<0;1>/*", key.fingerprint()))
            .collect::<Vec<_>>();
        let body = format!("wsh(sortedmulti({required},{}))", signers.join(","));
        let descriptor = checksummed(&body);
        let decoded = accepted(Descriptor::read(&Secp256k1, descriptor.as_bytes()));
        assert_eq!(decoded.threshold(), (required as u8, count));
        for (position, key) in keys.iter().enumerate() {
            let (fingerprint, origin, tpub) = decoded.signer(position).unwrap();
            assert_eq!(fingerprint, *key.fingerprint().as_bytes());
            assert_eq!(tpub, key.to_string().as_bytes());
            assert_eq!(origin, key.fingerprint().to_string().as_bytes());
            for branch in [false, true] {
                let index = random.next() as u32 & 0x7fff_ffff;
                let path = [branch as u32, index].map(|n| ChildNumber::from_normal_idx(n).unwrap());
                let expected = key.derive_pub(&secp, &path).unwrap().public_key.serialize();
                assert_eq!(
                    accepted(decoded.public_child(&Secp256k1, position, branch, index)),
                    expected
                );
            }
        }
    }
}

#[test]
fn official_public_derivation_steps() {
    let vectors: Vec<(String, Vec<[String; 3]>)> =
        serde_json::from_str(include_str!("../data/bip32.json")).unwrap();
    let secp = Context::new();
    let other = Xpub::from_priv(
        &secp,
        &Xpriv::new_master(NetworkKind::Test, &[42; 32]).unwrap(),
    );
    for (vector, parent_index, branch) in [(0, 1, 1), (1, 0, 0), (1, 2, 1)] {
        let chain = &vectors[vector].1;
        let [parent_path, parent, _] = &chain[parent_index];
        let mut parent: Xpub = parent.parse().unwrap();
        parent.network = NetworkKind::Test;
        let child: Xpub = chain[parent_index + 1][1].parse().unwrap();
        assert_eq!(
            parent
                .derive_pub(&secp, &[ChildNumber::Normal { index: branch }])
                .unwrap()
                .public_key,
            child.public_key
        );
        let origin = &parent_path[1..];
        let body = format!(
            "wsh(sortedmulti(2,[11111111{origin}]{parent}/<0;1>/*,[22222222]{other}/<0;1>/*))"
        );
        let text = checksummed(&body);
        let decoded = accepted(Descriptor::read(&Secp256k1, text.as_bytes()));
        let expected = child
            .derive_pub(&secp, &[ChildNumber::Normal { index: 37 }])
            .unwrap();
        assert_eq!(
            accepted(decoded.public_child(&Secp256k1, 0, branch == 1, 37)),
            expected.public_key.serialize()
        );
    }
}

#[test]
fn descriptor_refusals() {
    let secp = Context::new();
    let a = Xpub::from_priv(
        &secp,
        &Xpriv::new_master(NetworkKind::Test, &[1; 32]).unwrap(),
    );
    let b = Xpub::from_priv(
        &secp,
        &Xpriv::new_master(NetworkKind::Test, &[2; 32]).unwrap(),
    );
    let body = |m, origin: &str, key: &str| {
        format!("wsh(sortedmulti({m},[00000000]{a}/<0;1>/*,[{origin}]{key}/<0;1>/*))")
    };
    let mut invalid = b.encode();
    invalid[45..].fill(0xff);
    let bad_point = bitcoin::base58::encode_check(&invalid);
    let bad_checksum = format!("{}#qqqqqqqq", body(2, "12345678", &b.to_string()));
    for (text, expected) in [
        (
            checksummed(&body(1, "12345678", &b.to_string())),
            Refusal::DescriptorThreshold,
        ),
        (
            checksummed(&body(2, "12345678/0h", &b.to_string())),
            Refusal::DescriptorOrigin,
        ),
        (
            checksummed(&body(2, "12345678", &a.to_string())),
            Refusal::DuplicateSigner,
        ),
        (
            checksummed(&body(2, "12345678", &bad_point)),
            Refusal::DescriptorExtendedKey,
        ),
        (bad_checksum, Refusal::DescriptorChecksum),
    ] {
        assert!(
            Descriptor::read(&Secp256k1, text.as_bytes()).err() == Some(expected),
            "expected {}",
            name(expected)
        );
    }
    assert_eq!(descriptor_checksum(b"raw(deadbeef)"), Some(*b"89f8spxm"));
}

const WORDS: &[u8] = b"legal winner thank year wave sausage worth useful legal winner thank yellow";
const PASSPHRASE: &[u8] = b"TREZOR";

/// Reports one private child as invalid, with all other operations supplied by the usual curve.
struct InvalidChild([u8; 32]);

impl Curve for InvalidChild {
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        Secp256k1.public_key(secret)
    }
    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        Secp256k1
            .add(secret, tweak)
            .filter(|child| child != &self.0)
    }
    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]> {
        Secp256k1.tweak_public(key, tweak)
    }
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        Secp256k1.negate(secret)
    }
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        Secp256k1.sign(secret, digest)
    }
    fn verify(&self, key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        Secp256k1.verify(key, digest, signature)
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        Secp256k1.sign_schnorr(secret, digest)
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        Secp256k1.verify_schnorr(key, digest, signature)
    }
}

fn descriptor_body(
    keys: &[Xpub],
    fingerprints: &[bitcoin::bip32::Fingerprint],
    required: usize,
    account: u32,
) -> String {
    let signers = keys
        .iter()
        .zip(fingerprints)
        .map(|(key, fp)| format!("[{fp}/48h/1h/{account}'/2h]{key}/<0;1>/*"))
        .collect::<Vec<_>>();
    format!("wsh(sortedmulti({required},{}))", signers.join(","))
}

fn accounts(account: u32, signers: usize) -> (Vec<Xpub>, Vec<bitcoin::bip32::Fingerprint>) {
    let secp = Context::new();
    let path = [48, 1, account, 2].map(|n| ChildNumber::from_hardened_idx(n).unwrap());
    let seed = accepted(oxivault_signer_core::seed_from_words(WORDS, PASSPHRASE));
    (0..signers)
        .map(|i| {
            let other = [i as u8; 32];
            let seed = if i == 0 { seed.as_slice() } else { &other };
            let root = Xpriv::new_master(NetworkKind::Test, seed).unwrap();
            (
                Xpub::from_priv(&secp, &root.derive_priv(&secp, &path).unwrap()),
                root.fingerprint(&secp),
            )
        })
        .unzip()
}

#[test]
fn wallet_approval_and_sorted_scripts() {
    use miniscript::{Descriptor as Reference, DescriptorPublicKey};
    use oxivault_signer_core::{Key, Master, WalletAnswer, WalletPage, WalletSession};
    let master = accepted(Master::from_words(&Secp256k1, WORDS, PASSPHRASE));
    for (required, signers) in [(2, 2), (2, 3), (3, 5)] {
        let account = signers as u32;
        let (keys, fprs) = accounts(account, signers);
        let text = checksummed(&descriptor_body(&keys, &fprs, required, account));
        let mut session = accepted(WalletSession::new(&Secp256k1, &master, text.as_bytes()));
        let (mut seen, mut warned) = (0, false);
        for _ in 1..session.page_count() {
            match accepted(session.page()) {
                WalletPage::Signer {
                    this_device,
                    number,
                    tpub,
                    ..
                } => {
                    assert_eq!(tpub, keys[number - 1].to_string().as_bytes());
                    assert_eq!(this_device, number == 1);
                    seen += 1;
                }
                WalletPage::AllSignersRequired => warned = true,
                _ => {}
            }
            let WalletAnswer::Reading(same) = session.press(Key::Approve) else {
                panic!("early approval");
            };
            let WalletAnswer::Reading(next) = same.press(Key::Next) else {
                panic!("next page");
            };
            session = next;
        }
        assert_eq!((seen, warned), (signers, required == signers));
        assert!(matches!(accepted(session.page()), WalletPage::Approve));
        let WalletAnswer::Approved(wallet) = session.press(Key::Approve) else {
            panic!("last page did not approve");
        };
        let branches = text
            .parse::<Reference<DescriptorPublicKey>>()
            .unwrap()
            .into_single_descriptors()
            .unwrap();
        for (branch, descriptor) in branches.iter().enumerate() {
            for index in [0, 1, 20, 99_999, 2_147_483_647] {
                let expected = descriptor.at_derivation_index(index).unwrap();
                let witness = accepted(wallet.witness_script(&Secp256k1, branch != 0, index));
                assert_eq!(
                    witness.bytes(),
                    expected.explicit_script().unwrap().as_bytes()
                );
                assert_eq!(
                    witness.program().as_slice(),
                    expected.script_pubkey().as_bytes()
                );
                if branch == 0 {
                    let text = accepted(wallet.receiving_address(&Secp256k1, index));
                    assert_eq!(
                        text.as_bytes(),
                        expected
                            .address(bitcoin::Network::Testnet)
                            .unwrap()
                            .to_string()
                            .as_bytes()
                    );
                }
            }
        }
        let mut wrong = keys.clone();
        wrong[0].chain_code = [99; 32].into();
        let bad = checksummed(&descriptor_body(&wrong, &fprs, required, account));
        assert!(
            WalletSession::new(&Secp256k1, &master, bad.as_bytes()).err()
                == Some(Refusal::KeyMismatch)
        );
        let mut wrong_key = keys.clone();
        wrong_key[0].public_key = Xpub::from_priv(
            &Context::new(),
            &Xpriv::new_master(NetworkKind::Test, &[0x91; 32]).unwrap(),
        )
        .public_key;
        let bad = checksummed(&descriptor_body(&wrong_key, &fprs, required, account));
        assert!(
            WalletSession::new(&Secp256k1, &master, bad.as_bytes()).err()
                == Some(Refusal::KeyMismatch)
        );
        let bad = checksummed(&descriptor_body(&keys, &fprs, required, account + 1));
        assert!(
            WalletSession::new(&Secp256k1, &master, bad.as_bytes()).err()
                == Some(Refusal::KeyMismatch)
        );
    }
}

#[test]
fn shared_payment_digest_and_refusals() {
    use bitcoin::absolute::LockTime;
    use bitcoin::bip32::DerivationPath;
    use bitcoin::psbt::Psbt as Reference;
    use bitcoin::sighash::{EcdsaSighashType, SighashCache};
    use bitcoin::transaction::Version;
    use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Witness};
    use oxivault_signer_core::{
        Destination, Key, Master, Psbt, SharedPaymentAnswer, SharedPaymentSession, SharedReview,
        Signature, WalletAnswer, WalletKey, WalletSession,
    };

    let secp = Context::new();
    let master = accepted(Master::from_words(&Secp256k1, WORDS, PASSPHRASE));
    let account = 3;
    let (keys, fprs) = accounts(account, 3);
    let text = checksummed(&descriptor_body(&keys, &fprs, 3, account));
    let mut session = accepted(WalletSession::new(&Secp256k1, &master, text.as_bytes()));
    while session.position() + 1 < session.page_count() {
        let WalletAnswer::Reading(next) = session.press(Key::Next) else {
            panic!()
        };
        session = next;
    }
    let WalletAnswer::Approved(wallet) = session.press(Key::Approve) else {
        panic!()
    };
    let input = accepted(wallet.witness_script(&Secp256k1, false, 4));
    let change = accepted(wallet.witness_script(&Secp256k1, true, 7));
    let funding = Transaction {
        version: Version::TWO,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint::null(),
            ..TxIn::default()
        }],
        output: vec![TxOut {
            value: Amount::from_sat(50_000),
            script_pubkey: ScriptBuf::from_bytes(input.program().to_vec()),
        }],
    };
    let tx = Transaction {
        version: Version::TWO,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint {
                txid: funding.compute_txid(),
                vout: 0,
            },
            script_sig: ScriptBuf::new(),
            sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
            witness: Witness::new(),
        }],
        output: vec![
            TxOut {
                value: Amount::from_sat(30_000),
                script_pubkey: ScriptBuf::from_bytes([&[0, 20], &[0x65; 20][..]].concat()),
            },
            TxOut {
                value: Amount::from_sat(19_000),
                script_pubkey: ScriptBuf::from_bytes(change.program().to_vec()),
            },
        ],
    };
    let mut psbt = Reference::from_unsigned_tx(tx).unwrap();
    let witness = ScriptBuf::from_bytes(input.bytes().to_vec());
    psbt.inputs[0].non_witness_utxo = Some(funding);
    psbt.inputs[0].witness_script = Some(witness.clone());

    let claim = |signer: usize, branch: u32, index: u32| {
        let suffix = [branch, index].map(|n| ChildNumber::from_normal_idx(n).unwrap());
        let mut path = [48, 1, account, 2]
            .map(|n| ChildNumber::from_hardened_idx(n).unwrap())
            .to_vec();
        path.extend(suffix);
        (
            keys[signer].derive_pub(&secp, &suffix).unwrap().public_key,
            (fprs[signer], DerivationPath::from(path)),
        )
    };
    psbt.inputs[0]
        .bip32_derivation
        .extend([claim(0, 0, 4), (claim(2, 1, 99).0, claim(1, 0, 4).1)]);
    psbt.outputs[1].bip32_derivation.extend([claim(0, 1, 7)]);
    let original = psbt.serialize();
    let mut room = [WalletKey::EMPTY; 3];
    let review = accepted(SharedReview::new(
        &Secp256k1,
        &wallet,
        accepted(Psbt::parse(&original)),
        &mut room,
    ));
    assert_eq!(review.fee(), 1_000);
    assert!(matches!(
        accepted(review.output(1)).destination,
        Destination::Change(_)
    ));

    let mut session = accepted(SharedPaymentSession::new(review));
    let mut saw_shared = false;
    while session.position() + 1 < session.page_count() {
        saw_shared |= accepted(session.page()).title.as_bytes() == b"Shared wallet";
        let SharedPaymentAnswer::Reading(same) = session.press(Key::Approve) else {
            panic!("early approval");
        };
        let SharedPaymentAnswer::Reading(next) = same.press(Key::Next) else {
            panic!()
        };
        session = next;
    }
    assert!(saw_shared);
    let SharedPaymentAnswer::Approved(request) = session.press(Key::Approve) else {
        panic!()
    };
    let expected = SighashCache::new(&psbt.unsigned_tx)
        .p2wsh_signature_hash(0, &witness, Amount::from_sat(50_000), EcdsaSighashType::All)
        .unwrap();
    let sign = accepted(request.to_sign(0));
    use bitcoin::hashes::Hash as _;
    assert_eq!(sign.digest, expected.to_byte_array());
    let mut file = vec![0; original.len() + 110];
    let size = accepted(request.sign(&Secp256k1, &mut [Signature::EMPTY], &mut file));
    let seed = accepted(oxivault_signer_core::seed_from_words(WORDS, PASSPHRASE));
    let root = Xpriv::new_master(NetworkKind::Test, &seed).unwrap();
    let mut path = [48, 1, account, 2]
        .map(|n| ChildNumber::from_hardened_idx(n).unwrap())
        .to_vec();
    for branch in [0, 1] {
        path.push(ChildNumber::from_normal_idx(branch).unwrap());
        let child = root
            .derive_priv(&secp, &path)
            .unwrap()
            .private_key
            .secret_bytes();
        path.pop();
        let mut output = vec![0; file.len()];
        let signed = request.sign(&InvalidChild(child), &mut [Signature::EMPTY], &mut output);
        if branch == 0 {
            assert!(signed == Err(Refusal::InvalidKey));
            assert!(output.iter().all(|byte| *byte == 0));
        } else {
            assert!(
                signed == Ok(size),
                "the unused private branch refused signing"
            );
            assert_eq!(&output[..size], &file[..size]);
        }
    }
    let signed = Reference::deserialize(&file[..size]).unwrap();
    assert_eq!(signed.inputs[0].partial_sigs.len(), 1);
    let (key, signature) = signed.inputs[0].partial_sigs.iter().next().unwrap();
    assert_eq!(key.inner.serialize(), input.own_key);
    assert_eq!(signature.sighash_type, EcdsaSighashType::All);
    secp.verify_ecdsa(
        &bitcoin::secp256k1::Message::from_digest(expected.to_byte_array()),
        &signature.signature,
        &key.inner,
    )
    .unwrap();

    let maps = common::split(&file[..size]).unwrap();
    let mut expected_maps = common::split(&original).unwrap();
    expected_maps[1].push(maps[1].last().unwrap().clone());
    assert_eq!(common::join(&expected_maps), file[..size]);

    // The existing signature belongs to this device. Refuse a second insertion.
    let mut slots = [WalletKey::EMPTY; 3];
    let replay = accepted(SharedReview::new(
        &Secp256k1,
        &wallet,
        accepted(Psbt::parse(&file[..size])),
        &mut slots,
    ));
    let mut replay = accepted(SharedPaymentSession::new(replay));
    while replay.position() + 1 < replay.page_count() {
        let SharedPaymentAnswer::Reading(next) = replay.press(Key::Next) else {
            panic!()
        };
        replay = next;
    }
    let SharedPaymentAnswer::Approved(replay) = replay.press(Key::Approve) else {
        panic!()
    };
    assert!(matches!(
        replay.sign(
            &Secp256k1,
            &mut [Signature::EMPTY],
            &mut vec![0; size + 110]
        ),
        Err(Refusal::AlreadySigned)
    ));

    let mut returned = psbt.clone();
    returned.unsigned_tx.output[1].script_pubkey = ScriptBuf::from_bytes(input.program().to_vec());
    returned.outputs[1].bip32_derivation = [claim(0, 0, 4)].into_iter().collect();
    let bytes = returned.serialize();
    let mut room = [WalletKey::EMPTY; 3];
    let review = accepted(SharedReview::new(
        &Secp256k1,
        &wallet,
        accepted(Psbt::parse(&bytes)),
        &mut room,
    ));
    let Destination::OwnAddress(path, address) = accepted(review.output(1)).destination else {
        panic!("a receiving output must be shown with its address and path");
    };
    assert_eq!((path.change, path.index), (false, 4));
    assert_eq!(
        address.as_bytes(),
        accepted(wallet.receiving_address(&Secp256k1, 4)).as_bytes()
    );

    for (edit, refusal) in [
        (0, Refusal::WitnessScriptMissing),
        (1, Refusal::ScriptMismatch),
        (2, Refusal::NoPreviousTransaction),
        (3, Refusal::KeyMismatch),
        (4, Refusal::ScriptMismatch),
        (5, Refusal::ScriptMismatch),
        (6, Refusal::ScriptMismatch),
        (7, Refusal::UnexpectedPath),
        (8, Refusal::UnexpectedPath),
        (9, Refusal::ScriptMismatch),
        (10, Refusal::ScriptMismatch),
    ] {
        let mut bad = psbt.clone();
        match edit {
            0 => bad.inputs[0].witness_script = None,
            1 => {
                bad.inputs[0].witness_script = Some(ScriptBuf::from_bytes(change.bytes().to_vec()))
            }
            2 => {
                let mut second = bad.unsigned_tx.input[0].clone();
                second.previous_output.vout = 1;
                bad.unsigned_tx.input.push(second);
                let mut missing = bad.inputs[0].clone();
                missing.non_witness_utxo = None;
                bad.inputs.push(missing);
            }
            3 => {
                bad.inputs[0].bip32_derivation.remove(&claim(0, 0, 4).0);
                let (_, origin) = claim(0, 0, 4);
                bad.inputs[0]
                    .bip32_derivation
                    .insert(claim(2, 0, 4).0, origin);
            }
            4 | 5 => {
                let mut script = change.bytes().to_vec();
                if edit == 4 {
                    let other = claim(1, 1, 7).0.serialize();
                    let from = script.windows(33).position(|key| key == other).unwrap();
                    script[from..from + 33].copy_from_slice(&claim(2, 1, 8).0.serialize());
                } else {
                    script[0] = 0x52; // Same three keys, two signatures instead of three.
                }
                bad.unsigned_tx.output[1].script_pubkey = ScriptBuf::from_bytes(script).to_p2wsh();
            }
            6 | 9 | 10 => {
                // The funding transaction actually commits to the altered script.
                let mut script = input.bytes().to_vec();
                if edit == 6 {
                    let (first, rest) = script[2..69].split_at_mut(33);
                    first.swap_with_slice(&mut rest[1..]);
                } else {
                    // Substitute a cosigner, or remove our key while retaining our claim.
                    let mut points = [claim(0, 0, 4).0, claim(1, 0, 4).0, claim(2, 0, 4).0];
                    points[usize::from(edit == 9)] = claim(1, 0, 5).0;
                    points.sort_unstable();
                    for (slot, point) in script[1..103]
                        .as_chunks_mut::<34>()
                        .0
                        .iter_mut()
                        .zip(points)
                    {
                        slot[1..].copy_from_slice(&point.serialize());
                    }
                }
                let script = ScriptBuf::from_bytes(script);
                let prev = bad.inputs[0].non_witness_utxo.as_mut().unwrap();
                prev.output[0].script_pubkey = script.to_p2wsh();
                bad.unsigned_tx.input[0].previous_output.txid = prev.compute_txid();
                bad.inputs[0].witness_script = Some(script);
            }
            7 => {
                let (own, (fingerprint, origin)) = claim(0, 0, 4);
                let mut wrong = origin.as_ref().to_vec();
                wrong[2] = ChildNumber::from_hardened_idx(account + 1).unwrap();
                let other = accounts(account + 1, 3).0[0]
                    .derive_pub(&secp, &[wrong[4], wrong[5]])
                    .unwrap()
                    .public_key;
                bad.inputs[0].bip32_derivation.remove(&own);
                bad.inputs[0]
                    .bip32_derivation
                    .insert(other, (fingerprint, wrong.into()));
            }
            _ => {
                let path: DerivationPath = "m/84'/1'/0'/0/0".parse().unwrap();
                let seed = accepted(oxivault_signer_core::seed_from_words(WORDS, PASSPHRASE));
                let master = Xpriv::new_master(NetworkKind::Test, &seed).unwrap();
                let pubkey =
                    Xpub::from_priv(&secp, &master.derive_priv(&secp, &path).unwrap()).public_key;
                let mut prev = psbt.inputs[0].non_witness_utxo.clone().unwrap();
                prev.output[0].script_pubkey =
                    ScriptBuf::new_p2wpkh(&bitcoin::CompressedPublicKey(pubkey).wpubkey_hash());
                let outpoint = OutPoint {
                    txid: prev.compute_txid(),
                    vout: 0,
                };
                bad.unsigned_tx.input.push(TxIn {
                    previous_output: outpoint,
                    ..psbt.unsigned_tx.input[0].clone()
                });
                let mut single = bitcoin::psbt::Input {
                    non_witness_utxo: Some(prev),
                    ..Default::default()
                };
                single.bip32_derivation.insert(pubkey, (fprs[0], path));
                bad.inputs.push(single);
            }
        }
        let file = bad.serialize();
        let mut room = [WalletKey::EMPTY; 4];
        let parsed = accepted(Psbt::parse(&file));
        assert!(
            SharedReview::new(&Secp256k1, &wallet, parsed, &mut room).err() == Some(refusal),
            "{}",
            name(refusal)
        );
    }
}
