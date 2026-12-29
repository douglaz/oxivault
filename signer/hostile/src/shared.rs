//! Damaged descriptors and partial payments for a test shared wallet.

use std::sync::LazyLock;

use bitcoin::absolute::LockTime;
use bitcoin::bip32::{ChildNumber, DerivationPath, Xpriv, Xpub};
use bitcoin::transaction::Version;
use bitcoin::{Amount, NetworkKind, OutPoint, ScriptBuf, Transaction, TxIn, TxOut};
use oxivault_signer_core::{
    descriptor_checksum, Descriptor, Key, Psbt, SharedPaymentAnswer, SharedPaymentSession,
    SharedReview, SharedWallet, Signature, WalletAnswer, WalletKey, WalletSession, MAX_INPUTS,
    MAX_OUTPUTS,
};

use crate::wallet::{PASSPHRASE, WALLET, WORDS};

static DESCRIPTOR: LazyLock<String> = LazyLock::new(|| {
    let seed = bip39::Mnemonic::parse(WORDS).unwrap().to_seed(PASSPHRASE);
    let path = [48, 1, 0, 2].map(|n| ChildNumber::from_hardened_idx(n).unwrap());
    let expression = |seed: &[u8]| {
        let root = Xpriv::new_master(NetworkKind::Test, seed).unwrap();
        let account = root.derive_priv(&WALLET.library, &path).unwrap();
        let key = Xpub::from_priv(&WALLET.library, &account);
        format!(
            "[{}/48h/1h/0h/2h]{key}/<0;1>/*",
            root.fingerprint(&WALLET.library)
        )
    };
    let body = format!(
        "wsh(sortedmulti(2,{},{}))",
        expression(&seed),
        expression(&[55; 32])
    );
    let check = descriptor_checksum(body.as_bytes()).unwrap();
    format!("{body}#{}", std::str::from_utf8(&check).unwrap())
});

static APPROVED: LazyLock<SharedWallet<'static>> = LazyLock::new(|| {
    let mut session = WalletSession::new(&WALLET.curve, &WALLET.core, DESCRIPTOR.as_bytes())
        .ok()
        .unwrap();
    for _ in 1..session.page_count() {
        let WalletAnswer::Reading(next) = session.press(Key::Next) else {
            panic!()
        };
        session = next;
    }
    let WalletAnswer::Approved(wallet) = session.press(Key::Approve) else {
        panic!()
    };
    wallet
});

static PAYMENT: LazyLock<Vec<u8>> = LazyLock::new(|| {
    let script = APPROVED
        .witness_script(&WALLET.curve, false, 0)
        .ok()
        .unwrap();
    let spent = TxOut {
        value: Amount::from_sat(50_000),
        script_pubkey: ScriptBuf::from_bytes(script.program().to_vec()),
    };
    let previous = Transaction {
        version: Version::TWO,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint::null(),
            ..TxIn::default()
        }],
        output: vec![spent],
    };
    let tx = Transaction {
        version: Version::TWO,
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint {
                txid: previous.compute_txid(),
                vout: 0,
            },
            ..TxIn::default()
        }],
        output: vec![TxOut {
            value: Amount::from_sat(49_000),
            script_pubkey: ScriptBuf::from_bytes([&[0, 20][..], &[12; 20]].concat()),
        }],
    };
    let mut psbt = bitcoin::Psbt::from_unsigned_tx(tx).unwrap();
    let path = "m/48h/1h/0h/2h/0/0".parse::<DerivationPath>().unwrap();
    let key = bitcoin::secp256k1::PublicKey::from_slice(&script.own_key).unwrap();
    psbt.inputs[0]
        .bip32_derivation
        .insert(key, (WALLET.fingerprint.into(), path));
    psbt.inputs[0].non_witness_utxo = Some(previous);
    psbt.inputs[0].witness_script = Some(ScriptBuf::from_bytes(script.bytes().to_vec()));
    psbt.serialize()
});

fn alter(text: &mut [u8], bytes: &[u8]) {
    for &[low, high, change] in bytes.as_chunks().0 {
        let at = u16::from_le_bytes([low, high]) as usize % text.len();
        text[at] ^= change;
    }
}

pub fn run(bytes: &[u8]) {
    let Some((&mode, bytes)) = bytes.split_first() else {
        return;
    };
    if mode % 3 == 0 {
        let _ = Descriptor::read(&WALLET.curve, bytes);
        let mut body = DESCRIPTOR.as_bytes()[..DESCRIPTOR.len() - 9].to_vec();
        alter(&mut body, bytes);
        if let Some(check) = descriptor_checksum(&body) {
            body.push(b'#');
            body.extend(check);
            let _ = WalletSession::new(&WALLET.curve, &WALLET.core, &body);
        }
        return;
    }
    let mut candidate = PAYMENT.clone();
    let file = if mode % 3 == 1 {
        alter(&mut candidate, bytes);
        &candidate
    } else {
        bytes
    };
    let Ok(psbt) = Psbt::parse(file) else { return };
    let mut keys = [WalletKey::EMPTY; MAX_INPUTS + MAX_OUTPUTS];
    let Ok(review) = SharedReview::new(&WALLET.curve, &APPROVED, psbt, &mut keys) else {
        return;
    };
    let mut session = SharedPaymentSession::new(review).ok().unwrap();
    for _ in 1..session.page_count() {
        session.page().ok().unwrap();
        let SharedPaymentAnswer::Reading(next) = session.press(Key::Next) else {
            panic!()
        };
        session = next;
    }
    session.page().ok().unwrap();
    let SharedPaymentAnswer::Approved(request) = session.press(Key::Approve) else {
        panic!()
    };
    let mut space = [Signature::EMPTY; MAX_INPUTS];
    let mut signed = vec![0; file.len() + 109 * request.input_count()];
    if let Ok(n) = request.sign(&WALLET.curve, &mut space, &mut signed) {
        let parsed = Psbt::parse(&signed[..n]).ok().unwrap();
        assert_eq!(parsed.transaction().input_count(), request.input_count());
    }
}
