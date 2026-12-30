//! The independent registration vector and the saved-wallet confirmation.

use oxivault_signer_core::{descriptor_checksum, Refusal};
use oxivault_signer_curve::Secp256k1;

mod common;
use common::accepted;

const WORDS: &[u8] = b"legal winner thank year wave sausage worth useful legal winner thank yellow";
const PASSPHRASE: &[u8] = b"TREZOR";

fn checksummed(body: &str) -> String {
    let check = descriptor_checksum(body.as_bytes()).unwrap();
    format!("{body}#{}", std::str::from_utf8(&check).unwrap())
}

#[test]
fn saved_wallet_approval() {
    use oxivault_signer_core::{
        save_approval, Key, Master, OpenApproval, RegisteredAnswer, RegisteredSession,
        WalletAnswer, WalletSession, APPROVAL_MAGIC,
    };

    let curve = &Secp256k1;
    let [name, body, code] = include_str!("../data/shared-approval.txt")
        .lines()
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    let master = accepted(Master::from_words(curve, WORDS, PASSPHRASE));
    let descriptor = checksummed(body);
    let mut session = accepted(WalletSession::new(curve, &master, descriptor.as_bytes()));
    for _ in 1..session.page_count() {
        let WalletAnswer::Reading(next) = session.press(Key::Next) else {
            panic!()
        };
        session = next;
    }
    let WalletAnswer::Approved(wallet) = session.press(Key::Approve) else {
        panic!()
    };
    let mut output = [0; 1024];
    let length = accepted(save_approval(curve, &wallet, name.as_bytes(), &mut output));
    let file = &output[..length];
    let code_at = APPROVAL_MAGIC.len() + 1 + name.len();
    let text_at = code_at + 64;
    let actual = file[code_at..text_at]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    assert_eq!(actual, code);
    assert_eq!(&file[text_at..], descriptor.as_bytes());

    let OpenApproval::Confirm(restored) = accepted(RegisteredSession::open(curve, &master, file))
    else {
        panic!()
    };
    let page = restored.page();
    assert_eq!(page.name, name.as_bytes());
    assert_eq!((page.required, page.signers), (2, 3));
    assert_eq!(
        page.fingerprints[..3],
        [
            [0x1d, 0xdb, 4, 0x0f],
            [0x4b, 0xa4, 0x36, 3],
            [0x8d, 0xfc, 0x9b, 0x34]
        ]
    );
    let RegisteredAnswer::Reading(restored) = restored.press(Key::Next) else {
        panic!("early approval")
    };
    assert!(matches!(
        restored.press(Key::Cancel),
        RegisteredAnswer::Cancelled
    ));
    let OpenApproval::Confirm(restored) = accepted(RegisteredSession::open(curve, &master, file))
    else {
        panic!()
    };
    let RegisteredAnswer::Approved(reopened) = restored.press(Key::Approve) else {
        panic!()
    };
    assert_eq!(
        accepted(reopened.receiving_address(curve, 0)).as_bytes(),
        accepted(wallet.receiving_address(curve, 0)).as_bytes()
    );

    let wrong = |master: &Master, file: &[u8]| {
        assert!(matches!(
            accepted(RegisteredSession::open(curve, master, file)),
            OpenApproval::WrongCode(_)
        ))
    };
    for i in (code_at - name.len())..text_at {
        let mut changed = file.to_vec();
        changed[i] ^= 1;
        wrong(&master, &changed);
    }
    let mut changed = file[..text_at].to_vec();
    changed.extend_from_slice(checksummed(&body.replacen("(2,", "(3,", 1)).as_bytes());
    wrong(&master, &changed);
    let other = accepted(Master::from_words(curve, WORDS, b"Other passphrase"));
    wrong(&other, file);
    assert!(matches!(
        RegisteredSession::open(curve, &master, &file[..text_at - 1]),
        Err(Refusal::ApprovalFile)
    ));
    assert!(matches!(
        save_approval(curve, &wallet, b"\n", &mut output),
        Err(Refusal::ApprovalName)
    ));
}
