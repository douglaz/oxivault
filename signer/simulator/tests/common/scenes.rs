//! What the user does in each scene, and what is on the card. The tests of the simulator play them, and so
//! do the journeys on an emulated device, which must show the same.

use super::*;
use oxivault_signer_core::Splitter;
use oxivault_signer_screen::LARGEST;

pub struct Scene {
    pub files: Vec<(String, Vec<u8>)>,
    /// The steps, from the wallet of the test words on or from the first page.
    pub script: String,
    pub locked: bool,
}

/// Those with a stored picture.
pub const ALL: [&str; 21] = [
    "journey",
    "words",
    "wrong-words",
    "passphrase",
    "outputs",
    "no-payment",
    "refusals",
    "no-previous",
    "other-wallet",
    "files",
    "no-file",
    "too-large",
    "account",
    "taproot-account",
    "codes",
    "wrong-codes",
    "bad-scanner",
    "words-code",
    "start",
    "cancelled",
    "locked",
];

/// The texts of the QR codes that a wallet would show for a file.
pub fn codes(file: &[u8]) -> Vec<Vec<u8>> {
    let splitter = Splitter::new(file, 300).ok().unwrap();
    let texts = (0..splitter.total()).map(|i| {
        let mut text = vec![0; 300];
        let length = splitter.part(i, &mut text).ok().unwrap();
        text[..length].to_vec()
    });
    texts.collect()
}

/// Reads a file from its first page to its last.
pub fn review(file: &[u8]) -> Scene {
    let next = pages(file).len() - 1;
    unlocked(
        &[("a.psbt", file)],
        &format!("enter\nenter\nenter {next}\n"),
    )
}

fn unlocked(files: &[(&str, &[u8])], script: &str) -> Scene {
    let files = files.iter().map(|(n, b)| (n.to_string(), b.to_vec()));
    Scene {
        files: files.collect(),
        script: script.into(),
        locked: false,
    }
}

fn from_the_start(script: &str) -> Scene {
    Scene {
        files: vec![],
        script: script.into(),
        locked: true,
    }
}

/// The first input loses its previous transaction, which is a field with the one byte 0 as its name.
fn without_previous(file: &[u8]) -> Vec<u8> {
    let mut at = 5;
    // Behind the map for the whole file, which has one field: 1, 0, the length, and the transaction.
    at += 3 + file[at + 2] as usize + 1;
    let end = at + 3 + file[at + 2] as usize;
    assert_eq!(file[at..at + 2], [1, 0]);
    [&file[..at], &file[end..]].concat()
}

/// Three coins, and three QR codes at least.
pub fn three_coins() -> Vec<u8> {
    let coins = [0, 1, 2].map(|i| (at(false, i), 40_000_000));
    psbt(&coins, &[(119_990_000, shop())])
}

/// Request and response for the public BIP-39 test words, checked by Core in regtest.py.
pub fn message(response: bool) -> Vec<u8> {
    let line = include_str!("../../../compare/data/message.txt")
        .lines()
        .nth(response as usize)
        .unwrap();
    (0..line.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&line[i..i + 2], 16).unwrap())
        .collect()
}

pub fn scene(name: &str) -> Scene {
    let coins = [(at(false, 0), 100_000_000)];
    match name {
        "message" => {
            let mut script = String::new();
            for page in 0..4 {
                script += &format!("enter {}\ncancel\nenter\n", 2 + page);
            }
            script += "enter 5\ntype y\nenter 2\n";
            unlocked(&[("proof.psbt", &message(false))], &script)
        }
        "message-qr" => unlocked(
            &[("codes", &codes(&message(false)).join(&b'\n'))],
            "down\nenter\nscan codes\nenter 3\ntype y\nenter 2\ndown\nenter\ntick 5\n",
        ),
        // Next to the last page, back again, and an approval that comes too early.
        "journey" => unlocked(
            &[
                ("lunch.psbt", &payment()),
                ("notes.txt", b"not for signing"),
            ],
            "enter\nenter\nright\ntype y\nleft\nenter 5\ntype y\nenter\nenter\ndown 2\nenter\n",
        ),
        "words" => from_the_start(
            "enter
enter
# No word begins like this, so the last letter is not taken.
type xq
delete
# The third word with these letters, and one in the second part of the list.
type ca
down 2
enter
type s
down 7
up
enter
# The last word goes away, letter keys and all.
delete
type act
enter
cancel",
        ),
        // The last word is wrong, so the checksum is.
        "wrong-words" => {
            let wrong = UNLOCK.replace(
                "type yell\nenter\nenter\ntype TREZOR\nenter\n",
                "type zoo\nenter\nenter\nenter\n",
            );
            from_the_start(&format!(
                "{wrong}enter\ndelete\ntype yell\nenter\nenter\ntype TREZORR\ndelete\nenter\n"
            ))
        }
        "passphrase" => {
            let unlock = UNLOCK.replace("type TREZOR\nenter\n", "");
            from_the_start(&format!("{unlock}type {}\n", long_passphrase()))
        }
        "outputs" => {
            let data = To::Script([&[0x6a, 40][..], &(0..40).collect::<Vec<u8>>()].concat());
            let outputs = [
                (1_000_000, taproot(7)),
                (0, data),
                (2_000_000, To::Own(at(false, 9))),
                (90_000_000, To::Own(at(true, 0))),
            ];
            review(&psbt(&coins, &outputs))
        }
        "no-payment" => review(&psbt(&coins, &[(99_999_000, To::Own(at(true, 0)))])),
        "refusals" => {
            let good = payment();
            let mut false_amount = good.clone();
            let coin = 60_000_000u64.to_le_bytes();
            let place = good.windows(8).position(|w| w == coin).unwrap();
            false_amount[place] += 1;
            let files: [(&str, &[u8]); 3] = [
                ("1-dishonest.psbt", &false_amount),
                ("2-short.psbt", &good[..good.len() - 1]),
                ("3-text.psbt", b"cHNidP8="),
            ];
            let one = |i| format!("enter\ndown {i}\nenter\nenter\n");
            unlocked(&files, &[0, 1, 2].map(one).concat())
        }
        // The file names a transaction, and does not bring it along.
        "no-previous" => {
            let bare = without_previous(&payment());
            unlocked(&[("bare.psbt", &bare)], "enter\nenter\nenter\n")
        }
        // The words are right, and the passphrase is not.
        "other-wallet" => {
            let unlock = UNLOCK.replace("type TREZOR\n", "type TREZOR2\n");
            Scene {
                files: vec![("a.psbt".into(), payment())],
                script: format!("{unlock}enter\nenter\nenter\n"),
                locked: true,
            }
        }
        "cancelled" => unlocked(
            &[("a.psbt", &payment())],
            "enter\nenter\nenter 3\ncancel\nenter\n",
        ),
        // Down to the second part of the list, and further than its end.
        "files" => {
            let long = "a-name-that-does-not-fit-into-one-row-of-the-screen.psbt";
            let mut names = vec![long.to_string()];
            names.extend((0..8).map(|i| format!("file {i}.psbt")));
            Scene {
                files: names.into_iter().map(|name| (name, payment())).collect(),
                script:
                    "enter\ndown 10\nup 20\nenter\nenter 4\ntype y\nenter\nenter\nenter\nenter\n"
                        .into(),
                locked: false,
            }
        }
        "no-file" => unlocked(&[], "enter\nenter\n"),
        "too-large" => unlocked(&[("large.psbt", &vec![0; LARGEST + 1])], "enter\nenter\n"),
        "taproot-account" => unlocked(&[], "down 2\nenter\ndown\nenter 4\ndown\nenter\nenter\n"),
        "account" => unlocked(
            &[],
            "down 2\nenter 2\ntype 21\ndelete 2\nenter\nenter\nenter\ndown\nenter\nenter\n",
        ),
        // The last part first, and one of them twice. Then the same file from the card.
        "codes" => {
            let file = three_coins();
            let mut texts = codes(&file);
            texts.reverse();
            texts.insert(1, texts[0].clone());
            unlocked(
                &[("codes", &texts.join(&b'\n')), ("a.psbt", &file)],
                "down\nenter\nscan codes\nenter 3\ntype y\ndown\nenter\ntick\nright\nleft 3\nenter\n\
                 enter\nenter\ndown 2\nenter\nenter\nenter\nenter 3\ntype y\nenter\n",
            )
        }
        "wrong-codes" => {
            let one = codes(&payment());
            let other = codes(&psbt(
                &[(at(false, 3), 60_000_000)],
                &[(59_990_000, shop())],
            ));
            assert_ne!(one.len(), other.len());
            unlocked(
                &[
                    ("0", b"https://example.org"),
                    ("1", &one[0]),
                    ("2", &other[1]),
                ],
                "down\nenter\nscan 0\nenter\ndown\nenter\nscan 1\nscan 2\nenter\ndown\nenter\ncancel\n",
            )
        }
        "bad-scanner" => {
            let texts = codes(&payment());
            unlocked(
                &[("1", &texts[0]), ("2", &texts[1])],
                "down\nenter\nscan 1\ngarbled\ngarbled\nscan 2\ncancel\nmute\ndown\nenter\nenter\n",
            )
        }
        // Each kind of code where the other one belongs, the words, and the check of a backup with the right
        // passphrase and with another one.
        "words-code" => Scene {
            files: vec![
                ("payment".into(), codes(&payment()).remove(0)),
                ("words".into(), WORDS_CODE.into()),
            ],
            script: "enter\ndown\nenter\nscan payment\nenter\ndown\nenter\ngarbled\nscan words\n\
                     enter\ndown\nenter\ntype TREZOR\nenter\ndown\nenter\nscan words\nenter\n\
                     down 8\nenter\ndown\nenter\nscan words\ntype TREZOR\nenter 2\n\
                     down 8\nenter\ndown\nenter\nscan words\ntype TREZOR2\nenter 2\n\
                     down 8\n"
                .to_string()
                // One word is another one, which does not spoil the checksum.
                + &UNLOCK.replace("type year", "type abse")
                + "enter\n",
            locked: true,
        },
        // What the scanner reads is no key.
        "locked" => unlocked(
            &[("1", &codes(&payment())[0])],
            "down\ntick 1199\nenter\ntick 1180\nscan 1\ntick 20\nenter\n",
        ),
        "start" => unlocked(&[], "down 4\nenter\nenter\n"),
        _ => panic!("no scene {name}"),
    }
}

/// Every character that a passphrase can have, and more of them than fit on the display.
pub fn long_passphrase() -> String {
    let all = (b' '..=b'~').map(char::from);
    all.clone().chain(all).collect()
}
