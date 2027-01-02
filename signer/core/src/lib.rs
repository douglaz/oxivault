//! The transaction review rules of a Bitcoin signer.
//!
//! [`Master::from_words`] makes the wallet of some seed words, and [`Psbt::parse`] reads a file.
//! [`Review::new`] takes both, and either refuses or returns what the user must be shown. A
//! [`Session`] leads the user through its pages. Only an approval on the last one gives a
//! [`SigningRequest`], which signs the file.
//!
//! An [`Updater`] takes a firmware image from a file to the boot program of a Coldcard, which installs
//! it once the user has confirmed.
//!
//! The proofs in `../proofs` are about this code. See `../README.md` for what they say.
#![no_std]
#![forbid(unsafe_code)]

mod address;
mod approval;
mod bbqr;
mod change;
mod claims;
mod curve;
mod derive;
mod descriptor;
mod dice;
mod digest;
mod fields_v2;
mod hash;
mod hmac;
mod image;
mod joining;
mod keys;
mod message;
mod message_review;
mod money;
#[cfg(doctest)]
mod only_way;
mod pages;
mod problem;
mod psbt;
mod refusal;
mod review;
mod ripemd160;
mod session;
mod sha256;
mod sha512;
mod shared_review;
mod shared_script;
mod shared_wallet;
mod signed;
mod signing;
mod splitting;
mod taproot;
#[cfg(test)]
mod tests;
mod texts;
mod transactions;
mod unsigned;
mod unwrapping;
mod updater;
mod wire;
mod word_code;
mod word_list;
mod words;

pub use address::{address, Text};
pub use approval::{save_approval, APPROVAL_MAGIC};
pub use claims::receiving_address;
pub use curve::Curve;
pub use derive::{KeyPath, Master, PrivateKey};
pub use descriptor::{checksum as descriptor_checksum, Descriptor};
pub use dice::{words_from_dice, DiceLength, DiceRefusal, MAX_THROWS};
pub use hash::{hash160, hash256, ripemd160, sha256, sha512};
pub use hmac::{hmac_sha512, pbkdf2_hmac_sha512};
pub use image::{Image, Model, Verifier, HEADER_AT, HEADER_SIZE, LONGEST, SHORTEST};
pub use joining::{Joiner, MAX_JOINED};
pub use keys::WalletKey;
pub use message::message_digest;
pub use message_review::{MessageAnswer, MessagePage, MessageRequest, MessageSession, MAX_MESSAGE};
pub use money::MAX_MONEY;
pub use pages::{Page, COLUMNS, ROWS, TITLE_COLUMNS};
pub use problem::Problem;
pub use psbt::Psbt;
pub use refusal::Refusal;
pub use review::{Destination, Review, Shown, SigningRequest, ToSign};
pub use session::{Answer, Key, Session};
pub use shared_review::{
    SharedPaymentAnswer, SharedPaymentSession, SharedReview, SharedSigningRequest,
};
pub use shared_script::WitnessScript;
pub use shared_wallet::{
    OpenApproval, RegisteredAnswer, RegisteredPage, RegisteredSession, SharedWallet, WalletAnswer,
    WalletPage, WalletSession,
};
pub use signed::Signature;
pub use splitting::Splitter;
pub use taproot::{tagged_hash, taproot_script};
pub use texts::{amount_text, path_text};
pub use transactions::{Input, Output, MAX_INPUTS, MAX_OUTPUTS};
pub use unsigned::UnsignedTransaction;
pub use updater::{Install, Login, Step, Stores, Updater, FEW, MEMORY, PIECE, PIECE_WORDS, START};
pub use word_code::{code_from_words, words_from_code};
pub use word_list::WORDS;
pub use words::seed_from_words;
