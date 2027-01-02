//! What the user of a Coldcard Q would see and type: 320x240 pixels, a keyboard, a card with files and
//! a scanner that gives the text of QR codes.
//!
//! [`run`] goes from the seed words to the signed file. The card and the scanner are behind [`Device`],
//! the display and the user behind [`Face`], and the caller lends all [`Memory`]. [`run_with_keys`] is the
//! face of a Coldcard Q. The text of the review and the way through it are the core's
//! [`Session`](oxivault_signer_core::Session). None of this crate is proven.
#![no_std]
#![deny(unsafe_code)]

mod account;
mod app;
mod codes;
mod device;
mod dice;
mod face;
mod frame;
mod keys;
mod line;
pub mod message;
mod mk4;
pub mod oled;
mod quiet;
mod reason;
mod receiving;
mod secret;
#[cfg(test)]
mod tests;
mod ui;
mod words;

pub use account::{descriptor, descriptor_for};
pub use app::{run, wallet_text, End, Memory, LARGEST, WALLET_FILE};
pub use codes::{joined, Code, CodePart, Painter, Size, Unpacker, SIZES};
pub use device::{
    card_name, psbt_name, Device, Event, File, FileError, Files, Name, Off, Panel, Press,
};
pub use dice::{copy_packed, dice_counts, dice_refusal, Throws};
pub use face::{Choice, Face, Heard, Progress, ReviewAction, Then};
pub use frame::{Color, Font, Frame, BODY, HEIGHT, OLED_BODY, OLED_TITLE, SMALL, TITLE, WIDTH};
pub use keys::{run_with_keys, ADDRESS_QR_TEXT_AT};
pub use line::{decimal, Line};
pub use mk4::run_mk4;
pub use oxivault_signer_core::descriptor_checksum as checksum;
pub use quiet::{elapsed_ticks, LONGEST};
pub use reason::reason;
pub use receiving::{AddressKey, AddressPage, NumberFor, LAST_INDEX};
pub use secret::{wipe_stack, Secret};
pub use ui::{wrap, Screen, Ui, BODY_AT, KEYS_AT, SIDE, TITLE_AT};
pub use words::{listed, matches, Passphrase, Words, MOST_WORDS};
