//! The updater: it shows the files on the card, checks the chosen one, takes the PIN, and has the boot
//! program install the image.
//!
//! The decisions are the core's [`Updater`](oxivault_signer_core::Updater), which is proven. This crate
//! has what is around it, and none of it is proven: the pages, the way through them, how a card keeps
//! its files, and the pauses that the outer memory needs. The hardware is behind [`Machine`].
#![no_std]
#![forbid(unsafe_code)]

mod card;
mod flow;
mod machine;
mod outer;
mod pages;
#[cfg(feature = "usb")]
mod usb;

pub use flow::{run, Reason, Way};
pub use machine::{Machine, Pin};
pub use outer::{Bus, Outer, BURST};
pub use oxivault_signer_files::{Blocks, CardError, BLOCK};
#[cfg(feature = "usb")]
pub use usb::{Report, Session, REPORT};
