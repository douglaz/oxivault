//! What the hardware has to do.

use oxivault_signer_files::{Blocks, CardError};
use oxivault_signer_screen::Panel;

/// What the boot program says about the PIN.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pin {
    /// How many attempts are left.
    pub left: u32,
    /// Nobody has set a PIN yet.
    pub blank: bool,
}

/// The blocks are those of the card.
pub trait Machine: Panel + Blocks {
    /// Wakes the card up.
    fn card(&mut self) -> Result<(), CardError>;

    /// Puts words into the outer memory, from this byte on, which is a multiple of 4.
    fn store(&mut self, place: u32, words: &[u32]);

    /// Reads words back.
    fn load(&mut self, place: u32, words: &mut [u32]);

    /// Asks the boot program about the PIN, without an attempt. Its errors are numbers.
    fn pin(&mut self) -> Result<Pin, i32>;

    /// Has the boot program try a PIN. Says whether it is right.
    fn login(&mut self, pin: &[u8; 32], length: usize) -> Result<bool, i32>;

    /// Has the boot program set the first PIN of a device that has none.
    fn set_first(&mut self, pin: &[u8; 32], length: usize) -> Result<(), i32>;

    /// Has the boot program install the image at this byte of the outer memory. It gives a number only
    /// if the boot program refuses: otherwise the device starts again.
    fn install(&mut self, start: u32, length: u32) -> i32;

    /// Forgets the PIN and the login.
    fn forget(&mut self);
}
