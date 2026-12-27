//! The card of the normal part, for reading and writing.

use crate::normal::{Food, Normal};
use crate::updating::card_error;
use oxivault_signer_files::{Block, Blocks, CardError, Store, Volume};
use oxivault_signer_q::Card;

/// The card, whose blocks earn food for the watchdog too.
pub struct Slot<'a> {
    pub card: &'a mut Card,
    food: &'a Food,
}

impl Blocks for Slot<'_> {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        self.card.read(number, bytes).map_err(card_error)?;
        self.food.earned(1);
        Ok(())
    }
}

impl Store for Slot<'_> {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        self.card.write(number, bytes).map_err(card_error)?;
        self.food.earned(1);
        Ok(())
    }
}

impl Normal<'_> {
    /// Wakes the card up, and finds its files.
    pub fn open(&mut self) -> Result<(Slot<'_>, Volume), CardError> {
        let card = &mut self.machine.card;
        card.start().map_err(card_error)?;
        let mut slot = Slot {
            card,
            food: self.food,
        };
        let volume = Volume::open(&mut slot)?;
        Ok((slot, volume))
    }
}
