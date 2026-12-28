//! The firmware files on a card.

use oxivault_signer_files::{Blocks, CardError, Entry, File, Volume};
use oxivault_signer_screen::Line;

/// The longest name that is shown whole.
const NAME: usize = 63;
pub type Name = Line<NAME>;

/// How many firmware files the card has, and the one at position `i`, in the order of the folder.
pub fn firmware<B: Blocks>(
    volume: &Volume,
    card: &mut B,
    i: usize,
) -> Result<(usize, Option<(Name, File)>), CardError> {
    let mut count = 0;
    let mut found = None;
    volume.each(card, |entry| {
        if let Some(name) = name(entry).filter(is_firmware) {
            if count == i {
                found = Some((name, entry.file()));
            }
            count += 1;
        }
        false
    })?;
    Ok((count, found))
}

/// None if the name has more letters than are shown.
fn name(entry: &Entry<'_>) -> Option<Name> {
    let mut name = Name::new();
    entry.name().all(|letter| name.push(letter)).then_some(name)
}

/// The vendor's names are shorter than the longest one that is shown whole.
fn is_firmware(name: &Name) -> bool {
    let name = name.as_bytes();
    let end = name.len().saturating_sub(4);
    end > 0 && name[end..].eq_ignore_ascii_case(b".dfu")
}
