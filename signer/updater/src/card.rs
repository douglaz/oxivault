//! The firmware files on a card.

use oxivault_signer_files::{Blocks, CardError, Entry, File, Volume};
use oxivault_signer_screen::Line;

/// The longest name that is shown whole.
const NAME: usize = 63;
pub type Name = Line<NAME>;

/// The firmware file at position `i`, in the order of the folder. None behind the last one.
pub fn firmware<B: Blocks>(
    volume: &Volume,
    card: &mut B,
    i: usize,
) -> Result<Option<(Name, File)>, CardError> {
    let mut before = 0;
    let mut found = None;
    volume.each(card, |entry| {
        let name = name(entry);
        if is_firmware(&name) {
            if before == i {
                found = Some((name, entry.file()));
            }
            before += 1;
        }
        found.is_some()
    })?;
    Ok(found)
}

fn name(entry: &Entry<'_>) -> Name {
    let mut name = Name::new();
    for letter in entry.name() {
        name.push(letter);
    }
    name
}

/// A name longer than what is shown whole ends in something else, so its file does not show up. The
/// vendor's names are shorter.
fn is_firmware(name: &Name) -> bool {
    let name = name.as_bytes();
    let end = name.len().saturating_sub(4);
    end > 0 && name[end..].eq_ignore_ascii_case(b".dfu")
}
