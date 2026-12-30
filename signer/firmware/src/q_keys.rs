//! Keys of the Coldcard Q, including its modifiers.

use oxivault_signer_screen::Press;

/// What the keys from place 10 on give, row by row: alone, with Shift, and with Symbol. A zero is a key
/// that gives nothing. Together they have every printable ASCII character.
const LETTERS: [&[u8; 40]; 3] = [
    b"1234567890qwertyuiopasdfghjkl'zxcvbnm,./",
    b"!@#$%^&*()QWERTYUIOPASDFGHJKL\"ZXCVBNM<>?",
    b"!@#$%^&*()-_`\0\0\0[]{}+\0\0=:;~|\\\"\0\0\0\0\0\0\0<>?",
];
const LEFT: usize = 3;
const UP: usize = 4;
const DOWN: usize = 5;
const RIGHT: usize = 6;
pub(super) const CANCEL: usize = 7;
const ENTER: usize = 8;
const SHIFT: usize = 51;
const SPACE: usize = 52;
const SYMBOL: usize = 53;
const DELETE: usize = 54;

/// The key with the lowest number among the new ones. Shift and Symbol change it while they are held.
pub(super) fn press(new: u64, held: u64) -> Option<Press> {
    let is_held = |place: usize| held >> place & 1 == 1;
    let place = new.trailing_zeros() as usize;
    Some(match place {
        LEFT => Press::Left,
        UP => Press::Up,
        DOWN => Press::Down,
        RIGHT => Press::Right,
        CANCEL => Press::Cancel,
        ENTER => Press::Enter,
        DELETE => Press::Delete,
        SPACE => Press::Letter(b' '),
        _ => {
            let layer = if is_held(SYMBOL) {
                2
            } else {
                is_held(SHIFT) as usize
            };
            let letter = *LETTERS[layer].get(place.checked_sub(10)?)?;
            Press::Letter(Some(letter).filter(|&letter| letter != 0)?)
        }
    })
}
