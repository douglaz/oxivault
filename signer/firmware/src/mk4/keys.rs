//! Keys of the Mk4, in the order of the matrix rows.

use oxivault_signer_screen::Press;

pub(super) const CANCEL: usize = 2;

pub(super) fn press(new: u64, held: u64) -> Option<Press> {
    // With no diodes, three pressed keys can make a fourth one appear, but two can not. So a key counts
    // while the finger before it is still down.
    if new.count_ones() != 1 || held.count_ones() > 2 {
        return None;
    }
    let place = new.trailing_zeros() as usize;
    Some(match place {
        0 => Press::Enter,
        CANCEL => Press::Cancel,
        _ => Press::Letter(*b" 0 987654321".get(place)?),
    })
}

pub fn menu_key(key: Press) -> Press {
    match key {
        Press::Letter(b'5') => Press::Up,
        Press::Letter(b'8') => Press::Down,
        key => key,
    }
}
