//! From the places of the keyboard to keys that were pressed.

use oxivault_signer_q::{Keys, Power, Time};
use oxivault_signer_screen::{Event, Off, Press};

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
const CANCEL: usize = 7;
const ENTER: usize = 8;
const SHIFT: usize = 51;
const SPACE: usize = 52;
const SYMBOL: usize = 53;
const DELETE: usize = 54;

/// The keyboard is looked at so often, in microseconds. A key counts when it is there twice in a row,
/// because its contact bounces for some milliseconds.
pub const LOOK: u32 = 10_000;
/// So many looks are a quarter of a second.
pub const TICK: u32 = 25;

/// The keys as they were at the last looks.
pub struct Keyboard {
    last: u64,
    held: u64,
    /// Whether the power button was seen up. The press that switched the device on does not count.
    ready: bool,
}

impl Keyboard {
    /// A key that is down already does not count before it is let go: Cancel opens the updater, and
    /// must not close it at once.
    pub fn new() -> Self {
        Keyboard {
            last: u64::MAX,
            held: u64::MAX,
            ready: false,
        }
    }

    /// Says whether a key was pressed since the last look, or the power button. The caller waits for
    /// [`LOOK`] between two of them.
    pub fn look(&mut self, keys: &mut Keys, power: &Power) -> Result<Option<Event>, Off> {
        if !power.pressed() {
            self.ready = true;
        } else if self.ready {
            return Err(Off);
        }
        let now = keys.down();
        let steady = now & self.last;
        // A key that is down stays held while its contact bounces.
        let new = steady & !self.held;
        self.held = steady | self.held & (now | self.last);
        self.last = now;
        Ok(press(new, steady).map(Event::Key))
    }

    /// The keys that are down now, by their places.
    #[cfg(feature = "trial")]
    pub fn held(&self) -> u64 {
        self.held
    }
}

/// The key with the lowest number among the new ones. Shift and Symbol change it while they are held.
fn press(new: u64, held: u64) -> Option<Press> {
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

/// Whether Cancel is down for a fifth of a second, from now on.
pub fn cancel_held(keys: &mut Keys, time: &Time) -> bool {
    (0..20).all(|_| {
        time.wait(LOOK);
        keys.down() >> CANCEL & 1 == 1
    })
}
