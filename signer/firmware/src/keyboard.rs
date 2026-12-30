//! From the places of the keyboard to keys that were pressed.

use oxivault_signer_q::{Keys, Power, Time};
use oxivault_signer_screen::{Event, Off};

#[cfg_attr(feature = "mk4", path = "mk4/keys.rs")]
#[cfg_attr(not(feature = "mk4"), path = "q_keys.rs")]
mod layout;
#[cfg(feature = "mk4")]
pub use layout::menu_key;
use layout::{press, CANCEL};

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

/// Whether Cancel is down for a fifth of a second, from now on.
pub fn cancel_held(keys: &mut Keys, time: &Time) -> bool {
    (0..20).all(|_| {
        time.wait(LOOK);
        keys.down() >> CANCEL & 1 == 1
    })
}
