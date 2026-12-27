//! When a touch counts: if one finger goes down on a button and is lifted on the same one.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fingers {
    None,
    One(usize, usize),
    More,
}

/// So many times in a row nothing must be felt before a finger is lifted. The contact of a light finger
/// comes and goes, and a letter would be typed twice.
const LIFTED: u8 = 2;

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    /// Whatever is down does not count, until everything is lifted.
    Ignored,
    Up,
    /// One finger went down on the button `start`, or beside all buttons, and is on `now`.
    Down {
        start: Option<usize>,
        now: Option<usize>,
    },
}

pub struct Finger {
    state: State,
    /// How often nothing was felt since the last touch.
    nothing: u8,
}

impl Finger {
    /// For a new page. A finger that is down already does not touch its buttons.
    pub const fn new() -> Self {
        Finger {
            state: State::Ignored,
            nothing: 0,
        }
    }

    /// The button that would be chosen now.
    pub fn held(&self) -> Option<usize> {
        match self.state {
            State::Down { start, now } if start == now => start,
            _ => None,
        }
    }

    pub fn is_up(&self) -> bool {
        self.state == State::Up
    }

    /// Takes what the glass feels. `at` tells which button is at a place. Gives a button that is chosen.
    pub fn feel(
        &mut self,
        fingers: Fingers,
        at: impl Fn(usize, usize) -> Option<usize>,
    ) -> Option<usize> {
        match fingers {
            Fingers::None => {
                self.nothing = self.nothing.saturating_add(1);
                if self.nothing < LIFTED {
                    return None;
                }
                let chosen = self.held();
                self.state = State::Up;
                return chosen;
            }
            Fingers::One(x, y) => {
                let now = at(x, y);
                self.state = match self.state {
                    State::Ignored => State::Ignored,
                    State::Up => State::Down { start: now, now },
                    State::Down { start, .. } => State::Down { start, now },
                };
            }
            Fingers::More => self.state = State::Ignored,
        }
        self.nothing = 0;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two buttons side by side with a gap, and what a list of touches chooses.
    fn chosen(touches: &[Fingers]) -> [u32; 2] {
        let mut finger = Finger::new();
        let mut count = [0; 2];
        for &fingers in touches {
            let button = finger.feel(fingers, |x, _| match x {
                0..=9 => Some(0),
                20..=29 => Some(1),
                _ => None,
            });
            if let Some(button) = button {
                count[button] += 1;
            }
        }
        count
    }

    #[test]
    fn only_a_whole_touch_of_one_button_counts() {
        use Fingers::{More, None as No, One};
        let (a, gap, b) = (One(5, 0), One(15, 0), One(25, 0));
        // Down and up on the same button, however long, and by way of another place.
        assert_eq!(chosen(&[No, No, a, No, No, No, No]), [1, 0]);
        assert_eq!(chosen(&[No, No, a, a, a, No, No, b, No, No]), [1, 1]);
        assert_eq!(chosen(&[No, No, a, b, a, No, No]), [1, 0]);
        // A contact that fails for a moment is one touch.
        assert_eq!(chosen(&[No, No, a, No, a, a, No, a, No, No]), [1, 0]);
        // Slid off, or onto another button, or from beside one.
        assert_eq!(chosen(&[No, No, a, gap, No, No]), [0, 0]);
        assert_eq!(chosen(&[No, No, a, b, No, No]), [0, 0]);
        assert_eq!(chosen(&[No, No, gap, a, No, No]), [0, 0]);
        // A second finger spoils it, until both are gone.
        assert_eq!(chosen(&[No, No, a, More, a, No, a, No, No]), [0, 0]);
        // It was down when the page came.
        assert_eq!(chosen(&[a, a, No, a, No, No]), [0, 0]);
        assert_eq!(chosen(&[a, a, No, No, a, No, No]), [1, 0]);
    }
}
