//! Variables that are too large for the stack.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};

/// Holds a value until somebody takes it, for good.
pub struct Lend<T> {
    taken: AtomicBool,
    value: UnsafeCell<T>,
}

// SAFETY: the value is reached only through `take`, which gives it to one caller.
unsafe impl<T: Send> Sync for Lend<T> {}

impl<T> Lend<T> {
    pub const fn new(value: T) -> Self {
        Lend {
            taken: AtomicBool::new(false),
            value: UnsafeCell::new(value),
        }
    }

    /// Panics if it is not the first time.
    #[allow(clippy::mut_from_ref)]
    pub fn take(&'static self) -> &'static mut T {
        assert!(!self.taken.swap(true, Ordering::Relaxed));
        // SAFETY: this happens once, so there is no other reference to the value.
        unsafe { &mut *self.value.get() }
    }
}
