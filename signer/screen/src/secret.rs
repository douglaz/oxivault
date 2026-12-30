use core::hint::black_box;
use zeroize::Zeroize;

/// A secret that is overwritten when it goes out of scope.
///
/// The copies that the compiler makes when it moves or passes the value are not. Most of them are on
/// the stack, below the frame of the caller: see [`wipe_stack`].
pub struct Secret<T: Copy>(pub T);

impl<T: Copy> Drop for Secret<T> {
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        // SAFETY: `T` is `Copy`, so it has no destructor, and nobody reads the value again. The memory
        // is this value's own, and the write is a volatile one of its whole size.
        unsafe { zeroize::zeroize_flat_type(self) }
    }
}

/// Overwrites this many KB of the stack below the caller, which the calls before this one may have used.
/// It goes down in small steps, because a small device has no room for a large frame.
#[inline(never)]
pub fn wipe_stack(kilobytes: usize) {
    // The Cortex-M4 stack checks count at most this many frames.
    #[cfg(all(target_arch = "arm", target_os = "none"))]
    assert!(kilobytes <= 24);
    let mut used = [0u8; 1024];
    black_box(&mut used).zeroize();
    if kilobytes > 1 {
        wipe_stack(kilobytes - 1);
    }
    // The frame is needed until here, so the call above cannot take its place.
    black_box(&used);
}
