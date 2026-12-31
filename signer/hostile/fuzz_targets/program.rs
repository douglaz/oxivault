#![no_main]
use libfuzzer_sys::{fuzz_mutator, fuzz_target, fuzzer_mutate};

fuzz_target!(|bytes: &[u8]| oxivault_signer_hostile::program::run(bytes));

// One change of eight goes to the first byte alone, which is one of about 200. It says which face the device has, and
// how long the payment is. So what a script reaches on one face is soon tried on the others.
fuzz_mutator!(|data: &mut [u8], size: usize, max_size: usize, seed: u32| {
    if seed % 8 == 0 && size > 0 && !data.starts_with(b"dice") {
        data[0] = (seed >> 8) as u8;
        return size;
    }
    fuzzer_mutate(data, size, max_size)
});
