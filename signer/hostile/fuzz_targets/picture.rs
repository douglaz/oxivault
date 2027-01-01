#![no_main]
libfuzzer_sys::fuzz_target!(|bytes: &[u8]| oxivault_signer_hostile::picture::run(bytes));
