//! The hash functions on the examples that NIST publishes for FIPS 180-4, and on those in the
//! RIPEMD-160 paper, appendix B. `proofs/OxivaultSigner/Vectors.lean` runs the specification on them.

extern crate std;
use std::{format, string::String, vec};

use crate::{hmac_sha512, pbkdf2_hmac_sha512, ripemd160, sha256, sha512};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn sha256_examples() {
    assert_eq!(
        hex(&sha256(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(&sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        hex(&sha256(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        )),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        hex(&sha256(
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn\
        hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        )),
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
    );
    let million = vec![b'a'; 1_000_000];
    assert_eq!(
        hex(&sha256(&million)),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

#[test]
fn ripemd160_examples() {
    assert_eq!(
        hex(&ripemd160(b"")),
        "9c1185a5c5e9fc54612808977ee8f548b2258d31"
    );
    assert_eq!(
        hex(&ripemd160(b"a")),
        "0bdc9d2d256b3ee9daae347be6f4dc835a467ffe"
    );
    assert_eq!(
        hex(&ripemd160(b"abc")),
        "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"
    );
    assert_eq!(
        hex(&ripemd160(b"message digest")),
        "5d0689ef49d2fae572b881b123a85ffa21595f36"
    );
    assert_eq!(
        hex(&ripemd160(b"abcdefghijklmnopqrstuvwxyz")),
        "f71c27109c692c1b56bbdceb5b9d2865b3708dbc"
    );
    assert_eq!(
        hex(&ripemd160(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        )),
        "12a053384a9c0c88e405a06c27dcf49ada62eb2b"
    );
    assert_eq!(
        hex(&ripemd160(
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123\
        456789"
        )),
        "b0e20b6e3116640286ed3a87a5713079b21f5189"
    );
    assert_eq!(
        hex(&ripemd160(
            b"12345678901234567890123456789012345678901234567890123456\
        789012345678901234567890"
        )),
        "9b752e45573d4b39f4dbd3323cab82bf63326bfb"
    );
    let million = vec![b'a'; 1_000_000];
    assert_eq!(
        hex(&ripemd160(&million)),
        "52783243c1697bdbe16d37f97f68f08325dc1528"
    );
}

#[test]
fn sha512_examples() {
    assert_eq!(
        hex(&sha512(b"")),
        "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
        47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
    );
    assert_eq!(
        hex(&sha512(b"abc")),
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
        2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
    );
    assert_eq!(
        hex(&sha512(
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn\
        hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        )),
        "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018\
        501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
    );
    let million = vec![b'a'; 1_000_000];
    assert_eq!(
        hex(&sha512(&million)),
        "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb\
        de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"
    );
}

/// A short key, and keys and a message that are longer than one block. The results come from Python's `hmac`.
#[test]
fn hmac_examples() {
    assert_eq!(
        hex(&hmac_sha512(b"test key", b"a short message")),
        "6c0b5d2ccc077e6f4b5a404d1ced3c71ccea1bd243b47ced13c545225aa98092\
        421430f6e085ea37d8a9d8fc50312050f8ffa92a7d018b8893f099bc09356801"
    );
    assert_eq!(
        hex(&hmac_sha512(
            &[0x5c; 131],
            b"a key that is longer than one block"
        )),
        "8a6da885fa737d0c40fcf4a6a36a19bb3c55c422a35b5a5eff27db833b3e0779\
        246402e066dcc6f35ec049eb43d01b2bc7e32e1e1e767cc64562cc4a47b931e5"
    );
    assert_eq!(
        hex(&hmac_sha512(
            &[0x36; 200],
            b"a key that is longer than one block, and a message that is longer than one block \
        too, because it goes on and on until it has passed the 128 bytes of a block"
        )),
        "1d44add4f9a0184c99d969a912cfd707c92f061e9d89a64c8812e06271783da1\
        faa805eae4e99cab28acc7479d2fef91f330e7526bbd327291081f09d25e4217"
    );
}

/// The results come from Python's `hashlib`. No RFC gives an example with SHA-512.
#[test]
fn pbkdf2_examples() {
    assert_eq!(
        hex(&pbkdf2_hmac_sha512(b"password", b"sa", b"lt", 1)),
        "867f70cf1ade02cff3752599a3a53dc4af34c7a669815ae5d513554e1c8cf252\
        c02d470a285a0501bad999bfe943c08f050235d7d68b1da55e63f73b60a57fce"
    );
    assert_eq!(
        hex(&pbkdf2_hmac_sha512(b"password", b"", b"salt", 3)),
        "b6b07cb2cebf4ad84468391a543824fccffe0e0769dbe6bddf10a65673c4b648\
        e612d44918f9ce9a19a1294cf5140628084ba994c3b21a4ef4741220b811c633"
    );
}
