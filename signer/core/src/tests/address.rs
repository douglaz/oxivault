use super::hex;
use crate::{address, Refusal};

/// The addresses of the test networks in BIP-173 and BIP-350, with their scripts.
#[test]
fn official_addresses() {
    for (script, expected) in [
        (
            "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262",
            "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sl5k7",
        ),
        (
            "0020000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433",
            "tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy",
        ),
        (
            "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433",
            "tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c",
        ),
    ] {
        let text = address(&hex(script)).ok().unwrap();
        assert_eq!(text.as_bytes(), expected.as_bytes());
    }
}

/// Data, a public key, and a witness program of version 0 with a length that BIP-141 forbids.
#[test]
fn no_address() {
    for script in [
        "",
        "6a0401020304",
        "210279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798ac",
        "0015751e76e8199196d454941c45d1b3a323f1433bd600",
    ] {
        assert_eq!(address(&hex(script)).err(), Some(Refusal::NoAddress));
    }
}
