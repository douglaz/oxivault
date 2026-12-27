use super::hex;
use crate::digest::digest;
use crate::unsigned::UnsignedTransaction;

/// The example "Native P2WPKH" of BIP-143.
#[test]
fn official_digest() {
    let tx = hex(
        "0100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f000000\
         0000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100\
         000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d59\
         88ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac11000000",
    );
    let tx = UnsignedTransaction::parse(&tx).ok().unwrap();
    let key_hash = hex("1d0f172a0ecb48aee1be1f2687d2963ae33f71a1");
    let expected = hex("c37af31116d1b27caf68aae9e3ac82f1477929014d5b917657d0eb49478cb670");
    let found = digest(tx, 1, &key_hash, 600_000_000).ok().unwrap();
    assert_eq!(found[..], expected[..]);
}

/// BIP-341 wallet-test-vectors.json, keyPathSpending[0], SIGHASH_DEFAULT.
/// The spent scripts include types outside the wallet, so take both
/// component hashes directly from the vector.
#[test]
fn official_key_path_digest() {
    use crate::digest::{tap_digest, SpentHashes};
    let tx = hex(
        "02000000097de20cbff686da83a54981d2b9bab3586f4ca7e48f57f5b55963115f3b334e9c010000\
         000000000000d7b7cab57b1393ace2d064f4d4a2cb8af6def61273e127517d44759b6dafdd990000\
         000000fffffffff8e1f583384333689228c5d28eac13366be082dc57441760d957275419a4184200\
         00000000fffffffff0689180aa63b30cb162a73c6d2a38b7eeda2a83ece74310fda0843ad604853b\
         0100000000feffffffaa5202bdf6d8ccd2ee0f0202afbbb7461d9264a25e5bfd3c5a52ee1239e0ba\
         6c0000000000feffffff956149bdc66faa968eb2be2d2faa29718acbfe3941215893a2a3446d32ac\
         d050000000000000000000e664b9773b88c09c32cb70a2a3e4da0ced63b7ba3b22f848531bbb1d5d\
         5f4c94010000000000000000e9aa6b8e6c9de67619e6a3924ae25696bb7b694bb677a632a74ef7ea\
         dfd4eabf0000000000ffffffffa778eb6a263dc090464cd125c466b5a99667720b1c110468831d05\
         8aa1b82af10100000000ffffffff0200ca9a3b000000001976a91406afd46bcdfd22ef94ac122aa1\
         1f241244a37ecc88ac807840cb0000000020ac9a87f5594be208f8532db38cff670c450ed2fea8fc\
         defcc9a663f78bab962b0065cd1d",
    );
    let tx = UnsignedTransaction::parse(&tx).ok().unwrap();
    let spent = SpentHashes {
        amounts: hex("58a6964a4f5f8f0b642ded0a8a553be7622a719da71d1f5befcefcdee8e0fde6")
            .try_into()
            .unwrap(),
        scripts: hex("23ad0f61ad2bca5ba6a7693f50fce988e17c3780bf2b1e720cfbb38fbdd52e21")
            .try_into()
            .unwrap(),
    };
    let expected = hex("4f900a0bae3f1446fd48490c2958b5a023228f01661cda3496a11da502a7f7ef");
    assert_eq!(tap_digest(tx, 4, &spent).ok().unwrap()[..], expected[..]);
}
