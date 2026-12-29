import OxivaultSigner.Spec.Shared
import OxivaultSigner.Spec.Review
import OxivaultSigner.Spec.Digest
import OxivaultSigner.Spec.Address
import OxivaultSigner.Spec.Bip32
import OxivaultSigner.Spec.Bip39
import OxivaultSigner.Spec.Signed
import OxivaultSigner.Spec.Pages
import OxivaultSigner.Spec.Bbqr
import OxivaultSigner.Proofs.Laws

/-!
# Official test vectors

The specification is run on them. The Rust is run on the same ones in `core/src/tests`. This checks
that the specification says what the standards say. No theorem rests on it.
-/

namespace Vectors

def hex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def ascii (text : String) : List UInt8 := text.toUTF8.toList

def bytes (hex : String) : List UInt8 := go hex.toList
where
  go : List Char → List UInt8
    | high :: low :: rest => UInt8.ofNat (digit high * 16 + digit low) :: go rest
    | _ => []
  digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- A message of 112 bytes, which NIST uses for SHA-256 and SHA-512. -/
def twoBlocks : List UInt8 := ascii ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
  "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")

/-! ## SHA-256: the examples that NIST publishes for FIPS 180-4 -/

#guard hex (Spec.sha256 (ascii "")) =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex (Spec.sha256 (ascii "abc")) =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex (Spec.sha256 (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hex (Spec.sha256 twoBlocks) =
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"

/-! ## SHA-512: the examples that NIST publishes for FIPS 180-4 -/

#guard hex (Spec.sha512 (ascii "")) =
  "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
  "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
#guard hex (Spec.sha512 (ascii "abc")) =
  "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
  "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
#guard hex (Spec.sha512 twoBlocks) =
  "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
  "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"

/-! ## HMAC-SHA512

A short key, and keys and a message that are longer than one block. The results come from Python's `hmac`,
which uses OpenSSL. -/

#guard hex (Spec.hmacSha512 (ascii "test key") (ascii "a short message")) =
  "6c0b5d2ccc077e6f4b5a404d1ced3c71ccea1bd243b47ced13c545225aa98092" ++
  "421430f6e085ea37d8a9d8fc50312050f8ffa92a7d018b8893f099bc09356801"
#guard hex (Spec.hmacSha512 (List.replicate 131 0x5c) (ascii "a key that is longer than one block")) =
  "8a6da885fa737d0c40fcf4a6a36a19bb3c55c422a35b5a5eff27db833b3e0779" ++
  "246402e066dcc6f35ec049eb43d01b2bc7e32e1e1e767cc64562cc4a47b931e5"
#guard hex (Spec.hmacSha512 (List.replicate 200 0x36)
    (ascii ("a key that is longer than one block, and a message that is longer than one block " ++
      "too, because it goes on and on until it has passed the 128 bytes of a block"))) =
  "1d44add4f9a0184c99d969a912cfd707c92f061e9d89a64c8812e06271783da1" ++
  "faa805eae4e99cab28acc7479d2fef91f330e7526bbd327291081f09d25e4217"

/-! ## PBKDF2-HMAC-SHA512

No RFC gives an example with SHA-512. These two come from Python's `hashlib`, which uses OpenSSL. -/

#guard hex (Spec.pbkdf2 (ascii "password") (ascii "salt") 1 64) =
  "867f70cf1ade02cff3752599a3a53dc4af34c7a669815ae5d513554e1c8cf252" ++
  "c02d470a285a0501bad999bfe943c08f050235d7d68b1da55e63f73b60a57fce"
#guard hex (Spec.pbkdf2 (ascii "password") (ascii "salt") 3 64) =
  "b6b07cb2cebf4ad84468391a543824fccffe0e0769dbe6bddf10a65673c4b648" ++
  "e612d44918f9ce9a19a1294cf5140628084ba994c3b21a4ef4741220b811c633"

/-! ## BIP-39: the first and the last of the vectors that its text names

They come from `vectors.json` of python-mnemonic (MIT licence). The 2048 rounds for a seed take too long
here. But the Rust gives the seeds of all 24 vectors, in `compare/tests/words.rs`, and it is proven to
give what the specification says. -/

#guard Spec.Bip39.sentence (bytes "00000000000000000000000000000000") = ascii (
  "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about")
#guard Spec.Bip39.sentence
    (bytes "f585c11aec520db57dd353c69554b21a89b20fb0650966fa0a9d6f74fd989d8f") = ascii (
  "void come effort suffer camp survey warrior heavy shoot primary clutch crush " ++
  "open amazing screen patrol group space point ten exist slush involve unfold")
/-! ## BIP-32: from its test vectors 1, 3 and 4

The keys are written there in Base58. Vectors 3 and 4 have private keys that start with zeros. The Rust
is compared with all of them. -/

/-- The seed, in two parts, leads along this path to this private key, chain code and public key. -/
def derives (seed seed' : String) (path : List Nat) (k c K : String) : Bool :=
  match (Spec.Bip32.master (bytes (seed ++ seed'))).bind fun m => Spec.Bip32.derive m path with
  | none => false
  | some key => Spec.bigEndian 32 key.k = bytes k && key.c = bytes c &&
      Spec.Secp256k1.publicKey key.k = some (bytes K)

#guard derives "000102030405060708090a0b0c0d0e0f" "" []
  "e8f32e723decf4051aefac8e2c93c9c5b214313817cdb01a1494b917c8436b35"
  "873dff81c02f525623fd1fe5167eac3a55a049de3d314bb42ee227ffed37d508"
  "0339a36013301597daef41fbe593a02cc513d0b55527ec2df1050e2e8ff49c85c2"
#guard derives "000102030405060708090a0b0c0d0e0f" "" [Spec.hardened 0]
  "edb2e14f9ee77d26dd93b4ecede8d16ed408ce149b6cd80b0715a2d911a0afea"
  "47fdacbd0f1097043b78c63c20c34ef4ed9a111d980047ad16282c7ae6236141"
  "035a784662a4a20a65bf6aab9ae98a6c068a81c52e4b032c0fb5400c706cfccc56"
#guard derives "000102030405060708090a0b0c0d0e0f" "" [Spec.hardened 0, 1]
  "3c6cb8d0f6a264c91ea8b5030fadaa8e538b020f0a387421a12de9319dc93368"
  "2a7857631386ba23dacac34180dd1983734e444fdbf774041578e9b6adb37c19"
  "03501e454bf00751f24b1b489aa925215d66af2234e3891c3b21a52bedb3cd711c"
#guard derives "4b381541583be4423346c643850da4b320e46a87ae3d2a4e6da11eba819cd4ac"
    "ba45d239319ac14f863b8d5ab5a0d0c64d2e8a1e7d1457df2e5a3c51c73235be" []
  "00ddb80b067e0d4993197fe10f2657a844a384589847602d56f0c629c81aae32"
  "01d28a3e53cffa419ec122c968b3259e16b65076495494d97cae10bbfec3c36f"
  "03683af1ba5743bdfc798cf814efeeab2735ec52d95eced528e692b8e34c4e5669"
#guard derives "4b381541583be4423346c643850da4b320e46a87ae3d2a4e6da11eba819cd4ac"
    "ba45d239319ac14f863b8d5ab5a0d0c64d2e8a1e7d1457df2e5a3c51c73235be" [Spec.hardened 0]
  "491f7a2eebc7b57028e0d3faa0acda02e75c33b03c48fb288c41e2ea44e1daef"
  "e5fea12a97b927fc9dc3d2cb0d1ea1cf50aa5a1fdc1f933e8906bb38df3377bd"
  "026557fdda1d5d43d79611f784780471f086d58e8126b8c40acb82272a7712e7f2"
#guard derives "3ddd5602285899a946114506157c7997e5444528f3003f6134712147db19b678" "" [Spec.hardened 0]
  "00d948e9261e41362a688b916f297121ba6bfb2274a3575ac0e456551dfd7f7e"
  "cdc0f06456a14876c898790e0b3b1a41c531170aec69da44ff7b7265bfe7743b"
  "039382d2b6003446792d2917f7ac4b3edf079a1a94dd4eb010dc25109dda680a9d"
#guard derives "3ddd5602285899a946114506157c7997e5444528f3003f6134712147db19b678" "" [Spec.hardened 0, Spec.hardened 1]
  "3a2086edd7d9df86c3487a5905a1712a9aa664bce8cc268141e07549eaa8661d"
  "a48ee6674c5264a237703fd383bccd9fad4d9378ac98ab05e6e7029b06360c0d"
  "032edaf9e591ee27f3c69c36221e3c54c38088ef34e93fbb9bb2d4d9b92364cbbd"

/-! ## ECDSA: from the first P2WPKH example of BIP-143

It gives the private key, the public key, the digest and the signature. -/

section
open Spec.Secp256k1

def d := Spec.ofBigEndian (bytes "619c335025c7f4012e556c2a58b2506e30b8511b53ade95ea316fd8c3286feb9")
def digest := bytes "c37af31116d1b27caf68aae9e3ac82f1477929014d5b917657d0eb49478cb670"
def r := Spec.ofBigEndian (bytes "3609e17b84f6a7d30c80bfa610b5b4542f32a8a0d5447a12fb1366d7f01cc44a")
def s := Spec.ofBigEndian (bytes "573a954c4518331561406f90300e8f3358f51928d43c212a8caed02de67eebee")

#guard publicKey d = some (bytes "025476c2e83188368da1ff3e292e7acafcdb3566bb0ad253f62fc70f07aeee6357")
#guard match mul d G with | .infinity => false | .affine x y => y ^ 2 = x ^ 3 + 7
#guard s ≤ n / 2 ∧ Verifies (mul d G) digest r s
-- Another digest, another signature and another key.
#guard ¬ Verifies (mul d G) (digest.set 31 0x71) r s
#guard ¬ Verifies (mul d G) digest r (s + 1)
#guard ¬ Verifies (mul (d + 1) G) digest r s

-- The same signature in DER, as the witness of that example has it.
#guard hex (Spec.der (Spec.bigEndian 32 r ++ Spec.bigEndian 32 s)) =
  "304402203609e17b84f6a7d30c80bfa610b5b4542f32a8a0d5447a12fb1366d7f01cc44a" ++
  "0220573a954c4518331561406f90300e8f3358f51928d43c212a8caed02de67eebee"
-- X.690, section 8.3: the first bit is the sign, and there is no needless byte.
#guard hex (Spec.derInteger (Spec.bigEndian 32 0)) = "020100"
#guard hex (Spec.derInteger (Spec.bigEndian 32 127)) = "02017f"
#guard hex (Spec.derInteger (Spec.bigEndian 32 128)) = "02020080"
#guard hex (Spec.derInteger (Spec.bigEndian 32 256)) = "02020100"
end

/-! ## RIPEMD-160: the examples in its authors' paper, appendix B -/

#guard hex (Spec.ripemd160 (ascii "")) =
  "9c1185a5c5e9fc54612808977ee8f548b2258d31"
#guard hex (Spec.ripemd160 (ascii "a")) =
  "0bdc9d2d256b3ee9daae347be6f4dc835a467ffe"
#guard hex (Spec.ripemd160 (ascii "abc")) =
  "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"
#guard hex (Spec.ripemd160 (ascii "message digest")) =
  "5d0689ef49d2fae572b881b123a85ffa21595f36"
#guard hex (Spec.ripemd160 (ascii "abcdefghijklmnopqrstuvwxyz")) =
  "f71c27109c692c1b56bbdceb5b9d2865b3708dbc"
#guard hex (Spec.ripemd160 (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  "12a053384a9c0c88e405a06c27dcf49ada62eb2b"
#guard hex (Spec.ripemd160 (ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789")) =
  "b0e20b6e3116640286ed3a87a5713079b21f5189"
#guard hex (Spec.ripemd160 (ascii (String.join (List.replicate 8 "1234567890")))) =
  "9b752e45573d4b39f4dbd3323cab82bf63326bfb"

/-! ## BIP-143: the example "Native P2WPKH" -/

def spending : Spec.Input where
  txid := bytes "ef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a"
  vout := 1
  script := []
  sequence := 0xffffffff

def native : Spec.Transaction where
  version := 1
  inputs := [
    { txid := bytes "fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f"
      vout := 0, script := [], sequence := 0xffffffee },
    spending]
  outputs := [
    ⟨ 112340000, bytes "76a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac" ⟩,
    ⟨ 223450000, bytes "76a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac" ⟩]
  lockTime := 17

#guard hex native.bytes = "0100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433" ++
  "541db4e4ad969f0000000000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b9" ++
  "0ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d59" ++
  "88ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac11000000"
#guard hex (native.digest spending (bytes "1d0f172a0ecb48aee1be1f2687d2963ae33f71a1") 600000000) =
  "c37af31116d1b27caf68aae9e3ac82f1477929014d5b917657d0eb49478cb670"

/-! ## BIP-350: the valid addresses, with "bc" for the main network and "tb" for the test networks -/

/-- The address of a script that is a witness program. -/
def segwit (network : String) (script : String) : String :=
  let script := bytes script
  let version := if script[0]! = 0 then 0 else script[0]!.toNat - 0x50
  String.ofList <| (Spec.bech32 (Spec.segwitConstant version) (ascii network)
    (version :: Spec.fiveBitGroups (script.drop 2))).map fun b => Char.ofNat b.toNat

#guard segwit "bc" "0014751e76e8199196d454941c45d1b3a323f1433bd6" =
  "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4"
#guard segwit "tb" "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262" =
  "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sl5k7"
#guard segwit "bc" ("5128751e76e8199196d454941c45d1b3a323f1433bd6751e76e8199196d454941c45d1b3a323" ++
    "f1433bd6") =
  "bc1pw508d6qejxtdg4y5r3zarvary0c5xw7kw508d6qejxtdg4y5r3zarvary0c5xw7kt5nd6y"
#guard segwit "bc" "6002751e" = "bc1sw50qgdz25j"
#guard segwit "bc" "5210751e76e8199196d454941c45d1b3a323" = "bc1zw508d6qejxtdg4y5r3zarvaryvaxxpcs"
#guard segwit "tb" "0020000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433" =
  "tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy"
#guard segwit "tb" "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433" =
  "tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c"
#guard segwit "bc" "512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798" =
  "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0"

/-! ## What the user reads

There is no standard for these texts. The Rust tests have the same ones. -/

def text (bytes : List UInt8) : String := String.ofList (bytes.map fun b => Char.ofNat b.toNat)

#guard text (Spec.amountText 0) = "0.00000000 BTC"
#guard text (Spec.amountText 1) = "0.00000001 BTC"
#guard text (Spec.amountText 1000000010) = "10.00000010 BTC"
#guard text (Spec.amountText Spec.maxMoney) = "21000000.00000000 BTC"
#guard text (Spec.pathText { account := 7, change := true, index := 102 }) = "m/84h/1h/7h/1/102"
#guard (Spec.addressRows (ascii "tb1qhwamhwamhwamhwamhwamhwamhwamhwamnuf33s")).map text =
  ["tb1q hwam hwam hwam", "hwam hwam hwam hwam", "hwam nuf3 3s"]
#guard (Spec.dataRows (bytes "4b00010203040506ff")).map text = ["4b00 0102 0304 0506", "ff"]
#guard (Spec.pagesOf (ascii "T") ((List.range 13).map fun n => Spec.decimal n)).map
    (fun page => (text page.title, page.rows.map text)) =
  [("T", ["0", "1", "2", "3", "4", "5"]), ("T", ["6", "7", "8", "9", "10", "11"]), ("T", ["12"])]

/-! ## RFC 4648, section 10, and a series of BBQr

The Rust tests have the same series. -/

#guard ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (fun t => text (Spec.base32 (ascii t))) =
  ["", "MY", "MZXQ", "MZXW6", "MZXW6YQ", "MZXW6YTB", "MZXW6YTBOI"]
#guard text (Spec.base16 (ascii "foobar")) = "666F6F626172"
#guard (Spec.series .base32 Spec.psbtType (Spec.cut 5 (ascii "foobar"))).map text =
  ["B$2P0200MZXW6YTB", "B$2P0201OI"]
#guard text (Spec.bbqrPart .hex Spec.psbtType 1295 1294 [0xa1]) = "B$HPZZZYA1"

/-! ## BIP-67, vectors 1–4

Only the sorted multisignature scripts apply. The P2SH addresses are outside this wallet. -/

#guard Spec.Shared.sortedScript 2 (List.map bytes
  ["02ff12471208c14bd580709cb2358d98975247d8765f92bc25eab3b2763ed605f8",
   "02fe6f0a5a297eb38c391581c4413e084773ea23954d93f7753db7dc0adc188b2f"]) =
    bytes "522102fe6f0a5a297eb38c391581c4413e084773ea23954d93f7753db7dc0adc188b2f2102ff12471208c14bd580709cb2358d98975247d8765f92bc25eab3b2763ed605f852ae"

#guard Spec.Shared.sortedScript 2 (List.map bytes
  ["02632b12f4ac5b1d1b72b2a3b508c19172de44f6f46bcee50ba33f3f9291e47ed0",
   "027735a29bae7780a9755fae7a1c4374c656ac6a69ea9f3697fda61bb99a4f3e77",
   "02e2cc6bd5f45edd43bebe7cb9b675f0ce9ed3efe613b177588290ad188d11b404"]) =
    bytes "522102632b12f4ac5b1d1b72b2a3b508c19172de44f6f46bcee50ba33f3f9291e47ed021027735a29bae7780a9755fae7a1c4374c656ac6a69ea9f3697fda61bb99a4f3e772102e2cc6bd5f45edd43bebe7cb9b675f0ce9ed3efe613b177588290ad188d11b40453ae"

#guard Spec.Shared.sortedScript 2 (List.map bytes
  ["030000000000000000000000000000000000004141414141414141414141414141",
   "020000000000000000000000000000000000004141414141414141414141414141",
   "020000000000000000000000000000000000004141414141414141414141414140",
   "030000000000000000000000000000000000004141414141414141414141414140"]) =
    bytes "522102000000000000000000000000000000000000414141414141414141414141414021020000000000000000000000000000000000004141414141414141414141414141210300000000000000000000000000000000000041414141414141414141414141402103000000000000000000000000000000000000414141414141414141414141414154ae"

#guard Spec.Shared.sortedScript 2 (List.map bytes
  ["022df8750480ad5b26950b25c7ba79d3e37d75f640f8e5d9bcd5b150a0f85014da",
   "03e3818b65bcc73a7d64064106a859cc1a5a728c4345ff0b641209fba0d90de6e9",
   "021f2f6e1e50cb6a953935c3601284925decd3fd21bc445712576873fb8c6ebc18"]) =
    bytes "5221021f2f6e1e50cb6a953935c3601284925decd3fd21bc445712576873fb8c6ebc1821022df8750480ad5b26950b25c7ba79d3e37d75f640f8e5d9bcd5b150a0f85014da2103e3818b65bcc73a7d64064106a859cc1a5a728c4345ff0b641209fba0d90de6e953ae"

/-! ## BIP-383 ranged sortedmulti and BIP-389 branch order

Use the published xpubs for derivation only. Wallet descriptors require test-network keys. -/

private def vectorKey (key : String) : Option Spec.Shared.PublicChild := do
  let n ← Spec.Shared.base58 (ascii key)
  let b := Spec.bigEndian 82 n
  return ⟨(b.drop 45).take 33, (b.drop 13).take 32⟩

private def firstKey := vectorKey "xpub6ERApfZwUNrhLCkDtcHTcxd75RbzS1ed54G1LkBUHQVHQKqhMkhgbmJbZRkrgZw4koxb5JaHWkY4ALHY2grBGRjaDMzQLcgJvLJuZZvRcEL"
private def secondKey := vectorKey "xpub68NZiKmJWnxxS6aaHmn81bvJeTESw724CRDs6HbuccFQN9Ku14VQrADWgqbhhTHBaohPX4CjNLf9fq9MYo6oDaPPLPxSb7gwQN3ih19Zm4Y"

private def rangedScript (i : Nat) : Option (List UInt8) := do
  let a ← Spec.Shared.ckdPub (← firstKey) i
  let b ← Spec.Shared.ckdPub (← secondKey) 0
  let b ← Spec.Shared.ckdPub b 0
  let b ← Spec.Shared.ckdPub b i
  return Spec.Shared.sortedScript 2 [a.point, b.point]

#guard rangedScript 0 = some (bytes "5221025d5fc65ebb8d44a5274b53bac21ff8307fec2334a32df05553459f8b1f7fe1b62102fbd47cc8034098f0e6a94c6aeee8528abf0a2153a5d8e46d325b7284c046784652ae")
#guard rangedScript 1 = some (bytes "52210264fd4d1f5dea8ded94c61e9641309349b62f27fbffe807291f664e286bfbe6472103f4ece6dfccfa37b211eb3d0af4d0c61dba9ef698622dc17eecdf764beeb005a652ae")
#guard rangedScript 2 = some (bytes "5221022ccabda84c30bad578b13c89eb3b9544ce149787e5b538175b1d1ba259cbb83321024d902e1a2fc7a8755ab5b694c575fce742c48d9ff192e63df5193e4c7afe1f9c52ae")

-- BIP-389 expands the second key's /<0;1> to /0 and /1 in that order.
-- Compare both after the same normal wildcard step required by this wallet.
private def expanded (change : Bool) (branch : Nat) : Bool := Id.run do
  let some key := secondKey | return false
  let some parent := Spec.Shared.ckdPub key branch | return false
  let some expected := Spec.Shared.ckdPub parent 0 | return false
  let some actual := Spec.Shared.childAt ⟨key.point, key.chain, 0, [], 0⟩ change 0 | return false
  return actual.point == expected.point && actual.chain == expected.chain

#guard expanded false 0 && expanded true 1

end Vectors
