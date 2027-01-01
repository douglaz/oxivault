# Test data

| File | Source | SHA-256 of the source file |
|---|---|---|
| `tx_valid.json` | Bitcoin Core v29.0, `src/test/data/tx_valid.json`, MIT (see `COPYING`) | `a85d479081d6fd93188377e27fdfa099fa1a6aefdae565d0f473003c855d1e90` |
| `tx_invalid.json` | Bitcoin Core v29.0, `src/test/data/tx_invalid.json`, MIT (see `COPYING`) | `0c02ce44ff3a880458f9569a25589315a07f924fcaadac828613d4615776ca52` |
| `bip143_unsigned.txt` | The unsigned transactions printed in BIP 143, `bitcoin/bips` at `79c931ea252c154f3afee2e2ca2c174f329e97cc`, public domain | `62bc71351563e68baeb12643c68355d217953ae9eb6a6e68b2b0323275b6beec` |
| `bip174.txt` | The PSBT files printed in BIP 174, one per line after `valid`, `invalid`, `unsignable` or `step`, `bitcoin/bips` at the same commit, BSD-2-Clause (see `COPYING.bips`) | `1c73b0d4afe3bf1805656968010261964a3657bf116aa371201dec6d0999047f` |
| `bip370.txt` | All 48 BIP 370 files, same commit and license as BIP 174. Each line starts with `valid`, `invalid`, `modifiable` (valid, refused here), or the expected lock time. | `940eb56ad8ce16a039e1014a388e25d1a8c923414c200d818848442375cbffa0` |
| `bip340.csv` | `bip-0340/test-vectors.csv`, `bitcoin/bips` at the same commit, line endings normalized. CC0-1.0 under BIP 340, “Test Vectors and Reference Code” | `34c9d1d9c3a88d524bc80778540dc43f8306ec249a7485293063c376db851c2d` |
| `bip32.json` | The four test vectors printed in BIP 32, `bip-0032.mediawiki` in `bitcoin/bips` at the same commit, BSD-2-Clause (see `COPYING.bips`) | `e5e00a8289db2f681052cf24a745320afc225e66b25d1e489a7c884d2fc7f11f` |
| `bip39.json` | The English vectors that BIP 39 names, without their last column, `trezor/python-mnemonic` at `b57a5ad77a981e743f4167ab2f7927a55c1e82a8`, `vectors.json`, MIT (see `COPYING.python-mnemonic`) | `fa3b937b7cff9c9b8ecd3aa011faeb8d6dd67993174b72326e83f4de8fdb30f8` |

The two parts of `outputs.json` are extracts from the same revision of `bitcoin/bips`.

| Part | Source | SHA-256 of the source file |
|---|---|---|
| bip86 | The three output scripts in `bip-0086.mediawiki`, BSD-2-Clause (see `COPYING.bips`) | `d8d01dee331da07c2562615bc1f064c1868ec3fce61184973da76d1196c7f5b0` |
| bip341 | The first script and corresponding spending key in `bip-0341/wallet-test-vectors.json`, BSD-3-Clause (see `COPYING.bip341`) | `403e19fb81dd1f31e745699216308f61fb403774b2aafa87b631b8f7c042d37f` |

Smaller examples are written into the source, in `core/src/tests/` and in
`proofs/OxivaultSigner/Vectors.lean`:

| Examples | Source | Licence |
|---|---|---|
| SHA-256 | NIST, the examples published for FIPS 180-4 | Work of the United States government, public domain there |
| SHA-512 | NIST, the examples published for FIPS 180-4 | Work of the United States government, public domain there |
| HMAC-SHA512 | Made for this project with Python's `hmac` | This project's |
| PBKDF2-HMAC-SHA512 | Made for this project with Python's `hashlib` | This project's |
| RIPEMD-160 | H. Dobbertin, A. Bosselaers, B. Preneel, "RIPEMD-160: A Strengthened Version of RIPEMD", appendix B | None stated. Only short messages and their hashes are used |
| Digests, and a signature in DER | BIP 143, "Native P2WPKH" | Public domain |
| Key path digest | BIP 341, input 4 in the wallet spending example in the file above | BSD-3-Clause (see `COPYING.bip341`) |
| Extended keys | BIP 32, "Test Vectors" | BSD-2-Clause (see `COPYING.bips`) |
| Addresses | BIP 173 and BIP 350, "Test vectors" | BSD-2-Clause (see `COPYING.bips`) |
| Descriptor checksum | BIP 380, "Test vectors" | BSD-2-Clause (see `COPYING.bips`) |

`message.txt` has two pairs of hex PSBTs, each request followed by its signed response.
Both use the simulator’s public BIP-39 example with the test passphrase and the message
`Hello World`. The paths are `m/84h/1h/0h/1/4` and `m/86h/1h/0h/1/4`. Constructed from
the BIP-322 transactions and the field order in Sparrow 2.5.7. The command line signs
them and the [regtest check](../../scripts/regtest.py) verifies both with Bitcoin Core.
