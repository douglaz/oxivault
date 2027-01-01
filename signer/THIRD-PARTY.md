# What comes from others

Everything else is this project's, under MIT or Apache 2.0.

| Where | What | Licence and notice |
|---|---|---|
| `curve/hacl/gcc-compatible/` | HACL\*'s verifier, unchanged | MIT, INRIA, CMU, Microsoft and the HACL\* contributors: in each file |
| `curve/hacl/karamel/` | Headers of KaRaMeL, unchanged | Apache 2.0, INRIA and Microsoft: the notice in each file, and [`LICENSE-APACHE`](../LICENSE-APACHE) |
| `core/src/word_list.rs`, `proofs/OxivaultSigner/Spec/WordList.lean`, `core/src/tests/english.txt` | The English words of BIP-39 | MIT: [`COPYING.python-mnemonic`](compare/data/COPYING.python-mnemonic). BIP-39's reference implementation has the same list |
| `compare/data/`, and the examples in the source | Test data | [README](compare/data/README.md) |
| `compare/data/bip340.csv` | [BIP-340 verification and signing examples](compare/data/README.md) | [CC0-1.0](https://github.com/bitcoin/bips/blob/79c931ea252c154f3afee2e2ca2c174f329e97cc/bip-0340.mediawiki#test-vectors-and-reference-code) |
| `compare/data/outputs.json` | BIP-86 and BIP-341, [sources and hashes](compare/data/README.md) | [BSD-2-Clause](compare/data/COPYING.bips) and [BSD-3-Clause](compare/data/COPYING.bip341) respectively |
| `core/src/tests/digest.rs`, key path example | BIP-341 wallet spending vector, same source revision | [BSD-3-Clause](compare/data/COPYING.bip341) |
| `q/` | Parts of the drivers follow CatCard's | MIT: [`LICENSE-catcard`](q/LICENSE-catcard) |
| `disco/` | Set-up tables that follow ST's drivers | BSD-3-Clause: [`LICENSE-st`](disco/LICENSE-st) |
| `sight/` | The reader of QR codes takes its steps from [quirc](https://github.com/dlbeer/quirc) | ISC: [`LICENSE-quirc`](sight/LICENSE-quirc) |
| `screen/font/` | The letters | BSD-2-Clause: [`LICENSE`](screen/font/LICENSE) |
| `journeys/emulator/wltemu.patch` | Changes to wltemu, with lines of it around them | MIT: [`LICENSE-wltemu`](journeys/emulator/LICENSE-wltemu) |
| `journeys/emulator/rsemu-dev-stm32.patch` | The same for the crate `rsemu-dev-stm32` | MIT: [`LICENSE-rsemu`](journeys/emulator/LICENSE-rsemu) |
| `journeys/cube/` | Hardware references and the externally supplied Krux release | Krux [MIT and Apache 2.0](https://github.com/selfcustody/krux/blob/v26.11.0/LICENSE.md), Kboot and MaixPy Apache 2.0 (MaixPy also includes MIT components), Canaan standalone SDK Apache 2.0, Kflash and rsemu-dev-k210 MIT, k210-pac ISC. Sources consulted for device behaviour and file formats |

The crates in the `Cargo.lock` files, the tools in `flake.nix`, the emulators and the official firmware images are not
here. The scripts download them, and each has its own licence. This project has no connection to the makers of Coldcard,
Specter or Sparrow. Their names only say what the signer works with.

The proof tools are Lean 4 v4.37.1, Mathlib v4.37.1, and the Charon and Aeneas translators from
`nightly-2026.12.24-e70d34e`. The Aeneas Lean library comes from commit
`5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91`.
