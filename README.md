# OxiVault

A prototype of a Bitcoin hardware wallet in Rust, with a simulator for the desktop.

> ⚠️ **Prototype. Do not use it with real money.** Several parts are placeholders or known to be wrong, and
> some of them report success anyway. Use only throwaway phrases, and send no coins to any address it shows.

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

## State

| Part | State |
|---|---|
| Making a seed phrase, addresses for one key | Works in the simulator, not audited. The addresses are mainnet ones |
| Signing | Not safe: amounts and signature types of the host are trusted. The simulator's signing screen signs nothing |
| Multisig, Taproot spending, Miniscript, SLIP-39 | Incomplete or wrong. Do not send coins to such scripts |
| HWI | Placeholder. Set-up and restore use fixed seeds that anyone can read in the source, and restore only counts the words |
| QR codes in several parts | Own formats, which other wallets do not read |
| Firmware | Demonstration for the nRF52840 development kit. It is not a wallet, and its random numbers are not safe |

## Parts

- `oxivault-core`: seed phrases, keys, addresses, PSBT files. Some of it works without the standard library.
- `oxivault-qr`: QR codes.
- `oxivault-simulator`: the simulator, a program for the terminal.
- `oxivault-embedded`: the demonstration for a board.

`cargo doc --workspace --exclude oxivault-embedded --no-deps --open` shows what the crates offer.

## Simulator

`nix develop` provides the Rust version that the project is built with.

```bash
git clone https://github.com/douglaz/oxivault
cd oxivault

# The pages in the terminal
cargo run -p oxivault-simulator --bin oxivault-sim

# Generate a phrase
cargo run -p oxivault-simulator --bin oxivault-sim -- generate --words 24

# Show addresses. Type all words of a throwaway phrase on one line, then Enter
cargo run -p oxivault-simulator --bin oxivault-sim -- derive --script-type native-segwit --count 5
```

`--script-type` is `legacy`, `nested-segwit`, `native-segwit` or `taproot`.

## Development

```bash
cargo build --workspace --exclude oxivault-embedded
cargo test --workspace --exclude oxivault-embedded --exclude oxivault-qr --lib
cargo test -p oxivault-simulator --test derive_test
```

[CONVENTIONS.md](./CONVENTIONS.md) has the rules for the code.

## License

MIT or Apache-2.0, as you like. There is no warranty.
