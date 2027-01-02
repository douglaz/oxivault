# Signing checks

Run the scripts in `signer/scripts/` from the [pinned shell](../README.md#how-to-reproduce).
The proofs use Lean 4 v4.37.1 and Mathlib v4.37.1.

| Script | What it does |
|---|---|
| `setup.sh` | Verifies Mathlib's published build cache against `proofs/libraries.sha256`, then builds the pinned Aeneas Lean library once |
| `quick.sh` | Format, Clippy, Rust tests including the curve library (official BIP-340 examples) and the shared screens, a fresh translation compared with the committed one, the proofs, the axioms |
| `translate.sh` | Writes `Generated/` again after the Rust changed, and `split.py` cuts it into one file for each topic. Never edit those files |
| `faults.sh` | Puts deliberate faults into the Rust, one at a time. Each must make a proof fail, or for 4 of them a check by the compiler |
| `schnorr-fault.py` | Removes the check of even y on R in a copy of the verifier. Official vector 6 must catch it |
| `regtest.sh` | Has Bitcoin Core mine what the command line signs, on a private chain, and looks for secrets in its memory |
| `window.sh` | BBQr's reference implementation and ZBar against ours, the simulator's window, and Sparrow verifying [address proofs](messages.md) and making single-key and shared payments |
| `secrets.sh` | Looks for branches and memory indexes that depend on a secret, in the hashes for keys and the core's Taproot derivation and signing |
| `builds.sh` | Compiles the core for the five targets and the whole signer for Cortex-M4, measures them, and fails above the stack limits |
| `twice.sh` | Builds the images in two folders and compares every byte. Checks their size, stack use including indirect calls and stack wiping, and that only the trial image has USB |
| `journeys.sh` | Uses an emulated Q: there and back, payments that Bitcoin Core mines, every page beside the simulator, secrets in the memory, crashes, power cuts, and faults that must be seen. `full.sh` runs one of each kind. `journeys.sh all` runs every journey and can take several hours. The journey `shared` takes the files that `regtest.sh` leaves in `SHARED_JOURNEY_FILES`, and is left out without them |
| `disco.sh` | The same for the Specter DIY board, on both of its panels, with `shared` as above |
| `cube.sh` | The same for the Sipeed Maix Cube, with its trial and its release of Krux. The pages are read from the dots of the panel. They are the same as in the simulator, where `quick.sh glass` reads them too. Codes come through the emulated camera |
| `sight.sh` | How many drawn pictures of codes the Cube's reader takes, and how many of the same ones ZBar takes. A part of `cube.sh` |
| `hostile.sh` | Fuzzes eight targets with damaged and hostile input, among them the whole program on its four faces, also with shared wallets: `short` for the full gate, which also replays every stored input and runs `faults`, `long TARGET SECONDS` for a campaign, `keep` to store what reaches more, `coverage` by file, `faults` to see that their rules notice deliberate faults. See the [report](hostile-input-report.md) |
| `full.sh` | All of it from a clean build, plus the comparison with other crates and a second check of every proof by Lean's own checker |

`Q_JOURNEYS=all` makes the full gate run every Q journey, with the longer repetitions.
To size the work for the available memory, set `JOBS` for the Discovery boards and
the default for other groups. Use `Q_JOBS` and `FAULT_JOBS` for separate
limits on the Q journeys and the translated faults. Each group shares the
machine with the others.
