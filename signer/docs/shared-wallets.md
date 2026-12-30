# Shared wallets on test networks

The coins of a shared wallet belong to two to five signers together, and a payment needs the signatures
of at least two of them, for example of two out of three. **For test coins only**, like everything here.

**What it protects against.** One stolen signer, with its words and passphrase, cannot spend. If fewer
signatures are needed than there are signers, the coins also survive the loss of a signer: two out of three
can lose one. If every signer is needed, losing one for good loses the coins. The device warns about this.

**What it does not.** Whoever controls enough signers can spend. The computer can still ask for a payment to
the wrong address or of the wrong amount, so each signer has to read the payment on its own display.

**What to keep on paper.** With each signer's backup, keep a full copy of the list: the descriptor with its
checksum. It holds how many signatures are needed and the extended public key and origin of every signer.
Without the list the coins can be lost even if enough signers still have their words. The list spends
nothing, but whoever has it can follow all payments, so keep it private. Keep words and passphrases apart
from each other and from the other signers.

## Set up, receive and sign

A program on the computer, for example Sparrow, puts the list together. It is called the coordinator.
The list is a descriptor of the form `wsh(sortedmulti(2,...))#checksum`. Every signer in it has a fingerprint
and an origin, a `tpub` key for test networks, and `/<0;1>/*` at the end. This device's own origin is
`m/48'/1'/account'/2'`.

1. **Give the coordinator this signer's key.** Unlock the signer, choose *Shared wallets* and *Export this
   key*, and type the number of the account, 0 for the first. Save the text to the card or scan the QR code.
   In the coordinator, choose native SegWit and how many signatures are needed, and add the key of each signer.
2. **Compare the list and approve it.** In Sparrow, choose *File > Export Wallet* and *Output Descriptor*, and
   save the file to the card. Any other text file that ends in `.txt` or `.wallet` and has one descriptor with
   `<0;1>` and its checksum works too, and so does that descriptor as one QR code. Open it under *Shared
   wallets*. Compare how many signatures are needed, then for each signer the fingerprint, the path and the
   whole `tpub`. Compare with what the other signers show for their own keys, not with the computer alone,
   because the computer could have put in a key of its own. A key has 28 groups of up to four letters, and
   each row starts with the number of its first group. The device marks its own entry. Approve only if
   everything agrees.
3. **Compare the first address on all signers before the first deposit.** Choose *Show an address*. Address 0
   must be the same on every signer and in the coordinator. The signer writes `tb1`. On a private regtest
   chain Bitcoin Core and Sparrow write `bcrt1`, and the last six letters differ too.
4. **Sign.** While the wallet is open, choose *Sign a file* or *Sign from QR codes*. Read all pages, sign, and
   take the file or the codes back to the coordinator. In Sparrow, show the payment with *File > Show PSBT as
   QR*, which includes the previous transactions.
5. **Close it.** *Close shared wallet* wipes the list from the signer. So do *Forget the words*, five idle
   minutes, *Update* and *Switch off*.

## Save the approval

The signer stores nothing, so it would need the full comparison each time. *Save the approval* writes a file to
the card instead, which ends in `.approval` and holds the list, a name of 1 to 20 characters, and a code. Open
it as you open a list. If the code is right, one page shows the name, how many signatures are needed and all
fingerprints, and asks whether to open the wallet. If the code is wrong, only the full comparison is left.

* The code is HMAC-SHA512 over the name and the exact text of the list. Its key is at `m/2147483647'`, the
  last hardened number there is. No wallet standard uses it: those for coins put a number of their own in
  this place, such as 48, 84 or 86. The key signs nothing and is never shown.
* Any program with the same words and passphrase could derive this key. The code proves only that somebody
  with these words and this passphrase approved the list.
* Another signer, or another passphrase, gives another code, so each signer saves its own approval.
* **An older approval stays valid** until every copy of its file is destroyed. The signer cannot revoke it.
* The file does not replace the copy of the list on paper.

## On the command line

```sh
oxivault-signer shared-address WALLET 0
oxivault-signer sign --shared WALLET IN.psbt OUT.psbt
```

The command line asks for the seed words and passphrase, and shows all pages of the list at every start.

## What the signer checks

A shared payment needs a version-zero PSBT with every previous transaction and
every input's witness script. The review derives each claimed address from the
approved list and checks the actual output script. A false claim for this device
refuses the file. Change stays within the approved wallet and the ordinary
change-index limits. The signer checks and adds its own signature to each input.
The other signatures travel through untouched and unchecked: the signer does not
say whether they are valid or how many are missing. Use the coordinating wallet to
combine, finalize, and broadcast on the test chain.

## Proofs and evidence

The [public statements](../proofs/OxivaultSigner/Theorems.lean) use one
[interpretation of a descriptor](../proofs/OxivaultSigner/Meaning/Shared.lean).
The [specification](../proofs/OxivaultSigner/Spec/Shared.lean) gives a unique
meaning to a decoded descriptor and proves its bounds and origin checks.

* **S1 and S2.** Every input slice returns a result. The Rust reader accepts
  exactly the lists in the grammar, including the BIP-380 checksum, Base58Check
  key, origin metadata, point validation and distinctness. A session opens
  exactly when one fingerprint matches and the stated BIP-48 account derives
  the same public point and chain code. The stored entries preserve the text
  used for display.
* **S3.** For a bound wallet, `s3_script_and_address` covers both branches,
  every index, duplicate rejection, sorting the derived points, the exact
  script bytes, the witness program and the receiving address.
* **S4.** Given a bound wallet and one key slot per input and output,
  parsing and review accept exactly the specified shared payments. A
  successful review shows every destination, both subtotals, fee and locks.
  The signer checks the previous transaction and witness script of every
  input, and derives each claimed path. A failed branch derivation matters
  only when the payment uses that branch.
* **S5.** The signing loop signs each reviewed input's BIP-143 digest with
  the private child of the master and verifies it against a point in the
  sorted script. On success the writer adds exactly these signatures to the
  original PSBT and preserves the remaining fields.
* **S6.** `s6_signed_after_approvals` joins the words, list text, review and
  signing calls. Both approvals were on the last page, and every page before
  it was current. For the list the proof covers the data of each page: the
  threshold, and the number, fingerprint, path and key of each signer. The
  command line writes the text around them, which is not proven. For the
  payment it covers the exact title and rows, with the shared-wallet notice,
  paths, addresses, totals and locks. It cannot establish that a person read
  them.
* **Saved approval.** `m7_approval_code` checks the HMAC-SHA512 code over the fixed label, name
  and exact descriptor body. `s6_signed_after_registration` also requires the confirmation page
  and Yes before the device can use that list to sign. The assumption is that a party without the
  dedicated key cannot compute a valid code for a new message.

* **S7.** `s7_shared_money` is about every accepted payment, approved or not.
  The bytes have exactly one reading as a shared payment, so no second reader
  can arrive at other amounts or destinations than the device shows. Every
  input carries its previous transaction, and the spent amount is the one of
  the output that the outpoint names there. What goes to others, to ourselves,
  to the fee and back as change is together what the inputs spend, as natural
  numbers within 21 million coins: no 64-bit sum wraps. An output shown as
  change or as our own pays the SHA-256 of `sortedmulti` with the approved
  threshold over the child of every approved signer at the path shown. Another
  threshold or another set of compressed keys behind the same output would be
  two scripts with one SHA-256. Every other output carries no claim for this
  device and is counted as leaving.
* **S8.** `s8_order_of_signers` says that devices which approved the same
  signers in another order, with one threshold, have the same script at every
  branch and index and show the same receiving address. `s8_order_of_rows` says
  that two accepted files with the same inputs and outputs in another order,
  each with its map, are reviewed alike: the same spent outputs, the same
  destination for every output, the same sums and the same fee.

S7 and S8 add no assumption. They do not say that SHA-256 has no collisions:
S7 names the collision that a second script would be. There is no upper limit
on the fee. A fee above 5 % of what is paid is shown as a warning, and the
balance of S7 holds for any fee. A truthful claim for this device that is not
its BIP-48 path in this list, such as one for a single-key address of the same
words, refuses the file like a false one.

The [proof guide](proofs.md) describes the curve, toolchain and transaction
identifier assumptions. The shared proofs also use the public tweak law,
including failure on invalid points. They do not assume agreement between
private and public derivation. Compare an authentic copy of the list before
approving it.
