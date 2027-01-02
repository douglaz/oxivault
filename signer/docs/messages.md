# Proving control of an address

Use a test wallet. A signature shows that someone with the key approved these exact bytes.
It cannot establish who that person is. Check what the message asks you to agree to,
including the site, purpose and expiry. Anyone with the proof can show it to someone else.

## With Sparrow 2.5.7

1. In a watch-only wallet imported by output descriptor, choose **Tools → Sign/Verify Message**.
   Enter the address and message. Select **BIP322 (Simple)**. Taproot selects it automatically.
2. Use **Sign by QR** on the Q, the Specter board or the Cube, or **Sign by File** in the adjoining
   menu to put the PSBT on a card. The Mk4 has no camera or scanner and uses the card.
3. On the signer, scan the codes or choose **Sign a file**. Check that the first page says
   **Sign a message** and **No payment.** If you expected a message and see payment details,
   cancel. Check the whole address and path, then read every page of text.
4. Approve on the last page with the same controls as for a payment. Save the new
   `message-signed.psbt` or show its codes where supported. The original file stays untouched.
5. In the same dialog choose **Load Signed File** and then **Verify**. For codes, the
   window check uses Sparrow's decoder and opens the resulting PSBT as a file. There is
   no physical camera in that check.

The command line takes `sign-message IN.psbt OUT.psbt`. Give the test words and passphrase
as for `sign`. Press Enter to advance, type `b` to go back or `c` to cancel. Type `yes`
only at the last question. Use a new output name.

## What fits

* A single key at `m/84h/1h/accounth/branch/index` or `m/86h/1h/accounth/branch/index`.
  Branch 0 receives, branch 1 is change. Account and index are below 2³¹.
* One to 240 bytes, printable ASCII and LF. Each row holds ten original bytes at most.
  The open box ␣ stands for one space, `\n` for a line end and `\\` for a literal
  backslash. A row or page break by itself adds nothing. Sparrow trims outer whitespace
  before it exports the text. The signer displays and commits to every byte it receives.
* Only the PSBTv0 encoding that this dialog exports, with the global message field
  (type 09), one key origin, the witness output and explicit SIGHASH_ALL. File and BBQr
  carry the same request. Extra fields, reordered requests and shared wallets are refused.
  The result is a partial PSBT. Sparrow extracts the simple signature.

## Why it cannot spend the wallet's coins

[The BIP-322 rules](https://github.com/bitcoin/bips/blob/master/bip-0322.mediawiki)
define two virtual transactions. The signer derives the address and constructs both
itself. The first has a null input and pays zero to that address. The second spends
only that zero-valued output and has a single zero-valued OP_RETURN output. The host
cannot supply an alternative outpoint to the signing operation. The signer verifies the
signature before handing it over.

The same virtual transaction cannot pass as a payment either. The signer refuses every
payment that spends a coin worth nothing and says: *A coin in this payment is worth
nothing. To sign a message, export a BIP-322 request.* See [the proofs and hash assumptions](proofs.md).

[BIP-137](https://github.com/bitcoin/bips/blob/master/bip-0137.mediawiki) defines compact
signatures for several older address types and leaves Taproot unspecified. Bitcoin Core
32.1's `verifymessage` rejects both native witness address types. The regtest check
uses `finalizepsbt` on the virtual transaction and rejects a changed signature too.
