/// Why words, a passphrase or a transaction were refused.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Refusal {
    /// The bytes end before the transaction does.
    Truncated,
    /// Bytes are left over after the transaction.
    TrailingBytes,
    /// A CompactSize number is written in more bytes than it needs.
    NonMinimalCompactSize,
    /// The transaction has no inputs. In the transaction to sign, witness data looks like this too.
    NoInputs,
    /// A previous transaction announces witness data and has none.
    EmptyWitness,
    /// More than [`MAX_INPUTS`](crate::MAX_INPUTS) inputs.
    TooManyInputs,
    /// More than [`MAX_OUTPUTS`](crate::MAX_OUTPUTS) outputs.
    TooManyOutputs,
    /// An input of the transaction to sign already carries a script.
    InputScriptNotEmpty,
    /// The transaction has no outputs.
    NoOutputs,
    /// Two inputs spend the same output.
    DuplicateInput,
    /// An input asks for a delay after its coin confirms, in time instead of blocks.
    RelativeLock,
    /// The payment has an effective lock by time instead of block height.
    TimeLock,
    /// The file has no previous transaction for an input.
    NoPreviousTransaction,
    /// A previous transaction does not hash to the ID that its input names.
    PreviousTransactionMismatch,
    /// The previous transaction has no output with the index its input names.
    PreviousOutputMissing,
    /// An amount, or a sum of amounts, is above [`MAX_MONEY`](crate::MAX_MONEY).
    AmountTooLarge,
    /// The outputs are worth more than the inputs.
    OutputsExceedInputs,
    /// An input spends a coin of zero. No wallet pays with one, but a BIP-322 proof does.
    WorthlessCoin,
    /// The output that the file gives for an input is not the one in the previous transaction.
    WitnessUtxoMismatch,
    /// The file asks for a signature that does not commit to the whole transaction.
    UnexpectedSighashType,
    /// The file does not claim an input for this wallet.
    InputNotOurs,
    /// The file claims one input or output for two keys of this wallet.
    TwoClaims,
    /// A claim uses an unsupported path or a field for a Taproot script tree.
    UnexpectedPath,
    /// A claim for this wallet names another key than the wallet has at the claim's path.
    KeyMismatch,
    /// The key of a claim makes another script than the one in the transaction.
    ScriptMismatch,
    /// The file does not start as a PSBT does.
    NotAPsbt,
    /// A map has more than 40 fields.
    TooManyFields,
    /// Two fields of one map have the same key.
    DuplicateKey,
    /// The key of a field holds more than its type, which BIP-174 does not define for this type.
    UnexpectedKeyData,
    /// The file has no unsigned transaction.
    NoUnsignedTransaction,
    /// The file mixes fields of PSBT versions 0 and 2.
    MixedVersions,
    /// A required transaction field is absent.
    MissingField,
    /// A one-byte field has the wrong length.
    FieldLength,
    /// The inputs require conflicting or invalid lock times.
    InvalidLock,
    /// The file still allows inputs or outputs to change.
    Modifiable,
    /// The file is a PSBT of a version that is neither 0 nor 2.
    UnknownPsbtVersion,
    /// The script of an output has no address.
    NoAddress,
    /// There is no input or output at this position.
    OutOfRange,
    /// The curve library made a signature that its verifier refuses.
    BadSignature,
    /// The caller's memory cannot hold a signature for each input.
    SignatureSpaceTooSmall,
    /// There is not one signature for each input.
    SignatureCount,
    /// A signature is too short or too long to be DER.
    SignatureLength,
    /// The file already has a signature for the key of an input.
    AlreadySigned,
    /// The caller's memory cannot hold the wallet's keys that the file claims.
    KeySpaceTooSmall,
    /// The caller's memory cannot hold the signed file.
    OutputTooSmall,
    /// A word is not in the English list of BIP-39, or there is not one space between two words.
    UnknownWord,
    /// There are not 12, 15, 18, 21 or 24 words.
    WordCount,
    /// The words are in the list, but their checksum is wrong.
    WordChecksum,
    /// A QR code is none of the two kinds with 12 or 24 seed words.
    NoWordCode,
    /// The passphrase has a character that is not printable ASCII.
    PassphraseCharacter,
    /// The seed or a path leads to a number that BIP-32 calls an invalid key. Nobody has seen this.
    InvalidKey,
    /// A QR code is not a part of a file as the specification of BBQr has it.
    NotBbqr,
    /// A QR code is a part of a file that is no PSBT.
    CodeNotPsbt,
    /// The data in a QR code is not what whole bytes are written as.
    CodeDamaged,
    /// A QR code does not belong to the parts that are already here.
    CodeOfOtherFile,
    /// A file is too large for QR codes, or for the memory that joins them.
    CodesTooLarge,
    /// The descriptor lacks a valid BIP-380 checksum.
    DescriptorChecksum,
    /// The descriptor does not use the supported sortedmulti form.
    DescriptorForm,
    /// The shared wallet must require at least two of its two to five signers.
    DescriptorThreshold,
    /// A signer has an invalid origin, or its depth or last child number disagrees.
    DescriptorOrigin,
    /// A signer does not have a valid extended test-network public key.
    DescriptorExtendedKey,
    /// Two signers have the same compressed public key.
    DuplicateSigner,
    /// The signer list has no entry with this device's fingerprint.
    SignerMissing,
    /// The signer list has more than one entry with this device's fingerprint.
    SignerRepeated,
    /// A shared input lacks its witness script.
    WitnessScriptMissing,
    /// A BIP-48 claim needs an approved shared wallet.
    OpenSharedWallet,
    /// The user rejected the review.
    Rejected,
    /// A saved approval file has an incomplete or invalid header.
    ApprovalFile,
    /// An approval name must be between 1 and 20 printable ASCII characters.
    ApprovalName,
}
