use oxivault_signer_core::Refusal;

/// The reason for a refusal, as a sentence.
pub fn reason(refusal: Refusal) -> &'static str {
    match refusal {
        Refusal::Truncated => "The file ends too early.",
        Refusal::TrailingBytes => "The file goes on after its end.",
        Refusal::NonMinimalCompactSize => "A length in the file is not in its shortest form.",
        Refusal::NoInputs => "The transaction has no inputs.",
        Refusal::EmptyWitness => "A previous transaction announces witness data and has none.",
        Refusal::TooManyInputs => "The transaction has too many inputs.",
        Refusal::TooManyOutputs => "The transaction has too many outputs.",
        Refusal::InputScriptNotEmpty => "An input of the transaction already has a script.",
        Refusal::NoOutputs => "The transaction has no outputs.",
        Refusal::DuplicateInput => "The transaction spends the same coin twice.",
        Refusal::RelativeLock => "A coin must wait for a set time after it arrives. Remove that delay.",
        Refusal::TimeLock => "This payment must wait until a set time. Remove the time lock.",
        Refusal::NoPreviousTransaction => "The file lacks the previous transaction of an input.",
        Refusal::PreviousTransactionMismatch => {
            "The file is not honest: a previous transaction is not the one that the input names."
        }
        Refusal::PreviousOutputMissing => "An input spends an output that does not exist.",
        Refusal::AmountTooLarge => "An amount is larger than all bitcoins together.",
        Refusal::OutputsExceedInputs => "The transaction pays more than it spends.",
        Refusal::WorthlessCoin => {
            "A coin in this payment is worth nothing. To sign a message, export a BIP-322 request."
        }
        Refusal::WitnessUtxoMismatch => {
            "The file is not honest: an amount or a script is not the one in the previous transaction."
        }
        Refusal::UnexpectedSighashType => "The file wants a signature that leaves something open.",
        Refusal::InputNotOurs => "An input is not from this wallet.",
        Refusal::TwoClaims => "The file names two keys of this wallet for one input or output.",
        Refusal::UnexpectedPath => "The file names a path that this wallet does not use.",
        Refusal::KeyMismatch => {
            "The file is not honest: a key is not the one that this wallet has at that path."
        }
        Refusal::ScriptMismatch => {
            "The file is not honest: a script does not belong to the key that the file names."
        }
        Refusal::NotAPsbt => "This is not a PSBT file. Files in Base64 have to be decoded first.",
        Refusal::TooManyFields => "A part of the file has over 40 fields.",
        Refusal::DuplicateKey => "A field of the file is there twice.",
        Refusal::UnexpectedKeyData => "A field of the file has a name that is too long.",
        Refusal::NoUnsignedTransaction => "The file has no transaction.",
        Refusal::MixedVersions => "Mixed PSBT versions. Export a new file of version 0 or 2.",
        Refusal::MissingField => "Missing transaction field. Export the complete payment again.",
        Refusal::FieldLength => "Wrong PSBT field size. Export the payment again.",
        Refusal::InvalidLock => "Invalid or conflicting locks. Check the inputs and their lock times.",
        Refusal::Modifiable => "Finish choosing inputs and outputs before signing. Export a fixed payment.",
        Refusal::UnknownPsbtVersion => "Unknown PSBT version. Export version 0 or 2.",
        Refusal::NoAddress => "An output goes to a script that has no address.",
        Refusal::OutOfRange => "There is no such input or output.",
        Refusal::BadSignature => "A signature was wrong. Nothing is signed.",
        Refusal::SignatureSpaceTooSmall
        | Refusal::SignatureCount
        | Refusal::SignatureLength
        | Refusal::KeySpaceTooSmall
        | Refusal::OutputTooSmall => "The signer has too little memory. This is a bug.",
        Refusal::AlreadySigned => "The file already has a signature of this wallet.",
        Refusal::UnknownWord => {
            "A word is not in the English list, or there is not one space between two words."
        }
        Refusal::WordCount => "There must be 12, 15, 18, 21 or 24 words.",
        Refusal::WordChecksum => "The words are wrong: their checksum does not fit.",
        Refusal::NoWordCode => "This is no code of 12 or 24 seed words. Show a Standard SeedQR.",
        Refusal::PassphraseCharacter => "Only printable ASCII is supported in the passphrase.",
        Refusal::InvalidKey => "The words or a path lead to an invalid key.",
        Refusal::NotBbqr => "This QR code is not a part of a file. The signer reads BBQr.",
        Refusal::CodeNotPsbt => "This QR code is a part of a file that is no PSBT.",
        Refusal::CodeDamaged => "The data in this QR code is damaged.",
        Refusal::CodeOfOtherFile => "This QR code belongs to another file. Start again with the first.",
        Refusal::CodesTooLarge => "The file is too large. This signer reads up to 160 KB.",
        Refusal::DescriptorChecksum => "The wallet descriptor checksum is wrong.",
        Refusal::DescriptorForm => "Use wsh sortedmulti with /<0;1>/* for each signer.",
        Refusal::DescriptorThreshold => "Use at least two of two to five signers.",
        Refusal::DescriptorOrigin => "A signer origin is invalid or disagrees with its key.",
        Refusal::DescriptorExtendedKey => "A signer needs a valid test-network extended public key.",
        Refusal::DuplicateSigner => "Two signers have the same public key.",
        Refusal::SignerMissing => "The shared wallet does not contain this signer.",
        Refusal::SignerRepeated => "This signer's fingerprint appears more than once.",
        Refusal::WitnessScriptMissing => "An input is missing the shared witness script.",
        Refusal::OpenSharedWallet => "Open the shared wallet under Shared wallets, then try this payment again.",
        Refusal::Rejected => "Rejected. Nothing is signed.",
        Refusal::ApprovalFile => "The saved approval file is incomplete or invalid.",
        Refusal::ApprovalName => "Use 1 to 20 printable characters for the approval name.",
    }
}
