//! From the seed words to the signed file.

use crate::account::descriptor_for;
use crate::codes::{joined, Painter, Unpacker};
use crate::device::{stem, File, Files};
use crate::dice;
use crate::face::{Choice, Face, Heard, Progress, ReviewAction};
use crate::line::{decimal, hex};
use crate::words::{Passphrase, Words};
use crate::{
    reason, wipe_stack, AddressKey, AddressPage, Device, FileError, Line, Name, NumberFor, Off,
    Secret, LAST_INDEX,
};
use core::hint::black_box;
use oxivault_signer_core::{
    receiving_address, Answer, Curve, Joiner, KeyPath, Master, Psbt, Refusal, Review, Session,
    SharedWallet, Signature, SigningRequest, Splitter, Text, WalletKey, MAX_INPUTS, MAX_JOINED,
};
use zeroize::Zeroize;

/// The largest file that the signer reads. More does not fit into the inner memory of a Coldcard Q.
pub const LARGEST: usize = 160 * 1024;
/// A BIP-380 descriptor with five origins of 255 path components fits, along with its approval.
pub const WALLET_FILE: usize = 18 * 1024;
// The signed file is larger by 109 bytes for each input, and takes the memory of the joiner.
const _: () = assert!(LARGEST + 109 * MAX_INPUTS <= MAX_JOINED);

/// If there would be more codes with large squares than this, the squares are smaller.
const MANY: usize = 12;

#[path = "backup.rs"]
mod backup;
#[path = "shared.rs"]
mod shared;
pub use shared::wallet_text;

/// All memory that the program needs beside the stack and that of its pages.
pub struct Memory<'a> {
    /// For the file that is read.
    pub file: &'a mut [u8; LARGEST],
    /// The signer list stays here while the payment and QR buffers are reused.
    pub wallet_file: &'a mut [u8; WALLET_FILE],
    /// For the parts that are scanned, and later for the file that is written.
    pub joiner: &'a mut Joiner,
    pub painter: &'a mut Painter,
    pub unpacker: &'a mut Unpacker,
    pub files: &'a mut Files,
    /// One for each input and output.
    pub keys: &'a mut [WalletKey],
    /// One for each input.
    pub signatures: &'a mut [Signature],
    /// How much of the stack the core and the curve library may have used, in KB. This much is wiped
    /// after each use of a secret.
    pub stack: usize,
}

/// Why the signer ends. All secrets must go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    Off,
    /// The user wants to install another firmware.
    Update,
}

/// What comes after a wallet is forgotten.
enum Next {
    Start,
    Update,
}

/// Runs until the user wants something else.
pub fn run<C: Curve, F: Face>(curve: &C, face: &mut F, memory: Memory<'_>) -> End {
    let stack = memory.stack;
    let wallet_file = memory.wallet_file;
    let mut app = App {
        curve,
        face,
        file: memory.file,
        joiner: memory.joiner,
        painter: memory.painter,
        unpacker: memory.unpacker,
        files: memory.files,
        keys: memory.keys,
        signatures: memory.signatures,
        stack,
    };
    let mut locked = false;
    loop {
        let round = if locked {
            app.locked()
        } else {
            app.one_wallet(wallet_file)
        };
        // Forget and the idle lock both end the round here, before another wallet can open.
        wallet_file.zeroize();
        app.wipe_wallet();
        wipe_stack(stack);
        app.face.wipe();
        locked = false;
        match round {
            Ok(Next::Start) => {}
            Ok(Next::Update) => return End::Update,
            Err(Off) if app.face.was_quiet() => locked = true,
            Err(Off) => return End::Off,
        }
    }
}

struct App<'a, C, F> {
    curve: &'a C,
    face: &'a mut F,
    file: &'a mut [u8; LARGEST],
    /// After [`Joiner::lend`], the file that leaves the device.
    joiner: &'a mut Joiner,
    painter: &'a mut Painter,
    unpacker: &'a mut Unpacker,
    files: &'a mut Files,
    keys: &'a mut [WalletKey],
    signatures: &'a mut [Signature],
    stack: usize,
}

/// What leaves the device.
#[derive(Clone, Copy)]
enum Output {
    /// As QR codes this is a series, as BBQr has it.
    Signed,
    /// This is one QR code with the plain text.
    Account,
    Approval,
}

/// The seed words lead to a wallet, and what is there is wiped after it.
type Wallet = Option<Secret<Master>>;

impl<C: Curve, F: Face> App<'_, C, F> {
    /// Hides unavailable entries while keeping each action at its original index.
    fn choose_available<const N: usize>(
        &mut self,
        title: &[u8],
        rows: [Option<&[u8]>; N],
    ) -> Result<Choice, Off> {
        let mut visible = [&b""[..]; N];
        let mut original = [0; N];
        let mut count = 0;
        for (index, row) in rows.into_iter().enumerate() {
            if let Some(row) = row {
                visible[count] = row;
                original[count] = index;
                count += 1;
            }
        }
        Ok(match self.face.choose(title, &visible[..count])? {
            Choice::Row(row) => Choice::Row(original[row]),
            Choice::Cancel => Choice::Cancel,
        })
    }

    fn wipe_wallet(&mut self) {
        self.face.device().forget_scan();
        self.file.zeroize();
        self.joiner.lend().zeroize();
        self.keys.fill(WalletKey::EMPTY);
        self.signatures.fill(Signature::EMPTY);
        *self.files = Files::new();
        *self.unpacker = Unpacker::new();
        black_box((&self.keys, &self.signatures, &self.files, &self.unpacker));
        self.painter.wipe();
    }

    /// Nobody was there for a while.
    fn locked(&mut self) -> Result<Next, Off> {
        self.face.tell(b"Locked", false, F::LOCKED)?;
        Ok(Next::Start)
    }

    /// From the first screen until the words are forgotten.
    /// The round's stack frame must end before `run` wipes it.
    #[inline(never)]
    fn one_wallet(&mut self, wallet_file: &mut [u8; WALLET_FILE]) -> Result<Next, Off> {
        self.face.tell(
            b"Oxivault signer",
            true,
            "For test coins only. Never type the words of a wallet with real money.",
        )?;
        let mut wallet: Wallet = None;
        while wallet.is_none() {
            let rows: [Option<&[u8]>; 5] = [
                Some(b"Type the words"),
                F::QR_FILES.then_some(b"Scan the words"),
                Some(b"New words from dice"),
                F::UPDATES.then_some(b"Update"),
                Some(b"Switch off"),
            ];
            let made = match self.choose_available(b"Oxivault signer", rows)? {
                Choice::Row(0) => self.unlock(&mut wallet),
                Choice::Row(1) => self.unlock_code(true, &mut wallet),
                Choice::Row(2) => self.unlock_dice(&mut wallet),
                Choice::Row(3) => return Ok(Next::Update),
                Choice::Row(_) if self.face.switch_off()? => return Err(Off),
                Choice::Row(_) | Choice::Cancel => continue,
            };
            wipe_stack(self.stack);
            self.face.blank();
            made?;
        }
        match &wallet {
            Some(master) => self.home(&master.0, wallet_file),
            None => Ok(Next::Start),
        }
    }

    /// Asks for the words until they are good, or the user leaves.
    #[inline(never)]
    fn unlock(&mut self, wallet: &mut Wallet) -> Result<(), Off> {
        let mut words = Secret(Words::new());
        loop {
            if !self.face.enter_words(&mut words)? {
                return Ok(());
            }
            if self.open_wallet(&words, wallet)? {
                return Ok(());
            }
            wipe_stack(self.stack);
            self.face.blank();
        }
    }

    #[inline(never)]
    fn unlock_dice(&mut self, wallet: &mut Wallet) -> Result<(), Off> {
        let mut words = Secret(Words::new());
        let confirmed = dice::confirm(self.face, &mut words, self.stack);
        wipe_stack(self.stack);
        if confirmed? {
            self.offer_code(&words)?;
            self.open_wallet(&words, wallet)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn open_wallet(&mut self, words: &Secret<Words>, wallet: &mut Wallet) -> Result<bool, Off> {
        let mut passphrase = Secret(Passphrase::new());
        if !self.face.enter_passphrase(&mut passphrase)? {
            return Ok(false);
        }
        self.face.wait_for("Making the keys.");
        let made = make(self.curve, words, &passphrase, wallet);
        wipe_stack(self.stack);
        match made {
            Ok(()) => Ok(true),
            Err(refusal) => {
                self.refuse(refusal)?;
                Ok(false)
            }
        }
    }

    fn home(&mut self, master: &Master, wallet_file: &mut [u8; WALLET_FILE]) -> Result<Next, Off> {
        let title = Line::<26>::of(&[b"Wallet ", &hex(&master.fingerprint())]).unwrap_or_default();
        loop {
            let rows: [Option<&[u8]>; 9] = [
                Some(b"Sign a file"),
                F::QR_FILES.then_some(b"Sign from QR codes"),
                Some(b"Show the account"),
                Some(b"Show an address"),
                Some(b"Forget the words"),
                F::UPDATES.then_some(b"Update"),
                Some(b"Switch off"),
                Some(b"Shared wallets"),
                Some(b"Check a backup"),
            ];
            match self.choose_available(title.as_bytes(), rows)? {
                Choice::Row(0) => self.sign_file(master, None)?,
                Choice::Row(1) => self.sign_codes(master, None)?,
                Choice::Row(2) => {
                    self.show_account(master)?;
                    self.wipe_wallet();
                    wipe_stack(self.stack);
                }
                Choice::Row(3) => self.show_receiving(master)?,
                Choice::Row(4) => return Ok(Next::Start),
                Choice::Row(5) => return Ok(Next::Update),
                Choice::Row(6) => {
                    if self.face.switch_off()? {
                        return Err(Off);
                    }
                }
                Choice::Row(7) => {
                    if let Some(next) = self.shared_menu(master, wallet_file)? {
                        return Ok(next);
                    }
                }
                Choice::Row(_) => {
                    let checked = self.check_backup(master);
                    wipe_stack(self.stack);
                    self.face.blank();
                    checked?;
                }
                // Only the last rows leave the wallet. A key pressed once too often does not.
                Choice::Cancel => {}
            }
        }
    }

    // ---- Signing ----

    /// The user chooses a file on the card.
    fn sign_file(&mut self, master: &Master, wallet: Option<&SharedWallet<'_>>) -> Result<(), Off> {
        self.files.select_wallets(false);
        self.face.wait_for("Looking at the card.");
        if let Err(error) = self.face.device().list(self.files) {
            return self.fail(error);
        }
        let Some(file) = self.choose_file()? else {
            return Ok(());
        };
        self.face.wait_for("Checking the file.");
        match self.face.device().read(&file, self.file) {
            Ok(length) => self.review(master, wallet, length, file.name.as_bytes()),
            Err(error) => self.fail(error),
        }
    }

    /// The user holds one QR code after the other before the scanner.
    fn sign_codes(
        &mut self,
        master: &Master,
        wallet: Option<&SharedWallet<'_>>,
    ) -> Result<(), Off> {
        self.face.wait_for(F::SCANNER[0]);
        if !self.face.device().scan() {
            return self.scanner_missing();
        }
        let scanned = self.scan();
        self.face.device().stop_scanning();
        // Somebody may have shown a code of seed words.
        self.face.device().forget_scan();
        match scanned? {
            Ok(false) => Ok(()),
            Ok(true) => {
                self.face.wait_for("Checking the file.");
                match joined(self.joiner, self.unpacker, self.file) {
                    Some(Ok(length)) => self.review(master, wallet, length, b"scanned.psbt"),
                    Some(Err(refusal)) => self.refuse(refusal),
                    None => Ok(()),
                }
            }
            Err(refusal) => self.refuse(refusal),
        }
    }

    /// Takes one code after the other until all parts are here, or the user stops.
    fn scan(&mut self) -> Result<Result<bool, Refusal>, Off> {
        self.joiner.clear();
        let mut unreadable = false;
        while self.joiner.joined().is_none() {
            let total = self.joiner.total();
            let progress = Progress {
                here: total - self.joiner.missing(),
                total,
                unreadable,
                words: false,
            };
            unreadable = match self.face.listen(&progress)? {
                Heard::Code => false,
                Heard::Unreadable => true,
                Heard::Missing => {
                    self.scanner_missing()?;
                    return Ok(Ok(false));
                }
                Heard::Stop => return Ok(Ok(false)),
            };
            if !unreadable {
                if let Err(refusal) = self.joiner.add(self.face.device().scanned()) {
                    return Ok(Err(refusal));
                }
            }
        }
        Ok(Ok(true))
    }

    fn scanner_missing(&mut self) -> Result<(), Off> {
        let [_, title, text] = F::SCANNER;
        self.face.tell(title.as_bytes(), true, text)
    }

    fn choose_file(&mut self) -> Result<Option<File>, Off> {
        if self.files.all().is_empty() {
            let text = "There is no PSBT file on the card. It must not be in a folder.";
            self.face.tell(b"No file", true, text)?;
            return Ok(None);
        }
        if self.files.more() {
            let text = "The card has more than 64 PSBT files. The list has only the first ones.";
            self.face.tell(b"Many files", true, text)?;
        }
        self.face.choose_file(self.files)
    }

    /// Leads through the file at the start of the memory, and signs it if the user approves.
    fn review(
        &mut self,
        master: &Master,
        wallet: Option<&SharedWallet<'_>>,
        length: usize,
        name: &[u8],
    ) -> Result<(), Off> {
        let signed = if let Some(wallet) = wallet {
            self.sign_shared(wallet, length)?
        } else {
            let file = &self.file[..length];
            let psbt = match Psbt::parse(file) {
                Ok(psbt) => psbt,
                Err(e) => return self.refuse(e),
            };
            match psbt.generic_message() {
                Err(e) => return self.refuse(e),
                Ok(Some(text)) => {
                    let result = crate::message::sign_message(
                        self.curve,
                        master,
                        file,
                        text,
                        self.joiner.lend(),
                        self.stack,
                        |page, number, count| {
                            self.face.review_rows(
                                page.title,
                                &page.rows.each_ref().map(|r| r.as_bytes()),
                                number,
                                count,
                                ReviewAction::Sign,
                            )
                        },
                    )?;
                    return match result {
                        Ok(n) => self.hand_over(
                            b"Message signed",
                            n,
                            &[b"message-signed"],
                            Output::Signed,
                        ),
                        Err(why) => self.face.tell(b"Refused", true, why),
                    };
                }
                Ok(None) => {}
            }
            let session = Review::new(self.curve, master, psbt, self.keys).and_then(Session::new);
            // Making the wallet's keys leaves parts of secret ones behind.
            wipe_stack(self.stack);
            let approved = match session {
                Ok(session) => read_through(self.face, session)?,
                Err(refusal) => Err(refusal),
            };
            approved.and_then(|request| {
                self.face.wait_for("Signing.");
                let signed = request.sign(self.curve, self.signatures, self.joiner.lend());
                wipe_stack(self.stack);
                signed
            })
        };
        match signed {
            Ok(length) => {
                let mut start = Line::<48>::new();
                for &letter in stem(name) {
                    start.push(letter);
                }
                self.hand_over(
                    b"Signed",
                    length,
                    &[start.as_bytes(), b"-signed"],
                    Output::Signed,
                )
            }
            Err(refusal) => self.refuse(refusal),
        }
    }

    // ---- The account ----

    fn address_type(&mut self) -> Result<Option<bool>, Off> {
        Ok(
            match self
                .face
                .choose(b"Address type", &[b"SegWit (tb1q)", b"Taproot (tb1p)"])?
            {
                Choice::Row(0) => Some(false),
                Choice::Row(1) => Some(true),
                _ => None,
            },
        )
    }

    /// The user chooses the number of an account, for a wallet that watches it. The caller wipes its text.
    #[inline(never)]
    fn show_account(&mut self, master: &Master) -> Result<(), Off> {
        let Some(taproot) = self.address_type()? else {
            return Ok(());
        };
        let Some(account) = self.face.enter_number(NumberFor::WatchAccount)? else {
            return Ok(());
        };
        self.face.wait_for("Making the keys.");
        let text = descriptor_for(self.curve, master, taproot, account);
        wipe_stack(self.stack);
        let text = match text {
            Ok(text) => text,
            Err(refusal) => return self.refuse(refusal),
        };
        let bytes = text.as_bytes();
        self.joiner.lend()[..bytes.len()].copy_from_slice(bytes);
        let fingerprint = hex(&master.fingerprint());
        let number = decimal(account);
        let prefix: &[u8] = if taproot { b"tr-" } else { b"watch-" };
        let name: [&[u8]; 4] = [prefix, &fingerprint, b"-", number.as_bytes()];
        self.hand_over(b"Account", bytes.len(), &name, Output::Account)
    }

    fn show_receiving(&mut self, master: &Master) -> Result<(), Off> {
        let Some(taproot) = self.address_type()? else {
            return Ok(());
        };
        let Some(account) = self.face.enter_number(NumberFor::ReceiveAccount)? else {
            return Ok(());
        };
        self.receiving(
            master,
            None,
            KeyPath {
                taproot,
                account,
                change: false,
                index: 0,
            },
        )
    }

    fn receiving(
        &mut self,
        master: &Master,
        wallet: Option<&SharedWallet<'_>>,
        mut path: KeyPath,
    ) -> Result<(), Off> {
        loop {
            let address = match wallet {
                Some(wallet) => wallet.receiving_address(self.curve, path.index),
                None => receive(self.curve, master, path),
            };
            wipe_stack(self.stack);
            let address = match address {
                Ok(address) => address,
                Err(refusal) => return self.refuse(refusal),
            };
            let page = AddressPage {
                path,
                address,
                shared: wallet.is_some(),
            };
            loop {
                let next = match self.face.receiving(&page)? {
                    AddressKey::Previous => path.index.checked_sub(1),
                    AddressKey::Next if path.index < LAST_INDEX => Some(path.index + 1),
                    AddressKey::Next => None,
                    AddressKey::Index => self.face.enter_number(NumberFor::Address)?,
                    AddressKey::Code => {
                        if let Err(refusal) = self.face.receiving_code(self.painter, &page)? {
                            self.refuse(refusal)?;
                        }
                        None
                    }
                    AddressKey::Close => return Ok(()),
                };
                if let Some(index) = next {
                    path.index = index;
                    break;
                }
            }
        }
    }

    // ---- Handing over ----

    /// The first bytes in the joiner's memory leave the device.
    fn hand_over(
        &mut self,
        title: &[u8],
        length: usize,
        name: &[&[u8]],
        output: Output,
    ) -> Result<(), Off> {
        loop {
            let rows: [Option<&[u8]>; 3] = [
                Some(b"Save to the card"),
                F::QR_FILES.then_some(b"Show as QR codes"),
                Some(b"Done"),
            ];
            match self.choose_available(title, rows)? {
                Choice::Row(0) => self.save(length, name, output)?,
                Choice::Row(1) => match output {
                    Output::Signed => self.show_codes(length)?,
                    Output::Account => self.show_text(length)?,
                    Output::Approval => return Ok(()),
                },
                Choice::Row(_) => return Ok(()),
                Choice::Cancel => {}
            }
        }
    }

    /// One QR code after the other, again and again, until the user has enough.
    fn show_codes(&mut self, length: usize) -> Result<(), Off> {
        let file = &self.joiner.lend()[..length];
        let split = |size: usize| Splitter::new(file, F::SIZES[size].letters);
        // Large squares are easier to read, but nobody wants to wait for too many codes.
        let few = matches!(split(0), Ok(codes) if codes.total() <= MANY);
        let size = if few { 0 } else { 1 };
        let codes = match split(size) {
            Ok(codes) => codes,
            Err(refusal) => return self.refuse(refusal),
        };
        match self
            .face
            .show_series(self.painter, &codes, F::SIZES[size])?
        {
            Ok(()) => Ok(()),
            Err(refusal) => self.refuse(refusal),
        }
    }

    fn show_text(&mut self, length: usize) -> Result<(), Off> {
        let text = &self.joiner.lend()[..length];
        match self.face.show_text(self.painter, text)? {
            Ok(()) => Ok(()),
            Err(refusal) => self.refuse(refusal),
        }
    }

    /// Makes a new file. If there is one with this name, a number goes to its end.
    fn save(&mut self, length: usize, name: &[&[u8]], output: Output) -> Result<(), Off> {
        let ending: &[u8] = match output {
            Output::Signed => b".psbt",
            Output::Account => b".txt",
            Output::Approval => b".approval",
        };
        let mut base = Name::new();
        for &letter in name.iter().copied().flatten() {
            // A card cannot have these in a name (FAT specification, "Long directory entries").
            let bad = matches!(
                letter,
                b'"' | b'*' | b'/' | b':' | b'<' | b'>' | b'?' | b'\\' | b'|'
            );
            base.push(if bad { b'_' } else { letter });
        }
        self.face.wait_for("Writing to the card.");
        for number in 1..=9 {
            let digits = [b'-', b'0' + number];
            let digits = if number == 1 { &[][..] } else { &digits[..] };
            let Some(name) = Name::of(&[base.as_bytes(), digits, ending]) else {
                break;
            };
            match self
                .face
                .device()
                .save(&name, &self.joiner.lend()[..length])
            {
                Err(FileError::Exists) => {}
                Err(error) if matches!(output, Output::Approval) => {
                    let text = match error {
                        FileError::OnlyReading => "To save the approval, use a FAT32 card.",
                        FileError::TableTooLarge => card_write_error(error),
                        FileError::Locked => "To save the approval, use an unlocked card.",
                        FileError::Full => {
                            "The card has no room for this approval. Use another card."
                        }
                        FileError::NotWritten => {
                            "The approval could not be written. Try another card."
                        }
                        _ => return self.fail(error),
                    };
                    return self.face.tell(b"The card", true, text);
                }
                Err(error) => return self.fail(error),
                Ok(()) => return self.face.saved(&name),
            }
        }
        self.fail(FileError::Exists)
    }

    // ---- What went wrong ----

    fn refuse(&mut self, refusal: Refusal) -> Result<(), Off> {
        self.face.tell(b"Refused", true, reason(refusal))
    }

    fn fail(&mut self, error: FileError) -> Result<(), Off> {
        let text = match error {
            FileError::Missing => F::NO_CARD,
            FileError::OnlyReading
            | FileError::TableTooLarge
            | FileError::Locked
            | FileError::Full
            | FileError::NotWritten
                if !F::QR_FILES =>
            {
                card_write_error(error)
            }
            _ => file_error(error),
        };
        self.face.tell(b"The card", true, text)
    }
}

fn card_write_error(error: FileError) -> &'static str {
    match error {
        FileError::OnlyReading => "The signer cannot write to this card. Use a FAT32 card.",
        FileError::TableTooLarge => {
            "This card is too large to write to. Take one of at most 256 GB."
        }
        FileError::Locked => "Nobody may write to this card. Use an unlocked card.",
        FileError::Full => "The card has no room for the file. Use another card.",
        FileError::NotWritten => "The file could not be written. Try again with another card.",
        _ => file_error(error),
    }
}

pub(crate) fn file_error(error: FileError) -> &'static str {
    match error {
        FileError::Exists => "There are already too many files with this name.",
        FileError::TooLarge => "The file is too large. This signer reads up to 160 KB.",
        FileError::Missing => "There is no card.",
        FileError::Changed => "This is another card than before. Choose the file again.",
        FileError::Format => "The signer cannot read this card. It must have FAT format.",
        FileError::OnlyReading => {
            "The signer cannot write to this card. Take one in FAT32 format, or show QR codes."
        }
        FileError::TableTooLarge => {
            "This card is too large to write to. Take one of at most 256 GB, or show QR codes."
        }
        FileError::Locked => "Nobody may write to this card. Take another one, or show QR codes.",
        FileError::Full => {
            "The card has no place for the file. Take another one, or show QR codes."
        }
        FileError::Broken => "The card does not answer as it should. Take another one.",
        FileError::NotWritten => {
            "The file could not be written. Try again with another card, or show QR codes."
        }
    }
}

/// The wallet goes straight to its place. A value that is handed back would leave copies in the frames
/// of the callers, which [`wipe_stack`] does not reach.
#[inline(never)]
fn make<C: Curve>(
    curve: &C,
    words: &Secret<Words>,
    passphrase: &Secret<Passphrase>,
    wallet: &mut Wallet,
) -> Result<(), Refusal> {
    let words = words.0.as_bytes().trim_ascii_end();
    let master = Master::from_words(curve, words, passphrase.0.as_bytes())?;
    *wallet = Some(Secret(master));
    Ok(())
}

/// Derive afresh and keep all temporary keys below the frame that wipes the stack.
#[inline(never)]
fn receive<C: Curve>(curve: &C, master: &Master, path: KeyPath) -> Result<Text, Refusal> {
    receiving_address(curve, master, path.taproot, path.account, path.index)
}

/// Shows one page after the other, as the session wants it, until the user approves or cancels.
/// A function of its own in the program too, because each session takes its place on the stack.
#[inline(never)]
fn read_through<'a, F: Face>(
    face: &mut F,
    mut session: Session<'a>,
) -> Result<Result<SigningRequest<'a>, Refusal>, Off> {
    loop {
        let page = match session.page() {
            Ok(page) => page,
            Err(refusal) => return Ok(Err(refusal)),
        };
        let number = session.position() + 1;
        let key = face.review(&page, number, session.page_count(), ReviewAction::Sign)?;
        session = match session.press(key) {
            Answer::Reading(session) => session,
            Answer::Approved(request) => return Ok(Ok(request)),
            Answer::Cancelled => return Ok(Err(Refusal::Rejected)),
        };
    }
}
