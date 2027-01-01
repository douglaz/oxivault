//! The shared wallet owns its descriptor until it closes. Payment files use the ordinary buffers.

use super::{App, Next, Output, WALLET_FILE};
use crate::account::shared_key;
use crate::line::hex;
use crate::{
    decimal, wipe_stack, Choice, Device, Face, FileError, Heard, Line, NumberFor, Off, Passphrase,
    Progress, ReviewAction, Secret,
};
use oxivault_signer_core::{
    save_approval, Curve, Key, KeyPath, Master, OpenApproval, Psbt, Refusal, RegisteredAnswer,
    RegisteredPage, RegisteredSession, SharedPaymentAnswer, SharedPaymentSession, SharedReview,
    SharedSigningRequest, SharedWallet, WalletAnswer, WalletPage, WalletSession, APPROVAL_MAGIC,
    COLUMNS, ROWS, TITLE_COLUMNS,
};
use zeroize::Zeroize;

impl<C: Curve, F: Face> App<'_, C, F> {
    pub(super) fn shared_menu(
        &mut self,
        master: &Master,
        storage: &mut [u8; WALLET_FILE],
    ) -> Result<Option<Next>, Off> {
        loop {
            let loaded = match self.choose_available(
                b"Shared wallets",
                [
                    Some(b"Open from the card"),
                    F::QR_FILES.then_some(b"Open from a QR code"),
                    Some(b"Export this key"),
                    Some(b"Back"),
                ],
            )? {
                Choice::Row(0) => self.wallet_card(storage),
                Choice::Row(1) => self.wallet_code(storage),
                Choice::Row(2) => {
                    self.export_key(master)?;
                    self.wipe_wallet();
                    wipe_stack(self.stack);
                    self.face.wipe();
                    continue;
                }
                _ => return Ok(None),
            };
            let outcome = match loaded {
                Ok(Some(length)) => self.shared_round(master, &storage[..length]),
                Ok(None) => Ok(None),
                Err(off) => Err(off),
            };
            storage.zeroize();
            self.wipe_wallet();
            wipe_stack(self.stack);
            self.face.wipe();
            if let Some(next) = outcome? {
                return Ok(Some(next));
            }
        }
    }

    // Keep the card reader's copy of the list below the frame that wipes it.
    #[inline(never)]
    fn wallet_card(&mut self, storage: &mut [u8]) -> Result<Option<usize>, Off> {
        self.files.select_wallets(true);
        self.face.wait_for("Looking at the card.");
        if let Err(error) = self.face.device().list(self.files) {
            self.fail(error)?;
            return Ok(None);
        }
        if self.files.all().is_empty() {
            self.face.tell(
                b"No wallet file",
                true,
                "Put the descriptor or saved approval in the card's main folder.",
            )?;
            return Ok(None);
        }
        if self.files.more() {
            self.face.tell(
                b"Many files",
                true,
                "The list shows only the first 64 wallet files.",
            )?;
        }
        let Some(file) = self.face.choose_file(self.files)? else {
            return Ok(None);
        };
        self.face.wait_for("Reading the wallet.");
        match self.face.device().read(&file, storage) {
            Ok(length) => Ok(Some(length)),
            Err(FileError::TooLarge) => {
                self.face.tell(
                    b"Wallet file too large",
                    true,
                    "A wallet file can hold up to 18 KiB.",
                )?;
                Ok(None)
            }
            Err(error) => {
                self.fail(error)?;
                Ok(None)
            }
        }
    }

    // Keep the scanner's copy of the list below the frame that wipes it.
    #[inline(never)]
    fn wallet_code(&mut self, storage: &mut [u8]) -> Result<Option<usize>, Off> {
        self.face.wait_for("Waking the scanner.");
        if !self.face.device().scan() {
            return self.scanner_missing().map(|()| None);
        }
        let mut progress = Progress {
            here: 0,
            total: 0,
            unreadable: false,
        };
        let scanned = loop {
            match self.face.listen(&progress) {
                Ok(Heard::Unreadable) => progress.unreadable = true,
                Ok(Heard::Missing) => {
                    self.face.device().stop_scanning();
                    return self.scanner_missing().map(|()| None);
                }
                Ok(Heard::Code) => {
                    let text = self.face.device().scanned();
                    let length = storage.get_mut(..text.len()).map(|out| {
                        out.copy_from_slice(text);
                        out.len()
                    });
                    break Ok(length.ok_or(Refusal::CodesTooLarge).map(Some));
                }
                Ok(Heard::Stop) => break Ok(Ok(None)),
                Err(off) => break Err(off),
            }
        };
        self.face.device().stop_scanning();
        match scanned? {
            Ok(length) => Ok(length),
            Err(refusal) => {
                self.refuse(refusal)?;
                Ok(None)
            }
        }
    }

    // The descriptor and the open wallet leave the stack before the caller wipes it.
    #[inline(never)]
    fn shared_round(&mut self, master: &Master, file: &[u8]) -> Result<Option<Next>, Off> {
        let Some(wallet) = self.approve_list(master, file)? else {
            return Ok(None);
        };
        let (required, signers) = wallet.threshold();
        let threshold = threshold(required, signers);
        let title = Line::<TITLE_COLUMNS>::of(&[b"Shared wallet ", threshold.as_bytes()])
            .unwrap_or_default();
        loop {
            let rows: [Option<&[u8]>; 8] = [
                Some(b"Save the approval"),
                Some(b"Show an address"),
                Some(b"Sign a file"),
                F::QR_FILES.then_some(b"Sign from QR codes"),
                Some(b"Close shared wallet"),
                Some(b"Forget the words"),
                F::UPDATES.then_some(b"Update"),
                Some(b"Switch off"),
            ];
            match self.choose_available(title.as_bytes(), rows)? {
                Choice::Row(0) => self.write_approval(&wallet)?,
                Choice::Row(1) => self.receiving(
                    master,
                    Some(&wallet),
                    KeyPath {
                        taproot: false,
                        account: wallet.account(),
                        change: false,
                        index: 0,
                    },
                )?,
                Choice::Row(2) => self.sign_file(master, Some(&wallet))?,
                Choice::Row(3) => self.sign_codes(master, Some(&wallet))?,
                Choice::Row(4) | Choice::Cancel => return Ok(None),
                Choice::Row(5) => return Ok(Some(Next::Start)),
                Choice::Row(6) => return Ok(Some(Next::Update)),
                Choice::Row(_) if self.face.switch_off()? => return Err(Off),
                Choice::Row(_) => {}
            }
        }
    }

    fn approve_list<'a>(
        &mut self,
        master: &'a Master,
        file: &'a [u8],
    ) -> Result<Option<SharedWallet<'a>>, Off> {
        self.face.wait_for("Checking the wallet.");
        let text = if file.starts_with(&APPROVAL_MAGIC) {
            let opened = RegisteredSession::open(self.curve, master, file);
            wipe_stack(self.stack);
            match opened {
                Ok(OpenApproval::Confirm(mut session)) => loop {
                    let page = session.page();
                    let key = registered_page(self.face, &page)?;
                    match session.press(key) {
                        RegisteredAnswer::Reading(next) => session = next,
                        RegisteredAnswer::Approved(wallet) => return Ok(Some(wallet)),
                        RegisteredAnswer::Cancelled => return Ok(None),
                    }
                },
                Ok(OpenApproval::WrongCode(text)) => {
                    if !matches!(
                        self.face.choose(
                            b"Approval code is wrong",
                            &[b"Review the full list", b"Cancel"]
                        )?,
                        Choice::Row(0)
                    ) {
                        return Ok(None);
                    }
                    text
                }
                Err(refusal) => {
                    self.refuse(refusal)?;
                    return Ok(None);
                }
            }
        } else {
            wallet_text(file)
        };
        let opened = WalletSession::new(self.curve, master, text);
        wipe_stack(self.stack);
        let reviewed = match opened {
            Ok(session) => wallet_pages(self.face, session)?,
            Err(refusal) => Err(refusal),
        };
        match reviewed {
            Ok(wallet) => Ok(wallet),
            Err(refusal) => {
                self.refuse(refusal)?;
                Ok(None)
            }
        }
    }

    fn write_approval(&mut self, wallet: &SharedWallet<'_>) -> Result<(), Off> {
        let mut name = Secret(Passphrase::new());
        if !self.face.enter_approval_name(&mut name)? {
            return Ok(());
        }
        self.face.wait_for("Making the approval.");
        let name = name.0.as_bytes();
        let saved = save_approval(self.curve, wallet, name, self.joiner.lend());
        wipe_stack(self.stack);
        match saved {
            Ok(length) => self.save(length, &[b"wallet-", name], Output::Approval),
            Err(refusal) => self.refuse(refusal),
        }
    }

    // Keep the displayed key below the caller's wipe, along with its derivation.
    #[inline(never)]
    fn export_key(&mut self, master: &Master) -> Result<(), Off> {
        let Some(account) = self.face.enter_number(NumberFor::SharedAccount)? else {
            return Ok(());
        };
        self.face.wait_for("Making the shared key.");
        let made = shared_key(self.curve, master, account);
        wipe_stack(self.stack);
        let key = match made {
            Ok(key) => key,
            Err(refusal) => return self.refuse(refusal),
        };
        let bytes = key.as_bytes();
        self.joiner.lend()[..bytes.len()].copy_from_slice(bytes);
        self.hand_over(
            b"Shared wallet key",
            bytes.len(),
            &[
                b"shared-",
                &hex(&master.fingerprint()),
                b"-",
                decimal(account).as_bytes(),
            ],
            Output::Account,
        )
    }

    pub(super) fn sign_shared(
        &mut self,
        wallet: &SharedWallet<'_>,
        length: usize,
    ) -> Result<Result<usize, Refusal>, Off> {
        let session = Psbt::parse(&self.file[..length])
            .and_then(|psbt| {
                if psbt.generic_message()?.is_some() {
                    return Err(Refusal::UnexpectedPath);
                }
                SharedReview::new(self.curve, wallet, psbt, self.keys)
            })
            .and_then(SharedPaymentSession::new);
        wipe_stack(self.stack);
        let approved = match session {
            Ok(session) => shared_payment_pages(self.face, session)?,
            Err(refusal) => Err(refusal),
        };
        Ok(approved.and_then(|request| {
            self.face.wait_for("Signing.");
            let signed = request.sign(self.curve, self.signatures, self.joiner.lend());
            wipe_stack(self.stack);
            signed
        }))
    }
}

/// The descriptor in a text file. Sparrow writes one with both branches, and beside it comments and one for each
/// branch alone. Any other file goes to the core as it is. Every signer of what is chosen here is shown.
pub fn wallet_text(file: &[u8]) -> &[u8] {
    let all = file.trim_ascii();
    let both = |line: &&[u8]| !line.starts_with(b"#") && line.windows(5).any(|w| w == b"<0;1>");
    let mut lines = all
        .split(|&byte| byte == b'\n')
        .map(<[u8]>::trim_ascii)
        .filter(both);
    match (lines.next(), lines.next()) {
        (Some(line), None) => line,
        _ => all,
    }
}

fn threshold(required: u8, count: usize) -> Line<COLUMNS> {
    Line::of(&[
        decimal(required as u32).as_bytes(),
        b" of ",
        decimal(count as u32).as_bytes(),
    ])
    .unwrap_or_default()
}

fn registered_page(face: &mut impl Face, page: &RegisteredPage<'_>) -> Result<Key, Off> {
    let threshold = threshold(page.required, page.signers);
    let mut fps = [Line::<COLUMNS>::new(); 3];
    for (line, pair) in fps
        .iter_mut()
        .zip(page.fingerprints[..page.signers].chunks(2))
    {
        for (index, fp) in pair.iter().enumerate() {
            if index > 0 {
                line.push(b' ');
            }
            for byte in hex(fp) {
                line.push(byte);
            }
        }
    }
    face.review_rows(
        b"Saved approval",
        &[
            page.name,
            threshold.as_bytes(),
            fps[0].as_bytes(),
            fps[1].as_bytes(),
            fps[2].as_bytes(),
            b"Open this wallet?",
        ],
        1,
        1,
        ReviewAction::OpenWallet,
    )
}

#[inline(never)]
fn wallet_pages<'a>(
    face: &mut impl Face,
    mut session: WalletSession<'a>,
) -> Result<Result<Option<SharedWallet<'a>>, Refusal>, Off> {
    let mut back = false;
    loop {
        let page = match session.page() {
            Ok(page) => page,
            Err(error) => return Ok(Err(error)),
        };
        let number = session.position() + 1;
        let count = session.page_count();
        let action = ReviewAction::ApproveList;
        let key = match page {
            WalletPage::Threshold { required, signers } => face.review_rows(
                b"Shared wallet",
                &[
                    threshold(required, signers).as_bytes(),
                    b"Compare every signer.",
                    b"",
                    b"",
                    b"",
                    b"",
                ],
                number,
                count,
                action,
            )?,
            WalletPage::Signer {
                number: signer,
                this_device,
                fingerprint,
                path,
                tpub,
            } => signer_pages(
                face,
                &SignerPage {
                    signer,
                    this_device,
                    fingerprint,
                    path,
                    tpub,
                },
                (number, count),
                back,
            )?,
            WalletPage::AllSignersRequired => face.review_rows(
                b"Warning: all signers",
                &[
                    b"Every signer is",
                    b"required to spend.",
                    b"Lose one signer and",
                    b"you lose the coins.",
                    b"",
                    b"",
                ],
                number,
                count,
                action,
            )?,
            WalletPage::Approve => face.review_rows(
                b"Approve shared wallet",
                &[
                    b"Is this the list",
                    b"you agreed to use?",
                    b"",
                    b"",
                    b"",
                    b"",
                ],
                number,
                count,
                action,
            )?,
        };
        back = matches!(key, Key::Back);
        session = match session.press(key) {
            WalletAnswer::Reading(next) => next,
            WalletAnswer::Approved(wallet) => return Ok(Ok(Some(wallet))),
            WalletAnswer::Cancelled => return Ok(Ok(None)),
        };
    }
}

struct SignerPage<'a> {
    signer: usize,
    this_device: bool,
    fingerprint: [u8; 4],
    path: &'a [u8],
    tpub: &'a [u8],
}

#[inline(never)]
fn signer_pages(
    face: &mut impl Face,
    signer: &SignerPage<'_>,
    (number, count): (usize, usize),
    back: bool,
) -> Result<Key, Off> {
    const PER_ROW: usize = 12;
    const PER_PAGE: usize = PER_ROW * ROWS;
    let path_pages = signer.path.len().div_ceil(COLUMNS * (ROWS - 1)).max(1);
    let pub_pages = signer.tpub.len().div_ceil(PER_PAGE);
    let all = path_pages + pub_pages;
    let mut at = if back { all - 1 } else { 0 };
    let ordinal = decimal(signer.signer as u32);
    let fp = hex(&signer.fingerprint);
    loop {
        let mut rows = [Line::<COLUMNS>::new(); ROWS];
        let title = if at < path_pages {
            rows[0] = Line::of(&[b"Fingerprint ", &fp]).unwrap_or_default();
            for (line, text) in rows[1..]
                .iter_mut()
                .zip(signer.path.chunks(COLUMNS).skip(at * (ROWS - 1)))
            {
                *line = Line::of(&[text]).unwrap_or_default();
            }
            let label: &[u8] = if signer.this_device {
                b" (this device)"
            } else {
                b" path"
            };
            Line::<TITLE_COLUMNS>::of(&[b"Signer ", ordinal.as_bytes(), label]).unwrap_or_default()
        } else {
            let first = (at - path_pages) * ROWS;
            for (i, (row, text)) in rows
                .iter_mut()
                .zip(signer.tpub.chunks(PER_ROW).skip(first))
                .enumerate()
            {
                let group = (first + i) * (PER_ROW / 4) + 1;
                row.push(b'0' + (group / 10) as u8);
                row.push(b'0' + (group % 10) as u8);
                for piece in text.chunks(4) {
                    row.push(b' ');
                    for &letter in piece {
                        row.push(letter);
                    }
                }
            }
            Line::of(&[b"Signer ", ordinal.as_bytes(), b" tpub groups"]).unwrap_or_default()
        };
        match face.review_rows(
            title.as_bytes(),
            &rows.each_ref().map(|row| row.as_bytes()),
            number,
            count,
            ReviewAction::ApproveList,
        )? {
            Key::Back if at > 0 => at -= 1,
            Key::Next if at + 1 < all => at += 1,
            Key::Approve => {}
            key => return Ok(key),
        }
    }
}

#[inline(never)]
fn shared_payment_pages<'a>(
    face: &mut impl Face,
    mut session: SharedPaymentSession<'a>,
) -> Result<Result<SharedSigningRequest<'a>, Refusal>, Off> {
    loop {
        let page = match session.page() {
            Ok(page) => page,
            Err(error) => return Ok(Err(error)),
        };
        let key = face.review(
            &page,
            session.position() + 1,
            session.page_count(),
            ReviewAction::Sign,
        )?;
        session = match session.press(key) {
            SharedPaymentAnswer::Reading(next) => next,
            SharedPaymentAnswer::Approved(request) => return Ok(Ok(request)),
            SharedPaymentAnswer::Cancelled => return Ok(Err(Refusal::Rejected)),
        };
    }
}
