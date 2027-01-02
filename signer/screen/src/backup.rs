//! Seed words as a QR code on paper, and the check of a written backup.

use super::{App, Wallet};
use crate::codes::{CodePart, Painter};
use crate::dice::{copy_packed, pack, show_scanned};
use crate::line::hex;
use crate::{reason, wipe_stack, Choice, Device, Face, Heard, Line, Off, Progress, Secret, Words};
use oxivault_signer_core::{code_from_words, words_from_code, Curve, Key, Master, Refusal};

impl<C: Curve, F: Face> App<'_, C, F> {
    /// Waits for one code and hands it to `take`. Then the scanner sleeps, and its text is gone. Nothing if the user
    /// leaves, or after a refusal.
    pub(super) fn one_code<T>(
        &mut self,
        words: bool,
        take: impl FnOnce(&[u8]) -> Result<T, Refusal>,
    ) -> Result<Option<T>, Off> {
        self.face.wait_for(F::SCANNER[0]);
        if !self.face.device().scan() {
            return self.scanner_missing().map(|()| None);
        }
        let mut progress = Progress {
            here: 0,
            total: 0,
            unreadable: false,
            words,
        };
        let heard = loop {
            match self.face.listen(&progress) {
                Ok(Heard::Unreadable) => progress.unreadable = true,
                heard => break heard,
            }
        };
        let taken = match heard {
            Ok(Heard::Code) => Some(take(self.face.device().scanned())),
            _ => None,
        };
        self.face.device().stop_scanning();
        self.face.device().forget_scan();
        match (heard?, taken) {
            (_, Some(Ok(taken))) => return Ok(Some(taken)),
            (_, Some(Err(refusal))) => self.refuse(refusal)?,
            (Heard::Missing, _) => self.scanner_missing()?,
            _ => {}
        }
        Ok(None)
    }

    /// Says whether there are words now.
    fn scan_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        let read = self.one_code(true, |code| read_words::<F>(code, words));
        wipe_stack(self.stack);
        Ok(read?.is_some())
    }

    /// The words of a code lead to a wallet as typed ones do. With `shows` the user sees them before.
    #[inline(never)]
    pub(super) fn unlock_code(&mut self, shows: bool, wallet: &mut Wallet) -> Result<(), Off> {
        let mut words = Secret(Words::new());
        if self.scan_words(&mut words)? && (!shows || show_scanned(self.face, &words.0)?) {
            self.open_wallet(&words, wallet)?;
        }
        Ok(())
    }

    /// New words can go onto paper as a code too. Later they are no longer here.
    #[inline(never)]
    pub(super) fn offer_code(&mut self, words: &Secret<Words>) -> Result<(), Off> {
        let mut drawn = false;
        loop {
            let (title, draw): (&[u8], &[u8]) = if drawn {
                (b"Is the drawing right?", b"See the code again")
            } else {
                (b"Draw them as a code?", b"Draw it on paper")
            };
            let scan = (drawn && F::QR_FILES).then_some(&b"Scan the drawing"[..]);
            match self.choose_available(title, [scan, Some(draw), Some(b"Go on")])? {
                Choice::Row(0) => {
                    if self.drawing_is_right(words)? {
                        return Ok(());
                    }
                }
                Choice::Row(1) => {
                    let shown = show_parts(self.face, self.painter, &words.0);
                    self.painter.wipe();
                    wipe_stack(self.stack);
                    self.face.blank();
                    drawn |= shown?;
                    if drawn && !F::QR_FILES {
                        let text =
                            "This signer has no scanner. One that has can check the drawing.";
                        self.face.tell(b"Not checked yet", true, text)?;
                    }
                }
                _ => return Ok(()),
            }
        }
    }

    fn drawing_is_right(&mut self, words: &Secret<Words>) -> Result<bool, Off> {
        let right = self.one_code(true, |code| Ok(gives::<F>(code, words)));
        wipe_stack(self.stack);
        let Some(right) = right? else {
            return Ok(false);
        };
        let (title, text): (&[u8], _) = if right {
            (
                b"The drawing is right",
                "It gives the words that you have written down.",
            )
        } else {
            (
                b"The drawing is wrong",
                "It does not give these words. Compare it with every part of the code again.",
            )
        };
        self.face.tell(title, !right, text)?;
        Ok(right)
    }

    /// Whether other words and a passphrase make the wallet that is open, which stays as it is.
    #[inline(never)]
    pub(super) fn check_backup(&mut self, master: &Master) -> Result<(), Off> {
        let rows = [
            Some(&b"Type the words"[..]),
            F::QR_FILES.then_some(b"Scan the words"),
            Some(b"Back"),
        ];
        let mut backup: Wallet = None;
        match self.choose_available(b"Check a backup", rows)? {
            Choice::Row(0) => self.unlock(&mut backup)?,
            Choice::Row(1) => self.unlock_code(false, &mut backup)?,
            _ => {}
        }
        let Some(backup) = &backup else {
            return Ok(());
        };
        let same = master.same(&backup.0);
        let (title, end): (&[u8], &[u8]) = if same {
            (
                b"The backup is right",
                ". Both have the same keys.".as_bytes(),
            )
        } else {
            (
                b"Not the same wallet",
                ". They are not the same. Check the words and the passphrase.".as_bytes(),
            )
        };
        let [open, other] = [master, &backup.0].map(|m| hex(&m.fingerprint()));
        let text = Line::<126>::of(&[b"Open wallet ", &open, b", backup ", &other, end]);
        let text = text.unwrap_or_default();
        let text = core::str::from_utf8(text.as_bytes()).unwrap_or_default();
        self.face.tell(title, !same, text)
    }
}

/// A scanner that changes bytes could make other words of a CompactSeedQR, which has up to 32 of them, so it must not
/// read one.
#[inline(never)]
fn read_words<F: Face>(code: &[u8], words: &mut Secret<Words>) -> Result<(), Refusal> {
    if !F::COMPACT_CODES && code.len() <= 32 {
        return Err(Refusal::NoWordCode);
    }
    let mut packed = Secret([0; 24]);
    words_from_code(code, &mut packed.0)?;
    copy_packed(&packed.0, &mut words.0);
    Ok(())
}

#[inline(never)]
fn gives<F: Face>(code: &[u8], words: &Secret<Words>) -> bool {
    let mut read = Secret(Words::new());
    read_words::<F>(code, &mut read).is_ok() && read.0.as_bytes() == words.0.as_bytes()
}

/// One part of the code after the other. Says whether the user has drawn all of them.
#[inline(never)]
fn show_parts<F: Face>(face: &mut F, painter: &mut Painter, words: &Words) -> Result<bool, Off> {
    let mut packed = Secret([0; 24]);
    let count = pack(words, &mut packed.0);
    let mut digits = Secret([0; 96]);
    let made = code_from_words(&packed.0[..count], &mut digits.0);
    let code = match made.and_then(|length| painter.seed(&digits.0[..length])) {
        Ok(code) => code,
        Err(refusal) => {
            face.tell(b"Refused", true, reason(refusal))?;
            return Ok(false);
        }
    };
    let text = if count == 12 {
        "Nobody else and no camera may see the code. Draw 25 by 25 empty squares on paper first."
    } else {
        "Nobody else and no camera may see the code. Draw 29 by 29 empty squares on paper first."
    };
    face.tell(b"Keep this private", true, text)?;
    let mut index = 0;
    loop {
        let part = CodePart::new(&code, index);
        match face.code_part(&part)? {
            Key::Cancel => return Ok(false),
            Key::Back => index = index.saturating_sub(1),
            Key::Next if part.is_last() => return Ok(true),
            Key::Next => index += 1,
            _ => {}
        }
    }
}
