//! A message has its own approval. Neither a payment nor a digest can be supplied at signing time.

use crate::{
    address, claims, keys, message_digest, signing, Curve, Key, KeyPath, Master, Refusal, Text,
    WalletKey,
};

/// Six rows of ten bytes. Each byte fits even when shown as a two-character escape.
const PER_PAGE: usize = 60;
pub const MAX_MESSAGE: usize = 240;

pub enum MessagePage<'a> {
    Notice,
    Address(Text, KeyPath),
    Body(&'a [u8]),
    Question,
}

pub struct MessageSession<'a> {
    request: MessageRequest<'a>,
    address: Text,
    position: usize,
    count: usize,
}

pub struct MessageRequest<'a> {
    master: &'a Master,
    key: WalletKey,
    text: &'a [u8],
}

pub enum MessageAnswer<'a> {
    Reading(MessageSession<'a>),
    Approved(MessageRequest<'a>),
    Cancelled,
}

impl<'a> MessageSession<'a> {
    pub fn new<C: Curve>(
        curve: &C,
        master: &'a Master,
        path: KeyPath,
        text: &'a [u8],
    ) -> Result<Self, Refusal> {
        if text.is_empty() || text.len() > MAX_MESSAGE {
            return Err(Refusal::OutOfRange);
        }
        check_text(text)?;
        let key = claims::derive_one(curve, master, path)?;
        let shown = if key.path.taproot {
            address(&key.tap_script)?
        } else {
            address(&keys::pay_to(&key.public_key))?
        };
        Ok(Self {
            request: MessageRequest { master, key, text },
            address: shown,
            position: 0,
            count: 4 + (text.len() - 1) / PER_PAGE,
        })
    }

    pub fn position(&self) -> usize {
        self.position
    }
    pub fn page_count(&self) -> usize {
        self.count
    }

    /// To match the origin and witness output in the transport.
    pub fn key(&self) -> WalletKey {
        self.request.key
    }

    pub fn page(&self) -> MessagePage<'a> {
        if self.position == 0 {
            return MessagePage::Notice;
        }
        if self.position == 1 {
            return MessagePage::Address(self.address, self.request.key.path);
        }
        if self.position + 1 == self.count {
            return MessagePage::Question;
        }
        let start = (self.position - 2) * PER_PAGE;
        let end = start + PER_PAGE;
        let text = self.request.text;
        if end > text.len() {
            MessagePage::Body(&text[start..])
        } else {
            MessagePage::Body(&text[start..end])
        }
    }

    pub fn press(self, key: Key) -> MessageAnswer<'a> {
        match key {
            Key::Next if self.position + 1 < self.count => MessageAnswer::Reading(Self {
                position: self.position + 1,
                ..self
            }),
            Key::Back if self.position > 0 => MessageAnswer::Reading(Self {
                position: self.position - 1,
                ..self
            }),
            Key::Approve if self.position + 1 == self.count => {
                MessageAnswer::Approved(self.request)
            }
            Key::Cancel => MessageAnswer::Cancelled,
            _ => MessageAnswer::Reading(self),
        }
    }
}

impl MessageRequest<'_> {
    /// Return the checked signature and its length, without the PSBT's ALL suffix.
    #[inline(never)]
    pub fn sign<C: Curve>(self, curve: &C) -> Result<([u8; 72], usize), Refusal> {
        let (_, digest) = message_digest(self.text, &self.key);
        let private = self.master.key(curve, self.key.path)?;
        if self.key.path.taproot {
            let raw =
                signing::checked_schnorr(curve, &private.secret, &self.key.tap_script, &digest)?;
            let mut encoded = [0; 72];
            encoded[..64].copy_from_slice(&raw);
            return Ok((encoded, 64));
        }
        let raw = private.sign(curve, &digest)?;
        if !curve.verify(&self.key.public_key, &digest, &raw) {
            return Err(Refusal::BadSignature);
        }
        let der = signing::encode(&raw);
        Ok((der.encoded, der.length))
    }
}

impl<'a> crate::Psbt<'a> {
    /// PSBT_GLOBAL_GENERIC_SIGNED_MESSAGE. An invalid field is never an absent one.
    pub fn generic_message(&self) -> Result<Option<&'a [u8]>, Refusal> {
        crate::psbt::find(&self.head[5..], 9)
    }
}

fn check_text(text: &[u8]) -> Result<(), Refusal> {
    for &byte in text {
        if byte != b'\n' && !matches!(byte, 0x20..=0x7e) {
            return Err(Refusal::OutOfRange);
        }
    }
    Ok(())
}
