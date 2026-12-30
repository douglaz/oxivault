//! Approval for the checked signer list of one shared wallet.

use crate::approval::{read_approval, valid_code};
use crate::derive::{Master, HARDENED};
use crate::descriptor::{origin_number, Descriptor, MAX_SIGNERS};
use crate::{Curve, Key, Refusal};

/// An approved wallet bound to the master whose key was checked.
pub struct SharedWallet<'a> {
    pub(crate) descriptor: Descriptor<'a>,
    pub(crate) master: &'a Master,
    pub(crate) account: u32,
    pub(crate) own: usize,
}

/// The list and every origin stay in view until the user approves or cancels.
pub struct WalletSession<'a> {
    wallet: SharedWallet<'a>,
    position: usize,
}

/// The display reads these in order. All paths and extended keys are complete.
pub enum WalletPage<'a> {
    Threshold {
        required: u8,
        signers: usize,
    },
    Signer {
        number: usize,
        this_device: bool,
        fingerprint: [u8; 4],
        path: &'a [u8],
        tpub: &'a [u8],
    },
    AllSignersRequired,
    Approve,
}

pub enum WalletAnswer<'a> {
    Reading(WalletSession<'a>),
    Approved(SharedWallet<'a>),
    Cancelled,
}

impl<'a> WalletSession<'a> {
    /// All checks are done before the first page.
    // Keep derived secrets below the caller so its stack wipe reaches them.
    #[inline(never)]
    pub fn new<C: Curve>(curve: &C, master: &'a Master, text: &'a [u8]) -> Result<Self, Refusal> {
        let descriptor = Descriptor::read(curve, text)?;
        let own = descriptor.own_signer(master.fingerprint())?;
        let Some((_, origin, _)) = descriptor.signer(own) else {
            return Err(Refusal::DescriptorOrigin);
        };
        let account = account_number(origin)?;
        let key = master.shared_account(curve, account)?;
        let stated = descriptor.signers[own].key;
        if key.public_key(curve)? != stated.point || key.chain_code() != stated.chain {
            return Err(Refusal::KeyMismatch);
        }
        let wallet = SharedWallet {
            descriptor,
            master,
            account,
            own,
        };
        Ok(WalletSession {
            wallet,
            position: 0,
        })
    }

    pub fn position(&self) -> usize {
        self.position
    }

    pub fn page_count(&self) -> usize {
        let (required, signers) = self.wallet.descriptor.threshold();
        signers + 2 + (required as usize == signers) as usize
    }

    pub fn page(&self) -> Result<WalletPage<'a>, Refusal> {
        let (required, signers) = self.wallet.descriptor.threshold();
        if self.position == 0 {
            return Ok(WalletPage::Threshold { required, signers });
        }
        if self.position <= signers {
            let i = self.position - 1;
            let Some((fingerprint, origin, tpub)) = self.wallet.descriptor.signer(i) else {
                return Err(Refusal::OutOfRange);
            };
            if origin.len() < 8 {
                return Err(Refusal::DescriptorOrigin);
            }
            return Ok(WalletPage::Signer {
                number: self.position,
                this_device: i == self.wallet.own,
                fingerprint,
                path: &origin[8..],
                tpub,
            });
        }
        if self.position + 1 < self.page_count() {
            Ok(WalletPage::AllSignersRequired)
        } else {
            Ok(WalletPage::Approve)
        }
    }

    /// Approval is available only on the last page.
    pub fn press(self, key: Key) -> WalletAnswer<'a> {
        match key {
            Key::Next if self.position + 1 < self.page_count() => WalletAnswer::Reading(Self {
                position: self.position + 1,
                ..self
            }),
            Key::Back if self.position > 0 => WalletAnswer::Reading(Self {
                position: self.position - 1,
                ..self
            }),
            Key::Approve if self.position + 1 == self.page_count() => {
                WalletAnswer::Approved(self.wallet)
            }
            Key::Cancel => WalletAnswer::Cancelled,
            _ => WalletAnswer::Reading(self),
        }
    }
}

impl SharedWallet<'_> {
    pub fn threshold(&self) -> (u8, usize) {
        self.descriptor.threshold()
    }

    /// The fingerprint of this signer.
    pub fn fingerprint(&self) -> [u8; 4] {
        self.descriptor.signers[self.own].fingerprint
    }

    /// The BIP-48 account of this device's signer.
    pub fn account(&self) -> u32 {
        self.account
    }
}

fn account_number(origin: &[u8]) -> Result<u32, Refusal> {
    let (purpose, i) = component(origin, 8)?;
    let (network, i) = component(origin, i)?;
    let (account, i) = component(origin, i)?;
    let (script, i) = component(origin, i)?;
    if i != origin.len()
        || purpose != HARDENED + 48
        || network != HARDENED + 1
        || account < HARDENED
        || script != HARDENED + 2
    {
        return Err(Refusal::UnexpectedPath);
    }
    Ok(account - HARDENED)
}

fn component(origin: &[u8], i: usize) -> Result<(u32, usize), Refusal> {
    if i >= origin.len() || origin[i] != b'/' {
        return Err(Refusal::UnexpectedPath);
    }
    origin_number(origin, i + 1)
}

#[allow(clippy::large_enum_variant)] // The signer does not allocate.
pub enum OpenApproval<'a> {
    Confirm(RegisteredSession<'a>),
    /// Only this raw, unapproved descriptor can be taken to the full approval pages.
    WrongCode(&'a [u8]),
}

pub struct RegisteredSession<'a> {
    wallet: SharedWallet<'a>,
    name: &'a [u8],
}

pub struct RegisteredPage<'a> {
    pub name: &'a [u8],
    pub required: u8,
    pub signers: usize,
    /// The first `signers` entries are the fingerprints in descriptor order.
    pub fingerprints: [[u8; 4]; MAX_SIGNERS],
}

pub enum RegisteredAnswer<'a> {
    Reading(RegisteredSession<'a>),
    Approved(SharedWallet<'a>),
    Cancelled,
}

impl<'a> RegisteredSession<'a> {
    /// Check the saved code, then bind the descriptor to this master before showing it.
    #[inline(never)]
    pub fn open<C: Curve>(
        curve: &C,
        master: &'a Master,
        file: &'a [u8],
    ) -> Result<OpenApproval<'a>, Refusal> {
        let saved = read_approval(file)?;
        let text = saved.descriptor;
        if !valid_code(
            curve,
            master,
            saved.name,
            &text[..text.len() - 9],
            &saved.code,
        )? {
            return Ok(OpenApproval::WrongCode(text));
        }
        let checked = WalletSession::new(curve, master, text)?;
        Ok(OpenApproval::Confirm(Self {
            wallet: checked.wallet,
            name: saved.name,
        }))
    }

    pub fn page(&self) -> RegisteredPage<'a> {
        let (required, signers) = self.wallet.threshold();
        let [a, b, c, d, e] = &self.wallet.descriptor.signers;
        let fingerprints = [
            a.fingerprint,
            b.fingerprint,
            c.fingerprint,
            d.fingerprint,
            e.fingerprint,
        ];
        RegisteredPage {
            name: self.name,
            required,
            signers,
            fingerprints,
        }
    }

    /// Approval requires a yes on the single saved-wallet page.
    pub fn press(self, key: Key) -> RegisteredAnswer<'a> {
        match key {
            Key::Approve => RegisteredAnswer::Approved(self.wallet),
            Key::Cancel => RegisteredAnswer::Cancelled,
            _ => RegisteredAnswer::Reading(self),
        }
    }
}
