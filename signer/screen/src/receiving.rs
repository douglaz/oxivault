//! A receiving address, with the same four-letter groups and path rows as a payment.

use crate::{decimal, Line};
use oxivault_signer_core::{path_text, KeyPath, Text, COLUMNS, ROWS, TITLE_COLUMNS};

pub const LAST_INDEX: u32 = (1 << 31) - 1;

pub struct AddressPage {
    pub path: KeyPath,
    pub address: Text,
    pub shared: bool,
}

impl AddressPage {
    pub fn title(&self) -> Line<TITLE_COLUMNS> {
        Line::of(&[b"Address ", decimal(self.path.index).as_bytes()]).unwrap_or_default()
    }

    pub fn rows(&self) -> [Line<COLUMNS>; ROWS] {
        let mut rows = self.groups(16);
        let single = path_text(self.path);
        let multi = Line::<40>::of(&[
            b"m/48h/1h/",
            decimal(self.path.account).as_bytes(),
            b"h/2h/0/",
            decimal(self.path.index).as_bytes(),
        ])
        .unwrap_or_default();
        let path = if self.shared {
            multi.as_bytes()
        } else {
            single.as_bytes()
        };
        for (row, piece) in rows[4..].iter_mut().zip(path.chunks(20)) {
            *row = Line::of(&[piece]).unwrap_or_default();
        }
        rows
    }

    /// With a narrower column beside the code, three groups fit instead of four.
    pub fn groups(&self, per_row: usize) -> [Line<COLUMNS>; ROWS] {
        let mut rows = [Line::new(); ROWS];
        for (row, piece) in rows.iter_mut().zip(self.address.as_bytes().chunks(per_row)) {
            for (i, group) in piece.chunks(4).enumerate() {
                if i > 0 {
                    row.push(b' ');
                }
                for &letter in group {
                    row.push(letter);
                }
            }
        }
        rows
    }
}

pub enum AddressKey {
    Previous,
    Next,
    Index,
    Code,
    Close,
}

#[derive(Clone, Copy)]
pub enum NumberFor {
    WatchAccount,
    ReceiveAccount,
    SharedAccount,
    Address,
}

impl NumberFor {
    pub fn title(self) -> &'static [u8] {
        match self {
            Self::WatchAccount => b"Account for watching",
            Self::ReceiveAccount => b"Receiving account",
            Self::SharedAccount => b"Shared wallet account",
            Self::Address => b"Address number",
        }
    }

    pub fn label(self) -> &'static [u8] {
        match self {
            Self::Address => b"Number of the address",
            _ => b"Number of the account",
        }
    }
}
