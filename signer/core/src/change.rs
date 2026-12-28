//! How far change may go.
//!
//! A wallet looks for its coins in the accounts that it uses, and a little behind the last index that
//! it has seen. Change outside of that belongs to the seed, and could still be lost from sight. It is
//! shown to the user like any other payment to ourselves.

use crate::derive::KeyPath;

/// Change may be at most this far behind the highest index among the inputs.
const GAP: u64 = 100;

/// The accounts of the inputs.
#[derive(Clone, Copy)]
enum Accounts {
    Unknown,
    One(u32, bool),
    Several,
}

/// Which paths may be change. It follows from the paths of the inputs.
#[derive(Clone, Copy)]
pub(crate) struct ChangeLimit {
    accounts: Accounts,
    highest_index: u32,
}

impl ChangeLimit {
    /// The limit before any input is known: nothing may be change.
    pub(crate) fn new() -> Self {
        ChangeLimit {
            accounts: Accounts::Unknown,
            highest_index: 0,
        }
    }

    /// The limit with one more input, which spends from the key at `path`.
    pub(crate) fn with_input(self, path: KeyPath) -> Self {
        let accounts = match self.accounts {
            Accounts::Unknown => Accounts::One(path.account, path.taproot),
            Accounts::One(account, taproot) if same_account(path, account, taproot) => {
                Accounts::One(account, taproot)
            }
            _ => Accounts::Several,
        };
        let highest_index = if path.index > self.highest_index {
            path.index
        } else {
            self.highest_index
        };
        ChangeLimit {
            accounts,
            highest_index,
        }
    }

    /// Whether an output to our own key at `path` is change.
    pub(crate) fn allows(self, path: KeyPath) -> bool {
        match self.accounts {
            Accounts::One(account, taproot) => {
                path.change
                    && same_account(path, account, taproot)
                    && path.index < 100_000
                    && path.index as u64 <= self.highest_index as u64 + GAP
            }
            _ => false,
        }
    }
}

fn same_account(path: KeyPath, account: u32, taproot: bool) -> bool {
    path.account == account && path.taproot == taproot
}
