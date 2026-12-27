//! Amounts in satoshis.

use crate::Refusal;

/// The most satoshis that can ever exist: 21,000,000 BTC.
pub const MAX_MONEY: u64 = 2_100_000_000_000_000;

/// Adds two amounts. `total` is at most [`MAX_MONEY`], and so is the result.
pub(crate) fn add(total: u64, amount: u64) -> Result<u64, Refusal> {
    if amount > MAX_MONEY || total + amount > MAX_MONEY {
        return Err(Refusal::AmountTooLarge);
    }
    Ok(total + amount)
}
