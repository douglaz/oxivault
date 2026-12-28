//! The review as pages of text. A display shows one page at a time.
//!
//! The review has several topics: each output, the totals, the warnings, the locks and the question at the end. A
//! topic has a title and rows. Its rows fill as many pages as they need, and each page has the title.

use crate::address::Text;
use crate::derive::KeyPath;
use crate::review::{shown, Destination, Facts, Review, Shown};
use crate::texts::{
    amount_text, hex_piece, path_text, piece, piece_count, push_all, push_number, spaced,
};
use crate::Refusal;

/// Rows on a page, without the title.
pub const ROWS: usize = 6;
/// No row has more characters than this.
pub const COLUMNS: usize = 21;
/// No title has more characters than this.
pub const TITLE_COLUMNS: usize = 26;

/// How much of an address is in one row, how much of a path, and how many bytes of data.
const ADDRESS_ROW: usize = 16;
const PATH_ROW: usize = 20;
const DATA_ROW: usize = 8;

/// A title and what is below it. Rows that are not used are empty, and they are the last ones.
pub struct Page {
    pub title: Text,
    pub rows: [Text; ROWS],
}

/// A part of the review.
#[derive(Clone, Copy)]
pub(crate) enum Topic<'a> {
    /// Output `number` of `count`, counted from 1.
    Output {
        number: usize,
        count: usize,
        shown: Shown<'a>,
    },
    Totals {
        others: u64,
        ourselves: u64,
        fee: u64,
    },
    /// Warnings.
    HighFee {
        fee: u64,
        payments: u64,
    },
    OwnAddress,
    NoPayment,
    Height(u32),
    Delay(u32),
    Question,
    /// A topic that this file does not need. It has no rows, and so no page.
    Nothing,
}

/// The topics behind the outputs.
const LAST_TOPICS: usize = 7;

impl Review<'_> {
    /// How many pages the user has to see. A [`Session`](crate::Session) shows them.
    pub(crate) fn page_count(&self) -> Result<usize, Refusal> {
        page_count(self.facts())
    }

    /// The page at position `n`, counted from 0.
    pub(crate) fn page(&self, n: usize) -> Result<Page, Refusal> {
        page(self.facts(), n)
    }
}

fn page_count(facts: Facts<'_>) -> Result<usize, Refusal> {
    let mut count = 0;
    for i in 0..facts.file.transaction().output_count() + LAST_TOPICS {
        count += piece_count(row_count(topic(facts, i)?), ROWS);
    }
    Ok(count)
}

fn page(facts: Facts<'_>, n: usize) -> Result<Page, Refusal> {
    let mut before = 0;
    for i in 0..facts.file.transaction().output_count() + LAST_TOPICS {
        let topic = topic(facts, i)?;
        let count = piece_count(row_count(topic), ROWS);
        if n - before < count {
            return Ok(page_of(topic, n - before));
        }
        before += count;
    }
    Err(Refusal::OutOfRange)
}

/// The page at position `n` among those of one topic.
fn page_of(topic: Topic<'_>, n: usize) -> Page {
    let first = n * ROWS;
    Page {
        title: title(topic),
        rows: [
            row(topic, first),
            row(topic, first + 1),
            row(topic, first + 2),
            row(topic, first + 3),
            row(topic, first + 4),
            row(topic, first + 5),
        ],
    }
}

/// The topic at position `i`.
fn topic(facts: Facts<'_>, i: usize) -> Result<Topic<'_>, Refusal> {
    let count = facts.file.transaction().output_count();
    if i < count {
        return Ok(Topic::Output {
            number: i + 1,
            count,
            shown: shown(facts.file, facts.wallet, facts.limit, i)?,
        });
    }
    match i - count {
        0 => Ok(Topic::Totals {
            others: facts.to_others,
            ourselves: facts.to_ourselves,
            fee: facts.fee,
        }),
        1 => {
            let payments = payments(facts)?;
            if facts.fee * 20 > payments {
                Ok(Topic::HighFee {
                    fee: facts.fee,
                    payments,
                })
            } else {
                Ok(Topic::Nothing)
            }
        }
        2 if has(facts, Kind::OwnAddress)? => Ok(Topic::OwnAddress),
        3 if !has(facts, Kind::Payment)? => Ok(Topic::NoPayment),
        4 if facts.lock_height != 0 => Ok(Topic::Height(facts.lock_height)),
        5 if facts.delay != 0 => Ok(Topic::Delay(facts.delay)),
        6 => Ok(Topic::Question),
        _ => Ok(Topic::Nothing),
    }
}

/// Even a zero-valued payment to another address rules out the fallback.
fn payments(facts: Facts<'_>) -> Result<u64, Refusal> {
    let mut paid = 0;
    let mut found = false;
    for i in 0..facts.file.transaction().output_count() {
        let output = shown(facts.file, facts.wallet, facts.limit, i)?;
        if let Destination::Address(_) = output.destination {
            paid += output.amount;
            found = true;
        }
    }
    Ok(if found { paid } else { facts.to_ourselves })
}

/// What a warning looks for among the outputs.
#[derive(Clone, Copy)]
enum Kind {
    OwnAddress,
    Payment,
}

/// Whether there is an output of this kind.
fn has(facts: Facts<'_>, kind: Kind) -> Result<bool, Refusal> {
    for i in 0..facts.file.transaction().output_count() {
        let output = shown(facts.file, facts.wallet, facts.limit, i)?;
        if is(output.destination, kind) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn is(destination: Destination<'_>, kind: Kind) -> bool {
    match kind {
        Kind::OwnAddress => matches!(destination, Destination::OwnAddress(_, _)),
        Kind::Payment => matches!(destination, Destination::Address(_)),
    }
}

fn title(topic: Topic<'_>) -> Text {
    let mut text = Text::new();
    match topic {
        Topic::Output {
            number,
            count,
            shown,
        } => {
            push_all(&mut text, b"Output ");
            push_number(&mut text, number as u64);
            push_all(&mut text, b" of ");
            push_number(&mut text, count as u64);
            match shown.destination {
                Destination::Change(_) => push_all(&mut text, b": change"),
                Destination::OwnAddress(_, _) => push_all(&mut text, b": yourself"),
                Destination::Address(_) => push_all(&mut text, b": payment"),
                Destination::Data(_) => push_all(&mut text, b": data"),
            }
        }
        Topic::Totals { .. } => push_all(&mut text, b"Totals"),
        Topic::HighFee { .. } => push_all(&mut text, b"Warning: high fee"),
        Topic::OwnAddress => push_all(&mut text, b"Warning: not change"),
        Topic::NoPayment => push_all(&mut text, b"Warning: no payment"),
        Topic::Height(_) => push_all(&mut text, b"Block height"),
        Topic::Delay(_) => push_all(&mut text, b"Age of the coins"),
        Topic::Question => push_all(&mut text, b"Sign this transaction?"),
        Topic::Nothing => {}
    }
    text
}

fn row_count(topic: Topic<'_>) -> usize {
    match topic {
        Topic::Output { shown, .. } => match shown.destination {
            Destination::Change(path) => 2 + path_rows(path),
            Destination::OwnAddress(path, to) => 1 + address_rows(to) + path_rows(path),
            Destination::Address(to) => 1 + address_rows(to),
            Destination::Data(data) => 2 + piece_count(data.len(), DATA_ROW),
        },
        Topic::Totals { .. } | Topic::HighFee { .. } | Topic::Height(_) | Topic::Delay(_) => 6,
        Topic::OwnAddress => 4,
        Topic::NoPayment | Topic::Question => 2,
        Topic::Nothing => 0,
    }
}

fn address_rows(to: Text) -> usize {
    piece_count(to.as_bytes().len(), ADDRESS_ROW)
}

fn path_rows(path: KeyPath) -> usize {
    piece_count(path_text(path).as_bytes().len(), PATH_ROW)
}

/// The row at position `i`. It is empty behind the last one.
fn row(topic: Topic<'_>, i: usize) -> Text {
    if i >= row_count(topic) {
        return Text::new();
    }
    match topic {
        Topic::Output { shown, .. } => output_row(shown, i),
        Topic::Totals {
            others,
            ourselves,
            fee,
        } => match i {
            0 => fixed(b"To others"),
            1 => amount_text(others),
            2 => fixed(b"To you besides change"),
            3 => amount_text(ourselves),
            4 => fixed(b"Fee"),
            _ => amount_text(fee),
        },
        Topic::HighFee { fee, payments } => match i {
            0 => fixed(b"The fee is above 5 %"),
            1 => fixed(b"of what is paid."),
            2 => fixed(b"Fee"),
            3 => amount_text(fee),
            4 => fixed(b"Paid"),
            _ => amount_text(payments),
        },
        Topic::OwnAddress => match i {
            0 => fixed(b"An output pays one of"),
            1 => fixed(b"your own addresses,"),
            2 => fixed(b"but it is not where"),
            _ => fixed(b"change should go."),
        },
        Topic::NoPayment => match i {
            0 => fixed(b"No output pays"),
            _ => fixed(b"anybody else."),
        },
        Topic::Height(height) => match i {
            0 => fixed(b"The network accepts"),
            1 => fixed(b"this payment only"),
            2 => fixed(b"after block"),
            3 => {
                let mut text = Text::new();
                push_number(&mut text, height as u64);
                text
            }
            4 => fixed(b"If it has not arrived"),
            _ => fixed(b"do not pay again."),
        },
        Topic::Delay(blocks) => match i {
            0 => fixed(b"This payment may wait"),
            1 => fixed(b"until one coin has"),
            2 => {
                let mut text = Text::new();
                push_number(&mut text, blocks as u64);
                text
            }
            3 => fixed(b"confirmations."),
            4 => fixed(b"If it has not arrived"),
            _ => fixed(b"do not pay again."),
        },
        Topic::Question => match i {
            0 => fixed(b"You have now seen all"),
            _ => fixed(b"there is to see."),
        },
        Topic::Nothing => Text::new(),
    }
}

fn output_row(shown: Shown<'_>, i: usize) -> Text {
    if i == 0 {
        return amount_text(shown.amount);
    }
    match shown.destination {
        Destination::Change(path) => {
            if i == 1 {
                fixed(b"comes back to you at")
            } else {
                path_row(path, i - 2)
            }
        }
        Destination::OwnAddress(path, to) => {
            let rows = address_rows(to);
            if i - 1 < rows {
                address_row(to, i - 1)
            } else {
                path_row(path, i - 1 - rows)
            }
        }
        Destination::Address(to) => address_row(to, i - 1),
        Destination::Data(data) => {
            if i == 1 {
                fixed(b"is lost, with data")
            } else {
                spaced(hex_piece(data, i - 2).as_bytes())
            }
        }
    }
}

fn address_row(to: Text, n: usize) -> Text {
    spaced(piece(to.as_bytes(), ADDRESS_ROW, n).as_bytes())
}

fn path_row(path: KeyPath, n: usize) -> Text {
    piece(path_text(path).as_bytes(), PATH_ROW, n)
}

fn fixed(letters: &[u8]) -> Text {
    let mut text = Text::new();
    push_all(&mut text, letters);
    text
}
