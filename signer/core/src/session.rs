//! Which page the user sees, and what a key does.
//!
//! A session has no input or output of its own. Whoever has the display shows [`Session::page`], waits
//! for a key and gives it to [`Session::press`]. A signing request comes out only on the last page, and
//! the only way there is through all pages before it.

use crate::pages::Page;
use crate::review::{Decision, Review, SigningRequest};
use crate::Refusal;

/// What the user can do.
#[derive(Clone, Copy)]
pub enum Key {
    Next,
    Back,
    Approve,
    Cancel,
}

/// What follows from a key.
pub enum Answer<'a> {
    /// The session goes on. It shows [`Session::page`].
    Reading(Session<'a>),
    /// The user has seen every page, and approved.
    Approved(SigningRequest<'a>),
    /// The user does not want to sign.
    Cancelled,
}

/// A review and the user who reads it.
pub struct Session<'a> {
    review: Review<'a>,
    /// The page that the user sees, counted from 0.
    position: usize,
    count: usize,
}

impl<'a> Session<'a> {
    /// Puts a file before the user, from its first page on.
    pub fn new(review: Review<'a>) -> Result<Self, Refusal> {
        let count = review.page_count()?;
        Ok(Session {
            review,
            position: 0,
            count,
        })
    }

    /// Puts another file before the user, from its first page on. What the user has seen of the old one
    /// does not count.
    pub fn load(self, review: Review<'a>) -> Result<Self, Refusal> {
        Session::new(review)
    }

    /// The position of the page that the user sees, counted from 0.
    pub fn position(&self) -> usize {
        self.position
    }

    /// How many pages there are.
    pub fn page_count(&self) -> usize {
        self.count
    }

    /// The page that the user sees.
    pub fn page(&self) -> Result<Page, Refusal> {
        self.review.page(self.position)
    }

    /// What a key does. Approving does nothing before the last page.
    pub fn press(self, key: Key) -> Answer<'a> {
        match key {
            Key::Next if self.position + 1 < self.count => Answer::Reading(Session {
                position: self.position + 1,
                ..self
            }),
            Key::Back if self.position > 0 => Answer::Reading(Session {
                position: self.position - 1,
                ..self
            }),
            Key::Approve if self.position + 1 == self.count => {
                match self.review.decide(Decision::Approve) {
                    Ok(request) => Answer::Approved(request),
                    Err(_) => Answer::Cancelled,
                }
            }
            Key::Cancel => Answer::Cancelled,
            _ => Answer::Reading(self),
        }
    }
}
