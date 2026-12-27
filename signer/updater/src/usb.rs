//! The updater's second road, in the trial image only: a computer sends the image and the PIN, and says
//! what the user agrees to. The core decides here too, so the computer cannot leave a step out.
//!
//! Each report starts with a letter, and the answer with the same letter. Then comes 0 and what is
//! asked for, or 1 and a text that says what is wrong, or 2 and the boot program's error.
//!
//! | Letter | The computer sends | The answer |
//! | --- | --- | --- |
//! | `H` | | 1 for the updater or 0 for the normal part, then the attempts left, then 1 if there is no PIN |
//! | `O` | the size of the file, 4 bytes, lowest first | |
//! | `D` | how many bytes, at most 62, and the bytes | none |
//! | `E` | | 1 if the image is official, 1 if it forbids older ones, version, date |
//! | `A` | that the user wants this image | the attempts left |
//! | `F` | that the user wants to use one of the last attempts | |
//! | `P` | both parts of the PIN, each as its length and 6 bytes | 1 if it is right, the attempts left |
//! | `I` | that the user wants it installed now | only if the boot program refuses |

use crate::flow::{attempt, read_back, End};
use crate::machine::Machine;
use crate::pages;
use oxivault_signer_core::{Problem, Updater, Verifier, PIECE_WORDS};
use oxivault_signer_files::BLOCK;

pub const REPORT: usize = 64;
pub type Report = [u8; REPORT];

pub struct Session {
    updater: Updater,
    /// What was wrong with a piece of the file. The answer to `E` says it.
    problem: Option<Problem>,
}

impl Session {
    /// Whoever starts this must not go back to the pages: they do not know what is in the memory now.
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Session {
            updater: Updater::new(),
            problem: None,
        }
    }

    /// Does what the computer asks for, and gives the answer.
    pub fn answer<M: Machine, V: Verifier>(
        &mut self,
        machine: &mut M,
        verifier: &V,
        report: &Report,
    ) -> Option<Report> {
        let mut answer = [0; REPORT];
        answer[0] = report[0];
        let (_, room) = answer.split_at_mut(2);
        let result = match report[0] {
            b'D' => {
                let result = self.piece(machine, &report[1..]);
                self.problem = self.problem.or(result.err());
                return None;
            }
            b'H' => hello(machine, room),
            b'O' => self.open(&report[1..]),
            b'E' => self.check(machine, verifier, room),
            b'A' => self.agree(machine, room),
            b'F' => self.updater.use_one().map_err(End::from),
            b'P' => self.pin(machine, &report[1..], room),
            b'I' => self.install(machine),
            _ => Err(Problem::OutOfTurn.into()),
        };
        match result {
            Ok(()) => {}
            Err(End::Boot(number)) => {
                answer[1] = 2;
                answer[2..6].copy_from_slice(&number.to_le_bytes());
            }
            Err(end) => {
                answer[1] = 1;
                let problem = match end {
                    End::File(problem) => problem,
                    _ => Problem::OutOfTurn,
                };
                let text = pages::problem(problem).bytes();
                for (to, from) in answer[2..].iter_mut().zip(text) {
                    *to = from;
                }
            }
        }
        Some(answer)
    }

    fn open(&mut self, bytes: &[u8]) -> Result<(), End> {
        self.problem = None;
        let size = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        Ok(self.updater.open(size)?)
    }

    fn piece<M: Machine>(&mut self, machine: &mut M, bytes: &[u8]) -> Result<(), Problem> {
        let (length, bytes) = (bytes[0] as usize, &bytes[1..]);
        let piece = bytes.get(..length).ok_or(Problem::OutOfTurn)?;
        let mut words = [0; PIECE_WORDS];
        let stores = self.updater.take(piece, &mut words)?;
        machine.store(stores.start, &words[..stores.count]);
        Ok(())
    }

    fn check<M: Machine, V: Verifier>(
        &mut self,
        machine: &mut M,
        verifier: &V,
        room: &mut [u8],
    ) -> Result<(), End> {
        if let Some(problem) = self.problem.take() {
            self.updater.cancel();
            return Err(problem.into());
        }
        self.updater.close()?;
        for done in (0..self.updater.stored()).step_by(BLOCK) {
            read_back(&mut self.updater, machine, done)?;
        }
        let image = self.updater.check(verifier)?;
        room[0] = image.official() as u8;
        room[1] = image.forbids_older as u8;
        room[2..10].copy_from_slice(&image.version);
        room[10..18].copy_from_slice(&image.date);
        Ok(())
    }

    fn agree<M: Machine>(&mut self, machine: &mut M, room: &mut [u8]) -> Result<(), End> {
        let pin = machine.pin().map_err(End::Boot)?;
        self.updater.agree(pin.left)?;
        room[0] = pin.left as u8;
        Ok(())
    }

    fn pin<M: Machine>(
        &mut self,
        machine: &mut M,
        bytes: &[u8],
        room: &mut [u8],
    ) -> Result<(), End> {
        let part = |at: usize| {
            let length = bytes[at] as usize;
            bytes[at + 1..at + 7].get(..length).ok_or(Problem::NoPin)
        };
        let login = self.updater.typed(part(0)?, part(7)?)?;
        room[0] = attempt(&mut self.updater, machine, &login)? as u8;
        room[1] = self.updater.left() as u8;
        Ok(())
    }

    fn install<M: Machine>(&mut self, machine: &mut M) -> Result<(), End> {
        let install = self.updater.confirm()?;
        Err(End::Boot(machine.install(install.start, install.length)))
    }
}

fn hello<M: Machine>(machine: &mut M, room: &mut [u8]) -> Result<(), End> {
    let pin = machine.pin().map_err(End::Boot)?;
    room[..3].copy_from_slice(&[1, pin.left as u8, pin.blank as u8]);
    Ok(())
}
