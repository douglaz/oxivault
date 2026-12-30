//! The way through the updater. The core decides what may come next, and this asks and shows.

use crate::card::firmware;
use crate::machine::Machine;
use crate::pages::{self, Page};
use oxivault_signer_core::{
    Image, Login, Model, Problem, Step, Updater, Verifier, PIECE_WORDS, START,
};
use oxivault_signer_files::{CardError, File, Volume, BLOCK};
use oxivault_signer_screen::{decimal, wipe_stack, Frame, Off, Press, Secret, Ui};

/// Why the updater is here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// Cancel was held while the device started.
    Held,
    /// The normal part was asked for it.
    Asked,
    /// The normal part was started last time, and stopped by a mistake.
    Unfinished,
}

/// Where to go from here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Way {
    /// To the normal part.
    On,
    Off,
}

/// Why something ended early.
pub(crate) enum End {
    Off,
    /// The user wants to go back.
    Back,
    Card(CardError),
    /// The card has no firmware.
    NoFile,
    File(Problem),
    /// The number that the boot program gave.
    Boot(i32),
}

impl From<Off> for End {
    fn from(_: Off) -> Self {
        End::Off
    }
}
impl From<CardError> for End {
    fn from(error: CardError) -> Self {
        End::Card(error)
    }
}
impl From<Problem> for End {
    fn from(problem: Problem) -> Self {
        End::File(problem)
    }
}

/// `own` is the date in the header of the running image. The updater never refuses to go on for good:
/// after every problem the user is back at the card, and can leave from there.
#[inline(never)]
pub fn run<M: Machine, V: Verifier>(
    machine: &mut M,
    frame: &mut Frame,
    verifier: &V,
    model: Model,
    own: &[u8; 8],
    reason: Reason,
) -> Way {
    let mut app = App {
        ui: Ui {
            device: machine,
            frame,
        },
        updater: Updater::new(),
        verifier,
        model,
        own,
    };
    let mut result = app.welcome(reason);
    loop {
        result = match result {
            Ok(()) => app.round(),
            Err(End::Back) => return Way::On,
            Err(End::Off) => return Way::Off,
            Err(End::Card(error)) => app.stopped(b"The card", pages::card(error, model)),
            Err(End::NoFile) => app.stopped(b"The card", pages::NO_FILE),
            Err(End::File(problem)) => {
                app.stopped(b"Not installed", pages::problem(problem, model))
            }
            Err(End::Boot(number)) => app.refused(number),
        };
    }
}

struct App<'a, M, V> {
    ui: Ui<'a, M>,
    updater: Updater,
    verifier: &'a V,
    model: Model,
    own: &'a [u8; 8],
}

impl<M: Machine, V: Verifier> App<'_, M, V> {
    fn welcome(&mut self, reason: Reason) -> Result<(), End> {
        let text = match reason {
            Reason::Held => "Here you install another firmware from a card.",
            Reason::Asked => return Ok(()),
            Reason::Unfinished => {
                "The firmware stopped by a mistake. Here you can install another one from a card."
            }
        };
        let mut page = Page::new(b"Updater").text(0, text);
        page.warns = reason == Reason::Unfinished;
        page.left = b"Cancel: leave";
        self.ask(&page)
    }

    /// Shows a page. Enter goes on, and Cancel goes back.
    fn ask(&mut self, page: &Page) -> Result<(), End> {
        self.ui.show(&page.screen());
        loop {
            match self.ui.key()? {
                Press::Enter => return Ok(()),
                Press::Cancel => return Err(End::Back),
                _ => {}
            }
        }
    }

    /// Something went wrong. From here it is one key to try again, and one to leave.
    fn stopped(&mut self, title: &[u8], text: &str) -> Result<(), End> {
        self.updater.cancel();
        self.ui.device.forget();
        let mut page = Page::new(title).text(0, text).warning();
        page.left = b"Cancel: leave";
        page.right = b"Enter: again";
        self.ask(&page)
    }

    fn refused(&mut self, number: i32) -> Result<(), End> {
        self.updater.cancel();
        self.ui.device.forget();
        let mut page =
            Page::new(b"Not installed").text(0, "The boot program refuses. Nothing was changed.");
        let digits = decimal(number.unsigned_abs());
        let sign: &[u8] = if number < 0 { b"-" } else { b"" };
        let label: &[u8] = match self.model {
            Model::Q => b"Its error: ",
            Model::Mk4 => b"Error ",
        };
        page.rows[4] = pages::line(&[label, sign, digits.as_bytes()]);
        page.warns = true;
        page.left = b"Cancel: leave";
        page.right = b"Enter: again";
        self.ask(&page)
    }

    /// From the card to the installation. If the user stops on the way, it is back to the card.
    fn round(&mut self) -> Result<(), End> {
        self.ui.device.card()?;
        let volume = Volume::open(self.ui.device)?;
        let file = self.choose(&volume)?;
        match self.install(&volume, &file) {
            Err(End::Back) => {
                self.updater.cancel();
                self.ui.device.forget();
                Ok(())
            }
            other => other,
        }
    }

    fn choose(&mut self, volume: &Volume) -> Result<File, End> {
        let mut i = 0;
        loop {
            let (count, found) = firmware(volume, self.ui.device, i)?;
            let (name, file) = found.ok_or(End::NoFile)?;
            let page = pages::file(&name, &file, i, count, self.model);
            self.ui.show(&page.screen());
            match self.ui.menu_key()? {
                Press::Up => i = i.saturating_sub(1),
                Press::Down if i + 1 < count => i += 1,
                Press::Enter => return Ok(file),
                Press::Cancel => return Err(End::Back),
                _ => {}
            }
        }
    }

    fn install(&mut self, volume: &Volume, file: &File) -> Result<(), End> {
        self.store(volume, file)?;
        self.read_back()?;
        let image = self.updater.check(self.model, self.verifier)?;
        self.ask(&pages::image(&image, self.own))?;
        if image.forbids_older {
            self.ask(
                &Page::new(b"No way back")
                    .text(0, pages::FORBIDS_OLDER)
                    .warning(),
            )?;
        }
        self.pin()?;
        self.ask(&pages::last_question(&image))?;
        self.start(&image)
    }

    /// From the file into the outer memory.
    fn store(&mut self, volume: &Volume, file: &File) -> Result<(), End> {
        self.updater.open(file.size)?;
        let mut reader = volume.read(file);
        let mut block = [0; BLOCK];
        let mut words = [0; PIECE_WORDS];
        let mut left = file.size;
        let mut progress = Progress::new(b"Reading", file.size);
        while left > 0 {
            progress.show(&mut self.ui, file.size - left);
            if !reader.next(volume, self.ui.device, &mut block)? {
                return Err(Problem::Incomplete.into());
            }
            let length = left.min(BLOCK as u32);
            let stores = self.updater.take(&block[..length as usize], &mut words)?;
            self.ui.device.store(stores.start, &words[..stores.count]);
            left -= length;
        }
        self.updater.close()?;
        Ok(())
    }

    fn read_back(&mut self) -> Result<(), End> {
        let length = self.updater.stored();
        let mut progress = Progress::new(b"Checking", length);
        let ui = &mut self.ui;
        for done in (0..length).step_by(BLOCK) {
            progress.show(ui, done);
            read_back(&mut self.updater, ui.device, done)?;
        }
        Ok(())
    }

    /// Attempts at the PIN until one is right.
    fn pin(&mut self) -> Result<(), End> {
        let mut pin = self.ui.device.pin().map_err(End::Boot)?;
        if pin.blank {
            let set = self.first_pin();
            wipe_stack(24);
            set?;
            pin = self.ui.device.pin().map_err(End::Boot)?;
        }
        self.updater.agree(pin.left)?;
        loop {
            if self.updater.step() == Step::Few {
                self.ask(&pages::few(self.updater.left()))?;
                self.updater.use_one()?;
            }
            let right = self.entered_pin();
            wipe_stack(24);
            if right? {
                return Ok(());
            }
            let left = self.updater.left();
            let number = decimal(left);
            let mut page = Page::new(b"Wrong PIN").warning();
            page.rows[1] = pages::attempts(number.as_bytes(), left);
            page.right = b"Enter: again";
            self.ask(&page)?;
        }
    }

    #[inline(never)]
    fn entered_pin(&mut self) -> Result<bool, End> {
        let left = Some(self.updater.left());
        let first = self.digits(b"PIN, first part", left)?;
        let second = self.digits(b"PIN, second part", left)?;
        self.wait(b"PIN", "The boot program tries the PIN.");
        attempt(
            &mut self.updater,
            self.ui.device,
            first.typed(),
            second.typed(),
        )
    }

    /// Sets the PIN of a device that has none. After that, the user has to type it once more to log in.
    #[inline(never)]
    fn first_pin(&mut self) -> Result<(), End> {
        let mut page = Page::new(b"No PIN yet").text(0, pages::NO_PIN);
        page.left = b"Cancel: no";
        page.right = b"Enter: set one";
        self.ask(&page)?;
        loop {
            let first = self.digits(b"New PIN, first part", None)?;
            let second = self.digits(b"New PIN, second part", None)?;
            let first_again = self.digits(b"Again, first part", None)?;
            let second_again = self.digits(b"Again, second part", None)?;
            if first.typed() == first_again.typed() && second.typed() == second_again.typed() {
                let mut pin = Secret([0; 32]);
                let length = joined(&first, &second, &mut pin.0);
                self.wait(b"PIN", "The boot program sets the PIN.");
                return self.ui.device.set_first(&pin.0, length).map_err(End::Boot);
            }
            self.ask(
                &Page::new(b"Not the same PIN")
                    .text(0, pages::OTHER_PIN)
                    .warning(),
            )?;
        }
    }

    /// One part of a PIN. Enter does nothing before there are enough digits.
    fn digits(&mut self, title: &[u8], left: Option<u32>) -> Result<Digits, End> {
        let mut digits = Digits {
            bytes: Secret([0; Digits::MOST]),
            count: 0,
        };
        loop {
            self.ui
                .show(&pages::pin(title, digits.count, left).screen());
            match self.ui.key()? {
                Press::Letter(digit @ b'0'..=b'9') if digits.count < Digits::MOST => {
                    digits.bytes.0[digits.count] = digit;
                    digits.count += 1;
                }
                Press::Delete if digits.count > 0 => {
                    digits.count -= 1;
                    digits.bytes.0[digits.count] = 0;
                }
                Press::Enter if digits.count >= Digits::FEWEST => return Ok(digits),
                Press::Cancel => return Err(End::Back),
                _ => {}
            }
        }
    }

    fn start(&mut self, image: &Image) -> Result<(), End> {
        let install = self.updater.confirm()?;
        let mut page = Page::new(b"Installing").text(1, pages::INSTALLING);
        page.rows[0] = pages::version(image);
        page.left = b"";
        page.right = b"Do not switch off";
        self.ui.show(&page.screen());
        Err(End::Boot(
            self.ui.device.install(install.start, install.length),
        ))
    }

    fn wait(&mut self, title: &[u8], text: &str) {
        let mut page = Page::new(title).text(0, text);
        page.left = b"";
        page.right = b"";
        self.ui.show(&page.screen());
    }
}

/// Gives the updater the block that the memory holds at this place of the image.
pub(crate) fn read_back<M: Machine>(
    updater: &mut Updater,
    machine: &mut M,
    done: u32,
) -> Result<(), Problem> {
    let mut words = [0; PIECE_WORDS];
    let mut bytes = [0; BLOCK];
    // The length is that of an image, so its last piece is a whole one, or `check` refuses it.
    let count = (updater.stored() - done).min(BLOCK as u32) as usize;
    machine.load(START + done, &mut words[..count.div_ceil(4)]);
    for (to, word) in bytes.as_chunks_mut().0.iter_mut().zip(words) {
        *to = word.to_le_bytes();
    }
    updater.read_back(&bytes[..count])
}

/// Has the boot program try a PIN, and tells the updater.
#[inline(never)]
pub(crate) fn attempt<M: Machine>(
    updater: &mut Updater,
    machine: &mut M,
    first: &[u8],
    second: &[u8],
) -> Result<bool, End> {
    let Login { pin, length } = updater.typed(first, second)?;
    let pin = Secret(pin);
    let right = machine.login(&pin.0, length).map_err(End::Boot)?;
    let left = if right {
        updater.left()
    } else {
        machine.pin().map_err(End::Boot)?.left
    };
    updater.answered(right, left)?;
    Ok(right)
}

/// Both parts of a PIN as the boot program wants them.
fn joined(first: &Digits, second: &Digits, pin: &mut [u8; 32]) -> usize {
    let mut length = 0;
    for &byte in [first.typed(), b"-", second.typed()].into_iter().flatten() {
        pin[length] = byte;
        length += 1;
    }
    length
}

/// What the user has typed of a PIN. The rest are zeros.
struct Digits {
    bytes: Secret<[u8; Self::MOST]>,
    count: usize,
}

impl Digits {
    const FEWEST: usize = 2;
    const MOST: usize = 6;

    fn typed(&self) -> &[u8] {
        &self.bytes.0[..self.count]
    }
}

/// Shows how far something is, every tenth of the way.
struct Progress {
    what: &'static [u8],
    all: u32,
    next: u32,
}

impl Progress {
    fn new(what: &'static [u8], all: u32) -> Self {
        Progress { what, all, next: 0 }
    }

    fn show<M: Machine>(&mut self, ui: &mut Ui<'_, M>, done: u32) {
        if done >= self.next {
            ui.show(&pages::progress(self.what, done, self.all).screen());
            self.next = done + self.all / 10;
        }
    }
}
