//! A device on the desktop: a folder takes the place of the card, and either a window or a script takes
//! the place of the display and the keys.
#![forbid(unsafe_code)]

mod oled;
mod picture;
mod reader;
mod script;
mod window;

pub use oled::read_oled;
pub use picture::{cube_png, oled_png, pixels, png, sheet};
pub use reader::{read, Seen, CODE_PART, QR_CODE};
pub use script::{events, Step};

use oxivault_signer_buttons::Cube;
use oxivault_signer_core::{Joiner, Signature, WalletKey, MAX_INPUTS, MAX_OUTPUTS};
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_screen::{
    oled as mk4_display, run, run_mk4, run_with_keys, Color, Device, End, Event, FileError, Files,
    Frame, Memory, Name, Off, Painter, Panel, Press, Screen, Unpacker, LARGEST, WALLET_FILE,
};
use std::collections::VecDeque;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use window::Display;

/// What the core and the curve libraries may use of the stack, in KB.
const STACK: usize = 128;

/// The device whose display and keys are shown.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Board {
    Q,
    Mk4,
    /// The arrow keys are Previous and Next.
    Cube,
}

pub struct Simulator {
    board: Board,
    card: PathBuf,
    /// What is still to come from the script or the scanner.
    steps: VecDeque<Step>,
    display: Option<Display>,
    /// Another program looks and presses. See [`Simulator::piped`].
    piped: bool,
    scanned: Vec<u8>,
    /// The scanner does not answer.
    mute: bool,
    /// The names of the files that were listed last.
    listed: Vec<String>,
    /// Why the signer ended.
    pub end: Option<End>,
    /// Every frame of a script, as [`Frame::bytes`] has it.
    pub frames: Vec<Vec<u8>>,
    /// The frames that the script gives a name.
    pub shots: Vec<(String, Vec<u8>)>,
    /// How many frames there were when each step of the script was taken.
    pub waited: Vec<usize>,
}

impl Simulator {
    /// Runs a script without a window, until its last step.
    pub fn script(card: &Path, steps: Vec<Step>) -> Self {
        Self::script_for(Board::Q, card, steps)
    }

    pub fn script_for(board: Board, card: &Path, steps: Vec<Step>) -> Self {
        let mut simulator = Self::new(board, card);
        simulator.steps = steps.into();
        simulator.run();
        simulator
    }

    /// Opens a window, and runs until it is closed.
    pub fn window(card: &Path) -> Result<(), String> {
        Self::window_for(Board::Q, card)
    }

    pub fn window_for(board: Board, card: &Path) -> Result<(), String> {
        let mut simulator = Self::new(board, card);
        simulator.display = Some(Display::open(board)?);
        simulator.run();
        Ok(())
    }

    /// Another program looks and presses: it gets every frame on which the signer waits, as
    /// [`Frame::bytes`] has it, and answers with a line of a script.
    pub fn piped(board: Board, card: &Path) {
        let mut simulator = Self::new(board, card);
        simulator.piped = true;
        simulator.run();
    }

    fn new(board: Board, card: &Path) -> Self {
        Simulator {
            board,
            card: card.into(),
            steps: VecDeque::new(),
            display: None,
            piped: false,
            scanned: vec![],
            mute: false,
            listed: vec![],
            end: None,
            frames: vec![],
            shots: vec![],
            waited: vec![],
        }
    }

    /// The next step from the other program.
    fn ask(&mut self) -> Result<(), Off> {
        let frame = self.frames.pop().unwrap_or_default();
        self.frames.clear();
        let mut out = std::io::stdout();
        let sent = out.write_all(&frame).and_then(|()| out.flush());
        self.frames.push(frame);
        let mut line = String::new();
        match (sent, std::io::stdin().read_line(&mut line)) {
            (Ok(()), Ok(1..)) => self
                .steps
                .extend(events(&line, &self.card).map_err(|_| Off)?),
            _ => return Err(Off),
        }
        Ok(())
    }

    fn run(&mut self) {
        let memory = Memory {
            file: &mut [0; LARGEST],
            wallet_file: &mut [0; WALLET_FILE],
            joiner: &mut Box::new(Joiner::new()),
            painter: &mut Painter::new(),
            files: &mut Files::new(),
            unpacker: &mut Unpacker::new(),
            keys: &mut [WalletKey::EMPTY; MAX_INPUTS + MAX_OUTPUTS],
            signatures: &mut [Signature::EMPTY; MAX_INPUTS],
            stack: STACK,
        };
        let frame = &mut Frame::new();
        self.end = Some(match self.board {
            Board::Q => run_with_keys(&Secp256k1, self, frame, memory),
            Board::Mk4 => run_mk4(&Secp256k1, self, frame, memory),
            Board::Cube => run(&Secp256k1, &mut Cube::new(self, frame), memory),
        });
    }

    /// The Cube has two buttons where a keyboard has four arrows.
    fn felt(&self, event: Event) -> Event {
        match event {
            Event::Key(Press::Left) if self.board == Board::Cube => Event::Key(Press::Up),
            Event::Key(Press::Right) if self.board == Board::Cube => Event::Key(Press::Down),
            _ => event,
        }
    }

    /// The QR codes that a user would hold before the scanner: one text in each line of this file.
    fn scan(&mut self) {
        if let Ok(texts) = fs::read(self.card.join("scan.txt")) {
            let texts = texts.split(|b| *b == b'\n').filter(|t| !t.is_empty());
            self.steps.extend(texts.map(|t| Step::Scan(t.to_vec())));
        }
    }
}

impl Panel for Simulator {
    fn show(&mut self, frame: &Frame) {
        match &mut self.display {
            Some(display) => display.show(frame),
            None => self.frames.push(frame.bytes().to_vec()),
        }
    }

    fn show_screen(&mut self, frame: &mut Frame, screen: &Screen<'_>) {
        match self.board {
            Board::Q | Board::Cube => {
                screen.draw(frame);
            }
            Board::Mk4 => mk4_display::draw(screen, |bank, columns| {
                for (x, &column) in columns.iter().enumerate() {
                    for y in 0..8 {
                        let color = if column & (1 << y) == 0 {
                            Color::Black
                        } else {
                            Color::White
                        };
                        frame.set(x, bank * 8 + y, color);
                    }
                }
            }),
        }
        self.show(frame);
    }

    fn menu_key(&self, key: Press) -> Press {
        if self.board == Board::Mk4 {
            mk4_display::direction(key)
        } else {
            key
        }
    }

    fn wait(&mut self) -> Result<Event, Off> {
        loop {
            let step = self.steps.pop_front();
            self.waited.push(self.frames.len());
            match step {
                Some(Step::Do(event)) => return Ok(self.felt(event)),
                Some(Step::Scan(text)) => {
                    self.scanned = text;
                    return Ok(Event::Scanned);
                }
                Some(Step::Mute(mute)) => self.mute = mute,
                Some(Step::Shot(name)) => {
                    let frame = self.frames.last().cloned().unwrap_or_default();
                    self.shots.push((name, frame));
                }
                None if self.piped => self.ask()?,
                None => match &mut self.display {
                    None => return Err(Off),
                    Some(display) => match display.wait()? {
                        window::Input::Event(event) => return Ok(self.felt(event)),
                        window::Input::Scan if self.board != Board::Mk4 => self.scan(),
                        window::Input::Scan => {}
                    },
                },
            }
        }
    }
}

impl Device for Simulator {
    fn scan(&mut self) -> bool {
        !self.mute
    }

    fn stop_scanning(&mut self) {}

    fn scanned(&self) -> &[u8] {
        &self.scanned
    }

    fn forget_scan(&mut self) {
        self.scanned.fill(0);
        std::hint::black_box(&mut self.scanned);
        self.scanned.clear();
    }

    fn list(&mut self, files: &mut Files) -> Result<(), FileError> {
        let entries = fs::read_dir(&self.card).map_err(|_| FileError::Missing)?;
        let names = entries.filter_map(|entry| entry.ok()?.file_name().into_string().ok());
        // A card has an order of its own, but a folder does not.
        self.listed = names.collect();
        self.listed.sort();
        files.clear();
        for (place, name) in self.listed.iter().enumerate() {
            if let Some(name) = files.name(name.chars()) {
                let place = place as u32;
                files.add(oxivault_signer_screen::File { name, place });
            }
        }
        Ok(())
    }

    fn read(
        &mut self,
        file: &oxivault_signer_screen::File,
        memory: &mut [u8],
    ) -> Result<usize, FileError> {
        let path = self.card.join(&self.listed[file.place as usize]);
        let mut file = File::open(path).map_err(|_| FileError::Changed)?;
        let mut length = 0;
        while length < memory.len() {
            match file.read(&mut memory[length..]) {
                Ok(0) => return Ok(length),
                Ok(more) => length += more,
                Err(_) => return Err(FileError::Broken),
            }
        }
        match file.read(&mut [0]) {
            Ok(0) => Ok(length),
            Ok(_) => Err(FileError::TooLarge),
            Err(_) => Err(FileError::Broken),
        }
    }

    fn save(&mut self, name: &Name, bytes: &[u8]) -> Result<(), FileError> {
        let name: String = name.as_bytes().iter().map(|b| *b as char).collect();
        let path = self.card.join(name);
        let created = OpenOptions::new().write(true).create_new(true).open(&path);
        let mut file = created.map_err(|error| match error.kind() {
            ErrorKind::AlreadyExists => FileError::Exists,
            ErrorKind::PermissionDenied | ErrorKind::ReadOnlyFilesystem => FileError::Locked,
            ErrorKind::NotFound => FileError::Missing,
            _ => FileError::Broken,
        })?;
        let written = file.write_all(bytes).and_then(|()| file.sync_all());
        written.map_err(|error| {
            // If this fails too, there is nothing left to do.
            let _ = fs::remove_file(&path);
            match error.kind() {
                ErrorKind::StorageFull => FileError::Full,
                _ => FileError::NotWritten,
            }
        })
    }
}

/// The keys that a script and the window name.
pub(crate) fn letter(character: char) -> Option<Event> {
    let byte = u8::try_from(character).ok()?;
    matches!(byte, b' '..=b'~').then_some(Event::Key(Press::Letter(byte)))
}
