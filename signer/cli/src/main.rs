//! A signer for the desktop. See `HELP`.
#![forbid(unsafe_code)]

use oxivault_signer_core::{
    receiving_address, words_from_dice, Answer, DiceLength, Key, Master, Psbt, Refusal, Review,
    Session, Signature, SigningRequest, WalletKey, MAX_INPUTS, MAX_OUTPUTS,
};
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_screen::{
    copy_packed, descriptor_for, dice_refusal, reason, wipe_stack, Secret, Words,
};
use rustix::process::{setrlimit, Resource, Rlimit};
use rustix::termios::{
    isatty, tcgetattr, tcsetattr, LocalModes, OptionalActions, SpecialCodeIndex, Termios,
};
use signal_hook::consts::{SIGHUP, SIGINT, SIGQUIT, SIGTERM};
use signal_hook::{iterator::Signals, low_level::emulate_default_handler};
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::AsFd;
use std::process::ExitCode;

const HELP: &str = "\
For test coins only. Never give it the words of a wallet with real money.

  oxivault-signer sign IN.psbt OUT.psbt   review a file, and sign it after a yes
  oxivault-signer descriptor [--taproot] [ACCOUNT]   print a watch-only descriptor
  oxivault-signer address [--taproot] ACCOUNT INDEX  print a receiving address
  oxivault-signer dice 12|24              compare disposable throws from one line of standard input

Standard input has the seed words in the first line and the passphrase, which may be empty, in the
second. To sign, the lines behind them go through the review, one page at a time: an empty line goes
on, b goes back, the word yes signs on the last page, and everything else cancels.
The dice command takes only digits 1 through 6, in throw order, without spaces.";

/// 24 words of 8 letters fit, and so does a passphrase of a few sentences.
const LINE: usize = 1024;

/// The core needs less than 24 KB of the stack, and the curve libraries about as much again.
const STACK: usize = 128;

/// What a signature adds to the file: at most 1 + 34 bytes for its name and 1 + 73 for its value.
const SIGNATURE_FIELD: usize = 109;

fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    let arguments: Option<Vec<_>> = arguments.iter().map(|a| a.to_str()).collect();
    let done = match arguments.as_deref() {
        Some(["sign", from, to]) => sign(from, to),
        Some(["dice", "12"]) => dice(DiceLength::Twelve),
        Some(["dice", "24"]) => dice(DiceLength::TwentyFour),
        Some(["descriptor"]) => export(false, "0"),
        Some(["descriptor", "--taproot"]) => export(true, "0"),
        Some(["descriptor", "--taproot", account]) => export(true, account),
        Some(["descriptor", account]) => export(false, account),
        Some(["address", "--taproot", account, index]) => receive(true, account, index),
        Some(["address", account, index]) => receive(false, account, index),
        // The arguments are not repeated. They could be words that belong elsewhere.
        _ => Err(HELP.into()),
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

fn why(refusal: Refusal) -> String {
    reason(refusal).into()
}

fn dice(length: DiceLength) -> Result<(), String> {
    let result = dice_on_stdin(length);
    wipe_stack(STACK);
    result
}

#[inline(never)]
fn dice_on_stdin(length: DiceLength) -> Result<(), String> {
    eprintln!("Throwaway comparisons only. Never enter the throws of a wallet in use.");
    let mut input = Input::open()?;
    let throws = {
        let _hidden = input
            .terminal
            .then(|| Hidden::new(&input.file))
            .transpose()?;
        input.ask("Throws: ");
        let line = input.line()?.unwrap_or(Line::EMPTY);
        input.ask("\n");
        line
    };
    if !input.terminal && input.line()?.is_some() {
        return Err("Enter the throws on just one line.".into());
    }
    let mut packed = Secret([0; 24]);
    words_from_dice(throws.text(), length, &mut packed.0).map_err(dice_refusal)?;
    let mut words = Secret(Words::new());
    copy_packed(&packed.0, &mut words.0);
    let text =
        std::str::from_utf8(words.0.as_bytes().trim_ascii_end()).map_err(|e| e.to_string())?;
    writeln!(io::stdout().lock(), "{text}").map_err(|e| e.to_string())
}

fn export(taproot: bool, account: &str) -> Result<(), String> {
    let account = account.parse().map_err(|_| HELP)?;
    let mut input = Input::open()?;
    let master = wallet(&mut input);
    wipe_stack(STACK);
    let text = descriptor_for(&Secp256k1, &master?.0, taproot, account);
    wipe_stack(STACK);
    let text = text.map_err(why)?;
    println!("{}", string(text.as_bytes()));
    Ok(())
}

fn receive(taproot: bool, account: &str, index: &str) -> Result<(), String> {
    let account = account.parse().map_err(|_| HELP)?;
    let index = index.parse().map_err(|_| HELP)?;
    let mut input = Input::open()?;
    let master = wallet(&mut input);
    wipe_stack(STACK);
    let text = receiving_address(&Secp256k1, &master?.0, taproot, account, index);
    wipe_stack(STACK);
    let text = text.map_err(|refusal| match refusal {
        Refusal::UnexpectedPath => "Account and address numbers must be below 2147483648.".into(),
        _ => why(refusal),
    })?;
    println!("{}", string(text.as_bytes()));
    Ok(())
}

fn sign(from: &str, to: &str) -> Result<(), String> {
    let file = std::fs::read(from).map_err(|e| format!("The file cannot be read: {e}"))?;
    let mut input = Input::open()?;
    let master = wallet(&mut input);
    wipe_stack(STACK);
    let master = master?;

    let mut keys = [WalletKey::EMPTY; MAX_INPUTS + MAX_OUTPUTS];
    let review =
        Psbt::parse(&file).and_then(|psbt| Review::new(&Secp256k1, &master.0, psbt, &mut keys));
    wipe_stack(STACK);
    let review = review.map_err(why)?;
    let request = read_through(&mut input, Session::new(review).map_err(why)?)?;
    let mut space = [Signature::EMPTY; MAX_INPUTS];
    let mut out = vec![0; file.len() + SIGNATURE_FIELD * request.input_count()];
    let signed = request.sign(&Secp256k1, &mut space, &mut out);
    wipe_stack(STACK);
    let signed = &out[..signed.map_err(why)?];

    write_new(to, signed).map_err(|e| format!("The signed file cannot be written: {e}"))?;
    eprintln!("Signed.");
    Ok(())
}

/// Shows one page after the other, until the user approves on the last one.
fn read_through<'a>(
    input: &mut Input,
    mut session: Session<'a>,
) -> Result<SigningRequest<'a>, String> {
    loop {
        let (number, count) = (session.position() + 1, session.page_count());
        let page = session.page().map_err(why)?;
        println!(
            "\nPage {number} of {count}: {}",
            string(page.title.as_bytes())
        );
        for row in page.rows.iter().filter(|row| !row.as_bytes().is_empty()) {
            println!("  {}", string(row.as_bytes()));
        }
        io::stdout().flush().map_err(|e| e.to_string())?;

        input.ask(if number == count {
            "Sign this? Type yes, or b to go back: "
        } else {
            "Enter for the next page, b to go back, c to cancel: "
        });
        let key = match input.line()? {
            // The input has ended, and nobody will answer.
            None => Key::Cancel,
            Some(line) => match line.text() {
                b"" => Key::Next,
                b"b" => Key::Back,
                b"yes" => Key::Approve,
                _ => Key::Cancel,
            },
        };
        session = match session.press(key) {
            Answer::Reading(session) => session,
            Answer::Approved(request) => return Ok(request),
            Answer::Cancelled => return Err(why(Refusal::Rejected)),
        };
    }
}

fn string(ascii: &[u8]) -> String {
    ascii.iter().map(|b| *b as char).collect()
}

/// An existing file stays as it is. A new one that cannot be written to its end is removed.
fn write_new(name: &str, bytes: &[u8]) -> io::Result<()> {
    let mut file = OpenOptions::new().write(true).create_new(true).open(name)?;
    let written = file.write_all(bytes).and_then(|()| file.sync_all());
    if written.is_err() {
        // If this fails too, the first error says more.
        let _ = std::fs::remove_file(name);
    }
    written
}

/// The wallet comes back as a pointer. A value would leave copies in the caller's frame, which
/// [`wipe_stack`] does not reach.
#[inline(never)]
fn wallet(input: &mut Input) -> Result<Box<Secret<Master>>, String> {
    let (words, passphrase) = input.words()?;
    let master = Master::from_words(&Secp256k1, words.text(), passphrase.text());
    Ok(Box::new(Secret(master.map_err(why)?)))
}

/// Standard input without the buffer of the standard library, which would keep the words.
struct Input {
    file: File,
    terminal: bool,
}

/// One line, without its end.
struct Line {
    bytes: Secret<[u8; LINE]>,
    length: usize,
}

impl Line {
    const EMPTY: Line = Line {
        bytes: Secret([0; LINE]),
        length: 0,
    };

    fn text(&self) -> &[u8] {
        &self.bytes.0[..self.length]
    }
}

impl Input {
    fn open() -> Result<Self, String> {
        // No file with the memory of this program, whatever happens.
        let none = Rlimit {
            current: Some(0),
            maximum: Some(0),
        };
        setrlimit(Resource::Core, none).map_err(|e| e.to_string())?;
        let stdin = io::stdin().as_fd().try_clone_to_owned();
        let file = File::from(stdin.map_err(|e| e.to_string())?);
        let terminal = isatty(&file);
        if terminal {
            restore_when_stopped(&file)?;
        }
        eprintln!("For test coins only. Never give this the words of a wallet with real money.");
        Ok(Input { file, terminal })
    }

    fn ask(&self, question: &str) {
        if self.terminal {
            eprint!("{question}");
        }
    }

    /// The words and the passphrase. A terminal does not show them.
    fn words(&mut self) -> Result<(Line, Line), String> {
        let _hidden = self.terminal.then(|| Hidden::new(&self.file)).transpose()?;
        self.ask("Seed words: ");
        let words = self.line()?.unwrap_or(Line::EMPTY);
        self.ask("\nPassphrase, or nothing: ");
        let passphrase = self.line()?.unwrap_or(Line::EMPTY);
        self.ask("\n");
        Ok((words, passphrase))
    }

    /// Nothing if the input has ended.
    fn line(&mut self) -> Result<Option<Line>, String> {
        let mut line = Line::EMPTY;
        let mut byte = Secret([0]);
        loop {
            if self.file.read(&mut byte.0).map_err(|e| e.to_string())? == 0 {
                return Ok((line.length > 0).then_some(line));
            }
            if byte.0 == *b"\n" {
                return Ok(Some(line));
            }
            let Some(place) = line.bytes.0.get_mut(line.length) else {
                return Err("A line of the input is too long.".into());
            };
            *place = byte.0[0];
            line.length += 1;
        }
    }
}

/// If a signal ends the program while the words are typed, the terminal must show again what is typed.
fn restore_when_stopped(terminal: &File) -> Result<(), String> {
    let terminal = terminal.try_clone().map_err(|e| e.to_string())?;
    let before = tcgetattr(&terminal).map_err(|e| e.to_string())?;
    let mut signals =
        Signals::new([SIGHUP, SIGINT, SIGQUIT, SIGTERM]).map_err(|e| e.to_string())?;
    std::thread::spawn(move || {
        for signal in signals.forever() {
            let _ = tcsetattr(&terminal, OptionalActions::Now, &before);
            // This ends the program.
            let _ = emulate_default_handler(signal);
        }
    });
    Ok(())
}

/// While this exists, the terminal does not show what is typed.
struct Hidden {
    terminal: File,
    before: Termios,
}

impl Hidden {
    fn new(terminal: &File) -> Result<Self, String> {
        let terminal = terminal.try_clone().map_err(|e| e.to_string())?;
        let before = tcgetattr(&terminal).map_err(|e| e.to_string())?;
        let mut silent = before.clone();
        silent.local_modes.remove(LocalModes::ECHO);
        // Without the key that stops the program for a while and gives the terminal to the shell.
        silent.special_codes[SpecialCodeIndex::VSUSP] = 0;
        tcsetattr(&terminal, OptionalActions::Now, &silent).map_err(|e| e.to_string())?;
        Ok(Hidden { terminal, before })
    }
}

impl Drop for Hidden {
    fn drop(&mut self) {
        // If this fails, there is nothing left to do.
        let _ = tcsetattr(&self.terminal, OptionalActions::Now, &self.before);
    }
}
