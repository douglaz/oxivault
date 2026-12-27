#![forbid(unsafe_code)]

use oxivault_signer_simulator::{events, png, read, Simulator};
use std::path::Path;
use std::process::ExitCode;

const HELP: &str = "\
For test coins only. Never give it the words of a wallet with real money.

  oxivault-signer-simulator CARD
      opens a window, with the folder CARD as the card
  oxivault-signer-simulator CARD SCRIPT FRAMES
      runs the steps in the file SCRIPT without a window, and saves every picture in the new
      folder FRAMES

In the window the keyboard is the one of the device: Escape cancels, Backspace deletes. F2 holds the
QR codes in the file scan.txt of CARD before the scanner, one text in each line.";

fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    let arguments: Vec<&Path> = arguments.iter().map(Path::new).collect();
    let done = match arguments[..] {
        [card] if card.is_dir() => Simulator::window(card),
        [card, script, frames] if card.is_dir() => play(card, script, frames),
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

fn play(card: &Path, script: &Path, frames: &Path) -> Result<(), String> {
    let text = std::fs::read_to_string(script).map_err(|e| format!("The script: {e}"))?;
    let simulator = Simulator::script(card, events(&text, card)?);
    let failed = |e: std::io::Error| format!("The pictures: {e}");
    std::fs::create_dir(frames).map_err(failed)?;
    for (i, frame) in simulator.frames.iter().enumerate() {
        std::fs::write(frames.join(format!("{i:04}.png")), png(frame)).map_err(failed)?;
        // What can be read on the picture, for whoever has no eyes for it.
        if let Some(seen) = read(frame) {
            println!(
                "{i:04} {} | {} | {}",
                seen.title,
                seen.rows.join(" / "),
                seen.keys
            );
        }
    }
    for (name, frame) in &simulator.shots {
        std::fs::write(frames.join(format!("{name}.png")), png(frame)).map_err(failed)?;
    }
    Ok(())
}
