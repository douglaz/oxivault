#![forbid(unsafe_code)]

use oxivault_signer_core::Model;
use oxivault_signer_screen::WIDTH;
use oxivault_signer_simulator::{events, oled_png, png, read, read_oled, Simulator};
use std::path::Path;
use std::process::ExitCode;

const HELP: &str = "\
For test coins only. Never give it the words of a wallet with real money.

  oxivault-signer-simulator [--mk4] CARD
      opens a window, with the folder CARD as the card
  oxivault-signer-simulator [--mk4] CARD SCRIPT FRAMES
      runs the steps in the file SCRIPT without a window, and saves every picture in the new
      folder FRAMES

In the window the keyboard is the one of the device: Escape cancels, Backspace deletes. F2 holds the
QR codes in the file scan.txt of CARD before the Q scanner, one text in each line.
With --mk4 use the number keys, Enter for OK and Escape for X.";

fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    let arguments: Vec<&Path> = arguments.iter().map(Path::new).collect();
    let (model, arguments) = match arguments.split_first() {
        Some((option, rest)) if *option == Path::new("--mk4") => (Model::Mk4, rest),
        _ => (Model::Q, arguments.as_slice()),
    };
    let done = match arguments {
        [card] if card.is_dir() => Simulator::window_for(model, card),
        [card, script, frames] if card.is_dir() => play(model, card, script, frames),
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

fn play(model: Model, card: &Path, script: &Path, frames: &Path) -> Result<(), String> {
    let text = std::fs::read_to_string(script).map_err(|e| format!("The script: {e}"))?;
    let simulator = Simulator::script_for(model, card, events(&text, card)?);
    let picture = if matches!(model, Model::Mk4) {
        oled_png
    } else {
        png
    };
    let failed = |e: std::io::Error| format!("The pictures: {e}");
    std::fs::create_dir(frames).map_err(failed)?;
    for (i, frame) in simulator.frames.iter().enumerate() {
        std::fs::write(frames.join(format!("{i:04}.png")), picture(frame)).map_err(failed)?;
        // What can be read on the picture, for whoever has no eyes for it.
        let seen = match model {
            Model::Q => read(frame),
            Model::Mk4 => read_oled(|x, y| {
                let pixel = WIDTH * y + x;
                frame[pixel / 4] >> (6 - 2 * (pixel % 4)) & 3 != 0
            }),
        };
        if let Some(seen) = seen {
            println!(
                "{i:04} {} | {} | {}",
                seen.title,
                seen.rows.join(" / "),
                seen.keys
            );
        }
    }
    for (name, frame) in &simulator.shots {
        std::fs::write(frames.join(format!("{name}.png")), picture(frame)).map_err(failed)?;
    }
    Ok(())
}
