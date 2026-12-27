use crate::letter;
use oxivault_signer_screen::{Event, Press};
use std::path::Path;

#[derive(Clone, Debug)]
pub enum Step {
    Do(Event),
    Scan(Vec<u8>),
    /// From now on the scanner answers no more, or again.
    Mute(bool),
    /// Gives a name to the frame that is on the display.
    Shot(String),
}

/// One step or several in each line:
///
/// ```text
/// type TEXT                          every character of TEXT as a key
/// enter|delete|cancel [N]            a key, once or N times
/// up|down|left|right [N]
/// tick [N]                           time goes by
/// scan FILE                          every line of FILE is the text of a QR code
/// garbled                            the scanner sends something that is not a whole text
/// mute|unmute                        the scanner answers no more, or again
/// shot NAME                          saves the picture under this name as well
/// # a remark
/// ```
pub fn events(script: &str, folder: &Path) -> Result<Vec<Step>, String> {
    let mut steps = vec![];
    for (number, line) in script.lines().enumerate() {
        let wrong = |what: &str| format!("line {}: {what}", number + 1);
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        let event = match word {
            "" | "#" => continue,
            "type" => {
                for character in rest.chars() {
                    let key = letter(character).ok_or_else(|| wrong("only printable ASCII"))?;
                    steps.push(Step::Do(key));
                }
                continue;
            }
            "scan" => {
                let texts = std::fs::read(folder.join(rest)).map_err(|e| wrong(&e.to_string()))?;
                let texts = texts.split(|b| *b == b'\n').filter(|t| !t.is_empty());
                steps.extend(texts.map(|t| Step::Scan(t.to_vec())));
                continue;
            }
            "shot" => {
                steps.push(Step::Shot(rest.into()));
                continue;
            }
            "mute" | "unmute" => {
                steps.push(Step::Mute(word == "mute"));
                continue;
            }
            "garbled" => Event::Unreadable,
            "enter" => Event::Key(Press::Enter),
            "delete" => Event::Key(Press::Delete),
            "cancel" => Event::Key(Press::Cancel),
            "up" => Event::Key(Press::Up),
            "down" => Event::Key(Press::Down),
            "left" => Event::Key(Press::Left),
            "right" => Event::Key(Press::Right),
            "tick" => Event::Tick,
            _ => return Err(wrong("unknown word")),
        };
        let times = match rest {
            "" => 1,
            times => times.parse().map_err(|_| wrong("this is not a number"))?,
        };
        steps.extend(std::iter::repeat_n(Step::Do(event), times));
    }
    Ok(steps)
}
