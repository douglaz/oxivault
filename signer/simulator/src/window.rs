use crate::{letter, pixels};
use minifb::{InputCallback, Key, Scale, Window, WindowOptions};
use oxivault_signer_screen::{Color, Event, Frame, Off, Press, HEIGHT, WIDTH};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;
use std::time::{Duration, Instant};

pub struct Display {
    window: Window,
    buffer: Vec<u32>,
    waiting: Queue,
}

pub enum Input {
    Event(Event),
    /// The user holds QR codes before the scanner.
    Scan,
}

type Queue = Rc<RefCell<VecDeque<Input>>>;

/// Takes every key when it goes down, in the order of the user. Asking which keys are down would miss
/// one that goes up again before the next question.
struct Keys(Queue);

impl InputCallback for Keys {
    fn add_char(&mut self, code: u32) {
        let event = char::from_u32(code).and_then(letter);
        self.0.borrow_mut().extend(event.map(Input::Event));
    }

    fn set_key_state(&mut self, key: Key, down: bool) {
        let press = match key {
            _ if !down => return,
            Key::Enter | Key::NumPadEnter => Press::Enter,
            Key::Backspace => Press::Delete,
            Key::Escape => Press::Cancel,
            Key::Up => Press::Up,
            Key::Down => Press::Down,
            Key::Left => Press::Left,
            Key::Right => Press::Right,
            Key::F2 => return self.0.borrow_mut().push_back(Input::Scan),
            _ => return,
        };
        let event = Input::Event(Event::Key(press));
        self.0.borrow_mut().push_back(event);
    }
}

impl Display {
    pub fn open() -> Result<Self, String> {
        let options = WindowOptions {
            scale: Scale::X2,
            ..WindowOptions::default()
        };
        let title = "Oxivault signer - for test coins only";
        let window = Window::new(title, WIDTH, HEIGHT, options);
        let mut window = window.map_err(|e| format!("There is no window: {e}"))?;
        window.set_target_fps(60);
        let waiting = Queue::default();
        window.set_input_callback(Box::new(Keys(waiting.clone())));
        Ok(Display {
            window,
            buffer: vec![0; WIDTH * HEIGHT],
            waiting,
        })
    }

    pub fn show(&mut self, frame: &Frame) {
        let color = |pixel: u8| {
            let [r, g, b] = Color::ALL[pixel as usize].rgb();
            u32::from_be_bytes([0, r, g, b])
        };
        self.buffer = pixels(frame.bytes()).into_iter().map(color).collect();
    }

    pub fn wait(&mut self) -> Result<Input, Off> {
        let began = Instant::now();
        loop {
            if let Some(input) = self.waiting.borrow_mut().pop_front() {
                return Ok(input);
            }
            if began.elapsed() > Duration::from_millis(250) {
                return Ok(Input::Event(Event::Tick));
            }
            let updated = self.window.update_with_buffer(&self.buffer, WIDTH, HEIGHT);
            if updated.is_err() || !self.window.is_open() {
                return Err(Off);
            }
        }
    }
}
