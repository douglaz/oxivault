//! QR codes as large as the display allows.

use crate::face::{Input, Touch};
use crate::paint::*;
use crate::Glass;
use oxivault_signer_core::{Refusal, Splitter};
use oxivault_signer_screen::{decimal, Code, Device, Line, Off, Painter, Size, SIZES};

/// The white square is as wide as the display.
const TOP: usize = 56;
/// Quarters of a second for each code. Phones follow two codes a second well.
const TICKS: u32 = 2;

const fn pixels(size: Size) -> usize {
    WIDTH / size.width()
}
const _: () = assert!(pixels(SIZES[0]) == 6 && pixels(SIZES[1]) == 4);

/// Every place is painted once, so that a camera never sees a page without a code.
fn draw<G: Glass>(glass: &mut G, code: &Code<'_>) {
    let (squares, pixels) = (code.size.squares(), pixels(code.size));
    let edge = (WIDTH - squares * pixels) / 2;
    let end = edge + squares * pixels;
    for (x, y, width, height) in [
        (0, 0, WIDTH, edge),
        (0, edge, edge, squares * pixels),
        (end, edge, WIDTH - end, squares * pixels),
        (0, end, WIDTH, WIDTH - end),
    ] {
        glass.fill(Area::new(x, TOP + y, width, height), WHITE);
    }
    for y in 0..squares {
        let mut x = 0;
        while x < squares {
            let (start, dark) = (x, code.dark(x, y));
            while x < squares && code.dark(x, y) == dark {
                x += 1;
            }
            let (left, top) = (edge + start * pixels, TOP + edge + y * pixels);
            let area = Area::new(left, top, (x - start) * pixels, pixels);
            glass.fill(area, if dark { BLACK } else { WHITE });
        }
    }
}

impl<G: Glass + Device> Touch<'_, G> {
    pub(crate) fn series(
        &mut self,
        painter: &mut Painter,
        codes: &Splitter<'_>,
        size: Size,
    ) -> Result<Result<(), Refusal>, Off> {
        const ROW: usize = LAST - HIGH - GAP;
        let total = codes.total();
        let (mut index, mut moves) = (0, total > 1);
        self.page(b"Signed", false);
        loop {
            match painter.part(codes, index, size) {
                Ok(code) => draw(self.glass, &code),
                Err(refusal) => return Ok(Err(refusal)),
            }
            let (number, count) = (decimal(index as u32 + 1), decimal(total as u32));
            let part: [&[u8]; 4] = [b"Part ", number.as_bytes(), b" of ", count.as_bytes()];
            let part = Line::<21>::of(&part).unwrap_or_default();
            self.glass
                .fill(Area::new(0, TOP + WIDTH, WIDTH, ROW - TOP - WIDTH), BLACK);
            BIG.write(self.glass, EDGE, 548, part.as_bytes(), WHITE);
            let mut ticks = 0;
            index = loop {
                let mut buttons = Buttons::new();
                let done = buttons.add(Area::beside(0, 1, LAST, HIGH), b"Done", Look::Main);
                if total > 1 {
                    let label: &[u8] = if moves { b"Hold" } else { b"Move" };
                    buttons.add(Area::beside(0, 3, ROW, HIGH), b"Back", Look::Plain);
                    buttons.add(Area::beside(1, 3, ROW, HIGH), label, Look::Plain);
                    buttons.add(Area::beside(2, 3, ROW, HIGH), b"Next", Look::Plain);
                }
                if ticks == 0 {
                    self.draw(&buttons);
                }
                match self.input(&buttons)? {
                    Input::Button(i) if i == done => return Ok(Ok(())),
                    // Whoever looks for one code wants to stay there.
                    Input::Button(1) => {
                        moves = false;
                        break (index + total - 1) % total;
                    }
                    Input::Button(2) => {
                        moves = !moves;
                        ticks = 0;
                    }
                    Input::Button(_) => {
                        moves = false;
                        break (index + 1) % total;
                    }
                    Input::Tick if moves => {
                        ticks += 1;
                        if ticks >= TICKS {
                            break (index + 1) % total;
                        }
                    }
                    _ => {}
                }
            };
        }
    }

    pub(crate) fn text(
        &mut self,
        painter: &mut Painter,
        text: &[u8],
    ) -> Result<Result<(), Refusal>, Off> {
        self.page(b"Account", false);
        match painter.text(text) {
            Ok(code) => draw(self.glass, &code),
            Err(refusal) => return Ok(Err(refusal)),
        }
        let mut buttons = Buttons::new();
        buttons.add(Area::beside(0, 1, LAST, HIGH), b"Done", Look::Main);
        buttons.draw(self.glass);
        self.pick(&buttons).map(|_| Ok(()))
    }
}
