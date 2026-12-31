use super::Display;

impl Display {
    /// Paints a part of a row.
    pub fn row(&mut self, y: u16, from: u16, to: u16, color: impl Fn(usize) -> u16) -> Option<()> {
        self.window(from, y, to - from, 1)?;
        self.transfer(
            true,
            16,
            (from..to).map(|x| u32::from(color(usize::from(x)))),
        )
    }
}
