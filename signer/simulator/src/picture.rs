use oxivault_signer_screen::{oled, Color, HEIGHT, WIDTH};

/// The colours of a frame, one number for each pixel.
pub fn pixels(frame: &[u8]) -> Vec<u8> {
    let four = |byte: &u8| [6, 4, 2, 0].map(|shift| byte >> shift & 3);
    frame.iter().flat_map(four).collect()
}

/// A picture of one frame.
pub fn png(frame: &[u8]) -> Vec<u8> {
    encode(WIDTH, HEIGHT, frame)
}

/// Crops the emulated OLED's pixels out of a frame.
pub fn oled_png(frame: &[u8]) -> Vec<u8> {
    let packed: Vec<_> = frame
        .as_chunks::<{ WIDTH / 4 }>()
        .0
        .iter()
        .take(oled::HEIGHT)
        .flat_map(|row| &row[..oled::WIDTH / 4])
        .copied()
        .collect();
    encode(oled::WIDTH, oled::HEIGHT, &packed)
}

/// Many frames in one picture, from left to right and from top to bottom, with a gap between them.
pub fn sheet(frames: &[Vec<u8>], columns: usize) -> Vec<u8> {
    const GAP: usize = 8;
    let (across, down) = (WIDTH + GAP, HEIGHT + GAP);
    let width = columns * across + GAP;
    let height = frames.len().div_ceil(columns) * down + GAP;
    // Both are multiples of four, so every frame begins with a whole byte.
    let mut packed = vec![0xff; width * height / 4];
    for (i, frame) in frames.iter().enumerate() {
        let (left, top) = (GAP + i % columns * across, GAP + i / columns * down);
        for (y, row) in frame.chunks(WIDTH / 4).enumerate() {
            let start = ((top + y) * width + left) / 4;
            packed[start..start + row.len()].copy_from_slice(row);
        }
    }
    encode(width, height, &packed)
}

/// Two bits for each pixel, as a frame has them.
fn encode(width: usize, height: usize, packed: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    let mut encoder = png::Encoder::new(&mut out, width as u32, height as u32);
    encoder.set_color(png::ColorType::Indexed);
    encoder.set_depth(png::BitDepth::Two);
    encoder.set_palette(Color::ALL.map(Color::rgb).concat());
    encoder.set_compression(png::Compression::High);
    let mut writer = encoder.write_header().expect("memory takes everything");
    writer
        .write_image_data(packed)
        .expect("memory takes everything");
    writer.finish().expect("memory takes everything");
    out
}
