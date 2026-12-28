//! `replay TARGET PATH...` gives stored inputs to a target, without a fuzzer. A folder means every file in it.

use std::path::Path;

fn main() {
    let mut arguments = std::env::args().skip(1);
    let target = arguments.next().expect("a target");
    let run = oxivault_signer_hostile::target(&target).expect("no such target");
    let mut count = 0;
    let mut give = |file: &Path, bytes: &[u8]| {
        println!("{}", file.display());
        run(bytes);
        count += 1;
    };
    for path in arguments {
        let path = Path::new(&path);
        if !path.is_dir() {
            give(path, &std::fs::read(path).unwrap());
            continue;
        }
        for file in std::fs::read_dir(path).unwrap() {
            let file = file.unwrap().path();
            // A fuzzer that runs beside this one removes an input when it finds a smaller one.
            if let Ok(bytes) = std::fs::read(&file) {
                give(&file, &bytes);
            }
        }
    }
    println!("{count} inputs");
}
