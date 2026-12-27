//! `replay TARGET PATH...` gives stored inputs to a target, without a fuzzer. A folder means every file in it.

use std::path::Path;

fn main() {
    let mut arguments = std::env::args().skip(1);
    let target = arguments.next().expect("a target");
    let run = oxivault_signer_hostile::target(&target).expect("no such target");
    let give = |file: &Path| {
        println!("{}", file.display());
        run(&std::fs::read(file).unwrap());
    };
    for path in arguments {
        let path = Path::new(&path);
        if path.is_dir() {
            std::fs::read_dir(path)
                .unwrap()
                .for_each(|file| give(&file.unwrap().path()));
        } else {
            give(path);
        }
    }
}
