mod bench;
#[path = "../../simulator/tests/common/mod.rs"]
mod common;
mod factory;
mod keys;
mod mk4;
mod oled;
mod paper;
mod reader;
mod roads;
mod signer;
mod twin;

use bench::Bench;
use oxivault_signer_core::Model;
use rsemu_dev_stm32::watch;
use std::io::BufRead;
use std::path::Path;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["learn", file, x, y, w, h, text] => {
            let n = |s: &str| s.parse().expect("a number");
            reader::learn(file, n(x), n(y), n(w), n(h), text);
        }
        [command @ ("factory" | "factory-mk4"), image, out, states] => {
            factory::road(
                &mut Bench::on(
                    if *command == "factory-mk4" {
                        Model::Mk4
                    } else {
                        Model::Q
                    },
                    Path::new(image),
                    Path::new(out),
                ),
                Path::new(states),
            );
        }
        ["unit", factory, image, out] => {
            roads::unit(Path::new(factory), Path::new(image), Path::new(out))
        }
        ["cuts"] => println!("{}", roads::CUT_POINTS),
        [command @ ("go" | "go-mk4"), factory, official, images, states, out, name] => {
            let path = |s: &str| Path::new(s).to_path_buf();
            let files = roads::Files {
                model: if *command == "go" {
                    Model::Q
                } else {
                    Model::Mk4
                },
                factory: path(factory),
                official: path(official),
                images: path(images),
                states: path(states),
            };
            roads::run(name, &files, Path::new(out));
        }
        [command @ ("steps" | "steps-mk4"), image, out, steps @ ..] => {
            let model = if *command == "steps" {
                Model::Q
            } else {
                Model::Mk4
            };
            let mut b = Bench::on(model, Path::new(image), Path::new(out));
            for step in steps {
                run_step(&mut b, step);
            }
        }
        ["bench-mk4", image, out] => {
            let mut b = Bench::on(Model::Mk4, Path::new(image), Path::new(out));
            println!("ready");
            for line in std::io::stdin().lock().lines() {
                let line = line.expect("a bench command");
                if line == "quit" {
                    break;
                }
                run_step(&mut b, &line);
                println!("ready");
            }
        }
        _ => {
            eprintln!(
                "usage: journeys learn PICTURE X Y W H TEXT | factory[-mk4] IMAGE FOLDER STATES | unit FACTORY IMAGE UNIT | cuts | go[-mk4] FACTORY OFFICIAL IMAGES STATES FOLDER JOURNEY | steps[-mk4] IMAGE FOLDER STEP... | bench-mk4 FACTORY FOLDER"
            );
            std::process::exit(2);
        }
    }
}

/// Steps given by hand, for finding the way through a screen that no journey knows yet.
fn run_step(b: &mut Bench, step: &str) {
    let (verb, rest) = step.split_once(' ').unwrap_or((step, ""));
    match verb {
        "load" => b.load(Path::new(rest)),
        "save" => b.save(Path::new(rest)),
        "run" => b.run(rest.parse().expect("milliseconds")),
        "press" => b.press(rest),
        "hold" => b.d.hold(b.key_name(rest)).expect("a key"),
        "release" => b.d.release(b.key_name(rest)).expect("a key"),
        "type" => b.keys(rest),
        "unlock" => b.unlock(),
        "scene" => drop(twin::play(b, rest, &common::scenes::scene(rest))),
        "ours" => println!("{:?}", b.ours()),
        "time" => println!("{} ms", b.d.now_ns() / bench::MS),
        "picture" => b.picture(rest),
        "text" => println!("{}", b.text()),
        "wait" => b.wait(rest, 60),
        "diag" => println!("{}", b.d.wallet().diag()),
        "hash" => println!("{:016x}", b.d.frame_hash()),
        "check-image" | "check-official" => {
            let path = Path::new(rest);
            let data = if verb == "check-official" {
                bench::official_image(b.model, path)
            } else {
                std::fs::read(path).expect("a firmware file")
            };
            roads::matches_flash(b, &data);
        }
        "official-card" => b.card(
            0,
            &[(
                "firmware.dfu",
                &bench::official_image(b.model, Path::new(rest)),
            )],
        ),
        "script" => {
            let text = std::fs::read_to_string(rest).expect("a scenario");
            b.scenario(&text);
        }
        "blank" => b.blank_card(rest.parse().expect("a slot")),
        "card" => {
            let files: Vec<_> = rest
                .split(' ')
                .map(|f| {
                    (
                        Path::new(f).file_name().unwrap().to_str().unwrap(),
                        std::fs::read(f).expect("a file"),
                    )
                })
                .collect();
            b.card(
                0,
                &files
                    .iter()
                    .map(|(name, bytes)| (*name, &bytes[..]))
                    .collect::<Vec<_>>(),
            );
        }
        "eject" => drop(
            b.d.wallet_mut()
                .eject_card(rest.parse().expect("a slot"))
                .expect("card out"),
        ),
        "usb" => {
            b.d.wallet_mut()
                .external_power(rest == "on")
                .expect("power")
        }
        "qr" => b.d.wallet_mut().show_code(rest.as_bytes()).expect("a code"),
        "tap" => drop(b.d.wallet_mut().nfc_tap().expect("a tap")),
        "say" => {
            // The letter of a report to the updater, and nothing with it.
            let mut report = [0; 64];
            report[0] = rest.as_bytes()[0];
            b.d.wallet_mut().usb_send(&report);
            b.run(100);
            println!("{:?}", b.d.wallet_mut().usb_take());
        }
        "peek" => {
            // The registers of a part may end before 64 bytes.
            let (from, length) = rest.split_once(' ').unwrap_or((rest, "64"));
            let mut bytes = vec![0; length.parse().expect("a length")];
            let from = u64::from_str_radix(from, 16).expect("an address");
            assert!(b.d.wallet().peek(from, &mut bytes), "no memory there");
            println!("{bytes:02x?}");
        }
        "hungry" => println!(
            "watchdog: at most {} ms without food",
            watch::HUNGRY.swap(0, std::sync::atomic::Ordering::Relaxed) / 32
        ),
        "watch" => println!(
            "{:?} {:?}",
            watch::WATCHDOG,
            std::mem::replace(&mut *watch::MEMORY.lock(), watch::Memory::new())
        ),
        "cable" => {
            let there = rest == "in";
            b.d.wallet_mut().external_power(there).expect("power");
        }
        "goto" => {
            let to = u32::from_str_radix(rest, 16).expect("an address");
            b.d.wallet().core().expect("a processor").set_pc(to);
        }
        "cycle" => b.d.wallet_mut().power_cycle().expect("power"),
        _ => panic!("no step {verb:?}"),
    }
}
