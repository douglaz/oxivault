//! Compiles HACL*'s verifier.

fn main() {
    println!("cargo::rerun-if-changed=hacl");
    println!("cargo::rerun-if-changed=src/schnorr.c");
    // The file also has functions that sign and hash. Each function gets a section of its own, so the
    // linker drops them, together with the SHA-256 that they would need.
    cc::Build::new()
        .file("src/schnorr.c")
        .include("hacl/gcc-compatible")
        .include("hacl/gcc-compatible/internal")
        .include("hacl/karamel/include")
        .include("hacl/karamel/krmllib/dist/minimal")
        .flag("-ffunction-sections")
        .flag("-fdata-sections")
        .warnings(false)
        .compile("hacl_k256");
}
