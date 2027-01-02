{
  description = "Signing core: Rust translated to Lean 4 and proven";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/1e69be93f90631933f1b6cb823bc985c152d2575";
    rust-overlay = {
      url = "github:oxalica/rust-overlay/d4c16057e15ae2f8bb7111d065bdbb6cd50dfae3";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { self, nixpkgs, rust-overlay }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs {
        inherit system;
        overlays = [ (import rust-overlay) ];
      };
      lib = pkgs.lib;

      # Pins. Every download is checked against its SHA-256.
      # Keep the translator for identical output until one release can supply both it and the needed Lean library.
      aeneasTag = "nightly-2026.12.24-e70d34e";
      aeneasLeanRev = "5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91";
      charonNightly = "2026-11-25"; # from the rust-toolchain file shipped with Aeneas
      leanVersion = "4.37.1"; # from backends/lean/lean-toolchain
      rustVersion = "1.100.0";
      espVersion = "1.100.0.0";

      rust = pkgs.rust-bin.stable.${rustVersion}.default.override {
        extensions = [ "rust-src" "llvm-tools" ];
        targets = [
          "x86_64-unknown-linux-gnu"
          "arm-unknown-linux-gnueabihf"
          "riscv64gc-unknown-none-elf"
          "thumbv7em-none-eabihf"
        ];
      };

      nightly = pkgs.rust-bin.nightly.${charonNightly}.minimal.override {
        extensions = [ "rustc-dev" "llvm-tools" "rust-src" "miri" ];
      };

      aeneasDist = pkgs.fetchurl {
        url = "https://github.com/AeneasVerif/aeneas/releases/download/${aeneasTag}/aeneas-linux-x86_64.tar.gz";
        sha256 = "f23699501b10209661fd5f21882d1d51f474cb82cee581a7829e5e7ebeff2607";
      };

      aeneas = pkgs.stdenv.mkDerivation {
        pname = "aeneas";
        version = aeneasTag;
        src = aeneasDist;
        sourceRoot = ".";
        nativeBuildInputs = [ pkgs.autoPatchelfHook pkgs.makeWrapper ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib nightly ];
        dontStrip = true;
        installPhase = ''
          mkdir -p $out/bin $out/libexec
          install -m755 aeneas $out/bin/aeneas
          install -m755 charon charon-driver $out/libexec/
          makeWrapper $out/libexec/charon $out/bin/charon \
            --set CHARON_TOOLCHAIN_IS_IN_PATH 1 \
            --prefix PATH : ${nightly}/bin
        '';
        preFixup = "addAutoPatchelfSearchPath ${nightly}/lib";
      };

      aeneasLean = pkgs.stdenvNoCC.mkDerivation {
        pname = "aeneas-lean";
        version = aeneasLeanRev;
        # The hash is over the unpacked files, because GitHub may pack them in another way.
        src = pkgs.fetchFromGitHub {
          owner = "AeneasVerif";
          repo = "aeneas";
          rev = aeneasLeanRev;
          hash = "sha256-geY9crkVXH69GqkyilQgFQTR3GDR+48zN6sMYdJvrS8=";
        };
        dontBuild = true;
        installPhase = "cp -r backends/lean $out";
      };

      lean = pkgs.stdenv.mkDerivation {
        pname = "lean4-official";
        version = leanVersion;
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v${leanVersion}/lean-${leanVersion}-linux.tar.zst";
          sha256 = "dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1";
        };
        nativeBuildInputs = [ pkgs.zstd pkgs.patchelf ];
        dontPatchELF = true;
        dontStrip = true;
        dontConfigure = true;
        dontBuild = true;
        installPhase = "cp -r . $out";
        # Keep the release's relative library paths. Rewriting libc++abi makes Clang crash.
        postFixup = ''
          for exe in "$out"/bin/*; do
            if patchelf --print-interpreter "$exe" >/dev/null 2>&1; then
              patchelf --set-interpreter "$(cat "$NIX_CC/nix-support/dynamic-linker")" "$exe"
            fi
          done
        '';
      };

      # Espressif's Rust fork: the only compiler with Xtensa support.
      espRust = pkgs.stdenv.mkDerivation {
        pname = "rust-xtensa";
        version = espVersion;
        srcs = [
          (pkgs.fetchurl {
            url = "https://github.com/esp-rs/rust-build/releases/download/v${espVersion}/rust-${espVersion}-x86_64-unknown-linux-gnu.tar.xz";
            sha256 = "5a9fad3e2f842dd72719e47e38d58d76dfb8e26074c641083e02d7f66a340a0c";
          })
          (pkgs.fetchurl {
            url = "https://github.com/esp-rs/rust-build/releases/download/v${espVersion}/rust-src-${espVersion}.tar.xz";
            sha256 = "bec4a2e7d914c237391f9dda1f530975d92fda6fb15b3c7ccc3053cb116f9d4e";
          })
        ];
        sourceRoot = ".";
        nativeBuildInputs = [ pkgs.autoPatchelfHook ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
        autoPatchelfIgnoreMissingDeps = true;
        dontStrip = true;
        installPhase = ''
          patchShebangs .
          for d in rust-nightly-x86_64-unknown-linux-gnu rust-${espVersion}-x86_64-unknown-linux-gnu; do
            if [ -d $d ]; then bash $d/install.sh --destdir=$out --prefix= --disable-ldconfig --without=rust-docs-json-preview,rust-docs; fi
          done
          for d in rust-src-nightly rust-src-${espVersion}; do
            if [ -d $d ]; then bash $d/install.sh --destdir=$out --prefix= --disable-ldconfig; fi
          done
        '';
      };

      # The reference implementation of BBQr, to compare with. Public domain (Unlicense).
      bbqr = pkgs.stdenv.mkDerivation {
        pname = "bbqr-reference";
        version = "8dc7ef0";
        src = pkgs.fetchurl {
          url = "https://github.com/coinkite/BBQr/archive/8dc7ef07d0d520763cc0001a885ca8d29ac8719a.tar.gz";
          sha256 = "048797080ffb9f274408041141e5c414e43a322861bcffba10675ddc0e1450d7";
        };
        dontBuild = true;
        installPhase = "cp -r . $out";
      };

      renode = pkgs.stdenvNoCC.mkDerivation (final: {
        pname = "renode-portable";
        version = "1.17.1";
        src = pkgs.fetchurl {
          url = "https://github.com/renode/renode/releases/download/v${final.version}/renode-${final.version}.linux-portable.tar.gz";
          sha256 = "ac94177678f0ad8f76f0a95bb1b8ad666b448d9a71545b1a06c80b3a847f8d9c";
        };
        nativeBuildInputs = [ pkgs.autoPatchelfHook pkgs.makeWrapper ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
        dontBuild = true;
        dontStrip = true;
        installPhase = ''
          runHook preInstall
          mkdir -p "$out/lib/renode" "$out/bin"
          cp -a . "$out/lib/renode"
          rm "$out/lib/renode/platform-lib/linux-x64/renode-ui"
          makeWrapper "$out/lib/renode/renode" "$out/bin/renode" \
            --prefix LD_LIBRARY_PATH : ${lib.makeLibraryPath [ pkgs.icu pkgs.openssl pkgs.krb5 ]}
          runHook postInstall
        '';
      });

      llvm = pkgs.llvmPackages_23;
      common = [ pkgs.git pkgs.curl pkgs.cacert pkgs.jq pkgs.zstd pkgs.gnutar pkgs.python3 pkgs.util-linux ];
      # The C code of the curve libraries for the K210. Without the wrapper, which knows only this machine.
      # It has no library of C for this chip. The declarations in newlib's headers are the same for all. The calling
      # convention and the reach of an address are those of the Rust target.
      riscvClang = "${llvm.clang-unwrapped}/bin/clang";
      riscvFlags = "-isystem ${pkgs.gcc-arm-embedded}/arm-none-eabi/include -mabi=lp64d -mcmodel=medany";
    in {
      packages.${system} = { inherit aeneas lean rust espRust renode; };

      devShells.${system} = {
        default = pkgs.mkShell {
          packages = common ++ [
            rust aeneas lean pkgs.cargo-nextest
            pkgs.valgrind pkgs.gcc-arm-embedded pkgs.bitcoind pkgs.zbar
          ];
          AENEAS_LEAN = "${aeneasLean}";
          CC_riscv64gc_unknown_none_elf = riscvClang;
          CFLAGS_riscv64gc_unknown_none_elf = riscvFlags;
          BBQR = "${bbqr}/python";
          IN_SIGNER_SHELL = "default";
        };
        # A window that nobody sees, programs that look at it, and Sparrow.
        window = pkgs.mkShell {
          packages = common ++ [
            rust pkgs.bitcoind pkgs.xvfb pkgs.xdotool pkgs.openbox pkgs.imagemagick
            pkgs.zbar pkgs.sparrow
          ];
          IN_SIGNER_SHELL = "window";
          WINDOW_LIBS = lib.makeLibraryPath [ pkgs.libx11 pkgs.libxcursor pkgs.libxkbcommon ];
          BBQR = "${bbqr}/python";
          SPARROW = "${pkgs.sparrow}";
        };
        xtensa = pkgs.mkShell {
          packages = common ++ [ espRust ];
        };
        # The fuzzers of `hostile/`. The C code gets the same sanitizers and counters as the Rust code, so its
        # compiler has the LLVM version of this nightly.
        hostile = pkgs.mkShell {
          packages = common ++ [ nightly pkgs.cargo-fuzz llvm.clang llvm.llvm ];
          # The wrapper would add flags that a sanitizer does not take.
          hardeningDisable = [ "all" ];
          CC_x86_64_unknown_linux_gnu = "${llvm.clang}/bin/clang";
          IN_SIGNER_SHELL = "hostile";
        };
        disco = pkgs.mkShell {
          packages = common ++ [
            rust pkgs.gcc-arm-embedded renode pkgs.imagemagick pkgs.dosfstools pkgs.mtools pkgs.zbar pkgs.bitcoind pkgs.openssl
          ];
          BBQR = "${bbqr}/python";
          CC_riscv64gc_unknown_none_elf = riscvClang;
          CFLAGS_riscv64gc_unknown_none_elf = riscvFlags;
          IN_SIGNER_SHELL = "disco";
        };
      };
    };
}
