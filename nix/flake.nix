{
  description = "pac, and the tools eval's baselines were recorded with";

  # One nixos-unstable revision, of 2026-11-21, for every tool: each is
  # the version nixpkgs carried that day.
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/2786a2a72088ecf32aea5b3ec52099e6a7cff78f";
  # pac.opam's pin-depends
  inputs.pubgrub = {
    url = "github:RyanGibb/ocaml-pubgrub/e38acf993e79eb2f8644102af6eefeb4e5d7fa97";
    flake = false;
  };

  outputs = { self, nixpkgs, pubgrub }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      inherit (pkgs) lib;
      tools = {
        inherit (pkgs) apt apk-tools opam cargo rustc nodejs yarn-berry jq python3 curl;
      };
      # eval/paper/figures.py's pgfplots, set in acmart's fonts
      tex = pkgs.texliveSmall.withPackages (ps: with ps; [
        pgf pgfplots standalone booktabs libertine newtx inconsolata
        fontaxes mweights xstring kastrup xkeyval etoolbox
      ]);

      # Rocq 9.2 builds with OCaml 5.5 by default; the opam switch has 5.4,
      # and Rocq and pac must share one compiler.
      ocamlPkgs = import nixpkgs {
        inherit system;
        overlays = [ (final: prev: {
          ocaml-ng = prev.ocaml-ng // {
            ocamlPackages_5_5 = prev.ocaml-ng.ocamlPackages_5_4;
          };
        }) ];
      };
      ocamlPackages = ocamlPkgs.ocaml-ng.ocamlPackages_5_4;
      rocq = ocamlPkgs.rocqPackages_9_2;
      # nixpkgs pairs Rocq 9.2 with stdlib 9.1.0; pac.opam asks for 9.2
      stdlib = rocq.stdlib.override { version = "9.2.0"; };

      pubgrubLib = ocamlPackages.buildDunePackage {
        pname = "pubgrub";
        version = "dev";
        src = pubgrub;
      };

      tree = paths: lib.fileset.toSource {
        root = ./..;
        fileset = lib.fileset.unions paths;
      };
      sources = [
        ../dune ../dune-project ../pac.opam ../pac.opam.template
        ../theories ../extraction ../lib ../bin
      ];
      pacArgs = {
        pname = "pac";
        version = "dev";
        # coqdep finds rocq-runtime through findlib, so Rocq is a build
        # input as well as a tool
        nativeBuildInputs = [ rocq.coq ];
        buildInputs = [ rocq.coq stdlib ] ++ (with ocamlPackages; [
          pubgrubLib cmdliner yojson opam-file-format
        ]);
      };
      pac = ocamlPackages.buildDunePackage (pacArgs // {
        src = tree sources;
      });

      # what test/ runs besides pac
      testTools = with pkgs; [ python3 nodejs curl bc git which ];
      # dune cannot reuse pac's build, so this builds the tree afresh
      runtest = ocamlPackages.buildDunePackage (pacArgs // {
        pname = "pac-runtest";
        src = tree (sources ++ [ ../scripts ../test ../eval ../CLAIMS.md ]);
        nativeBuildInputs = pacArgs.nativeBuildInputs ++ testTools;
        postPatch = "patchShebangs .";
        buildPhase = ''
          runHook preBuild
          dune build --root . -j $NIX_BUILD_CORES @default @runtest @axioms
          runHook postBuild
        '';
        outputs = [ "out" ];
        installPhase = "touch $out";
      });
    in {
      packages.${system} = tools // { inherit pac; };

      checks.${system} = { inherit pac runtest; };

      devShells.${system} = {
        paper = pkgs.mkShellNoCC { packages = [ pkgs.python3 tex ]; };

        pac = pkgs.mkShell {
          inputsFrom = [ pac ];
          packages = testTools;
        };

        default = pkgs.mkShellNoCC {
          packages = builtins.attrValues tools;
          # cargo resolves a goal that declares no rust-version for the rustc
          # it would build with, so nothing inherited may point it at another
          # toolchain; CARGO_CMP_OUT and CARGO_INDEX are the harness's own,
          # not cargo's.
          shellHook = ''
            for v in $(compgen -e); do
              case $v in
                CARGO_CMP_OUT|CARGO_INDEX) ;;
                CARGO_*|RUSTUP_*|RUSTC|RUSTC_*|RUSTFLAGS|RUSTDOCFLAGS) unset "$v" ;;
              esac
            done
            export RUSTC=${tools.rustc}/bin/rustc
            export APT=${tools.apt}/bin/apt-get
            export APK=${tools.apk-tools}/bin/apk
          '';
        };
      };
    };
}
