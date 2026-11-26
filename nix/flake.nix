{
  description = "apt, apk, opam, cargo, npm and Yarn Berry at the versions eval/'s baselines were recorded with";

  # Four revisions because none carries every recorded version: nixos-26.05
  # has apt 3.3.0 but Rust 1.95, nixos-unstable has Rust 1.97.1 but apt
  # 3.3.3, only a later nixos-26.05 has Node 24.21.0 with npm 11.19.0
  # (arborist 9.9.1), the npm sec.drivers.npm-semantics cites, and only a later
  # nixos-unstable has opam 2.6.1, whose loader sorts each directory listing.
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/5dfba6236110080a54247d6460bc2ff5dda939cc";
    nixpkgs-unstable.url = "github:NixOS/nixpkgs/34ab99075ac4f7e40cf037eef32cb1c360bb85e9";
    nixpkgs-node.url = "github:NixOS/nixpkgs/5e2305d577ca00acbba631b05cb1094d172b29f3";
    nixpkgs-opam.url = "github:NixOS/nixpkgs/2786a2a72088ecf32aea5b3ec52099e6a7cff78f";
  };

  outputs = { self, nixpkgs, nixpkgs-unstable, nixpkgs-node, nixpkgs-opam }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      unstable = nixpkgs-unstable.legacyPackages.${system};
      node = nixpkgs-node.legacyPackages.${system};
      opam = nixpkgs-opam.legacyPackages.${system};
      tools = {
        inherit (pkgs) apt apk-tools jq python3 curl yarn-berry;
        inherit (unstable) cargo rustc;
        inherit (node) nodejs;
        inherit (opam) opam;
      };
      # eval/paper/figures.py's pgfplots, set in acmart's fonts
      tex = pkgs.texliveSmall.withPackages (ps: with ps; [
        pgf pgfplots standalone booktabs libertine newtx inconsolata
        fontaxes mweights xstring kastrup xkeyval etoolbox
      ]);
    in {
      packages.${system} = tools;

      devShells.${system} = {
        paper = pkgs.mkShellNoCC { packages = [ pkgs.python3 tex ]; };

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
