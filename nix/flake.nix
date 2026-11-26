{
  description = "apt, apk, opam, cargo, npm and Yarn Berry at the versions eval/'s baselines were recorded with";

  # One nixos-unstable revision, of 2026-11-21, for every tool: each is
  # the version nixpkgs carried that day.
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/2786a2a72088ecf32aea5b3ec52099e6a7cff78f";

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      tools = {
        inherit (pkgs) apt apk-tools opam cargo rustc nodejs yarn-berry jq python3 curl;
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
