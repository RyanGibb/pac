# pac

pac is a mechanised package calculus in Rocq: a minimal core semantics of dependency resolution, extended with the features of real package managers, each extension reduced to the core with the reduction proved sound and complete.
The reductions extract to OCaml, and frontends for Debian, Alpine, opam, Cargo and npm use them to drive PubGrub.

[CLAIMS.md](CLAIMS.md) maps each definition and theorem of the thesis to the Rocq that backs it, and each table and figure of its evaluation to the runs that produce it.

## Build

`rocq-stdlib` comes from the `coq-released` opam repository.

```sh
opam repo add coq-released https://coq.inria.fr/opam/released
opam install . --deps-only
dune build
```

Or build with Nix, every dependency pinned by `nix/flake.lock`: `nix build ./nix#pac` leaves pac in `result/bin`, `nix develop ./nix#pac` gives a shell in which `dune build` works, and `nix flake check ./nix` runs the tests and the axiom audit.

## Usage

Fetch today's index for each ecosystem into `repos/` (or name a subset):

```sh
scripts/fetch-repos.sh
```

It pins nothing, so to reproduce the thesis's numbers use the snapshots in the inputs archive, `<archive DOI>`, instead (Evaluation, below).

```sh
pac debian --native amd64 repos/debian/Packages nano
pac alpine repos/alpine/APKINDEX nginx
pac opam repos/opam-repository lwt
pac cargo repos/crates.io-index path/to/Cargo.toml
pac npm --cache repos/npm --tree use-sync-external-store
```

`pac opam` evaluates filters on Debian 12, x86_64 Linux unless `--environment` binds the platform variables otherwise, as `opam admin list --environment` does, e.g. `--environment os=macos,os-family=homebrew,os-distribution=homebrew,arch=arm64`.
`pac npm` reads manifests as npm does; `--reading=shared` reads them as npm and Yarn Berry both do, so that an answer is one both accept; and `--reading=placement` answers npm's `node_modules` layout itself, within `--depth` levels.

## Trusted base

The reductions and the decoding of their answers are proved in Rocq.
Trusted: PubGrub (its answer is decoded unchecked, unless `--check` first runs the calculus's own check on the core answer, as the evaluation does), each frontend's parsers and version comparators, the lookup tables' faithfulness to the parsed index, `pac npm --omit`, which leaves out of a decoded answer what the omitted class's edges alone reach, and the placement reading's orders on names and versions, restated in OCaml from the extracted ones (`PAC_NPM_CHECKCMP` compares the two).
The `--order` hooks are not: they only choose among what PubGrub offers.

## Evaluation

See [eval/README.md](eval/README.md) for the tests and for comparing pac against apt, apk, opam, cargo and npm.

The thesis's evaluation covers Debian, Alpine, opam and Cargo; npm is in the code, but not part of the thesis's claims.
To check it, unpack the inputs and results archives, `<archive DOI>` ([eval/paper/run/README.md](eval/paper/run/README.md)), into a directory outside the checkout, and take the short path first, which needs Nix alone:

```sh
eval/paper/run/quick.sh <base-dir>
```

It builds pac in `nix develop ./nix#pac`, runs `@runtest`, `@axioms` and the four ecosystems' regression sets, and remakes the thesis's figures and tables from the stored results.
The full run, on a large machine, makes those results afresh:

```sh
NPM=0 eval/paper/run/all.sh <base-dir>
```

*Programmed with [Claude Code](https://claude.ai/code)*
