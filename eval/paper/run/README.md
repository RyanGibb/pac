# Running the thesis's evaluation

`quick.sh` is the short path, a check an examiner can run on a laptop; `all.sh` is the full run, which needs a large machine.
Both read their inputs from an unpacked inputs archive, `<archive DOI>`, and `quick.sh` reads its results archive too.

## The archives

| archive | holds |
|---|---|
| `pac-inputs-indexes.tar.zst` | `inputs/MANIFEST`; `repos/debian/Packages`, `repos/alpine/APKINDEX` and `foreign/debian/Packages.i386`; under `queries/`, the fuzz samples (`samples/*.q`), the multi-arch query files (`multiarch/`) and the three query files `prep.sh` compares its own against |
| `pac-inputs-opam-repository.tar.zst` | `repos/opam-repository`, a git checkout |
| `pac-inputs-crates.io-index.tar.zst` | `repos/crates.io-index`, a git checkout |
| `pac-results.tar.zst` | `results/`: of the thesis's run, whose commit `results/commit` and `results/versions.txt` give, what figures.py reads for Debian, Alpine, opam and Cargo (each run's `results.txt`, `params`, `split.txt`, `mccs.txt`, the benchmark's rows), the logs and triage, `figures.conf`, and `figs/`, the figures and tables figures.py made from the full run |

Unpack them all into one directory, the base directory below:

```sh
for f in pac-*.tar.zst; do tar -I zstd -xf "$f" -C <base-dir>; done
```

`inputs/MANIFEST` gives each file's sha256 and each git checkout's commit, which `eval/SNAPSHOTS` records too.
npm's snapshot (`repos/npm`) is not in the archive: the thesis does not report npm.

## Variables

`eval/paper/run/env.sh` sets every path and parameter, keeping any already set in the environment.

- `INPUTS`: the unpacked `inputs/` (default `<base-dir>/inputs`); its paths are `REPOS`, `I386_INDEX`, `MULTIARCH_QUERIES` and `FUZZ_SAMPLES`. `INPUTS=iphito` names the paths of the machine the thesis's runs were made on.
- `SWITCH`: an opam switch to build pac in. Empty, the default, builds it in `nix develop ./nix#pac`.
- `NPROC`: the threads to use (default `nproc`). The job counts, `P_*`, were sized for 256 and scale with it.
- `NPM=0`: leaves out npm, whose snapshot the archive lacks, and passes figures.py `--no-npm`.

## The short path

```sh
eval/paper/run/quick.sh <base-dir>
```

Run it from a checkout, with the base directory outside it.
It needs Nix alone: pac is built in `nix develop ./nix#pac`, pac's shell, and the tools come from `nix develop ./nix`; with `SWITCH` set, pac is built in that opam switch instead.
Each step's output is in `<base-dir>/runs/<step>.log`, and its exit status in `<base-dir>/quick-times.tsv`.

| step | what |
|---|---|
| `inputs` | each file against `inputs/MANIFEST`, each git checkout at its commit and clean |
| `tree` | the checkout copied to `<base-dir>/tree`, with `repos` linked to `inputs/repos` |
| `shell` | pac's shell, kept as the profile `<base-dir>/pac-shell` (not with `SWITCH`) |
| `build` | pac built, dune's cache disabled throughout |
| `runtest` | `@runtest` |
| `axioms` | `@axioms` |
| `regress-<eco>` | Debian's, Alpine's, opam's and Cargo's regression sets in the tool's order and PubGrub's, under `--regress`, against `eval/<eco>/baseline/`; no answer may be invalid. The summary lines are printed beside the thesis run's |
| `figures` | figures.py `--thesis --no-npm` over `results/figures.conf`, which must make `results/figs` again, `provenance.md` aside (its paths differ) |

Every step passed on 8 cores, with Nix and no opam, when the archive was made.

## The full run

```sh
NPM=0 eval/paper/run/all.sh <base-dir>
```

Run it from a git checkout of the commit to evaluate: the tree it builds and runs in is that commit's files alone.
It needs, beyond the short path's, `nix develop ./nix#paper` for figures.py, an otherwise idle machine for the benchmark, and the sudo rule for `drop_caches` (eval/README.md, Benchmarks).
Without `NPM=0` it runs npm too, which needs `repos/npm` in `INPUTS`.

The stages, each a script beside `all.sh`, with how many queries each runs at once at `NPROC=256`, `P`, which shrinks in proportion below it:

| stage | what | at once |
|---|---|---|
| tree | the commit's files (`git archive`) in `<base-dir>/tree`, `repos` linked to `REPOS` | - |
| `build.sh` | pac built, in pac's shell or `SWITCH`; `@runtest` in a fresh copy of the tree, dune's cache disabled; a cram test made wrong, which must then fail; `@axioms` | dune's own |
| `prep.sh` | the query files | 1 |
| `regress.sh` | each `controls.sh`, and each regression set under `--regress`, all at once | 4 to 48 per set |
| `laneA.sh` | Debian: the full set, the multi-arch targeted set and i386 sample, the fuzz runs | 64 to 160 |
| `laneB.sh` | Alpine and Cargo: the full sets, Cargo's targeted set, the fuzz runs | 48, then 48 and 64 side by side |
| `laneC.sh` | npm in its three readings | 48 |
| `laneD.sh` | opam: the full set, with and without `--with-test`, the fuzz runs | 48 |
| `post.sh` | mccs over the full opam set, once the lanes are done | 48 |
| `bench.sh` | the stratified draws and every `eval/bench.sh` step | 1, pinned (`PIN`) |
| `triage.sh` | each `triage.py`, the index totals, `tables/exhibits.txt` | 1 |
| figures | figures.py `--thesis`, over the `figures.conf` `all.sh` writes | 1 |
| `archive.sh` | the run directories as zstd tarballs in `archive/`, with `SHA256SUMS` and the snapshots' ids | 32 threads |

The four lanes run at once.
Each command's output is in `<base-dir>/runs/<name>.log`, and its wall time and exit status in `<base-dir>/times.tsv`.
A stage that finished leaves `<stage>.done` in the base directory, and `all.sh` skips it when rerun; a killed `scale.sh` run resumes.
To run one stage again, delete its `.done` and rerun `all.sh`, or run its script, `bash eval/paper/run/<stage>.sh <base-dir>`, once `all.sh` has made the tree.
For one ecosystem, `DRY_RUN=1 eval/paper/run/all.sh <base-dir>` prints every command, each run from `<base-dir>/tree` (`nd` is `nix develop ./nix -c`); take that ecosystem's.
