# Running the thesis's evaluation

`quick.sh` is the short path, under an hour on a laptop; `all.sh` is the full run, about 17 hours on 256 threads.
Both read their inputs from an unpacked inputs archive, and `quick.sh` reads a results archive too.

## The archives

| archive | holds |
|---|---|
| `pac-inputs-indexes.tar.zst` | `inputs/MANIFEST`; `repos/debian/Packages`, `repos/alpine/APKINDEX` and `foreign/debian/Packages.i386`; under `queries/`, the fuzz samples (`samples/*.q`), the multi-arch query files (`multiarch/`) and the three query files `prep.sh` compares its own against |
| `pac-inputs-opam-repository.tar.zst` | `repos/opam-repository`, a git checkout |
| `pac-inputs-crates.io-index.tar.zst` | `repos/crates.io-index`, a git checkout |
| `pac-results-c0a813e.tar.zst` | `results/`: of the thesis's run, at commit c0a813e, what figures.py reads for Debian, Alpine, opam and Cargo (each run's `results.txt`, `params`, `split.txt`, `mccs.txt`, the benchmark's rows), the logs and triage, `figures.conf`, and `figs/`, the figures and tables figures.py made from the full run |

Unpack them all into one directory, the base directory below:

```sh
for f in pac-*.tar.zst; do tar -I zstd -xf "$f" -C <base-dir>; done
```

`inputs/MANIFEST` gives each file's sha256 and each git checkout's commit, which `eval/SNAPSHOTS` records too.
npm's snapshot (`repos/npm`) and the held-out crates.io index (`held-out/crates.io-index`) are not in the archive: the thesis reports neither.

## Variables

`eval/paper/run/env.sh` sets every path and parameter, keeping any already set in the environment.

- `INPUTS`: the unpacked `inputs/` (default `<base-dir>/inputs`); its paths are `REPOS`, `I386_INDEX`, `HELDOUT_INDEX`, `MULTIARCH_QUERIES` and `FUZZ_SAMPLES`. `INPUTS=iphito` names the paths of the machine the thesis's runs were made on.
- `SWITCH`: the opam switch pac is built in (default `OPAM_SWITCH_PREFIX`).
- `NPROC`: the threads to use (default `nproc`). The job counts, `P_*`, were sized for 256 and scale with it.
- `NPM_HELDOUT=0`: leaves out npm and Cargo's held-out sample and index, whose inputs the archive lacks, and passes figures.py `--no-npm-heldout`.

## The short path

```sh
eval/paper/run/quick.sh <base-dir>
```

Run it from a checkout, with `dune` on `PATH` (or `SWITCH` set) and `nix` for `nix develop ./nix`, and the base directory outside the checkout.
Each step's output is in `<base-dir>/runs/<step>.log`, and its wall time and exit status in `<base-dir>/quick-times.tsv`.
The times are iphito's, its run pinned to 8 cores (`taskset -c 16-23`) at 0cc7043; unpacking the archives took 20 s more.

| step | what | time on 8 cores |
|---|---|---|
| `inputs` | each file against `inputs/MANIFEST`, each git checkout at its commit and clean | 22 s |
| `tree` | the checkout copied to `<base-dir>/tree`, with `repos` linked to `inputs/repos` | 0 s |
| `build` | pac built, dune's cache disabled throughout | 6 min 32 s |
| `runtest` | `@runtest` | 2 min 50 s |
| `axioms` | `@axioms` | 5 min 24 s |
| `regress-<eco>` | Debian's, Alpine's, opam's and Cargo's regression sets in the tool's order and PubGrub's, under `--regress`, against `eval/<eco>/baseline/`; no answer may be invalid. The summary lines are printed beside the thesis run's | Debian 2 min 23 s, Alpine 5 s, opam 2 min 19 s, Cargo 26 s |
| `figures` | figures.py `--thesis --no-npm-heldout` over `results/figures.conf`, which must make `results/figs` again, `provenance.md` aside (its paths differ) | 23 s |
| total | | 20 min 44 s |

## The full run

```sh
NPM_HELDOUT=0 eval/paper/run/all.sh <base-dir>
```

Run it from a git checkout of the commit to evaluate: the tree it builds and runs in is that commit's files alone.
It needs, beyond the short path's, an opam switch (`SWITCH`), `nix develop ./nix#paper` for figures.py, an otherwise idle machine for the benchmark, and the sudo rule for `drop_caches` (eval/README.md, Benchmarks).
Without `NPM_HELDOUT=0` it runs npm and the held-out sets too, which need `repos/npm` and `held-out/crates.io-index` in `INPUTS`.

The stages, each a script beside `all.sh`, with their wall time in the thesis's run (c0a813e, 256 threads, `NPM_HELDOUT=1`) and how many queries each runs at once there, `P`:

| stage | what | wall | at once |
|---|---|---|---|
| tree | the commit's files (`git archive`) in `<base-dir>/tree`, `repos` linked to `REPOS` | - | - |
| `build.sh` | pac built; `@runtest` in a fresh copy of the tree, dune's cache disabled; a cram test made wrong, which must then fail; `@axioms` | 16 min 37 s | dune's own |
| `prep.sh` | the query files | 2 min 33 s | 1 |
| `regress.sh` | each `controls.sh`, and each regression set under `--regress`, all at once | 4 min 5 s | 4 to 48 per set |
| `laneA.sh` | Debian: the full set, the multi-arch targeted set and i386 sample, the fuzz runs | 8 h 52 min | 64 to 160 |
| `laneB.sh` | Alpine and Cargo: the full sets, Cargo's targeted and held-out sets and its later index, the fuzz runs | 5 h 44 min, 1 h 11 min of it held-out | 48, then 48 and 64 side by side |
| `laneC.sh` | npm in its three readings | 3 h 12 min | 48 |
| `laneD.sh` | opam: the full set, with and without `--with-test`, the fuzz runs | 7 h 5 min | 48 |
| `post.sh` | mccs over the full opam set, once the lanes are done | 16 min 52 s | 48 |
| `bench.sh` | the stratified draws and every `eval/bench.sh` step | 7 h 34 min, 40 min of it npm | 1, pinned (`PIN`) |
| `triage.sh` | each `triage.py`, the index totals, `tables/exhibits.txt` | 3 min 38 s | 1 |
| figures | figures.py `--thesis`, over the `figures.conf` `all.sh` writes | 41 s | 1 |
| `archive.sh` | the run directories as zstd tarballs in `archive/`, with `SHA256SUMS` and the snapshots' ids | 19 min 33 s | 32 threads |

The four lanes run at once, so the run took 17 h 31 min: the lanes 8 h 52 min, as long as lane A, and the benchmark 7 h 34 min.
At `NPROC` below 256, `P` shrinks in proportion, and the lanes take roughly 256/`NPROC` times as long.

Each command's output is in `<base-dir>/runs/<name>.log`, and its wall time and exit status in `<base-dir>/times.tsv`.
A stage that finished leaves `<stage>.done` in the base directory, and `all.sh` skips it when rerun; a killed `scale.sh` run resumes.
To run one stage again, delete its `.done` and rerun `all.sh`, or run its script, `bash eval/paper/run/<stage>.sh <base-dir>`, once `all.sh` has made the tree.
For one ecosystem, `DRY_RUN=1 eval/paper/run/all.sh <base-dir>` prints every command, each run from `<base-dir>/tree` (`nd` is `nix develop ./nix -c`); take that ecosystem's.
