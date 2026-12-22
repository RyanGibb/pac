# Running the evaluation

There are three levels: the unit tests, a regression set of a few dozen queries per ecosystem, and runs at scale over thousands.

## Unit tests

```sh
dune test                            # everything in test/, plus lib/<eco>/test_*.ml and lib/version/test_*.ml
dune test test/frontends/debian.t    # one frontend
dune build @axioms                   # Print Assumptions over the names scripts/check-axioms.sh lists; peaks near 8 GB
```

## Setup

Recorded answers hold only against the index snapshots listed in `eval/SNAPSHOTS`.
`scripts/fetch-repos.sh` pins nothing, so copy `repos/` or check out those commits rather than fetching afresh; `scale.sh` refuses a `repos/` that doesn't match.

The tools are pinned by `nix/flake.lock`. Run the harness inside:

```sh
nix develop ./nix
```

Build pac with opam as usual. Each `setup.sh` (and cargo's `scale.sh`) refuses a tool at any other version.
Run Alpine as an ordinary user, not root. opam refuses to run with `ocamlc` on `PATH`.

## The harness

```sh
eval/<eco>/scale.sh [--regress | --record] <pac-exe> <run-dir> [queries-file]
```

Each query is asked of pac in each mode, and of the tool once. Two questions follow: does pac answer as the tool does, and does the tool accept pac's answer (`eval/check.sh`)?
Keep the run directory outside the source tree. A killed run resumes where it stopped, and refuses to resume with another pac, other parameters or another queries file.
The queries file is read once, so it may be a pipe; a query it names twice, in two pools, runs once.

- `P`: queries at a time (default: every core).
- `TIMEOUT`: seconds per call (default 900).
- `MODES`: the orders pac decides in, each passed as `--order`: `tool`, the tool's own, and `pubgrub`, PubGrub's; `random-<N>` is `--order=random --seed=N`. Default `tool pubgrub`.
- `FUZZ`: with `FUZZ=K`, the modes are `random-0` to `random-(K-1)` and the tool is not asked: the run asks only whether every answer, in whatever order it was reached, is valid.
- `CHECK`: the runs pass pac `--check`, so an answer the calculus's check rejects is `pac=crash`; `CHECK=0` leaves it off.

A fuzz run ends in its own summary: runs, pac's statuses, the verdicts and `minimal`, over every seed at once, and how many distinct answers the seeds reached.
It writes `findings.txt`, the lines of `results.txt` whose answer is `INVALID`, whose check reached no verdict (`ERR`), or whose pac crashed, each naming its seed in `mode=`; and `split.txt`, the queries some seeds answer and others find unsat, which no order may do.
To reproduce a finding, ask pac the query with `--order=random --seed=N`.

The run ends with a line per mode, such as `tool: 62 queries, exact 60/60, valid 60/60, minimal 58/60, reproduced 59/60`: exact answers of those the tool answered, valid answers of those checked, minimal answers of the valid, and, where the check asks it (cargo, npm), reproduced answers of those it was asked of.
Answers the check could not run on (`unchecked`), cyclic resolutions (`cyclic`), npm answers this host's platform excludes (`platform-excluded`), answers the two sides could not be compared on (`uncompared`), the tool's own errors and timeouts and unrecorded baselines are counted apart, and excluded from those fractions.
Each status of pac's other than an answer is counted too (`pac unsat 2`), and still counts against exact where the tool answered.
A query whose worker died is named as missing, and the run then exits non-zero.
Exact compares names for Debian and Alpine, name and version for opam, and edges too for cargo and npm.

## pac's output

Every frontend prints the same shape.
A `root` line comes first where the query names a root package (cargo, npm).
An answer is a `packages (N):` line and N rows under it, each `name version` indented two spaces (Debian's name carries its architecture, `name:arch`; cargo's row ends in its features, `[f,g]`).
Sections a flag asks for follow in the same shape: opam's `system packages`, cargo's `parent edges` (`--print-parents`), npm's `node_modules` (`--tree`).
Then `encoded solution: N core nodes (K lookups)`: the solution's N packages of the encoding, and the K packages of the encoding whose dependencies the solve looked up.
Where no answer exists, an `unsatisfiable:` line and PubGrub's explanation take the place of all of these.
Either way the output ends in `loaded: N names, M versions` (with a frontend's own counts after), `parser dropped N declarations` where the parser dropped any, and the `parse` and `solve` times; npm's `parse` includes fetching the packuments the cache lacks.
The shell scripts read the rows through `eval/answer.sh`; cargo's `run_query.py` and npm's `tree.py` read them, with the sections their flags add, for the Python ones.

The exit status, as `pac --help` lists it:

| status | meaning | `pac=` |
|---|---|---|
| 0 | an answer | `ok` |
| 1 | no answer exists | `unsat` |
| 2 | the query or an input is refused, a command-line error included | `refuse` |
| 3 | an index, a file or the registry cannot be read | `io-error` |
| 124 | timeout(1) killed pac | `timeout` |
| other | an internal error | `crash` |

`pac=harness` is the harness failing before pac was asked (cargo's `scale.py`, which exits 126).

A refusal or a read error prints `error:` and its reason on stderr, and nothing on stdout but cargo's and npm's `root` line.

## Validity check

```sh
eval/check.sh <eco> <answer> <out-dir> <query...>
```

The answer is pac's output; the query is what pac was asked, in the words pac took (cargo's is the `Cargo.toml` pac read; npm's may be a `package.json`).
The check writes its files under the out directory and ends in its verdicts:

- `valid=`: `VALID` if the answer is consistent, as the tool would install it: every package's dependencies met (packages nothing needs included), no conflict, one version of a name where the tool allows one; `INVALID` if not; `CYCLIC` for a resolution with a cycle in its install order (Debian and opam), or in its dependency graph outside dev-dependencies, which cargo refuses only after resolving (Cargo); `PLATFORM` for an npm answer that passes every clause but `npm ci`, which refuses it only as `EBADPLATFORM`, a package whose `os`, `cpu` or `libc` excludes this host, and takes it with that check alone skipped (`npm ci --force`); the line's `resolver=` says whether npm's resolver, the check skipped too, gives exactly the same packages; `ERR` if the check could not run to a verdict (a timeout, a dead shim, a broken tool root).
- `minimal=`: `yes` if the tool, left to settle the answer for the query alone, would keep it as it stands; `no` if it would remove or swap something. Only for `VALID` answers; the core calculus asks a resolution for no minimality, so a non-minimal answer is never an error.
- `reproduced=`: for cargo and npm, whose answer is a lockfile, `yes` if the tool keeps it as its own lock, as the table gives it per ecosystem; `no` if it would repair it by its own rules. Only for `VALID` answers, and never an error, since a tool's lock repairs by its preferences: cargo does not even keep its own fresh lock where a crate declares one package twice with overlapping ranges. `-` elsewhere, or where the question could not be asked (a dead proxy). npm's asks less than its `minimal=`, so there `minimal=yes` implies `reproduced=yes`.

| ecosystem | valid | minimal | reproduced |
|---|---|---|---|
| Debian | `apt-get check` and `install <query>` on the answer as the dpkg status | `apt-get autoremove`, the query the only root | - |
| Alpine | `apk fix` with the whole answer and the query as the world, and apk's rule for a bare provides without `k:` (its owner must be named by the query or by a package of the answer) | `apk fix` with the query alone as the world | - |
| opam | `opam install <query>` and `upgrade --fixup` on the answer as the switch state | the same fixup told to remove what it can | - |
| cargo | `consistent.py`, from the index rows and the query's manifest alone, citing cargo 0.100's source: every package on an index row cargo can read; every active declaration of every package in the answer (dev ones only the root's) met by the version the answer gives it; features existing, none including itself, and unified per package as cargo's resolver unifies them, the root's all enabled; no cycle through normal or build edges; one version per semver compatibility class; one package per `links` | every package and edge reached through an active declaration | `cargo update --workspace --locked` keeps our `Cargo.lock` |
| npm | `npm ci` accepts our lock; `npm ls --all` finds no edge invalid or missing; no `ERESOLVE overriding peer dependency`; every edge lands on the package its manifest names, and a package nothing reaches has its dependencies met; and `relation.py`: every edge of the answer resolves, from where its requirer sits in the lock (a peer from where its declarer sits), to the copy the answer chose, and every dependency and peer has one. A cycle of copies is closed with a link, as npm closes one | npm's relock changes nothing | npm's relock changes nothing but pruning what nothing reaches |

npm's validity is judged on the lock `mklock.py` builds, and `relation.py` catches any edge of the answer that lock does not hold.
A declarer whose own declarers need another provider of a name it peers on is the one case known to need care: they must sit above the directory holding its peer.
Where that directory is the root's own, nothing is above it, no tree holds the answer, and it is `INVALID`.
Below the root, where no directory above takes them, two counts may show that no tree holds the answer either, and it is `INVALID`: the root's dependencies sit in its own `node_modules`, but a chain of such declarers below one needs a level each; and a copy the root reaches along d dependencies has d levels above its own `node_modules` for the different providers its declarers need.
Otherwise `mklock.py` searches for a tree, nesting copies deeper, and uses one only if `relation.py` holds it.
What neither settles within `MKLOCK_TRIES` placements (default 64) or `MKLOCK_SECONDS` (default 300) is `ERR`.

`controls.sh` runs the check on small hand-written answers, each of which must get the verdicts it names; npm takes `PORT` for its shim, and cargo for its proxy.
npm's also poses answers under the shared reading, and answers to `berry.sh`, against `berryreg.py` on `BPORT` (default `PORT` + 100):

```sh
eval/debian/controls.sh /tmp/controls/debian
```

opam's `filters.sh` asks opam and pac the same queries over a repository of one package per construct of the filter language, and fails where they differ other than as its `differ` table says:

```sh
nix develop ./nix -c eval/opam/filters.sh _build/default/bin/main.exe /tmp/filters
```

### npm's shared reading

`READING=shared eval/npm/scale.sh ...` asks pac with `--reading=shared`, which reads manifests as npm and Yarn Berry both do, so that an answer is one both accept, and the npm check then reads them that way too (`shared.py`).
Yarn Berry's built-in packageExtensions (`lib/npm/berry-extensions.json`, which pac reads too) add the dependencies and peers a manifest lacks, and a package that depends and peers on one name holds its own copy there only where its depender offers none, the name being a dependency where the answer gives the package a copy and a peer where it does not.
`valid=` then says that npm takes the answer as that reading has it; `minimal=` and `reproduced=` ask npm's relock as before, which knows nothing of the extensions and prunes what only they add.

Whether Yarn Berry takes the answers too is a second check, run over a finished run:

```sh
eval/npm/berryall.sh <run-dir> <port>
eval/npm/berryownall.sh <run-dir> <port>
```

`berryall.sh` runs `berry.sh` on every answer, P at a time, against `berryreg.py`, a registry over the run's snapshot farm on the port given, and writes `berry.txt`, a line per answer ending in `berry=`:

- `VALID`: `berrylock.py` writes the answer as a Berry project, whose first install, a pin per package of the answer, locks every version it uses; the lock patched so that each descriptor (a directory key and its spec as written) resolves as the answer resolves it, an install keeps it so; `yarn install --immutable --check-resolutions` accepts it; `yarn explain peer-requirements` marks no requirement unmet; no descriptor resolves two ways; no row puts a copy where no manifest asks for one; and under PnP every row loads the copy it names and every peer the copy it is offered (`berryprobe.cjs`), a peer the answer leaves open that PnP's fallback fills and a package disabled for another os or cpu counted apart.
- `INVALID`: any of these fails.
- `ERR`: an install failed, or a step reached no verdict.

`berryownall.sh` asks Yarn Berry its own answer to each query (`berryown.py`) and writes `berryown.txt`, a line per answer: packages and dependency edges ours and Berry's hold, and `exact=yes` where they agree on all of them (peers aside, which Berry's lock does not record).
Both refuse a run that was not made with `READING=shared`, and a Yarn other than the 4.18.1 `nix/flake.lock` pins, whose packageExtensions the list is.

### npm's placement reading

`READING=placement eval/npm/scale.sh ...` asks pac with `--reading=placement --depth $DEPTH` (default 8), which reads manifests as `--reading=npm` does, but keeps a peer's `npm:` alias, and answers npm's `node_modules` layout itself: a `packages` row per occupied directory, `node_modules/a/node_modules/b b@1.2.3`, the lock's own path and the registry package there.
There is no placement to search for, so the check is npm's own commands on that layout as the lock (`place.sh`, sourced by `scale.sh`):

- `lockgen.py` copies each row into a `package-lock.json` entry from the snapshot packument, placing nothing; an entry whose manifest bundles dependencies makes the answer `ERR`, as npm installs those from the tarball whatever the lock says.
- `layout-check.sh` is `VALID` when `npm ci --dry-run` accepts the lock, `npm ls --all --package-lock-only` finds no edge invalid or missing, npm overrides no peer, every edge lands on the package its manifest names (`lockname.py`), and `resolve.js`, which lays the lock out as directories and `require.resolve`s every edge of every entry from its depender's, finds each in range, no peer in its declarer's own `node_modules`, and nothing missing but an optional edge; `PLATFORM` when all of that holds but `npm ci`, which refuses only as `EBADPLATFORM` and takes the lock under `--force`.
- `minimal=` and `reproduced=` are `-`: the answer is already a lock.
- `corr=` is `exact` when the layout is npm's own lock path for path (`layout_cmp.py`); the `cmp=` field also scores the resolution relation `edges.py` reads off both locks.

`controls.sh` poses layouts to `layout-check.sh` too, the `lay-` cases.

## Regression set

`eval/<eco>/queries.txt` lists the queries, one per line in the tool's command-line syntax, flags included (cargo's name a crate).
`eval/<eco>/baseline/` holds the tool's answer to each, or an empty `.absent` file where it refused.
npm's queries are pinned to the versions in `baseline/roots.txt`.

`--regress` compares against the recorded answers instead of asking the tool; the validity check still runs.

```sh
eval/debian/scale.sh --regress _build/default/bin/main.exe /tmp/regress/debian
eval/opam/scale.sh --regress _build/default/bin/main.exe /tmp/regress/opam
eval/alpine/scale.sh --regress _build/default/bin/main.exe /tmp/regress/alpine
eval/cargo/scale.sh --regress _build/default/bin/main.exe /tmp/regress/cargo
eval/npm/scale.sh --regress _build/default/bin/main.exe /tmp/regress/npm
```

`--record` asks the tool and writes its answers into `baseline/`. Record all ecosystems or none.
Only an answer or a refusal is recorded; a tool that fails otherwise, or times out, leaves the baseline as it was, with a warning.
Cargo records nothing and refuses `--record`; its `--regress` asks cargo afresh.

```sh
eval/debian/scale.sh --record _build/default/bin/main.exe /tmp/record/debian
```

## At scale

With neither flag, `scale.sh` asks the tool over every package in the index (cargo: a seeded sample of 3000 crates), or over a queries file, one per line, optionally prefixed by a pool name and a tab.

```sh
MODES=pubgrub eval/alpine/scale.sh _build/default/bin/main.exe /tmp/scale/alpine
MODES=tool P=32 eval/debian/scale.sh _build/default/bin/main.exe /tmp/scale/debian
eval/opam/scale.sh _build/default/bin/main.exe /tmp/scale/opam-test <(ls repos/opam-repository/packages | sed 's/^/--with-test /')
python3 eval/cargo/scale.py targets 20260923 150 > /tmp/pools.txt && eval/cargo/scale.sh _build/default/bin/main.exe /tmp/scale/cargo /tmp/pools.txt
node eval/npm/queries.js repos/npm targeted > /tmp/ranges.txt && eval/npm/scale.sh _build/default/bin/main.exe /tmp/scale/npm /tmp/ranges.txt
```

opam is asked about Debian 12 on x86_64, pac's default platform, through the global variables of the root `eval/opam/setup.sh` builds.
`PLATFORM=<var=value,...>` asks both sides about another (`eval/opam/platform.sh`): `setup.sh` pins it into the root, and pac is handed, as `--environment`, what that root holds. `--regress` and `--record` refuse it, the baselines being of the default.

Cargo's sample is seeded by `SEED`, 20260923 by default, the sample the development ran on; 20260927 draws the held-out one, of the same size and by the same method.
`CARGO_INDEX` points both sides at another index, which must be one `eval/SNAPSHOTS` records, such as its held-out row:

```sh
SEED=20260927 eval/cargo/scale.sh _build/default/bin/main.exe /tmp/scale/cargo-heldout
CARGO_INDEX=/path/to/held-out/crates.io-index SEED=20260927 eval/cargo/scale.sh _build/default/bin/main.exe /tmp/scale/cargo-new
```

## Results

The run directory gets `results.txt`, one line per query and mode, and raw answers under `out/`, `<key>.<mode>.*` for pac's and the check's, `<key>.*` for the tool's:

```
query= mode= pac= tool= corr= valid= minimal= reproduced= oo= to= wall= pin= parse= solve= core= lookups= names= versions= answer=
```

`pac` is pac's exit status, as the table above names it.
`corr` is `exact`, `diff`, `ERR` where the two answers could not be compared, or `-` where a side gave none.
`tool` is `ok`, `refuse` (the tool says the query has no answer), `error` (it failed otherwise), `timeout` or, under `--regress`, `unrecorded`.
`oo` and `to` count packages only in ours and only in the tool's.
`pin` is pac asked for the tool's own answer, where the tool answered (Alpine and opam; `-` elsewhere): `ok`, `unsat`, or no verdict.
`parse`, `solve`, `core`, `lookups`, `names` and `versions` are pac's own lines, `parse` and `solve` in seconds, `encoded solution: N core nodes (K lookups)` and `loaded: N names, M versions`, `-` where pac printed none.
`answer` is a hash of pac's answer, those lines left out, so that two modes or seeds answering alike share it; a fuzz run's summary counts the distinct answers per query.
Extra fields: opam `mccs`; npm `twall` (the tool's wall time, `-` under `--regress`), `closed`, `nodes`, `edges`; cargo `kept`, `identical`.

`eval/<eco>/triage.py <run-dir>` sorts queries into classes, per mode and per pool, and shows `minimal` and `reproduced` apart, the latter marking the answers that are the tool's own; npm's also groups invalid answers by the clauses they fail, and cargo's by what `consistent.py` found first:

| class | meaning |
|---|---|
| `exact` | same set, and the tool accepts ours |
| `preference-gap` | sets differ, and the tool accepts ours; pac asked for the tool's answer gives one, where a pin ran |
| `instance-gap` | the tool's answer is not a resolution of our instance: pac refuses it when pinned |
| `unconfirmed` | we refuse, the tool answers, and no pin says whether its answer is a resolution of our instance |
| `invalid` | the check finds ours inconsistent, whatever the tool's own answer |
| `exact-invalid` | the check finds inconsistent an answer matching the tool's own: suspect the check |
| `post-resolution` | ours is a resolution the tool cannot install (install-order cycle, opam and Debian; dependency-graph cycle, Cargo) |
| `post-resolution-diff` | the same, but the tool answers otherwise and installs its own answer: a divergence |
| `platform-excluded` | npm takes ours but for its install-time platform check: `npm ci` refuses it only as EBADPLATFORM, and takes it with that check alone skipped (`--force`); npm's resolver, the check skipped too, gives exactly our packages for 166/166 of the final run's names and targeted queries in the tool's order (`valid=PLATFORM`) |
| `tool-declines` | we answer, the tool refuses, and it accepts ours |
| `both-refuse` | neither answers |
| `pac-timeout`, `pac-crash`, `pac-refuse`, `pac-io-error`, `tool-timeout`, `tool-error` | a side gave no verdict |
| `harness-error` | the harness could not ask pac, or pac refuses an input the tool errs on: both reject what the harness wrote |
| `unchecked` | we answer, but the check, the comparison, or the pin that would say which gap, could not run |
| `unrecorded` | `--regress` found no recorded answer |

The paper's figures and tables come from `eval/paper/figures.py`, which reads the run directories its conf files name:

```sh
eval/paper/figures.py eval/paper/sources.conf eval/paper/level2.conf <out-dir> [--pdf]
```

A later conf's lines replace an earlier's, so `sources.conf` comes first and `level2.conf`, the regression runs on the current binary, over it.
`level2.conf` alone lacks the rows only `sources.conf` holds, and figures.py refuses it.

## Benchmarks

```sh
RUN=/tmp/bench STRAT=/tmp/strat eval/bench.sh info floor debian debian-cold debian-first alpine alpine-cold alpine-first opam opam-cold opam-first cargo cargo-cold cargo-first npm npm-cold npm-first npm-shared npm-shared-cold npm-shared-first npm-placement npm-placement-cold npm-placement-first outliers
FOREIGN=<dir>/Packages.i386 RUN=/tmp/bench STRAT=/tmp/strat eval/bench.sh debian-ma debian-ma-cold debian-ma-first
python3 eval/bench/summary.py /tmp/bench
```

`bench.sh` times pac in each order, `pac-tool` and `pac-pubgrub`, against the tool, one measured process at a time, each asked as `scale.sh` asks it.
opam's steps also time `opam-mccs`, the same command with `--solver=builtin-mccs+glpk`, opam's default solver, set beside builtin-0install.
npm's measured rounds run `--offline`, from the cache its warm-up filled, as pac reads the snapshot from disk; only a first run, below, does not.
Per query, a warm-up round and then `REPS` (default 5) measured rounds, each running every variant once.
A cold step instead runs each variant once, from nothing in RAM: before each run, `sync` and then `echo 3 | sudo -n /run/current-system/sw/bin/tee /proc/sys/vm/drop_caches` (`TEE` names another `tee`) drop the page cache and the dentry and inode caches, system-wide, so run it with nothing else of yours running; without that sudo rule a cold step logs why and is not run.
Every step has two, alike for both sides:

| step | persistent caches | before each run |
|---|---|---|
| `<step>-cold`, a cold start | on disk | the same command runs once, as rep 0, a warm-up the tables leave out, to fill them |
| `<step>-first`, a first run | deleted | nothing: each side parses from scratch and writes its cache |

The persistent caches are these; a first run deletes them, and nothing else:

| ecosystem | pac's | the tool's |
|---|---|---|
| Debian | `--cache` | apt's `pkgcache.bin` and `srcpkgcache.bin` |
| Alpine | none | none: apk re-reads `APKINDEX.tar.gz` every run, and its root's `var/cache/apk` stays empty |
| opam | none | `repo/state-*.cache` |
| Cargo | `--cache` | `registry/index` under `CARGO_HOME` |
| npm | none: its `--cache` is the snapshot, which it only reads | npm's `--cache` |

So an Alpine first run is a cold start without the warm-up before it, which leaves nothing behind: the two measure the same thing.
An npm first run has no cache to answer `--offline` from, so npm asks the shim, which serves the snapshot from disk; both sides then read the same bytes cold, npm over HTTP.

pac's Debian and Cargo runs pass `--cache` a directory of the run's rather than pac's default, the user's cache, one per step, that the warm-up round fills; `PAC_CACHE` names another directory for the warm steps, and `PAC_CACHE=` passes `--no-cache` in every step, here and in `eval/debian/scale.sh`, whose default is `<run-dir>/pac-cache`.
A cold step keeps its own caches in `$RUN/<step>/`, pac's and, for npm, npm's, so a warm step's are never touched.

`debian-ma` and its two cold modes are Debian with i386 a foreign architecture, as `FOREIGN` asks `eval/debian/scale.sh` (see Ecosystem notes): `FOREIGN` names the i386 index, which must be the one `eval/SNAPSHOTS` records; apt's root, `$RUN/aptroot-ma`, holds both indexes; and pac reads the two as one file, `$RUN/debian-ma/Packages`, amd64's first, with `--native amd64`. Its sets are Debian's regression set, asked with i386 configured, and `STRAT/debian-ma.q`.
Wall is taken around GNU time, whose `%M` is the RSS, and pac's `parse` and `solve` lines are kept beside it.
`PIN` is a command prefix both run under, by default `taskset -c 42`, a core of iphito's NUMA node 0 that serves no device interrupt, whose memory first touch then takes from that node; `PIN=` runs unpinned. `floor` measures GNU time's own start-up under it.
No query starts at a load average of `LOADSTART` (2.5) or more, and one whose rounds end at `LOADMAX` (3.5) or more is measured again.
A killed run resumes where it stopped: rerun the same line.
`CAP` bounds each run (default none); `PORT` and `NPORT` are cargo's proxy and npm's shim.

The queries are the sets `SETS` names (default both): `regress`, the regression set, and `strat`, where `STRAT` holds `<eco>.q`, a stratified draw from a finished run: the queries pac in the tool's order and the tool both answered, the regression set left out, in ten strata by the size of pac's answer, `K` (default 5) drawn from each.

```sh
python3 eval/bench/stratify.py debian /tmp/scale/debian 20260927 > /tmp/strat/debian.q
python3 eval/bench/stratify.py debian /tmp/scale/debian-ma-sample 20260927 > /tmp/strat/debian-ma.q
```

`debian-ma.q` is drawn from a run over `multiarch.py`'s `sample`, i386 packages as `pkg:i386`.

`eval/bench/outliers.txt` names the queries too slow for the rounds; their steps leave them out, cold modes too, and the `outliers` step measures them `OREPS` (3) times under `OCAP` (1800 s).
Rows land in `$RUN/res/<step>/<set>/<query>.csv`; `summary.py` gathers them into `bench.csv` and prints, per step and set, each query's median wall and IQR, parse and solve, RSS, and pac's time over the tool's, with the geometric mean of those ratios, its 95% bootstrap interval (the queries resampled 10,000 times, seeded, so a table regenerates alike), and how many queries pac was faster on; for opam, against mccs too; and last, those means for every step in one table, the cold modes beside the warm rounds.
`bench.csv` holds that mean and interval too, a row per step, set and pac variant with `rep=gm` and `ratio_gm`, `ci_lo` and `ci_hi`; against mccs, the row's variant is `pac-tool/opam-mccs` or `pac-pubgrub/opam-mccs`.

## Reproducing the thesis's numbers

From a checkout of the commit to evaluate:

```sh
eval/paper/run/all.sh <base-dir>
```

It needs:

- the snapshots `eval/SNAPSHOTS` records: `repos/`, the held-out crates.io index and the i386 index;
- the fuzz samples and the multi-arch query files the runs ask;
- nix, for `nix develop ./nix`, which each step enters itself, and `./nix#paper` for figures.py;
- an opam switch to build pac in;
- the sudo rule for `drop_caches` (Benchmarks, above);
- an otherwise idle machine for the benchmark.

`eval/paper/run/env.sh` sets every path and parameter: `P`, ports, seeds, `FUZZ`, timeouts, `REPS` and `PIN`.
Each path defaults to iphito's; set it in the environment to run elsewhere.

The steps, in order, each a script beside `all.sh`:

1. `<base-dir>/tree`, the commit's files (`git archive`), with `repos` linked to the snapshots.
2. `build.sh`: pac built, `@runtest` in a fresh copy of the tree with dune's cache disabled, a cram test made wrong that must then fail, and `@axioms`.
3. `prep.sh`: the queries files.
4. `regress.sh`: each `controls.sh`, and each regression set under `--regress`.
5. `laneA.sh` to `laneD.sh` at once: the runs at scale and the fuzz runs, Debian; Alpine and Cargo; npm in its three readings; opam. Each pac timeout of a run at scale is asked again at 3600 s.
6. `post.sh`: mccs over the opam run, once step 5 is done and the machine otherwise idle.
7. `bench.sh`: the stratified draws and every `bench.sh` step.
8. `triage.sh`: each `triage.py`, the index totals, and the in-text numbers in `tables/exhibits.txt`.
9. figures.py `--thesis`, over a conf `all.sh` writes from the base directory and the commit.
10. `archive.sh`: the run directories, the benchmark's and the rest of the base directory as zstd tarballs in `archive/`, with `SHA256SUMS` and the snapshots' identifiers recomputed.

A step that finished leaves `<step>.done` in the base directory, and is skipped when the line is rerun; a killed `scale.sh` run resumes.
Each command's output is in `runs/<name>.log`, and its wall time and exit status in `times.tsv`.
`DRY_RUN=1` prints each command instead of running it.

The last run took about 16 hours on iphito, 8 h 45 min of it step 5 and 6 h 47 min the benchmark.
figures.py's output is in `<base-dir>/figs`, `provenance.md` among it.

## Ecosystem notes

- Debian: `FOREIGN=<dir>/Packages.i386 eval/debian/scale.sh ...` adds i386 as a foreign architecture, amd64 staying native, with an index `eval/SNAPSHOTS` records as `foreign/debian/Packages.i386`. apt's root holds it as a second flat repository, and `APT::Architectures` lists i386 after amd64, as `dpkg --add-architecture i386` would. pac and the check read the two indexes as one file, `<run-dir>/Packages`, amd64's first: pac takes one Packages file, and reads several as their stanzas in turn. Both answers name a foreign package `name:i386`; the check installs rows at either architecture. `eval/debian/multiarch.py` draws the queries, seeded: `targeted`, pools whose answers turn on a choice across architectures (a Multi-Arch: same library at one or both, a Multi-Arch: foreign tool, an `:any` dependency, an Architecture: all one, an explicit qualifier), and `sample`, i386 packages as `pkg:i386`:

  ```sh
  F=<dir>/Packages.i386
  python3 eval/debian/multiarch.py repos/debian/Packages $F 20260929 targeted > /tmp/ma.txt
  FOREIGN=$F eval/debian/scale.sh _build/default/bin/main.exe /tmp/scale/debian-ma /tmp/ma.txt
  ```

- npm: queries are also split by `closed`, whether neither side asked for a name the snapshot lacks. Edges are scored with `edges.py --peer-parent`. `FILL=1` runs `scale.sh` as the pass that closes the snapshot, fetching each miss into the run's farm; `eval/npm/close.sh <pac-exe> <work-dir>` runs that pass over every query (the listed names, the targeted ranges and the regression set) in all three readings at once, `PORT` to `PORT`+2 their shims, copies what the farms fetched into `repos/npm`, and repeats until a pass fetches nothing, ending in the hash `eval/SNAPSHOTS` then records. `READING=shared` asks pac with `--reading=shared` (default `READING=npm`, `--reading=npm`), and the check then reads the manifests as pac did; the run's parameters record it, so a run resumes only in the reading it started in. `READING=placement` is the placement reading above, whose lines carry `cmp` and the check's `why` instead of `nodes` and `edges`.
- `eval/opam/mccs.sh <run-dir>` asks builtin-mccs+glpk, opam's default solver, every query of a finished opam run and writes `mccs.txt`: whether its answer is pac's in each order. That is divergence from an optimising solver, not correspondence, which is 0install's. `--accept <n> <seed>` then asks 0install, for n of the queries where mccs and pac differ, whether it takes mccs's answer as it stands (`mccs-accept.txt`).
- `eval/alpine/pin.sh <run-dir>` counts a run's divergent queries pac answers exactly as apk does once every package of apk's answer is in the world. `eval/npm/pin.sh <run-dir>` re-asks a run's divergent queries with npm's picks forced. Both separate preference gaps from instance gaps.
- `eval/cargo/features.py <crate>...` compares feature sets with `cargo metadata`, with `sparse_proxy.py` serving on `PORT` (default 8991). It is not part of the scale run because it downloads crate sources.
