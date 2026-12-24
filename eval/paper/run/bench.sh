#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
B=$BASE/bench STRAT=$BASE/bench-strat

machine() {
  date -u; uptime
  pgrep -u "$(id -un)" -af 'dune|rocq|pac|taskset'
  ps -eo user,pid,pcpu,etime,args --sort=-pcpu | head -25
}

log "bench start"
run mkdir -p "$B" "$STRAT"
ecos="debian alpine opam cargo npm" npm="npm npm-cold npm-first npm-shared npm-shared-cold npm-shared-first
  npm-placement npm-placement-cold npm-placement-first"
[ "$NPM_HELDOUT" = 1 ] || ecos="debian alpine opam cargo" npm=
for e in $ecos; do
  [ -s "$STRAT/$e.q" ] || run -o "$STRAT/$e.q" nd python3 eval/bench/stratify.py $e "$R/full-$e" "$SEED_STRAT"
done
[ -s "$STRAT/debian-ma.q" ] || run -o "$STRAT/debian-ma.q" nd python3 eval/bench/stratify.py debian "$R/ma-sample-debian" "$SEED_STRAT"
run -o "$BASE/ps-before-bench.txt" machine
st bench env FOREIGN=$I386_INDEX RUN=$B PAC=$X STRAT=$STRAT REPS=$REPS LOADSTART=$LOADSTART LOADMAX=$LOADMAX \
  SETS="regress strat" PIN="$PIN" PORT=$((PORT0 + 521)) NPORT=$((PORT0 + 522)) \
  nix develop ./nix -c bash eval/bench.sh info floor debian debian-cold debian-first debian-ma debian-ma-cold debian-ma-first \
  alpine alpine-cold alpine-first opam opam-cold opam-first cargo cargo-cold cargo-first $npm outliers
run -o "$BASE/ps-after-bench.txt" machine
st bench.summary nd python3 eval/bench/summary.py "$B"
run cp "$R/bench.summary.log" "$B/summary.md"
finish bench
