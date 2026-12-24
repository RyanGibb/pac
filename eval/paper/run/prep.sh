#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
F=$(dirname "$FUZZ_SAMPLES")
qs="cargo-targets.q npm-targeted.q opam-wt.q"
[ "$NPM_HELDOUT" = 1 ] || qs="cargo-targets.q opam-wt.q"

with_test() { ls repos/opam-repository/packages | sed 's/^/--with-test /'; }

# the three query files made here must be those the fuzz samples' run used
compare() {
  {
    sha256sum "$R"/samples/*.q $(for f in $qs; do echo "$R/$f"; done)
    for f in $qs; do
      cmp -s "$R/$f" "$F/$f" && echo "$f: equal to $F's" || echo "$f: DIFFERS from $F's"
    done
    for f in "$FUZZ_SAMPLES"/*.q; do cmp -s "$f" "$R/samples/${f##*/}" && echo "samples/${f##*/}: copied, equal"; done
  } 2>&1
}

log "prep start"
run mkdir -p "$R/samples"
run cp -p "$FUZZ_SAMPLES"/*.q "$R/samples/"
run cp -p "$MULTIARCH_QUERIES/targeted.q" "$R/samples/ma-targeted.q"
run cp -p "$MULTIARCH_QUERIES/sample.q" "$R/samples/ma-sample.q"
run -o "$R/cargo-targets.q" nd python3 eval/cargo/scale.py targets "$SEED_SAMPLE" "$CARGO_TARGETS"
[ "$NPM_HELDOUT" != 1 ] || run -o "$R/npm-targeted.q" nd node eval/npm/queries.js repos/npm targeted
run -o "$R/opam-wt.q" with_test
run -o "$BASE/prep.txt" compare
finish prep
