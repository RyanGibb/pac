#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "triage start"
run mkdir -p "$BASE/tables"
for r in full-debian:debian ma-tgt-debian:debian ma-sample-debian:debian full-alpine:alpine full-opam:opam wt-opam:opam \
         full-cargo:cargo tgt-cargo:cargo heldout-cargo:cargo new-cargo:cargo \
         full-npm:npm tgt-npm:npm shared-npm:npm shared-tgt-npm:npm place-npm:npm place-tgt-npm:npm \
         regress-debian:debian regress-debian-ma:debian regress-alpine:alpine regress-opam:opam regress-cargo:cargo \
         regress-npm:npm regress-shared:npm regress-placement:npm; do
  run=${r%%:*} e=${r##*:}
  case $r in *:npm|heldout-cargo:*|new-cargo:*) [ "$NPM_HELDOUT" = 1 ] || continue ;; esac
  run -o "$R/$run.triage" -e "$R/$run.triage.err" nd python3 eval/$e/triage.py "$R/$run"
  log "triage $run rc=$?"
done
run -o "$BASE/tables/index-totals.txt" -e "$BASE/tables/index-totals.err" bash "$S/index-totals.sh" "$BASE"
run bash "$S/exhibits.sh" "$BASE"
finish triage
