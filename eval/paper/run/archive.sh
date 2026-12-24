#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
A=$BASE/archive

ids() {
  echo "# ids of the snapshots the runs read, recomputed at archive time"
  (cd "$TREE/repos" &&
    { [ "$NPM_HELDOUT" != 1 ] ||
      echo "repos/npm $(cd npm && find . -type f -printf '%P\n' | LC_ALL=C sort | tr '\n' '\0' | xargs -0 sha256sum | awk '{print $1}' | LC_ALL=C sort | sha256sum | cut -d' ' -f1)"; } &&
    sha256sum debian/Packages alpine/APKINDEX | awk '{print "repos/" $2, $1}' &&
    echo "repos/opam-repository $(git -C opam-repository rev-parse HEAD) $(git -C opam-repository status --porcelain | wc -l) dirty" &&
    echo "repos/crates.io-index $(git -C crates.io-index rev-parse HEAD) $(git -C crates.io-index status --porcelain | wc -l) dirty")
  [ "$NPM_HELDOUT" != 1 ] || echo "held-out/crates.io-index $(git -C "$HELDOUT_INDEX" rev-parse HEAD)"
  echo "foreign/debian/Packages.i386 $(sha256sum "$I386_INDEX" | cut -d' ' -f1)"
  echo "pac.exe $(sha256sum "$X" | cut -d' ' -f1)"
}

sums() { (cd "$A" && sha256sum -- *.tar.zst); }

entries() {
  tar -tf "$A/runs.tar.zst" -I zstd | wc -l
  (cd "$BASE" && find runs | wc -l)
}

log "archive start"
run mkdir -p "$A"
run cp "$TREE/eval/SNAPSHOTS" "$A/SNAPSHOTS"
run cp "$BASE/versions.txt" "$BASE/commit" "$A/"
run -o "$A/snapshot-ids.txt" ids
run tar -C "$BASE" -I "$ZSTD" -cf "$A/runs.tar.zst" runs
run tar -C "$BASE" -I "$ZSTD" -cf "$A/bench.tar.zst" bench bench-strat
run tar -C "$BASE" -I "$ZSTD" -cf "$A/meta.tar.zst" tables exhibits figs figures.conf lanes.log times.tsv versions.txt \
  commit pac.exe pac.sha256 prep.txt canary.orig ps-before-bench.txt ps-after-bench.txt
run -o "$A/SHA256SUMS" sums
run -o "$A/runs.entries" entries
run -o "$A/sizes.txt" du -sh "$A"/*
finish archive
