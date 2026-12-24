#!/usr/bin/env bash
# usage: quick.sh <base-dir>
# The short path: the inputs checked against their MANIFEST; pac built,
# @runtest and @axioms; the regression sets of Debian, Alpine, opam and
# Cargo, in both orders, against their baselines; and the figures and tables
# remade from the stored results, which must come out as stored.
set -u -o pipefail
S="$(cd "$(dirname "$0")" && pwd)"
SRC=$(cd "$S/../../.." && pwd)
. "$S/env.sh" || exit 1
: "${RESULTS:=$BASE/results}"
export RESULTS
R=$BASE/runs X=$PAC_EXE T=$BASE/quick-times.tsv
case $BASE/ in
  "$SRC"/*) echo "$0: $BASE is inside $SRC" >&2; exit 1 ;;
esac
[ ! -e "$TREE" ] ||
  { echo "$0: $TREE exists; remove it to run again" >&2; exit 1; }
mkdir -p "$R" || exit 1

step() {  # <name> <cmd...>
  local t0 rc
  t0=$(date +%s)
  echo "== $1"
  "${@:2}" > "$R/$1.log" 2>&1; rc=$?
  printf '%s\t%s\t%s\n' "$1" $(($(date +%s) - t0)) $rc | tee -a "$T"
  [ $rc = 0 ] ||
    { tail -n 20 "$R/$1.log"; echo "$1 failed: $R/$1.log"; exit 1; }
}

inputs() (
  cd "$INPUTS" && grep -v -e '^#' -e '^git ' MANIFEST | sha256sum -c --quiet &&
    grep '^git ' MANIFEST | while read -r _ c d; do
      [ "$(git -C "$d" rev-parse HEAD)" = "$c" ] &&
        [ -z "$(git -C "$d" status --porcelain)" ] ||
        { echo "$d is not $c, or not clean"; exit 1; }
    done
)

tree() {
  mkdir -p "$TREE" &&
    tar -C "$SRC" --exclude=./_build --exclude=./_opam --exclude=./repos \
      --exclude=./.git -cf - . | tar -C "$TREE" -xf - &&
    ln -s "$REPOS" "$TREE/repos"
}

# the tree is no git checkout, so the flake is given as the whole tree
# with nix/ its directory, which lets it reach ../; its shell is kept as a
# profile, so that the tree, which soon holds _build, is copied in once
shell() {
  nix develop --profile "$BASE/pac-shell" "path:$TREE?dir=nix#pac" -c true
}

dn() {  # <dune args...>
  if [ -n "$SWITCH" ]; then
    (cd "$TREE" && PATH=$SWITCH/bin:$PATH \
      dune build --root . --cache=disabled "$@")
  else
    (cd "$TREE" && nix develop "$BASE/pac-shell" -c \
      dune build --root . --cache=disabled "$@")
  fi
}

build() {
  dn @default && cp "$TREE/_build/default/bin/main.exe" "$X" && chmod u+w "$X"
}

# opam reads sys-ocaml-version off any ocamlc on PATH, so the tools run
# without the directories that hold one
nd() {  # <cmd...>
  local nix d p='' IFS=:
  nix=$(command -v nix) || return 1
  for d in $PATH; do [ -x "$d/ocamlc" ] || p=${p:+$p:}$d; done
  (cd "$TREE" && PATH=$p "$nix" develop ./nix -c "$@")
}

regress() {  # <eco>
  nd env P="$NPROC" PORT=$((PORT0 + 21)) \
    bash eval/$1/scale.sh --regress "$X" "$R/regress-$1" &&
    ! grep -q 'valid=INVALID' "$R/regress-$1/results.txt"
}

figures() {
  nd python3 eval/paper/figures.py "$RESULTS/figures.conf" "$BASE/figs" \
    --thesis --no-npm &&
    diff -r -x provenance.md "$RESULTS/figs" "$BASE/figs"
}

step inputs inputs
step tree tree
[ -n "$SWITCH" ] || step shell shell
step build build
step runtest dn @runtest
step axioms dn @axioms
for e in debian alpine opam cargo; do
  step regress-$e regress $e
  grep -E '^(tool|pubgrub): ' "$R/regress-$e.log" | sed 's/^/  /'
  [ ! -e "$RESULTS/runs/regress-$e.log" ] ||
    grep -E '^(tool|pubgrub): ' "$RESULTS/runs/regress-$e.log" |
    sed "s/^/  $(cat "$RESULTS/commit"): /"
done
step figures figures
echo "figures and tables as stored: $BASE/figs"
