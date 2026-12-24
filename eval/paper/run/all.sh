#!/usr/bin/env bash
set -u -o pipefail
S="$(cd "$(dirname "$0")" && pwd)"
. "$S/env.sh" || exit 1
DRY_RUN=${DRY_RUN:-0}

# the tree is the commit's files alone, so that nothing uncommitted reaches
# a run
if [ ! -d "$TREE" ]; then
  SRC=$(git -C "$S" rev-parse --show-toplevel) && COMMIT=$(git -C "$SRC" rev-parse --short=7 HEAD) || exit 1
  if [ "$DRY_RUN" = 1 ]; then
    echo "== tree"
    echo "git -C $SRC archive $COMMIT | tar -x -C $TREE"
    echo "ln -s $REPOS $TREE/repos"
    echo "echo $COMMIT > $BASE/commit"
  else
    mkdir -p "$TREE" && git -C "$SRC" archive "$COMMIT" | tar -x -C "$TREE" &&
      ln -s "$REPOS" "$TREE/repos" && echo "$COMMIT" > "$BASE/commit" || exit 1
  fi
else
  COMMIT=$(cat "$BASE/commit") || exit 1
fi
. "$S/lib.sh"

step() {  # <script>
  [ -e "$BASE/$1.done" ] && return
  [ "$DRY_RUN" != 1 ] || echo "== $1"
  bash "$S/$1.sh" "$BASE" || exit 1
}

step build
step prep
step regress
lanes="laneA laneB laneC laneD"
[ "$NPM_HELDOUT" = 1 ] || lanes="laneA laneB laneD"
for l in $lanes; do
  if [ "$DRY_RUN" = 1 ]; then step $l; else step $l & fi
done
wait
for l in $lanes; do [ "$DRY_RUN" = 1 ] || [ -e "$BASE/$l.done" ] || exit 1; done
step post
step bench
step triage

conf() {
  echo "current | $COMMIT"
  echo "binary | $X | $COMMIT"
  while read -r kind id run set; do
    case $id in npm*|cargo-heldout|cargo-newindex) [ "$NPM_HELDOUT" = 1 ] || continue ;; esac
    echo "$kind | $id | $R/$run | $set"
  done <<'EOF'
run debian full-debian full
run debian-ma-tgt ma-tgt-debian targeted
run debian-ma-sample ma-sample-debian i386 sample
run alpine full-alpine full
run opam full-opam full
run opam-wt wt-opam full, --with-test
run cargo full-cargo sample
run cargo-tgt tgt-cargo targeted
run cargo-heldout heldout-cargo held-out sample
run cargo-newindex new-cargo held-out index
run npm full-npm names
run npm-shared shared-npm names
run npm-placement place-npm names
run npm-tgt tgt-npm targeted
run npm-shared-tgt shared-tgt-npm targeted
run npm-placement-tgt place-tgt-npm targeted
fuzz debian-reg fuzz-reg-debian regression
fuzz debian fuzz-debian 3000 names
fuzz debian-ma fuzz-reg-debian-ma regression, apt with i386
fuzz alpine-reg fuzz-reg-alpine regression
fuzz alpine fuzz-alpine 2222 worlds
fuzz opam-reg fuzz-reg-opam regression
fuzz opam fuzz-opam 300 names
fuzz cargo-reg fuzz-reg-cargo regression
fuzz cargo fuzz-cargo 300 of the sample
fuzz npm-reg fuzz-reg-npm regression
fuzz npm fuzz-npm 300 names
EOF
  echo "bench | amd64 | $BASE/bench | strat regress"
  echo "bench | debian-ma | $BASE/bench | strat regress"
  echo "totals | $BASE/tables/index-totals.txt"
  echo "causes | $TREE/eval/paper/causes.txt"
}

[ "$DRY_RUN" != 1 ] || { echo "== figures"; conf | sed 's/^/  /'; }
run -o "$BASE/figures.conf" conf
st figures nix develop ./nix#paper -c python3 eval/paper/figures.py "$BASE/figures.conf" "$BASE/figs" --thesis \
  $([ "$NPM_HELDOUT" = 1 ] || echo --no-npm-heldout) || exit 1
[ "$DRY_RUN" = 1 ] || tail -n 1 "$R/figures.log"
step archive
