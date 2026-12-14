#!/usr/bin/env bash
# Differential control for opam's filter language: a synthetic repository
# with one package per construct, each depending on a (versions 1 and 2)
# under it, conflicting with a under it, gated by available: or carrying
# depexts, so the selection, or the system packages reported, shows the
# construct's value.  Each query is asked of opam (the pinned 2.6.1, its
# builtin-0install solver) and of pac, and the answers compared.  Where pac
# is known to differ, the row in [differ] says why; any other difference,
# or a listed row that agrees, fails.
# usage: filters.sh <pac.exe> <scratch-dir>   (inside nix develop ./nix)
set -u
export LC_ALL=C OPAMYES=1 OPAMCOLOR=never OPAMNODEPEXTS=1
S="$(cd "$(dirname "$0")" && pwd)"
X=$(realpath "$1")
T=$(mkdir -p "$2" && cd "$2" && pwd)

declare -A fields=()
declare -a names=() alone=() queries=()
pkg() {  # <name> [opam field...]: <name>.1, queried as <name>
  local n=$1; shift
  names+=("$n"); queries+=("$n")
  fields[$n]=$(for f; do printf '%s\n' "$f"; done)
}

# comparisons between any two operands
pkg c1 'depends: ["a" {os-family = os-distribution}]'
pkg c2 'depends: ["a" {"linux" = os}]'
pkg c3 'depends: ["a" {"1" < "2"}]'
pkg c4 'depends: ["a" {(os = "linux") = "true"}]'
pkg c5 'available: os-family = os-distribution'
pkg c7 'depends: ["a" {os = nosuch}]'
pkg c8 'depends: ["a" {arch != os}]'
pkg c9 'conflicts: ["a" {os-family = os-distribution}]' 'depends: ["a"]'
# ? on any filter
pkg q1 'depends: ["a" {?(os = "linux")}]'
pkg q2 'depends: ["a" {?(nosuch = "x")}]'
pkg q3 'depends: ["a" {!(?nosuch & nosuch != "x")}]'
pkg q4 'available: ?(os = "linux")'
pkg q5 'depends: ["a" {?os}]'
pkg q6 'depends: ["a" {os}]'
pkg q7 'depends: ["a" {?(os & os)}]'
pkg q8 'depends: ["a" {?build}]'
pkg q9 'available: ?(b:enable)'
pkg q10 'depends: ["a" {?(b:enable)}]'
# a literal as a whole filter
pkg l1 'depends: ["a" {"true"}]'
pkg l2 'depends: ["a" {!"x"}]'
pkg l3 'available: "true"'
pkg l4 'conflicts: ["a" {"true"}]' 'depends: ["a"]'
pkg l5 'depends: ["a" {"false" | "true"}]'
# enable
pkg e1 'depends: ["a" {b:enable = "disable"}]'
pkg e2 'available: b:enable = "disable"'
pkg e3 'depends: ["a" {_:with-test}]'
pkg e4 'depends: ["a" {os = "%{b:installed?x:linux}%"}]'
pkg e5 'depends: ["a" {a+b:installed}]'
pkg e6 'depends: ["a" {_:enable = "disable"}]'
pkg e7 'depends: ["a" {enable = "disable"}]'
pkg e8 'conflicts: ["a" {b:enable = "disable"}]' 'depends: ["a"]'
# depexts filters with |
pkg x1 'depexts: [["sys-or"] {os = "macos" | os = "linux"}]'
pkg x2 'depexts: [["sys-no"] {os = "macos" | nosuch}]'
pkg x3 'depexts: [["sys-not"] {!(os = "macos" | os-family = "arch")}]'
# interpolation in filters
pkg i1 'depends: ["a" {os = "%{os}%"}]'
pkg i3 'depends: ["a" {os = "%{nosuch?mac:linux}%"}]'
pkg i4 'depends: ["a" {os = "%{nosuch}%linux"}]'
pkg i5 'available: os = "%{os}%"'
pkg i9 'depends: ["a" {"%{os}%" = "linux"}]'
pkg i10 'depends: ["a" {?"%{nosuch}%"}]'
pkg i11 'available: ?"%{nosuch}%"'
pkg i12 'conflicts: ["a" {os = "%{os}%"}]' 'depends: ["a"]'
pkg i13 'depexts: [["sys-itp"] {os = "%{os}%"}]'
pkg i14 'depends: ["a" {"%{os}%%%" = "linux%"}]'
pkg i15 'depends: ["a" {"%{os}%" = "%{os-family}%"}]'
pkg i20 'depends: ["a" {?"%{nosuch?x:y}%"}]'
pkg e9 'depends: ["a" {"%{b:enable}%" = "disable"}]'
# braces kept as trees
pkg t1 'depends: ["a" {(build & >= "1") | < "1"}]'
pkg t2 'depends: ["a" {os = "linux" | < "2"}]'
pkg t3 'depends: ["a" {os = "macos" | < "2"}]'
pkg t4 'depends: ["a" {nosuch | < "2"}]'
pkg t5 'conflicts: ["a" {os = "macos" | > "1"}]' 'depends: ["a"]'
pkg t6 'conflicts: ["a" {os = "linux" | > "1"}]' 'depends: ["a"]'
# version constraints by a variable
pkg v1 'depends: ["a" {!= opam-version}]'
pkg v2 'depends: ["a" {= nosuch}]'
pkg v3 'depends: ["a" {= nosuch | = "1"}]'
pkg v4 'conflicts: ["a" {!= opam-version}]' 'depends: ["a"]'
pkg v5 'conflicts: ["a" {= nosuch}]' 'depends: ["a"]'
pkg v6 'depends: ["a" {< os-version}]'
pkg v7 'depends: ["a" {= nosuch & >= "1"}]'
pkg v8 'depends: ["a" {(= nosuch | = "1") & >= "1"}]'
pkg v9 'conflicts: ["a" {= nosuch | = "2"}]' 'depends: ["a"]'
pkg v10 'conflicts: ["a" {(= nosuch | = "1") & < "3"}]' 'depends: ["a"]'
pkg v11 'conflicts: ["a" {= nosuch | = nosuch2}]' 'depends: ["a"]'
pkg v12 'conflicts: ["a" {< os-version}]' 'depends: ["a"]'
pkg v13 'depends: ["a" {= version}]'
pkg v14 'depends: ["a" {!(= nosuch) | = "1"}]'
# interpolation in version constraints
pkg i2 'depends: ["a" {= "%{version}%"}]'
pkg i16 'depends: ["a" {< "%{os-version}%"}]'
pkg i17 'conflicts: ["a" {< "%{os-version}%"}]' 'depends: ["a"]'
pkg i18 'depends: ["a" {= "%{nosuch?1:2}%"}]'
pkg i8 'conflicts: ["a" {= "%{nosuch}%"}]' 'depends: ["a"]'
pkg i19 'conflicts: ["a" {= "%{nosuch}%1"}]' 'depends: ["a"]'
# each of these stops opam with a fatal error on every query of its
# repository, so it is asked in a repository of its own
pkg i6 'depends: ["a" {= "%{nosuch}%"}]'
pkg i7 'depends: ["a" {= "%{nosuch}%1"}]'
pkg v15 'conflicts: ["a" {= nosuch & = nosuch2}]' 'depends: ["a"]'
alone=(i6 i7 v15)
queries+=("--with-test e3")

declare -A differ=(
  [c1]='a comparison between two variables is dropped'
  [c5]='a comparison between two variables is dropped'
  [c8]='a comparison between two variables is dropped'
  [c9]='a comparison between two variables is dropped'
  [q1]='? on a filter other than a variable is dropped'
  [q4]='? on a filter other than a variable is dropped'
  [q8]='?build reads build as bound, where opam has it undefined in depends'
  [q9]='enable is read as an unbound variable'
  [l1]='a literal as a whole filter is dropped'
  [l3]='a literal as a whole filter is dropped'
  [l4]='a literal as a whole filter is dropped'
  [l5]='a literal as a whole filter is dropped'
  [e1]='enable is read as an unbound variable'
  [e2]='enable is read as an unbound variable'
  [e6]='enable is read as an unbound variable'
  [e8]='enable is read as an unbound variable'
  [x1]='a depext filter with | is dropped'
  [i1]='interpolation is dropped'
  [i3]='interpolation is dropped'
  [i4]='interpolation is dropped'
  [i5]='interpolation is dropped'
  [i9]='interpolation is dropped'
  [i11]='interpolation is dropped'
  [i12]='interpolation is dropped'
  [i13]='interpolation is dropped'
  [i14]='interpolation is dropped'
  [e4]='interpolation is dropped'
  [v1]='a version constraint by a variable is dropped'
  [v3]='a version constraint by a variable is dropped'
  [v4]='a version constraint by a variable is dropped'
  [v5]='a version constraint by a variable is dropped'
  [v6]='a version constraint by a variable is dropped'
  [v8]='a version constraint by a variable is dropped'
  [v9]='a version constraint by a variable is dropped'
  [v10]='a version constraint by a variable is dropped'
  [v12]='a version constraint by a variable is dropped'
  [v14]='a version constraint by a variable is dropped'
  [v15]='opam stops on every query; outside the model'
  [i2]='interpolation is dropped'
  [i16]='interpolation is dropped'
  [i17]='interpolation is dropped'
  [i18]='interpolation is dropped'
  [i8]='interpolation is dropped'
  [i6]='opam stops on every query; outside the model'
  [i7]='opam stops on every query; outside the model'
  [i20]='interpolation is dropped'
  [e9]='interpolation is dropped'
)

repo() {  # <dir> <name>...: a and b, and the named packages
  local R=$1 n p; shift
  rm -rf "$R"; mkdir -p "$R/packages"
  echo 'opam-version: "2.0"' > "$R/repo"
  for n in a.1 a.2 b.1 $(printf '%s.1 ' "$@"); do
    p=$R/packages/${n%%.*}/$n; mkdir -p "$p"
    { echo 'opam-version: "2.0"'; [ -z "${fields[${n%%.*}]:-}" ] ||
        printf '%s\n' "${fields[${n%%.*}]}"; } | sed '/^$/d' > "$p/opam"
  done
  PLATFORM= REPO=$R bash "$S/setup.sh" "$R.root" > "$R.setup.log" 2>&1
}

# a selection as sorted name.version words, "refused", "fatal" where opam
# stops, or the system packages as "ext: ..." for a package with depexts
has_depexts() {  # <name>
  grep -qs '^depexts' "$R/packages/$1/$1.1/opam"
}

words() { sort | tr '\n' ' ' | sed 's/ $//'; }

opam_answer() {  # <query words...>
  local o
  if has_depexts "${@: -1}"; then
    o=$(opam list --external --switch cmp "${@: -1}" 2>&1) ||
      { echo error; return; }
    echo "ext: $(grep -v '^#' <<< "$o" | tr -s ' ' '\n' | grep . | words)"
    return
  fi
  o=$(opam install "$@" --show-actions --solver=builtin-0install \
        --switch cmp 2>&1)
  if grep -q '^Fatal error' <<< "$o"; then echo fatal
  elif grep -q 'would be performed' <<< "$o"; then
    sed -n 's/^  - install \([^ ]*\) *\([^ ]*\).*/\1.\2/p' <<< "$o" | words
  else echo refused; fi
}

pac_answer() {  # <query words...>
  local p
  p=$("$X" opam --opam-version "$(opam --version)" "$R" "$@" 2>&1)
  if has_depexts "${@: -1}"; then
    echo "ext: $(sed -n '/^system packages/,/^[^ ]/s/^  \([^ ]*\)$/\1/p' \
      <<< "$p" | words)"
    return
  fi
  if grep -q '^packages' <<< "$p"; then
    sed -n '/^packages/,/^[^ ]/s/^  \([^ ]*\) \([^ ]*\)$/\1.\2/p' <<< "$p" |
      words
  else echo refused; fi
}

bad=0 n_differ=0
ask() {  # <query>
  local o p s
  read -ra w <<< "$1"
  o=$(opam_answer "${w[@]}") p=$(pac_answer "${w[@]}")
  if [ "$o" = "$p" ]; then
    s=same
    [ -z "${differ[$1]:-}" ] || { s='SAME, listed as differing'; bad=1; }
  else
    n_differ=$((n_differ + 1))
    s="differ: ${differ[$1]:-UNEXPECTED}"
    [ -n "${differ[$1]:-}" ] || bad=1
  fi
  printf '%-16s opam %-24s pac %-24s %s\n' "[$1]" "$o" "$p" "$s"
}

shared=()
for n in "${names[@]}"; do
  case " ${alone[*]} " in *" $n "*) ;; *) shared+=("$n") ;; esac
done
R=$T/repo
repo "$R" "${shared[@]}" || { echo "setup failed, see $R.setup.log"; exit 1; }
export OPAMROOT=$R.root
for q in "${queries[@]}"; do
  case " ${alone[*]} " in *" $q "*) ;; *) ask "$q" ;; esac
done
for n in "${alone[@]}"; do
  R=$T/repo-$n
  repo "$R" "$n" || { echo "setup failed, see $R.setup.log"; exit 1; }
  OPAMROOT=$R.root ask "$n"
done
echo "$n_differ differ"
exit $bad
