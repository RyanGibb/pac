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
pkg l6 'available: "true" | nosuch'
pkg l7 'available: !("false" & nosuch)'
pkg l8 'available: os = "linux" | nosuch'
pkg b1 'available: build'
pkg b2 'conflicts: ["a" {build}]' 'depends: ["a"]'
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
pkg t7 'depends: ["a" {build & post}]'
pkg t8 'depends: ["a" {"true" & "true"}]'
pkg t9 'depends: ["a" {build & post & >= "1"}]'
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
# a value's own type: name and the platform are strings, which absorb
# nothing even when they read true, and with-test is a Boolean
pkg true 'available: name | nosuch'
pkg false 'available: !(name & nosuch)'
pkg w1 'depends: ["a" {with-test | nosuch}]'
pkg w2 'depends: ["a" {!(with-test & nosuch)}]'
# asked in a repository of its own whose os-version is the string true, as
# `opam var` makes it
pkg s1 'available: os-version | nosuch'
pkg s2 'available: os-version'
pkg s3 'depends: ["a" {os-version | nosuch}]'
pkg s4 'depexts: [["sys-s"] {os-version | nosuch}]'
pkg s5 'available: !(os-version = "true" & nosuch)'
osv=(s1 s2 s3 s4 s5)
# pinned, which opam leaves undefined in these fields
pkg p1 'depends: ["a" {!pinned}]'
queries+=("--with-test e3" "--with-test w1")

declare -A differ=(
  [v15]='opam stops on every query; outside the model'
  [t7]='opam drops a conjunction of filters its partial pass leaves unbound'
  [t8]='opam drops a conjunction of filters its partial pass leaves strings'
  [i6]='opam stops on every query; outside the model'
  [i7]='opam stops on every query; outside the model'
)

repo() {  # <dir> <platform> <name>...: a and b, and the named packages
  local R=$1 P=$2 n p; shift 2
  rm -rf "$R"; mkdir -p "$R/packages"
  echo 'opam-version: "2.0"' > "$R/repo"
  for n in a.1 a.2 b.1 $(printf '%s.1 ' "$@"); do
    p=$R/packages/${n%%.*}/$n; mkdir -p "$p"
    { echo 'opam-version: "2.0"'; [ -z "${fields[${n%%.*}]:-}" ] ||
        printf '%s\n' "${fields[${n%%.*}]}"; } | sed '/^$/d' > "$p/opam"
  done
  PLATFORM=$P REPO=$R bash "$S/setup.sh" "$R.root" > "$R.setup.log" 2>&1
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

pac_answer() {  # <query words...>, under the root's platform $P
  local p
  p=$("$X" opam --opam-version "$(opam --version)" ${P:+--environment "$P"} \
        "$R" "$@" 2>&1)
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
  case " ${alone[*]} ${osv[*]} " in *" $n "*) ;; *) shared+=("$n") ;; esac
done
R=$T/repo P=
repo "$R" "$P" "${shared[@]}" ||
  { echo "setup failed, see $R.setup.log"; exit 1; }
export OPAMROOT=$R.root
for q in "${queries[@]}"; do
  case " ${alone[*]} ${osv[*]} " in *" $q "*) ;; *) ask "$q" ;; esac
done
for n in "${alone[@]}"; do
  R=$T/repo-$n
  repo "$R" "$P" "$n" || { echo "setup failed, see $R.setup.log"; exit 1; }
  OPAMROOT=$R.root ask "$n"
done
R=$T/repo-osv P=os-version=true
repo "$R" "$P" "${osv[@]}" || { echo "setup failed, see $R.setup.log"; exit 1; }
for n in "${osv[@]}"; do OPAMROOT=$R.root ask "$n"; done
echo "$n_differ differ"
exit $bad
