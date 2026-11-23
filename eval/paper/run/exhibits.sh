#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
E=$BASE/exhibits; mkdir -p "$E"
cnt() { sed -n 's/^packages (\([0-9]*\)):$/\1/p' "$1"; }
{
echo "# Debian: curl and git, with and without Recommends"
for q in curl git; do
  for rec in "" --no-install-recommends; do
    $X debian --check $rec --native amd64 repos/debian/Packages $q > "$E/debian-$q${rec:-}.out" 2>&1
    a=$(APT_CONFIG=$R/regress-debian/aptroot/etc/apt/apt.conf nd apt-get -s $rec install $q 2> /dev/null | grep -c '^Inst ')
    echo "debian $q ${rec:-with-recommends}: pac $(cnt "$E/debian-$q${rec:-}.out"), apt $a"
  done
done
echo "# Debian: vim, gcc and texlive-full against apt"
for q in vim gcc texlive-full; do
  o=$R/regress-debian/out/$q
  for m in tool pubgrub; do
    echo "debian $q $m: pac $(cnt "$o.$m.out"), apt $(wc -l < "$o.theirs"), only ours $(comm -23 "$o.$m.ours" "$o.theirs" | wc -l), only apt's $(comm -13 "$o.$m.ours" "$o.theirs" | wc -l)"
  done
done
echo "# Debian: self-providing stanzas"
awk -v RS= '{p = ""; pr = ""; n = split($0, L, "\n"); for (i = 1; i <= n; i++) {
      if (L[i] ~ /^Package: /) p = substr(L[i], 10); if (L[i] ~ /^Provides: /) pr = substr(L[i], 11)}
    s++; m = split(pr, P, /, */); for (j = 1; j <= m; j++) {x = P[j]; sub(/ .*/, "", x); if (x == p) {self++; break}}}
    END {print "debian self-providing stanzas: " self+0 " of " s}' repos/debian/Packages
echo "# Alpine: bare provides, with and without k:"
awk -v RS= '{k = 0; o = ""; n = split($0, L, "\n"); for (i = 1; i <= n; i++) {
      if (L[i] ~ /^P:/) o = substr(L[i], 3); if (L[i] ~ /^k:/) k = 1; if (L[i] ~ /^p:/) pl = substr(L[i], 3)}
    m = split(pl, P, " "); for (j = 1; j <= m; j++) if (P[j] !~ /[=<>~]/) {b++; nm[P[j]]++; if (k) bk++; else nk[o " -> " P[j]]}
    pl = ""}
    END {c = 0; for (x in nm) c++; printf "alpine bare provides: %d across %d names, %d with k:, %d without:", b, c, bk, b - bk
         for (x in nk) printf " [%s]", x; print ""}' repos/alpine/APKINDEX
echo "# opam: ocamlfind in each order, and 0install's"
for m in tool pubgrub; do
  $X opam --check --opam-version 2.5.2 --order=$m repos/opam-repository ocamlfind > "$E/opam-ocamlfind.$m.out" 2>&1
  echo "opam ocamlfind $m: $(grep -E '^  (ocamlfind|ocaml|ocaml-variants|ocaml-base-compiler) ' "$E/opam-ocamlfind.$m.out" | tr -s ' ' | tr '\n' ';')"
done
echo "opam ocamlfind 0install (full-opam): $(grep -E '^(ocamlfind|ocaml|ocaml-variants|ocaml-base-compiler)\.' "$R/full-opam/out/ocamlfind.theirs" 2> /dev/null | tr '\n' ';')"
v=$(sed -n 's/^ocamlfind\.\(.*\)$/\1/p' "$R/full-opam/out/ocamlfind.theirs" 2> /dev/null | head -n 1)
if [ -n "$v" ]; then
  $X opam --check --opam-version 2.5.2 --order=pubgrub repos/opam-repository "ocamlfind.$v" > "$E/opam-ocamlfind.pinned.out" 2>&1
  sort "$R/full-opam/out/ocamlfind.theirs" > "$E/0i.sorted"
  rows() { sed -n 's/^  \([^ ]*\) \([^ ]*\)$/\1 \2/p' "$1" | sort; }
  echo "opam ocamlfind.$v pubgrub order: $(cnt "$E/opam-ocamlfind.pinned.out") packages; equal to 0install's: $(cmp -s <(rows "$E/opam-ocamlfind.pinned.out") <(sed 's/\./ /' "$E/0i.sorted" | sort) && echo yes || echo 'no (see exhibits/)')"
fi
echo "# opam: lwt"
for m in tool pubgrub; do echo "opam lwt $m: pac $(cnt "$R/regress-opam/out/lwt.$m.out") packages"; done
echo "# Cargo: syn in tokio's answer"
for m in tool pubgrub; do echo "cargo tokio $m: $(grep -E '^  syn ' "$R/regress-cargo/out/tokio.$m.out" | tr -s ' ' | tr '\n' ';') of $(cnt "$R/regress-cargo/out/tokio.$m.out") packages"; done
echo "# Cargo: tokio at a 1.70 toolchain"
M=$(ls -d "$R"/regress-cargo/out/tokio.pubgrub.manifest)
$X cargo --check repos/crates.io-index "$M/Cargo.toml" --rust-version 1.70.0 --order=pubgrub --debug > "$E/cargo-tokio-1.70.out" 2>&1
echo "cargo tokio --rust-version 1.70.0: rc $?, $(cnt "$E/cargo-tokio-1.70.out") packages, conflict lines in the trace: $(grep -ci conflict "$E/cargo-tokio-1.70.out")"
} > "$BASE/tables/exhibits.txt" 2>&1
