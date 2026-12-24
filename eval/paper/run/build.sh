#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
C=$BASE/rtcheck
# the tree is no git checkout, so the flake is given as the whole tree
# with nix/ its directory, which lets it reach ../; its shell is kept as a
# profile, so that the tree, which soon holds _build, is copied in once
PS=$BASE/pac-shell

dn() {  # <dir> <dune args...>
  local d=$1; shift
  if [ -n "$SWITCH" ]; then
    (cd "$d" && nix shell nixpkgs#binutils nixpkgs#gcc -c bash -c \
      'export PATH=$0/bin:$PATH OPAM_SWITCH_PREFIX=$0; dune build --root . "$@" 2>&1' "$SWITCH" "$@")
  else
    (cd "$d" && nix develop "$PS" -c dune build --root . "$@" 2>&1)
  fi
}

versions() {
  {
    echo "commit: $(cat "$BASE/commit")"
    echo "pac.exe sha256: $(sha256sum "$X" | cut -d' ' -f1)"
    echo "pubgrub (pac.opam): $(grep -o 'ocaml-pubgrub.git#[0-9a-f]*' pac.opam)"
    if [ -n "$SWITCH" ]; then
      echo "pubgrub (switch): $(grep src: "$SWITCH/.opam-switch/packages/pubgrub.dev/opam")"
      echo "dune: $("$SWITCH/bin/dune" --version)"
      echo "ocaml: $("$SWITCH/bin/ocamlc" -version)"
      echo "rocq: $("$SWITCH/bin/rocq" --version 2> /dev/null | head -n 1)"
    else
      echo "pubgrub (nix/flake.nix): $(grep -o 'ocaml-pubgrub/[0-9a-f]*' nix/flake.nix)"
      nix develop "$PS" -c bash -c 'echo "dune: $(dune --version)"; echo "ocaml: $(ocamlc -version)"
        echo "rocq: $(rocq --version 2> /dev/null | head -n 1)"'
    fi
    nd bash -c '
      echo "ocamlc on PATH: $(command -v ocamlc || echo none)"
      echo "apt: $(apt-get --version | head -n 1)"
      echo "apk: $(apk --version 2>&1)"
      echo "opam: $(opam --version)"
      echo "cargo: $(cargo --version)"
      echo "rustc: $(rustc --version)"
      echo "npm: $(npm --version) node: $(node --version)"
      echo "arborist: $(node -p "require(require(\"path\").join(require(\"child_process\").execSync(\"npm root -g\").toString().trim(), \"npm/node_modules/@npmcli/arborist/package.json\")).version" 2>/dev/null || echo ?)"
      echo "yarn: $(yarn --version 2>/dev/null)"
      echo "python: $(python3 --version)"
      echo "curl: $(curl --version | head -n 1)"
      echo "jq: $(jq --version)"'
    echo "npm-version file: $(tr '\n' ' ' < eval/npm/npm-version)"
    echo "host: $(hostname) $(uname -r)"
    lscpu | grep -E '^(CPU\(s\)|Model name|Socket|NUMA node\(s\))'
    free -g | sed -n 2p
  } 2>&1
}

log "build start"
[ -n "$SWITCH" ] || run nix develop --profile "$PS" "path:$TREE?dir=nix#pac" -c true || exit 1
st build dn "$TREE" @default || exit 1
run cp "$TREE/_build/default/bin/main.exe" "$X"
run chmod u+w "$X"
run -o "$BASE/pac.sha256" sha256sum "$X"
# the tests run in a fresh copy of the tree, with dune's cache disabled, so
# that none is restored from an earlier build
run rm -rf "$C" "$C.tar"
run tar -C "$TREE" --exclude=./_build -cf "$C.tar" .
run mkdir -p "$C"
run tar -C "$C" -xf "$C.tar"
run rm "$C.tar"
st runtest dn "$C" @default @runtest --cache=disabled || exit 1
# a cram test whose expected output is wrong must fail @runtest, or its
# passing above shows nothing
f=$C/test/frontends/debian.t/run.t
run cp "$f" "$BASE/canary.orig"
run -a "$f" printf '  $ echo canary\n  not-canary\n'
st canary dn "$C" @runtest --cache=disabled && [ "$DRY_RUN" != 1 ] && { log "canary passed @runtest"; exit 1; }
run cp "$BASE/canary.orig" "$f"
st runtest2 dn "$C" @runtest --cache=disabled || exit 1
st canary.diff diff -r "$TREE/test" "$C/test" || exit 1
st axioms dn "$TREE" @axioms || exit 1
run -o "$BASE/versions.txt" versions
finish build
