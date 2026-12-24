#!/usr/bin/env bash
set -u
export LC_ALL=C
. "$(dirname "$0")/env.sh" || exit 1
T=$TREE/repos
echo "debian $(sed -n 's/^Package: //p' $T/debian/Packages | sort -u | wc -l) $(grep -c '^Package: ' $T/debian/Packages)"
echo "alpine $(sed -n 's/^P://p' $T/alpine/APKINDEX | sort -u | wc -l) $(grep -c '^P:' $T/alpine/APKINDEX)"
echo "opam $(ls $T/opam-repository/packages | wc -l) $(find $T/opam-repository/packages -mindepth 2 -maxdepth 2 -type d | wc -l)"
for k in cargo:$T/crates.io-index $([ "$NPM_HELDOUT" != 1 ] || echo "cargo-new:$HELDOUT_INDEX"); do
  d=${k#*:}
  n=$(find -H "$d" -mindepth 2 -type f ! -path "$d/.git/*" -print | wc -l)
  v=$(find -H "$d" -mindepth 2 -type f ! -path "$d/.git/*" -print0 | xargs -0 cat | wc -l)
  echo "${k%%:*} $n $v"
done
[ "$NPM_HELDOUT" = 1 ] || exit 0
python3 - "$T/npm" <<'EOF'
import json, os, sys
d = sys.argv[1]; n = v = 0
for f in os.listdir(d):
    if f.endswith(".json"):
        n += 1
        try:
            v += len(json.load(open(os.path.join(d, f))).get("versions", {}))
        except ValueError:
            pass
print("npm %d %d" % (n, v))
EOF
