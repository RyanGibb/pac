S="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
. "$S/env.sh" || exit 1
R=$BASE/runs X=$PAC_EXE
DRY_RUN=${DRY_RUN:-0}
if [ "$DRY_RUN" != 1 ]; then mkdir -p "$R" && cd "$TREE" || exit 1; fi

nd() { nix develop ./nix -c "$@"; }

log() { [ "$DRY_RUN" = 1 ] || echo "$(date -u +%FT%TZ) $*" >> "$BASE/lanes.log"; }

finish() {  # <step>
  log "$1 end"
  [ "$DRY_RUN" = 1 ] || touch "$BASE/$1.done"
}

run() {  # [-o <stdout>] [-a <stdout to append to>] [-e <stderr>] <cmd...>
  local o='' a='' e=''
  while :; do case $1 in -o) o=$2 ;; -a) a=$2 ;; -e) e=$2 ;; *) break ;; esac; shift 2; done
  if [ "$DRY_RUN" = 1 ]; then printf '%q' "$1"; shift; [ $# = 0 ] || printf ' %q' "$@"; echo "${o:+ > $o}${a:+ >> $a}${e:+ 2> $e}"; return 0; fi
  ( [ -z "$o" ] || exec > "$o"; [ -z "$a" ] || exec >> "$a"; [ -z "$e" ] || exec 2> "$e"; "$@" )
}

st() {  # <name> <cmd...>
  local name=$1 t0 t1 rc; shift
  if [ "$DRY_RUN" = 1 ]; then printf '%s:' "$name"; printf ' %q' "$@"; echo; return 0; fi
  t0=$(date +%s); log "start $name"
  "$@" > "$R/$name.log" 2>&1; rc=$?
  t1=$(date +%s)
  printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$(date -u -d @$t0 +%FT%TZ)" "$(date -u -d @$t1 +%FT%TZ)" $((t1 - t0)) $rc >> "$BASE/times.tsv"
  log "end $name rc=$rc"
  return $rc
}

reask() {  # <run-name> <eco> [VAR=val...]
  local run=$1 eco=$2 m n; shift 2
  for m in tool pubgrub; do
    if [ "$DRY_RUN" = 1 ]; then n=$P_REASK; else
      awk -v m="$m" '$2 == "mode=" m && $3 == "pac=timeout" {sub(/^query=/, "", $1); print $1}' "$R/$run/results.txt" |
        while read -r k; do python3 "$TREE/eval/triage_lib.py" unkey "$k"; done > "$R/$run.timeouts-$m"
      n=$(wc -l < "$R/$run.timeouts-$m")
      log "$run: $n pac timeouts in mode $m"
      [ "$n" -gt 0 ] || continue
    fi
    st "$run.reask-$m" env "$@" TIMEOUT=$REASK_TIMEOUT MODES=$m P=$(( n < P_REASK ? n : P_REASK )) nix develop ./nix -c bash eval/$eco/scale.sh "$X" "$R/$run.reask-$m" "$R/$run.timeouts-$m"
  done
}
