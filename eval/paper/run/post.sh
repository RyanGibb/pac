#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "post start"
# beside the lanes, opam's own 60 s solver timeout errs under the load, so
# mccs is asked again over full-opam once they are done
for f in mccs.txt mccs-accept.txt mccs; do run mv "$R/full-opam/$f" "$R/full-opam/$f.underload"; done
run mv "$R/full-opam.mccs.log" "$R/full-opam.mccs.underload.log"
run mv "$R/full-opam.mccs-accept.log" "$R/full-opam.mccs-accept.underload.log"
st full-opam.mccs env P=$P_LANE nix develop ./nix -c bash eval/opam/mccs.sh "$R/full-opam"
st full-opam.mccs-accept env P=$P_ACCEPT nix develop ./nix -c bash eval/opam/mccs.sh --accept $ACCEPT_FULL $SEED_ACCEPT "$R/full-opam"
finish post
