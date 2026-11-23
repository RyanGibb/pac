#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "post start"
# beside the lanes, opam's own 60 s solver timeout errs under the load, so
# mccs is asked over full-opam once they are done
st full-opam.mccs env P=$P_LANE nix develop ./nix -c bash eval/opam/mccs.sh "$R/full-opam"
st full-opam.mccs-accept env P=$P_ACCEPT nix develop ./nix -c bash eval/opam/mccs.sh --accept $ACCEPT_FULL $SEED_ACCEPT "$R/full-opam"
finish post
