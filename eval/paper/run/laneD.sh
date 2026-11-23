#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "laneD start"
st full-opam env P=$P_LANE nix develop ./nix -c bash eval/opam/scale.sh "$X" "$R/full-opam"
reask full-opam opam
st full-opam.mccs env P=$P_LANE nix develop ./nix -c bash eval/opam/mccs.sh "$R/full-opam"
st full-opam.mccs-accept env P=$P_ACCEPT nix develop ./nix -c bash eval/opam/mccs.sh --accept $ACCEPT_FULL $SEED_ACCEPT "$R/full-opam"
st wt-opam env P=$P_LANE nix develop ./nix -c bash eval/opam/scale.sh "$X" "$R/wt-opam" "$R/opam-wt.q"
reask wt-opam opam
st fuzz-reg-opam env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_REGRESS P=$P_LANE nix develop ./nix -c bash eval/opam/scale.sh --regress "$X" "$R/fuzz-reg-opam"
st fuzz-opam env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_SAMPLE P=$P_LANE nix develop ./nix -c bash eval/opam/scale.sh "$X" "$R/fuzz-opam" "$R/samples/opam.q"
finish laneD
