#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "regress start"
st ctl-debian nd bash eval/debian/controls.sh "$R/ctl-debian" &
st ctl-alpine nd bash eval/alpine/controls.sh "$R/ctl-alpine" &
st ctl-opam nd bash eval/opam/controls.sh "$R/ctl-opam" &
st ctl-cargo env PORT=$((PORT0 + 11)) nix develop ./nix -c bash eval/cargo/controls.sh "$R/ctl-cargo" &
if [ "$NPM_HELDOUT" = 1 ]; then
  st ctl-npm env PORT=$((PORT0 + 12)) BPORT=$((PORT0 + 13)) nix develop ./nix -c bash eval/npm/controls.sh "$R/ctl-npm" &
fi
st regress-debian env P=$P_REGRESS nix develop ./nix -c bash eval/debian/scale.sh --regress "$X" "$R/regress-debian" &
st regress-debian-ma env FOREIGN=$I386_INDEX P=$P_REGRESS_MA nix develop ./nix -c bash eval/debian/scale.sh "$X" "$R/regress-debian-ma" eval/debian/queries.txt &
st regress-alpine env P=$P_REGRESS nix develop ./nix -c bash eval/alpine/scale.sh --regress "$X" "$R/regress-alpine" &
{ st regress-opam env P=$P_REGRESS nix develop ./nix -c bash eval/opam/scale.sh --regress "$X" "$R/regress-opam"
  st regress-opam.mccs env P=$P_MCCS_REGRESS nix develop ./nix -c bash eval/opam/mccs.sh "$R/regress-opam"
  st regress-opam.mccs-accept env P=$P_ACCEPT nix develop ./nix -c bash eval/opam/mccs.sh --accept $ACCEPT_REGRESS $SEED_ACCEPT "$R/regress-opam"; } &
st regress-cargo env P=$P_REGRESS PORT=$((PORT0 + 21)) nix develop ./nix -c bash eval/cargo/scale.sh --regress "$X" "$R/regress-cargo" &
if [ "$NPM_HELDOUT" = 1 ]; then
  st regress-npm env P=$P_REGRESS_NPM PORT=$((PORT0 + 22)) nix develop ./nix -c bash eval/npm/scale.sh --regress "$X" "$R/regress-npm" &
  { st regress-shared env P=$P_REGRESS_NPM PORT=$((PORT0 + 23)) READING=shared nix develop ./nix -c bash eval/npm/scale.sh --regress "$X" "$R/regress-shared"
    st regress-shared.berry env P=$P_REGRESS_NPM nix develop ./nix -c bash eval/npm/berryall.sh "$R/regress-shared" $((PORT0 + 25))
    st regress-shared.berryown env P=$P_REGRESS_NPM nix develop ./nix -c bash eval/npm/berryownall.sh "$R/regress-shared" $((PORT0 + 26)); } &
  st regress-placement env P=$P_REGRESS_NPM PORT=$((PORT0 + 24)) READING=placement DEPTH=$PLACEMENT_DEPTH nix develop ./nix -c bash eval/npm/scale.sh --regress "$X" "$R/regress-placement" &
fi
wait
finish regress
