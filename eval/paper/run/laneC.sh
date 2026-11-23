#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "laneC start"
st full-npm env P=$P_LANE PORT=$((PORT0 + 41)) nix develop ./nix -c bash eval/npm/scale.sh "$X" "$R/full-npm"
reask full-npm npm PORT=$((PORT0 + 41))
st full-npm.pin-tool env PORT=$((PORT0 + 42)) MODE=tool nix develop ./nix -c bash eval/npm/pin.sh "$R/full-npm"
st full-npm.pin-pubgrub env PORT=$((PORT0 + 42)) MODE=pubgrub nix develop ./nix -c bash eval/npm/pin.sh "$R/full-npm"
st tgt-npm env P=$P_LANE PORT=$((PORT0 + 43)) nix develop ./nix -c bash eval/npm/scale.sh "$X" "$R/tgt-npm" "$R/npm-targeted.q"
reask tgt-npm npm PORT=$((PORT0 + 43))
st shared-npm env P=$P_LANE PORT=$((PORT0 + 44)) READING=shared nix develop ./nix -c bash eval/npm/scale.sh "$X" "$R/shared-npm"
reask shared-npm npm PORT=$((PORT0 + 44)) READING=shared
st shared-npm.berry env P=$P_LANE nix develop ./nix -c bash eval/npm/berryall.sh "$R/shared-npm" $((PORT0 + 45))
st shared-npm.berryown env P=$P_LANE nix develop ./nix -c bash eval/npm/berryownall.sh "$R/shared-npm" $((PORT0 + 46))
st place-npm env P=$P_LANE PORT=$((PORT0 + 47)) READING=placement DEPTH=$PLACEMENT_DEPTH nix develop ./nix -c bash eval/npm/scale.sh "$X" "$R/place-npm"
reask place-npm npm PORT=$((PORT0 + 47)) READING=placement DEPTH=$PLACEMENT_DEPTH
st shared-tgt-npm env P=$P_LANE PORT=$((PORT0 + 48)) READING=shared nix develop ./nix -c bash eval/npm/scale.sh "$X" "$R/shared-tgt-npm" "$R/npm-targeted.q"
reask shared-tgt-npm npm PORT=$((PORT0 + 48)) READING=shared
st shared-tgt-npm.berry env P=$P_LANE nix develop ./nix -c bash eval/npm/berryall.sh "$R/shared-tgt-npm" $((PORT0 + 49))
st shared-tgt-npm.berryown env P=$P_LANE nix develop ./nix -c bash eval/npm/berryownall.sh "$R/shared-tgt-npm" $((PORT0 + 50))
st place-tgt-npm env P=$P_LANE PORT=$((PORT0 + 51)) READING=placement DEPTH=$PLACEMENT_DEPTH nix develop ./nix -c bash eval/npm/scale.sh "$X" "$R/place-tgt-npm" "$R/npm-targeted.q"
reask place-tgt-npm npm PORT=$((PORT0 + 51)) READING=placement DEPTH=$PLACEMENT_DEPTH
st fuzz-reg-npm env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_REGRESS P=$P_LANE PORT=$((PORT0 + 52)) nix develop ./nix -c bash eval/npm/scale.sh --regress "$X" "$R/fuzz-reg-npm"
st fuzz-npm env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_NPM P=$P_LANE PORT=$((PORT0 + 53)) nix develop ./nix -c bash eval/npm/scale.sh "$X" "$R/fuzz-npm" "$R/samples/npm.q"
finish laneC
