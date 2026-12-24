#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "laneB start"
st full-alpine env P=$P_LANE nix develop ./nix -c bash eval/alpine/scale.sh "$X" "$R/full-alpine"
reask full-alpine alpine
st full-alpine.pin nd bash eval/alpine/pin.sh "$R/full-alpine"
st fuzz-reg-alpine env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_REGRESS P=$P_LANE nix develop ./nix -c bash eval/alpine/scale.sh --regress "$X" "$R/fuzz-reg-alpine"
st fuzz-alpine env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_SAMPLE P=$P_LANE nix develop ./nix -c bash eval/alpine/scale.sh "$X" "$R/fuzz-alpine" "$R/samples/alpine.q"
st full-cargo env P=$P_LANE PORT=$((PORT0 + 31)) nix develop ./nix -c bash eval/cargo/scale.sh "$X" "$R/full-cargo"
reask full-cargo cargo PORT=$((PORT0 + 31))
st tgt-cargo env P=$P_LANE PORT=$((PORT0 + 32)) nix develop ./nix -c bash eval/cargo/scale.sh "$X" "$R/tgt-cargo" "$R/cargo-targets.q"
reask tgt-cargo cargo PORT=$((PORT0 + 32))
if [ "$NPM_HELDOUT" = 1 ]; then
  st heldout-cargo env P=$P_LANE PORT=$((PORT0 + 33)) SEED=$SEED_HELDOUT nix develop ./nix -c bash eval/cargo/scale.sh "$X" "$R/heldout-cargo"
  reask heldout-cargo cargo PORT=$((PORT0 + 33))
  st new-cargo env P=$P_LANE PORT=$((PORT0 + 34)) SEED=$SEED_HELDOUT CARGO_INDEX=$HELDOUT_INDEX nix develop ./nix -c bash eval/cargo/scale.sh "$X" "$R/new-cargo"
  reask new-cargo cargo PORT=$((PORT0 + 34)) CARGO_INDEX=$HELDOUT_INDEX
fi
st fuzz-reg-cargo env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_REGRESS P=$P_LANE PORT=$((PORT0 + 35)) nix develop ./nix -c bash eval/cargo/scale.sh --regress "$X" "$R/fuzz-reg-cargo" &
st fuzz-cargo env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_SAMPLE P=$P_FUZZ_CARGO PORT=$((PORT0 + 36)) nix develop ./nix -c bash eval/cargo/scale.sh "$X" "$R/fuzz-cargo" "$R/samples/cargo.q" &
wait
finish laneB
