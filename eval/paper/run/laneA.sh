#!/usr/bin/env bash
. "$(dirname "$0")/lib.sh"
log "laneA start"
st full-debian env P=$P_DEBIAN nix develop ./nix -c bash eval/debian/scale.sh "$X" "$R/full-debian"
reask full-debian debian
st ma-tgt-debian env FOREIGN=$I386_INDEX P=$P_MA nix develop ./nix -c bash eval/debian/scale.sh "$X" "$R/ma-tgt-debian" "$R/samples/ma-targeted.q"
reask ma-tgt-debian debian FOREIGN=$I386_INDEX
st ma-sample-debian env FOREIGN=$I386_INDEX P=$P_MA nix develop ./nix -c bash eval/debian/scale.sh "$X" "$R/ma-sample-debian" "$R/samples/ma-sample.q"
reask ma-sample-debian debian FOREIGN=$I386_INDEX
st fuzz-reg-debian env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_REGRESS P=$P_FUZZ_DEBIAN_REGRESS nix develop ./nix -c bash eval/debian/scale.sh --regress "$X" "$R/fuzz-reg-debian"
st fuzz-reg-debian-ma env FOREIGN=$I386_INDEX FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_REGRESS P=$P_FUZZ_DEBIAN_REGRESS nix develop ./nix -c bash eval/debian/scale.sh "$X" "$R/fuzz-reg-debian-ma" eval/debian/queries.txt
st fuzz-debian env FUZZ=$FUZZ_K TIMEOUT=$FUZZ_TIMEOUT_SAMPLE P=$P_DEBIAN nix develop ./nix -c bash eval/debian/scale.sh "$X" "$R/fuzz-debian" "$R/samples/debian.q"
finish laneA
