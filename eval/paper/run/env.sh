# The paths default to iphito's, where the runs behind the figures were made;
# set any of these in the environment to run elsewhere.
BASE=$(realpath -m "${1:?usage: all.sh <base-dir>}")
: "${TREE:=$BASE/tree}" "${PAC_EXE:=$BASE/pac.exe}"
: "${REPOS:=/mnt/disk1/ryan/pac-vfix-repos}"
: "${SWITCH:=/mnt/disk1/ryan/pac/_opam}"
: "${I386_INDEX:=/mnt/disk1/ryan/pac-snap-i386/debian/Packages.i386}"
: "${HELDOUT_INDEX:=/mnt/disk1/ryan/pac-snap2/crates.io-index}"
: "${MULTIARCH_QUERIES:=/mnt/disk1/ryan/pac-multiarch/q}"
: "${FUZZ_SAMPLES:=/mnt/disk1/ryan/pac-final/runs/samples}"

export CHECK=1
: "${SEED_SAMPLE:=20260923}" "${SEED_HELDOUT:=20260927}" "${CARGO_TARGETS:=150}"
: "${ACCEPT_REGRESS:=10}" "${ACCEPT_FULL:=50}" "${SEED_ACCEPT:=20260928}"
: "${FUZZ_K:=20}" "${FUZZ_TIMEOUT_REGRESS:=300}" "${FUZZ_TIMEOUT_SAMPLE:=120}" "${FUZZ_TIMEOUT_NPM:=300}"
: "${REASK_TIMEOUT:=3600}" "${PLACEMENT_DEPTH:=8}"
: "${P_REGRESS:=32}" "${P_REGRESS_MA:=48}" "${P_REGRESS_NPM:=25}" "${P_MCCS_REGRESS:=34}" "${P_ACCEPT:=4}"
: "${P_LANE:=48}" "${P_DEBIAN:=160}" "${P_MA:=96}" "${P_FUZZ_DEBIAN_REGRESS:=128}" "${P_FUZZ_CARGO:=64}"
: "${P_REASK:=64}"
: "${ZSTD:=zstd -T32 -10 -q}"
: "${SEED_STRAT:=20260927}" "${REPS:=5}" "${PIN=taskset -c 42}" "${LOADSTART:=2.5}" "${LOADMAX:=3.5}"
# each run's shim or proxy port is PORT0 plus a number of its own, so that
# runs side by side never share one
: "${PORT0:=19100}"
