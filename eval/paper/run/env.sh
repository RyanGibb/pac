# The inputs are read from INPUTS, the unpacked inputs archive, laid out
# as eval/SNAPSHOTS names them (repos/, held-out/, foreign/) beside
# queries/; INPUTS=iphito names the paths the thesis's runs read there.
# Any path below set in the environment is kept.
BASE=$(realpath -m "${1:?usage: all.sh <base-dir>}")
: "${TREE:=$BASE/tree}" "${PAC_EXE:=$BASE/pac.exe}" "${INPUTS:=$BASE/inputs}"
if [ "$INPUTS" = iphito ]; then
  : "${REPOS:=/mnt/disk1/ryan/pac-vfix-repos}"
  : "${SWITCH:=/mnt/disk1/ryan/pac/_opam}"
  : "${I386_INDEX:=/mnt/disk1/ryan/pac-snap-i386/debian/Packages.i386}"
  : "${HELDOUT_INDEX:=/mnt/disk1/ryan/pac-snap2/crates.io-index}"
  : "${MULTIARCH_QUERIES:=/mnt/disk1/ryan/pac-multiarch/q}"
  : "${FUZZ_SAMPLES:=/mnt/disk1/ryan/pac-final/runs/samples}"
else
  : "${REPOS:=$INPUTS/repos}"
  : "${SWITCH:=${OPAM_SWITCH_PREFIX:-}}"
  : "${I386_INDEX:=$INPUTS/foreign/debian/Packages.i386}"
  : "${HELDOUT_INDEX:=$INPUTS/held-out/crates.io-index}"
  : "${MULTIARCH_QUERIES:=$INPUTS/queries/multiarch}"
  : "${FUZZ_SAMPLES:=$INPUTS/queries/samples}"
fi

export CHECK=1
: "${SEED_SAMPLE:=20260923}" "${SEED_HELDOUT:=20260927}" "${CARGO_TARGETS:=150}"
: "${ACCEPT_REGRESS:=10}" "${ACCEPT_FULL:=50}" "${SEED_ACCEPT:=20260928}"
: "${FUZZ_K:=20}" "${FUZZ_TIMEOUT_REGRESS:=300}" "${FUZZ_TIMEOUT_SAMPLE:=120}" "${FUZZ_TIMEOUT_NPM:=300}"
: "${REASK_TIMEOUT:=3600}" "${PLACEMENT_DEPTH:=8}"
# NPM_HELDOUT=0 leaves out npm and Cargo's held-out sample and index, as
# figures.py's --no-npm-heldout does, and so needs neither's inputs
: "${NPM_HELDOUT:=1}"
# the job counts were sized for iphito's 256 threads
: "${NPROC:=$(nproc)}"
scaled() { local n=$(($1 * NPROC / 256)); echo $((n < 1 ? 1 : n)); }
: "${P_REGRESS:=$(scaled 32)}" "${P_REGRESS_MA:=$(scaled 48)}"
: "${P_REGRESS_NPM:=$(scaled 25)}" "${P_MCCS_REGRESS:=$(scaled 34)}"
: "${P_ACCEPT:=$(scaled 4)}" "${P_LANE:=$(scaled 48)}"
: "${P_DEBIAN:=$(scaled 160)}" "${P_MA:=$(scaled 96)}"
: "${P_FUZZ_DEBIAN_REGRESS:=$(scaled 128)}" "${P_FUZZ_CARGO:=$(scaled 64)}"
: "${P_REASK:=$(scaled 64)}"
: "${ZSTD:=zstd -T$(scaled 32) -10 -q}"
# iphito's core 42, on NUMA node 0, serves no device interrupt
: "${PIN=taskset -c $((NPROC > 42 ? 42 : NPROC - 1))}"
: "${SEED_STRAT:=20260927}" "${REPS:=5}" "${LOADSTART:=2.5}" "${LOADMAX:=3.5}"
# each run's shim or proxy port is PORT0 plus a number of its own, so that
# runs side by side never share one
: "${PORT0:=19100}"
