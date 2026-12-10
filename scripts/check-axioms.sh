#!/usr/bin/env sh
# Every reduction product and every theorem the artifact claims must be
# axiom-free: the products are what extraction compiles, and a theorem
# resting on an Admitted lemma would be a claim nothing backs.  The audit
# list below is the only thing to edit when a theorem is added; the
# expected count is derived from it.
#
# Names are qualified through the nat instantiations Smoke.v supplies, one
# per functor.  Semver has no instance of its own because Cargo Includes
# it, so its range language is audited through Smoke's Cargo.
set -e
# Resolved before the cd below, since dune passes it relative to the
# directory the action runs in.
theories=
[ -z "${PAC_THEORIES:-}" ] || theories=$(cd "$PAC_THEORIES" && pwd)
cd "${PAC_ROOT:-$(dirname "$0")/..}"
[ -n "$theories" ] || theories="$PWD/_build/default/theories"

command -v coqtop >/dev/null 2>&1 || {
  echo "FAIL: coqtop not on PATH (eval \$(opam env) first)"; exit 1; }


names=$(sed -e 's/#.*//' -e '/^[[:space:]]*$/d' <<'LIST'
Core.Merge.merge
Core.Merge.merge_functionalInName
Core.Merge.merge_resolution_iff
Core.Merge.mergedVS
Core.check
Core.check_agree
Core.check_iff
Core.check_iff_sets
Core.check_resolution
Core.check_spec
Core.dependees
Core.namePreimage
Core.versions

Complexity.Encoding.satEncoding
Complexity.Encoding.sat_encoding_completeness
Complexity.Encoding.sat_encoding_soundness
Complexity.Reduction.assignment
Complexity.Reduction.coreResolution
Complexity.Reduction.reduceDeps
Complexity.Reduction.reduceDeps_functionalInName
Complexity.Reduction.reduceReal
Complexity.Reduction.three_sat_completeness
Complexity.Reduction.three_sat_correct
Complexity.Reduction.three_sat_soundness

VersionFormula.Reduction.Lifting.lift
VersionFormula.Reduction.Lifting.liftDeps
VersionFormula.Reduction.Lifting.normalForm
VersionFormula.Reduction.Lifting.version_formula_lift_round_trip
VersionFormula.Reduction.Lifting.version_formula_lift_idempotent
VersionFormula.Reduction.Lifting.version_formula_lift_resolutions
VersionFormula.Reduction.Lifting.version_formula_reduce_lift
VersionFormula.Reduction.Lifting.version_formula_reduce_lift_reduce
VersionFormula.Reduction.Locality.dependees_lookup
VersionFormula.Reduction.Locality.reduce_glue
VersionFormula.Reduction.Locality.versions_lookup
VersionFormula.Reduction.reduce
VersionFormula.Reduction.reduceDeps
VersionFormula.Reduction.version_formula_correct

Conflict.Reduction.Lifting.conflict_lift_round_trip
Conflict.Reduction.Lifting.conflict_lift_idempotent
Conflict.Reduction.Lifting.conflict_lift_resolutions
Conflict.Reduction.Lifting.conflict_reduce_lift_reduce
Conflict.Reduction.Lifting.lift
Conflict.Reduction.Lifting.liftConf_reduceDeps
Conflict.Reduction.Lifting.liftDeps_reduceDeps
Conflict.Reduction.Lifting.liftReal_reduceReal
Conflict.Reduction.Lifting.normalForm
Conflict.Reduction.Locality.dependees_lookupAbsent
Conflict.Reduction.Locality.dependees_lookupOrig
Conflict.Reduction.Locality.versions_lookupOrig
Conflict.Reduction.conflictResolution
Conflict.Reduction.conflict_completeness
Conflict.Reduction.conflict_retraction
Conflict.Reduction.conflict_soundness
Conflict.Reduction.reduce
Conflict.Reduction.reduceDeps
Conflict.Reduction.reduceReal

ConflictClass.Reduction.Lifting.conflict_class_lift_round_trip
ConflictClass.Reduction.Lifting.conflict_class_lift_idempotent
ConflictClass.Reduction.Lifting.conflict_class_lift_resolutions
ConflictClass.Reduction.Lifting.lift
ConflictClass.Reduction.Lifting.liftClass_reduceDeps
ConflictClass.Reduction.Lifting.liftDeps_reduceDeps
ConflictClass.Reduction.Lifting.liftReal_reduceReal
ConflictClass.Reduction.Lifting.normalForm
ConflictClass.Reduction.Locality.classRelAt
ConflictClass.Reduction.Locality.dependees_lookupClass
ConflictClass.Reduction.Locality.dependees_lookupOrig
ConflictClass.Reduction.Locality.inClass
ConflictClass.Reduction.Locality.versions_lookupClass
ConflictClass.Reduction.Locality.versions_lookupOrig
ConflictClass.Reduction.classPkgs
ConflictClass.Reduction.conflictClassResolution
ConflictClass.Reduction.conflict_class_completeness
ConflictClass.Reduction.conflict_class_retraction
ConflictClass.Reduction.conflict_class_soundness
ConflictClass.Reduction.coreResolution
ConflictClass.Reduction.reduce
ConflictClass.Reduction.reduceDeps
ConflictClass.Reduction.reduceReal

Concurrent.Reduction.Lifting.concurrent_lift_round_trip
Concurrent.Reduction.Lifting.concurrent_lift_idempotent
Concurrent.Reduction.Lifting.concurrent_lift_resolutions
Concurrent.Reduction.Lifting.lift
Concurrent.Reduction.Lifting.liftDeps_reduceDeps
Concurrent.Reduction.Lifting.liftReal_reduceReal
Concurrent.Reduction.Lifting.normalForm
Concurrent.Reduction.Locality.dependees_lookupGranular
Concurrent.Reduction.Locality.dependees_lookupGranularGran
Concurrent.Reduction.Locality.dependees_lookupIntermediate
Concurrent.Reduction.Locality.dependees_lookupIntermediateOrig
Concurrent.Reduction.Locality.dependees_lookupOrig
Concurrent.Reduction.Locality.versions_lookupGranular
Concurrent.Reduction.Locality.versions_lookupIntermediate
Concurrent.Reduction.Locality.versions_lookupOrig
Concurrent.Reduction.Locality.reduceDeps_not_orig
Concurrent.Reduction.concurrentResolution
Concurrent.Reduction.concurrent_completeness
Concurrent.Reduction.concurrent_retraction
Concurrent.Reduction.concurrent_soundness
Concurrent.Reduction.reduce
Concurrent.Reduction.reduceDeps
Concurrent.Reduction.reduceDepsDirect
Concurrent.Reduction.reduceDepsEmpty
Concurrent.Reduction.reduceDepsSplitEntry
Concurrent.Reduction.reduceDepsSplitFanout
Concurrent.Reduction.reduceReal

PeerDependency.Reduction.Lifting.lift
PeerDependency.Reduction.Lifting.liftDeps_reduceDeps
PeerDependency.Reduction.Lifting.liftPeer_reduceDeps
PeerDependency.Reduction.Lifting.liftReal_reduceReal
PeerDependency.Reduction.Lifting.normalForm
PeerDependency.Reduction.Lifting.peer_lift_round_trip
PeerDependency.Reduction.Lifting.peer_lift_reduce_id
PeerDependency.Reduction.Lifting.peer_lift_idempotent
PeerDependency.Reduction.Lifting.peer_lift_resolutions
PeerDependency.Reduction.Lifting.peer_reduce_lift_reduce
PeerDependency.Reduction.Locality.dependees_lookupGranular
PeerDependency.Reduction.Locality.dependees_lookupIntermediate
PeerDependency.Reduction.Locality.dependees_lookupIntermediateGran
PeerDependency.Reduction.Locality.dependees_lookupOrig
PeerDependency.Reduction.Locality.versions_lookupGranular
PeerDependency.Reduction.Locality.versions_lookupIntermediate
PeerDependency.Reduction.Locality.versions_lookupOrig
PeerDependency.Reduction.Locality.reduceDeps_not_orig
PeerDependency.Reduction.peer_completeness
PeerDependency.Reduction.peer_retraction
PeerDependency.Reduction.peer_soundness
PeerDependency.Reduction.reduce
PeerDependency.Reduction.reduceDeps
PeerDependency.Reduction.reduceDepsDepToIntermediate
PeerDependency.Reduction.reduceDepsIntermediateToDep
PeerDependency.Reduction.reduceDepsPeer
PeerDependency.Reduction.reduceReal
PeerDependency.Reduction.reduceRealIntermediate
PeerDependency.Reduction.reduceRealPeer

Visibility.Reduction.Lifting.lift
Visibility.Reduction.Lifting.liftDeps_reduceDeps
Visibility.Reduction.Lifting.liftPub_reduceDeps
Visibility.Reduction.Lifting.liftReal_reduceReal
Visibility.Reduction.Lifting.normalForm
Visibility.Reduction.Lifting.visibility_lift_round_trip
Visibility.Reduction.Lifting.visibility_lift_idempotent
Visibility.Reduction.Lifting.visibility_lift_resolutions
Visibility.Reduction.Locality.dependees_lookupAgreement
Visibility.Reduction.Locality.dependees_lookupIntermediate
Visibility.Reduction.Locality.dependees_lookupOccurrence
Visibility.Reduction.Locality.dependees_lookupOrig
Visibility.Reduction.Locality.versions_lookupAgreement
Visibility.Reduction.Locality.versions_lookupIntermediate
Visibility.Reduction.Locality.versions_lookupOccurrence
Visibility.Reduction.Locality.versions_lookupOrig
Visibility.Reduction.Locality.reduceDeps_not_orig
Visibility.Reduction.reduce
Visibility.Reduction.reduceDeps
Visibility.Reduction.reduceDepsIntermediateToAgreement
Visibility.Reduction.reduceDepsIntermediateToOccurrence
Visibility.Reduction.reduceDepsOccurrenceToIntermediate
Visibility.Reduction.reduceDepsSelf
Visibility.Reduction.reduceReal
Visibility.Reduction.reduceRealAgreement
Visibility.Reduction.reduceRealIntermediate
Visibility.Reduction.reduceRealOccurrence
Visibility.Reduction.visibility_completeness
Visibility.Reduction.visibility_retraction
Visibility.Reduction.visibility_soundness

Placement.index
Placement.mem_reachable
Placement.reachable
Placement.reachableBy
Placement.reachableBy_reachable
Placement.reaches_parented
Placement.reaches_restriction
Placement.walk
Placement.walkIx
Placement.walkIx_index
Placement.Reduction.Lifting.lift
Placement.Reduction.Lifting.liftReal_reduceReal
Placement.Reduction.Lifting.liftRel_reduceDeps
Placement.Reduction.Lifting.lift_reduce_realAt
Placement.Reduction.Lifting.normalForm
Placement.Reduction.Lifting.placement_lift_round_trip
Placement.Reduction.Lifting.placement_lift_idempotent
Placement.Reduction.Lifting.placement_lift_resolutions
Placement.Reduction.Locality.dependees_lookupAbsent
Placement.Reduction.Locality.dependees_lookupLocation
Placement.Reduction.Locality.dependees_lookupOrig
Placement.Reduction.Locality.dependees_lookupRoot
Placement.Reduction.Locality.dependees_lookupWalk
Placement.Reduction.Locality.versions_lookupLocation
Placement.Reduction.Locality.versions_lookupOrig
Placement.Reduction.Locality.versions_lookupRoot
Placement.Reduction.Locality.versions_lookupWalk
Placement.Reduction.Locality.reduceDeps_not_orig
Placement.Reduction.coreResolution
Placement.Reduction.dependees
Placement.Reduction.lookup_resolution
Placement.Reduction.placementResolution
Placement.Reduction.placement_completeness
Placement.Reduction.placement_retraction
Placement.Reduction.placement_soundness
Placement.Reduction.reached_reduceReal
Placement.Reduction.reduce
Placement.Reduction.reduceDeps
Placement.Reduction.reduceReal
Placement.Reduction.versions

Feature.Reduction.Lifting.feature_lift_round_trip
Feature.Reduction.Lifting.feature_lift_reduce_id
Feature.Reduction.Lifting.feature_lift_idempotent
Feature.Reduction.Lifting.feature_lift_resolutions
Feature.Reduction.Lifting.feature_reduce_lift_reduce
Feature.Reduction.Lifting.lift
Feature.Reduction.Lifting.liftDepsARaw_reduceDeps
Feature.Reduction.Lifting.liftDepsA_reduceDeps
Feature.Reduction.Lifting.liftDepsF_reduceDeps
Feature.Reduction.Lifting.liftReal_reduceReal
Feature.Reduction.Lifting.liftSupport_reduceReal
Feature.Reduction.Lifting.liftSupport_reduceReal_grounded
Feature.Reduction.Lifting.normalForm
Feature.Reduction.Locality.dependees_lookupFeaturePackage
Feature.Reduction.Locality.dependees_lookupOrig
Feature.Reduction.Locality.versions_lookupFeaturePackage
Feature.Reduction.Locality.versions_lookupOrig
Feature.Reduction.feature_completeness
Feature.Reduction.feature_retraction
Feature.Reduction.feature_soundness
Feature.Reduction.reduce
Feature.Reduction.reduceDeps
Feature.Reduction.reduceReal
Feature.Reduction.targets

Virtual.Reduction.Lifting.lift
Virtual.Reduction.Lifting.liftDeps_reduceDeps
Virtual.Reduction.Lifting.liftProvides_reduceDeps
Virtual.Reduction.Lifting.liftReal_reduceReal
Virtual.Reduction.Lifting.normalForm
Virtual.Reduction.Lifting.virtual_lift_round_trip
Virtual.Reduction.Lifting.virtual_lift_idempotent
Virtual.Reduction.Lifting.virtual_lift_resolutions
Virtual.Reduction.Lifting.virtual_reduce_lift_reduce
Virtual.Reduction.Locality.dependees_lookupOrig
Virtual.Reduction.Locality.dependees_lookupSelector
Virtual.Reduction.Locality.versions_lookupOrig
Virtual.Reduction.Locality.versions_lookupSelector
Virtual.Reduction.reduce
Virtual.Reduction.reduceDeps
Virtual.Reduction.reduceReal
Virtual.Reduction.selectorVersions
Virtual.Reduction.virtual_completeness
Virtual.Reduction.virtual_retraction
Virtual.Reduction.virtual_soundness

PackageFormula.Reduction.Lifting.lift
PackageFormula.Reduction.Lifting.liftAtoms
PackageFormula.Reduction.Lifting.liftAtoms_reduceDeps
PackageFormula.Reduction.Lifting.liftReal
PackageFormula.Reduction.Lifting.liftReal_reduceReal
PackageFormula.Reduction.Lifting.normalForm
PackageFormula.Reduction.Lifting.package_formula_lift_round_trip
PackageFormula.Reduction.Lifting.package_formula_lift_idempotent
PackageFormula.Reduction.Lifting.package_formula_lift_resolutions
PackageFormula.Reduction.Lifting.satisfies_iff_atoms
PackageFormula.Reduction.Locality.dependees_lookupAbsent
PackageFormula.Reduction.Locality.dependees_lookupDisjunct
PackageFormula.Reduction.Locality.dependees_lookupDisjunctBy
PackageFormula.Reduction.Locality.dependees_lookupOrig
PackageFormula.Reduction.Locality.dependees_lookupOrigBy
PackageFormula.Reduction.Locality.versions_lookupDisjunct
PackageFormula.Reduction.Locality.versions_lookupOrig
PackageFormula.Reduction.Locality.versions_lookupOrigPresent
PackageFormula.Reduction.formula_calculus_completeness
PackageFormula.Reduction.package_formula_retraction
PackageFormula.Reduction.package_formula_soundness
PackageFormula.Reduction.reduce
PackageFormula.Reduction.reduceDeps
PackageFormula.Reduction.reduceDepsBy
PackageFormula.Reduction.reduceReal
PackageFormula.package_formula_completeness

VariableFormula.Reduction.Lifting.lift
VariableFormula.Reduction.Lifting.liftAtoms
VariableFormula.Reduction.Lifting.liftAtoms_reduceDeps
VariableFormula.Reduction.Lifting.liftReal
VariableFormula.Reduction.Lifting.liftReal_reduceReal
VariableFormula.Reduction.Lifting.normalForm
VariableFormula.Reduction.Lifting.satisfies_iff_atoms
VariableFormula.Reduction.Lifting.variable_formula_lift_round_trip
VariableFormula.Reduction.Lifting.variable_formula_lift_idempotent
VariableFormula.Reduction.Lifting.variable_formula_lift_resolutions
VariableFormula.Reduction.Locality.dependees_lookupAbsent
VariableFormula.Reduction.Locality.dependees_lookupDisjunct
VariableFormula.Reduction.Locality.dependees_lookupDisjunctBy
VariableFormula.Reduction.Locality.dependees_lookupOrig
VariableFormula.Reduction.Locality.dependees_lookupOrigBy
VariableFormula.Reduction.Locality.dependees_lookupVar
VariableFormula.Reduction.Locality.versions_lookupDisjunct
VariableFormula.Reduction.Locality.versions_lookupOrig
VariableFormula.Reduction.Locality.versions_lookupVar
VariableFormula.Reduction.assignment
VariableFormula.Reduction.reduce
VariableFormula.Reduction.reduceDeps
VariableFormula.Reduction.reduceDepsBy
VariableFormula.Reduction.reduceReal
VariableFormula.Reduction.variable_formula_completeness
VariableFormula.Reduction.variable_formula_retraction
VariableFormula.Reduction.variable_formula_soundness

ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_round_trip
ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_reduce_id
ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_idempotent
ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_resolutions
ConcurrentFeature.Reduction.Lifting.concurrent_feature_reduce_lift_reduce
ConcurrentFeature.Reduction.Lifting.lift
ConcurrentFeature.Reduction.Lifting.liftDepsA_reduceDeps
ConcurrentFeature.Reduction.Lifting.liftDepsF_reduceDeps
ConcurrentFeature.Reduction.Lifting.liftReal_reduceReal
ConcurrentFeature.Reduction.Lifting.liftSupport_reduceReal
ConcurrentFeature.Reduction.Lifting.normalForm
ConcurrentFeature.Reduction.Locality.dependees_lookupGranularFeaturePackage
ConcurrentFeature.Reduction.Locality.dependees_lookupGranularOrig
ConcurrentFeature.Reduction.Locality.dependees_lookupIntermediate
ConcurrentFeature.Reduction.Locality.dependees_lookupIntermediateA
ConcurrentFeature.Reduction.Locality.dependees_lookupIntermediateF
ConcurrentFeature.Reduction.Locality.dependees_lookupOrig
ConcurrentFeature.Reduction.Locality.versions_lookupGranularFeaturePackage
ConcurrentFeature.Reduction.Locality.versions_lookupGranularOrig
ConcurrentFeature.Reduction.Locality.versions_lookupIntermediate
ConcurrentFeature.Reduction.Locality.versions_lookupIntermediateA
ConcurrentFeature.Reduction.Locality.versions_lookupIntermediateF
ConcurrentFeature.Reduction.Locality.versions_lookupOrig
ConcurrentFeature.Reduction.Locality.reduceDeps_not_orig
ConcurrentFeature.Reduction.concurrent_feature_completeness
ConcurrentFeature.Reduction.concurrent_feature_retraction
ConcurrentFeature.Reduction.concurrent_feature_soundness
ConcurrentFeature.Reduction.reduce
ConcurrentFeature.Reduction.reduceDeps
ConcurrentFeature.Reduction.reduceReal

Debian.Reduction.Locality.dependees_lookupAbsent
Debian.Reduction.Locality.dependees_lookupDisjunct
Debian.Reduction.Locality.dependees_lookupOrig
Debian.Reduction.Locality.dependees_lookupSelector
Debian.Reduction.Locality.dependees_lookupSoft
Debian.Reduction.Locality.versions_lookupDisjunct
Debian.Reduction.Locality.versions_lookupOrig
Debian.Reduction.Locality.versions_lookupSelector
Debian.Reduction.Locality.versions_lookupSoft
Debian.Reduction.debian_completeness
Debian.Reduction.debian_retraction
Debian.Reduction.debian_soundness
Debian.Reduction.dependees
Debian.Reduction.matchb_nodeFibre
Debian.Reduction.provb_iff
Debian.Reduction.reduce
Debian.Reduction.reduceDeps
Debian.Reduction.reduceReal
Debian.Reduction.versions
Debian.Reduction.versionsDisj
Debian.Reduction.versionsSoft
Debian.matchb

MultiarchDebian.Reduction.Locality.dependees_lookupAbsent
MultiarchDebian.Reduction.Locality.dependees_lookupDisjunct
MultiarchDebian.Reduction.Locality.dependees_lookupOrig
MultiarchDebian.Reduction.Locality.dependees_lookupSelector
MultiarchDebian.Reduction.Locality.dependees_lookupSoft
MultiarchDebian.Reduction.Locality.versions_lookupDisjunct
MultiarchDebian.Reduction.Locality.versions_lookupOrig
MultiarchDebian.Reduction.Locality.versions_lookupOrig_pseudo
MultiarchDebian.Reduction.Locality.versions_lookupSelector
MultiarchDebian.Reduction.Locality.versions_lookupSoft
MultiarchDebian.Reduction.coreDeps
MultiarchDebian.Reduction.declConf
MultiarchDebian.Reduction.declDependees
MultiarchDebian.Reduction.declProv
MultiarchDebian.Reduction.dependees
MultiarchDebian.Reduction.multiarch_debian_completeness
MultiarchDebian.Reduction.multiarch_debian_retraction
MultiarchDebian.Reduction.multiarch_debian_soundness
MultiarchDebian.Reduction.reduce
MultiarchDebian.Reduction.reduceAtom
MultiarchDebian.Reduction.reduceClause
MultiarchDebian.Reduction.reduceConf
MultiarchDebian.Reduction.reduceDeps
MultiarchDebian.Reduction.reduceInst
MultiarchDebian.Reduction.reduceProv
MultiarchDebian.Reduction.reduceReal
MultiarchDebian.Reduction.reduceRec
MultiarchDebian.Reduction.versions

Opam.Reduction.Locality.clsVersions_reduceReal
Opam.Reduction.Locality.declarers
Opam.Reduction.Locality.dependeesBy_lookupOrig
Opam.Reduction.Locality.dependees_lookupClassCore
Opam.Reduction.Locality.dependees_lookupDisjunctCore
Opam.Reduction.Locality.dependees_lookupOrig
Opam.Reduction.Locality.dependees_lookupOrigCore
Opam.Reduction.Locality.dependees_lookupRoot
Opam.Reduction.Locality.dependees_lookupRootCore
Opam.Reduction.Locality.versions_class_mono
Opam.Reduction.Locality.versions_lookupClass
Opam.Reduction.Locality.versions_lookupClassCore
Opam.Reduction.Locality.versions_lookupOrig
Opam.Reduction.Locality.versions_lookupOrigCore
Opam.Reduction.Locality.versions_lookupRootCore
Opam.Reduction.clsForms
Opam.Reduction.clsPkgs
Opam.Reduction.clsSel
Opam.Reduction.clsVersions
Opam.Reduction.coreResolution
Opam.Reduction.dependees
Opam.Reduction.dependeesBy
Opam.Reduction.encR
Opam.Reduction.encodeOF
Opam.Reduction.opamResolution
Opam.Reduction.opam_completeness
Opam.Reduction.opam_core_completeness
Opam.Reduction.opam_core_retraction
Opam.Reduction.opam_core_soundness
Opam.Reduction.opam_retraction
Opam.Reduction.opam_soundness
Opam.Reduction.reduce
Opam.Reduction.reduceDeps
Opam.Reduction.reduceReal
Opam.Reduction.rootPkg
Opam.Reduction.srcVersions
Opam.Reduction.versSetBy
Opam.Reduction.versions
Opam.depexts
Opam.mem_depexts

Cargo.Reduction.Locality.claimants
Cargo.Reduction.Locality.dependees_lookupDecision
Cargo.Reduction.Locality.dependees_lookupFeaturePackage
Cargo.Reduction.Locality.dependees_lookupGranular
Cargo.Reduction.Locality.dependees_lookupRoot
Cargo.Reduction.Locality.dependees_lookupSlot
Cargo.Reduction.Locality.dependees_reduceDeps
Cargo.Reduction.Locality.dependees_reduceDepsInert
Cargo.Reduction.Locality.fdefFibre
Cargo.Reduction.Locality.reads
Cargo.Reduction.Locality.supportAt
Cargo.Reduction.Locality.versions_class_mono
Cargo.Reduction.Locality.versions_lookupClass
Cargo.Reduction.Locality.versions_lookupDecision
Cargo.Reduction.Locality.versions_lookupFeaturePackage
Cargo.Reduction.Locality.versions_lookupGranular
Cargo.Reduction.Locality.versions_lookupRoot
Cargo.Reduction.Locality.versions_lookupSlot
Cargo.Reduction.Locality.versions_reduceRealClass
Cargo.Reduction.Locality.versions_reduceRealDecision
Cargo.Reduction.Locality.versions_reduceRealFeaturePackage
Cargo.Reduction.Locality.versions_reduceRealGranular
Cargo.Reduction.Locality.versions_reduceRealRoot
Cargo.Reduction.Locality.versions_reduceRealSlot
Cargo.Reduction.cargoResolution
Cargo.Reduction.cargo_completeness
Cargo.Reduction.cargo_retraction
Cargo.Reduction.cargo_soundness
Cargo.Reduction.coreResolution
Cargo.Reduction.dependees
Cargo.Reduction.dependeesBy
Cargo.Reduction.evalReq
Cargo.Reduction.evalReqBy
Cargo.Reduction.features
Cargo.Reduction.linkRel
Cargo.Reduction.parents
Cargo.Reduction.reduce
Cargo.Reduction.reduceDeps
Cargo.Reduction.reduceReal
Cargo.Reduction.versions
Cargo.Reduction.versions_class_reduceReal
Cargo.csAdmits
Cargo.csHolds
Cargo.rangeEval
Cargo.rgHolds

Alpine.Reduction.Locality.dependees_lookupDisjunctCore
Alpine.Reduction.Locality.dependees_lookupOrig
Alpine.Reduction.Locality.dependees_lookupOrigCore
Alpine.Reduction.Locality.dependees_lookupProv
Alpine.Reduction.Locality.dependees_lookupProvCore
Alpine.Reduction.Locality.dependees_lookupRoot
Alpine.Reduction.Locality.dependees_lookupRootCore
Alpine.Reduction.Locality.versions_lookupOrig
Alpine.Reduction.Locality.versions_lookupOrigCore
Alpine.Reduction.Locality.versions_lookupRootCore
Alpine.Reduction.alpine_completeness
Alpine.Reduction.alpine_core_completeness
Alpine.Reduction.alpine_core_retraction
Alpine.Reduction.alpine_core_soundness
Alpine.Reduction.alpine_retraction
Alpine.Reduction.alpine_soundness
Alpine.Reduction.attachAt
Alpine.Reduction.dependees
Alpine.Reduction.encReq
Alpine.Reduction.installIfFibre
Alpine.Reduction.installIfForm
Alpine.Reduction.match_attachAt
Alpine.Reduction.reduce
Alpine.Reduction.reduceDeps
Alpine.Reduction.reduceReal
Alpine.Reduction.req_coreResolution
Alpine.Reduction.req_decode
Alpine.Reduction.rootPkg
Alpine.Reduction.versions

Npm.Reduction.Locality.dependees_lookupDesc
Npm.Reduction.Locality.dependees_lookupGranular
Npm.Reduction.Locality.dependees_lookupIntermediate
Npm.Reduction.Locality.dependees_lookupLink
Npm.Reduction.Locality.dependees_lookupSight
Npm.Reduction.Locality.versions_lookupDesc
Npm.Reduction.Locality.versions_lookupGranular
Npm.Reduction.Locality.versions_intermediate_mono
Npm.Reduction.Locality.versions_lookupIntermediate
Npm.Reduction.Locality.versions_lookupLink
Npm.Reduction.Locality.versions_lookupSight
Npm.Reduction.dependees
Npm.Reduction.dependees_reducedNames
Npm.Reduction.embedRoot
Npm.Reduction.lookup_resolution
Npm.Reduction.npm_completeness
Npm.Reduction.npm_retraction
Npm.Reduction.npm_soundness
Npm.Reduction.peer_installed
Npm.Reduction.reached_reduceReal
Npm.Reduction.reduce
Npm.Reduction.reduceDeps
Npm.Reduction.reduceReal
Npm.Reduction.sight
Npm.Reduction.versions
Npm.rootPkg

NpmPlacement.Reduction.Locality.dependees_lookupAbsent
NpmPlacement.Reduction.Locality.dependees_lookupOccupant
NpmPlacement.Reduction.Locality.dependees_lookupRoot
NpmPlacement.Reduction.Locality.dependees_lookupWalk
NpmPlacement.Reduction.Locality.edgeAtom
NpmPlacement.Reduction.Locality.occupantAtoms_parts
NpmPlacement.Reduction.Locality.versions_lookupLocation
NpmPlacement.Reduction.Locality.versions_lookupLocation_sub
NpmPlacement.Reduction.Locality.versions_lookupWalk
NpmPlacement.Reduction.Locality.versions_lookupWalk_sub
NpmPlacement.Reduction.npm_placement_completeness
NpmPlacement.Reduction.npm_placement_retraction
NpmPlacement.Reduction.npm_placement_soundness
NpmPlacement.Reduction.npm_placement_soundness_of
NpmPlacement.Reduction.reachableOf
NpmPlacement.Reduction.reachableOf_reachable
NpmPlacement.Reduction.reduce
NpmPlacement.Reduction.reduceDeps
NpmPlacement.Reduction.reduceReal
NpmPlacement.Reduction.tr
NpmPlacement.Reduction.tr_resolution
NpmPlacement.edgesOf
NpmPlacement.edgesOfBy

VersionFormulaCarries.decode_carries
VersionFormulaCarries.encode_carries
ConflictCarries.decode_carries
ConflictCarries.encode_carries
ConflictClassCarries.decode_carries
ConflictClassCarries.encode_carries
ConcurrentCarries.decode_carries
ConcurrentCarries.encode_carries
PeerDependencyCarries.decode_carries
PeerDependencyCarries.encode_carries
FeatureCarries.decode_carries
FeatureCarries.encode_carries
VisibilityCarries.decode_carries
VisibilityCarries.encode_carries
PackageFormulaCarries.decode_carries
PackageFormulaCarries.encode_carries
VariableFormulaCarries.decode_carries
VariableFormulaCarries.encode_carries
VirtualCarries.decode_carries
VirtualCarries.encode_carries
ConcurrentFeatureCarries.decode_carries
ConcurrentFeatureCarries.encode_carries
PlacementCarries.decode_carries
PlacementCarries.encode_carries

# structural lifts
CarryConflictClass.NatCarry.Lift.lift
CarryConflictClass.NatCarry.Lift.lift_round_trip
CarryConflictClass.NatCarry.Lift.lift_correct
CarryConflictClass.NatCarry.Lift.lift_sound
CarryConflictClass.NatCarry.Lift.lift_complete
CarryConflictClass.NatCarry.Lift.recog_spec
CarryConflictClass.NatCarry.Lift.recog_reduce
CarryConflictClass.NatCarry.Lift.mem_liftReal
CarryConflictClass.NatCarry.Lift.mem_liftDeps
CarryConflictClass.NatCarry.Lift.mem_liftCls
CarryConflictClass.NatCarry.Lift.embedW_correct
CarryConflictClass.NatCarry.Codec.encodeW_embedW
CarryConflictClass.NatCarry.Codec.decodeW_embedW
CarryConcurrent.NatCarry.Lift.lift
CarryConcurrent.NatCarry.Lift.lift_round_trip
CarryConcurrent.NatCarry.Lift.lift_correct
CarryConcurrent.NatCarry.Lift.lift_sound
CarryConcurrent.NatCarry.Lift.lift_complete
CarryConcurrent.NatCarry.Lift.lift_canonical
CarryConcurrent.NatCarry.Lift.recName_spec
CarryConcurrent.NatCarry.Lift.recInt_spec
CarryConcurrent.NatCarry.Lift.embedW_correct
CarryConcurrent.NatCarry.Codec.encodeW_embedW
CarryConcurrent.NatCarry.Codec.decodeW_embedW
CarryConcurrent.NatCarry.Lift.mem_lift_deps
CarryConcurrent.NatCarry.Lift.readPkg_cases
CarryConcurrent.NatCarry.Codec.gwEqb_inl
CarryConcurrent.Examples.o_lift
CarryConcurrentFeature.NatCarry.Lift.lift
CarryConcurrentFeature.NatCarry.Lift.lift_round_trip
CarryConcurrentFeature.NatCarry.Lift.lift_correct
CarryConcurrentFeature.NatCarry.Lift.lift_sound
CarryConcurrentFeature.NatCarry.Lift.lift_complete
CarryConcurrentFeature.NatCarry.Lift.decode_complete
CarryConcurrentFeature.NatCarry.Lift.root_carried
CarryConcurrentFeature.NatCarry.Lift.fromL_go
CarryConcurrentFeature.NatCarry.Lift.keptL_iff
CarryConcurrentFeature.NatCarry.Lift.absorbed_kept
CarryConcurrentFeature.NatCarry.Lift.mem_lift_real
CarryConcurrentFeature.NatCarry.Lift.mem_lift_depsF
CarryConcurrentFeature.NatCarry.Lift.mem_lift_depsA
CarryConcurrentFeature.NatCarry.Lift.embedW_correct
CarryConcurrentFeature.NatCarry.Codec.encodeW_embedW
CarryConcurrentFeature.NatCarry.Codec.decodeW_embedW
CarryConcurrentFeature.NatCarry.Codec.codec_decode
CarryConcurrentFeature.NatCarry.Codec.codec_encode
CarryConcurrentFeature.EncodeAtI.encode_at_I_differs
CarryConcurrentFeature.NatCarry.Lift.fromL_real_go
CarryConcurrentFeature.NatCarry.Codec.granAt_embedW
CarryConcurrentFeature.NatCarry.Codec.origAt_embedW
CarryConcurrentFeature.NatCarry.Codec.mem_embedVSW_orig
CarryConcurrentFeature.Examples.o_lift
CarryConflict.NatCarry.Lift.lift
CarryConflict.NatCarry.Lift.lift_round_trip
CarryConflict.NatCarry.Lift.lift_correct
CarryConflict.NatCarry.Lift.lift_sound
CarryConflict.NatCarry.Lift.lift_complete
CarryConflict.NatCarry.Lift.recog_spec
CarryConflict.NatCarry.Lift.recog_reduce
CarryConflict.NatCarry.Lift.embedW_correct
CarryConflict.NatCarry.Codec.encodeW_embedW
CarryConflict.NatCarry.Codec.decodeW_embedW
CarryConflict.NatCarry.Lift.mem_lift_deps
CarryConflict.NatCarry.Lift.mem_lift_conf
CarryConflict.NatCarry.Lift.mem_normalForm_conf
CarryFeature.NatCarry.Lift.lift
CarryFeature.NatCarry.Lift.lift_round_trip
CarryFeature.NatCarry.Lift.lift_correct
CarryFeature.NatCarry.Lift.liftR_sound
CarryFeature.NatCarry.Lift.liftR_complete
CarryFeature.NatCarry.Lift.recB_spec
CarryFeature.NatCarry.Lift.recB_reduce
CarryFeature.NatCarry.Lift.rootFP_spec
CarryFeature.NatCarry.Lift.vsW_liftVS
CarryFeature.NatCarry.Lift.embedFSW_empty
CarryFeature.NatCarry.Lift.mem_depsFR
CarryFeature.NatCarry.Lift.liftVS_singleton_iff
CarryFeature.NatCarry.Lift.mem_depsAR
CarryFeature.NatCarry.Lift.embedW_correct
CarryFeature.NatCarry.Codec.encodeW_embedW
CarryFeature.NatCarry.Codec.decodeW_embedW
CarryFeature.Examples.featE_carried
CarryFeature.Examples.featV_lift
CarryPackageFormula.NatCarry.Lift.lift
CarryPackageFormula.NatCarry.Lift.lift_round_trip
CarryPackageFormula.NatCarry.Lift.lift_correct
CarryPackageFormula.NatCarry.Lift.lift_sound
CarryPackageFormula.NatCarry.Lift.lift_complete
CarryPackageFormula.NatCarry.Lift.lift_encode_agrees
CarryPackageFormula.NatCarry.Lift.lift_decode_agrees
CarryPackageFormula.NatCarry.Lift.embedW_correct
CarryPackageFormula.NatCarry.Codec.encodeW_embedW
CarryPackageFormula.NatCarry.Codec.decodeW_embedW
CarryPackageFormula.NatCarry.Lift.mem_lift_deps
CarryPeerDependency.NatCarry.Lift.lift
CarryPeerDependency.NatCarry.Lift.lift_round_trip
CarryPeerDependency.NatCarry.Lift.lift_correct
CarryPeerDependency.NatCarry.Lift.mixed_sound
CarryPeerDependency.NatCarry.Lift.mixed_complete
CarryPeerDependency.NatCarry.Lift.mixed_reduce
CarryPeerDependency.NatCarry.Lift.carryWith_sound
CarryPeerDependency.NatCarry.Lift.carryWith_complete
CarryPeerDependency.NatCarry.Lift.embedW_correct
CarryPeerDependency.NatCarry.Codec.encodeW_embedW
CarryPeerDependency.NatCarry.Codec.decodeW_embedW
CarryPeerDependency.NatCarry.Codec.toCore_fromCore
CarryPeerDependency.NatCarry.Codec.toCore_some
CarryPeerDependency.NatCarry.Lift.okN1_spec
CarryPeerDependency.NatCarry.Lift.okN2_spec
CarryPeerDependency.NatCarry.Lift.okN_spec
CarryPeerDependency.NatCarry.Lift.okD2_spec
CarryPeerDependency.NatCarry.Lift.okD2'_spec
CarryPeerDependency.NatCarry.Lift.okD3_spec
CarryPeerDependency.NatCarry.Lift.okD6_spec
CarryPeerDependency.NatCarry.Lift.okD7_spec
CarryPeerDependency.NatCarry.Lift.okD_spec
CarryPeerDependency.NatCarry.Lift.mem_fixed_real
CarryPeerDependency.NatCarry.Lift.mem_fixed_deps
CarryPeerDependency.NatCarry.Lift.iterP_fixedb
CarryPeerDependency.NatCarry.Lift.iterP_fixed
CarryPeerDependency.NatCarry.Lift.recX
CarryPeerDependency.NatCarry.Lift.recX_fixed
CarryPeerDependency.NatCarry.Lift.lift_mixed
CarryPeerDependency.NatCarry.Lift.mem_lift_real
CarryPeerDependency.NatCarry.Lift.mem_lift_deps
CarryPeerDependency.NatCarry.Lift.mem_lift_peers
CarryPeerDependency.NatCarry.Lift.lift_root
CarryPeerDependency.NatCarry.Lift.carryAll_ok
CarryPeerDependency.NatCarry.Lift.decodePkg_mixed
CarryPeerDependency.NatCarry.Lift.toCore_rdP
CarryPeerDependency.NatCarry.Lift.toCore_gran
CarryPeerDependency.NatCarry.Lift.toCore_name
CarryPeerDependency.NatCarry.Lift.rdP_gr
CarryPeerDependency.NatCarry.Codec.decodeSetW_embedW
CarryPeerDependency.Examples.O_lift
CarryPeerDependency.Examples.c_rounds
CarryPeerDependency.Examples.c_lift
CarryPlacement.NatCarry.Lift.lift
CarryPlacement.NatCarry.Lift.lift_round_trip
CarryPlacement.NatCarry.Lift.lift_correct
CarryPlacement.NatCarry.Lift.lift_sound
CarryPlacement.NatCarry.Lift.lift_complete
CarryPlacement.NatCarry.Lift.recogb_spec
CarryPlacement.NatCarry.Lift.recog_reduce
CarryPlacement.NatCarry.Lift.recog_sound
CarryPlacement.NatCarry.Lift.recog_complete
CarryPlacement.NatCarry.Lift.carry_sound
CarryPlacement.NatCarry.Lift.carry_complete
CarryPlacement.NatCarry.Lift.embedW_correct
CarryPlacement.NatCarry.Lift.unrho_rho
CarryPlacement.NatCarry.Lift.unrho_some
CarryPlacement.NatCarry.Lift.mem_encode_carry
CarryPlacement.NatCarry.Lift.mem_decode_carry
CarryPlacement.NatCarry.Codec.encodeW_embedW
CarryPlacement.NatCarry.Codec.decodeW_embedW
CarryPlacement.NatCarry.Codec.encodeW_embedInst
CarryPlacement.NatCarry.Lift.mem_liftReal_any
CarryPlacement.NatCarry.Lift.mem_liftRel_any
CarryPlacement.NatCarry.Lift.mem_carryRoot_iff
CarryPlacement.NatCarry.Lift.mem_markNames
CarryVariableFormula.NatCarry.Lift.lift
CarryVariableFormula.NatCarry.Lift.lift_round_trip
CarryVariableFormula.NatCarry.Lift.lift_correct
CarryVariableFormula.NatCarry.Lift.carry_sound
CarryVariableFormula.NatCarry.Lift.carry_complete
CarryVariableFormula.NatCarry.Lift.embedW_normalForm_correct
CarryVariableFormula.NatCarry.Lift.hasValues_spec
CarryVariableFormula.NatCarry.Lift.fillDom_values
CarryVariableFormula.NatCarry.Lift.lift_reduce
CarryVariableFormula.NatCarry.Codec.encodeW_embedW
CarryVariableFormula.NatCarry.Codec.decodeW_embedW
CarryVariableFormula.NatCarry.reduce_normalForm
CarryVariableFormula.NatCarry.mem_liftAtoms_any
CarryVariableFormula.NatCarry.mem_normalForm_deps
CarryVariableFormula.NatCarry.Lift.mem_allNames
CarryVirtual.NatCarry.Lift.lift
CarryVirtual.NatCarry.Lift.lift_round_trip
CarryVirtual.NatCarry.Lift.lift_correct
CarryVirtual.NatCarry.Lift.liftX_sound
CarryVirtual.NatCarry.Lift.liftX_complete
CarryVirtual.NatCarry.Lift.liftX_reduce
CarryVirtual.NatCarry.Lift.recN_good
CarryVirtual.NatCarry.Lift.recN_reduce
CarryVirtual.NatCarry.Lift.iter_fix
CarryVirtual.NatCarry.Lift.edgeOK_reduce
CarryVirtual.NatCarry.Lift.reduceDeps_fin
CarryVirtual.NatCarry.Lift.recN_greatest
CarryVirtual.NatCarry.Lift.mem_lift_real
CarryVirtual.NatCarry.Lift.mem_lift_deps
CarryVirtual.NatCarry.Lift.mem_lift_prov
CarryVirtual.NatCarry.Codec.encodeW_embedW
CarryVirtual.NatCarry.Codec.encodeW_embedW_nf
CarryVirtual.NatCarry.Codec.decodeW_embedW
CarryVirtual.BadSource.core_unsat
CarryVirtual.BadSource.src_res
CarryVisibility.NatCarry.Lift.lift
CarryVisibility.NatCarry.Lift.lift_round_trip
CarryVisibility.NatCarry.Lift.lift_correct
CarryVisibility.NatCarry.Lift.rootOfCore_embedRoot
CarryVisibility.NatCarry.Lift.visibleW_iff
CarryVisibility.NatCarry.Lift.carry_sound
CarryVisibility.NatCarry.Lift.carry_complete
CarryVisibility.NatCarry.Lift.embedW_sound
CarryVisibility.NatCarry.Lift.embedW_complete
CarryVisibility.NatCarry.Lift.image_correct
CarryVisibility.NatCarry.Lift.liftImage_round_trip
CarryVisibility.NatCarry.Lift.liftImage_correct
CarryVisibility.NatCarry.Codec.encodeW_embedW
CarryVisibility.NatCarry.Codec.encodeW_normal
CarryVisibility.NatCarry.Codec.decodeW_embedW
CarryVisibility.NatCarry.Codec.decodeW_normal
CarryVisibility.NatCarry.Codec.unembed_embedW
CarryVisibility.NatCarry.Codec.reduceReal_normal
CarryVisibility.NatCarry.Codec.reduceDeps_normal
CarryVisibility.NatCarry.Lift.rootOfCore_spec
CarryVisibility.NatCarry.Lift.imageb_spec
CarryVisibility.NatCarry.Lift.lift_spec
CarryVisibility.NatCarry.Lift.mem_liftReal
CarryVisibility.NatCarry.Lift.mem_carriedDeps
CarryVisibility.NatCarry.Lift.soleb_spec
CarryVisibility.NatCarry.Lift.mem_liftPub
CarryVisibility.Examples.k_image_pub
CarryVisibility.Examples.k_lift
CarryVersionFormula.NatCarry.Lift.lift
CarryVersionFormula.NatCarry.Lift.lift_round_trip
CarryVersionFormula.NatCarry.Lift.lift_correct
CarryVersionFormula.NatCarry.Lift.lift_sound
CarryVersionFormula.NatCarry.Lift.lift_complete
CarryVersionFormula.NatCarry.Lift.mem_liftDeps
CarryVersionFormula.NatCarry.Lift.mem_normalForm
CarryVersionFormula.NatCarry.Lift.LeftB
CarryVersionFormula.NatCarry.Lift.ranges_bounds
CarryVersionFormula.NatCarry.Lift.in_elements
CarryVersionFormula.NatCarry.Lift.mem_ranges
CarryVersionFormula.NatCarry.Lift.ranges_starts
CarryVersionFormula.NatCarry.Lift.ranges_sorted
# merging as a normalisation
Core.Merge.merge_fin
Core.AsCalculus.FunctionalInName
Core.AsCalculus.merge
Core.AsCalculus.merge_functionalInName
Core.AsCalculus.merge_resolution_iff
Feature.Merge.merge
Feature.Merge.merge_functionalInName
Feature.Merge.merge_resolution_iff
Feature.Merge.closure_iff
Feature.Merge.Param.merge
Feature.Merge.Param.mem_mergedVS
Feature.Merge.Param.mem_mergedFS
Feature.Merge.Param.mem_merge
Feature.Merge.Param.merge_functional
Feature.Merge.Param.closure_merge
Feature.Merge.Addl.merge
Feature.Merge.Addl.closure_merge
ConcurrentFeature.Merge.merge
ConcurrentFeature.Merge.merge_functionalInName
ConcurrentFeature.Merge.merge_resolution_iff
PeerDependency.Merge.merge
PeerDependency.Merge.mergePeers
PeerDependency.Merge.mem_asDeps
PeerDependency.Merge.mem_mergePeers
PeerDependency.Merge.merge_functionalInName
PeerDependency.Merge.picked_mergedVS
PeerDependency.Merge.concurrent_merge_resolution_iff
PeerDependency.Merge.merge_resolution_iff
CarryFeature.NatCarry.Lift.merge_lift_functionalInName
CarryFeature.NatCarry.Lift.merge_lift_correct
CarryConcurrentFeature.NatCarry.Lift.merge_lift_functionalInName
CarryConcurrentFeature.NatCarry.Lift.merge_lift_correct
CarryConcurrentFeature.NatCarry.Lift.merge_lift_sound
CarryConcurrentFeature.NatCarry.Lift.merge_complete
CarryConcurrentFeature.NatCarry.Lift.merge_lift_correct_own
CarryPeerDependency.NatCarry.Lift.lift_deps_functionalInName
CarryPeerDependency.NatCarry.Lift.codec_real_deps
CarryPeerDependency.NatCarry.Lift.merge_lift_functionalInName
CarryPeerDependency.NatCarry.Lift.merge_lift_correct
CarryConflictClass.NatCarry.Merged.merge_lift_correct
CarryConcurrent.NatCarry.Merged.merge_lift_correct
CarryConcurrentFeature.NatCarry.Merged.merge_lift_correct
CarryConflict.NatCarry.Merged.merge_lift_correct
CarryFeature.NatCarry.Merged.merge_lift_correct
CarryPackageFormula.NatCarry.Merged.merge_lift_correct
CarryPeerDependency.NatCarry.Merged.merge_lift_correct
CarryPlacement.NatCarry.Merged.merge_lift_correct
CarryVariableFormula.NatCarry.Merged.merge_lift_correct
CarryVirtual.NatCarry.Merged.merge_lift_correct
CarryVisibility.NatCarry.Merged.merge_lift_correct
CarryVersionFormula.NatCarry.Merged.merge_lift_correct
LIST
)

expected=$(printf '%s\n' "$names" | grep -c .)

# An installed copy under _opam is on coqtop's default load path and goes
# stale; an absolute -R is what keeps this reading the build tree.
audit() {
  { case "$2" in
      Smoke) printf 'From PackageCalculus Require Import Smoke.\n' ;;
      *) printf 'From PackageCalculus Require %s.\n' "$2" ;;
    esac
    sed -e 's/^/Print Assumptions /' -e 's/$/./' "$1"; } \
  | coqtop -q -R "$theories" PackageCalculus > "$1.out" 2>&1
}

# Loading the libraries is most of the cost (Smoke alone is minutes), so
# each name is audited in a coqtop that loads only its own module: a Carry
# module's names together, Smoke's split into chunks, all run at once.
# Joining the outputs in list order keeps one block per name in order,
# which the failure report below relies on.
jobs=${PAC_AXIOM_JOBS:-$(nproc 2>/dev/null || echo 1)}
[ "$jobs" -le 16 ] || jobs=16
work=$(mktemp -d)
printf '%s\n' "$names" | awk -v jobs="$jobs" -v dir="$work" '
  { m = $0; sub(/\..*/, "", m) }
  m !~ /^Carry/ { m = "Smoke" }
  m != last { k++; last = m; mod[k] = m; n[k] = 0 }
  { line[k, ++n[k]] = $0 }
  END {
    for (i = 1; i <= k; i++) {
      c = (mod[i] == "Smoke") ? jobs : 1
      per = int((n[i] + c - 1) / c)
      for (j = 1; j <= n[i]; j++) {
        f = sprintf("%s/%03d.%03d.%s", dir, i, int((j - 1) / per), mod[i])
        print line[i, j] > f
      }
    }
  }'
for c in "$work"/*.*.*; do audit "$c" "${c##*.}" & done
wait
out=$(for c in "$work"/*.*.*; do
        case "$c" in *.out) ;; *) cat "$c.out" ;; esac
      done)
rm -rf "$work"

if printf '%s\n' "$out" | grep -q 'Error'; then
  printf '%s\n' "$out" | grep -A3 'Error'
  echo "FAIL: a name in the audit list no longer resolves"
  exit 1
fi

closed=$(printf '%s\n' "$out" | grep -c 'Closed under the global context' \
         || true)
echo "axiom-free: $closed/$expected"

if [ "$closed" -ne "$expected" ]; then
  # Print Assumptions emits one block per name, in order, so the block's
  # position in the output is the name that failed.
  tmp=$(mktemp)
  printf '%s\n' "$names" > "$tmp"
  printf '%s\n' "$out" \
    | awk 'NR==FNR { n[++k] = $0; next }
           /Closed under the global context/ { i++; next }
           /Axioms:/ { i++; print "NOT CLOSED: " n[i] }' "$tmp" -
  rm -f "$tmp"
  printf '%s\n' "$out" | grep -A4 'Axioms:'
  echo "FAIL: a product or theorem depends on an axiom"
  exit 1
fi
echo ok
