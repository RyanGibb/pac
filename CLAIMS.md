# Claims

Each numbered definition and theorem of the thesis *A unifying semantics for
package managers*, and the Rocq that backs it, chapter by chapter; then the
evaluation's tables and figures and the scripts and runs that produce them.

## Reading the tables

- **Thesis**: the printed number and title.
- **Rocq**: the names as `Print Assumptions` takes them after
  `From PackageCalculus Require Import Smoke.`, which instantiates each
  calculus's functor at `nat` (`Conflict.Reduction.conflict_soundness` is
  `conflict_soundness` in the module `Reduction` of the functor `Conflict`).
  A lift's names are under its file's own instantiation, after
  `From PackageCalculus Require CarryConflict.` and so on
  (`CarryConflict.NatCarry.Lift.lift_correct`). A name under `Signatures`
  is a module type or functor of `theories/Signatures.v`. A definition is
  backed by the record or predicate that defines it, a reduction by its
  `reduce` and the functions that decode and encode a resolution, a theorem
  by its `Theorem`.
- **File**: under `theories/`. Lines are left out, as they move; the names are
  checked instead (below).
- **Audited**: whether the names are among those `dune build @axioms` checks
  for axioms: `yes`, every name in the row is; `partly`, some are; `no`, none
  is. A name not audited is still covered where an audited theorem uses it.
- **Note**: where the thesis states the item differently from the Rocq, what
  differs; where the Rocq is stronger, only when it matters.

The theorems hold for any parameters satisfying the functors' module types
(names, versions and the rest, as `UsualOrderedType`s); `Smoke.v`'s
instantiation is what lets `Print Assumptions` reach them.

## Checking

```sh
dune build @axioms
```

runs `Print Assumptions` on every name `scripts/check-axioms.sh` lists, each
in a `coqtop` that loads only its own module, and prints

```
axiom-free: 803/803
ok
```

when each is closed under the global context: it depends on no axiom, no
`Admitted` and no `Parameter`. A name that no longer resolves fails with
`FAIL: a name in the audit list no longer resolves`; a name that rests on an
axiom is printed as `NOT CLOSED: <name>` with its axioms, and the run fails.
It takes a few minutes and peaks near 8 GB.

```sh
dune test
```

runs, among the tests, `scripts/check-citations.py`, which fails if this
file names a Rocq name that `theories/` does not define, or if a row's
Audited column disagrees with `scripts/check-axioms.sh`'s list.

## Chapter 3: the Package Calculus

| Thesis | Rocq | File | Audited | Note |
|---|---|---|---|---|
| Def. 3.1.1 Packages | `Core.Package`<br>`Core.Inst` | Core.v | no | $N$ and $V$ are the functor's parameters; $R$ is `inst_real` |
| Def. 3.1.2 Dependency | `Core.DependencyRel`<br>`Core.FunctionalInName`<br>`Core.Merge.merge`<br>`Core.Merge.merge_functionalInName`<br>`Core.Merge.merge_resolution_iff` | Core.v | partly | Functional in name is not part of `Core.Inst`: a theorem that needs it takes it as a hypothesis. `merge` is proved to make it hold and to keep the resolutions |
| Def. 3.1.3 Resolution | `Core.Inst`<br>`Core.IsResolution`<br>`Core.VersionUnique` | Core.v | no | |
| Def. 3.2.1 Version Ordering | `Core` | Core.v | no | the parameter `V : UsualOrderedType` |
| Def. 3.2.2 Version Formula | `VersionFormula.Formula`<br>`VersionFormula.Satisfies`<br>`Core.versions` | VersionFormula.v, Core.v | partly | |
| Def. 3.2.3 Version Formula Dependency | `VersionFormula.DependencyRel` | VersionFormula.v | no | |
| Def. 3.2.4 Version Formula Resolution | `VersionFormula.Inst`<br>`VersionFormula.IsResolution` | VersionFormula.v | no | |
| Def. 3.2.5 Version Formula Semantics | `VersionFormula.eval` | VersionFormula.v | no | |
| Def. 3.2.6 Version Formula Reduction | `VersionFormula.Reduction.reduce`<br>`VersionFormula.Reduction.reduceDeps` | VersionFormula.v | yes | |
| Thm 3.2.7 Version Formula Correctness | `VersionFormula.Reduction.version_formula_correct` | VersionFormula.v | yes | |
| Thm 3.3.1 (NP-completeness) | `Complexity.Reduction.three_sat_correct`<br>`Complexity.Reduction.three_sat_soundness`<br>`Complexity.Reduction.three_sat_completeness`<br>`Complexity.Reduction.reduceReal`<br>`Complexity.Reduction.reduceDeps` | Complexity.v | yes | Only the reduction from 3-SAT is mechanised: a 3-CNF formula is satisfiable iff its instance has a resolution. Membership in NP and the polynomial bounds are argued in the thesis alone, as it says |
| Def. 3.4.1 Package Calculus SAT Encoding | `Complexity.Encoding.satEncoding` | Complexity.v | yes | |
| Thm 3.4.2 SAT Encoding Soundness | `Complexity.Encoding.sat_encoding_soundness` | Complexity.v | yes | |
| Thm 3.4.3 SAT Encoding Completeness | `Complexity.Encoding.sat_encoding_completeness` | Complexity.v | yes | |
| Ex. 3.4.4 | | | | an example |
| Def. 3.4.5 Resolution Ordering | | | | not mechanised |
| Def. 3.4.6 Ordered SAT Encoding | | | | not mechanised; `satEncoding` lists a dependency's versions ascending, and satisfiability does not depend on the order |

## Chapter 4: mise en place

| Thesis | Rocq | File | Audited | Note |
|---|---|---|---|---|
| Def. 4.1 Reduction | `Signatures.Reduction` | Signatures.v | no | a module type, instantiated by each calculus's `AsReduction`. Its Soundness and Completeness take hypotheses of the calculus's own (`SoundnessHyp`, `CompletenessHyp`), which the definition does not have, since the thesis makes each an assumption of every instance (functional in name, Def. 3.1.2; the root without features; $R_M$'s type; Def. 6.3.1); they are `True` but where the rows below say otherwise |
| Def. 4.1.1 Conflict Class | `ConflictClass.ConflictClassRel` | ConflictClass.v | no | |
| Def. 4.1.2 Conflict Class Resolution | `ConflictClass.Inst`<br>`ConflictClass.IsResolution`<br>`ConflictClass.ClassExclusion` | ConflictClass.v | no | |
| Def. 4.1.3 Conflict Class Reduction | `ConflictClass.Reduction.reduce`<br>`ConflictClass.Reduction.reduceReal`<br>`ConflictClass.Reduction.reduceDeps`<br>`ConflictClass.Reduction.classPkgs` | ConflictClass.v | yes | |
| Thm 4.1.4 Conflict Class Soundness | `ConflictClass.Reduction.conflict_class_soundness`<br>`ConflictClass.Reduction.conflictClassResolution` | ConflictClass.v | yes | |
| Thm 4.1.5 Conflict Class Completeness | `ConflictClass.Reduction.conflict_class_completeness`<br>`ConflictClass.Reduction.coreResolution` | ConflictClass.v | yes | |
| Thm 4.1.6 Conflict Class Retraction | `ConflictClass.Reduction.conflict_class_retraction` | ConflictClass.v | yes | the Rocq holds for every set of packages, not only those of $R_\Omega$ |
| Def. 4.2.1 Conflict | `Conflict.ConflictRel` | Conflict.v | no | |
| Def. 4.2.2 Conflict Resolution | `Conflict.Inst`<br>`Conflict.IsResolution` | Conflict.v | no | |
| Def. 4.2.3 Conflict Reduction | `Conflict.Reduction.reduce`<br>`Conflict.Reduction.reduceReal`<br>`Conflict.Reduction.reduceDeps` | Conflict.v | yes | |
| Thm 4.2.4 Conflict Soundness | `Conflict.Reduction.conflict_soundness`<br>`Conflict.Reduction.conflictResolution` | Conflict.v | yes | |
| Thm 4.2.5 Conflict Completeness | `Conflict.Reduction.conflict_completeness`<br>`Conflict.Reduction.coreResolution` | Conflict.v | partly | |
| Thm 4.2.6 Conflict Retraction | `Conflict.Reduction.conflict_retraction` | Conflict.v | yes | the Rocq holds for every set of packages |
| Def. 4.3.1 Granularity Function | `Concurrent.Inst` | Concurrent.v | no | the granularity is the instance's `inst_gran`, into the functor's parameter $G$ |
| Def. 4.3.2 Concurrent Resolution | `Concurrent.Inst`<br>`Concurrent.IsResolution` | Concurrent.v | no | |
| Def. 4.3.3 Concurrent Reduction | `Concurrent.Reduction.reduce`<br>`Concurrent.Reduction.reduceReal`<br>`Concurrent.Reduction.reduceDeps` | Concurrent.v | yes | |
| Thm 4.3.4 Concurrent Soundness | `Concurrent.Reduction.concurrent_soundness`<br>`Concurrent.Reduction.concurrentResolution`<br>`Concurrent.Reduction.parents` | Concurrent.v | partly | the Rocq assumes $\Delta_C$ functional in name, which the theorem leaves to Def. 3.1.2's standing assumption |
| Thm 4.3.5 Concurrent Completeness | `Concurrent.Reduction.concurrent_completeness`<br>`Concurrent.Reduction.coreResolution` | Concurrent.v | partly | |
| Thm 4.3.6 Concurrent Retraction | `Concurrent.Reduction.concurrent_retraction`<br>`Concurrent.ParentDependency` | Concurrent.v | partly | |
| Def. 4.4.1 Peer Dependency | `PeerDependency.PeerDependencyRel`<br>`PeerDependency.Merge.merge`<br>`PeerDependency.Merge.merge_resolution_iff` | PeerDependency.v | partly | no peer theorem needs the peer dependencies functional in name |
| Def. 4.4.2 Peer Dependency Resolution | `PeerDependency.Inst`<br>`PeerDependency.IsResolution` | PeerDependency.v | no | |
| Def. 4.4.3 Peer Dependency Reduction | `PeerDependency.Reduction.reduce`<br>`PeerDependency.Reduction.reduceReal`<br>`PeerDependency.Reduction.reduceDeps`<br>`PeerDependency.Reduction.reduceDepsPeer` | PeerDependency.v | yes | |
| Thm 4.4.4 Peer Dependency Soundness | `PeerDependency.Reduction.peer_soundness`<br>`PeerDependency.Reduction.parents` | PeerDependency.v | partly | |
| Thm 4.4.5 Peer Dependency Completeness | `PeerDependency.Reduction.peer_completeness`<br>`PeerDependency.Reduction.coreResolution` | PeerDependency.v | partly | |
| Thm 4.4.6 Peer Dependency Retraction | `PeerDependency.Reduction.peer_retraction`<br>`Concurrent.ParentDependency` | PeerDependency.v, Concurrent.v | partly | |
| Def. 4.5.1 Public Dependency | `Visibility.PublicDependencyRel` | Visibility.v | no | |
| Def. 4.5.2 Visible Subgraph | `Visibility.InSub`<br>`Visibility.sub` | Visibility.v | no | |
| Def. 4.5.3 Visibility Resolution | `Visibility.Inst`<br>`Visibility.IsResolution` | Visibility.v | no | |
| Def. 4.5.4 Visibility Reduction | `Visibility.Reduction.reduce`<br>`Visibility.Reduction.reduceReal`<br>`Visibility.Reduction.reduceDeps` | Visibility.v | yes | |
| Thm 4.5.5 Visibility Soundness | `Visibility.Reduction.visibility_soundness`<br>`Visibility.Reduction.visibilityResolution` | Visibility.v | partly | |
| Thm 4.5.6 Visibility Completeness | `Visibility.Reduction.visibility_completeness`<br>`Visibility.Reduction.coreResolution` | Visibility.v | partly | |
| Thm 4.5.7 Visibility Retraction | `Visibility.Reduction.visibility_retraction`<br>`Visibility.OriginVisibility`<br>`Concurrent.ParentDependency` | Visibility.v, Concurrent.v | partly | |
| Def. 4.6.1 Feature | `Feature.SupportRel`<br>`Feature.Inst` | Feature.v | no | |
| Def. 4.6.2 Feature Dependency | `Feature.ParameterisedDependencyRel`<br>`Feature.AdditionalDependencyRel`<br>`Feature.Merge.merge`<br>`Feature.Merge.merge_resolution_iff` | Feature.v | partly | no feature theorem needs the dependencies functional in name |
| Def. 4.6.3 Feature Resolution | `Feature.Inst`<br>`Feature.IsResolution` | Feature.v | no | that the root has no features is not part of the instance in the Rocq, but a hypothesis of Feature Soundness alone |
| Def. 4.6.4 Feature Reduction | `Feature.Reduction.reduce`<br>`Feature.Reduction.reduceReal`<br>`Feature.Reduction.reduceDeps`<br>`Feature.Reduction.targets` | Feature.v | yes | |
| Thm 4.6.5 Feature Soundness | `Feature.Reduction.feature_soundness`<br>`Feature.Reduction.featureResolution` | Feature.v | partly | |
| Thm 4.6.6 Feature Completeness | `Feature.Reduction.feature_completeness`<br>`Feature.Reduction.coreResolution` | Feature.v | partly | |
| Thm 4.6.7 Feature Retraction | `Feature.Reduction.feature_retraction` | Feature.v | yes | |
| Def. 4.7.1 Package Formula | `PackageFormula.Formula`<br>`PackageFormula.Satisfies` | PackageFormula.v | no | `PackageFormula` includes the functor `FormulaCalculus`, where most of these are defined |
| Def. 4.7.2 Package Formula Dependency | `PackageFormula.DependencyRel` | PackageFormula.v | no | |
| Def. 4.7.3 Package Formula Resolution | `PackageFormula.Inst`<br>`PackageFormula.IsResolution` | PackageFormula.v | no | |
| Def. 4.7.4 Package Formula Reduction | `PackageFormula.Reduction.reduce`<br>`PackageFormula.Reduction.reduceReal`<br>`PackageFormula.Reduction.reduceDeps`<br>`PackageFormula.Reduction.encode` | PackageFormula.v | partly | |
| Thm 4.7.5 Package Formula Soundness | `PackageFormula.Reduction.package_formula_soundness`<br>`PackageFormula.Reduction.packageFormulaResolution` | PackageFormula.v | partly | |
| Thm 4.7.6 Package Formula Completeness | `PackageFormula.package_formula_completeness`<br>`PackageFormula.Reduction.formula_calculus_completeness`<br>`PackageFormula.Reduction.coreResolution` | PackageFormula.v | partly | |
| Thm 4.7.7 Package Formula Retraction | `PackageFormula.Reduction.package_formula_retraction` | PackageFormula.v | yes | the Rocq holds for every set of packages |
| Def. 4.8.1 Variable Formula | `VariableFormula.Formula`<br>`VariableFormula.Satisfies` | VariableFormula.v | no | |
| Def. 4.8.2 Variable Formula Resolution | `VariableFormula.Inst`<br>`VariableFormula.IsResolution` | VariableFormula.v | no | |
| Def. 4.8.3 Variable Formula Reduction | `VariableFormula.Reduction.reduce`<br>`VariableFormula.Reduction.reduceReal`<br>`VariableFormula.Reduction.reduceDeps` | VariableFormula.v | yes | the Rocq reduces through the Package Formula Reduction over names $N + X$ and versions $V + Y$, a variable's negated atom becoming the complement in $Y_x$; the same instance up to disjunct names: two comparisons on a variable with the same value set in $Y_x$ (e.g. $x \geq b$ and $x > a$ with $Y_x = \{a, b\}$) name one disjunct in the Rocq and two in the thesis |
| Thm 4.8.4 Variable Formula Soundness | `VariableFormula.Reduction.variable_formula_soundness`<br>`VariableFormula.Reduction.assignment` | VariableFormula.v | yes | |
| Thm 4.8.5 Variable Formula Completeness | `VariableFormula.Reduction.variable_formula_completeness`<br>`VariableFormula.Reduction.coreResolution` | VariableFormula.v | partly | |
| Thm 4.8.6 Variable Formula Retraction | `VariableFormula.Reduction.variable_formula_retraction` | VariableFormula.v | yes | the Rocq holds for every set of packages |
| Def. 4.9.1 Virtual Package Provides | `Virtual.ProvidesRel` | Virtual.v | no | |
| Def. 4.9.2 Virtual Package Resolution | `Virtual.Inst`<br>`Virtual.IsResolution` | Virtual.v | no | |
| Def. 4.9.3 Virtual Package Reduction | `Virtual.Reduction.reduce`<br>`Virtual.Reduction.reduceReal`<br>`Virtual.Reduction.reduceDeps`<br>`Virtual.Reduction.selectorVersions` | Virtual.v | yes | |
| Thm 4.9.4 Virtual Package Soundness | `Virtual.Reduction.virtual_soundness`<br>`Virtual.Reduction.virtualResolution` | Virtual.v | partly | |
| Thm 4.9.5 Virtual Package Completeness | `Virtual.Reduction.virtual_completeness`<br>`Virtual.Reduction.coreResolution` | Virtual.v | partly | the Rocq assumes $\Delta_\Pi$ functional in name, which the theorem leaves to Def. 3.1.2's standing assumption; Virtual has no `merge` to discharge it |
| Thm 4.9.6 Virtual Package Retraction | `Virtual.Reduction.virtual_retraction`<br>`Virtual.ProviderDependency` | Virtual.v | partly | |
| Def. 4.10.1 Singular Dependency | | | | not mechanised |
| Def. 4.10.2 Singular Dependency Resolution | | | | not mechanised; the thesis states no theorem, and calls the reduction trivial |
| Def. 4.11.1 Build Graph | | | | not mechanised |
| Def. 4.11.2 Optional Dependency | | | | not mechanised; that optional dependencies leave the resolutions unchanged is argued in prose |
| Ex. 4.11.3 | | | | an example |

## Chapter 5: package managers, à la carte

| Thesis | Rocq | File | Audited | Note |
|---|---|---|---|---|
| Def. 5.1.1 Concurrent Feature Resolution | `ConcurrentFeature.Inst`<br>`ConcurrentFeature.IsResolution` | ConcurrentFeature.v | no | that the root has no features is a hypothesis of Concurrent Feature Soundness alone |
| Def. 5.1.2 Concurrent Feature Reduction | `ConcurrentFeature.Reduction.reduce`<br>`ConcurrentFeature.Reduction.reduceReal`<br>`ConcurrentFeature.Reduction.reduceDeps` | ConcurrentFeature.v | yes | |
| Thm 5.1.3 Concurrent Feature Soundness | `ConcurrentFeature.Reduction.concurrent_feature_soundness`<br>`ConcurrentFeature.Reduction.concurrentFeatureResolution`<br>`ConcurrentFeature.Reduction.parents` | ConcurrentFeature.v | partly | |
| Thm 5.1.4 Concurrent Feature Completeness | `ConcurrentFeature.Reduction.concurrent_feature_completeness`<br>`ConcurrentFeature.Reduction.coreResolution` | ConcurrentFeature.v | partly | |
| Thm 5.1.5 Concurrent Feature Retraction | `ConcurrentFeature.Reduction.concurrent_feature_retraction`<br>`ConcurrentFeature.ParentDependency` | ConcurrentFeature.v | partly | |
| Thm 5.2.1 Version Formula Locality | `VersionFormula.Reduction.Locality.versions_lookup`<br>`VersionFormula.Reduction.Locality.dependees_lookup` | VersionFormula.v | yes | |
| Thm 5.2.2 Conflict Class Locality | `ConflictClass.Reduction.Locality.versions_lookupOrig`<br>`ConflictClass.Reduction.Locality.dependees_lookupOrig`<br>`ConflictClass.Reduction.Locality.versions_lookupClass`<br>`ConflictClass.Reduction.Locality.dependees_lookupClass` | ConflictClass.v | yes | |
| Thm 5.2.3 Conflict Locality | `Conflict.Reduction.Locality.versions_lookupOrig`<br>`Conflict.Reduction.Locality.dependees_lookupOrig`<br>`Conflict.Reduction.Locality.dependees_lookupAbsent` | Conflict.v | yes | |
| Thm 5.2.4 Concurrent Locality | `Concurrent.Reduction.Locality.versions_lookupGranular`<br>`Concurrent.Reduction.Locality.dependees_lookupGranular`<br>`Concurrent.Reduction.Locality.versions_lookupIntermediate`<br>`Concurrent.Reduction.Locality.dependees_lookupIntermediate` | Concurrent.v | yes | |
| Thm 5.2.5 Peer Dependency Locality | `PeerDependency.Reduction.Locality.versions_lookupGranular`<br>`PeerDependency.Reduction.Locality.dependees_lookupGranular`<br>`PeerDependency.Reduction.Locality.versions_lookupIntermediate`<br>`PeerDependency.Reduction.Locality.dependees_lookupIntermediate` | PeerDependency.v | yes | |
| Thm 5.2.6 Visibility Locality | `Visibility.Reduction.Locality.versions_lookupOccurrence`<br>`Visibility.Reduction.Locality.dependees_lookupOccurrence`<br>`Visibility.Reduction.Locality.versions_lookupIntermediate`<br>`Visibility.Reduction.Locality.dependees_lookupIntermediate`<br>`Visibility.Reduction.Locality.versions_lookupAgreement`<br>`Visibility.Reduction.Locality.dependees_lookupAgreement` | Visibility.v | yes | |
| Thm 5.2.7 Feature Locality | `Feature.Reduction.Locality.versions_lookupOrig`<br>`Feature.Reduction.Locality.dependees_lookupOrig`<br>`Feature.Reduction.Locality.versions_lookupFeaturePackage`<br>`Feature.Reduction.Locality.dependees_lookupFeaturePackage` | Feature.v | yes | |
| Thm 5.2.8 Package Formula Locality | `PackageFormula.Reduction.Locality.versions_lookupOrig`<br>`PackageFormula.Reduction.Locality.dependees_lookupOrig`<br>`PackageFormula.Reduction.Locality.versions_lookupDisjunct`<br>`PackageFormula.Reduction.Locality.dependees_lookupDisjunct`<br>`PackageFormula.Reduction.Locality.dependees_lookupAbsent` | PackageFormula.v | yes | the Disjunct case reads $R_\Psi$ only at the names under a negation in $\chi_i$ (`dependees_lookupDisjunctBy`, and `encode_agreeNeg_aux` over `negNames`) |
| Thm 5.2.9 Variable Formula Locality | `VariableFormula.Reduction.Locality.versions_lookupOrig`<br>`VariableFormula.Reduction.Locality.dependees_lookupOrig`<br>`VariableFormula.Reduction.Locality.versions_lookupVar`<br>`VariableFormula.Reduction.Locality.dependees_lookupVar`<br>`VariableFormula.Reduction.Locality.versions_lookupDisjunct`<br>`VariableFormula.Reduction.Locality.dependees_lookupDisjunct`<br>`VariableFormula.Reduction.Locality.dependees_lookupAbsent` | VariableFormula.v | yes | the Disjunct case reads $R$ as in Thm 5.2.8 |
| Thm 5.2.10 Virtual Package Locality | `Virtual.Reduction.Locality.versions_lookupOrig`<br>`Virtual.Reduction.Locality.dependees_lookupOrig`<br>`Virtual.Reduction.Locality.versions_lookupSelector`<br>`Virtual.Reduction.Locality.dependees_lookupSelector` | Virtual.v | yes | |
| Def. 5.3.1 Lift | `Signatures.Carrying`<br>`Signatures.CoreCalculus` | Signatures.v | no | the module type `IsLift` of the functor `Carrying`, with `lift_round_trip`, `lift_resolutions`, `lift_idempotent` and `lift_correct` (Soundness and Completeness); each lift instantiates it (Def. 5.3.2, Appendix A). The definition leaves three things to the thesis's standing assumptions (functional in name, Def. 3.1.2; the root without features; every $Y_x$ non-empty) and to Appendix A, which states the rest per lift: the lift takes what the reduction erases (the granularity, Variable Formula's value sets); Round-Trip and Resolutions take hypotheses of the lift's own (`RoundTripHyp`, `ResolutionsHyp`); and Soundness and Completeness are proved for core instances functional in name (`lift_correct`), and for every core instance $I$ with $\mathit{lift}(\mathit{merge}(I))$ (`Merged.merge_lift_correct`). Every lift's `lift_correct` but Virtual's holds without the hypothesis |
| Def. 5.3.2 Conflict Class Lift | `CarryConflictClass.NatCarry.Lift.lift`<br>`CarryConflictClass.NatCarry.Lift.recog_spec`<br>`CarryConflictClass.NatCarry.Lift.lift_round_trip`<br>`CarryConflictClass.NatCarry.Lift.lift_correct`<br>`ConflictClass.Reduction.Lifting.conflict_class_lift_resolutions`<br>`ConflictClass.Reduction.Lifting.conflict_class_lift_idempotent` | CarryConflictClass.v, ConflictClass.v | yes | |
| Def. 5.4.1 Representative | `Crossing.Representative`<br>`PackageFormula.AsRepresentative.decoded`<br>`PackageFormula.AsRepresentative.encoded`<br>`ConcurrentFeature.AsRepresentative.decoded`<br>`ConcurrentFeature.AsRepresentative.encoded` | Crossing.v, PackageFormula.v, ConcurrentFeature.v | partly | |
| Def. 5.4.2 Combined Instance | `Crossing.combine` | Crossing.v | yes | `Crossing` is a functor over any two reductions with representatives; `Smoke.v` applies it to the Package Formula and Concurrent Feature Reductions |
| Thm 5.4.3 Crossing Soundness | `Crossing.crossing_soundness` | Crossing.v | yes | |
| Thm 5.4.4 Crossing Completeness | `Crossing.crossing_completeness`<br>`Crossing.restrict_encodeBoth` | Crossing.v | yes | |

Concurrent Feature Locality, which the thesis leaves out of §5.2, is
mechanised too: `ConcurrentFeature.Reduction.Locality`, its lemmas audited.

## Appendix A: lifts

Each lift is the module `Lift` of a `theories/Carry<Calculus>.v`, with its
recognition, Round-Trip (`lift_round_trip`) and Soundness and Completeness
(`lift_correct`, and `Merged.merge_lift_correct` after `merge`); Resolutions
and Idempotent are the calculus's own `Reduction.Lifting` lemmas, which
`lift_resolutions` and `lift_idempotent` restate.

| Thesis | Rocq | File | Audited | Note |
|---|---|---|---|---|
| Def. A.2.1 Version Formula Lift | `CarryVersionFormula.NatCarry.Lift.lift`<br>`CarryVersionFormula.NatCarry.Lift.lift_round_trip`<br>`CarryVersionFormula.NatCarry.Lift.lift_correct`<br>`VersionFormula.Reduction.Lifting.normalForm`<br>`VersionFormula.Reduction.Lifting.version_formula_lift_resolutions`<br>`VersionFormula.Reduction.Lifting.version_formula_lift_idempotent` | CarryVersionFormula.v, VersionFormula.v | yes | |
| Def. A.3.1 Conflict Lift | `CarryConflict.NatCarry.Lift.lift`<br>`CarryConflict.NatCarry.Lift.recog_spec`<br>`CarryConflict.NatCarry.Lift.lift_round_trip`<br>`CarryConflict.NatCarry.Lift.lift_correct`<br>`Conflict.Reduction.Lifting.conflict_lift_resolutions`<br>`Conflict.Reduction.Lifting.conflict_lift_idempotent` | CarryConflict.v, Conflict.v | yes | |
| Def. A.4.1 Concurrent Lift | `CarryConcurrent.NatCarry.Lift.lift`<br>`CarryConcurrent.NatCarry.Lift.recName_spec`<br>`CarryConcurrent.NatCarry.Lift.recInt_spec`<br>`CarryConcurrent.NatCarry.Lift.lift_round_trip`<br>`CarryConcurrent.NatCarry.Lift.lift_correct`<br>`Concurrent.Reduction.Lifting.concurrent_lift_resolutions`<br>`Concurrent.Reduction.Lifting.concurrent_lift_idempotent` | CarryConcurrent.v, Concurrent.v | yes | Round-Trip assumes $\Delta_C$ functional in name, as §A.4 says |
| Def. A.5.1 Peer Lift | `CarryPeerDependency.NatCarry.Lift.lift`<br>`CarryPeerDependency.NatCarry.Lift.okN_spec`<br>`CarryPeerDependency.NatCarry.Lift.okD_spec`<br>`CarryPeerDependency.NatCarry.Lift.lift_round_trip`<br>`CarryPeerDependency.NatCarry.Lift.lift_correct`<br>`PeerDependency.Reduction.Lifting.peer_lift_resolutions`<br>`PeerDependency.Reduction.Lifting.peer_lift_idempotent` | CarryPeerDependency.v, PeerDependency.v | yes | Resolutions assumes Parent Dependency, as §A.5 says |
| Def. A.6.1 Visibility Lift | `CarryVisibility.NatCarry.Lift.lift`<br>`CarryVisibility.NatCarry.Lift.imageb_spec`<br>`CarryVisibility.NatCarry.Lift.lift_round_trip`<br>`CarryVisibility.NatCarry.Lift.lift_correct`<br>`Visibility.Reduction.Lifting.visibility_lift_resolutions`<br>`Visibility.Reduction.Lifting.visibility_lift_idempotent` | CarryVisibility.v, Visibility.v | yes | Resolutions assumes Origin Visibility and Parent Dependency, as §A.6 says |
| Def. A.7.1 Feature Lift | `CarryFeature.NatCarry.Lift.lift`<br>`CarryFeature.NatCarry.Lift.recB_spec`<br>`CarryFeature.NatCarry.Lift.lift_round_trip`<br>`CarryFeature.NatCarry.Lift.lift_correct`<br>`Feature.Reduction.Lifting.feature_lift_resolutions`<br>`Feature.Reduction.Lifting.feature_lift_idempotent` | CarryFeature.v, Feature.v | yes | Round-Trip assumes the root has no features and $\Delta_f$, $\Delta_a$ functional in name, as §A.7 says |
| Def. A.8.1 Package Formula Lift | `CarryPackageFormula.NatCarry.Lift.lift`<br>`CarryPackageFormula.NatCarry.Lift.lift_round_trip`<br>`CarryPackageFormula.NatCarry.Lift.lift_correct`<br>`PackageFormula.Reduction.Lifting.package_formula_lift_resolutions`<br>`PackageFormula.Reduction.Lifting.package_formula_lift_idempotent` | CarryPackageFormula.v, PackageFormula.v | yes | |
| Def. A.9.1 Variable Formula Lift | `CarryVariableFormula.NatCarry.Lift.lift`<br>`CarryVariableFormula.NatCarry.Lift.hasValues_spec`<br>`CarryVariableFormula.NatCarry.Lift.lift_round_trip`<br>`CarryVariableFormula.NatCarry.Lift.lift_correct`<br>`VariableFormula.Reduction.Lifting.variable_formula_lift_resolutions`<br>`VariableFormula.Reduction.Lifting.variable_formula_lift_idempotent` | CarryVariableFormula.v, VariableFormula.v | yes | Round-Trip assumes every $Y_x$ non-empty, as §A.9 says |
| Def. A.10.1 Virtual Lift | `CarryVirtual.NatCarry.Lift.lift`<br>`CarryVirtual.NatCarry.Lift.recN_good`<br>`CarryVirtual.NatCarry.Lift.recN_greatest`<br>`CarryVirtual.NatCarry.Lift.lift_round_trip`<br>`CarryVirtual.NatCarry.Lift.lift_correct`<br>`Virtual.Reduction.Lifting.virtual_lift_resolutions`<br>`Virtual.Reduction.Lifting.virtual_lift_idempotent` | CarryVirtual.v, Virtual.v | yes | the one lift whose Soundness and Completeness need the core instance functional in name |
| Def. A.11.1 Concurrent Feature Lift | `CarryConcurrentFeature.NatCarry.Lift.lift`<br>`CarryConcurrentFeature.NatCarry.Lift.lift_round_trip`<br>`CarryConcurrentFeature.NatCarry.Lift.lift_correct`<br>`CarryConcurrentFeature.EncodeAtI.encode_at_I_differs`<br>`ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_resolutions`<br>`ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_idempotent` | CarryConcurrentFeature.v, ConcurrentFeature.v | yes | Round-Trip assumes the root has no features, as §A.11 says |

## Chapter 6: modelling real package managers

| Thesis | Rocq | File | Audited | Note |
|---|---|---|---|---|
| Def. 6.1.1 Debian Package Calculus | `Debian.Inst` | Debian.v | no | |
| Def. 6.1.2 Debian Resolution | `Debian.IsResolution`<br>`Debian.Match`<br>`Debian.matchb` | Debian.v | partly | |
| Def. 6.1.3 Debian Reduction | `Debian.Reduction.reduce`<br>`Debian.Reduction.reduceReal`<br>`Debian.Reduction.reduceDeps`<br>`Debian.Reduction.dependees`<br>`Debian.Reduction.versions` | Debian.v | yes | |
| Thm 6.1.4 Debian Soundness | `Debian.Reduction.debian_soundness`<br>`Debian.Reduction.debianResolution` | Debian.v | partly | |
| Thm 6.1.5 Debian Completeness | `Debian.Reduction.debian_completeness`<br>`Debian.Reduction.coreResolution` | Debian.v | partly | |
| Thm 6.1.6 Debian Retraction | `Debian.Reduction.debian_retraction` | Debian.v | yes | the Rocq holds for every set of packages |
| Thm 6.1.7 Debian Locality | `Debian.Reduction.Locality.versions_lookupOrig`<br>`Debian.Reduction.Locality.dependees_lookupOrig`<br>`Debian.Reduction.Locality.versions_lookupDisjunct`<br>`Debian.Reduction.Locality.dependees_lookupDisjunct`<br>`Debian.Reduction.Locality.versions_lookupSoft`<br>`Debian.Reduction.Locality.dependees_lookupSoft`<br>`Debian.Reduction.Locality.versions_lookupSelector`<br>`Debian.Reduction.Locality.dependees_lookupSelector`<br>`Debian.Reduction.Locality.dependees_lookupAbsent` | Debian.v | yes | a lemma per case |
| Def. 6.1.8 Multiarch Debian Package Calculus | `MultiarchDebian.Inst`<br>`MultiarchDebian.classOf` | MultiarchDebian.v | no | |
| Def. 6.1.9 Multiarch Debian Resolution | `MultiarchDebian.IsResolution`<br>`MultiarchDebian.Match`<br>`MultiarchDebian.ConflictMatch` | MultiarchDebian.v | no | |
| Def. 6.1.10 Multiarch Debian Reduction | `MultiarchDebian.Reduction.reduce`<br>`MultiarchDebian.Reduction.reduceInst`<br>`MultiarchDebian.Reduction.dependees`<br>`MultiarchDebian.Reduction.declDependees` | MultiarchDebian.v | yes | reduces to the Debian Package Calculus |
| Thm 6.1.11 Multiarch Debian Soundness | `MultiarchDebian.Reduction.multiarch_debian_soundness` | MultiarchDebian.v | yes | the Rocq assumes every real package's architecture configured, which in the thesis is $R_M$'s type (Def. 6.1.8) |
| Thm 6.1.12 Multiarch Debian Completeness | `MultiarchDebian.Reduction.multiarch_debian_completeness` | MultiarchDebian.v | yes | the same hypothesis |
| Thm 6.1.13 Multiarch Debian Retraction | `MultiarchDebian.Reduction.multiarch_debian_retraction` | MultiarchDebian.v | yes | |
| Thm 6.1.14 Multiarch Debian Locality | `MultiarchDebian.Reduction.Locality.versions_lookupOrig`<br>`MultiarchDebian.Reduction.Locality.versions_lookupOrig_pseudo`<br>`MultiarchDebian.Reduction.Locality.dependees_lookupOrig`<br>`MultiarchDebian.Reduction.Locality.versions_lookupDisjunct`<br>`MultiarchDebian.Reduction.Locality.dependees_lookupDisjunct`<br>`MultiarchDebian.Reduction.Locality.versions_lookupSoft`<br>`MultiarchDebian.Reduction.Locality.dependees_lookupSoft`<br>`MultiarchDebian.Reduction.Locality.versions_lookupSelector`<br>`MultiarchDebian.Reduction.Locality.dependees_lookupSelector`<br>`MultiarchDebian.Reduction.Locality.dependees_lookupAbsent` | MultiarchDebian.v | yes | an original package's dependees case assumes the package real, which the theorem does not state |
| Def. 6.2.1 opam Filter | `Opam.Filter`<br>`Opam.satF`<br>`Opam.evalF`<br>`Opam.satF_evalF` | Opam.v | partly | a Boolean's value and its string are parameters (`Opam.ValueBool`), where the thesis fixes them |
| Def. 6.2.2 opam Package Calculus | `Opam.Inst` | Opam.v | no | |
| Def. 6.2.3 opam Resolution | `Opam.IsResolution`<br>`Opam.depexts`<br>`Opam.Bridge.withRoot_iff` | Opam.v | partly | `withRoot_iff`: the request realised as a root |
| Def. 6.2.4 opam Reduction | `Opam.Reduction.reduce`<br>`Opam.Reduction.reduceReal`<br>`Opam.Reduction.dependees`<br>`Opam.Reduction.encR` | Opam.v | yes | to the Package Formula Calculus; the conflict on a declarer's own name is as §6.2 says |
| Thm 6.2.5 opam Soundness | `Opam.Reduction.opam_soundness`<br>`Opam.Reduction.opamResolution`<br>`Opam.Reduction.opam_core_soundness` | Opam.v | yes | `opam_core_soundness` composes it with Package Formula Soundness, down to the core |
| Thm 6.2.6 opam Completeness | `Opam.Reduction.opam_completeness`<br>`Opam.Reduction.coreResolution`<br>`Opam.Reduction.opam_core_completeness` | Opam.v | yes | |
| Thm 6.2.7 opam Retraction | `Opam.Reduction.opam_retraction`<br>`Opam.Reduction.opam_core_retraction` | Opam.v | yes | |
| Thm 6.2.8 opam Locality | `Opam.Reduction.Locality.versions_lookupOrig`<br>`Opam.Reduction.Locality.dependeesBy_lookupOrig`<br>`Opam.Reduction.Locality.versions_lookupClass` | Opam.v | yes | a class's dependees are empty by `Opam.Reduction.dependeesBy`'s definition, with no lemma of their own |
| Def. 6.3.1 Alpine Package Calculus | `Alpine.Inst`<br>`Alpine.ApkVersionMatch` | Alpine.v | no | |
| Def. 6.3.2 Alpine Resolution | `Alpine.IsResolution`<br>`Alpine.Match`<br>`Alpine.Bridge.withRoot_iff` | Alpine.v | partly | `withRoot_iff`: the world realised as a root |
| Def. 6.3.3 Alpine Reduction | `Alpine.Reduction.reduce`<br>`Alpine.Reduction.reduceReal`<br>`Alpine.Reduction.dependees`<br>`Alpine.Reduction.installIfForm` | Alpine.v | yes | proved for any designation (the functor `Alpine.ReductionUnder`); `Alpine.Reduction` is its instance at the least |
| Thm 6.3.4 Alpine Soundness | `Alpine.Reduction.alpine_soundness`<br>`Alpine.Reduction.alpine_core_soundness` | Alpine.v | yes | assumes `Alpine.Reduction.WfInstallIf`, which Def. 6.3.1 assumes of every instance |
| Thm 6.3.5 Alpine Completeness | `Alpine.Reduction.alpine_completeness`<br>`Alpine.Reduction.alpine_core_completeness` | Alpine.v | yes | |
| Thm 6.3.6 Alpine Retraction | `Alpine.Reduction.alpine_retraction`<br>`Alpine.Reduction.alpine_core_retraction` | Alpine.v | yes | |
| Thm 6.3.7 Alpine Locality | `Alpine.Reduction.Locality.versions_lookupOrig`<br>`Alpine.Reduction.Locality.dependees_lookupOrig`<br>`Alpine.Reduction.Locality.dependees_lookupProv` | Alpine.v | yes | |
| Def. 6.4.1 Cargo Package Calculus | `Cargo.Inst`<br>`Cargo.rgHolds`<br>`Cargo.csHolds` | Cargo.v, Semver.v | partly | the granularity is any function of the instance, where the thesis fixes semver compatibility |
| Def. 6.4.2 Cargo Resolution | `Cargo.IsResolution`<br>`Cargo.slotActive` | Cargo.v | no | weak feature entries are read as activating; the conditional reading is not mechanised, as §6.4 says |
| Def. 6.4.3 Cargo Reduction | `Cargo.Reduction.reduce`<br>`Cargo.Reduction.reduceReal`<br>`Cargo.Reduction.dependeesBy`<br>`Cargo.Reduction.versions` | Cargo.v | yes | |
| Thm 6.4.4 Cargo Soundness | `Cargo.Reduction.cargo_soundness`<br>`Cargo.Reduction.cargoResolution`<br>`Cargo.Reduction.features`<br>`Cargo.Reduction.parents` | Cargo.v | yes | |
| Thm 6.4.5 Cargo Completeness | `Cargo.Reduction.cargo_completeness`<br>`Cargo.Reduction.coreResolution` | Cargo.v | yes | |
| Thm 6.4.6 Cargo Retraction | `Cargo.Reduction.cargo_retraction`<br>`Cargo.ParentDependency` | Cargo.v | partly | |
| Thm 6.4.7 Cargo Locality | `Cargo.Reduction.Locality.versions_lookupRoot`<br>`Cargo.Reduction.Locality.dependees_lookupRoot`<br>`Cargo.Reduction.Locality.versions_lookupGranular`<br>`Cargo.Reduction.Locality.dependees_lookupGranular`<br>`Cargo.Reduction.Locality.versions_lookupFeaturePackage`<br>`Cargo.Reduction.Locality.dependees_lookupFeaturePackage`<br>`Cargo.Reduction.Locality.versions_lookupSlot`<br>`Cargo.Reduction.Locality.dependees_lookupSlot`<br>`Cargo.Reduction.Locality.versions_lookupDecision`<br>`Cargo.Reduction.Locality.dependees_lookupDecision`<br>`Cargo.Reduction.Locality.versions_lookupClass` | Cargo.v | yes | `versions_reduceReal*` show `versions` agrees with $R$, as §6.4 says |

## Chapter 7: the tool and its evaluation

Chapter 7 numbers no definition or theorem. Its claims about the
mechanisation:

| Thesis | Rocq | File | Audited | Note |
|---|---|---|---|---|
| §7.3 `--check`: a passing check means $S$ is a resolution of the instance the lookups answer, reached from the query | `Core.check`<br>`Core.check_spec`<br>`Core.check_resolution`<br>`Core.check_iff`<br>`Core.check_agree` | Core.v | yes | |
| §7.3 the explored instance: a lookup whose answer can grow only grows | `Opam.Reduction.Locality.versions_class_mono`<br>`Cargo.Reduction.Locality.versions_class_mono` | Opam.v, Cargo.v | yes | the frontend's other obligations, and the resolver's half of the contract, are not proved, as §7.3 says |

What §7.3 lists as trusted (the parsers and comparators, the code that
assembles each lookup's sub-instance, the resolver, preference and the
environment valuation) has no Rocq counterpart; README.md's Trusted base
says the same of the code.

### Evaluation (§7.5 and Appendix B.6)

Every table and figure is written by `eval/paper/figures.py`, from the run
directories that `eval/paper/run/all.sh <base>` makes at one commit:

```sh
eval/paper/run/all.sh <base>       # build, the runs, bench, triage, figures
python3 eval/paper/figures.py <base>/figures.conf <out> \
  --thesis --no-npm-heldout        # the thesis's version of each
```

`all.sh` writes `<base>/figures.conf`, naming each run below, and runs
`figures.py` without `--no-npm-heldout`; the thesis leaves out npm and
Cargo's held-out sets, which that flag drops. The thesis's tables and
figures come from the runs at commit c0a813e. §7.5's counts for opam in the
tool's order do not: they are pac at 0cc7043 asked the same queries, with
opam asked again only of the four answers that changed, by scripts outside
this repository. `data/*.tsv` beside the outputs holds the numbers behind
each, and `provenance.md` each source's run, binary and commit.

| Thesis | Output of `figures.py` | Runs (under `<base>/runs/`) | Made by (`eval/paper/run/`) |
|---|---|---|---|
| Fig. 7.2 outcomes | `fig-A-outcomes.tex` | `full-debian`, `ma-tgt-debian`, `ma-sample-debian`, `full-alpine`, `full-opam`, `wt-opam`, `full-cargo` | `laneA.sh` (Debian), `laneB.sh` (Alpine, Cargo), `laneD.sh` (opam), each through `eval/<eco>/scale.sh` |
| Fig. 7.3 timing | `fig-E-timing.tex` | `<base>/bench` | `bench.sh` through `eval/bench.sh`, `eval/bench/stratify.py`, `eval/bench/summary.py` |
| Table B.2 correspondence | `tab-B-correspondence.tex` | as Fig. 7.2, with `tgt-cargo`; opam's builtin-mccs rows from `full-opam`'s mccs answers | lanes as above; `post.sh` through `eval/opam/mccs.sh` |
| Table B.3 validity | `tab-C-validity.tex` | as Table B.2; causes of an invalid answer from `eval/paper/causes.txt` | lanes as above |
| Table B.4 random orders | `tab-C-fuzz.tex` | `fuzz-reg-debian`, `fuzz-debian`, `fuzz-reg-debian-ma`, `fuzz-reg-alpine`, `fuzz-alpine`, `fuzz-reg-opam`, `fuzz-opam`, `fuzz-reg-cargo`, `fuzz-cargo` | lanes as above, `FUZZ=20` |
| Table B.5 time | `tab-G-time.tex` | `<base>/bench`; names loaded from the full runs and `<base>/tables/index-totals.txt` | `bench.sh`; `triage.sh` through `index-totals.sh` |
| Fig. B.1 per-query time | `fig-F-scatter.tex` | `<base>/bench` | `bench.sh` |

`prep.sh` gathers the query sets under `<base>/runs/`: Cargo's targeted
set and opam's `--with-test` set it makes, and the random-order samples and
Debian's multiarch sets it copies from the paths `env.sh` names. The
snapshots are those `eval/SNAPSHOTS` lists, and the tools are pinned by
`nix/flake.lock`. Running the harness itself is in
[eval/README.md](eval/README.md).

## Rocq beyond the thesis

- `Placement.v`, `Npm.v`, `NpmPlacement.v`, `CarryPlacement.v`: npm's
  calculus and its `node_modules` placement, each with its reduction,
  soundness, completeness, retraction and locality, and Placement's lift,
  all audited. The thesis has no npm chapter.
- `Semver.v`: the semver range language Cargo and npm include.
- `Prelude.v`: finite sets and relations, fibres and preimages, and the
  orders the functors take.
- `Smoke.v`: the `nat` instantiations, with computations checked by
  `reflexivity`.
- `extraction/`: what is extracted to OCaml for `pac`.
