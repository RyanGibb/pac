# Claims

Each numbered definition and theorem of the thesis *A unifying semantics for
package managers*, and the Rocq that backs it, chapter by chapter; then the
evaluation's tables and figures and the scripts and runs that produce them.

The tests of test/example/ run the extracted reductions on the instances of the
thesis's figures: extensions.t on those of Chapter 4's extensions and §5.1, and
debian.t, debian-multiarch.t, opam.t, alpine.t and cargo.t on those of Chapter
6, the two Debian tests with one more dependency each. Fig. 5.4 is checked in
test/theories/CrossingExamples.v. calculus.t runs PubGrub on the instance of
Figs. 2.2 and 3.1, which resolves as Fig. 2.2 shows, and on Fig. 4.4's, which
has no resolution.

## Reading an item

Each item is headed by its printed number and title in the thesis, then:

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
- **File**: where the names are defined. Lines are left out, as they move; the
  names are checked instead (below).
- **Axiom audit**: which of the names `dune build @axioms`
  (`scripts/check-axioms.sh`) runs `Print Assumptions` on, to confirm they
  rest on no axiom: every name, some names or none. For a definition, none is
  normal: a definition is covered by the theorems that use it.
- **Examples**, if any: a file of `test/theories/` that checks the item on
  an instance of the thesis's; `dune test` runs it, and it is not audited.

A paragraph after the list, if there is one, is a note: where the thesis
states the item differently from the Rocq, what differs; where the Rocq is
stronger, only when it matters.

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
axiom-free: 693/693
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
file names a Rocq name that `theories/` does not define, or if an item's
Axiom audit disagrees with `scripts/check-axioms.sh`'s list.

## Chapter 3: the Package Calculus

### Def. 3.1.1 Packages

- Rocq: `Core.Package`, `Core.Inst`
- File: theories/Core.v
- Axiom audit: none

$N$ and $V$ are the functor's parameters; $R$ is `inst_real`.

### Def. 3.1.2 Dependency

- Rocq:
  - `Core.DependencyRel`
  - `Core.FunctionalInName`
  - `Core.Merge.merge`
  - `Core.Merge.merge_functionalInName`
  - `Core.Merge.merge_resolution_iff`
- File: theories/Core.v
- Axiom audit: some names

Functional in name is not part of `Core.Inst`, and no theorem here assumes it.
`merge` is proved to make it hold and to keep the resolutions; the Concurrent
and Feature reductions reduce the merged instance (Defs. 4.3.3 and 4.6.4).

### Def. 3.1.3 Resolution

- Rocq: `Core.Inst`, `Core.IsResolution`, `Core.VersionUnique`
- File: theories/Core.v
- Axiom audit: none

### Def. 3.2.1 Version Ordering

- Rocq: `Core`
- File: theories/Core.v
- Axiom audit: none

The parameter `V : UsualOrderedType`.

### Def. 3.2.2 Version Formula

- Rocq: `VersionFormula.Formula`, `VersionFormula.Satisfies`, `Core.versions`
- Files: theories/VersionFormula.v, theories/Core.v
- Axiom audit: some names

### Def. 3.2.3 Version Formula Dependency

- Rocq: `VersionFormula.DependencyRel`
- File: theories/VersionFormula.v
- Axiom audit: none

### Def. 3.2.4 Version Formula Resolution

- Rocq: `VersionFormula.Inst`, `VersionFormula.IsResolution`
- File: theories/VersionFormula.v
- Axiom audit: none

### Def. 3.2.5 Version Formula Semantics

- Rocq: `VersionFormula.eval`
- File: theories/VersionFormula.v
- Axiom audit: none

### Def. 3.2.6 Version Formula Reduction

- Rocq: `VersionFormula.Reduction.reduce`, `VersionFormula.Reduction.reduceDeps`
- File: theories/VersionFormula.v
- Axiom audit: every name

### Thm 3.2.7 Version Formula Correctness

- Rocq: `VersionFormula.Reduction.version_formula_correct`
- File: theories/VersionFormula.v
- Axiom audit: every name

### Thm 3.3.1 (NP-completeness)

- Rocq:
  - `Complexity.Reduction.three_sat_correct`
  - `Complexity.Reduction.three_sat_soundness`
  - `Complexity.Reduction.three_sat_completeness`
  - `Complexity.Reduction.reduceReal`
  - `Complexity.Reduction.reduceDeps`
- File: theories/Complexity.v
- Axiom audit: every name

Only the reduction from 3-SAT is mechanised: a 3-CNF formula is satisfiable iff
its instance has a resolution. Membership in NP and the polynomial bounds are
argued in the thesis alone, as it says.

### Def. 3.4.1 Package Calculus SAT Encoding

- Rocq: `Complexity.Encoding.satEncoding`
- File: theories/Complexity.v
- Axiom audit: every name

### Thm 3.4.2 SAT Encoding Soundness

- Rocq: `Complexity.Encoding.sat_encoding_soundness`
- File: theories/Complexity.v
- Axiom audit: every name

### Thm 3.4.3 SAT Encoding Completeness

- Rocq: `Complexity.Encoding.sat_encoding_completeness`
- File: theories/Complexity.v
- Axiom audit: every name

### Ex. 3.4.4

An example.

### Def. 3.4.5 Resolution Ordering

Not mechanised.

### Def. 3.4.6 Ordered SAT Encoding

Not mechanised; `satEncoding` lists a dependency's versions ascending, and
satisfiability does not depend on the order.

## Chapter 4: mise en place

### Def. 4.1 Reduction

- Rocq: `Signatures.Reduction`
- File: theories/Signatures.v
- Axiom audit: none

A module type, instantiated by each calculus's `AsReduction`. Its Soundness and
Completeness take hypotheses of the calculus's own (`SoundnessHyp`,
`CompletenessHyp`), which the definition does not have, since the thesis makes
each an assumption of every instance (the root without features; $R_M$'s type;
Def. 6.3.1); they are `True` but where the items below say otherwise.

### Def. 4.1.1 Conflict Class

- Rocq: `ConflictClass.ConflictClassRel`
- File: theories/ConflictClass.v
- Axiom audit: none

### Def. 4.1.2 Conflict Class Resolution

- Rocq:
  - `ConflictClass.Inst`
  - `ConflictClass.IsResolution`
  - `ConflictClass.ClassExclusion`
- File: theories/ConflictClass.v
- Axiom audit: none

### Def. 4.1.3 Conflict Class Reduction

- Rocq:
  - `ConflictClass.Reduction.reduce`
  - `ConflictClass.Reduction.reduceReal`
  - `ConflictClass.Reduction.reduceDeps`
  - `ConflictClass.Reduction.classPkgs`
- File: theories/ConflictClass.v
- Axiom audit: every name

### Thm 4.1.4 Conflict Class Soundness

- Rocq:
  - `ConflictClass.Reduction.conflict_class_soundness`
  - `ConflictClass.Reduction.conflictClassResolution`
- File: theories/ConflictClass.v
- Axiom audit: every name

### Thm 4.1.5 Conflict Class Completeness

- Rocq:
  - `ConflictClass.Reduction.conflict_class_completeness`
  - `ConflictClass.Reduction.coreResolution`
- File: theories/ConflictClass.v
- Axiom audit: every name

### Thm 4.1.6 Conflict Class Retraction

- Rocq: `ConflictClass.Reduction.conflict_class_retraction`
- File: theories/ConflictClass.v
- Axiom audit: every name

The Rocq holds for every set of packages, not only those of $R_\Omega$.

### Def. 4.2.1 Conflict

- Rocq: `Conflict.ConflictRel`
- File: theories/Conflict.v
- Axiom audit: none

### Def. 4.2.2 Conflict Resolution

- Rocq: `Conflict.Inst`, `Conflict.IsResolution`
- File: theories/Conflict.v
- Axiom audit: none

### Def. 4.2.3 Conflict Reduction

- Rocq:
  - `Conflict.Reduction.reduce`
  - `Conflict.Reduction.reduceReal`
  - `Conflict.Reduction.reduceDeps`
- File: theories/Conflict.v
- Axiom audit: every name

### Thm 4.2.4 Conflict Soundness

- Rocq:
  - `Conflict.Reduction.conflict_soundness`
  - `Conflict.Reduction.conflictResolution`
- File: theories/Conflict.v
- Axiom audit: every name

### Thm 4.2.5 Conflict Completeness

- Rocq:
  - `Conflict.Reduction.conflict_completeness`
  - `Conflict.Reduction.coreResolution`
- File: theories/Conflict.v
- Axiom audit: some names

### Thm 4.2.6 Conflict Retraction

- Rocq: `Conflict.Reduction.conflict_retraction`
- File: theories/Conflict.v
- Axiom audit: every name

The Rocq holds for every set of packages.

### Def. 4.3.1 Granularity Function

- Rocq: `Concurrent.Inst`
- File: theories/Concurrent.v
- Axiom audit: none

The granularity is the instance's `inst_gran`, into the functor's parameter $G$.

### Def. 4.3.2 Concurrent Resolution

- Rocq:
  - `Concurrent.Inst`
  - `Concurrent.IsResolution`
  - `Concurrent.Merge.merge`
  - `Concurrent.Merge.merge_resolution_iff`
- File: theories/Concurrent.v
- Axiom audit: some names

The thesis merges the dependencies $\Delta_C$ here and reads them merged from
here on; the merged instance has the instance's resolutions
(`Concurrent.Merge.merge_resolution_iff`).

### Def. 4.3.3 Concurrent Reduction

- Rocq:
  - `Concurrent.Reduction.reduce`
  - `Concurrent.Reduction.reduceReal`
  - `Concurrent.Reduction.reduceDeps`
- File: theories/Concurrent.v
- Axiom audit: every name

`reduce` reduces the merged instance (`Concurrent.Merge.merge`), as the thesis's
$\Delta_C$, merged in Def. 4.3.2: unmerged, a depender's two dependencies on one
name could be met by two versions of two granularities.

### Thm 4.3.4 Concurrent Soundness

- Rocq:
  - `Concurrent.Reduction.concurrent_soundness`
  - `Concurrent.Reduction.concurrentResolution`
  - `Concurrent.Reduction.parents`
- File: theories/Concurrent.v
- Axiom audit: some names

`parents` reads the merged dependencies, as the thesis's $\Delta_C$, merged in
Def. 4.3.2.

### Thm 4.3.5 Concurrent Completeness

- Rocq:
  - `Concurrent.Reduction.concurrent_completeness`
  - `Concurrent.Reduction.coreResolution`
- File: theories/Concurrent.v
- Axiom audit: some names

`coreResolution` reads the merged dependencies, as the thesis's $\Delta_C$,
merged in Def. 4.3.2.

### Thm 4.3.6 Concurrent Retraction

- Rocq:
  - `Concurrent.Reduction.concurrent_retraction`
  - `Concurrent.ParentDependency`
  - `Concurrent.Merge.merge_parentDependency_iff`
- File: theories/Concurrent.v
- Axiom audit: some names

`concurrent_retraction` assumes Parent Dependency over the instance's
dependencies; for a resolution that is Parent Dependency over the merged ones
(`Concurrent.Merge.merge_parentDependency_iff`), as the thesis's $\Delta_C$,
merged in Def. 4.3.2.

### Def. 4.4.1 Peer Dependency

- Rocq:
  - `PeerDependency.PeerDependencyRel`
  - `PeerDependency.Merge.merge`
  - `PeerDependency.Merge.merge_resolution_iff`
- File: theories/PeerDependency.v
- Axiom audit: some names

### Def. 4.4.2 Peer Dependency Resolution

- Rocq: `PeerDependency.Inst`, `PeerDependency.IsResolution`
- File: theories/PeerDependency.v
- Axiom audit: none

### Def. 4.4.3 Peer Dependency Reduction

- Rocq:
  - `PeerDependency.Reduction.reduce`
  - `PeerDependency.Reduction.reduceReal`
  - `PeerDependency.Reduction.reduceDeps`
  - `PeerDependency.Reduction.reduceDepsPeer`
- File: theories/PeerDependency.v
- Axiom audit: every name

### Thm 4.4.4 Peer Dependency Soundness

- Rocq:
  - `PeerDependency.Reduction.peer_soundness`
  - `PeerDependency.Reduction.parents`
- File: theories/PeerDependency.v
- Axiom audit: some names

### Thm 4.4.5 Peer Dependency Completeness

- Rocq:
  - `PeerDependency.Reduction.peer_completeness`
  - `PeerDependency.Reduction.coreResolution`
- File: theories/PeerDependency.v
- Axiom audit: some names

### Thm 4.4.6 Peer Dependency Retraction

- Rocq:
  - `PeerDependency.Reduction.peer_retraction`
  - `Concurrent.ParentDependency`
- Files: theories/PeerDependency.v, theories/Concurrent.v
- Axiom audit: some names

### Def. 4.5.1 Public Dependency

- Rocq: `Visibility.PublicDependencyRel`
- File: theories/Visibility.v
- Axiom audit: none

### Def. 4.5.2 Visible Subgraph

- Rocq: `Visibility.InSub`, `Visibility.sub`
- File: theories/Visibility.v
- Axiom audit: none

### Def. 4.5.3 Visibility Resolution

- Rocq: `Visibility.Inst`, `Visibility.IsResolution`
- File: theories/Visibility.v
- Axiom audit: none

### Def. 4.5.4 Visibility Reduction

- Rocq:
  - `Visibility.Reduction.reduce`
  - `Visibility.Reduction.reduceReal`
  - `Visibility.Reduction.reduceDeps`
- File: theories/Visibility.v
- Axiom audit: every name

### Thm 4.5.5 Visibility Soundness

- Rocq:
  - `Visibility.Reduction.visibility_soundness`
  - `Visibility.Reduction.visibilityResolution`
- File: theories/Visibility.v
- Axiom audit: some names

### Thm 4.5.6 Visibility Completeness

- Rocq:
  - `Visibility.Reduction.visibility_completeness`
  - `Visibility.Reduction.coreResolution`
- File: theories/Visibility.v
- Axiom audit: some names

### Thm 4.5.7 Visibility Retraction

- Rocq:
  - `Visibility.Reduction.visibility_retraction`
  - `Visibility.OriginVisibility`
  - `Concurrent.ParentDependency`
- Files: theories/Visibility.v, theories/Concurrent.v
- Axiom audit: some names

### Def. 4.6.1 Feature

- Rocq: `Feature.SupportRel`, `Feature.Inst`
- File: theories/Feature.v
- Axiom audit: none

### Def. 4.6.2 Feature Dependency

- Rocq:
  - `Feature.ParameterisedDependencyRel`
  - `Feature.AdditionalDependencyRel`
  - `Feature.Merge.merge`
- File: theories/Feature.v
- Axiom audit: some names

### Def. 4.6.3 Feature Resolution

- Rocq:
  - `Feature.Inst`
  - `Feature.IsResolution`
  - `Feature.Merge.merge_resolution_iff`
- File: theories/Feature.v
- Axiom audit: some names

The thesis merges the dependencies $\Delta_f$ and $\Delta_a$ here and reads them
merged from here on; the merged instance has the instance's resolutions
(`Feature.Merge.merge_resolution_iff`).

That the root has no features is not part of the instance in the Rocq, but a
hypothesis of Feature Soundness alone.

### Def. 4.6.4 Feature Reduction

- Rocq:
  - `Feature.Reduction.reduce`
  - `Feature.Reduction.reduceReal`
  - `Feature.Reduction.reduceDeps`
  - `Feature.Reduction.targets`
- File: theories/Feature.v
- Axiom audit: every name

`reduce` reduces the merged instance (`Feature.Merge.merge`), as the thesis's
$\Delta_f$ and $\Delta_a$, merged in Def. 4.6.3: unmerged, two dependencies on
one name and version set would pool their required features, which the lift
(Def. A.6.1) cannot part.

### Thm 4.6.5 Feature Soundness

- Rocq:
  - `Feature.Reduction.feature_soundness`
  - `Feature.Reduction.featureResolution`
- File: theories/Feature.v
- Axiom audit: some names

### Thm 4.6.6 Feature Completeness

- Rocq:
  - `Feature.Reduction.feature_completeness`
  - `Feature.Reduction.coreResolution`
- File: theories/Feature.v
- Axiom audit: some names

### Thm 4.6.7 Feature Retraction

- Rocq: `Feature.Reduction.feature_retraction`
- File: theories/Feature.v
- Axiom audit: every name

### Def. 4.7.1 Package Formula

- Rocq: `PackageFormula.Formula`, `PackageFormula.Satisfies`
- File: theories/PackageFormula.v
- Axiom audit: none

`PackageFormula` includes the functor `FormulaCalculus`, where most of these are
defined.

### Def. 4.7.2 Package Formula Dependency

- Rocq: `PackageFormula.DependencyRel`
- File: theories/PackageFormula.v
- Axiom audit: none

### Def. 4.7.3 Package Formula Resolution

- Rocq: `PackageFormula.Inst`, `PackageFormula.IsResolution`
- File: theories/PackageFormula.v
- Axiom audit: none

### Def. 4.7.4 Package Formula Reduction

- Rocq:
  - `PackageFormula.Reduction.reduce`
  - `PackageFormula.Reduction.reduceReal`
  - `PackageFormula.Reduction.reduceDeps`
  - `PackageFormula.Reduction.encode`
- File: theories/PackageFormula.v
- Axiom audit: some names

### Thm 4.7.5 Package Formula Soundness

- Rocq:
  - `PackageFormula.Reduction.package_formula_soundness`
  - `PackageFormula.Reduction.packageFormulaResolution`
- File: theories/PackageFormula.v
- Axiom audit: some names

### Thm 4.7.6 Package Formula Completeness

- Rocq:
  - `PackageFormula.package_formula_completeness`
  - `PackageFormula.Reduction.formula_calculus_completeness`
  - `PackageFormula.Reduction.coreResolution`
- File: theories/PackageFormula.v
- Axiom audit: some names

### Thm 4.7.7 Package Formula Retraction

- Rocq: `PackageFormula.Reduction.package_formula_retraction`
- File: theories/PackageFormula.v
- Axiom audit: every name

The Rocq holds for every set of packages.

### Def. 4.8.1 Variable Formula

- Rocq: `VariableFormula.Formula`, `VariableFormula.Satisfies`
- File: theories/VariableFormula.v
- Axiom audit: none

### Def. 4.8.2 Variable Formula Resolution

- Rocq: `VariableFormula.Inst`, `VariableFormula.IsResolution`
- File: theories/VariableFormula.v
- Axiom audit: none

### Def. 4.8.3 Variable Formula Reduction

- Rocq:
  - `VariableFormula.Reduction.reduce`
  - `VariableFormula.Reduction.reduceReal`
  - `VariableFormula.Reduction.reduceDeps`
- File: theories/VariableFormula.v
- Axiom audit: every name

The Rocq reduces through the Package Formula Reduction over names $N + X$ and
versions $V + Y$, a variable's negated atom becoming the complement in $Y_x$;
the same instance up to disjunct names: two comparisons on a variable with the
same value set in $Y_x$ (e.g. $x \geq b$ and $x > a$ with $Y_x = \{a, b\}$) name
one disjunct in the Rocq and two in the thesis.

### Thm 4.8.4 Variable Formula Soundness

- Rocq:
  - `VariableFormula.Reduction.variable_formula_soundness`
  - `VariableFormula.Reduction.assignment`
- File: theories/VariableFormula.v
- Axiom audit: every name

### Thm 4.8.5 Variable Formula Completeness

- Rocq:
  - `VariableFormula.Reduction.variable_formula_completeness`
  - `VariableFormula.Reduction.coreResolution`
- File: theories/VariableFormula.v
- Axiom audit: some names

### Thm 4.8.6 Variable Formula Retraction

- Rocq: `VariableFormula.Reduction.variable_formula_retraction`
- File: theories/VariableFormula.v
- Axiom audit: every name

The Rocq holds for every set of packages.

### Def. 4.9.1 Virtual Package Provides

- Rocq: `Virtual.ProvidesRel`
- File: theories/Virtual.v
- Axiom audit: none

### Def. 4.9.2 Virtual Package Resolution

- Rocq: `Virtual.Inst`, `Virtual.IsResolution`
- File: theories/Virtual.v
- Axiom audit: none

### Def. 4.9.3 Virtual Package Reduction

- Rocq:
  - `Virtual.Reduction.reduce`
  - `Virtual.Reduction.reduceReal`
  - `Virtual.Reduction.reduceDeps`
  - `Virtual.Reduction.selectorVersions`
- File: theories/Virtual.v
- Axiom audit: every name

### Thm 4.9.4 Virtual Package Soundness

- Rocq:
  - `Virtual.Reduction.virtual_soundness`
  - `Virtual.Reduction.virtualResolution`
- File: theories/Virtual.v
- Axiom audit: some names

### Thm 4.9.5 Virtual Package Completeness

- Rocq:
  - `Virtual.Reduction.virtual_completeness`
  - `Virtual.Reduction.coreResolution`
- File: theories/Virtual.v
- Axiom audit: some names

### Thm 4.9.6 Virtual Package Retraction

- Rocq: `Virtual.Reduction.virtual_retraction`
- File: theories/Virtual.v
- Axiom audit: every name

### Def. 4.10.1 Singular Dependency

Not mechanised.

### Def. 4.10.2 Singular Dependency Resolution

Not mechanised; the thesis states no theorem, and calls the reduction trivial.

### Def. 4.11.1 Build Graph

Not mechanised.

### Def. 4.11.2 Optional Dependency

Not mechanised; that optional dependencies leave the resolutions unchanged is
argued in prose.

### Ex. 4.11.3

An example.

## Chapter 5: package managers, à la carte

Concurrent Feature Locality, which the thesis leaves out of §5.2, is
mechanised too: `ConcurrentFeature.Reduction.Locality`, its lemmas audited.

### Def. 5.1.1 Concurrent Feature Resolution

- Rocq: `ConcurrentFeature.Inst`, `ConcurrentFeature.IsResolution`
- File: theories/ConcurrentFeature.v
- Axiom audit: none

That the root has no features is a hypothesis of Concurrent Feature Soundness
alone.

### Def. 5.1.2 Concurrent Feature Reduction

- Rocq:
  - `ConcurrentFeature.Reduction.reduce`
  - `ConcurrentFeature.Reduction.reduceReal`
  - `ConcurrentFeature.Reduction.reduceDeps`
- File: theories/ConcurrentFeature.v
- Axiom audit: every name

### Thm 5.1.3 Concurrent Feature Soundness

- Rocq:
  - `ConcurrentFeature.Reduction.concurrent_feature_soundness`
  - `ConcurrentFeature.Reduction.concurrentFeatureResolution`
  - `ConcurrentFeature.Reduction.parents`
- File: theories/ConcurrentFeature.v
- Axiom audit: some names

### Thm 5.1.4 Concurrent Feature Completeness

- Rocq:
  - `ConcurrentFeature.Reduction.concurrent_feature_completeness`
  - `ConcurrentFeature.Reduction.coreResolution`
- File: theories/ConcurrentFeature.v
- Axiom audit: some names

### Thm 5.1.5 Concurrent Feature Retraction

- Rocq:
  - `ConcurrentFeature.Reduction.concurrent_feature_retraction`
  - `ConcurrentFeature.ParentDependency`
- File: theories/ConcurrentFeature.v
- Axiom audit: some names

### Thm 5.2.1 Version Formula Locality

- Rocq:
  - `VersionFormula.Reduction.Locality.versions_lookup`
  - `VersionFormula.Reduction.Locality.dependees_lookup`
- File: theories/VersionFormula.v
- Axiom audit: every name

### Thm 5.2.2 Conflict Class Locality

- Rocq:
  - `ConflictClass.Reduction.Locality.versions_lookupOrig`
  - `ConflictClass.Reduction.Locality.dependees_lookupOrig`
  - `ConflictClass.Reduction.Locality.versions_lookupClass`
  - `ConflictClass.Reduction.Locality.dependees_lookupClass`
- File: theories/ConflictClass.v
- Axiom audit: every name

### Thm 5.2.3 Conflict Locality

- Rocq:
  - `Conflict.Reduction.Locality.versions_lookupOrig`
  - `Conflict.Reduction.Locality.dependees_lookupOrig`
  - `Conflict.Reduction.Locality.dependees_lookupAbsent`
- File: theories/Conflict.v
- Axiom audit: every name

### Thm 5.2.4 Concurrent Locality

- Rocq:
  - `Concurrent.Reduction.Locality.versions_lookupGranular`
  - `Concurrent.Reduction.Locality.dependees_lookupGranular`
  - `Concurrent.Reduction.Locality.versions_lookupIntermediate`
  - `Concurrent.Reduction.Locality.dependees_lookupIntermediate`
- File: theories/Concurrent.v
- Axiom audit: every name

The lookups are of `reduceReal` and `reduceDeps`, which `reduce` applies to the
merged instance; merging reads only a depender's own dependencies.

### Thm 5.2.5 Peer Dependency Locality

- Rocq:
  - `PeerDependency.Reduction.Locality.versions_lookupGranular`
  - `PeerDependency.Reduction.Locality.dependees_lookupGranular`
  - `PeerDependency.Reduction.Locality.versions_lookupIntermediate`
  - `PeerDependency.Reduction.Locality.dependees_lookupIntermediate`
- File: theories/PeerDependency.v
- Axiom audit: every name

### Thm 5.2.6 Visibility Locality

- Rocq:
  - `Visibility.Reduction.Locality.versions_lookupOccurrence`
  - `Visibility.Reduction.Locality.dependees_lookupOccurrence`
  - `Visibility.Reduction.Locality.versions_lookupIntermediate`
  - `Visibility.Reduction.Locality.dependees_lookupIntermediate`
  - `Visibility.Reduction.Locality.versions_lookupAgreement`
  - `Visibility.Reduction.Locality.dependees_lookupAgreement`
- File: theories/Visibility.v
- Axiom audit: every name

### Thm 5.2.7 Feature Locality

- Rocq:
  - `Feature.Reduction.Locality.versions_lookupOrig`
  - `Feature.Reduction.Locality.dependees_lookupOrig`
  - `Feature.Reduction.Locality.versions_lookupFeaturePackage`
  - `Feature.Reduction.Locality.dependees_lookupFeaturePackage`
- File: theories/Feature.v
- Axiom audit: every name

As for Thm 5.2.4, the lookups are of what `reduce` applies to the merged
instance.

### Thm 5.2.8 Package Formula Locality

- Rocq:
  - `PackageFormula.Reduction.Locality.versions_lookupOrig`
  - `PackageFormula.Reduction.Locality.dependees_lookupOrig`
  - `PackageFormula.Reduction.Locality.versions_lookupDisjunct`
  - `PackageFormula.Reduction.Locality.dependees_lookupDisjunct`
  - `PackageFormula.Reduction.Locality.dependees_lookupAbsent`
- File: theories/PackageFormula.v
- Axiom audit: every name

$ms$ is `ownNegDepNames` over the tail fibre (`pkgSubInst`), by
`ownNegNames` and `ownNegNamesNeg`; $ns$ is `negNames`, a formula's names being
`fnames`; "gives rise to" is `arisingPkgs`. The Disjunct case holds at every
index $i$, and is proved from `dependees_lookupDisjunctBy`, as the Original
case is from `dependees_lookupOrigBy`.

### Thm 5.2.9 Variable Formula Locality

- Rocq:
  - `VariableFormula.Reduction.Locality.versions_lookupOrig`
  - `VariableFormula.Reduction.Locality.dependees_lookupOrig`
  - `VariableFormula.Reduction.Locality.versions_lookupVar`
  - `VariableFormula.Reduction.Locality.dependees_lookupVar`
  - `VariableFormula.Reduction.Locality.versions_lookupDisjunct`
  - `VariableFormula.Reduction.Locality.dependees_lookupDisjunct`
  - `VariableFormula.Reduction.Locality.dependees_lookupAbsent`
- File: theories/VariableFormula.v
- Axiom audit: every name

$ms$ is as in Thm 5.2.8, by this file's own `ownNegNames` and
`ownNegNamesNeg`, a comparison having no names; $ns$ is the names $m$ with
$\mathit{inl}(m)$ in the `negNames` of $\psi$'s lift (`liftFormula`).

### Thm 5.2.10 Virtual Package Locality

- Rocq:
  - `Virtual.Reduction.Locality.versions_lookupOrig`
  - `Virtual.Reduction.Locality.dependees_lookupOrig`
  - `Virtual.Reduction.Locality.versions_lookupSelector`
  - `Virtual.Reduction.Locality.dependees_lookupSelector`
- File: theories/Virtual.v
- Axiom audit: every name

### Def. 5.3.1 Lift

- Rocq: `Signatures.Carrying`
- File: theories/Signatures.v
- Axiom audit: none

The module type `IsLift` of the functor `Carrying`, with `lift_round_trip`,
`lift_resolutions`, `lift_idempotent` and `lift_correct` (Soundness and
Completeness); each lift instantiates it (Defs. 5.3.2 and 5.3.3, Appendix A).
The definition leaves two things to the thesis's standing assumptions (the root
without features; every $Y_x$ non-empty) and to each lift's definition, which
states the rest: the lift takes what the reduction erases (the granularity,
Variable Formula's value sets); Round-Trip and Resolutions take hypotheses of
the lift's own (`RoundTripHyp`, `ResolutionsHyp`); and Soundness and
Completeness hold for every core instance (`lift_correct`).

### Def. 5.3.2 Version Formula Lift

- Rocq:
  - `CarryVersionFormula.NatCarry.Lift.lift`
  - `CarryVersionFormula.NatCarry.Lift.lift_round_trip`
  - `CarryVersionFormula.NatCarry.Lift.lift_correct`
  - `VersionFormula.Reduction.Lifting.version_formula_lift_resolutions`
  - `VersionFormula.Reduction.Lifting.version_formula_lift_idempotent`
- Files: theories/CarryVersionFormula.v, theories/VersionFormula.v
- Axiom audit: every name

### Def. 5.3.3 Conflict Class Lift

- Rocq:
  - `CarryConflictClass.NatCarry.Lift.lift`
  - `CarryConflictClass.NatCarry.Lift.recog_spec`
  - `CarryConflictClass.NatCarry.Lift.lift_round_trip`
  - `CarryConflictClass.NatCarry.Lift.lift_correct`
  - `ConflictClass.Reduction.Lifting.conflict_class_lift_resolutions`
  - `ConflictClass.Reduction.Lifting.conflict_class_lift_idempotent`
- Files: theories/CarryConflictClass.v, theories/ConflictClass.v
- Axiom audit: every name

### Def. 5.3.4 Version Formula Normal Form

- Rocq:
  - `VersionFormula.Reduction.Lifting.normalForm`
  - `CarryVersionFormula.NatCarry.Lift.lift_round_trip`
  - `VersionFormula.Reduction.Lifting.version_formula_lift_resolutions`
  - `VersionFormula.Reduction.Lifting.version_formula_lift_idempotent`
- Files: theories/VersionFormula.v, theories/CarryVersionFormula.v
- Axiom audit: every name

### Def. 5.3.5 Conflict Class Normal Form

- Rocq:
  - `ConflictClass.Reduction.Lifting.normalForm`
  - `CarryConflictClass.NatCarry.Lift.lift_round_trip`
  - `ConflictClass.Reduction.Lifting.conflict_class_lift_resolutions`
  - `ConflictClass.Reduction.Lifting.conflict_class_lift_idempotent`
- Files: theories/ConflictClass.v, theories/CarryConflictClass.v
- Axiom audit: every name

### Def. 5.3.6 Conflict Normal Form

- Rocq:
  - `Conflict.Reduction.Lifting.normalForm`
  - `CarryConflict.NatCarry.Lift.lift_round_trip`
  - `Conflict.Reduction.Lifting.conflict_lift_resolutions`
  - `Conflict.Reduction.Lifting.conflict_lift_idempotent`
- Files: theories/Conflict.v, theories/CarryConflict.v
- Axiom audit: every name

### Def. 5.3.7 Concurrent Normal Form

- Rocq:
  - `Concurrent.Reduction.Lifting.normalForm`
  - `CarryConcurrent.NatCarry.Lift.lift_round_trip`
  - `Concurrent.Reduction.Lifting.concurrent_lift_resolutions`
  - `Concurrent.Reduction.Lifting.concurrent_lift_idempotent`
- Files: theories/Concurrent.v, theories/CarryConcurrent.v
- Axiom audit: every name

The normal form is the merged instance.

### Def. 5.3.8 Peer Dependency Normal Form

- Rocq:
  - `PeerDependency.Reduction.Lifting.normalForm`
  - `CarryPeerDependency.NatCarry.Lift.lift_round_trip`
  - `PeerDependency.Reduction.Lifting.peer_lift_resolutions`
  - `PeerDependency.Reduction.Lifting.peer_lift_idempotent`
- Files: theories/PeerDependency.v, theories/CarryPeerDependency.v
- Axiom audit: every name

Resolutions assumes Parent Dependency, as the remark after the definition
says.

### Def. 5.3.9 Visibility Normal Form

- Rocq:
  - `Visibility.Reduction.Lifting.normalForm`
  - `Visibility.Reduction.Lifting.exactb`
  - `Visibility.Reduction.Locality.depRange`
  - `CarryVisibility.NatCarry.Lift.lift_round_trip`
  - `Visibility.Reduction.Lifting.visibility_lift_resolutions`
  - `Visibility.Reduction.Lifting.visibility_lift_idempotent`
- Files: theories/Visibility.v, theories/CarryVisibility.v
- Axiom audit: every name

Resolutions assumes Origin Visibility and Parent Dependency, as the remark
after the definition says. The thesis's exact is `exactb`.

### Def. 5.3.10 Feature Normal Form

- Rocq:
  - `Feature.Reduction.Lifting.normalForm`
  - `CarryFeature.NatCarry.Lift.lift_round_trip`
  - `Feature.Reduction.Lifting.feature_lift_resolutions`
  - `Feature.Reduction.Lifting.feature_lift_idempotent`
- Files: theories/Feature.v, theories/CarryFeature.v
- Axiom audit: every name

The normal form is that of the merged instance.

### Def. 5.3.11 Package Formula Normal Form

- Rocq:
  - `PackageFormula.Reduction.Lifting.normalForm`
  - `PackageFormula.Reduction.Lifting.atoms`
  - `PackageFormula.Reduction.Lifting.atomsNeg`
  - `CarryPackageFormula.NatCarry.Lift.lift_round_trip`
  - `PackageFormula.Reduction.Lifting.package_formula_lift_resolutions`
  - `PackageFormula.Reduction.Lifting.package_formula_lift_idempotent`
- Files: theories/PackageFormula.v, theories/CarryPackageFormula.v
- Axiom audit: every name

### Def. 5.3.12 Variable Formula Normal Form

- Rocq:
  - `VariableFormula.Reduction.Lifting.normalForm`
  - `VariableFormula.Reduction.Lifting.decodeFormula`
  - `CarryVariableFormula.NatCarry.Lift.lift_round_trip`
  - `VariableFormula.Reduction.Lifting.variable_formula_lift_resolutions`
  - `VariableFormula.Reduction.Lifting.variable_formula_lift_idempotent`
- Files: theories/VariableFormula.v, theories/CarryVariableFormula.v
- Axiom audit: every name

### Def. 5.3.13 Virtual Package Normal Form

- Rocq:
  - `Virtual.Reduction.Lifting.normalForm`
  - `CarryVirtual.NatCarry.Lift.lift_round_trip`
  - `Virtual.Reduction.Lifting.virtual_lift_resolutions`
  - `Virtual.Reduction.Lifting.virtual_lift_idempotent`
- Files: theories/Virtual.v, theories/CarryVirtual.v
- Axiom audit: every name

### Def. 5.3.14 Concurrent Feature Normal Form

- Rocq:
  - `ConcurrentFeature.Reduction.Lifting.normalForm`
  - `CarryConcurrentFeature.NatCarry.Lift.lift_round_trip`
  - `ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_resolutions`
  - `ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_idempotent`
- Files: theories/ConcurrentFeature.v, theories/CarryConcurrentFeature.v
- Axiom audit: every name

### Def. 5.4.1 Representative

- Rocq:
  - `Crossing.Representative`
  - `PackageFormula.AsRepresentative.decoded`
  - `PackageFormula.AsRepresentative.encoded`
  - `ConcurrentFeature.AsRepresentative.decoded`
  - `ConcurrentFeature.AsRepresentative.encoded`
  - `Conflict.AsRepresentative.decoded`
  - `Conflict.AsRepresentative.encoded`
- Files:
  - theories/Crossing.v
  - theories/PackageFormula.v
  - theories/ConcurrentFeature.v
  - theories/Conflict.v
- Axiom audit: some names

### Def. 5.4.2 Crossing

- Rocq: `Crossing.IsResolution`, `Crossing.reduce`
- File: theories/Crossing.v
- Axiom audit: every name

The crossings K and provides Π_K are the arguments `K` and `Pi` of each, lists
of pairs, as a calculus's packages have no order; N_K and V_K are the
functor's parameters `NK` and `VK`.

### Def. 5.4.3 Crossing Resolution

- Rocq: `Crossing.IsResolution`
- File: theories/Crossing.v
- Axiom audit: every name

### Def. 5.4.4 Crossing Reduction

- Rocq:
  - `Crossing.reduce`
  - `Crossing.selectorVersions`
  - `Sum.AsReduction.reduce`
  - `Sum.AsRepresentative.decoded`
  - `Sum.AsRepresentative.encoded`
- File: theories/Crossing.v
- Axiom audit: every name
- Examples: test/theories/CrossingExamples.v

For any given k, the k-instance Crossing Resolution and Reduction are
mechanised as k − 1 applications of `Sum`, each joining two reductions with
representatives into one without crossings, followed by one application of
`Crossing`, which adds the crossings and provides; the crossing examples take
k = 3. What is not mechanised is a single theorem quantified over k: `Sum` is
a functor over two reductions, and a module cannot be indexed by k. `Sum`'s
root depends on its second instance's root, so the first root depends on every
other. `Smoke.v` applies `Sum` to the Package Formula and Concurrent Feature
Reductions and `Crossing` to the result. A provider version pairs a package of
the summed core, in $(\biguplus_i N'_i) \times (\biguplus_i V'_i)$, with a
shared version; only representatives occur there, as in the thesis's
$\biguplus_i (N'_i \times V'_i)$. $K$ and $\Pi_K$ are finite lists.

The examples are Fig. 5.4: $I_\Psi$, $I_{CF}$ and $I_\Gamma$, instances of the
Package Formula Calculus, the Concurrent Feature Package Calculus and the
Conflict Package Calculus, joined as `Sum (Sum I_Psi I_CF) I_Gamma`. They
prove its two Crossing Resolutions, satisfying $d_\beta$ from $I_{CF}$ and from
$I_\Gamma$ (`CrossingExamples.crossing_i`, `CrossingExamples.crossing_ii`),
and their core resolutions by Crossing Completeness (`CrossingExamples.core_i`,
`CrossingExamples.core_ii`), and compute $\Delta_K$
(`CrossingExamples.reduced_dependencies`), the root
(`CrossingExamples.reduced_root`) and the version of $d_\beta$'s selector name
each chooses (`CrossingExamples.choose_i`, `CrossingExamples.choose_ii`).

### Thm 5.4.5 Crossing Soundness

- Rocq:
  - `Crossing.crossing_soundness`
  - `Crossing.decode`
  - `Sum.AsReduction.soundness`
  - `Sum.AsReduction.decode`
- File: theories/Crossing.v
- Axiom audit: every name

The thesis's decode(S) is `Crossing.decode` of `Sum`'s decode, the pair of
each side's decode of its restriction, nested once per `Sum`.

### Thm 5.4.6 Crossing Completeness

- Rocq:
  - `Crossing.crossing_completeness`
  - `Crossing.encode`
  - `Crossing.chooseSelector`
  - `Sum.AsReduction.completeness`
  - `Sum.AsReduction.encode`
- File: theories/Crossing.v
- Axiom audit: every name

`chooseSelector` and `encode` test rep(q) ∈ encode_j(S_j) where the thesis
has q ∈ dom_j(S_j), which Encoded (Def. 5.4.1) makes the same.

### Thm 5.4.7 Crossing Retraction

- Rocq:
  - `Crossing.crossing_retraction`
  - `Crossing.restrict_encode`
  - `Sum.AsReduction.restrict_encode`
  - `Sum.AsReduction.retraction`
- File: theories/Crossing.v
- Axiom audit: every name

`crossing_retraction`'s premise is X.decode I (X.encode I S_X) = S_X for the
summed calculus X; `Crossing.restrict_encode` gives decode(encode(S_K)) =
X.decode I (X.encode I S_K). `Sum.AsReduction.retraction` gives the premise for
`Sum` from each side's, through `Sum.AsReduction.restrict_encode`, which splits
`Sum`'s encoding into each side's. Each side's retraction is its reduction's
retraction theorem: `PackageFormula.Reduction.package_formula_retraction` and
`Conflict.Reduction.conflict_retraction`, which take no hypothesis, and
`ConcurrentFeature.Reduction.concurrent_feature_retraction`, which takes
IsResolution and Parent Dependency.

## Appendix A: lifts

Each lift is the module `Lift` of a `theories/Carry<Calculus>.v`, with its
recognition, Round-Trip (`lift_round_trip`) and Soundness and Completeness
(`lift_correct`); Resolutions
and Idempotent are the calculus's own `Reduction.Lifting` lemmas, which
`lift_resolutions` and `lift_idempotent` restate.

### Def. A.2.1 Conflict Lift

- Rocq:
  - `CarryConflict.NatCarry.Lift.lift`
  - `CarryConflict.NatCarry.Lift.recog_spec`
  - `CarryConflict.NatCarry.Lift.lift_round_trip`
  - `CarryConflict.NatCarry.Lift.lift_correct`
  - `Conflict.Reduction.Lifting.conflict_lift_resolutions`
  - `Conflict.Reduction.Lifting.conflict_lift_idempotent`
- Files: theories/CarryConflict.v, theories/Conflict.v
- Axiom audit: every name

### Def. A.3.1 Concurrent Lift

- Rocq:
  - `CarryConcurrent.NatCarry.Lift.lift`
  - `CarryConcurrent.NatCarry.Lift.recName_spec`
  - `CarryConcurrent.NatCarry.Lift.recInt_spec`
  - `CarryConcurrent.NatCarry.Lift.lift_round_trip`
  - `CarryConcurrent.NatCarry.Lift.lift_correct`
  - `Concurrent.Reduction.Lifting.concurrent_lift_resolutions`
  - `Concurrent.Reduction.Lifting.concurrent_lift_idempotent`
- Files: theories/CarryConcurrent.v, theories/Concurrent.v
- Axiom audit: every name

The normal form is the merged instance
(`Concurrent.Reduction.Lifting.normalForm`), as Def. 5.3.7 gives it, so
Round-Trip holds for every instance. The lift's decode and encode read the lifted
instance's $\Delta_C$ unmerged (`encodeW`, `decodeW`).

### Def. A.4.1 Peer Dependency Lift

- Rocq:
  - `CarryPeerDependency.NatCarry.Lift.lift`
  - `CarryPeerDependency.NatCarry.Lift.okN_spec`
  - `CarryPeerDependency.NatCarry.Lift.okD_spec`
  - `CarryPeerDependency.NatCarry.Lift.lift_round_trip`
  - `CarryPeerDependency.NatCarry.Lift.lift_correct`
  - `PeerDependency.Reduction.Lifting.peer_lift_resolutions`
  - `PeerDependency.Reduction.Lifting.peer_lift_idempotent`
- Files: theories/CarryPeerDependency.v, theories/PeerDependency.v
- Axiom audit: every name

Resolutions assumes Parent Dependency, as §A.4 says.

### Def. A.5.1 Visibility Lift

- Rocq:
  - `CarryVisibility.NatCarry.Lift.lift`
  - `CarryVisibility.NatCarry.Lift.imageb_spec`
  - `CarryVisibility.NatCarry.Lift.lift_round_trip`
  - `CarryVisibility.NatCarry.Lift.lift_correct`
  - `Visibility.Reduction.Lifting.visibility_lift_resolutions`
  - `Visibility.Reduction.Lifting.visibility_lift_idempotent`
- Files: theories/CarryVisibility.v, theories/Visibility.v
- Axiom audit: every name

Resolutions assumes Origin Visibility and Parent Dependency, as §A.5 says.

### Def. A.6.1 Feature Lift

- Rocq:
  - `CarryFeature.NatCarry.Lift.lift`
  - `CarryFeature.NatCarry.Lift.recB_spec`
  - `CarryFeature.NatCarry.Lift.lift_round_trip`
  - `CarryFeature.NatCarry.Lift.lift_correct`
  - `Feature.Reduction.Lifting.feature_lift_resolutions`
  - `Feature.Reduction.Lifting.feature_lift_idempotent`
- Files: theories/CarryFeature.v, theories/Feature.v
- Axiom audit: every name

Round-Trip assumes the root has no features, as §A.6 says. The normal form
(`Feature.Reduction.Lifting.normalForm`) is that of the merged instance, as
Def. 5.3.10 gives it.

### Def. A.7.1 Package Formula Lift

- Rocq:
  - `CarryPackageFormula.NatCarry.Lift.lift`
  - `CarryPackageFormula.NatCarry.Lift.lift_round_trip`
  - `CarryPackageFormula.NatCarry.Lift.lift_correct`
  - `PackageFormula.Reduction.Lifting.package_formula_lift_resolutions`
  - `PackageFormula.Reduction.Lifting.package_formula_lift_idempotent`
- Files: theories/CarryPackageFormula.v, theories/PackageFormula.v
- Axiom audit: every name

### Def. A.8.1 Variable Formula Lift

- Rocq:
  - `CarryVariableFormula.NatCarry.Lift.lift`
  - `CarryVariableFormula.NatCarry.Lift.hasValues_spec`
  - `CarryVariableFormula.NatCarry.Lift.lift_round_trip`
  - `CarryVariableFormula.NatCarry.Lift.lift_correct`
  - `VariableFormula.Reduction.Lifting.variable_formula_lift_resolutions`
  - `VariableFormula.Reduction.Lifting.variable_formula_lift_idempotent`
- Files: theories/CarryVariableFormula.v, theories/VariableFormula.v
- Axiom audit: every name

Round-Trip assumes every $Y_x$ non-empty, as §A.8 says.

### Def. A.9.1 Virtual Package Lift

- Rocq:
  - `CarryVirtual.NatCarry.Lift.lift`
  - `CarryVirtual.NatCarry.Lift.recN_good`
  - `CarryVirtual.NatCarry.Lift.recN_greatest`
  - `CarryVirtual.NatCarry.Lift.lift_round_trip`
  - `CarryVirtual.NatCarry.Lift.lift_correct`
  - `Virtual.Reduction.Lifting.virtual_lift_resolutions`
  - `Virtual.Reduction.Lifting.virtual_lift_idempotent`
- Files: theories/CarryVirtual.v, theories/Virtual.v
- Axiom audit: every name

### Def. A.10.1 Concurrent Feature Lift

- Rocq:
  - `CarryConcurrentFeature.NatCarry.Lift.lift`
  - `CarryConcurrentFeature.NatCarry.Lift.lift_round_trip`
  - `CarryConcurrentFeature.NatCarry.Lift.lift_correct`
  - `CarryConcurrentFeature.EncodeAtI.encode_at_I_differs`
  - `ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_resolutions`
  - `ConcurrentFeature.Reduction.Lifting.concurrent_feature_lift_idempotent`
- Files: theories/CarryConcurrentFeature.v, theories/ConcurrentFeature.v
- Axiom audit: every name

Round-Trip assumes the root has no features, as §A.10 says.

## Chapter 6: modelling real package managers

### Def. 6.1.1 Debian Package Calculus

- Rocq: `Debian.Inst`
- File: theories/Debian.v
- Axiom audit: none

### Def. 6.1.2 Debian Resolution

- Rocq: `Debian.IsResolution`, `Debian.Match`, `Debian.matchb`
- File: theories/Debian.v
- Axiom audit: some names

### Def. 6.1.3 Debian Reduction

- Rocq:
  - `Debian.Reduction.reduce`
  - `Debian.Reduction.reduceReal`
  - `Debian.Reduction.reduceDeps`
  - `Debian.Reduction.dependees`
  - `Debian.Reduction.versions`
- File: theories/Debian.v
- Axiom audit: every name

As the thesis presents it. `dependees` is the Rocq's definition of the
dependencies, and `Debian.Reduction.mem_reduceReal` shows `versions` contains
every package of $R$.

### Thm 6.1.4 Debian Soundness

- Rocq: `Debian.Reduction.debian_soundness`, `Debian.Reduction.debianResolution`
- File: theories/Debian.v
- Axiom audit: some names

### Thm 6.1.5 Debian Completeness

- Rocq:
  - `Debian.Reduction.debian_completeness`
  - `Debian.Reduction.coreResolution`
- File: theories/Debian.v
- Axiom audit: some names

### Thm 6.1.6 Debian Retraction

- Rocq: `Debian.Reduction.debian_retraction`
- File: theories/Debian.v
- Axiom audit: every name

The Rocq holds for every set of packages.

### Thm 6.1.7 Debian Locality

- Rocq:
  - `Debian.Reduction.Locality.versions_lookupOrig`
  - `Debian.Reduction.Locality.dependees_lookupOrig`
  - `Debian.Reduction.Locality.versions_lookupDisjunct`
  - `Debian.Reduction.Locality.dependees_lookupDisjunct`
  - `Debian.Reduction.Locality.versions_lookupSoft`
  - `Debian.Reduction.Locality.dependees_lookupSoft`
  - `Debian.Reduction.Locality.versions_lookupSelector`
  - `Debian.Reduction.Locality.dependees_lookupSelector`
  - `Debian.Reduction.Locality.dependees_lookupAbsent`
- File: theories/Debian.v
- Axiom audit: every name

A lemma per case.

### Def. 6.1.8 Multiarch Debian Package Calculus

- Rocq: `MultiarchDebian.Inst`, `MultiarchDebian.classOf`
- File: theories/MultiarchDebian.v
- Axiom audit: none

The thesis's $\mu$ gives a package at most one class; the Rocq's relation may
give several, and `classOf` reads the least (`No` < `Foreign` < `Same` <
`Allowed`). On the thesis's instances `classOf` is $\mu(p)$, and the theorems
hold for every relation under `classOf`.

### Def. 6.1.9 Multiarch Debian Resolution

- Rocq:
  - `MultiarchDebian.IsResolution`
  - `MultiarchDebian.Match`
  - `MultiarchDebian.ConflictMatch`
- File: theories/MultiarchDebian.v
- Axiom audit: none

### Def. 6.1.10 Multiarch Debian Reduction

- Rocq:
  - `MultiarchDebian.Reduction.reduce`
  - `MultiarchDebian.Reduction.reduceInst`
  - `MultiarchDebian.Reduction.dependees`
  - `MultiarchDebian.Reduction.declDependees`
- File: theories/MultiarchDebian.v
- Axiom audit: every name

Reduces to the Debian Package Calculus.

### Thm 6.1.11 Multiarch Debian Soundness

- Rocq: `MultiarchDebian.Reduction.multiarch_debian_soundness`
- File: theories/MultiarchDebian.v
- Axiom audit: every name

The Rocq assumes every real package's architecture configured, which in the
thesis is $R_M$'s type (Def. 6.1.8).

### Thm 6.1.12 Multiarch Debian Completeness

- Rocq: `MultiarchDebian.Reduction.multiarch_debian_completeness`
- File: theories/MultiarchDebian.v
- Axiom audit: every name

The same hypothesis.

### Thm 6.1.13 Multiarch Debian Retraction

- Rocq: `MultiarchDebian.Reduction.multiarch_debian_retraction`
- File: theories/MultiarchDebian.v
- Axiom audit: every name

### Thm 6.1.14 Multiarch Debian Locality

- Rocq:
  - `MultiarchDebian.Reduction.Locality.versions_lookupOrig`
  - `MultiarchDebian.Reduction.Locality.versions_lookupOrig_pseudo`
  - `MultiarchDebian.Reduction.Locality.dependees_lookupOrig`
  - `MultiarchDebian.Reduction.Locality.versions_lookupDisjunct`
  - `MultiarchDebian.Reduction.Locality.dependees_lookupDisjunct`
  - `MultiarchDebian.Reduction.Locality.versions_lookupSoft`
  - `MultiarchDebian.Reduction.Locality.dependees_lookupSoft`
  - `MultiarchDebian.Reduction.Locality.versions_lookupSelector`
  - `MultiarchDebian.Reduction.Locality.dependees_lookupSelector`
  - `MultiarchDebian.Reduction.Locality.dependees_lookupAbsent`
- File: theories/MultiarchDebian.v
- Axiom audit: every name

An original package's dependees case assumes the package real, which the theorem
does not state.

### Def. 6.2.1 opam Filter

- Rocq: `Opam.Filter`, `Opam.satF`, `Opam.evalF`, `Opam.satF_evalF`
- File: theories/Opam.v
- Axiom audit: some names

A Boolean's value and its string are parameters (`Opam.ValueBool`), where the
thesis fixes them.

### Def. 6.2.2 opam Package Calculus

- Rocq: `Opam.Inst`
- File: theories/Opam.v
- Axiom audit: none

### Def. 6.2.3 opam Resolution

- Rocq: `Opam.IsResolution`, `Opam.depexts`, `Opam.Bridge.withRoot_iff`
- File: theories/Opam.v
- Axiom audit: some names

`withRoot_iff`: the request realised as a root.

### Def. 6.2.4 opam Reduction

- Rocq:
  - `Opam.Reduction.reduce`
  - `Opam.Reduction.reduceReal`
  - `Opam.Reduction.dependees`
  - `Opam.Reduction.encR`
- File: theories/Opam.v
- Axiom audit: every name

To the Package Formula Calculus, as the thesis presents it, except for a
conflict on the declarer's own name: there the Rocq emits the atom
$\neg(n, \emptyset)$, which every resolution satisfies
(`Opam.Reduction.confVS`). `dependees` is the Rocq's definition of the
dependencies, and `Opam.Reduction.Locality.versions_reduceReal` shows
`versions` agrees with the packages $R_\Psi$.

### Thm 6.2.5 opam Soundness

- Rocq:
  - `Opam.Reduction.opam_soundness`
  - `Opam.Reduction.opamResolution`
  - `Opam.Reduction.opam_core_soundness`
- File: theories/Opam.v
- Axiom audit: every name

`opam_core_soundness` composes it with Package Formula Soundness, down to the
core.

### Thm 6.2.6 opam Completeness

- Rocq:
  - `Opam.Reduction.opam_completeness`
  - `Opam.Reduction.coreResolution`
  - `Opam.Reduction.opam_core_completeness`
- File: theories/Opam.v
- Axiom audit: every name

### Thm 6.2.7 opam Retraction

- Rocq: `Opam.Reduction.opam_retraction`, `Opam.Reduction.opam_core_retraction`
- File: theories/Opam.v
- Axiom audit: every name

### Thm 6.2.8 opam Locality

- Rocq:
  - `Opam.Reduction.coreVersions`, `Opam.Reduction.coreDependees`
  - `Opam.Reduction.Locality.versions_lookupOrigCore`
  - `Opam.Reduction.Locality.versions_lookupClassCore`
  - `Opam.Reduction.Locality.versions_lookupDisjunctCore`
  - `Opam.Reduction.Locality.dependees_lookupOrigCore`
  - `Opam.Reduction.Locality.dependees_lookupClassCore`
  - `Opam.Reduction.Locality.dependees_lookupDisjunctCore`
  - `Opam.Reduction.Locality.dependees_lookupAbsentCore`
  - `Opam.Reduction.Locality.coreVersions_reduceReal`
  - `Opam.Reduction.Locality.coreDependees_reduceDeps`
- File: theories/Opam.v
- Axiom audit: every name

The tool's lookups pass no pins, so pins are proved for but not exercised.

### Def. 6.3.1 Alpine Package Calculus

- Rocq: `Alpine.Inst`, `Alpine.ApkVersionMatch`
- File: theories/Alpine.v
- Axiom audit: none

### Def. 6.3.2 Alpine Resolution

- Rocq: `Alpine.IsResolution`, `Alpine.Match`, `Alpine.Bridge.withRoot_iff`
- File: theories/Alpine.v
- Axiom audit: some names

`withRoot_iff`: the world realised as a root.

### Def. 6.3.3 Alpine Reduction

- Rocq:
  - `Alpine.Reduction.reduce`
  - `Alpine.Reduction.reduceReal`
  - `Alpine.Reduction.mem_reduceReal`
  - `Alpine.Reduction.dependees`
  - `Alpine.Reduction.installIfForm`
- File: theories/Alpine.v
- Axiom audit: every name

Proved for any designation (the functor `Alpine.ReductionUnder`);
`Alpine.Reduction` is its instance at the least.

### Thm 6.3.4 Alpine Soundness

- Rocq:
  - `Alpine.Reduction.alpine_soundness`
  - `Alpine.Reduction.alpine_core_soundness`
- File: theories/Alpine.v
- Axiom audit: every name

Assumes `Alpine.Reduction.WfInstallIf`, which Def. 6.3.1 assumes of every
instance.

### Thm 6.3.5 Alpine Completeness

- Rocq:
  - `Alpine.Reduction.alpine_completeness`
  - `Alpine.Reduction.alpine_core_completeness`
- File: theories/Alpine.v
- Axiom audit: every name

### Thm 6.3.6 Alpine Retraction

- Rocq:
  - `Alpine.Reduction.alpine_retraction`
  - `Alpine.Reduction.alpine_core_retraction`
- File: theories/Alpine.v
- Axiom audit: every name

### Thm 6.3.7 Alpine Locality

- Rocq:
  - `Alpine.Reduction.coreVersions`, `Alpine.Reduction.coreDependees`
  - `Alpine.Reduction.Locality.versions_lookupOrigCore`
  - `Alpine.Reduction.Locality.versions_lookupDisjunctCore`
  - `Alpine.Reduction.Locality.dependees_lookupOrig`
  - `Alpine.Reduction.Locality.dependees_lookupOrigCore`
  - `Alpine.Reduction.Locality.dependees_lookupProvCore`
  - `Alpine.Reduction.Locality.dependees_lookupDisjunctCore`
  - `Alpine.Reduction.Locality.dependees_lookupAbsentCore`
  - `Alpine.Reduction.Locality.coreVersions_reduceReal`
  - `Alpine.Reduction.Locality.coreDependees_reduceDeps`
- File: theories/Alpine.v
- Axiom audit: every name

The tool builds an original package's sub-instance at $ms_p$ less the
bare-provider names, enough for its dependency formulae (`dependees_subInst`).

### Def. 6.4.1 Cargo Package Calculus

- Rocq: `Cargo.Inst`, `Cargo.rgHolds`, `Cargo.csHolds`
- Files: theories/Cargo.v, theories/Semver.v
- Axiom audit: some names

The granularity is any function of the instance, where the thesis fixes semver
compatibility. A range is a disjunction of comparator sets, holding when one
of them does (`Semver.rgHolds`); a requirement is the case of one.

### Def. 6.4.2 Cargo Resolution

- Rocq: `Cargo.IsResolution`, `Cargo.slotActive`
- File: theories/Cargo.v
- Axiom audit: none

Weak feature entries are read as activating; the conditional reading is not
mechanised, as §6.4 says.

The thesis's $S_{\mathit{Cg}}$ is the Rocq's `FS`, and
$\mathit{dom}(S_{\mathit{Cg}})$ its `S`: `res_subset`, `res_fs_dom` and
`res_fs_total` say $S = \mathit{dom}(\mathit{FS}) \subseteq R$, and
`res_feature_unification` makes $fs_p$ one set. Class Exclusion is
`res_links_unique`.

### Def. 6.4.3 Cargo Reduction

- Rocq:
  - `Cargo.Reduction.reduce`
  - `Cargo.Reduction.reduceReal`
  - `Cargo.Reduction.dependeesBy`
  - `Cargo.Reduction.versions`
- File: theories/Cargo.v
- Axiom audit: every name

As the thesis presents it. `dependeesBy` is the Rocq's definition of the
dependencies, and `versions` agrees with the packages $R$
(`versions_reduceReal*`, Thm 6.4.7), so a resolver may answer from
the lookups alone.

### Thm 6.4.4 Cargo Soundness

- Rocq:
  - `Cargo.Reduction.cargo_soundness`
  - `Cargo.Reduction.cargoResolution`
  - `Cargo.Reduction.features`
  - `Cargo.Reduction.parents`
- File: theories/Cargo.v
- Axiom audit: every name

### Thm 6.4.5 Cargo Completeness

- Rocq: `Cargo.Reduction.cargo_completeness`, `Cargo.Reduction.coreResolution`
- File: theories/Cargo.v
- Axiom audit: every name

### Thm 6.4.6 Cargo Retraction

- Rocq: `Cargo.Reduction.cargo_retraction`, `Cargo.ParentDependency`
- File: theories/Cargo.v
- Axiom audit: some names

### Thm 6.4.7 Cargo Locality

- Rocq:
  - `Cargo.Reduction.Locality.versions_lookupRoot`
  - `Cargo.Reduction.Locality.dependees_lookupRoot`
  - `Cargo.Reduction.Locality.versions_lookupGranular`
  - `Cargo.Reduction.Locality.dependees_lookupGranular`
  - `Cargo.Reduction.Locality.versions_lookupFeaturePackage`
  - `Cargo.Reduction.Locality.dependees_lookupFeaturePackage`
  - `Cargo.Reduction.Locality.versions_lookupSlot`
  - `Cargo.Reduction.Locality.dependees_lookupSlot`
  - `Cargo.Reduction.Locality.versions_lookupDecision`
  - `Cargo.Reduction.Locality.dependees_lookupDecision`
  - `Cargo.Reduction.Locality.dependees_lookupClass`
  - `Cargo.Reduction.Locality.versions_lookupClass`
  - `Cargo.Reduction.Locality.versions_reduceRealRoot`
  - `Cargo.Reduction.Locality.versions_reduceRealGranular`
  - `Cargo.Reduction.Locality.versions_reduceRealFeaturePackage`
  - `Cargo.Reduction.Locality.versions_reduceRealSlot`
  - `Cargo.Reduction.Locality.versions_reduceRealDecision`
  - `Cargo.Reduction.Locality.versions_reduceRealClass`
  - `Cargo.Reduction.Locality.dependees_reduceDeps`
  - `Cargo.Reduction.Locality.dependees_reduceDepsInert`
- File: theories/Cargo.v
- Axiom audit: every name

The thesis's $ms$ is `Cargo.Reduction.Locality.reads`.

## Chapter 7: the tool and its evaluation

Chapter 7 numbers no definition or theorem. What §7.3 lists as trusted (the
parsers and comparators, the code that assembles each lookup's sub-instance, the
resolver, preference and the environment valuation) has no Rocq counterpart;
README.md's Trusted base says the same of the code.

Chapter 7's claims about the mechanisation:

### §7.3 `--check`: a passing check means $S$ is a resolution of the instance the lookups answer, reached from the query

- Rocq:
  - `Core.check`
  - `Core.check_spec`
  - `Core.check_resolution`
  - `Core.check_iff`
  - `Core.check_agree`
- File: theories/Core.v
- Axiom audit: every name

### §7.3 the explored instance: a lookup whose answer can grow only grows

- Rocq:
  - `Opam.Reduction.Locality.versions_class_mono`
  - `Cargo.Reduction.Locality.versions_class_mono`
- Files: theories/Opam.v, theories/Cargo.v
- Axiom audit: every name

The frontend's other obligations, and the resolver's half of the contract, are
not mechanised, as §7.3 says.

### Evaluation (§7.5)

Every table and figure is written by `eval/paper/figures.py`, from the run
directories that `eval/paper/run/all.sh <base>` makes at one commit:

```sh
NPM=0 eval/paper/run/all.sh <base> # build, the runs, bench, triage, figures
python3 eval/paper/figures.py <base>/figures.conf <out> \
  --thesis --no-npm                # the thesis's version of each
```

`all.sh` writes `<base>/figures.conf`, naming each run below, and runs
`figures.py`, with `--no-npm` under `NPM=0`: the thesis leaves out npm,
which that flag drops. The thesis's tables and figures come from the run
whose results archive [eval/paper/run/README.md](eval/paper/run/README.md)
names. `data/*.tsv` beside the outputs holds the numbers behind each, and
`provenance.md` each source's run, binary and commit.

`prep.sh` gathers the query sets under `<base>/runs/`: Cargo's targeted
set and opam's `--with-test` set it makes, and the random-order samples and
Debian's multiarch sets it copies from the paths `env.sh` names. The
snapshots are those `eval/SNAPSHOTS` lists, and the tools are pinned by
`nix/flake.lock`. Running the harness itself is in
[eval/README.md](eval/README.md).

#### Fig. 7.2 outcomes

- Output of `figures.py`: `fig-A-outcomes.tex`
- Runs (under `<base>/runs/`): `full-debian`, `ma-tgt-debian`,
  `ma-sample-debian`, `full-alpine`, `full-opam`, `wt-opam`, `full-cargo`
- Made by (`eval/paper/run/`): `laneA.sh` (Debian), `laneB.sh` (Alpine, Cargo),
  `laneD.sh` (opam), each through `eval/<eco>/scale.sh`.

#### Fig. 7.3 timing

- Output of `figures.py`: `fig-E-timing.tex`
- Runs (under `<base>/runs/`): `<base>/bench`
- Made by (`eval/paper/run/`): `bench.sh` through `eval/bench.sh`,
  `eval/bench/stratify.py`, `eval/bench/summary.py`.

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
