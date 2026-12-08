From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import Smoke.
Import ListNotations.

(* Conflict Class, before any proof: what the reduction produces, what lift_0 does, and the core instances a structural lift must face. *)
Module CCExamples.
  Module CC := Smoke.ConflictClass.
  Module R := CC.Reduction.
  Module C := R.Reduced.

  Definition o (n v : nat) : C.Package.t := (R.Name.Orig n, R.Version.Orig v).
  Definition kp (k n : nat) : C.Package.t := (R.Name.Class k, R.Version.Name n).

  (* Core's resolution conditions as a boolean, by membership alone: the
     checker does not reduce under reflexivity on these types. *)
  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (S : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList S in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) S &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) vs) S)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) ||
        match R.Version.compare (snd p) (snd q) with Eq => true | _ => false
        end) S) S.

  Definition clsOK (Om : CC.ConflictClassRel.t) (S : list (nat * nat)) :=
    forallb (fun '((p, k)) => forallb (fun '((q, k')) =>
        negb (Nat.eqb k k' &&
              CC.PackageSet.mem p (CC.PackageSet.ofList S) &&
              CC.PackageSet.mem q (CC.PackageSet.ofList S)) ||
        (Nat.eqb (fst p) (fst q) && Nat.eqb (snd p) (snd q)))
      (CC.ConflictClassRel.elements Om)) (CC.ConflictClassRel.elements Om).

  Definition ccOK (I : CC.Inst) (S : list (nat * nat)) : bool :=
    let SS := CC.PackageSet.ofList S in
    forallb (fun p => CC.PackageSet.mem p (CC.inst_real I)) S &&
    CC.PackageSet.mem (CC.inst_root I) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (CC.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && CC.VSet.mem (snd q) vs) S)
      (CC.Source.DependencyRel.elements (CC.inst_deps I)) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) S) S &&
    clsOK (CC.inst_cls I) S.

  Definition sameInst (I J : CC.Inst) : bool :=
    CC.PackageSet.equal (CC.inst_real I) (CC.inst_real J) &&
    CC.Source.DependencyRel.equal (CC.inst_deps I) (CC.inst_deps J) &&
    CC.ConflictClassRel.equal (CC.inst_cls I) (CC.inst_cls J) &&
    (let '(n, v) := CC.inst_root I in let '(m, u) := CC.inst_root J in
     Nat.eqb n m && Nat.eqb v u).

  Definition mkCC R D Om r : CC.Inst :=
    CC.MkInst (CC.PackageSet.ofList R) (CC.Source.DependencyRel.ofList D)
      (CC.ConflictClassRel.ofList Om) r.

  Definition mkCore R D r : C.Inst :=
    C.MkInst (C.PackageSet.ofList R) (C.DependencyRel.ofList D) r.

  (* (a) The reduction of Smoke's clsI: (1,10), (1,11), (2,20), all in
     class 0, root (1,10).  The lift gives clsI back.  Its one resolution
     is {(1,10)}; the core's is {(1,10), class 0 at name 1}. *)
  Definition ccA := R.reduce clsI.
  Example ccA_lift : sameInst (R.Lifting.lift (1, 10) ccA) clsI = true.
  Proof. reflexivity. Qed.
  Example ccA_source : ccOK clsI [(1, 10)] = true.
  Proof. reflexivity. Qed.
  Example ccA_source_excl : ccOK clsI [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.
  Example ccA_core : coreOK ccA [o 1 10; kp 0 1] = true.
  Proof. reflexivity. Qed.
  Example ccA_core_excl :
    coreOK ccA [o 1 10; kp 0 1; o 2 20; kp 0 2] = false.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  The lift is the same
     instance with no class, and both sides have {(1,10), (2,20)}. *)
  Definition ccB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (R.Name.Orig 2, C.VSet.singleton (R.Version.Orig 20)))]
    (o 1 10).
  Example ccB_lift : sameInst (R.Lifting.lift (1, 10) ccB)
    (mkCC [(1, 10); (2, 20)] [((1, 10), (2, CC.VSet.singleton 20))] []
       (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example ccB_core : coreOK ccB [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_source :
    ccOK (R.Lifting.lift (1, 10) ccB) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.

  (* (c) The motivating case: the root needs class 0 with no version.  The
     core has no resolution.  lift_0 puts the root in class 0
     and drops the edge, so {(1,10)} is a resolution of the lift.  A
     structural lift must not: the edge is not one the reduction makes
     (its version set is not {Name 1}). *)
  Definition ccC := mkCore [o 1 10; kp 0 1]
    [(o 1 10, (R.Name.Class 0, C.VSet.empty))] (o 1 10).
  Example ccC_core_root : coreOK ccC [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example ccC_core_cls : coreOK ccC [o 1 10; kp 0 1] = false.
  Proof. reflexivity. Qed.
  Example ccC_lift_main :
    ccOK (R.Lifting.lift (1, 10) ccC) [(1, 10)] = true.
  Proof. reflexivity. Qed.

  (* (d) A class edge the reduction never makes, read as a disjunction:
     the root (1,1) needs class 0 at name 2 or name 3.  The core accepts
     {(1,1), class 0 at name 2}, so completeness forces {(1,1)} to be a
     resolution of any lift, and soundness then needs the encoding of
     {(1,1)}, which adds class packages only at the root's own name, to
     be a core resolution; it is not.  So no lift is sound and complete
     here, whatever it does: core instances of this shape must be
     excluded by StructuralHyp. *)
  Definition ccD := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    [(o 1 1, (R.Name.Class 0,
              C.VSet.ofList [R.Version.Name 2; R.Version.Name 3]));
     (o 2 1, (R.Name.Class 0, C.VSet.singleton (R.Version.Name 2)));
     (o 3 1, (R.Name.Class 0, C.VSet.singleton (R.Version.Name 3)))]
    (o 1 1).
  Example ccD_core : coreOK ccD [o 1 1; kp 0 2] = true.
  Proof. reflexivity. Qed.
  Example ccD_core_root_alone : coreOK ccD [o 1 1] = false.
  Proof. reflexivity. Qed.
End CCExamples.
