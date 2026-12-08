From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core ConflictClass.
From PackageCalculus Require Signatures StructuralLift.
Import ListNotations.

Module StructuralConflictClass (N V : UsualOrderedType).
  Module CC := ConflictClass N V.
  Import CC.Reduction.
  Module C := CC.Reduction.Reduced.
  Module NEqb := UOTEqb N.
  Module PEqb := UOTEqb CC.Package.

  Definition orig (n : N.t) (v : V.t) : C.Package.t :=
    (Name.Orig n, Version.Orig v).
  Definition clsPkg (k n : N.t) : C.Package.t :=
    (Name.Class k, Version.Name n).

  (* An original package is in class k when one of its edges into k admits
     its own name: the reduction's edge, read without its exact set. *)
  Definition tryOwn (e : C.DependencyElt.t) : option CC.ConflictClassElt.t :=
    match e with
    | ((Name.Orig n, Version.Orig v), (Name.Class k, ws)) =>
        if C.VSet.mem (Version.Name n) ws then Some ((n, v), k) else None
    | _ => None
    end.

  Definition liftCls (D' : C.DependencyRel.t) : CC.ConflictClassRel.t :=
    Lifting.SOtdi.filterMap tryOwn D'.

  (* An edge into a class that membership cannot meet: it admits no own
     name, or the class package is missing.  The package can then never be
     chosen, which an edge to its own name with no version says. *)
  Definition tryBad (R' : C.PackageSet.t) (e : C.DependencyElt.t) :
      option CC.Source.DependencyElt.t :=
    match e with
    | ((Name.Orig n, Version.Orig v), (Name.Class k, ws)) =>
        if C.PackageSet.mem (orig n v) R' &&
           negb (C.VSet.mem (Version.Name n) ws &&
                 C.PackageSet.mem (clsPkg k n) R')
        then Some ((n, v), (n, CC.VSet.empty)) else None
    | _ => None
    end.

  Definition badDeps (R' : C.PackageSet.t) (D' : C.DependencyRel.t) :
      CC.Source.DependencyRel.t :=
    Lifting.SOtdd.filterMap (tryBad R') D'.

  (* A class package's edges to original names become its members' edges:
     a member brings the class package into the encoding. *)
  Module SOcd := SetOps CC.ConflictClassElt CC.Source.DependencyElt
    CC.ConflictClassRel CC.Source.DependencyRel.
  Definition carried (Om : CC.ConflictClassRel.t) (e : C.DependencyElt.t) :
      CC.Source.DependencyRel.t :=
    match e with
    | ((Name.Class k, Version.Name n), (Name.Orig m, ws)) =>
        SOcd.filterMap (fun '(q, k') =>
            if NEqb.eqb (fst q) n && NEqb.eqb k' k
            then Some (q, (m, Lifting.decodeVS ws)) else None) Om
    | _ => CC.Source.DependencyRel.empty
    end.

  Definition carriedDeps (D' : C.DependencyRel.t) :
      CC.Source.DependencyRel.t :=
    Lifting.SOtdd.unionMap (carried (liftCls D')) D'.

  (* The lift's root must bring the core root: an edge to it when it is
     original and another package, and no resolution when it is not
     original. *)
  Definition rootDeps (x : CC.Package.t) (r' : C.Package.t) :
      CC.Source.DependencyRel.t :=
    match tryInvPkg r' with
    | Some p =>
        if PEqb.eqb p x then CC.Source.DependencyRel.empty
        else CC.Source.DependencyRel.singleton
               (x, (fst p, CC.VSet.singleton (snd p)))
    | None => CC.Source.DependencyRel.singleton (x, (fst x, CC.VSet.empty))
    end.

  Definition liftDeps (x : CC.Package.t) (I' : C.Inst) :
      CC.Source.DependencyRel.t :=
    let D' := C.inst_deps I' in
    CC.Source.DependencyRel.union (Lifting.liftDeps D')
      (CC.Source.DependencyRel.union (badDeps (C.inst_real I') D')
        (CC.Source.DependencyRel.union (carriedDeps D')
          (rootDeps x (C.inst_root I')))).

  Definition lift (x : CC.Package.t) (I' : C.Inst) : CC.Inst :=
    CC.MkInst (Lifting.liftReal (C.inst_real I')) (liftDeps x I')
      (liftCls (C.inst_deps I')) x.

  (* Every edge into a class, from a package of I', is one this lift can
     read: from an original package and admitting no other name, or from
     a package no clean encoding contains. *)
  Definition ClassEdgeOK (q : C.Package.t) (ws : C.VSet.t) : Prop :=
    match q with
    | (Name.Orig n, Version.Orig _) =>
        forall m, C.VSet.In (Version.Name m) ws -> m = n
    | (Name.Class _, Version.Name _) => False
    | _ => True
    end.

  Definition StructuralHyp (_ : CC.Package.t) (I' : C.Inst) : Prop :=
    (forall k n, C.inst_root I' <> clsPkg k n) /\
    forall q k ws, C.PackageSet.In q (C.inst_real I') ->
      C.DependencyRel.In (q, (Name.Class k, ws)) (C.inst_deps I') ->
      ClassEdgeOK q ws.
End StructuralConflictClass.

Module NatCC := StructuralConflictClass Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on either side of StructuralHyp. *)
Module Examples.
  Module S := NatCC.
  Module CC := S.CC.
  Module R := NatCC.CC.Reduction.
  Module C := R.Reduced.

  Definition o := S.orig.
  Definition kp := S.clsPkg.

  (* Core's resolution conditions as a boolean, by membership alone, as in
     StructuralExamples.v. *)
  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) ||
        match R.Version.compare (snd p) (snd q) with Eq => true | _ => false
        end) Sl) Sl.

  Definition clsOK (Om : CC.ConflictClassRel.t) (Sl : list (nat * nat)) :=
    forallb (fun '((p, k)) => forallb (fun '((q, k')) =>
        negb (Nat.eqb k k' &&
              CC.PackageSet.mem p (CC.PackageSet.ofList Sl) &&
              CC.PackageSet.mem q (CC.PackageSet.ofList Sl)) ||
        (Nat.eqb (fst p) (fst q) && Nat.eqb (snd p) (snd q)))
      (CC.ConflictClassRel.elements Om)) (CC.ConflictClassRel.elements Om).

  Definition ccOK (I : CC.Inst) (Sl : list (nat * nat)) : bool :=
    let SS := CC.PackageSet.ofList Sl in
    forallb (fun p => CC.PackageSet.mem p (CC.inst_real I)) Sl &&
    CC.PackageSet.mem (CC.inst_root I) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (CC.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && CC.VSet.mem (snd q) vs) Sl)
      (CC.Source.DependencyRel.elements (CC.inst_deps I)) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl &&
    clsOK (CC.inst_cls I) Sl.

  Definition sameInst (I J : CC.Inst) : bool :=
    CC.PackageSet.equal (CC.inst_real I) (CC.inst_real J) &&
    CC.Source.DependencyRel.equal (CC.inst_deps I) (CC.inst_deps J) &&
    CC.ConflictClassRel.equal (CC.inst_cls I) (CC.inst_cls J) &&
    (let '(n, v) := CC.inst_root I in let '(m, u) := CC.inst_root J in
     Nat.eqb n m && Nat.eqb v u).

  (* StructuralHyp as a boolean. *)
  Definition edgeOK (q : C.Package.t) (ws : C.VSet.t) : bool :=
    match q with
    | (R.Name.Orig n, R.Version.Orig _) =>
        forallb (fun w => match w with
                          | R.Version.Name m => Nat.eqb m n
                          | R.Version.Orig _ => true
                          end) (C.VSet.elements ws)
    | (R.Name.Class _, R.Version.Name _) => false
    | _ => true
    end.

  Definition hypOK (I' : C.Inst) : bool :=
    match C.inst_root I' with
    | (R.Name.Class _, R.Version.Name _) => false
    | _ => true
    end &&
    forallb (fun '((q, (n, ws))) =>
        negb (C.PackageSet.mem q (C.inst_real I')) ||
        match n with R.Name.Class _ => edgeOK q ws | R.Name.Orig _ => true end)
      (C.DependencyRel.elements (C.inst_deps I')).

  Definition mkCC Rl Dl Oml r : CC.Inst :=
    CC.MkInst (CC.PackageSet.ofList Rl) (CC.Source.DependencyRel.ofList Dl)
      (CC.ConflictClassRel.ofList Oml) r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition vs1 (v : nat) := CC.VSet.singleton v.
  Definition cvs (l : list R.Version.t) := C.VSet.ofList l.

  (* (a) The reduction of Smoke's clsI: (1,10), (1,11), (2,20), all in
     class 0, root (1,10).  The lift gives clsI back.  Its one resolution
     is {(1,10)}; the core's is {(1,10), class 0 at name 1}. *)
  Definition clsI : CC.Inst :=
    mkCC [(1, 10); (1, 11); (2, 20)] [] [((1, 10), 0); ((1, 11), 0);
                                        ((2, 20), 0)] (1, 10).
  Definition ccA := R.reduce clsI.
  Example ccA_lift : sameInst (S.lift (1, 10) ccA) clsI = true.
  Proof. reflexivity. Qed.
  Example ccA_hyp : hypOK ccA = true.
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
    [(o 1 10, (R.Name.Orig 2, cvs [R.Version.Orig 20]))] (o 1 10).
  Example ccB_lift : sameInst (S.lift (1, 10) ccB)
    (mkCC [(1, 10); (2, 20)] [((1, 10), (2, vs1 20))] [] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example ccB_hyp : hypOK ccB = true.
  Proof. reflexivity. Qed.
  Example ccB_core : coreOK ccB [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_source :
    ccOK (S.lift (1, 10) ccB) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.

  (* (c) The motivating case: the root needs class 0 with no version.  The
     core has no resolution.  The edge admits no own name, so the lift
     gives the root an edge to its own name with no version, and has no
     resolution either. *)
  Definition ccC := mkCore [o 1 10; kp 0 1]
    [(o 1 10, (R.Name.Class 0, C.VSet.empty))] (o 1 10).
  Example ccC_lift : sameInst (S.lift (1, 10) ccC)
    (mkCC [(1, 10)] [((1, 10), (1, CC.VSet.empty))] [] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example ccC_hyp : hypOK ccC = true.
  Proof. reflexivity. Qed.
  Example ccC_core_root : coreOK ccC [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example ccC_core_cls : coreOK ccC [o 1 10; kp 0 1] = false.
  Proof. reflexivity. Qed.
  Example ccC_source : ccOK (S.lift (1, 10) ccC) [(1, 10)] = false.
  Proof. reflexivity. Qed.

  (* (c') Another use the reduction never makes: the class package has an
     edge of its own.  The member carries it: (1,10) is in class 0 and
     needs 2 at 20.  Both sides have one resolution. *)
  Definition ccE := mkCore [o 1 10; kp 0 1; o 2 20]
    [(o 1 10, (R.Name.Class 0, cvs [R.Version.Name 1]));
     (kp 0 1, (R.Name.Orig 2, cvs [R.Version.Orig 20]))] (o 1 10).
  Example ccE_lift : sameInst (S.lift (1, 10) ccE)
    (mkCC [(1, 10); (2, 20)] [((1, 10), (2, vs1 20))] [((1, 10), 0)]
       (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example ccE_hyp : hypOK ccE = true.
  Proof. reflexivity. Qed.
  Example ccE_core : coreOK ccE [o 1 10; kp 0 1; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccE_core_no2 : coreOK ccE [o 1 10; kp 0 1] = false.
  Proof. reflexivity. Qed.
  Example ccE_source :
    ccOK (S.lift (1, 10) ccE) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example ccE_source_no2 : ccOK (S.lift (1, 10) ccE) [(1, 10)] = false.
  Proof. reflexivity. Qed.

  (* (h) Outside StructuralHyp, and liftable: the root needs class 0 at
     another name, 2, and that class package needs (2,1).  The core has
     {(1,1), class 0 at name 2, (2,1)}; the instance with (1,1) -> 2 at 1
     and (2,1) in class 0 is sound and complete for it.  This lift reads
     the edge as one that admits no own name and has no resolution. *)
  Definition ccH := mkCore [o 1 1; kp 0 2; o 2 1]
    [(o 1 1, (R.Name.Class 0, cvs [R.Version.Name 2]));
     (kp 0 2, (R.Name.Orig 2, cvs [R.Version.Orig 1]))] (o 1 1).
  Definition ccH_witness :=
    mkCC [(1, 1); (2, 1)] [((1, 1), (2, vs1 1))] [((2, 1), 0)] (1, 1).
  Example ccH_hyp : hypOK ccH = false.
  Proof. reflexivity. Qed.
  Example ccH_core : coreOK ccH [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example ccH_witness_res : ccOK ccH_witness [(1, 1); (2, 1)] = true.
  Proof. reflexivity. Qed.
  Example ccH_witness_enc :
    coreOK ccH (C.PackageSet.elements (R.coreResolution ccH_witness
      (CC.PackageSet.ofList [(1, 1); (2, 1)]))) = true.
  Proof. reflexivity. Qed.
  Example ccH_lift : sameInst (S.lift (1, 1) ccH)
    (mkCC [(1, 1); (2, 1)] [((1, 1), (1, CC.VSet.empty))] [] (1, 1)) = true.
  Proof. reflexivity. Qed.
  Example ccH_source : ccOK (S.lift (1, 1) ccH) [(1, 1); (2, 1)] = false.
  Proof. reflexivity. Qed.

  (* (p2), (p3) Why StructuralHyp cannot be True for a structural lift.
     The root (1,1) needs class 0 at name 2 or name 3; each class package
     needs its member, and each member its class package.  In p2 the
     member (3,1) needs (4,1), which is not real; in p3 it is (2,1) that
     does.  The two agree on every edge from (1,1), the class packages,
     and the root's neighbours' class edges.  p2's one resolution chooses
     (2,1) and p3's chooses (3,1), so a lift correct on both must give
     (1,1) an edge to name 2 on p2 and none on p3: it must find which
     branch is dead.  With a core instance in place of the missing (4,1),
     that is asking whether the core instance has a resolution. *)
  Definition pEdges (dead : nat) :=
    [(o 1 1, (R.Name.Class 0, cvs [R.Version.Name 2; R.Version.Name 3]));
     (o 2 1, (R.Name.Class 0, cvs [R.Version.Name 2]));
     (o 3 1, (R.Name.Class 0, cvs [R.Version.Name 3]));
     (kp 0 2, (R.Name.Orig 2, cvs [R.Version.Orig 1]));
     (kp 0 3, (R.Name.Orig 3, cvs [R.Version.Orig 1]));
     (o dead 1, (R.Name.Orig 4, cvs [R.Version.Orig 1]))].
  Definition p2 := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    (pEdges 3) (o 1 1).
  Definition p3 := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    (pEdges 2) (o 1 1).
  Example p2_hyp : hypOK p2 = false.
  Proof. reflexivity. Qed.
  Example p2_core : coreOK p2 [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example p2_core_3 : coreOK p2 [o 1 1; kp 0 3; o 3 1] = false.
  Proof. reflexivity. Qed.
  Example p3_core : coreOK p3 [o 1 1; kp 0 3; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example p3_core_2 : coreOK p3 [o 1 1; kp 0 2; o 2 1] = false.
  Proof. reflexivity. Qed.
  (* Witnesses for liftability: each has the core's one resolution,
     decoded, and encodes it to a core resolution. *)
  Definition pWitness (live dead : nat) :=
    mkCC [(1, 1); (2, 1); (3, 1)] [((1, 1), (live, vs1 1));
                                   ((dead, 1), (4, vs1 1))]
      [((2, 1), 0); ((3, 1), 0)] (1, 1).
  Example p2_witness_res : ccOK (pWitness 2 3) [(1, 1); (2, 1)] = true.
  Proof. reflexivity. Qed.
  Example p2_witness_enc :
    coreOK p2 (C.PackageSet.elements (R.coreResolution (pWitness 2 3)
      (CC.PackageSet.ofList [(1, 1); (2, 1)]))) = true.
  Proof. reflexivity. Qed.
  Example p3_witness_res : ccOK (pWitness 3 2) [(1, 1); (3, 1)] = true.
  Proof. reflexivity. Qed.
  Example p3_witness_enc :
    coreOK p3 (C.PackageSet.elements (R.coreResolution (pWitness 3 2)
      (CC.PackageSet.ofList [(1, 1); (3, 1)]))) = true.
  Proof. reflexivity. Qed.
End Examples.
