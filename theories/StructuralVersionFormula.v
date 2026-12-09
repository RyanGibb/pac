From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core VersionFormula.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Version Formula reduces to Core over the same names and versions, so no
   core package is synthetic, and the carrying lift's W is Version Formula
   itself.  What the reduction never produces is a version set naming a
   version that is not real. *)
Module StructuralVersionFormula (N V : UsualOrderedType).
  Module VF := VersionFormula N V.
  Import VF.Reduction.
  Module C := VF.Source.

  (* The reduction erases nothing but the root, which the core keeps. *)
  Definition CarryInput := unit.
  Definition carryInput (_ : VF.Inst) : CarryInput := tt.

  Definition Sound (J : VF.AsReduction.Inst) (I' : C.Inst) : Prop :=
    forall S, VF.AsReduction.IsResolution J S ->
      C.IsResolution I' (VF.AsReduction.encode J S).
  Definition Complete (J : VF.AsReduction.Inst) (I' : C.Inst) : Prop :=
    forall S, C.IsResolution I' S ->
      VF.AsReduction.IsResolution J (VF.AsReduction.decode J S).

  Definition Liftable (I' : C.Inst) : Prop :=
    exists J, Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : CarryInput -> C.Inst -> VF.Inst.
    Parameter lift_round_trip : forall I, VF.AsLift.RoundTripHyp I ->
        lift (carryInput I) (VF.AsReduction.reduce I) =
        VF.AsLift.normalForm I.

    Parameter StructuralHyp : CarryInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        VF.AsReduction.SoundnessHyp I -> VF.AsReduction.CompletenessHyp I ->
        VF.AsLift.RoundTripHyp I ->
        StructuralHyp (carryInput I) (VF.AsReduction.reduce I).

    Parameter lift_correct : forall c I', Liftable I' ->
        StructuralHyp c I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsCarryingLift.

  (* lift_0, rooted at the core's root. *)
  Definition lift (_ : CarryInput) (I' : C.Inst) : VF.Inst :=
    Lifting.lift (C.inst_root I') I'.

  Lemma mem_liftDeps : forall R D p n phi,
      VF.DependencyRel.In (p, (n, phi)) (Lifting.liftDeps R D) <->
      exists vs, C.DependencyRel.In (p, (n, vs)) D /\
        phi = Lifting.rangesFormula (C.versions R n) vs.
  Proof.
    intros R D p n phi; unfold Lifting.liftDeps;
      rewrite Lifting.SOld.mem_map; split.
    - intros [[q [m vs]] [Hd E]]; cbn beta iota in E.
      injection E as E1 E2 E3; subst q m phi.
      exists vs; split; [exact Hd | reflexivity].
    - intros [vs [Hd ->]]; exists (p, (n, vs)); split;
        [exact Hd | reflexivity].
  Qed.

  (* The lift reads a version set at the real versions, which are the only
     ones a resolution can choose. *)
  Lemma sat_liftEdge : forall R n vs v, C.PackageSet.In (n, v) R ->
      VF.Satisfies v (Lifting.rangesFormula (C.versions R n) vs) <->
      C.VSet.In v vs.
  Proof.
    intros R n vs v Hv.
    assert (Hm : C.VSet.In v (C.versions R n))
      by (apply C.mem_versions; exact Hv).
    split.
    - intro Hs.
      assert (H : C.VSet.In v
                (VF.eval (Lifting.rangesFormula (C.versions R n) vs)
                   (C.versions R n)))
        by (apply VF.mem_eval; split; assumption).
      rewrite Lifting.eval_rangesFormula, C.VSet.inter_spec in H.
      apply H.
    - intro Hin.
      assert (H : C.VSet.In v (C.VSet.inter vs (C.versions R n)))
        by (apply C.VSet.inter_spec; split; assumption).
      rewrite <- Lifting.eval_rangesFormula, VF.mem_eval in H; apply H.
  Qed.

  Theorem lift_sound : forall c I' S,
      VF.IsResolution (lift c I') S -> C.IsResolution I' S.
  Proof.
    intros c [R' D' r'] S [Hsub Hroot Hdep Huniq].
    cbn [lift Lifting.lift VF.inst_real VF.inst_deps VF.inst_root
         C.inst_real C.inst_deps C.inst_root] in Hsub, Hroot, Hdep.
    constructor; cbn [C.inst_real C.inst_deps C.inst_root].
    - exact Hsub.
    - exact Hroot.
    - intros p Hp n vs Hd.
      destruct (Hdep p Hp n (Lifting.rangesFormula (C.versions R' n) vs))
        as [v [Hv HvS]].
      + apply mem_liftDeps; exists vs; split; [exact Hd | reflexivity].
      + exists v; split; [| exact HvS].
        exact (proj1 (sat_liftEdge R' n vs v (Hsub _ HvS)) Hv).
    - exact Huniq.
  Qed.

  Theorem lift_complete : forall c I' S,
      C.IsResolution I' S -> VF.IsResolution (lift c I') S.
  Proof.
    intros c [R' D' r'] S [Hsub Hroot Hdep Huniq].
    cbn [C.inst_real C.inst_deps C.inst_root] in Hsub, Hroot, Hdep.
    constructor;
      cbn [lift Lifting.lift VF.inst_real VF.inst_deps VF.inst_root
           C.inst_real C.inst_deps C.inst_root].
    - exact Hsub.
    - exact Hroot.
    - intros p Hp n phi Hin.
      apply mem_liftDeps in Hin; destruct Hin as [vs [Hd ->]].
      destruct (Hdep p Hp n vs Hd) as [v [Hv HvS]].
      exists v; split; [| exact HvS].
      exact (proj2 (sat_liftEdge R' n vs v (Hsub _ HvS)) Hv).
    - exact Huniq.
  Qed.

  (* The reduction keeps the root as it is. *)
  Theorem lift_round_trip : forall I,
      lift (carryInput I) (reduce I) = Lifting.normalForm I.
  Proof. exact Lifting.version_formula_lift_round_trip. Qed.

  (* decode and encode ignore the instance. *)
  Theorem lift_decode_agrees : forall I S,
      VF.AsReduction.decode (lift (carryInput I) (reduce I)) S =
      VF.AsReduction.decode I S.
  Proof. reflexivity. Qed.

  Theorem lift_encode_agrees : forall I S,
      VF.AsReduction.encode (lift (carryInput I) (reduce I)) S =
      VF.AsReduction.encode I S.
  Proof. reflexivity. Qed.

  Module AsCarryingLift <: IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip I (_ : VF.AsLift.RoundTripHyp I) :
        lift (carryInput I) (VF.AsReduction.reduce I) =
        VF.AsLift.normalForm I := lift_round_trip I.

    Definition StructuralHyp (_ : CarryInput) (_ : C.Inst) : Prop := True.
    Definition structural_hyp_reduce I (_ : VF.AsReduction.SoundnessHyp I)
        (_ : VF.AsReduction.CompletenessHyp I)
        (_ : VF.AsLift.RoundTripHyp I) :
        StructuralHyp (carryInput I) (VF.AsReduction.reduce I) := Logic.I.

    Theorem lift_correct : forall c I', Liftable I' -> StructuralHyp c I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
    Proof.
      intros c I' _ _; split;
        [exact (lift_sound c I') | exact (lift_complete c I')].
    Qed.
  End AsCarryingLift.
End StructuralVersionFormula.

Module NatVF := StructuralVersionFormula Nat_as_OT Nat_as_OT.

(* The lift on the reduction's output and on core instances it never
   produces. *)
Module Examples.
  Module S := NatVF.
  Module VF := S.VF.
  Module C := VF.Source.
  Module L := VF.Reduction.Lifting.

  (* Resolution conditions as booleans, by membership alone, as in
     CarryConflictClassExamples.v. *)
  Definition coreOK (I' : C.Inst) (Sl : list (nat * nat)) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  Definition vfOK (I : VF.Inst) (Sl : list (nat * nat)) : bool :=
    let SS := VF.PackageSet.ofList Sl in
    forallb (fun p => VF.PackageSet.mem p (VF.inst_real I)) Sl &&
    VF.PackageSet.mem (VF.inst_root I) SS &&
    forallb (fun '((p, (n, phi))) =>
        negb (VF.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && VF.satisfiesb (snd q) phi) Sl)
      (VF.DependencyRel.elements (VF.inst_deps I)) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  Definition sameInst (I J : VF.Inst) : bool :=
    VF.PackageSet.equal (VF.inst_real I) (VF.inst_real J) &&
    VF.DependencyRel.equal (VF.inst_deps I) (VF.inst_deps J) &&
    (let '(n, v) := VF.inst_root I in let '(m, u) := VF.inst_root J in
     Nat.eqb n m && Nat.eqb v u).

  Definition mkVF Rl Dl r : VF.Inst :=
    VF.MkInst (VF.PackageSet.ofList Rl) (VF.DependencyRel.ofList Dl) r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition vs (l : list nat) := C.VSet.ofList l.
  Definition veq (v : nat) := VF.FCmp OpEq v.

  (* (a) The reduction of a small instance: (1,10) needs 2 at any version
     but 21, of 20, 21 and 22.  The core edge is 2 at {20, 22}; the lift
     is the normal form, 2 at =20 or =22.  Both sides choose (2,20) or
     (2,22), never (2,21). *)
  Definition vfI := mkVF [(1, 10); (2, 20); (2, 21); (2, 22)]
    [((1, 10), (2, VF.FCmp OpNe 21))] (1, 10).
  Definition vfA := VF.Reduction.reduce vfI.
  Example vfA_core_edge : C.DependencyRel.equal (C.inst_deps vfA)
    (C.DependencyRel.ofList [((1, 10), (2, vs [20; 22]))]) = true.
  Proof. reflexivity. Qed.
  Example vfA_lift : sameInst (S.lift tt vfA) (L.normalForm vfI) = true.
  Proof. reflexivity. Qed.
  Example vfA_lift_edge : sameInst (S.lift tt vfA)
    (mkVF [(1, 10); (2, 20); (2, 21); (2, 22)]
       [((1, 10), (2, VF.FDisj (veq 20) (veq 22)))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfA_source : vfOK vfI [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfA_source_22 : vfOK vfI [(1, 10); (2, 22)] = true.
  Proof. reflexivity. Qed.
  Example vfA_source_excl : vfOK vfI [(1, 10); (2, 21)] = false.
  Proof. reflexivity. Qed.
  Example vfA_source_root : vfOK vfI [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfA_core : coreOK vfA [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfA_core_22 : coreOK vfA [(1, 10); (2, 22)] = true.
  Proof. reflexivity. Qed.
  Example vfA_core_excl : coreOK vfA [(1, 10); (2, 21)] = false.
  Proof. reflexivity. Qed.
  Example vfA_lift_excl : vfOK (S.lift tt vfA) [(1, 10); (2, 21)] = false.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name, as every core instance: (1,10) needs 2 at 20.
     The lift is (1,10) needs 2 at =20; both sides have {(1,10), (2,20)}
     and not {(1,10)}. *)
  Definition vfB := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20]))] (1, 10).
  Example vfB_lift : sameInst (S.lift tt vfB)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfB_core : coreOK vfB [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_core_root : coreOK vfB [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfB_source : vfOK (S.lift tt vfB) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_source_root : vfOK (S.lift tt vfB) [(1, 10)] = false.
  Proof. reflexivity. Qed.

  (* (c) A version set the reduction never makes, as it names 21, which is
     not real.  The lift reads it at the real versions: =20.  Both sides
     have {(1,10), (2,20)}. *)
  Definition vfC := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20; 21]))] (1, 10).
  Example vfC_lift : sameInst (S.lift tt vfC)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfC_core : coreOK vfC [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfC_source : vfOK (S.lift tt vfC) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.

  (* (c') Only the unreal version: the lift's edge is FBot, and neither
     side has a resolution. *)
  Definition vfC' := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [21]))] (1, 10).
  Example vfC'_lift : sameInst (S.lift tt vfC')
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, VF.FBot))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfC'_core : coreOK vfC' [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_core_2 : coreOK vfC' [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source : vfOK (S.lift tt vfC') [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source_2 :
    vfOK (S.lift tt vfC') [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.
  (* (r) A core root the input instance did not have: the lift is rooted
     at it, and both sides have {(2,20)}. *)
  Definition vfR := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20]))] (2, 20).
  Example vfR_lift : sameInst (S.lift tt vfR)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (2, 20)) = true.
  Proof. reflexivity. Qed.
  Example vfR_core : coreOK vfR [(2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfR_source : vfOK (S.lift tt vfR) [(2, 20)] = true.
  Proof. reflexivity. Qed.
End Examples.

