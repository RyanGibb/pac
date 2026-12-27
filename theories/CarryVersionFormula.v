From Stdlib Require Import Orders OrdersEx List Sorted.
From PackageCalculus Require Import Prelude Core VersionFormula.
From PackageCalculus Require Signatures.
Import ListNotations.

(* The reduction keeps the names and versions, so no core package is
   synthetic and W is Version Formula itself.  What the reduction never
   produces is a version set naming a version that is not real. *)
Module CarryVersionFormula (N V : UsualOrderedType).
  Module VF := VersionFormula N V.
  Module C := VF.Source.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus VF.AsReduction.
    Module W := VF.AsReduction.

    Definition CarryInput := unit.
    Definition carryInput (_ : VF.Inst) : CarryInput := tt.

    Definition embedW (I : VF.Inst) : W.Inst := I.
    Definition encodeW := VF.AsReduction.encode.
    Definition decodeW := VF.AsReduction.decode.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus VF.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import VF.Reduction Codec.

    Definition RoundTripHyp (_ : VF.AsReduction.Inst) := True.
    Definition ResolutionsHyp (_ : VF.AsReduction.Inst)
        (_ : VF.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      Lifting.version_formula_lift_resolutions I S.
    Definition lift_idempotent := Lifting.version_formula_lift_idempotent.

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

    (* The lift reads a version set at the real versions, which are the
       only ones a resolution can choose. *)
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

    Theorem lift_sound : forall z I', K.Sound (lift z I') I'.
    Proof.
      intros z [R' D' r'] S [Hsub Hroot Hdep Huniq].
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

    Theorem lift_complete : forall z I', K.Complete (lift z I') I'.
    Proof.
      intros z [R' D' r'] S [Hsub Hroot Hdep Huniq].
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

    Theorem lift_correct : forall z I',
        K.Sound (lift z I') I' /\ K.Complete (lift z I') I'.
    Proof.
      intros z I'; split; [apply lift_sound | apply lift_complete].
    Qed.

    (* The reduction keeps the root as it is. *)
    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (VF.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros I _; exact (Lifting.version_formula_lift_round_trip I).
    Qed.
  End Lift.
End CarryVersionFormula.

Module NatCarry := CarryVersionFormula Nat_as_OT Nat_as_OT.

(* The reduction's own instances, and the resolutions on both sides, are
   checked in test/theories/CarryVersionFormulaExamples.v. *)
Module Examples.
  Import NatCarry VF.Reduction.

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

  (* (c) A version set naming 21, which is not real: the lift reads it at
     the real versions, as =20. *)
  Definition vfC := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20; 21]))] (1, 10).
  Example vfC_lift : sameInst (Lift.lift tt vfC)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.

  (* (r) The root is read off the core: (2,20), which (1,10) depends on. *)
  Definition vfR := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20]))] (2, 20).
  Example vfR_lift : sameInst (Lift.lift tt vfR)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (2, 20)) = true.
  Proof. reflexivity. Qed.
End Examples.
