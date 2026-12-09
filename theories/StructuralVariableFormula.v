From Stdlib Require Import Orders OrdersEx List.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula
  VariableFormula.
From PackageCalculus Require Signatures StructuralLift.
Import ListNotations.

Module BoolFinite <: FiniteUsualOrderedType.
  Include UOTFromCompare BoolComp.
  Definition enum : list t := (false :: true :: nil).
  Lemma enum_complete : forall x : t, List.In x enum.
  Proof. intros [|]; simpl; auto. Qed.
End BoolFinite.

Module NatVF := VariableFormula Nat_as_OT Nat_as_OT BoolFinite Nat_as_OT.

Module Examples.
  Import NatVF.Reduction.
  Module C := NatVF.Reduction.Reduced.
  Module FC := NatVF.FormulaCalculus.

  Definition dom (_ : bool) : NatVF.YSet.t := NatVF.YSet.ofList [1; 2].
  Definition p0 : NatVF.Package.t := (0, 0).

  (* (0,0) needs x <= 2, where x ranges over {1, 2}. *)
  Definition I0 : NatVF.AsReduction.Inst :=
    (NatVF.MkInst (NatVF.PackageSet.singleton p0)
       (NatVF.DependencyRel.singleton (p0, NatVF.FVarCmp false OpLe 2))
       dom p0, 0).

  Definition S0 : NatVF.AsReduction.Resolution :=
    (NatVF.PackageSet.singleton p0, fun _ => 1).

  Definition N0 := NatVF.AsLift.normalForm I0.

  (* The normal form reads x <= 2 as x = 1 or x = 2. *)
  Example N0_deps :
    NatVF.DependencyRel.equal (NatVF.inst_deps (fst N0))
      (NatVF.DependencyRel.singleton
         (p0, NatVF.FDisj (NatVF.FVarCmp false OpEq 1)
                (NatVF.FVarCmp false OpEq 2))) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* So its encoding picks a disjunct that reduce I0 does not have. *)
  Definition w : C.Package.t :=
    (Name.Disjunct
       [FC.FAtom (inr false) (cmpVersionSet dom false OpEq 1);
        FC.FAtom (inr false) (cmpVersionSet dom false OpEq 2)],
     Version.Idx 0).

  Example enc_N0_w :
    C.PackageSet.mem w (NatVF.AsReduction.encode N0 S0) = true.
  Proof. vm_compute; reflexivity. Qed.

  Example reduce_I0_no_w :
    C.PackageSet.mem w (C.inst_real (NatVF.AsReduction.reduce I0)) = false.
  Proof. vm_compute; reflexivity. Qed.

  Example enc_I0_in_reduce :
    C.PackageSet.subset (NatVF.AsReduction.encode I0 S0)
      (C.inst_real (NatVF.AsReduction.reduce I0)) = true.
  Proof. vm_compute; reflexivity. Qed.

  Example enc_N0_not_in_reduce :
    C.PackageSet.subset (NatVF.AsReduction.encode N0 S0)
      (C.inst_real (NatVF.AsReduction.reduce I0)) = false.
  Proof. vm_compute; reflexivity. Qed.
End Examples.

Module NoStructuralLift.
  Import Examples.
  Module AR := NatVF.AsReduction.
  Module AL := NatVF.AsLift.

  Lemma I0_soundness_hyp : AR.SoundnessHyp I0.
  Proof.
    intro x; exists 1; apply NatVF.YSet.mem_spec; vm_compute; reflexivity.
  Qed.

  Lemma src_res : AR.IsResolution I0 S0.
  Proof.
    unfold AR.IsResolution, I0, S0; cbn [fst snd]; constructor;
      cbn [NatVF.inst_real NatVF.inst_deps NatVF.inst_dom NatVF.inst_root].
    - intros q Hq; exact Hq.
    - apply NatVF.PackageSet.singleton_spec; reflexivity.
    - intros p _ psi Hd; apply NatVF.DependencyRel.singleton_spec in Hd.
      injection Hd as -> ->; reflexivity.
    - intros n v v' Hv Hv'.
      apply NatVF.PackageSet.singleton_spec in Hv, Hv'; congruence.
    - intro x; apply NatVF.YSet.mem_spec; vm_compute; reflexivity.
  Qed.

  Lemma N0_not_sound :
    ~ C.IsResolution (AR.reduce I0) (AR.encode (AL.normalForm I0) S0).
  Proof.
    intros [Hsub _ _ _].
    apply C.PackageSet.subset_spec in Hsub.
    change (AL.normalForm I0) with N0 in Hsub.
    rewrite enc_N0_not_in_reduce in Hsub; discriminate Hsub.
  Qed.

  Definition Sound (J : AR.Inst) (I' : C.Inst) : Prop :=
    forall S, AR.IsResolution J S -> C.IsResolution I' (AR.encode J S).
  Definition Complete (J : AR.Inst) (I' : C.Inst) : Prop :=
    forall S, C.IsResolution I' S -> AR.IsResolution J (AR.decode J S).
  Definition Liftable (x : AL.LiftInput) (I' : C.Inst) : Prop :=
    exists J, AL.liftInput J = x /\ Sound J I' /\ Complete J I'.

  (* The fields of IsStructuralLift as premises, so that Print Assumptions
     can audit it.  Round-Trip fixes the lift of reduce I0 to the normal
     form, which encodes S0 outside reduce I0; I0 itself makes the pair
     liftable. *)
  Theorem no_lift_fields :
    forall (lift : AL.LiftInput -> C.Inst -> AR.Inst)
      (StructuralHyp : AL.LiftInput -> C.Inst -> Prop),
    (forall I, AL.RoundTripHyp I ->
       lift (AL.liftInput I) (AR.reduce I) = AL.normalForm I) ->
    (forall I, AR.SoundnessHyp I -> AR.CompletenessHyp I ->
       AL.RoundTripHyp I -> StructuralHyp (AL.liftInput I) (AR.reduce I)) ->
    (forall x I', Liftable x I' -> StructuralHyp x I' ->
       Sound (lift x I') I' /\ Complete (lift x I') I') ->
    False.
  Proof.
    intros lift StructuralHyp Hrt Hsh Hcor.
    assert (Hl : Liftable (AL.liftInput I0) (AR.reduce I0)).
    { exists I0; split; [reflexivity |]; split.
      - intros S H; exact (AR.completeness I0 S Logic.I H).
      - intros S H; exact (AR.soundness I0 S I0_soundness_hyp H). }
    destruct (Hcor _ _ Hl
                (Hsh I0 I0_soundness_hyp Logic.I I0_soundness_hyp))
      as [Hs _].
    unfold Sound in Hs; rewrite (Hrt I0 I0_soundness_hyp) in Hs.
    exact (N0_not_sound
             (Hs S0 (proj2 (AL.lift_resolutions I0 S0 Logic.I) src_res))).
  Qed.

  Module NoLift (M : StructuralLift.IsStructuralLift C.AsCalculus
                       NatVF.AsReduction NatVF.AsLift).
    Theorem no_lift : False.
    Proof.
      exact (no_lift_fields M.lift M.StructuralHyp M.lift_round_trip
               M.structural_hyp_reduce M.lift_correct).
    Qed.
  End NoLift.

  Lemma decode_agrees : forall I S,
      AR.decode (AL.normalForm I) S = AR.decode I S.
  Proof. reflexivity. Qed.

  Lemma encode_disagrees :
      AR.encode (AL.normalForm I0) S0 <> AR.encode I0 S0.
  Proof.
    intro E; change (AL.normalForm I0) with N0 in E.
    assert (H := enc_N0_not_in_reduce); rewrite E, enc_I0_in_reduce in H.
    discriminate H.
  Qed.
End NoStructuralLift.
