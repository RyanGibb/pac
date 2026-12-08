From Stdlib Require Import Orders OrdersEx List.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula
  VariableFormula.
Import ListNotations.

Module BoolFinite <: FiniteUsualOrderedType.
  Include UOTFromCompare BoolComp.
  Definition enum : list t := (false :: true :: nil).
  Lemma enum_complete : forall x : t, List.In x enum.
  Proof. intros [|]; simpl; auto. Qed.
End BoolFinite.

Module NatVF := VariableFormula Nat_as_OT Nat_as_OT BoolFinite Nat_as_OT.

(* Two instances with one normal form and different reductions: no codec
   that reads only the normal form can be the reduction's on both. *)
Module NoCodec.
  Import NatVF.Reduction.
  Module C := NatVF.Reduction.Reduced.
  Module FC := NatVF.FormulaCalculus.
  Module AR := NatVF.AsReduction.
  Module AL := NatVF.AsLift.

  Definition dom (_ : bool) : NatVF.YSet.t := NatVF.YSet.ofList [1; 2].
  Definition p0 : NatVF.Package.t := (0, 0).

  Definition inst (psi : NatVF.Formula) : AR.Inst :=
    (NatVF.MkInst (NatVF.PackageSet.singleton p0)
       (NatVF.DependencyRel.singleton (p0, psi)) dom p0, 0).

  (* x <= 2, and x = 1 or x = 2, where x ranges over {1, 2}. *)
  Definition I1 := inst (NatVF.FVarCmp false OpLe 2).
  Definition I2 := inst (NatVF.FDisj (NatVF.FVarCmp false OpEq 1)
                           (NatVF.FVarCmp false OpEq 2)).

  Definition S0 : AR.Resolution := (NatVF.PackageSet.singleton p0, fun _ => 1).

  Lemma deps_same :
      NatVF.inst_deps (Lifting.normalForm (fst I1)) =
      NatVF.inst_deps (Lifting.normalForm (fst I2)).
  Proof.
    apply NatVF.DependencyRel.ext, NatVF.DependencyRel.equal_spec.
    vm_compute; reflexivity.
  Qed.

  Lemma normalForm_same : AL.normalForm I1 = AL.normalForm I2.
  Proof.
    assert (E : forall J, Lifting.normalForm J =
              NatVF.MkInst (NatVF.inst_real J)
                (NatVF.inst_deps (Lifting.normalForm J))
                (NatVF.inst_dom J) (NatVF.inst_root J)) by reflexivity.
    unfold AL.normalForm; rewrite (E (fst I1)), (E (fst I2)), deps_same.
    reflexivity.
  Qed.

  Definition dj : Name.t :=
    Name.Disjunct
      [FC.FAtom (inr false) (cmpVersionSet dom false OpEq 1);
       FC.FAtom (inr false) (cmpVersionSet dom false OpEq 2)].

  Example reduce_I2_disjunct :
    C.DependencyRel.mem (embedPkg p0, (dj, FC.Reduction.idxSet 2))
      (C.inst_deps (AR.reduce I2)) = true.
  Proof. vm_compute; reflexivity. Qed.

  Definition notDisjunct (q : C.Package.t) : bool :=
    match fst q with Name.Disjunct _ => false | _ => true end.

  Example reduce_I1_no_disjunct :
    C.PackageSet.for_all notDisjunct (C.inst_real (AR.reduce I1)) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* F stands for any codec that reads the normal form only, such as
     encodeW (embedW (normalForm I)) of an embedded resolution. *)
  Theorem no_codec : forall F : AR.Inst -> AR.Resolution -> C.PackageSet.t,
      C.IsResolution (AR.reduce I1) (F (AL.normalForm I1) S0) ->
      C.IsResolution (AR.reduce I2) (F (AL.normalForm I2) S0) -> False.
  Proof.
    intros F H1 H2; rewrite <- normalForm_same in H2.
    destruct H1 as [Hsub _ _ _]; destruct H2 as [_ Hroot Hclo _].
    destruct (Hclo _ Hroot dj (FC.Reduction.idxSet 2)) as [v [_ Hv]].
    { apply C.DependencyRel.mem_spec; exact reduce_I2_disjunct. }
    apply Hsub in Hv.
    assert (H := reduce_I1_no_disjunct).
    apply C.PackageSet.for_all_spec in H;
      [| intros a b E; hnf in E; subst; reflexivity].
    assert (E := H _ Hv); cbn in E; discriminate E.
  Qed.

  Lemma S0_res : forall I, I = I1 \/ I = I2 -> AR.IsResolution I S0.
  Proof.
    intros I HI; unfold AR.IsResolution, S0.
    destruct HI as [-> | ->]; unfold I1, I2, inst; cbn [fst snd];
      constructor;
      cbn [NatVF.inst_real NatVF.inst_deps NatVF.inst_dom NatVF.inst_root].
    1, 6: intros q Hq; exact Hq.
    1, 5: apply NatVF.PackageSet.singleton_spec; reflexivity.
    1, 4: intros p _ psi Hd; apply NatVF.DependencyRel.singleton_spec in Hd;
          injection Hd as -> ->; vm_compute; auto.
    1, 3: intros n v v' Hv Hv';
          apply NatVF.PackageSet.singleton_spec in Hv, Hv'; congruence.
    all: intro x; apply NatVF.YSet.mem_spec; vm_compute; reflexivity.
  Qed.

  (* The codec lemma in its strong form: at the normal form, encode is the
     reduction's encode at I. *)
  Corollary no_encode_codec :
      forall F : AR.Inst -> AR.Resolution -> C.PackageSet.t,
      F (AL.normalForm I1) S0 = AR.encode I1 S0 ->
      F (AL.normalForm I2) S0 = AR.encode I2 S0 -> False.
  Proof.
    intros F E1 E2; apply (no_codec F).
    - rewrite E1; exact (AR.completeness I1 S0 Logic.I
                           (S0_res I1 (or_introl eq_refl))).
    - rewrite E2; exact (AR.completeness I2 S0 Logic.I
                           (S0_res I2 (or_intror eq_refl))).
  Qed.
End NoCodec.
