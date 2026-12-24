From Stdlib Require Import MSets List.
From PackageCalculus Require Import Prelude Core PackageFormula
  ConcurrentFeature Crossing.
Import ListNotations.

Module PF := PackageFormula Nat_as_OT Nat_as_OT.
Module CF := ConcurrentFeature Nat_as_OT Nat_as_OT BoolOT Nat_as_OT.
Module K := Crossing
  PF.Reduction.ReducedN_OT PF.Reduction.ReducedV_OT PF.Reduction.Reduced
  PF.AsReduction PF.AsRepresentative
  CF.Reduction.ReducedN_OT Nat_as_OT CF.Reduction.Reduced
  CF.AsReduction CF.AsRepresentative.
Module C := K.C.

Lemma resolution_of_check : forall R D r S,
    C.check (C.versions R) (C.dependees D) (C.rootQuery r) S = None ->
    C.PackageSet.mem r S = true ->
    C.IsResolution (C.MkInst R D r) S.
Proof.
  intros R D r S Hc Hr.
  assert (HD : forall p h, C.PackageSet.In p R ->
      C.DependencyRel.In (p, h) D <-> C.DependeeSet.In h (C.dependees D p))
    by (intros p h _; rewrite C.mem_dependees; reflexivity).
  assert (HQ : forall n vs v,
      C.DependeeSet.In (n, vs) (C.rootQuery r) -> C.VSet.In v vs ->
      C.VSet.In v (C.versions R n) -> C.PackageSet.In (n, v) R)
    by (intros n vs v _ _ Hv; apply C.mem_versions; exact Hv).
  assert (Hstep : forall p n vs v, C.PackageSet.In p R ->
      C.DependeeSet.In (n, vs) (C.dependees D p) -> C.VSet.In v vs ->
      C.VSet.In v (C.versions R n) -> C.PackageSet.In (n, v) R)
    by (intros p n vs v _ _ _ Hv; apply C.mem_versions; exact Hv).
  destruct (C.check_resolution R D _ _ _ S HD HQ Hstep Hc) as [_ [_ H]].
  apply H, C.PackageSet.mem_spec; exact Hr.
Qed.

(* The Package Formula Calculus instance: r = 0, a = 1, b = 2. *)
Definition I_Psi : PF.Inst :=
  PF.MkInst (PF.PackageSet.ofList [(0, 1); (1, 1); (2, 1)])
    (PF.DependencyRel.ofList
       [((0, 1), PF.FConj (PF.FAtom 1 (PF.VSet.ofList [1]))
                   (PF.FAtom 2 (PF.VSet.ofList [1])))])
    (0, 1).

(* The Concurrent Feature Package Calculus instance: rho = 0, q_a = 1,
   q_b = 2, D = 3; alpha = false, beta = true; g(v) = v. *)
Definition I_CF : CF.Inst :=
  CF.MkInst (CF.PackageSet.ofList [(0, 1); (1, 1); (2, 1); (3, 1); (3, 2)])
    (CF.Feature.SupportRel.ofList [((3, 1), false); ((3, 2), true)])
    (CF.Feature.ParameterisedDependencyRel.ofList
       [((1, 1), (3, (CF.VSet.ofList [1], CF.Feature.FSet.ofList [false])));
        ((2, 1), (3, (CF.VSet.ofList [2], CF.Feature.FSet.ofList [true])))])
    CF.Feature.AdditionalDependencyRel.empty
    (fun v => v)
    (0, 1).

Definition crossings : list (PF.Package.t * CF.Package.t) :=
  [((1, 1), (1, 1)); ((2, 1), (2, 1))].

Definition S_Psi : PF.PackageSet.t :=
  PF.PackageSet.ofList [(0, 1); (1, 1); (2, 1)].

Definition S_CF : CF.AsReduction.Resolution :=
  (CF.Feature.FeaturedSet.ofList
     [((0, 1), CF.Feature.FSet.empty); ((1, 1), CF.Feature.FSet.empty);
      ((2, 1), CF.Feature.FSet.empty);
      ((3, 1), CF.Feature.FSet.ofList [false]);
      ((3, 2), CF.Feature.FSet.ofList [true])],
   CF.ParentRel.ofList [((3, 1), (1, 1)); ((3, 2), (2, 1))]).

Definition combined : C.Inst := K.combine I_Psi I_CF crossings.
Definition encoded : C.PackageSet.t := K.encodeBoth I_Psi I_CF S_Psi S_CF.

Definition psiPkg (n v : nat) : C.Package.t :=
  (inl (PF.Reduction.ReducedN.Orig n), inl (PF.Reduction.ReducedV.Orig v)).
Definition cfDependee (n v : nat) : C.Dependee.t :=
  (inr (CF.Reduction.ReducedN.GranularOrig n v), C.VSet.singleton (inr v)).

Example crossing_dependencies :
  C.DependencyRel.equal (K.crossingDeps I_Psi I_CF crossings)
    (C.DependencyRel.ofList
       [(psiPkg 1 1, cfDependee 1 1); (psiPkg 2 1, cfDependee 2 1);
        (psiPkg 0 1, cfDependee 0 1)]) = true.
Proof. vm_compute; reflexivity. Qed.

Example encoded_resolution : C.IsResolution combined encoded.
Proof. apply resolution_of_check; vm_compute; reflexivity. Qed.

Example decode_encoded :
  PF.AsReduction.decode I_Psi (K.S1.restrict encoded) = S_Psi /\
  CF.AsReduction.decode I_CF (K.S2.restrict encoded) = S_CF.
Proof.
  split.
  - apply PF.PackageSet.eq_leibniz, PF.PackageSet.equal_spec.
    vm_compute; reflexivity.
  - unfold CF.AsReduction.decode, S_CF; f_equal;
      first [apply CF.Feature.FeaturedSet.eq_leibniz,
               CF.Feature.FeaturedSet.equal_spec
            | apply CF.ParentRel.eq_leibniz, CF.ParentRel.equal_spec];
      vm_compute; reflexivity.
Qed.

Example root_unsupported : CF.AsReduction.SoundnessHyp I_CF.
Proof.
  intros f H; apply CF.Feature.SupportRel.mem_spec in H.
  destruct f; vm_compute in H; discriminate H.
Qed.

(* By crossing_soundness, the two sides are resolutions and satisfy every
   crossing; by crossing_completeness, their encodings are a resolution of
   the combined instance. *)
Example sides :
  PF.AsReduction.IsResolution I_Psi S_Psi /\
  CF.AsReduction.IsResolution I_CF S_CF /\
  forall p q, List.In (p, q) crossings ->
    PF.AsRepresentative.dom S_Psi p -> CF.AsRepresentative.dom S_CF q.
Proof.
  destruct decode_encoded as [E1 E2]; rewrite <- E1, <- E2.
  exact (K.crossing_soundness _ _ _ _ I root_unsupported encoded_resolution).
Qed.

Example sides_combine : C.IsResolution combined encoded.
Proof.
  destruct sides as [H1 [H2 HK]].
  exact (K.crossing_completeness _ _ _ _ _ I I H1 H2 HK).
Qed.

(* The combined dependencies need not be functional in name: a crossing from
   the root to another version of the other side's root's granular name. *)
Definition I_Psi1 : PF.Inst :=
  PF.MkInst (PF.PackageSet.ofList [(0, 1)]) PF.DependencyRel.empty (0, 1).

Definition I_CF1 : CF.Inst :=
  CF.MkInst (CF.PackageSet.ofList [(0, 1); (0, 2)])
    CF.Feature.SupportRel.empty CF.Feature.ParameterisedDependencyRel.empty
    CF.Feature.AdditionalDependencyRel.empty (fun _ => 0) (0, 1).

Example combined_not_functional :
  ~ C.FunctionalInName
      (C.inst_deps (K.combine I_Psi1 I_CF1 [((0, 1), (0, 2))])).
Proof.
  intro H.
  assert (E := H (psiPkg 0 1) (inr (CF.Reduction.ReducedN.GranularOrig 0 0))
                 (C.VSet.singleton (inr 1)) (C.VSet.singleton (inr 2))
                 ltac:(apply C.DependencyRel.mem_spec; vm_compute; reflexivity)
                 ltac:(apply C.DependencyRel.mem_spec; vm_compute;
                       reflexivity)).
  assert (M : C.VSet.mem (inr 1) (C.VSet.singleton (inr 2)) = false)
    by (vm_compute; reflexivity).
  rewrite <- E in M; vm_compute in M; discriminate M.
Qed.

(* Likewise between two Package Formula Calculus instances. *)
Module KPsi := Crossing
  PF.Reduction.ReducedN_OT PF.Reduction.ReducedV_OT PF.Reduction.Reduced
  PF.AsReduction PF.AsRepresentative
  PF.Reduction.ReducedN_OT PF.Reduction.ReducedV_OT PF.Reduction.Reduced
  PF.AsReduction PF.AsRepresentative.

Definition I_Psi2 : PF.Inst :=
  PF.MkInst (PF.PackageSet.ofList [(0, 1); (0, 2)]) PF.DependencyRel.empty
    (0, 1).

Example combined_not_functional_psi :
  ~ KPsi.C.FunctionalInName
      (KPsi.C.inst_deps (KPsi.combine I_Psi1 I_Psi2 [((0, 1), (0, 2))])).
Proof.
  intro H.
  assert (E := H (inl (PF.Reduction.ReducedN.Orig 0),
                  inl (PF.Reduction.ReducedV.Orig 1))
                 (inr (PF.Reduction.ReducedN.Orig 0))
                 (KPsi.C.VSet.singleton (inr (PF.Reduction.ReducedV.Orig 1)))
                 (KPsi.C.VSet.singleton (inr (PF.Reduction.ReducedV.Orig 2)))
                 ltac:(apply KPsi.C.DependencyRel.mem_spec; vm_compute;
                       reflexivity)
                 ltac:(apply KPsi.C.DependencyRel.mem_spec; vm_compute;
                       reflexivity)).
  assert (M : KPsi.C.VSet.mem (inr (PF.Reduction.ReducedV.Orig 1))
                (KPsi.C.VSet.singleton (inr (PF.Reduction.ReducedV.Orig 2)))
              = false)
    by (vm_compute; reflexivity).
  rewrite <- E in M; vm_compute in M; discriminate M.
Qed.
