From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core VersionFormula.
From PackageCalculus Require Signatures StructuralLift.
Import ListNotations.

(* Version Formula reduces to Core over the same names and versions, so no
   core package is synthetic: every one is carried as itself.  What the
   reduction never produces is a version set naming a version that is not
   real, and a core root other than the given one. *)
Module StructuralVersionFormula (N V : UsualOrderedType).
  Module VF := VersionFormula N V.
  Import VF.Reduction.
  Module C := VF.Source.
  Module PEqb := UOTEqb VF.Package.

  (* The given root must bring the core root when it is another package:
     an edge to it at its own version. *)
  Definition rootDeps (x r' : VF.Package.t) : VF.DependencyRel.t :=
    if PEqb.eqb x r' then VF.DependencyRel.empty
    else VF.DependencyRel.singleton (x, (fst r', VF.FCmp OpEq (snd r'))).

  Definition lift (x : VF.Package.t) (I' : C.Inst) : VF.Inst :=
    VF.MkInst (C.inst_real I')
      (VF.DependencyRel.union
         (Lifting.liftDeps (C.inst_real I') (C.inst_deps I'))
         (rootDeps x (C.inst_root I'))) x.

  Definition StructuralHyp (_ : VF.Package.t) (_ : C.Inst) : Prop := True.

  Lemma mem_rootDeps : forall x rn rv e,
      VF.DependencyRel.In e (rootDeps x (rn, rv)) <->
      x <> (rn, rv) /\ e = (x, (rn, VF.FCmp OpEq rv)).
  Proof.
    intros x rn rv e; unfold rootDeps; cbn [fst snd].
    destruct (PEqb.eqb x (rn, rv)) eqn:E.
    - apply PEqb.eqb_true_iff in E; split;
        [intro H; destruct (Lifting.SOdd.empty_in _ H)
        | intros [H _]; contradiction].
    - apply PEqb.eqb_false_iff in E; rewrite Lifting.SOdd.singleton_in.
      tauto.
  Qed.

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

  Theorem lift_sound : forall x I' S,
      VF.IsResolution (lift x I') S -> C.IsResolution I' S.
  Proof.
    intros x [R' D' [rn rv]] S HS; unfold lift in HS.
    destruct HS as [Hsub Hroot Hdep Huniq].
    cbn [VF.inst_real VF.inst_deps VF.inst_root C.inst_real C.inst_deps
         C.inst_root] in Hsub, Hroot, Hdep.
    constructor; cbn [C.inst_real C.inst_deps C.inst_root].
    - exact Hsub.
    - destruct (VF.Package.eq_dec x (rn, rv)) as [<- | Hne];
        [exact Hroot |].
      destruct (Hdep x Hroot rn (VF.FCmp OpEq rv)) as [v [Hv HvS]].
      + apply VF.DependencyRel.union_spec; right.
        apply mem_rootDeps; split; [exact Hne | reflexivity].
      + cbn [VF.Satisfies] in Hv; apply Lifting.cmpOpEval_eq in Hv.
        subst v; exact HvS.
    - intros p Hp n vs Hd.
      destruct (Hdep p Hp n (Lifting.rangesFormula (C.versions R' n) vs))
        as [v [Hv HvS]].
      + apply VF.DependencyRel.union_spec; left.
        apply mem_liftDeps; exists vs; split; [exact Hd | reflexivity].
      + exists v; split; [| exact HvS].
        exact (proj1 (sat_liftEdge R' n vs v (Hsub _ HvS)) Hv).
    - exact Huniq.
  Qed.

  (* Completeness needs only that every core resolution contains the given
     root, which is what Liftable gives. *)
  Theorem lift_complete : forall x I',
      (forall S', C.IsResolution I' S' -> C.PackageSet.In x S') ->
      forall S, C.IsResolution I' S -> VF.IsResolution (lift x I') S.
  Proof.
    intros x I' Hx S HS; assert (HxS := Hx S HS); clear Hx.
    destruct I' as [R' D' [rn rv]]; destruct HS as [Hsub Hroot Hdep Huniq].
    cbn [C.inst_real C.inst_deps C.inst_root] in Hsub, Hroot, Hdep.
    unfold lift; constructor;
      cbn [VF.inst_real VF.inst_deps VF.inst_root C.inst_real C.inst_deps
           C.inst_root].
    - exact Hsub.
    - exact HxS.
    - intros p Hp n phi Hin; apply VF.DependencyRel.union_spec in Hin.
      destruct Hin as [Hin | Hin].
      + apply mem_liftDeps in Hin; destruct Hin as [vs [Hd ->]].
        destruct (Hdep p Hp n vs Hd) as [v [Hv HvS]].
        exists v; split; [| exact HvS].
        exact (proj2 (sat_liftEdge R' n vs v (Hsub _ HvS)) Hv).
      + apply mem_rootDeps in Hin; destruct Hin as [_ E].
        injection E as E1 E2 E3; subst p n phi.
        exists rv; split; [| exact Hroot].
        cbn [VF.Satisfies]; apply Lifting.cmpOpEval_eq; reflexivity.
    - exact Huniq.
  Qed.

  (* Given the core root, this is lift_0. *)
  Theorem lift_at_core_root : forall I',
      lift (C.inst_root I') I' = Lifting.lift (C.inst_root I') I'.
  Proof.
    intro I'; unfold lift, Lifting.lift, rootDeps;
      rewrite PEqb.eqb_refl; f_equal.
    apply VF.DependencyRel.ext; intro e.
    rewrite VF.DependencyRel.union_spec; split;
      [intros [H | H]; [exact H | destruct (Lifting.SOdd.empty_in _ H)]
      | intro H; left; exact H].
  Qed.

  Theorem lift_round_trip : forall I,
      lift (VF.inst_root I) (reduce I) = Lifting.normalForm I.
  Proof.
    intro I; rewrite <- Lifting.version_formula_lift_round_trip.
    exact (lift_at_core_root (reduce I)).
  Qed.

  (* Liftable says exactly that every core resolution contains the given
     root. *)
  Theorem liftable_iff : forall x I',
      (exists J, VF.inst_root J = x /\
         (forall S, VF.IsResolution J S -> C.IsResolution I' S) /\
         (forall S, C.IsResolution I' S -> VF.IsResolution J S)) <->
      (forall S, C.IsResolution I' S -> C.PackageSet.In x S).
  Proof.
    intros x I'; split.
    - intros [J [<- [_ Hc]]] S HS; exact (VF.res_root_mem _ _ (Hc S HS)).
    - intro Hx; exists (lift x I'); split; [reflexivity |].
      split; [exact (lift_sound x I') | exact (lift_complete x I' Hx)].
  Qed.

  (* decode and encode ignore the instance. *)
  Theorem lift_decode_agrees : forall I S,
      VF.AsReduction.decode (lift (VF.inst_root I) (reduce I)) S =
      VF.AsReduction.decode I S.
  Proof. reflexivity. Qed.

  Theorem lift_encode_agrees : forall I S,
      VF.AsReduction.encode (lift (VF.inst_root I) (reduce I)) S =
      VF.AsReduction.encode I S.
  Proof. reflexivity. Qed.

  Module AsStructuralLift <: StructuralLift.IsStructuralLift
      C.AsCalculus VF.AsReduction VF.AsLift.
    Definition lift := lift.
    Definition lift_round_trip I (_ : VF.AsLift.RoundTripHyp I) :
        lift (VF.AsLift.liftInput I) (VF.AsReduction.reduce I) =
        VF.AsLift.normalForm I := lift_round_trip I.

    Definition Sound (J : VF.AsReduction.Inst) (I' : C.AsCalculus.Inst) :
        Prop :=
      forall S, VF.AsReduction.IsResolution J S ->
        C.AsCalculus.IsResolution I' (VF.AsReduction.encode J S).
    Definition Complete (J : VF.AsReduction.Inst) (I' : C.AsCalculus.Inst) :
        Prop :=
      forall S, C.AsCalculus.IsResolution I' S ->
        VF.AsReduction.IsResolution J (VF.AsReduction.decode J S).
    Definition Liftable (x : VF.AsLift.LiftInput) (I' : C.AsCalculus.Inst) :
        Prop :=
      exists J, VF.AsLift.liftInput J = x /\ Sound J I' /\ Complete J I'.

    Definition StructuralHyp := StructuralHyp.
    Definition structural_hyp_reduce I (_ : VF.AsReduction.SoundnessHyp I)
        (_ : VF.AsReduction.CompletenessHyp I)
        (_ : VF.AsLift.RoundTripHyp I) : StructuralHyp
          (VF.AsLift.liftInput I) (VF.AsReduction.reduce I) := Logic.I.

    Theorem lift_correct : forall x I', Liftable x I' -> StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof.
      intros x I' [J [HJr [_ HJc]]] _; split.
      - exact (lift_sound x I').
      - intros S HS; apply (lift_complete x I'); [| exact HS].
        intros S' HS'; subst x; exact (VF.res_root_mem _ _ (HJc S' HS')).
    Qed.
  End AsStructuralLift.
End StructuralVersionFormula.

Module NatVF := StructuralVersionFormula Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and with a given root that is not the core root. *)
Module Examples.
  Module S := NatVF.
  Module VF := S.VF.
  Module C := VF.Source.
  Module L := VF.Reduction.Lifting.

  (* Resolution conditions as booleans, by membership alone, as in
     StructuralExamples.v. *)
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
  Example vfA_lift : sameInst (S.lift (1, 10) vfA) (L.normalForm vfI) = true.
  Proof. reflexivity. Qed.
  Example vfA_lift_edge : sameInst (S.lift (1, 10) vfA)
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
  Example vfA_lift_excl : vfOK (S.lift (1, 10) vfA) [(1, 10); (2, 21)] = false.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name, as every core instance: (1,10) needs 2 at 20.
     The lift is (1,10) needs 2 at =20; both sides have {(1,10), (2,20)}
     and not {(1,10)}. *)
  Definition vfB := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20]))] (1, 10).
  Example vfB_lift : sameInst (S.lift (1, 10) vfB)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfB_core : coreOK vfB [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_core_root : coreOK vfB [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfB_source : vfOK (S.lift (1, 10) vfB) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_source_root : vfOK (S.lift (1, 10) vfB) [(1, 10)] = false.
  Proof. reflexivity. Qed.

  (* (c) A version set the reduction never makes, as it names 21, which is
     not real.  The lift reads it at the real versions: =20.  Both sides
     have {(1,10), (2,20)}. *)
  Definition vfC := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20; 21]))] (1, 10).
  Example vfC_lift : sameInst (S.lift (1, 10) vfC)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfC_core : coreOK vfC [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfC_source : vfOK (S.lift (1, 10) vfC) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.

  (* (c') Only the unreal version: the lift's edge is FBot, and neither
     side has a resolution. *)
  Definition vfC' := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [21]))] (1, 10).
  Example vfC'_lift : sameInst (S.lift (1, 10) vfC')
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, VF.FBot))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfC'_core : coreOK vfC' [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_core_2 : coreOK vfC' [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source : vfOK (S.lift (1, 10) vfC') [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source_2 :
    vfOK (S.lift (1, 10) vfC') [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.

  (* (r) The given root (2,20) is not the core root (1,10), but every core
     resolution contains it, so the instance is liftable.  lift_0 roots at (2,20) and accepts {(2,20)}, which lacks the core root.
     This lift adds (2,20) needs 1 at =10, and has the core's one
     resolution. *)
  Definition vfR := vfB.
  Example vfR_lift : sameInst (S.lift (2, 20) vfR)
    (mkVF [(1, 10); (2, 20)]
       [((1, 10), (2, veq 20)); ((2, 20), (1, veq 10))] (2, 20)) = true.
  Proof. reflexivity. Qed.
  Example vfR_core_2 : coreOK vfR [(2, 20)] = false.
  Proof. reflexivity. Qed.
  Example vfR_lift_main : vfOK (L.lift (2, 20) vfR) [(2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfR_source : vfOK (S.lift (2, 20) vfR) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfR_source_2 : vfOK (S.lift (2, 20) vfR) [(2, 20)] = false.
  Proof. reflexivity. Qed.
End Examples.

(* Liftable, decided on small instances: decode and encode are the
   identity, so a witness is sound and complete when the core instance and
   it have the same resolutions among the subsets of their packages. *)
Module Liftability.
  Import Examples.
  Module AsL := NatVF.AsStructuralLift.

  Fixpoint sublists {A : Type} (l : list A) : list (list A) :=
    match l with
    | [] => [[]]
    | a :: t => let r := sublists t in map (cons a) r ++ r
    end.

  Lemma filter_sublists : forall {A : Type} (f : A -> bool) l,
      In (filter f l) (sublists l).
  Proof.
    intros A f l; induction l as [| a t IH]; cbn [filter sublists].
    - left; reflexivity.
    - apply in_or_app; destruct (f a); [left; apply in_map | right]; exact IH.
  Qed.

  Lemma unique_spec : forall l,
      forallb (fun p => forallb (fun q =>
          negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) l) l
        = true <-> C.VersionUnique (C.PackageSet.ofList l).
  Proof.
    intro l; rewrite forallb_forall; split.
    - intros Hu n v v' Hv Hv'; apply C.PackageSet.mem_ofList in Hv, Hv'.
      specialize (Hu _ Hv); cbv beta in Hu; rewrite forallb_forall in Hu.
      specialize (Hu _ Hv'); cbn [fst snd] in Hu.
      apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
      + rewrite Nat.eqb_refl in Hu; discriminate Hu.
      + apply Nat.eqb_eq in Hu; exact Hu.
    - intros Hu [n v] Hv; cbv beta; apply forallb_forall.
      intros [n' v'] Hv'; cbn [fst snd]; apply orb_true_iff.
      destruct (Nat.eqb n n') eqn:E; [right | left; reflexivity].
      apply Nat.eqb_eq in E; subst n'.
      apply Nat.eqb_eq; apply (Hu n v v');
        apply C.PackageSet.mem_ofList; assumption.
  Qed.

  Lemma coreOK_spec : forall I' l,
      coreOK I' l = true <-> C.IsResolution I' (C.PackageSet.ofList l).
  Proof.
    intros [R' D' r] l; unfold coreOK; cbv zeta.
    cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite !andb_true_iff, unique_spec, !forallb_forall; split.
    - intros [[[Hs Hr] Hd] Hu]; constructor;
        cbn [C.inst_real C.inst_deps C.inst_root].
      + intros p Hp; apply C.PackageSet.mem_ofList in Hp.
        apply C.PackageSet.mem_spec; exact (Hs p Hp).
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros p Hp n vs He; apply L.SOrr.elements_in in He.
        specialize (Hd _ He); cbv beta iota in Hd.
        apply orb_true_iff in Hd; destruct Hd as [Hd | Hd].
        * apply C.PackageSet.mem_spec in Hp; rewrite Hp in Hd.
          discriminate Hd.
        * apply existsb_exists in Hd; destruct Hd as [[m w] [Hq Hm]].
          apply andb_true_iff in Hm; destruct Hm as [Hn Hw];
            cbn [fst snd] in Hn, Hw.
          apply Nat.eqb_eq in Hn; subst m; exists w; split;
            [apply C.VSet.mem_spec; exact Hw
            | apply C.PackageSet.mem_ofList; exact Hq].
      + exact Hu.
    - intros [Hs Hr Hd Hu]; cbn [C.inst_real C.inst_deps C.inst_root] in *.
      split; [split; [split |] |].
      + intros p Hp; apply C.PackageSet.mem_spec, Hs.
        apply C.PackageSet.mem_ofList; exact Hp.
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros [p [n vs]] He; apply L.SOrr.elements_in in He.
        cbv beta iota; apply orb_true_iff.
        destruct (C.PackageSet.mem p (C.PackageSet.ofList l)) eqn:Hp;
          [right | left; reflexivity].
        apply C.PackageSet.mem_spec in Hp.
        destruct (Hd p Hp n vs He) as [w [Hw HwS]].
        apply existsb_exists; exists (n, w); split;
          [apply C.PackageSet.mem_ofList; exact HwS |].
        cbn [fst snd]; apply andb_true_iff; split;
          [apply Nat.eqb_refl | apply C.VSet.mem_spec; exact Hw].
      + exact Hu.
  Qed.

  Lemma vfOK_spec : forall I l,
      vfOK I l = true <-> VF.IsResolution I (VF.PackageSet.ofList l).
  Proof.
    intros [R0 D0 r] l; unfold vfOK; cbv zeta.
    cbn [VF.inst_real VF.inst_deps VF.inst_root].
    rewrite !andb_true_iff, unique_spec, !forallb_forall; split.
    - intros [[[Hs Hr] Hd] Hu]; constructor;
        cbn [VF.inst_real VF.inst_deps VF.inst_root].
      + intros p Hp; apply VF.PackageSet.mem_ofList in Hp.
        apply VF.PackageSet.mem_spec; exact (Hs p Hp).
      + apply VF.PackageSet.mem_spec; exact Hr.
      + intros p Hp n phi He; apply L.SOdd.elements_in in He.
        specialize (Hd _ He); cbv beta iota in Hd.
        apply orb_true_iff in Hd; destruct Hd as [Hd | Hd].
        * apply VF.PackageSet.mem_spec in Hp; rewrite Hp in Hd.
          discriminate Hd.
        * apply existsb_exists in Hd; destruct Hd as [[m w] [Hq Hm]].
          apply andb_true_iff in Hm; destruct Hm as [Hn Hw];
            cbn [fst snd] in Hn, Hw.
          apply Nat.eqb_eq in Hn; subst m; exists w; split;
            [apply VF.satisfiesb_iff; exact Hw
            | apply VF.PackageSet.mem_ofList; exact Hq].
      + exact Hu.
    - intros [Hs Hr Hd Hu];
        cbn [VF.inst_real VF.inst_deps VF.inst_root] in *.
      split; [split; [split |] |].
      + intros p Hp; apply VF.PackageSet.mem_spec, Hs.
        apply VF.PackageSet.mem_ofList; exact Hp.
      + apply VF.PackageSet.mem_spec; exact Hr.
      + intros [p [n phi]] He; apply L.SOdd.elements_in in He.
        cbv beta iota; apply orb_true_iff.
        destruct (VF.PackageSet.mem p (VF.PackageSet.ofList l)) eqn:Hp;
          [right | left; reflexivity].
        apply VF.PackageSet.mem_spec in Hp.
        destruct (Hd p Hp n phi He) as [w [Hw HwS]].
        apply existsb_exists; exists (n, w); split;
          [apply VF.PackageSet.mem_ofList; exact HwS |].
        cbn [fst snd]; apply andb_true_iff; split;
          [apply Nat.eqb_refl | apply VF.satisfiesb_iff; exact Hw].
      + exact Hu.
  Qed.

  Lemma ofList_filter : forall S R',
      C.PackageSet.Subset S R' ->
      C.PackageSet.ofList
        (filter (fun p => C.PackageSet.mem p S) (C.PackageSet.elements R'))
      = S.
  Proof.
    intros S R' Hs; apply C.PackageSet.ext; intro p.
    rewrite C.PackageSet.mem_ofList, filter_In, C.SOpv.elements_in,
      C.PackageSet.mem_spec.
    split; [intros [_ H]; exact H | intro H; split; [exact (Hs _ H) | exact H]].
  Qed.

  Definition liftableBy (J : VF.Inst) (I' : C.Inst) : bool :=
    forallb (fun l => negb (coreOK I' l) || vfOK J l)
      (sublists (C.PackageSet.elements (C.inst_real I'))) &&
    forallb (fun l => negb (vfOK J l) || coreOK I' l)
      (sublists (VF.PackageSet.elements (VF.inst_real J))).

  Lemma liftableBy_spec : forall J I', liftableBy J I' = true ->
      AsL.Sound J I' /\ AsL.Complete J I'.
  Proof.
    intros J I' H; unfold liftableBy in H.
    apply andb_true_iff in H; destruct H as [Hc Hs].
    rewrite forallb_forall in Hc, Hs; split.
    - intros S HS.
      assert (Hsub : C.PackageSet.Subset S (VF.inst_real J))
        by (destruct HS as [H _ _ _]; exact H).
      set (l := filter (fun p => C.PackageSet.mem p S)
                  (C.PackageSet.elements (VF.inst_real J))).
      assert (El : C.PackageSet.ofList l = S)
        by exact (ofList_filter _ _ Hsub).
      change (C.IsResolution I' S); change (VF.IsResolution J S) in HS.
      rewrite <- El in HS |- *.
      specialize (Hs l (filter_sublists _ _)); apply orb_true_iff in Hs.
      destruct Hs as [Hs | Hs];
        [apply negb_true_iff in Hs; apply vfOK_spec in HS; congruence |].
      apply coreOK_spec; exact Hs.
    - intros S HS.
      assert (Hsub : C.PackageSet.Subset S (C.inst_real I'))
        by (destruct HS as [H _ _ _]; exact H).
      set (l := filter (fun p => C.PackageSet.mem p S)
                  (C.PackageSet.elements (C.inst_real I'))).
      assert (El : C.PackageSet.ofList l = S)
        by exact (ofList_filter _ _ Hsub).
      change (VF.IsResolution J S); change (C.IsResolution I' S) in HS.
      rewrite <- El in HS |- *.
      specialize (Hc l (filter_sublists _ _)); apply orb_true_iff in Hc.
      destruct Hc as [Hc | Hc];
        [apply negb_true_iff in Hc; apply coreOK_spec in HS; congruence |].
      apply vfOK_spec; exact Hc.
  Qed.

  (* (r) is liftable, this lift is correct on it, and lift_0 is
     not sound on it. *)
  Definition vfR_witness := mkVF [(1, 10); (2, 20)]
    [((1, 10), (2, veq 20)); ((2, 20), (1, veq 10))] (2, 20).

  Theorem vfR_liftable : AsL.Liftable (2, 20) vfR.
  Proof.
    exists vfR_witness; split; [reflexivity |].
    apply liftableBy_spec; vm_compute; reflexivity.
  Qed.

  Theorem vfR_lift_correct :
      AsL.Sound (NatVF.lift (2, 20) vfR) vfR /\
      AsL.Complete (NatVF.lift (2, 20) vfR) vfR.
  Proof. exact (AsL.lift_correct _ _ vfR_liftable Logic.I). Qed.

  Theorem vfR_main_unsound : ~ AsL.Sound (L.lift (2, 20) vfR) vfR.
  Proof.
    intro Hs.
    specialize (Hs _ (proj1 (vfOK_spec (L.lift (2, 20) vfR) [(2, 20)])
                        vfR_lift_main)).
    change (C.IsResolution vfR (C.PackageSet.ofList [(2, 20)])) in Hs.
    apply coreOK_spec in Hs; rewrite vfR_core_2 in Hs; discriminate Hs.
  Qed.

  (* A given root that a core resolution lacks: no instance rooted there
     has that resolution, so no lift is correct. *)
  Theorem vfB_not_liftable : ~ AsL.Liftable (3, 30) vfB.
  Proof.
    intros [J [HJr [_ HJc]]].
    specialize (HJc _ (proj1 (coreOK_spec vfB [(1, 10); (2, 20)]) vfB_core)).
    change (VF.IsResolution J (C.PackageSet.ofList [(1, 10); (2, 20)]))
      in HJc.
    change (VF.inst_root J = (3, 30)) in HJr.
    assert (H := VF.res_root_mem _ _ HJc); rewrite HJr in H.
    apply C.PackageSet.mem_ofList in H.
    destruct H as [E | [E | []]]; discriminate E.
  Qed.
End Liftability.
