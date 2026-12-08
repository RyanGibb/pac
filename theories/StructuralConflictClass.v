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

  (* Every edge into a class k, from a package of I', is one this lift can
     read: from an original package (n, v), admitting no class package of
     I' at k but (k, n); or from a package no clean encoding contains. *)
  Definition ClassEdgeOK (R' : C.PackageSet.t) (q : C.Package.t) (k : N.t)
      (ws : C.VSet.t) : Prop :=
    match q with
    | (Name.Orig n, Version.Orig _) =>
        forall m, C.VSet.In (Version.Name m) ws ->
          C.PackageSet.In (clsPkg k m) R' -> m = n
    | (Name.Class _, Version.Name _) => False
    | _ => True
    end.

  Definition StructuralHyp (_ : CC.Package.t) (I' : C.Inst) : Prop :=
    (forall k n, C.inst_root I' <> clsPkg k n) /\
    forall q k ws, C.PackageSet.In q (C.inst_real I') ->
      C.DependencyRel.In (q, (Name.Class k, ws)) (C.inst_deps I') ->
      ClassEdgeOK (C.inst_real I') q k ws.

  Lemma mem_decodeVS : forall ws v,
      CC.VSet.In v (Lifting.decodeVS ws) <-> C.VSet.In (Version.Orig v) ws.
  Proof.
    intros ws v; unfold Lifting.decodeVS;
      rewrite Lifting.SOvv.mem_filterMap; split.
    - intros [[u | n] [Hw E]]; cbn beta iota in E; [| discriminate E].
      injection E as ->; exact Hw.
    - intro H; exists (Version.Orig v); split; [exact H | reflexivity].
  Qed.

  Lemma mem_origDeps : forall D' n v m vs,
      CC.Source.DependencyRel.In ((n, v), (m, vs)) (Lifting.liftDeps D') <->
      exists ws, C.DependencyRel.In (orig n v, (Name.Orig m, ws)) D' /\
        vs = Lifting.decodeVS ws.
  Proof.
    intros D' n v m vs; unfold Lifting.liftDeps;
      rewrite Lifting.SOtdd.mem_filterMap; split.
    - intros [[[[n' | k'] [v' | n'']] [[m' | k''] ws]] [He Hf]];
        cbn [Lifting.tryInvDep] in Hf; try discriminate Hf.
      injection Hf; intros; subst; exists ws; split;
        [exact He | reflexivity].
    - intros [ws [He ->]]; exists (orig n v, (Name.Orig m, ws));
        split; [exact He | reflexivity].
  Qed.

  Lemma mem_liftCls : forall D' n v k,
      CC.ConflictClassRel.In ((n, v), k) (liftCls D') <->
      exists ws, C.DependencyRel.In (orig n v, (Name.Class k, ws)) D' /\
        C.VSet.In (Version.Name n) ws.
  Proof.
    intros D' n v k; unfold liftCls;
      rewrite Lifting.SOtdi.mem_filterMap; split.
    - intros [[[[n' | k'] [v' | n'']] [[m' | k''] ws]] [He Hf]];
        cbn [tryOwn] in Hf; try discriminate Hf.
      destruct (C.VSet.mem (Version.Name n') ws) eqn:Hm;
        [| discriminate Hf].
      injection Hf; intros; subst; exists ws; split;
        [exact He | apply C.VSet.mem_spec; exact Hm].
    - intros [ws [He Hw]]; exists (orig n v, (Name.Class k, ws));
        split; [exact He |].
      cbn [tryOwn orig].
      rewrite (proj2 (C.VSet.mem_spec _ _) Hw); reflexivity.
  Qed.

  Lemma mem_badDeps : forall R' D' n v m vs,
      CC.Source.DependencyRel.In ((n, v), (m, vs)) (badDeps R' D') <->
      exists k ws, C.DependencyRel.In (orig n v, (Name.Class k, ws)) D' /\
        C.PackageSet.In (orig n v) R' /\
        ~ (C.VSet.In (Version.Name n) ws /\
           C.PackageSet.In (clsPkg k n) R') /\
        m = n /\ vs = CC.VSet.empty.
  Proof.
    intros R' D' n v m vs; unfold badDeps;
      rewrite Lifting.SOtdd.mem_filterMap; split.
    - intros [[[[n' | k'] [v' | n'']] [[m' | k''] ws]] [He Hf]];
        cbn [tryBad] in Hf; try discriminate Hf.
      destruct (C.PackageSet.mem (orig n' v') R' &&
                negb (C.VSet.mem (Version.Name n') ws &&
                      C.PackageSet.mem (clsPkg k'' n') R')) eqn:Hb;
        [| discriminate Hf].
      injection Hf; intros; subst.
      apply andb_true_iff in Hb; destruct Hb as [HR Hn].
      apply negb_true_iff in Hn.
      exists k'', ws; split; [exact He |].
      split; [apply C.PackageSet.mem_spec; exact HR |].
      split; [| split; reflexivity].
      intros [Hw Hc]; apply C.VSet.mem_spec in Hw;
        apply C.PackageSet.mem_spec in Hc.
      rewrite Hw, Hc in Hn; discriminate Hn.
    - intros [k [ws [He [HR [Hn [-> ->]]]]]].
      exists (orig n v, (Name.Class k, ws)); split; [exact He |].
      cbn [tryBad orig].
      change (Name.Orig n, Version.Orig v) with (orig n v).
      rewrite (proj2 (C.PackageSet.mem_spec _ _) HR).
      destruct (C.VSet.mem (Version.Name n) ws) eqn:Hw; [| reflexivity].
      destruct (C.PackageSet.mem (clsPkg k n) R') eqn:Hc; [| reflexivity].
      exfalso; apply Hn; split;
        [apply C.VSet.mem_spec; exact Hw
        | apply C.PackageSet.mem_spec; exact Hc].
  Qed.

  Lemma mem_carriedDeps : forall D' n v m vs,
      CC.Source.DependencyRel.In ((n, v), (m, vs)) (carriedDeps D') <->
      exists k ws, CC.ConflictClassRel.In ((n, v), k) (liftCls D') /\
        C.DependencyRel.In (clsPkg k n, (Name.Orig m, ws)) D' /\
        vs = Lifting.decodeVS ws.
  Proof.
    intros D' n v m vs; unfold carriedDeps;
      rewrite Lifting.SOtdd.mem_unionMap; split.
    - intros [[[[n' | k'] [v' | n'']] [[m' | k''] ws]] [He Hin]];
        cbn [carried] in Hin;
        try (destruct (Lifting.SOtdd.empty_in _ Hin)).
      apply SOcd.mem_filterMap in Hin.
      destruct Hin as [[[n0 v0] k0] [Hc Hf]]; cbn [fst] in Hf.
      destruct (NEqb.eqb n0 n'' && NEqb.eqb k0 k') eqn:Hb;
        [| discriminate Hf].
      apply andb_true_iff in Hb; destruct Hb as [E1 E2].
      apply NEqb.eqb_true_iff in E1, E2; subst.
      injection Hf; intros; subst.
      exists k', ws; split; [exact Hc | split; [exact He | reflexivity]].
    - intros [k [ws [Hc [He ->]]]].
      exists (clsPkg k n, (Name.Orig m, ws)); split; [exact He |].
      cbn [carried clsPkg]; apply SOcd.mem_filterMap.
      exists ((n, v), k); split; [exact Hc |]; cbn [fst].
      rewrite !NEqb.eqb_refl; reflexivity.
  Qed.

  Lemma mem_rootDeps : forall x r' e,
      CC.Source.DependencyRel.In e (rootDeps x r') <->
      (exists a b, r' = orig a b /\ (a, b) <> x /\
         e = (x, (a, CC.VSet.singleton b))) \/
      ((forall a b, r' <> orig a b) /\ e = (x, (fst x, CC.VSet.empty))).
  Proof.
    intros x [[a | k] [b | n]] e; unfold rootDeps; cbn [tryInvPkg fst snd];
      rewrite ?Lifting.SOtdd.singleton_in.
    2-4: split;
      [intros ->; right; split; [intros a' b' H; discriminate H | reflexivity]
      | intros [[a' [b' [H _]]] | [_ ->]]; [discriminate H | reflexivity]].
    destruct (PEqb.eqb (a, b) x) eqn:E.
    - apply PEqb.eqb_true_iff in E; subst x; split.
      + intro H; destruct (Lifting.SOtdd.empty_in _ H).
      + intros [[a' [b' [H [Hne _]]]] | [Hn _]].
        * injection H as <- <-; contradiction.
        * destruct (Hn a b eq_refl).
    - apply PEqb.eqb_false_iff in E; rewrite Lifting.SOtdd.singleton_in.
      split.
      + intros ->; left; exists a, b; auto.
      + intros [[a' [b' [H [_ ->]]]] | [Hn _]].
        * injection H as <- <-; reflexivity.
        * destruct (Hn a b eq_refl).
  Qed.

  Lemma mem_encode : forall J S (p' : C.Package.t),
      C.PackageSet.In p' (coreResolution J S) <->
      (exists n v, CC.PackageSet.In (n, v) S /\ p' = orig n v) \/
      (exists n v k, CC.ConflictClassRel.In ((n, v), k) (CC.inst_cls J) /\
         CC.PackageSet.In (n, v) S /\ p' = clsPkg k n).
  Proof.
    intros J S p'; unfold coreResolution; rewrite mem_reduceReal.
    cbn [CC.inst_real CC.inst_cls]; split.
    - intros [[[n v] [Hp ->]] | H]; [left; exists n, v; auto | right; exact H].
    - intros [[n [v [Hp ->]]] | H];
        [left; exists (n, v); auto | right; exact H].
  Qed.

  Lemma mem_encode_lift : forall x I' S (p' : C.Package.t),
      C.PackageSet.In p' (coreResolution (lift x I') S) <->
      (exists n v, CC.PackageSet.In (n, v) S /\ p' = orig n v) \/
      (exists n v k,
         CC.ConflictClassRel.In ((n, v), k) (liftCls (C.inst_deps I')) /\
         CC.PackageSet.In (n, v) S /\ p' = clsPkg k n).
  Proof. intros; rewrite mem_encode; reflexivity. Qed.

  Lemma mem_liftDeps : forall x I' n v m vs,
      CC.Source.DependencyRel.In ((n, v), (m, vs)) (liftDeps x I') <->
      CC.Source.DependencyRel.In ((n, v), (m, vs))
        (Lifting.liftDeps (C.inst_deps I')) \/
      CC.Source.DependencyRel.In ((n, v), (m, vs))
        (badDeps (C.inst_real I') (C.inst_deps I')) \/
      CC.Source.DependencyRel.In ((n, v), (m, vs))
        (carriedDeps (C.inst_deps I')) \/
      CC.Source.DependencyRel.In ((n, v), (m, vs))
        (rootDeps x (C.inst_root I')).
  Proof.
    intros; unfold liftDeps;
      rewrite !CC.Source.DependencyRel.union_spec; reflexivity.
  Qed.

  Theorem lift_sound : forall x I', StructuralHyp x I' ->
      forall S, CC.IsResolution (lift x I') S ->
      C.IsResolution I' (coreResolution (lift x I') S).
  Proof.
    intros x [R' D' r'] [Hroot Hshape] S [[Hsub Hrootm Hdep Huniq] Hexcl].
    cbn [lift CC.Source.inst_real CC.Source.inst_deps CC.Source.inst_root
         CC.inst_real CC.inst_deps CC.inst_cls CC.inst_root
         C.inst_real C.inst_deps C.inst_root]
      in Hsub, Hrootm, Hdep, Hexcl, Hroot, Hshape.
    assert (Hreal : forall n v, CC.PackageSet.In (n, v) S ->
              C.PackageSet.In (orig n v) R').
    { intros n v Hp; apply Hsub in Hp; unfold Lifting.liftReal in Hp.
      apply mem_conflictClassResolution in Hp; exact Hp. }
    assert (Hnone : forall n v m, CC.PackageSet.In (n, v) S ->
              ~ CC.Source.DependencyRel.In ((n, v), (m, CC.VSet.empty))
                  (liftDeps x (C.MkInst R' D' r'))).
    { intros n v m Hp Hd; destruct (Hdep _ Hp _ _ Hd) as [w [Hw _]].
      exact (CC.Source.SOpv.empty_in _ Hw). }
    assert (Hbad : forall n v k ws, CC.PackageSet.In (n, v) S ->
              C.DependencyRel.In (orig n v, (Name.Class k, ws)) D' ->
              C.VSet.In (Version.Name n) ws /\
              C.PackageSet.In (clsPkg k n) R').
    { intros n v k ws Hp He.
      destruct (C.VSet.mem (Version.Name n) ws &&
                C.PackageSet.mem (clsPkg k n) R') eqn:Hb.
      - apply andb_true_iff in Hb; destruct Hb as [Hw Hc]; split;
          [apply C.VSet.mem_spec | apply C.PackageSet.mem_spec]; assumption.
      - exfalso; apply (Hnone n v n Hp); apply mem_liftDeps;
          right; left; apply mem_badDeps; exists k, ws.
        split; [exact He | split; [exact (Hreal n v Hp) |]].
        split; [| split; reflexivity].
        intros [Hw Hc]; cbn [C.inst_real] in Hc.
        apply C.VSet.mem_spec in Hw; apply C.PackageSet.mem_spec in Hc.
        rewrite Hw, Hc in Hb; discriminate Hb. }
    assert (Hcls : forall n v k,
              CC.ConflictClassRel.In ((n, v), k) (liftCls D') ->
              CC.PackageSet.In (n, v) S ->
              C.PackageSet.In (clsPkg k n) R').
    { intros n v k Hc Hp; apply mem_liftCls in Hc.
      destruct Hc as [ws [He _]]; exact (proj2 (Hbad n v k ws Hp He)). }
    assert (Hclose : forall n v m vs, CC.PackageSet.In (n, v) S ->
              CC.Source.DependencyRel.In ((n, v), (m, Lifting.decodeVS vs))
                (liftDeps x (C.MkInst R' D' r')) ->
              exists w, C.VSet.In w vs /\
                C.PackageSet.In (Name.Orig m, w)
                  (coreResolution (lift x (C.MkInst R' D' r')) S)).
    { intros n v m vs Hp Hd; destruct (Hdep _ Hp _ _ Hd) as [u [Hu HuS]].
      exists (Version.Orig u); split; [apply mem_decodeVS; exact Hu |].
      apply mem_encode_lift; left; exists m, u; auto. }
    constructor; cbn [C.inst_real C.inst_deps C.inst_root].
    - intros p' Hp'; rewrite mem_encode_lift in Hp';
        cbn [C.inst_deps] in Hp'.
      destruct Hp' as [[n [v [Hp ->]]] | [n [v [k [Hc [Hp ->]]]]]].
      + exact (Hreal n v Hp).
      + exact (Hcls n v k Hc Hp).
    - destruct r' as [[a | k] [b | n]].
      4: destruct (Hroot k n eq_refl).
      1: destruct (CC.Package.eq_dec (a, b) x) as [<- | Hne].
      + apply mem_encode_lift; left; exists a, b; auto.
      + destruct (Hdep _ Hrootm a (CC.VSet.singleton b)) as [b' [Hb Hab]].
        { destruct x as [xn xv]; apply mem_liftDeps; right; right; right.
          apply mem_rootDeps; left; exists a, b; auto. }
        apply CC.Source.SOpv.singleton_in in Hb; subst b'.
        apply mem_encode_lift; left; exists a, b; auto.
      + destruct x as [xn xv]; exfalso.
        apply (Hnone xn xv xn Hrootm); apply mem_liftDeps.
        right; right; right; apply mem_rootDeps; right.
        split; [intros a' b' H; discriminate H | reflexivity].
      + destruct x as [xn xv]; exfalso.
        apply (Hnone xn xv xn Hrootm); apply mem_liftDeps.
        right; right; right; apply mem_rootDeps; right.
        split; [intros a' b' H; discriminate H | reflexivity].
    - intros p' Hp' m ws Hd; rewrite mem_encode_lift in Hp';
        cbn [C.inst_deps] in Hp'.
      destruct Hp' as [[n [v [Hp ->]]] | [n [v [k [Hc [Hp ->]]]]]];
        destruct m as [a | j].
      + apply (Hclose n v a ws Hp); apply mem_liftDeps; left.
        apply mem_origDeps; exists ws; auto.
      + destruct (Hbad n v j ws Hp Hd) as [Hw _].
        exists (Version.Name n); split; [exact Hw |].
        apply mem_encode_lift; right; exists n, v, j; split;
          [apply mem_liftCls; exists ws; auto | auto].
      + apply (Hclose n v a ws Hp); apply mem_liftDeps; right; right; left.
        apply mem_carriedDeps; exists k, ws; auto.
      + exfalso; exact (Hshape (clsPkg k n) j ws (Hcls n v k Hc Hp) Hd).
    - intros nm w w' Hw Hw'; rewrite mem_encode_lift in Hw, Hw';
        cbn [C.inst_deps] in Hw, Hw'.
      destruct Hw as [[n [v [Hp E]]] | [n [v [k [Hc [Hp E]]]]]];
        destruct Hw' as [[n' [v' [Hp' E']]] | [n' [v' [k' [Hc' [Hp' E']]]]]];
        unfold orig, clsPkg in E, E'; try congruence.
      + assert (n' = n) as -> by congruence.
        rewrite (Huniq n v v' Hp Hp') in E; congruence.
      + assert (k' = k) as -> by congruence.
        pose proof (Hexcl k _ _ Hp Hp' Hc Hc') as Epq; congruence.
  Qed.

  Theorem lift_complete : forall x I' (J : CC.Inst), StructuralHyp x I' ->
      CC.inst_root J = x ->
      (forall S, CC.IsResolution J S ->
         C.IsResolution I' (coreResolution J S)) ->
      (forall S', C.IsResolution I' S' ->
         CC.IsResolution J (conflictClassResolution S')) ->
      forall S', C.IsResolution I' S' ->
      CC.IsResolution (lift x I') (conflictClassResolution S').
  Proof.
    intros x [R' D' r'] J [Hroot Hshape] HJr HJs HJc S' HS'.
    cbn [C.inst_real C.inst_deps C.inst_root] in Hroot, Hshape.
    pose proof (HJc S' HS') as HT.
    assert (HrS : C.PackageSet.In r' S')
      by (destruct HS' as [_ H _ _]; exact H).
    set (T := conflictClassResolution S') in *.
    assert (HxT : CC.PackageSet.In x T).
    { destruct HT as [[_ H _ _] _]; cbn [CC.Source.inst_root] in H.
      rewrite <- HJr; exact H. }
    assert (HuT : CC.Source.VersionUnique T)
      by (destruct HT as [[_ _ _ H] _]; exact H).
    pose proof (HJs T HT) as [Hsub0 Hroot0 Hdep0 Huniq0].
    cbn [C.inst_real C.inst_deps C.inst_root] in Hsub0, Hroot0, Hdep0.
    set (E0 := coreResolution J T) in *.
    assert (HO : forall a w, C.PackageSet.In (Name.Orig a, w) E0 ->
              exists u, w = Version.Orig u /\ CC.PackageSet.In (a, u) T).
    { intros a w H; apply mem_encode in H.
      destruct H as [[n [v [Hp E]]] | [n [v [k [_ [_ E]]]]]];
        unfold orig, clsPkg in E; [| discriminate E].
      injection E as -> ->; exists v; auto. }
    assert (HK : forall k w, C.PackageSet.In (Name.Class k, w) E0 ->
              exists n, w = Version.Name n).
    { intros k w H; apply mem_encode in H.
      destruct H as [[n [v [Hp E]]] | [n [v [k' [_ [_ E]]]]]];
        unfold orig, clsPkg in E; [discriminate E |].
      injection E as _ ->; exists n; reflexivity. }
    assert (HT0 : forall n v, CC.PackageSet.In (n, v) T ->
              C.PackageSet.In (orig n v) E0).
    { intros n v H; apply mem_encode; left; exists n, v; auto. }
    assert (Hown : forall n v k ws, CC.PackageSet.In (n, v) T ->
              C.DependencyRel.In (orig n v, (Name.Class k, ws)) D' ->
              C.PackageSet.In (clsPkg k n) E0 /\
              C.VSet.In (Version.Name n) ws).
    { intros n v k ws Hp He.
      destruct (Hdep0 _ (HT0 n v Hp) _ _ He) as [w [Hw HwE]].
      destruct (HK k w HwE) as [n' ->].
      pose proof (Hshape (orig n v) k ws (Hsub0 _ (HT0 n v Hp)) He n' Hw
                    (Hsub0 _ HwE)) as ->.
      split; assumption. }
    constructor; [constructor |];
      cbn [lift CC.Source.inst_real CC.Source.inst_deps CC.Source.inst_root
           CC.inst_real CC.inst_deps CC.inst_cls CC.inst_root
           C.inst_real C.inst_deps C.inst_root].
    - intros [n v] Hp; unfold Lifting.liftReal.
      apply mem_conflictClassResolution; exact (Hsub0 _ (HT0 n v Hp)).
    - exact HxT.
    - intros [n v] Hp m vs Hd; rewrite mem_liftDeps in Hd;
        cbn [C.inst_real C.inst_deps C.inst_root] in Hd.
      destruct Hd as [Hd | [Hd | [Hd | Hd]]].
      + rewrite mem_origDeps in Hd; destruct Hd as [ws [He ->]].
        destruct (Hdep0 _ (HT0 n v Hp) _ _ He) as [w [Hw HwE]].
        destruct (HO m w HwE) as [u [-> Hu]].
        exists u; split; [apply mem_decodeVS; exact Hw | exact Hu].
      + rewrite mem_badDeps in Hd; destruct Hd as [k [ws [He [_ [Hn _]]]]].
        exfalso; apply Hn.
        destruct (Hown n v k ws Hp He) as [Hc Hw].
        split; [exact Hw | exact (Hsub0 _ Hc)].
      + rewrite mem_carriedDeps in Hd; destruct Hd as [k [ws [Hc [He ->]]]].
        rewrite mem_liftCls in Hc; destruct Hc as [ws0 [He0 _]].
        destruct (Hown n v k ws0 Hp He0) as [HcE _].
        destruct (Hdep0 _ HcE _ _ He) as [w [Hw HwE]].
        destruct (HO m w HwE) as [u [-> Hu]].
        exists u; split; [apply mem_decodeVS; exact Hw | exact Hu].
      + rewrite mem_rootDeps in Hd.
        destruct Hd as [[a [b [Er [_ E]]]] | [Hn E]].
        * injection E as _ -> ->; exists b; split;
            [apply CC.Source.SOpv.singleton_in; reflexivity |].
          subst T; apply mem_conflictClassResolution; rewrite Er in HrS.
          exact HrS.
        * exfalso; apply mem_encode in Hroot0.
          destruct Hroot0 as [[a [b [_ E']]] | [a [b [k [_ [_ E']]]]]].
          -- exact (Hn a b E').
          -- exact (Hroot k a E').
    - exact HuT.
    - intros k [n v] [n' v'] Hp Hq Hpk Hqk.
      rewrite mem_liftCls in Hpk, Hqk.
      destruct Hpk as [ws [He _]]; destruct Hqk as [ws' [He' _]].
      destruct (Hown n v k ws Hp He) as [Hc _].
      destruct (Hown n' v' k ws' Hq He') as [Hc' _].
      unfold clsPkg in Hc, Hc'.
      pose proof (Huniq0 _ _ _ Hc Hc') as E; injection E as <-.
      rewrite (HuT n v v' Hp Hq); reflexivity.
  Qed.

  Lemma liftCls_reduceDeps : forall I,
      liftCls (reduceDeps I) = CC.inst_cls I.
  Proof.
    intro I; apply CC.ConflictClassRel.ext; intros [[n v] k].
    rewrite mem_liftCls; split.
    - intros [ws [He Hw]]; apply mem_reduceDeps in He.
      destruct He as [[p [m [vs [_ E]]]] | [n' [v' [k' [Hc E]]]]];
        unfold orig, embedPkg in E; [discriminate E |].
      cbn [fst snd] in E; injection E as E1 E2 E3 E4; subst n' v' k'.
      exact Hc.
    - intro Hc; exists (Reduced.VSet.singleton (Version.Name n)); split.
      + apply mem_reduceDeps; right; exists n, v, k; split;
          [exact Hc | reflexivity].
      + apply SOvt.singleton_in; reflexivity.
  Qed.

  Lemma liftDeps_reduce : forall I,
      liftDeps (CC.inst_root I) (reduce I) = CC.inst_deps I.
  Proof.
    intro I; apply CC.Source.DependencyRel.ext; intros [[n v] [m vs]].
    rewrite mem_liftDeps; unfold reduce;
      cbn [C.inst_real C.inst_deps C.inst_root].
    split; [| intro H; left; rewrite Lifting.liftDeps_reduceDeps; exact H].
    intros [H | [H | [H | H]]].
    - rewrite Lifting.liftDeps_reduceDeps in H; exact H.
    - exfalso; rewrite mem_badDeps in H.
      destruct H as [k [ws [He [HR [Hn _]]]]].
      apply mem_reduceDeps in He.
      destruct He as [[p [m' [vs' [_ E]]]] | [n' [v' [k' [Hc E]]]]];
        unfold orig, embedPkg in E; [discriminate E |].
      cbn [fst snd] in E; injection E as E1 E2 E3 E4; subst n' v' k' ws.
      apply Hn; split; [apply SOvt.singleton_in; reflexivity |].
      apply mem_reduceReal; right; exists n, v, k; split; [exact Hc |].
      split; [exact (embedPkg_mem_real (n, v) I HR) | reflexivity].
    - exfalso; rewrite mem_carriedDeps in H.
      destruct H as [k [ws [_ [He _]]]].
      apply mem_reduceDeps in He.
      destruct He as [[p [m' [vs' [_ E]]]] | [n' [v' [k' [_ E]]]]];
        unfold clsPkg, embedPkg in E; discriminate E.
    - exfalso; unfold rootDeps in H.
      rewrite tryInvPkg_embed, PEqb.eqb_refl in H.
      exact (Lifting.SOtdd.empty_in _ H).
  Qed.

  Theorem lift_round_trip : forall I, lift (CC.inst_root I) (reduce I) = I.
  Proof.
    intro I; unfold lift; rewrite liftDeps_reduce; unfold reduce.
    cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite Lifting.liftReal_reduceReal, liftCls_reduceDeps.
    destruct I; reflexivity.
  Qed.

  Theorem structural_hyp_reduce : forall I,
      StructuralHyp (CC.inst_root I) (reduce I).
  Proof.
    intro I; split.
    - intros k n; unfold reduce, clsPkg; cbn [C.inst_root].
      destruct (CC.inst_root I) as [a b]; unfold embedPkg;
        cbn [fst snd]; discriminate.
    - intros q k ws _ He; unfold reduce in He; cbn [C.inst_deps] in He.
      apply mem_reduceDeps in He.
      destruct He as [[p [m [vs [_ E]]]] | [n [v [k' [_ E]]]]];
        [discriminate E |].
      injection E as Eq Ek Ews; subst q ws.
      unfold embedPkg, ClassEdgeOK; cbn [fst snd].
      intros m Hm _; apply SOvt.singleton_in in Hm; injection Hm as ->.
      reflexivity.
  Qed.

  (* On a reduction output, decode and encode at the lift are the
     reduction's at the input. *)
  Theorem lift_decode_agrees : forall I S,
      CC.AsReduction.decode (lift (CC.inst_root I) (reduce I)) S =
      CC.AsReduction.decode I S.
  Proof. reflexivity. Qed.

  Theorem lift_encode_agrees : forall I S,
      CC.AsReduction.encode (lift (CC.inst_root I) (reduce I)) S =
      CC.AsReduction.encode I S.
  Proof.
    intros I S; unfold CC.AsReduction.encode; rewrite lift_round_trip;
      reflexivity.
  Qed.

  Module AsStructuralLift <: StructuralLift.IsStructuralLift
      C.AsCalculus CC.AsReduction CC.AsLift.
    Definition lift := lift.
    Definition lift_round_trip I (_ : CC.AsLift.RoundTripHyp I) :
        lift (CC.AsLift.liftInput I) (CC.AsReduction.reduce I) =
        CC.AsLift.normalForm I := lift_round_trip I.

    Definition Sound (J : CC.AsReduction.Inst) (I' : C.AsCalculus.Inst) :
        Prop :=
      forall S, CC.AsReduction.IsResolution J S ->
        C.AsCalculus.IsResolution I' (CC.AsReduction.encode J S).
    Definition Complete (J : CC.AsReduction.Inst) (I' : C.AsCalculus.Inst) :
        Prop :=
      forall S, C.AsCalculus.IsResolution I' S ->
        CC.AsReduction.IsResolution J (CC.AsReduction.decode J S).
    Definition Liftable (x : CC.AsLift.LiftInput) (I' : C.AsCalculus.Inst) :
        Prop :=
      exists J, CC.AsLift.liftInput J = x /\ Sound J I' /\ Complete J I'.

    Definition StructuralHyp := StructuralHyp.
    Definition structural_hyp_reduce I (_ : CC.AsReduction.SoundnessHyp I)
        (_ : CC.AsReduction.CompletenessHyp I)
        (_ : CC.AsLift.RoundTripHyp I) : StructuralHyp
          (CC.AsLift.liftInput I) (CC.AsReduction.reduce I) :=
      structural_hyp_reduce I.

    Theorem lift_correct : forall x I', Liftable x I' -> StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof.
      intros x I' [J [HJr [HJs HJc]]] Hh; split.
      - exact (lift_sound x I' Hh).
      - exact (lift_complete x I' J Hh HJr HJs HJc).
    Qed.
  End AsStructuralLift.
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
  Definition edgeOK (R' : C.PackageSet.t) (q : C.Package.t) (k : nat)
      (ws : C.VSet.t) : bool :=
    match q with
    | (R.Name.Orig n, R.Version.Orig _) =>
        forallb (fun w => match w with
                          | R.Version.Name m =>
                              negb (C.PackageSet.mem (kp k m) R') ||
                              Nat.eqb m n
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
        match n with
        | R.Name.Class k => edgeOK (C.inst_real I') q k ws
        | R.Name.Orig _ => true
        end)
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

(* Liftable, decided on small instances: a witness is sound and complete
   when every subset of the core instance's packages that is a resolution
   decodes to one of the witness, and every subset of the witness's that
   is a resolution encodes to one of the core instance. *)
Module Liftability.
  Import Examples.
  Module AsL := NatCC.AsStructuralLift.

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

  Lemma nameEq_iff : forall n m, nameEq n m = true <-> n = m.
  Proof.
    intros n m; unfold nameEq; rewrite <- R.Name.compare_eq_iff.
    destruct (R.Name.compare n m); split; congruence.
  Qed.

  Lemma verEq_iff : forall v w,
      match R.Version.compare v w with Eq => true | _ => false end = true <->
      v = w.
  Proof.
    intros v w; rewrite <- R.Version.compare_eq_iff.
    destruct (R.Version.compare v w); split; congruence.
  Qed.

  Lemma coreOK_spec : forall I' l,
      coreOK I' l = true <-> C.IsResolution I' (C.PackageSet.ofList l).
  Proof.
    intros [R' D' r] l; unfold coreOK; cbv zeta.
    cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite !andb_true_iff, !forallb_forall; split.
    - intros [[[Hs Hr] Hd] Hu]; constructor;
        cbn [C.inst_real C.inst_deps C.inst_root].
      + intros p Hp; apply C.PackageSet.mem_ofList in Hp.
        apply C.PackageSet.mem_spec; exact (Hs p Hp).
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros p Hp n vs He; apply R.Lifting.SOtdd.elements_in in He.
        specialize (Hd _ He); cbv beta iota in Hd.
        apply orb_true_iff in Hd; destruct Hd as [Hd | Hd].
        * apply C.PackageSet.mem_spec in Hp; rewrite Hp in Hd.
          discriminate Hd.
        * apply existsb_exists in Hd; destruct Hd as [[m w] [Hq Hm]].
          apply andb_true_iff in Hm; destruct Hm as [Hn Hw];
            cbn [fst snd] in Hn, Hw.
          apply nameEq_iff in Hn; subst m; exists w; split;
            [apply C.VSet.mem_spec; exact Hw
            | apply C.PackageSet.mem_ofList; exact Hq].
      + intros n v v' Hv Hv'; apply C.PackageSet.mem_ofList in Hv, Hv'.
        specialize (Hu _ Hv); cbv beta in Hu; rewrite forallb_forall in Hu.
        specialize (Hu _ Hv'); cbn [fst snd] in Hu.
        apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
        * rewrite (proj2 (nameEq_iff n n) eq_refl) in Hu; discriminate Hu.
        * apply verEq_iff in Hu; exact Hu.
    - intros [Hs Hr Hd Hu]; cbn [C.inst_real C.inst_deps C.inst_root] in *.
      split; [split; [split |] |].
      + intros p Hp; apply C.PackageSet.mem_spec, Hs.
        apply C.PackageSet.mem_ofList; exact Hp.
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros [p [n vs]] He; apply R.Lifting.SOtdd.elements_in in He.
        cbv beta iota; apply orb_true_iff.
        destruct (C.PackageSet.mem p (C.PackageSet.ofList l)) eqn:Hp;
          [right | left; reflexivity].
        apply C.PackageSet.mem_spec in Hp.
        destruct (Hd p Hp n vs He) as [w [Hw HwS]].
        apply existsb_exists; exists (n, w); split;
          [apply C.PackageSet.mem_ofList; exact HwS |].
        cbn [fst snd]; apply andb_true_iff; split;
          [apply nameEq_iff; reflexivity | apply C.VSet.mem_spec; exact Hw].
      + intros [n v] Hv; cbv beta; apply forallb_forall.
        intros [n' v'] Hv'; cbn [fst snd]; apply orb_true_iff.
        destruct (nameEq n n') eqn:E; [right | left; reflexivity].
        apply nameEq_iff in E; subst n'.
        apply verEq_iff; apply (Hu n v v');
          apply C.PackageSet.mem_ofList; assumption.
  Qed.

  Lemma ccOK_spec : forall I l,
      ccOK I l = true <-> CC.IsResolution I (CC.PackageSet.ofList l).
  Proof.
    intros [R0 D0 Om r] l; unfold ccOK, clsOK; cbv zeta.
    cbn [CC.inst_real CC.inst_deps CC.inst_cls CC.inst_root].
    rewrite !andb_true_iff, !forallb_forall; split.
    - intros [[[[Hs Hr] Hd] Hu] Hc]; split; [split |];
        cbn [CC.Source.inst_real CC.Source.inst_deps CC.Source.inst_root].
      + intros p Hp; apply CC.PackageSet.mem_ofList in Hp.
        apply CC.PackageSet.mem_spec; exact (Hs p Hp).
      + apply CC.PackageSet.mem_spec; exact Hr.
      + intros p Hp n vs He; apply R.SOdtd.elements_in in He.
        specialize (Hd _ He); cbv beta iota in Hd.
        apply orb_true_iff in Hd; destruct Hd as [Hd | Hd].
        * apply CC.PackageSet.mem_spec in Hp; rewrite Hp in Hd.
          discriminate Hd.
        * apply existsb_exists in Hd; destruct Hd as [[m w] [Hq Hm]].
          apply andb_true_iff in Hm; destruct Hm as [Hn Hw];
            cbn [fst snd] in Hn, Hw.
          apply Nat.eqb_eq in Hn; subst m; exists w; split;
            [apply CC.VSet.mem_spec; exact Hw
            | apply CC.PackageSet.mem_ofList; exact Hq].
      + intros n v v' Hv Hv'; apply CC.PackageSet.mem_ofList in Hv, Hv'.
        specialize (Hu _ Hv); cbv beta in Hu; rewrite forallb_forall in Hu.
        specialize (Hu _ Hv'); cbn [fst snd] in Hu.
        apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
        * rewrite Nat.eqb_refl in Hu; discriminate Hu.
        * apply Nat.eqb_eq in Hu; exact Hu.
      + intros k [n v] [n' v'] Hp Hq Hpk Hqk.
        apply R.SOit.elements_in in Hpk, Hqk.
        specialize (Hc _ Hpk); cbv beta iota in Hc.
        rewrite forallb_forall in Hc; specialize (Hc _ Hqk).
        cbv beta iota in Hc; cbn [fst snd] in Hc.
        rewrite Nat.eqb_refl, (proj2 (CC.PackageSet.mem_spec _ _) Hp),
          (proj2 (CC.PackageSet.mem_spec _ _) Hq) in Hc.
        cbn [andb negb orb] in Hc; apply andb_true_iff in Hc.
        destruct Hc as [E1 E2]; apply Nat.eqb_eq in E1, E2; subst.
        reflexivity.
    - intros [[Hs Hr Hd Hu] Hc];
        cbn [CC.Source.inst_real CC.Source.inst_deps CC.Source.inst_root]
          in *.
      split; [split; [split; [split |] |] |].
      + intros p Hp; apply CC.PackageSet.mem_spec, Hs.
        apply CC.PackageSet.mem_ofList; exact Hp.
      + apply CC.PackageSet.mem_spec; exact Hr.
      + intros [p [n vs]] He; apply R.SOdtd.elements_in in He.
        cbv beta iota; apply orb_true_iff.
        destruct (CC.PackageSet.mem p (CC.PackageSet.ofList l)) eqn:Hp;
          [right | left; reflexivity].
        apply CC.PackageSet.mem_spec in Hp.
        destruct (Hd p Hp n vs He) as [w [Hw HwS]].
        apply existsb_exists; exists (n, w); split;
          [apply CC.PackageSet.mem_ofList; exact HwS |].
        cbn [fst snd]; apply andb_true_iff; split;
          [apply Nat.eqb_refl | apply CC.VSet.mem_spec; exact Hw].
      + intros [n v] Hv; cbv beta; apply forallb_forall.
        intros [n' v'] Hv'; cbn [fst snd]; apply orb_true_iff.
        destruct (Nat.eqb n n') eqn:E; [right | left; reflexivity].
        apply Nat.eqb_eq in E; subst n'.
        apply Nat.eqb_eq; apply (Hu n v v');
          apply CC.PackageSet.mem_ofList; assumption.
      + intros [p k] Hpk; apply R.SOit.elements_in in Hpk.
        cbv beta iota; apply forallb_forall.
        intros [q k'] Hqk; apply R.SOit.elements_in in Hqk.
        cbv beta iota; apply orb_true_iff.
        destruct (Nat.eqb k k' && CC.PackageSet.mem p (CC.PackageSet.ofList l)
                  && CC.PackageSet.mem q (CC.PackageSet.ofList l)) eqn:Hb;
          [right | left; reflexivity].
        apply andb_true_iff in Hb; destruct Hb as [Hb Hq].
        apply andb_true_iff in Hb; destruct Hb as [Hk Hp].
        apply Nat.eqb_eq in Hk; subst k'.
        apply CC.PackageSet.mem_spec in Hp, Hq.
        rewrite (Hc k p q Hp Hq Hpk Hqk), !Nat.eqb_refl; reflexivity.
  Qed.

  Definition decodeList (l : list C.Package.t) : list (nat * nat) :=
    flat_map (fun p => match R.tryInvPkg p with
                       | Some q => [q] | None => [] end) l.

  Lemma decode_ofList : forall l,
      R.conflictClassResolution (C.PackageSet.ofList l) =
      CC.PackageSet.ofList (decodeList l).
  Proof.
    intro l; apply CC.PackageSet.ext; intro q.
    rewrite R.mem_conflictClassResolution, C.PackageSet.mem_ofList,
      CC.PackageSet.mem_ofList; unfold decodeList; rewrite in_flat_map.
    split.
    - intro H; exists (R.embedPkg q); split; [exact H |].
      rewrite R.tryInvPkg_embed; left; reflexivity.
    - intros [p [Hp Hq]].
      destruct (R.tryInvPkg p) as [q' |] eqn:E; [| destruct Hq].
      destruct Hq as [<- | []]; apply R.tryInvPkg_some in E.
      rewrite E; exact Hp.
  Qed.

  Lemma ofList_filter_C : forall S R',
      C.PackageSet.Subset S R' ->
      C.PackageSet.ofList
        (filter (fun p => C.PackageSet.mem p S) (C.PackageSet.elements R'))
      = S.
  Proof.
    intros S R' Hs; apply C.PackageSet.ext; intro p.
    rewrite C.PackageSet.mem_ofList, filter_In, R.SOtp.elements_in,
      C.PackageSet.mem_spec.
    split; [intros [_ H]; exact H | intro H; split; [exact (Hs _ H) | exact H]].
  Qed.

  Lemma ofList_filter_CC : forall S R0,
      CC.PackageSet.Subset S R0 ->
      CC.PackageSet.ofList
        (filter (fun p => CC.PackageSet.mem p S) (CC.PackageSet.elements R0))
      = S.
  Proof.
    intros S R0 Hs; apply CC.PackageSet.ext; intro p.
    rewrite CC.PackageSet.mem_ofList, filter_In, R.SOpt.elements_in,
      CC.PackageSet.mem_spec.
    split; [intros [_ H]; exact H | intro H; split; [exact (Hs _ H) | exact H]].
  Qed.

  Definition liftableBy (J : CC.Inst) (I' : C.Inst) : bool :=
    forallb (fun l => negb (coreOK I' l) || ccOK J (decodeList l))
      (sublists (C.PackageSet.elements (C.inst_real I'))) &&
    forallb (fun l => negb (ccOK J l) ||
        coreOK I' (C.PackageSet.elements
                     (R.coreResolution J (CC.PackageSet.ofList l))))
      (sublists (CC.PackageSet.elements (CC.inst_real J))).

  Lemma liftableBy_spec : forall J I', liftableBy J I' = true ->
      AsL.Sound J I' /\ AsL.Complete J I'.
  Proof.
    intros J I' H; unfold liftableBy in H.
    apply andb_true_iff in H; destruct H as [Hc Hs].
    rewrite forallb_forall in Hc, Hs; split.
    - intros S HS.
      assert (Hsub : CC.PackageSet.Subset S (CC.inst_real J))
        by (destruct HS as [[H _ _ _] _]; exact H).
      set (l := filter (fun p => CC.PackageSet.mem p S)
                  (CC.PackageSet.elements (CC.inst_real J))).
      assert (El : CC.PackageSet.ofList l = S)
        by exact (ofList_filter_CC _ _ Hsub).
      rewrite <- El in HS |- *.
      specialize (Hs l (filter_sublists _ _)); apply orb_true_iff in Hs.
      destruct Hs as [Hs | Hs];
        [apply negb_true_iff in Hs; apply ccOK_spec in HS; congruence |].
      apply coreOK_spec in Hs.
      assert (E : forall X, C.PackageSet.ofList (C.PackageSet.elements X) = X).
      { intro X; apply C.PackageSet.ext; intro p.
        rewrite C.PackageSet.mem_ofList, R.SOtp.elements_in; reflexivity. }
      rewrite E in Hs; exact Hs.
    - intros S' HS'.
      assert (Hsub : C.PackageSet.Subset S' (C.inst_real I'))
        by (destruct HS' as [H _ _ _]; exact H).
      set (l := filter (fun p => C.PackageSet.mem p S')
                  (C.PackageSet.elements (C.inst_real I'))).
      assert (El : C.PackageSet.ofList l = S')
        by exact (ofList_filter_C _ _ Hsub).
      rewrite <- El in HS' |- *.
      specialize (Hc l (filter_sublists _ _)); apply orb_true_iff in Hc.
      destruct Hc as [Hc | Hc];
        [apply negb_true_iff in Hc; apply coreOK_spec in HS'; congruence |].
      apply ccOK_spec in Hc.
      change (CC.AsReduction.decode J (C.PackageSet.ofList l)) with
        (R.conflictClassResolution (C.PackageSet.ofList l)).
      rewrite decode_ofList; exact Hc.
  Qed.

  Lemma hypOK_spec : forall x I', hypOK I' = true -> NatCC.StructuralHyp x I'.
  Proof.
    intros x [R' D' r] H; unfold hypOK in H;
      cbn [C.inst_real C.inst_deps C.inst_root] in H.
    apply andb_true_iff in H; destruct H as [Hr Hd]; split;
      cbn [C.inst_real C.inst_deps C.inst_root].
    - intros k n E; subst r; discriminate Hr.
    - intros q k ws Hq He; apply R.Lifting.SOtdd.elements_in in He.
      rewrite forallb_forall in Hd; specialize (Hd _ He); cbv beta iota in Hd.
      apply C.PackageSet.mem_spec in Hq; rewrite Hq in Hd; cbn [negb orb] in Hd.
      destruct q as [[n | k'] [v | n']]; cbn [NatCC.ClassEdgeOK];
        unfold edgeOK in Hd; try exact I; [| discriminate Hd].
      intros m Hm Hc; rewrite forallb_forall in Hd.
      apply R.Lifting.SOvv.elements_in in Hm; specialize (Hd _ Hm).
      apply C.PackageSet.mem_spec in Hc; unfold kp in Hd; rewrite Hc in Hd.
      apply Nat.eqb_eq; exact Hd.
  Qed.

  (* Inside StructuralHyp: (c) and (c'), which the reduction never makes. *)
  Theorem ccC_hyp : NatCC.StructuralHyp (1, 10) ccC.
  Proof. apply hypOK_spec; reflexivity. Qed.
  Theorem ccE_hyp : NatCC.StructuralHyp (1, 10) ccE.
  Proof. apply hypOK_spec; reflexivity. Qed.

  (* (h) is liftable and outside StructuralHyp, and this lift is not
     complete on it. *)
  Theorem ccH_liftable : AsL.Liftable (1, 1) ccH.
  Proof.
    exists ccH_witness; split; [reflexivity |].
    apply liftableBy_spec; vm_compute; reflexivity.
  Qed.

  Theorem ccH_not_hyp : ~ NatCC.StructuralHyp (1, 1) ccH.
  Proof.
    intros [_ H].
    assert (E : 2 = 1).
    { refine (H (o 1 1) 0 (cvs [R.Version.Name 2]) _ _ 2 _ _);
        first [apply C.PackageSet.mem_spec | apply C.DependencyRel.mem_spec
              | apply C.VSet.mem_spec]; vm_compute; reflexivity. }
    discriminate E.
  Qed.

  Theorem ccH_lift_incomplete : ~ AsL.Complete (NatCC.lift (1, 1) ccH) ccH.
  Proof.
    intro Hc.
    specialize (Hc _ (proj1 (coreOK_spec ccH [o 1 1; kp 0 2; o 2 1])
                        eq_refl)).
    change (CC.AsReduction.IsResolution (NatCC.lift (1, 1) ccH)
              (R.conflictClassResolution
                 (C.PackageSet.ofList [o 1 1; kp 0 2; o 2 1]))) in Hc.
    rewrite decode_ofList in Hc; apply ccOK_spec in Hc.
    vm_compute in Hc; discriminate Hc.
  Qed.

  (* (p2), (p3): both liftable, both with the root StructuralHyp's first
     part asks for, and differing only in which member needs (4,1).  Every
     lift complete on p2 has {(1,1), (2,1)} as a resolution, and none
     sound on p3 has. *)
  Theorem p2_liftable : AsL.Liftable (1, 1) p2.
  Proof.
    exists (pWitness 2 3); split; [reflexivity |].
    apply liftableBy_spec; vm_compute; reflexivity.
  Qed.

  Theorem p3_liftable : AsL.Liftable (1, 1) p3.
  Proof.
    exists (pWitness 3 2); split; [reflexivity |].
    apply liftableBy_spec; vm_compute; reflexivity.
  Qed.

  Theorem p2_forces : forall J, AsL.Complete J p2 ->
      CC.IsResolution J (CC.PackageSet.ofList [(1, 1); (2, 1)]).
  Proof.
    intros J HJ.
    specialize (HJ _ (proj1 (coreOK_spec p2 [o 1 1; kp 0 2; o 2 1])
                        eq_refl)).
    change (CC.AsReduction.IsResolution J
              (R.conflictClassResolution
                 (C.PackageSet.ofList [o 1 1; kp 0 2; o 2 1]))) in HJ.
    rewrite decode_ofList in HJ; exact HJ.
  Qed.

  Theorem p3_forbids : forall J, AsL.Sound J p3 ->
      ~ CC.IsResolution J (CC.PackageSet.ofList [(1, 1); (2, 1)]).
  Proof.
    intros J HJ HR; destruct (HJ _ HR) as [_ _ Hdep _].
    destruct (Hdep (o 2 1)) with (n := R.Name.Orig 4)
      (vs := cvs [R.Version.Orig 1]) as [w [_ Hw]].
    - apply NatCC.mem_encode; left; exists 2, 1; split; [| reflexivity].
      apply CC.PackageSet.mem_ofList; right; left; reflexivity.
    - apply C.DependencyRel.mem_spec; vm_compute; reflexivity.
    - apply NatCC.mem_encode in Hw.
      destruct Hw as [[n [v [Hp E]]] | [n [v [k [_ [_ E]]]]]];
        unfold NatCC.orig, NatCC.clsPkg in E; [| discriminate E].
      injection E as <- _; apply CC.PackageSet.mem_ofList in Hp.
      destruct Hp as [E | [E | []]]; discriminate E.
  Qed.
End Liftability.
