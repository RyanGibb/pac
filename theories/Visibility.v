From Stdlib Require Import MSets MSetProperties Lia.
From PackageCalculus Require Import Prelude Core Concurrent.
From PackageCalculus Require Signatures.

Create HintDb cmp_vis.
Create Rewrite HintDb cmp_vis.

Module Visibility (N V : UsualOrderedType).
  Module Concurrent := Concurrent N V V.
  Module Source := Concurrent.Source.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.
  Module ParentElt := Concurrent.ParentElt.
  Module ParentRel := Concurrent.ParentRel.

  Module PublicDependencyElt := PairUOT Package N.
  Module PublicDependencyRel := FSetUOT PublicDependencyElt.

  Definition Priv (D : Source.DependencyRel.t) (pub : PublicDependencyRel.t)
      (p : Package.t) : Prop :=
    exists (n : N.t) (vs : VSet.t),
      Source.DependencyRel.In (p, (n, vs)) D /\
        ~ PublicDependencyRel.In (p, n) pub.

  Lemma not_priv_pub : forall D pub p (n : N.t) (vs : VSet.t),
      ~ Priv D pub p -> Source.DependencyRel.In (p, (n, vs)) D ->
        PublicDependencyRel.In (p, n) pub.
  Proof.
    intros D pub p n vs Hnp HD.
    destruct (PublicDependencyRel.mem (p, n) pub) eqn:Hm;
      [apply PublicDependencyRel.mem_spec; exact Hm | exfalso].
    apply Hnp; exists n, vs; split; [exact HD |].
    intro Hin; apply PublicDependencyRel.mem_spec in Hin; congruence.
  Qed.

  Definition IsOrigin (D : Source.DependencyRel.t) (pub : PublicDependencyRel.t)
      (r : Package.t)
      (S : PackageSet.t) (q : Package.t) : Prop :=
    q = r \/ (PackageSet.In q S /\ Priv D pub q).

  Lemma isOrigin_mem : forall D pub r S q,
      IsOrigin D pub r S q -> PackageSet.In r S -> PackageSet.In q S.
  Proof. intros D pub r S q [-> | [Hq _]] Hr; [exact Hr | exact Hq]. Qed.

  Inductive InSub (pub : PublicDependencyRel.t) (pi : ParentRel.t)
      (p : Package.t)
    : Package.t -> Prop :=
  | Self : InSub pub pi p p
  | Children : forall (n : N.t) (v : V.t),
      ParentRel.In ((n, v), p) pi -> InSub pub pi p (n, v)
  | PublicPropagation : forall (q : Package.t) (n : N.t) (v : V.t),
      InSub pub pi p q -> ParentRel.In ((n, v), q) pi ->
      PublicDependencyRel.In (q, n) pub -> InSub pub pi p (n, v).

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : Source.DependencyRel.t
    ; inst_pub : PublicDependencyRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) (pi : ParentRel.t) :
      Prop :=
    { res_concurrent :
        Concurrent.IsResolution
          (Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
             (inst_root I)) S pi
    ; res_version_visibility :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (v v' : V.t),
          InSub (inst_pub I) pi p (n, v) -> InSub (inst_pub I) pi p (n, v') ->
          v = v' }.

  Definition OriginVisibility (I : Inst) (S : PackageSet.t) (pi : ParentRel.t)
      : Prop :=
    forall p, PackageSet.In p S ->
      exists q, IsOrigin (inst_deps I) (inst_pub I) (inst_root I) S q /\
        InSub (inst_pub I) pi q p.

  Module SOpp := SetOps ParentElt Package ParentRel PackageSet.
  Module SOppp := SetOps Package Package PackageSet PackageSet.

  Definition children (pi : ParentRel.t) (p : Package.t) : PackageSet.t :=
    SOpp.filterMap
      (fun '(q, p') => if Package.eq_dec p' p then Some q else None) pi.

  Lemma mem_children : forall pi p q,
      PackageSet.In q (children pi p) <-> ParentRel.In (q, p) pi.
  Proof.
    intros pi p q; unfold children; rewrite SOpp.mem_filterMap.
    split.
    - intros [[q' p'] [He Hc]]; cbn beta iota in Hc.
      destruct (Package.eq_dec p' p); [mem_destruct; exact He | discriminate].
    - intro H; exists (q, p); split; [exact H | cbn beta iota].
      apply dec_refl.
  Qed.

  Definition pubChildren (pub : PublicDependencyRel.t) (pi : ParentRel.t)
      (p : Package.t)
      : PackageSet.t :=
    SOpp.filterMap (fun '(q, p') =>
        if Package.eq_dec p' p
        then if PublicDependencyRel.mem (p, fst q) pub then Some q else None
        else None)
      pi.

  Lemma mem_pubChildren : forall pub pi p n v,
      PackageSet.In (n, v) (pubChildren pub pi p) <->
      ParentRel.In ((n, v), p) pi /\ PublicDependencyRel.In (p, n) pub.
  Proof.
    intros pub pi p n v; unfold pubChildren; rewrite SOpp.mem_filterMap.
    split.
    - intros [[q' p'] [He Hc]]; cbn beta iota in Hc.
      destruct (Package.eq_dec p' p) as [-> |]; [| discriminate].
      destruct (PublicDependencyRel.mem (p, fst q') pub) eqn:Hm;
        [| discriminate].
      mem_destruct; split;
        [exact He | apply PublicDependencyRel.mem_spec; exact Hm].
    - intros [He Hm]; exists ((n, v), p); split;
        [exact He | cbn beta iota; cbn [fst]].
      apply PublicDependencyRel.mem_spec in Hm; rewrite dec_refl, Hm;
        reflexivity.
  Qed.

  Definition subBase (pi : ParentRel.t) (q : Package.t) : PackageSet.t :=
    PackageSet.add q (children pi q).

  Lemma mem_subBase : forall pi q p,
      PackageSet.In p (subBase pi q) <-> p = q \/ ParentRel.In (p, q) pi.
  Proof.
    intros pi q p; unfold subBase.
    rewrite SOppp.add_in, mem_children; reflexivity.
  Qed.

  Definition subStep (pub : PublicDependencyRel.t) (pi : ParentRel.t)
      (acc : PackageSet.t)
      : PackageSet.t :=
    PackageSet.union acc (SOppp.unionMap (pubChildren pub pi) acc).

  Lemma mem_subStep : forall pub pi acc n v,
      PackageSet.In (n, v) (subStep pub pi acc) <->
      PackageSet.In (n, v) acc \/
      (exists q, PackageSet.In q acc /\ ParentRel.In ((n, v), q) pi /\
         PublicDependencyRel.In (q, n) pub).
  Proof.
    intros pub pi acc n v; unfold subStep.
    rewrite PackageSet.union_spec, SOppp.mem_unionMap.
    apply or_iff_compat_l; split.
    - intros [q [Hq Hc]]; apply mem_pubChildren in Hc.
      exists q; split; [exact Hq | exact Hc].
    - intros [q [Hq [He Hm]]]; exists q; split; [exact Hq |].
      apply mem_pubChildren; split; [exact He | exact Hm].
  Qed.

  Lemma subStep_incl : forall pub pi acc,
      PackageSet.Subset acc (subStep pub pi acc).
  Proof.
    intros pub pi acc [n v] Hc; apply mem_subStep; left; exact Hc.
  Qed.

  (* Saturation by a fixed number of rounds rather than well-founded
     recursion: the completeness witness has to test membership of the least
     set InSub describes, and every witness in this development computes. *)
  Fixpoint subIter (pub : PublicDependencyRel.t) (pi : ParentRel.t) (fuel : nat)
      (acc : PackageSet.t) : PackageSet.t :=
    match fuel with
    | O => acc
    | S k => subIter pub pi k (subStep pub pi acc)
    end.

  Lemma subIter_incl : forall pub pi fuel acc,
      PackageSet.Subset acc (subIter pub pi fuel acc).
  Proof.
    intros pub pi fuel; induction fuel as [| k IH]; intros acc p Hp.
    - exact Hp.
    - apply IH, subStep_incl; exact Hp.
  Qed.

  Lemma subIter_fix : forall pub pi fuel acc,
      subStep pub pi acc = acc -> subIter pub pi fuel acc = acc.
  Proof.
    intros pub pi fuel; induction fuel as [| k IH]; intros acc H;
      [reflexivity | simpl; rewrite H; apply IH; exact H].
  Qed.

  Lemma subIter_sound : forall pub pi (P : Package.t -> Prop),
      (forall (q : Package.t) (n : N.t) (v : V.t),
         P q -> ParentRel.In ((n, v), q) pi ->
           PublicDependencyRel.In (q, n) pub ->
         P (n, v)) ->
      forall fuel acc,
        (forall q, PackageSet.In q acc -> P q) ->
        forall q, PackageSet.In q (subIter pub pi fuel acc) -> P q.
  Proof.
    intros pub pi P Hstep fuel; induction fuel as [| k IH];
      intros acc Hacc q Hc.
    - exact (Hacc q Hc).
    - apply (IH (subStep pub pi acc)); [| exact Hc].
      intros [m u] Hc'; apply mem_subStep in Hc'.
      destruct Hc' as [Hc' | [p [Hp [He Hm]]]]; [exact (Hacc _ Hc') |].
      exact (Hstep p m u (Hacc p Hp) He Hm).
  Qed.

  (* The saturation never leaves q and the tails of pi, so that set's
     cardinal bounds how many rounds can each add an element. *)
  Definition subUniverse (pi : ParentRel.t) (q : Package.t) : PackageSet.t :=
    PackageSet.add q (SOpp.map fst pi).

  Lemma mem_subUniverse_tail : forall pi q p' p,
      ParentRel.In (p', p) pi -> PackageSet.In p' (subUniverse pi q).
  Proof.
    intros pi q p' p H; unfold subUniverse; apply SOppp.add_in; right.
    apply SOpp.mem_map; exists (p', p); split; [exact H | reflexivity].
  Qed.

  Lemma subBase_universe : forall pi q,
      PackageSet.Subset (subBase pi q) (subUniverse pi q).
  Proof.
    intros pi q p Hp; apply mem_subBase in Hp.
    destruct Hp as [-> | He];
      [apply SOppp.add_in; left; reflexivity
      | exact (mem_subUniverse_tail pi q p q He)].
  Qed.

  Lemma subStep_universe : forall pub pi q acc,
      PackageSet.Subset acc (subUniverse pi q) ->
      PackageSet.Subset (subStep pub pi acc) (subUniverse pi q).
  Proof.
    intros pub pi q acc Hacc [n v] Hc; apply mem_subStep in Hc.
    destruct Hc as [Hc | [p [_ [He _]]]];
      [exact (Hacc _ Hc) | exact (mem_subUniverse_tail pi q (n, v) p He)].
  Qed.

  Lemma subIter_universe : forall pub pi q fuel acc,
      PackageSet.Subset acc (subUniverse pi q) ->
      PackageSet.Subset (subIter pub pi fuel acc) (subUniverse pi q).
  Proof.
    intros pub pi q fuel; induction fuel as [| k IH]; intros acc Hacc.
    - exact Hacc.
    - apply IH, subStep_universe; exact Hacc.
  Qed.

  Module PackageSetProperties :=
    MSetProperties.WPropertiesOn Package PackageSet.

  Lemma subIter_grow : forall pub pi fuel acc,
      subStep pub pi (subIter pub pi fuel acc) = subIter pub pi fuel acc \/
      PackageSet.cardinal acc + fuel <=
        PackageSet.cardinal (subIter pub pi fuel acc).
  Proof.
    intros pub pi fuel; induction fuel as [| k IH]; intro acc.
    - right; simpl; lia.
    - destruct (PackageSet.is_empty
        (PackageSet.diff (subStep pub pi acc) acc)) eqn:He.
      + assert (Hfix : subStep pub pi acc = acc).
        { apply PackageSet.ext; intro p; split; [| apply subStep_incl].
          intro Hp; destruct (PackageSet.mem p acc) eqn:Hm;
            [apply PackageSet.mem_spec; exact Hm | exfalso].
          rewrite PackageSet.is_empty_spec in He.
          apply (He p), PackageSet.diff_spec; split; [exact Hp |].
          intro Hc; rewrite <- PackageSet.mem_spec in Hc; congruence. }
        left; simpl; rewrite Hfix, (subIter_fix pub pi k acc Hfix); exact Hfix.
      + destruct (PackageSet.choose_nonempty _ He) as [p Hp].
        apply PackageSet.diff_spec in Hp; destruct Hp as [Hp1 Hp2].
        pose proof (PackageSetProperties.subset_cardinal_lt
                      (subStep_incl pub pi acc) Hp1 Hp2) as Hlt.
        simpl; destruct (IH (subStep pub pi acc)) as [E | Hc];
          [left; exact E | right; lia].
  Qed.

  Definition sub (pub : PublicDependencyRel.t) (pi : ParentRel.t)
      (q : Package.t) : PackageSet.t :=
    subIter pub pi (PackageSet.cardinal (subUniverse pi q)) (subBase pi q).

  Lemma sub_fix : forall pub pi q, subStep pub pi (sub pub pi q) = sub pub pi q.
  Proof.
    intros pub pi q; unfold sub.
    destruct (subIter_grow pub pi (PackageSet.cardinal (subUniverse pi q))
                (subBase pi q)) as [E | Hc]; [exact E | exfalso].
    assert (Hle : PackageSet.cardinal
                    (subIter pub pi (PackageSet.cardinal (subUniverse pi q))
                       (subBase pi q)) <=
                  PackageSet.cardinal (subUniverse pi q))
      by (apply PackageSetProperties.subset_cardinal, subIter_universe,
            subBase_universe).
    assert (Hpos : 1 <= PackageSet.cardinal (subBase pi q)).
    { destruct (PackageSet.cardinal (subBase pi q)) eqn:Hcb; [| lia].
      exfalso.
      assert (PackageSet.Empty (subBase pi q)) as Hemp
        by (apply PackageSetProperties.cardinal_inv_1; exact Hcb).
      apply (Hemp q), mem_subBase; left; reflexivity. }
    lia.
  Qed.

  Lemma mem_sub : forall pub pi q p,
      PackageSet.In p (sub pub pi q) <-> InSub pub pi q p.
  Proof.
    intros pub pi q p; split.
    - unfold sub; apply subIter_sound.
      + intros p' m u Hp He Hm.
        exact (PublicPropagation pub pi q p' m u Hp He Hm).
      + intros [n v] Hc'; apply mem_subBase in Hc'.
        destruct Hc' as [-> | He];
          [apply Self | exact (Children pub pi q n v He)].
    - intro H; induction H as [| n v He | p' m u H IH He Hm].
      + unfold sub; apply subIter_incl, mem_subBase; left; reflexivity.
      + unfold sub; apply subIter_incl, mem_subBase; right; exact He.
      + assert (Hin : PackageSet.In (m, u) (subStep pub pi (sub pub pi q))).
        { apply mem_subStep; right.
          exists p'; split; [exact IH | split; [exact He | exact Hm]]. }
        rewrite sub_fix in Hin; exact Hin.
  Qed.

  Module Reduction.
    Module PackageEqb := UOTEqb Package.

    Definition privb (D : Source.DependencyRel.t) (pub : PublicDependencyRel.t)
        (p : Package.t) : bool :=
      Source.DependencyRel.exists_ (fun '(q, (n, _)) =>
          andb (PackageEqb.eqb q p) (negb (PublicDependencyRel.mem (p, n) pub)))
        D.

    Lemma privb_iff : forall D pub p, privb D pub p = true <-> Priv D pub p.
    Proof.
      intros D pub p; unfold privb, Priv.
      rewrite Source.DependencyRel.exists_spec'.
      split.
      - intros [[q [n vs]] [He Hb]]; cbn beta iota in Hb.
        apply Bool.andb_true_iff in Hb; destruct Hb as [H1 H2].
        apply PackageEqb.eqb_true_iff in H1 as ->.
        exists n, vs; split; [exact He |].
        apply Bool.negb_true_iff in H2.
        intro Hin; apply PublicDependencyRel.mem_spec in Hin; congruence.
      - intros [n [vs [He Hn]]]; exists (p, (n, vs)); split; [exact He |].
        cbn beta iota; apply Bool.andb_true_iff; split;
          [apply PackageEqb.eqb_refl |].
        apply Bool.negb_true_iff, Bool.not_true_iff_false.
        intro Hm; apply Hn, PublicDependencyRel.mem_spec; exact Hm.
    Qed.

    Definition Carried (pub : PublicDependencyRel.t) (q : Package.t)
        (p : Package.t) (m : N.t)
        : Prop :=
      PublicDependencyRel.In (p, m) pub \/ p = q.

    Definition carriedb (pub : PublicDependencyRel.t) (q : Package.t)
        (p : Package.t) (m : N.t)
        : bool :=
      orb (PublicDependencyRel.mem (p, m) pub) (PackageEqb.eqb p q).

    Lemma carriedb_iff : forall pub q p m,
        carriedb pub q p m = true <-> Carried pub q p m.
    Proof.
      intros pub q p m; unfold carriedb, Carried.
      rewrite Bool.orb_true_iff, PublicDependencyRel.mem_spec,
        PackageEqb.eqb_true_iff;
        reflexivity.
    Qed.

    Definition isOriginb (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t) (r : Package.t)
        (S : PackageSet.t) (q : Package.t) : bool :=
      orb (PackageEqb.eqb q r) (andb (PackageSet.mem q S) (privb D pub q)).

    Lemma isOriginb_iff : forall D pub r S q,
        isOriginb D pub r S q = true <-> IsOrigin D pub r S q.
    Proof.
      intros D pub r S q; unfold isOriginb, IsOrigin.
      rewrite Bool.orb_true_iff, Bool.andb_true_iff, PackageEqb.eqb_true_iff,
        PackageSet.mem_spec, privb_iff; reflexivity.
    Qed.

    Definition origins (I : Inst) : PackageSet.t :=
      PackageSet.add (inst_root I)
        (PackageSet.filter (privb (inst_deps I) (inst_pub I)) (inst_real I)).

    Lemma mem_origins : forall I q,
        PackageSet.In q (origins I) <->
        q = inst_root I \/
        (PackageSet.In q (inst_real I) /\ Priv (inst_deps I) (inst_pub I) q).
    Proof.
      intros I q; unfold origins.
      rewrite SOppp.add_in, PackageSet.filter_spec', privb_iff; reflexivity.
    Qed.

    Module OccurrenceName := PairUOT N Package.
    Module IntermediateNameTail := TripleUOT V N Package.
    Module IntermediateName := PairUOT N IntermediateNameTail.
    Module AgreementName := TripleUOT N V N.
    Module OccurrenceNameFacts := UOTCompareFacts OccurrenceName.
    Module IntermediateNameFacts := UOTCompareFacts IntermediateName.
    Module AgreementNameFacts := UOTCompareFacts AgreementName.
    Module NFacts := UOTCompareFacts N.
    #[local] Hint Rewrite OccurrenceNameFacts.compare_eq_iff
      IntermediateNameFacts.compare_eq_iff
      AgreementNameFacts.compare_eq_iff NFacts.compare_eq_iff : cmp_vis.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_vis.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_vis.
    #[local] Hint Extern 1 =>
      cmp_by OccurrenceNameFacts.compare_antisym : cmp_vis.
    #[local] Hint Extern 1 =>
      cmp_by IntermediateNameFacts.compare_antisym : cmp_vis.
    #[local] Hint Extern 1 =>
      cmp_by AgreementNameFacts.compare_antisym : cmp_vis.
    #[local] Hint Extern 1 =>
      cmp_by OccurrenceNameFacts.compare_lt_trans : cmp_vis.
    #[local] Hint Extern 1 =>
      cmp_by IntermediateNameFacts.compare_lt_trans : cmp_vis.
    #[local] Hint Extern 1 =>
      cmp_by AgreementNameFacts.compare_lt_trans : cmp_vis.

    (* Orig is a name the reduction never produces: another ecosystem's
       name, entering the core. *)
    Module ReducedN.
      Inductive name : Type :=
      | Orig (n : N.t)
      | Occurrence (n : N.t) (q : Package.t)
      | Intermediate (n : N.t) (v : V.t) (m : N.t) (q : Package.t)
      | Agreement (n : N.t) (v : V.t) (m : N.t).
      Definition t := name.

      Definition rank (x : t) : nat :=
        match x with
        | Orig _ => 0
        | Occurrence _ _ => 1
        | Intermediate _ _ _ _ => 2
        | Agreement _ _ _ => 3
        end.

      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq =>
            match x, y with
            | Orig n1, Orig n2 => N.compare n1 n2
            | Occurrence n1 q1, Occurrence n2 q2 =>
                OccurrenceName.compare (n1, q1) (n2, q2)
            | Intermediate n1 v1 m1 q1, Intermediate n2 v2 m2 q2 =>
                IntermediateName.compare (n1, (v1, (m1, q1)))
                  (n2, (v2, (m2, q2)))
            | Agreement n1 v1 m1, Agreement n2 v2 m2 =>
                AgreementName.compare (n1, (v1, m1)) (n2, (v2, m2))
            | _, _ => Eq
            end
        | c => c
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_vis. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_vis. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_vis. Qed.
    End ReducedN.

    Module ReducedN_OT := UOTFromCompare ReducedN.
    Module Reduced := Core ReducedN_OT V.

    Module SOvv := SetOps V V VSet Reduced.VSet.
    (* Module application is generative, so the core's version sets are a
       fresh type even though the versions in them are the same. *)
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
        SOvv.map (fun v => v) vs.

    Lemma mem_embedVS : forall vs v, Reduced.VSet.In v (embedVS vs) <->
        VSet.In v vs.
    Proof.
      intros vs v; unfold embedVS; rewrite SOvv.mem_map.
      split; [intros [u [Hu ->]]; exact Hu |].
      intro H; exists v; split; [exact H | reflexivity].
    Qed.

    Definition embedRoot (r : Package.t) : Reduced.Package.t :=
      (ReducedN.Occurrence (fst r) r, snd r).

    Module SOptp :=
      SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition reduceRealOccurrence (R : PackageSet.t) (origins : PackageSet.t)
        : Reduced.PackageSet.t :=
      SOptp.unionMap (fun '(n, v) =>
          SOptp.map (fun q => (ReducedN.Occurrence n q, v)) origins)
        R.

    Module SOdtp :=
      SetOps Source.DependencyElt Reduced.Package Source.DependencyRel
      Reduced.PackageSet.
    Module SOvtp := SetOps V Reduced.Package VSet Reduced.PackageSet.
    Definition reduceRealIntermediate (D : Source.DependencyRel.t)
        (origins : PackageSet.t)
        : Reduced.PackageSet.t :=
      SOdtp.unionMap (fun '((n, v), (m, vs)) =>
          SOptp.unionMap (fun q =>
              SOvtp.map (fun u => (ReducedN.Intermediate n v m q, u)) vs)
            origins)
        D.

    Definition reduceRealAgreement (D : Source.DependencyRel.t) :
        Reduced.PackageSet.t :=
      SOdtp.unionMap (fun '((n, v), (m, vs)) =>
          SOvtp.map (fun u => (ReducedN.Agreement n v m, u)) vs)
        D.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (reduceRealOccurrence (inst_real I) (origins I))
        (Reduced.PackageSet.union
           (reduceRealIntermediate (inst_deps I) (origins I))
           (reduceRealAgreement (inst_deps I))).

    Module SOptd :=
      SetOps Package Reduced.DependencyElt PackageSet Reduced.DependencyRel.
    Definition reduceDepsSelf (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (origins : PackageSet.t) : Reduced.DependencyRel.t :=
      SOptd.unionMap (fun '(n, v) =>
          SOptd.filterMap (fun q =>
              if andb (privb D pub (n, v)) (negb (PackageEqb.eqb q (n, v)))
              then Some ((ReducedN.Occurrence n q, v),
                         (ReducedN.Occurrence n (n, v),
                          Reduced.VSet.singleton v))
              else None)
            origins)
        R.

    Module SOdtd :=
      SetOps Source.DependencyElt Reduced.DependencyElt Source.DependencyRel
      Reduced.DependencyRel.
    Definition reduceDepsOccurrenceToIntermediate (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (origins : PackageSet.t) : Reduced.DependencyRel.t :=
      SOdtd.unionMap (fun '((n, v), (m, vs)) =>
          SOptd.filterMap (fun q =>
              if carriedb pub q (n, v) m
              then Some ((ReducedN.Occurrence n q, v),
                         (ReducedN.Intermediate n v m q, embedVS vs))
              else None)
            origins)
        D.

    Module SOvtd := SetOps V Reduced.DependencyElt VSet Reduced.DependencyRel.
    Definition reduceDepsIntermediateToOccurrence (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (origins : PackageSet.t) : Reduced.DependencyRel.t :=
      SOdtd.unionMap (fun '((n, v), (m, vs)) =>
          SOptd.unionMap (fun q =>
              if carriedb pub q (n, v) m
              then SOvtd.map (fun u =>
                       ((ReducedN.Intermediate n v m q, u),
                        (ReducedN.Occurrence m q, Reduced.VSet.singleton u)))
                     vs
              else Reduced.DependencyRel.empty)
            origins)
        D.

    Definition reduceDepsIntermediateToAgreement (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (origins : PackageSet.t) : Reduced.DependencyRel.t :=
      SOdtd.unionMap (fun '((n, v), (m, vs)) =>
          SOptd.unionMap (fun q =>
              if carriedb pub q (n, v) m
              then SOvtd.map (fun u =>
                       ((ReducedN.Intermediate n v m q, u),
                        (ReducedN.Agreement n v m, Reduced.VSet.singleton u)))
                     vs
              else Reduced.DependencyRel.empty)
            origins)
        D.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union
        (reduceDepsSelf (inst_real I) (inst_deps I) (inst_pub I) (origins I))
        (Reduced.DependencyRel.union
           (reduceDepsOccurrenceToIntermediate (inst_deps I) (inst_pub I)
              (origins I))
           (Reduced.DependencyRel.union
              (reduceDepsIntermediateToOccurrence (inst_deps I) (inst_pub I)
                 (origins I))
              (reduceDepsIntermediateToAgreement (inst_deps I) (inst_pub I)
                 (origins I)))).

    Lemma mem_reduceRealOccurrence : forall R origins p,
        Reduced.PackageSet.In p (reduceRealOccurrence R origins) <->
        exists n v q, PackageSet.In (n, v) R /\ PackageSet.In q origins /\
          p = (ReducedN.Occurrence n q, v).
    Proof.
      intros R origins p; unfold reduceRealOccurrence.
      rewrite SOptp.mem_unionMap.
      split.
      - intros [[n v] [HR Hh]]; cbn beta iota in Hh.
        apply SOptp.mem_map in Hh; destruct Hh as [q [Hq ->]].
        exists n, v, q; auto.
      - intros (n & v & q & HR & Hq & ->).
        exists (n, v); split; [exact HR | cbn beta iota].
        apply SOptp.mem_map; exists q; auto.
    Qed.

    Lemma mem_reduceRealIntermediate : forall D origins p,
        Reduced.PackageSet.In p (reduceRealIntermediate D origins) <->
        exists n v m vs q u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\
            PackageSet.In q origins /\
          VSet.In u vs /\ p = (ReducedN.Intermediate n v m q, u).
    Proof.
      intros D origins p; unfold reduceRealIntermediate.
      rewrite SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOptp.mem_unionMap in Hh; destruct Hh as [q [Hq Hh]].
        apply SOvtp.mem_map in Hh; destruct Hh as [u [Hu ->]].
        exists n, v, m, vs, q, u; auto.
      - intros (n & v & m & vs & q & u & HD & Hq & Hu & ->).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOptp.mem_unionMap; exists q; split; [exact Hq |].
        apply SOvtp.mem_map; exists u; auto.
    Qed.

    Lemma mem_reduceRealAgreement : forall D p,
        Reduced.PackageSet.In p (reduceRealAgreement D) <->
        exists n v m vs u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\ VSet.In u vs /\
          p = (ReducedN.Agreement n v m, u).
    Proof.
      intros D p; unfold reduceRealAgreement; rewrite SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOvtp.mem_map in Hh; destruct Hh as [u [Hu ->]].
        exists n, v, m, vs, u; auto.
      - intros (n & v & m & vs & u & HD & Hu & ->).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOvtp.mem_map; exists u; auto.
    Qed.

    (* The name of an element fixes which of the three parts it is from, so
       inversion discards the other two. *)
    Inductive RealSpec (I : Inst) : Reduced.Package.t -> Prop :=
    | RealOccurrence : forall n v q,
        PackageSet.In (n, v) (inst_real I) -> PackageSet.In q (origins I) ->
        RealSpec I (ReducedN.Occurrence n q, v)
    | RealIntermediate : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> VSet.In u vs ->
        RealSpec I (ReducedN.Intermediate n v m q, u)
    | RealAgreement : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        VSet.In u vs ->
        RealSpec I (ReducedN.Agreement n v m, u).

    Lemma mem_reduceReal : forall I p,
        Reduced.PackageSet.In p (reduceReal I) <-> RealSpec I p.
    Proof.
      intros I p; unfold reduceReal.
      rewrite !Reduced.PackageSet.union_spec, mem_reduceRealOccurrence,
        mem_reduceRealIntermediate, mem_reduceRealAgreement.
      split.
      - intros [H | [H | H]]; mem_destruct; econstructor; eassumption.
      - destruct 1 as [n v q | n v m vs q u | n v m vs u].
        + left; exists n, v, q; auto.
        + right; left; exists n, v, m, vs, q, u; auto.
        + right; right; exists n, v, m, vs, u; auto.
    Qed.

    Lemma mem_reduceDepsSelf : forall R D pub origins y,
        Reduced.DependencyRel.In y (reduceDepsSelf R D pub origins) <->
        exists n v q, PackageSet.In (n, v) R /\ PackageSet.In q origins /\
          Priv D pub (n, v) /\ q <> (n, v) /\
          y = ((ReducedN.Occurrence n q, v),
               (ReducedN.Occurrence n (n, v), Reduced.VSet.singleton v)).
    Proof.
      intros R D pub origins y; unfold reduceDepsSelf.
      rewrite SOptd.mem_unionMap.
      split.
      - intros [[n v] [HR Hh]]; cbn beta iota in Hh.
        apply SOptd.mem_filterMap_if in Hh; destruct Hh as [q [Hq [Hb ->]]].
        cbn beta in Hb; rewrite Bool.andb_true_iff, Bool.negb_true_iff,
          PackageEqb.eqb_false_iff, privb_iff in Hb.
        destruct Hb; exists n, v, q; auto.
      - intros (n & v & q & HR & Hq & Hpriv & Hne & ->).
        exists (n, v); split; [exact HR | cbn beta iota].
        apply SOptd.mem_filterMap_if; exists q; cbn beta.
        rewrite Bool.andb_true_iff, Bool.negb_true_iff,
          PackageEqb.eqb_false_iff,
          privb_iff; auto.
    Qed.

    Lemma mem_reduceDepsOccurrenceToIntermediate : forall D pub origins y,
        Reduced.DependencyRel.In y
          (reduceDepsOccurrenceToIntermediate D pub origins) <->
        exists n v m vs q,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\
            PackageSet.In q origins /\
          Carried pub q (n, v) m /\
          y = ((ReducedN.Occurrence n q, v),
               (ReducedN.Intermediate n v m q, embedVS vs)).
    Proof.
      intros D pub origins y; unfold reduceDepsOccurrenceToIntermediate.
      rewrite SOdtd.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOptd.mem_filterMap_if in Hh; destruct Hh as [q [Hq [Hb ->]]].
        apply carriedb_iff in Hb; exists n, v, m, vs, q; auto.
      - intros (n & v & m & vs & q & HD & Hq & Hc & ->).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOptd.mem_filterMap_if; exists q; cbn beta.
        rewrite carriedb_iff; auto.
    Qed.

    Lemma mem_reduceDepsIntermediateToOccurrence : forall D pub origins y,
        Reduced.DependencyRel.In y
          (reduceDepsIntermediateToOccurrence D pub origins) <->
        exists n v m vs q u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\
            PackageSet.In q origins /\
          Carried pub q (n, v) m /\ VSet.In u vs /\
          y = ((ReducedN.Intermediate n v m q, u),
               (ReducedN.Occurrence m q, Reduced.VSet.singleton u)).
    Proof.
      intros D pub origins y; unfold reduceDepsIntermediateToOccurrence.
      rewrite SOdtd.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOptd.mem_unionMap_if in Hh; destruct Hh as [q [Hq [Hb Hh]]].
        apply SOvtd.mem_map in Hh; destruct Hh as [u [Hu ->]].
        apply carriedb_iff in Hb; exists n, v, m, vs, q, u; auto.
      - intros (n & v & m & vs & q & u & HD & Hq & Hc & Hu & ->).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOptd.mem_unionMap_if; exists q; cbn beta.
        rewrite carriedb_iff, SOvtd.mem_map; eauto.
    Qed.

    Lemma mem_reduceDepsIntermediateToAgreement : forall D pub origins y,
        Reduced.DependencyRel.In y
          (reduceDepsIntermediateToAgreement D pub origins) <->
        exists n v m vs q u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\
            PackageSet.In q origins /\
          Carried pub q (n, v) m /\ VSet.In u vs /\
          y = ((ReducedN.Intermediate n v m q, u),
               (ReducedN.Agreement n v m, Reduced.VSet.singleton u)).
    Proof.
      intros D pub origins y; unfold reduceDepsIntermediateToAgreement.
      rewrite SOdtd.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOptd.mem_unionMap_if in Hh; destruct Hh as [q [Hq [Hb Hh]]].
        apply SOvtd.mem_map in Hh; destruct Hh as [u [Hu ->]].
        apply carriedb_iff in Hb; exists n, v, m, vs, q, u; auto.
      - intros (n & v & m & vs & q & u & HD & Hq & Hc & Hu & ->).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOptd.mem_unionMap_if; exists q; cbn beta.
        rewrite carriedb_iff, SOvtd.mem_map; eauto.
    Qed.

    (* An edge's depender's name and dependee name together fix which of
       the four parts it is from, so inversion discards the others. *)
    Inductive DepsSpec (I : Inst) : Reduced.DependencyElt.t -> Prop :=
    | DepsSelf : forall n v q,
        PackageSet.In (n, v) (inst_real I) -> PackageSet.In q (origins I) ->
        Priv (inst_deps I) (inst_pub I) (n, v) -> q <> (n, v) ->
        DepsSpec I
          ((ReducedN.Occurrence n q, v),
           (ReducedN.Occurrence n (n, v), Reduced.VSet.singleton v))
    | DepsOccurrenceToIntermediate : forall n v m vs q,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> Carried (inst_pub I) q (n, v) m ->
        DepsSpec I
          ((ReducedN.Occurrence n q, v),
           (ReducedN.Intermediate n v m q, embedVS vs))
    | DepsIntermediateToOccurrence : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> Carried (inst_pub I) q (n, v) m ->
        VSet.In u vs ->
        DepsSpec I
          ((ReducedN.Intermediate n v m q, u),
           (ReducedN.Occurrence m q, Reduced.VSet.singleton u))
    | DepsIntermediateToAgreement : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> Carried (inst_pub I) q (n, v) m ->
        VSet.In u vs ->
        DepsSpec I
          ((ReducedN.Intermediate n v m q, u),
           (ReducedN.Agreement n v m, Reduced.VSet.singleton u)).

    Lemma mem_reduceDeps : forall I y,
        Reduced.DependencyRel.In y (reduceDeps I) <-> DepsSpec I y.
    Proof.
      intros I y; unfold reduceDeps.
      rewrite !Reduced.DependencyRel.union_spec, mem_reduceDepsSelf,
        mem_reduceDepsOccurrenceToIntermediate,
        mem_reduceDepsIntermediateToOccurrence,
        mem_reduceDepsIntermediateToAgreement.
      split.
      - intros [H | [H | [H | H]]]; mem_destruct; econstructor; eassumption.
      - destruct 1 as [n v q | n v m vs q | n v m vs q u | n v m vs q u].
        + left; exists n, v, q; auto.
        + right; left; exists n, v, m, vs, q; auto.
        + right; right; left; exists n, v, m, vs, q, u; auto.
        + right; right; right; exists n, v, m, vs, q, u; auto.
    Qed.

    Lemma occurrence_mem_reduceReal : forall I n v q,
        Reduced.PackageSet.In (ReducedN.Occurrence n q, v) (reduceReal I) ->
        PackageSet.In (n, v) (inst_real I) /\ PackageSet.In q (origins I).
    Proof.
      intros I n v q H; apply mem_reduceReal in H.
      inversion H; subst; auto.
    Qed.

    Lemma mem_reduceDeps_self : forall I n v q,
        PackageSet.In (n, v) (inst_real I) -> PackageSet.In q (origins I) ->
        Priv (inst_deps I) (inst_pub I) (n, v) -> q <> (n, v) ->
        Reduced.DependencyRel.In ((ReducedN.Occurrence n q, v),
                     (ReducedN.Occurrence n (n, v), Reduced.VSet.singleton v))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps; constructor; assumption. Qed.

    Lemma mem_reduceDeps_occurrence2intermediate : forall I n v m vs q,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> Carried (inst_pub I) q (n, v) m ->
        Reduced.DependencyRel.In ((ReducedN.Occurrence n q, v),
                     (ReducedN.Intermediate n v m q, embedVS vs))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps; constructor; assumption. Qed.

    Lemma mem_reduceDeps_intermediate2occurrence :
        forall I n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> Carried (inst_pub I) q (n, v) m ->
        VSet.In u vs ->
        Reduced.DependencyRel.In ((ReducedN.Intermediate n v m q, u),
                     (ReducedN.Occurrence m q, Reduced.VSet.singleton u))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps; econstructor; eassumption. Qed.

    Lemma mem_reduceDeps_intermediate2agreement : forall I n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> Carried (inst_pub I) q (n, v) m ->
        VSet.In u vs ->
        Reduced.DependencyRel.In ((ReducedN.Intermediate n v m q, u),
                     (ReducedN.Agreement n v m, Reduced.VSet.singleton u))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps; econstructor; eassumption. Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedRoot (inst_root I)).

    Definition visibilityResolution (I : Inst) (S : Reduced.PackageSet.t) :
        PackageSet.t :=
      SOppp.filterExists
        (fun '(n, v) q => Reduced.PackageSet.mem (ReducedN.Occurrence n q, v) S)
        (origins I) (inst_real I).

    Lemma mem_visibilityResolution : forall I S n v,
        PackageSet.In (n, v) (visibilityResolution I S) <->
        PackageSet.In (n, v) (inst_real I) /\
        (exists q, PackageSet.In q (origins I) /\
           Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S).
    Proof.
      intros I S n v; unfold visibilityResolution.
      rewrite SOppp.mem_filterExists.
      apply and_iff_compat_l; split;
        (intros [q [Hq Hm]]; exists q; split;
         [exact Hq | apply Reduced.PackageSet.mem_spec; exact Hm]).
    Qed.

    Lemma occurrence_mem_visibilityResolution : forall I S n v q,
        Reduced.PackageSet.Subset S (reduceReal I) ->
        Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S ->
        PackageSet.In (n, v) (visibilityResolution I S).
    Proof.
      intros I S n v q Hsub Hocc.
      destruct (occurrence_mem_reduceReal I n v q (Hsub _ Hocc))
        as [HR Hq].
      apply mem_visibilityResolution; split; [exact HR |].
      exists q; split; [exact Hq | exact Hocc].
    Qed.

    Definition parentGuardb (I : Inst) (S : Reduced.PackageSet.t) (n : N.t)
        (v : V.t) (m : N.t) (u : V.t) : bool :=
      andb (Reduced.PackageSet.mem (ReducedN.Agreement n v m, u) S)
        (PackageSet.mem (n, v) (visibilityResolution I S)).

    Lemma parentGuardb_iff : forall I S n v m u,
        parentGuardb I S n v m u = true <->
        Reduced.PackageSet.In (ReducedN.Agreement n v m, u) S /\
        PackageSet.In (n, v) (visibilityResolution I S).
    Proof.
      intros I S n v m u; unfold parentGuardb.
      rewrite Bool.andb_true_iff, Reduced.PackageSet.mem_spec,
        PackageSet.mem_spec;
        reflexivity.
    Qed.

    Module SOdpp := Concurrent.Reduction.SOdpp.
    Module SOvpp := Concurrent.Reduction.SOvpp.
    Definition parents (I : Inst) (S : Reduced.PackageSet.t) : ParentRel.t :=
      SOdpp.unionMap (fun '((n, v), (m, vs)) =>
          SOvpp.filterMap (fun u =>
              if parentGuardb I S n v m u
              then Some ((m, u), (n, v))
              else None)
            vs)
        (inst_deps I).

    Lemma mem_parents : forall I S m u n v,
        ParentRel.In ((m, u), (n, v)) (parents I S) <->
        exists vs, Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) /\
          VSet.In u vs /\
          PackageSet.In (n, v) (visibilityResolution I S) /\
          Reduced.PackageSet.In (ReducedN.Agreement n v m, u) S.
    Proof.
      intros I S m u n v; unfold parents; rewrite SOdpp.mem_unionMap.
      split.
      - intros [[[n' v'] [m' vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOvpp.mem_filterMap_if in Hh; destruct Hh as [u' [Hu [Hb E]]].
        injection E as <- <- <- <-.
        apply parentGuardb_iff in Hb; destruct Hb.
        exists vs; auto.
      - intros (vs & HD & Hu & Hnv & Hagr).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOvpp.mem_filterMap_if; exists u; cbn beta.
        rewrite parentGuardb_iff; auto.
    Qed.

    Lemma occurrence_step : forall I S (n : N.t) (v : V.t) (m : N.t)
        (vs : VSet.t) (q : Package.t),
        Reduced.IsResolution (reduce I) S ->
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) ->
        Carried (inst_pub I) q (n, v) m ->
        Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S ->
        exists u, VSet.In u vs /\
          Reduced.PackageSet.In (ReducedN.Intermediate n v m q, u) S /\
          Reduced.PackageSet.In (ReducedN.Agreement n v m, u) S /\
          Reduced.PackageSet.In (ReducedN.Occurrence m q, u) S.
    Proof.
      intros I S n v m vs q Hres HD Hq Hc Hocc.
      destruct Hres as [Hsub Hroot Hdc Huniq].
      destruct (Hdc _ Hocc _ _
                  (mem_reduceDeps_occurrence2intermediate I n v m vs q
                     HD Hq Hc))
        as [u [Hu HintS]].
      apply mem_embedVS in Hu.
      destruct (Hdc _ HintS _ _
                  (mem_reduceDeps_intermediate2agreement I n v m vs q u
                     HD Hq Hc Hu))
        as [w1 [Hw1 HagrS]].
      apply SOvv.singleton_in in Hw1; subst w1.
      destruct (Hdc _ HintS _ _
                  (mem_reduceDeps_intermediate2occurrence I n v m vs q u
                     HD Hq Hc Hu))
        as [w2 [Hw2 HoccS]].
      apply SOvv.singleton_in in Hw2; subst w2.
      exists u; repeat split; assumption.
    Qed.

    Lemma occurrence_step_at : forall I S (n : N.t) (v : V.t)
        (m : N.t) (vs : VSet.t) (q : Package.t) (u : V.t),
        Reduced.IsResolution (reduce I) S ->
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) ->
        Carried (inst_pub I) q (n, v) m ->
        Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S ->
        Reduced.PackageSet.In (ReducedN.Agreement n v m, u) S ->
        VSet.In u vs /\ Reduced.PackageSet.In (ReducedN.Occurrence m q, u) S.
    Proof.
      intros I S n v m vs q u Hres HD Hq Hc Hocc Hagr.
      destruct (occurrence_step I S n v m vs q Hres HD Hq Hc Hocc)
        as [u' [Hu' [_ [Hagr' Hocc']]]].
      destruct Hres as [_ _ _ Huniq].
      assert (u' = u) as -> by exact (Huniq _ _ _ Hagr' Hagr).
      split; [exact Hu' | exact Hocc'].
    Qed.

    Lemma self_occurrence :
        forall I S (n : N.t) (v : V.t) (q : Package.t),
        Reduced.IsResolution (reduce I) S ->
        PackageSet.In (n, v) (inst_real I) -> PackageSet.In q (origins I) ->
        Priv (inst_deps I) (inst_pub I) (n, v) ->
        Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S ->
        Reduced.PackageSet.In (ReducedN.Occurrence n (n, v), v) S.
    Proof.
      intros I S n v q Hres HR Hq Hpriv Hocc.
      destruct (Package.eq_dec q (n, v)) as [-> | NE]; [exact Hocc |].
      destruct Hres as [Hsub Hroot Hdc Huniq].
      destruct (Hdc _ Hocc _ _
                  (mem_reduceDeps_self I n v q HR Hq Hpriv NE))
        as [w [Hw HwS]].
      apply SOvv.singleton_in in Hw; subst w; exact HwS.
    Qed.

    Lemma base_occurrence : forall I S (n : N.t) (v : V.t),
        Reduced.IsResolution (reduce I) S ->
        PackageSet.In (n, v) (visibilityResolution I S) ->
        exists q, PackageSet.In q (origins I) /\
          Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S /\
          (forall (m : N.t) (vs : VSet.t),
             Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
               Carried (inst_pub I) q (n, v) m).
    Proof.
      intros I S n v Hres Hp.
      apply mem_visibilityResolution in Hp.
      destruct Hp as [HR [q0 [Hq Hocc]]].
      destruct (privb (inst_deps I) (inst_pub I) (n, v)) eqn:Hpb.
      - apply privb_iff in Hpb.
        exists (n, v); split;
          [apply mem_origins; right; split; assumption |].
        split;
          [exact (self_occurrence I S n v q0 Hres HR Hq Hpb Hocc) |].
        intros m vs _; right; reflexivity.
      - exists q0; split; [exact Hq | split; [exact Hocc |]].
        intros m vs HD; left.
        apply (not_priv_pub (inst_deps I) (inst_pub I) (n, v) m vs);
          [| exact HD].
        intro Hpr; apply privb_iff in Hpr; congruence.
    Qed.

    Lemma inSub_occurrence : forall I S (n : N.t) (v : V.t)
        (q : Package.t) (m : N.t) (u : V.t),
        Reduced.IsResolution (reduce I) S ->
        PackageSet.In q (origins I) ->
        Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S ->
        (forall (o : N.t) (vs : VSet.t),
           Source.DependencyRel.In ((n, v), (o, vs)) (inst_deps I) ->
             Carried (inst_pub I) q (n, v) o) ->
        InSub (inst_pub I) (parents I S) (n, v) (m, u) ->
        Reduced.PackageSet.In (ReducedN.Occurrence m q, u) S.
    Proof.
      intros I S n v q m0 u0 Hres Hq Hocc Htr Hins.
      enough (H : forall p, InSub (inst_pub I) (parents I S) (n, v) p ->
                  Reduced.PackageSet.In (ReducedN.Occurrence (fst p) q, snd p)
                    S)
        by exact (H (m0, u0) Hins).
      clear m0 u0 Hins; intros p Hins.
      induction Hins as [| m u He | p' m u Hp IH He Hm].
      - exact Hocc.
      - apply mem_parents in He.
        destruct He as (vs2 & HD & _ & _ & Hagr).
        exact (proj2 (occurrence_step_at I S n v m vs2 q u Hres HD
                        Hq (Htr m vs2 HD) Hocc Hagr)).
      - destruct p' as [n' v'].
        apply mem_parents in He.
        destruct He as (vs2 & HD & _ & _ & Hagr).
        exact (proj2 (occurrence_step_at I S n' v' m vs2 q u Hres HD
                        Hq (or_introl Hm) IH Hagr)).
    Qed.

    Theorem visibility_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (visibilityResolution I S) (parents I S).
    Proof.
      intros I S Hres.
      pose proof Hres as Hres0.
      destruct Hres0 as [Hsub Hroot Hdc Huniq].
      constructor.
      - constructor.
        + intros [n v] Hp; apply mem_visibilityResolution in Hp.
          exact (proj1 Hp).
        + destruct I as [R D pub [n_r v_r]].
          exact (occurrence_mem_visibilityResolution _ S n_r v_r (n_r, v_r)
                   Hsub Hroot).
        + intros [n v] Hp m vs HD.
          destruct (base_occurrence I S n v Hres Hp)
            as [q [Hq [Hocc Htr]]].
          destruct (occurrence_step I S n v m vs q Hres HD Hq
                      (Htr m vs HD) Hocc) as [u [Hu [_ [Hagr Hcp]]]].
          exists u; split; [exact Hu | split].
          * exact (occurrence_mem_visibilityResolution I S m u q
                     Hsub Hcp).
          * apply mem_parents.
            exists vs; repeat split; assumption.
        + intros m u u' [n v] H1 H2.
          apply mem_parents in H1, H2.
          destruct H1 as (vs & _ & _ & _ & Hagr).
          destruct H2 as (vs' & _ & _ & _ & Hagr').
          exact (Huniq _ _ _ Hagr Hagr').
        + intros n v v' _ _ Hne; exact Hne.
        + intros [m u] [n v] Hcp; apply mem_parents in Hcp.
          destruct Hcp as (vs & HD & Hu & Hnv & Hagr).
          split; [| exact Hnv].
          destruct (base_occurrence I S n v Hres Hnv)
            as [q [Hq [Hocc Htr]]].
          destruct (occurrence_step_at I S n v m vs q u Hres HD Hq
                      (Htr m vs HD) Hocc Hagr) as [_ Hcp2].
          exact (occurrence_mem_visibilityResolution I S m u q
                   Hsub Hcp2).
      - intros [n' v''] Hp n v v' Hv Hv'.
        destruct (base_occurrence I S n' v'' Hres Hp)
          as [q [Hq [Hocc Htr]]].
        assert (H1 : Reduced.PackageSet.In (ReducedN.Occurrence n q, v) S)
          by exact (inSub_occurrence I S n' v'' q n v Hres Hq Hocc
                      Htr Hv).
        assert (H2 : Reduced.PackageSet.In (ReducedN.Occurrence n q, v') S)
          by exact (inSub_occurrence I S n' v'' q n v' Hres Hq Hocc
                      Htr Hv').
        exact (Huniq _ _ _ H1 H2).
    Qed.

    Definition edgeb (pi : ParentRel.t) (n : N.t) (v : V.t) (m : N.t)
        (u : V.t) : bool :=
      ParentRel.mem ((m, u), (n, v)) pi.

    Lemma edgeb_iff : forall pi n v m u,
        edgeb pi n v m u = true <-> ParentRel.In ((m, u), (n, v)) pi.
    Proof.
      intros pi n v m u; unfold edgeb.
      rewrite ParentRel.mem_spec; reflexivity.
    Qed.

    Definition coreResolutionOccurrence (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) (S : PackageSet.t) (pi : ParentRel.t)
          (origins : PackageSet.t)
        : Reduced.PackageSet.t :=
      SOptp.unionMap (fun '(n, v) =>
          SOptp.filterMap (fun q =>
              if andb (isOriginb D pub r S q)
                   (PackageSet.mem (n, v) (sub pub pi q))
              then Some (ReducedN.Occurrence n q, v)
              else None)
            origins)
        S.

    Definition coreResolutionIntermediate (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) (S : PackageSet.t) (pi : ParentRel.t)
          (origins : PackageSet.t)
        : Reduced.PackageSet.t :=
      SOdtp.unionMap (fun '((n, v), (m, vs)) =>
          SOptp.unionMap (fun q =>
              if andb (isOriginb D pub r S q)
                   (andb (PackageSet.mem (n, v) (sub pub pi q))
                      (carriedb pub q (n, v) m))
              then SOvtp.filterMap (fun u =>
                       if edgeb pi n v m u
                       then Some (ReducedN.Intermediate n v m q, u)
                       else None)
                     vs
              else Reduced.PackageSet.empty)
            origins)
        D.

    Definition coreResolutionAgreement (D : Source.DependencyRel.t)
        (S : PackageSet.t)
        (pi : ParentRel.t) : Reduced.PackageSet.t :=
      SOdtp.unionMap (fun '((n, v), (m, vs)) =>
          if PackageSet.mem (n, v) S
          then SOvtp.filterMap (fun u =>
                   if edgeb pi n v m u
                   then Some (ReducedN.Agreement n v m, u)
                   else None)
                 vs
          else Reduced.PackageSet.empty)
        D.

    Definition coreResolution (I : Inst) (S : PackageSet.t)
        (pi : ParentRel.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union
        (coreResolutionOccurrence (inst_deps I) (inst_pub I) (inst_root I) S
           pi (origins I))
        (Reduced.PackageSet.union
           (coreResolutionIntermediate (inst_deps I) (inst_pub I)
              (inst_root I) S pi (origins I))
           (coreResolutionAgreement (inst_deps I) S pi)).

    Lemma mem_coreResolutionOccurrence : forall D pub r S pi origins p,
        Reduced.PackageSet.In p
          (coreResolutionOccurrence D pub r S pi origins) <->
        exists n v q, PackageSet.In (n, v) S /\ PackageSet.In q origins /\
          IsOrigin D pub r S q /\ InSub pub pi q (n, v) /\
          p = (ReducedN.Occurrence n q, v).
    Proof.
      intros D pub r S pi origins p; unfold coreResolutionOccurrence.
      rewrite SOptp.mem_unionMap.
      split.
      - intros [[n v] [HS Hh]]; cbn beta iota in Hh.
        apply SOptp.mem_filterMap_if in Hh; destruct Hh as [q [Hq [Hb ->]]].
        cbn beta in Hb; rewrite Bool.andb_true_iff, isOriginb_iff,
          PackageSet.mem_spec, mem_sub in Hb.
        destruct Hb; exists n, v, q; auto.
      - intros (n & v & q & HS & Hq & Ho & Hins & ->).
        exists (n, v); split; [exact HS | cbn beta iota].
        apply SOptp.mem_filterMap_if; exists q; cbn beta.
        rewrite Bool.andb_true_iff, isOriginb_iff, PackageSet.mem_spec, mem_sub;
          auto.
    Qed.

    Lemma mem_coreResolutionIntermediate : forall D pub r S pi origins p,
        Reduced.PackageSet.In p
          (coreResolutionIntermediate D pub r S pi origins) <->
        exists n v m vs q u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\
            PackageSet.In q origins /\
          VSet.In u vs /\ IsOrigin D pub r S q /\ InSub pub pi q (n, v) /\
          Carried pub q (n, v) m /\ ParentRel.In ((m, u), (n, v)) pi /\
          p = (ReducedN.Intermediate n v m q, u).
    Proof.
      intros D pub r S pi origins p; unfold coreResolutionIntermediate.
      rewrite SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOptp.mem_unionMap_if in Hh; destruct Hh as [q [Hq [Hb Hh]]].
        apply SOvtp.mem_filterMap_if in Hh; destruct Hh as [u [Hu [Hp ->]]].
        cbn beta in Hb, Hp; rewrite edgeb_iff in Hp.
        rewrite !Bool.andb_true_iff, isOriginb_iff,
          PackageSet.mem_spec, mem_sub,
          carriedb_iff in Hb.
        destruct Hb as (Ho & Hins & Hc); exists n, v, m, vs, q, u; auto 10.
      - intros (n & v & m & vs & q & u & HD & Hq & Hu & Ho & Hins & Hc & Hpi
                & ->).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOptp.mem_unionMap_if; exists q; cbn beta.
        rewrite !Bool.andb_true_iff, isOriginb_iff,
          PackageSet.mem_spec, mem_sub,
          carriedb_iff.
        split; [exact Hq | split; [auto |]].
        apply SOvtp.mem_filterMap_if; exists u; cbn beta.
        rewrite edgeb_iff; auto.
    Qed.

    Lemma mem_coreResolutionAgreement : forall D S pi p,
        Reduced.PackageSet.In p (coreResolutionAgreement D S pi) <->
        exists n v m vs u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\ VSet.In u vs /\
          PackageSet.In (n, v) S /\ ParentRel.In ((m, u), (n, v)) pi /\
          p = (ReducedN.Agreement n v m, u).
    Proof.
      intros D S pi p; unfold coreResolutionAgreement.
      rewrite SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HD Hh]]; cbn beta iota in Hh.
        apply SOptp.in_if_empty in Hh; destruct Hh as [Hs Hh].
        apply SOvtp.mem_filterMap_if in Hh; destruct Hh as [u [Hu [Hp ->]]].
        apply PackageSet.mem_spec in Hs; apply edgeb_iff in Hp.
        exists n, v, m, vs, u; auto.
      - intros (n & v & m & vs & u & HD & Hu & HS & Hpi & ->).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOptp.in_if_empty; rewrite PackageSet.mem_spec; split;
          [exact HS |].
        apply SOvtp.mem_filterMap_if; exists u; cbn beta.
        rewrite edgeb_iff; auto.
    Qed.

    Inductive CoreSpec (I : Inst) (S : PackageSet.t) (pi : ParentRel.t) :
        Reduced.Package.t -> Prop :=
    | CoreOccurrence : forall n v q,
        PackageSet.In (n, v) S -> PackageSet.In q (origins I) ->
        IsOrigin (inst_deps I) (inst_pub I) (inst_root I) S q ->
        InSub (inst_pub I) pi q (n, v) ->
        CoreSpec I S pi (ReducedN.Occurrence n q, v)
    | CoreIntermediate : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In q (origins I) -> VSet.In u vs ->
        IsOrigin (inst_deps I) (inst_pub I) (inst_root I) S q ->
        InSub (inst_pub I) pi q (n, v) ->
        Carried (inst_pub I) q (n, v) m -> ParentRel.In ((m, u), (n, v)) pi ->
        CoreSpec I S pi (ReducedN.Intermediate n v m q, u)
    | CoreAgreement : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        VSet.In u vs -> PackageSet.In (n, v) S ->
        ParentRel.In ((m, u), (n, v)) pi ->
        CoreSpec I S pi (ReducedN.Agreement n v m, u).

    Lemma mem_coreResolution : forall I S pi p,
        Reduced.PackageSet.In p (coreResolution I S pi) <->
        CoreSpec I S pi p.
    Proof.
      intros I S pi p; unfold coreResolution.
      rewrite !Reduced.PackageSet.union_spec, mem_coreResolutionOccurrence,
        mem_coreResolutionIntermediate, mem_coreResolutionAgreement.
      split.
      - intros [H | [H | H]]; mem_destruct; econstructor; eassumption.
      - destruct 1 as [n v q | n v m vs q u | n v m vs u].
        + left; exists n, v, q; auto.
        + right; left; exists n, v, m, vs, q, u; auto 10.
        + right; right; exists n, v, m, vs, u; auto.
    Qed.

    Theorem visibility_completeness :
      forall I (S : PackageSet.t) (pi : ParentRel.t),
        IsResolution I S pi ->
        Reduced.IsResolution (reduce I) (coreResolution I S pi).
    Proof.
      intros I S pi Hres.
      destruct Hres as [Hconc Hvv].
      destruct Hconc as [Hsub Hroot Hpc Hpif Hvg Hps].
      cbn [Concurrent.inst_real Concurrent.inst_deps Concurrent.inst_gran
        Concurrent.inst_root] in *.
      unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p Hp; apply mem_coreResolution in Hp; apply mem_reduceReal.
        destruct Hp; econstructor; try apply Hsub; eassumption.
      - destruct I as [R D pub [n_r v_r]]; unfold embedRoot;
          cbn [inst_root fst snd].
        apply mem_coreResolution; constructor;
          [exact Hroot | apply mem_origins; left; reflexivity
          | left; reflexivity | apply Self].
      - intros p Hp; apply mem_coreResolution in Hp.
        destruct Hp as [n v q HS Hq Ho Hins
                       | n v m vs q u HD Hq Hu Ho Hins Hc Hpi
                       | n v m vs u HD Hu HS Hpi];
          intros o us Hd; apply mem_reduceDeps in Hd.
        + inversion Hd as [n1 v1 q1 HR1 Hq1 Hpriv1 Hne1
                          | n1 v1 m1 vs1 q1 HD1 Hq1 Hc1 | |]; subst.
          * eexists; split; [apply SOvv.singleton_in; reflexivity |].
            apply mem_coreResolution; constructor;
              [exact HS | apply mem_origins; right; split; assumption
              | right; split; assumption | apply Self].
          * destruct (Hpc _ HS _ _ HD1) as [u [Hu [HmS Hpi]]].
            exists u; split; [apply mem_embedVS; exact Hu |].
            apply mem_coreResolution; econstructor; eassumption.
        + inversion Hd as [| | n1 v1 m1 vs1 q1 u1 HD1 Hq1 Hc1 Hu1
                          | n1 v1 m1 vs1 q1 u1 HD1 Hq1 Hc1 Hu1]; subst;
            (eexists; split; [apply SOvv.singleton_in; reflexivity |]);
            apply mem_coreResolution.
          * constructor; [exact (proj1 (Hps _ _ Hpi)) | exact Hq | exact Ho |].
            destruct Hc as [Hpub | <-];
              [ eapply PublicPropagation; eassumption
              | apply Children; exact Hpi ].
          * econstructor;
              [exact HD1 | exact Hu1 | exact (proj2 (Hps _ _ Hpi)) | exact Hpi].
        + inversion Hd.
      - intros n w1 w2 H1 H2.
        apply mem_coreResolution in H1; apply mem_coreResolution in H2.
        inversion H1 as [n1 v1 q1 HS1 _ Ho1 Hins1
                        | n1 v1 m1 vs1 q1 u1 HD1 _ Hu1 _ _ _ Hpi1
                        | n1 v1 m1 vs1 u1 HD1 Hu1 _ Hpi1]; subst;
          inversion H2 as [n2 v2 q2 HS2 _ Ho2 Hins2
                          | n2 v2 m2 vs2 q2 u2 HD2 _ Hu2 _ _ _ Hpi2
                          | n2 v2 m2 vs2 u2 HD2 Hu2 _ Hpi2]; subst;
          [exact (Hvv _ (isOrigin_mem _ _ _ S _ Ho1 Hroot) _ _ _
                    Hins1 Hins2) | |].
        all: exact (Hpif _ _ _ _ Hpi1 Hpi2).
    Qed.

    Lemma visibilityResolution_coreResolution_iff : forall I S pi,
        IsResolution I S pi ->
        forall p,
          PackageSet.In p (visibilityResolution I (coreResolution I S pi))
          <-> PackageSet.In p S /\
              exists q, IsOrigin (inst_deps I) (inst_pub I) (inst_root I) S q /\
                InSub (inst_pub I) pi q p.
    Proof.
      intros I S pi [[Hsub _ _ _ _ _] _] [n v].
      rewrite mem_visibilityResolution; split.
      - intros [_ [q [_ Hocc]]]; apply mem_coreResolution in Hocc.
        inversion Hocc; subst.
        split; [assumption | eexists; split; eassumption].
      - intros [HS [q [Ho Hins]]]; split; [exact (Hsub _ HS) |].
        assert (Hq : PackageSet.In q (origins I)).
        { apply mem_origins.
          destruct Ho as [-> | [HqS Hpriv]]; [left; reflexivity | right].
          split; [exact (Hsub _ HqS) | exact Hpriv]. }
        exists q; split; [exact Hq |].
        apply mem_coreResolution; constructor; assumption.
    Qed.

    Lemma parents_coreResolution_iff : forall I S pi,
        IsResolution I S pi ->
        forall m u n v,
          ParentRel.In ((m, u), (n, v)) (parents I (coreResolution I S pi))
          <-> ParentRel.In ((m, u), (n, v)) pi /\
              (exists vs,
                 Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) /\
                 VSet.In u vs) /\
              exists q, IsOrigin (inst_deps I) (inst_pub I) (inst_root I) S q /\
                InSub (inst_pub I) pi q (n, v).
    Proof.
      intros I S pi Hres m u n v.
      assert (Hdec := visibilityResolution_coreResolution_iff I S pi
                        Hres (n, v)).
      destruct Hres as [[_ _ _ _ _ Hps] _].
      rewrite mem_parents; split.
      - intros (vs & HD & Hu & Hnv & Hagr).
        apply Hdec in Hnv; destruct Hnv as [_ Hvis].
        apply mem_coreResolution in Hagr.
        split; [inversion Hagr; assumption |].
        split; [exists vs; split; assumption | exact Hvis].
      - intros [Hpi [(vs & HD & Hu) Hvis]].
        destruct (Hps _ _ Hpi) as [_ HnS].
        exists vs.
        split; [exact HD |]; split; [exact Hu |].
        split; [apply Hdec; split; assumption |].
        apply mem_coreResolution; exact (CoreAgreement I S pi
                                           n v m vs u HD Hu HnS Hpi).
    Qed.

    Theorem visibility_retraction : forall I S pi,
        IsResolution I S pi -> OriginVisibility I S pi ->
        Concurrent.ParentDependency
          (Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
             (inst_root I)) pi ->
        visibilityResolution I (coreResolution I S pi) = S /\
        parents I (coreResolution I S pi) = pi.
    Proof.
      intros I S pi Hres Hvis Hdep; split.
      - apply PackageSet.ext; intro p.
        rewrite (visibilityResolution_coreResolution_iff I S pi Hres).
        split; [intros [H _]; exact H | intro H; exact (conj H (Hvis p H))].
      - apply ParentRel.ext; intros [[m u] [n v]].
        rewrite (parents_coreResolution_iff I S pi Hres).
        split; [intros [H _]; exact H | intro H].
        split; [exact H | split; [exact (Hdep _ _ _ _ H) | apply Hvis]].
        exact (proj2 (Concurrent.res_parent_subset _ _ _
                        (res_concurrent _ _ _ Hres) _ _ H)).
    Qed.

    Module Locality.
      Module PackageSetFibred := FibredRel N V Package PackageSet.
      Module DependencyRelFibred :=
        FibredLabelledRel Package N VSet.AsUOT Source.DependencyElt
          Source.DependencyRel.
      Module PublicDependencyRelFibred :=
        FibredRel Package N PublicDependencyElt PublicDependencyRel.

      Lemma Priv_block : forall D D' pub pub' (p : Package.t),
          Source.DependencyRel.Subset (DependencyRelFibred.tailFibre D p) D' ->
          Source.DependencyRel.Subset D' D ->
          PublicDependencyRel.Subset
            (PublicDependencyRelFibred.tailFibre pub p) pub' ->
          PublicDependencyRel.Subset pub' pub ->
          (Priv D' pub' p <-> Priv D pub p).
      Proof.
        intros D D' pub pub' p HDl HDr Hpl Hpr; split.
        - intros [n [vs [He Hn]]]; exists n, vs; split; [exact (HDr _ He) |].
          intro Hin; apply Hn, Hpl, PublicDependencyRelFibred.mem_tailFibre.
          split; [exact Hin | reflexivity].
        - intros [n [vs [He Hn]]]; exists n, vs; split.
          + apply HDl, DependencyRelFibred.mem_tailFibre; split;
              [exact He | reflexivity].
          + intro Hin; exact (Hn (Hpr _ Hin)).
      Qed.

      Lemma priv_tailFibre : forall D pub (p : Package.t),
          Priv (DependencyRelFibred.tailFibre D p)
            (PublicDependencyRelFibred.tailFibre pub p) p <->
          Priv D pub p.
      Proof.
        intros D pub p; apply Priv_block.
        - intros y Hy; exact Hy.
        - apply DependencyRelFibred.tailFibre_subset.
        - intros y Hy; exact Hy.
        - apply PublicDependencyRelFibred.tailFibre_subset.
      Qed.

      Lemma carried_tailFibre : forall pub (q p : Package.t) (m : N.t),
          Carried (PublicDependencyRelFibred.tailFibre pub p) q p m <->
            Carried pub q p m.
      Proof.
        intros pub q p m; unfold Carried.
        rewrite PublicDependencyRelFibred.mem_tailFibre.
        split; [intros [[Hin _] | ->] | intros [Hin | ->]];
          [left; exact Hin | right; reflexivity
           | left; split; [exact Hin | reflexivity] | right; reflexivity].
      Qed.

      Definition depRange (D : Source.DependencyRel.t) (p : Package.t)
          (m : N.t) : VSet.t :=
        Source.Merge.SOdv.unionMap (fun '(_, (_, vs)) => vs)
          (DependencyRelFibred.endsFibre D p m).

      Lemma mem_depRange : forall D (p : Package.t) (m : N.t) (u : V.t),
          VSet.In u (depRange D p m) <->
          exists vs, Source.DependencyRel.In (p, (m, vs)) D /\ VSet.In u vs.
      Proof.
        intros D p m u; unfold depRange; rewrite Source.Merge.SOdv.mem_unionMap.
        split.
        - intros [[p' [m1 vs]] [He Hu]]; cbn beta iota in Hu.
          apply DependencyRelFibred.mem_endsFibre in He;
            destruct He as [HD [-> ->]].
          exists vs; split; [exact HD | exact Hu].
        - intros [vs [HD Hu]]; exists (p, (m, vs)); split; [| exact Hu].
          apply DependencyRelFibred.mem_endsFibre;
            split; [exact HD | split; reflexivity].
      Qed.

      Lemma reduceDeps_dependee_potentialOrigin :
        forall I (p : Reduced.Package.t) (o : ReducedN.t) (vs' : Reduced.VSet.t)
               (q : Package.t),
          Reduced.DependencyRel.In (p, (o, vs')) (reduceDeps I) ->
          (exists n : N.t, o = ReducedN.Occurrence n q) \/
          (exists (n : N.t) (v : V.t) (m : N.t),
              o = ReducedN.Intermediate n v m q) ->
          PackageSet.In q (origins I).
      Proof.
        intros I p o vs' q Hin Hname; apply mem_reduceDeps in Hin.
        inversion Hin; subst;
          destruct Hname as [[n2 Hn] | [n2 [v2 [m2 Hn]]]];
          try discriminate Hn; injection Hn; intros; subst;
          first [assumption
                | apply mem_origins; right; split; assumption].
      Qed.

      Definition occurrenceSubInst (I : Inst) (n : N.t) (q : Package.t) :
          Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := Source.DependencyRel.empty
         ; inst_pub := PublicDependencyRel.empty
         ; inst_root := q |}.

      Definition occurrencePkgSubInst (I : Inst) (p q : Package.t) : Inst :=
        {| inst_real := PackageSet.singleton p
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_pub := PublicDependencyRelFibred.tailFibre (inst_pub I) p
         ; inst_root := q |}.

      Definition intermediateSubInst (I : Inst) (n : N.t) (v : V.t)
          (m : N.t) (q : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.endsFibre (inst_deps I) (n, v) m
         ; inst_pub := PublicDependencyRel.empty
         ; inst_root := q |}.

      Definition intermediatePkgSubInst (I : Inst) (p q : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_pub := PublicDependencyRelFibred.tailFibre (inst_pub I) p
         ; inst_root := q |}.

      Definition agreementSubInst (I : Inst) (n : N.t) (v : V.t) (m : N.t) :
          Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.endsFibre (inst_deps I) (n, v) m
         ; inst_pub := PublicDependencyRel.empty
         ; inst_root := inst_root I |}.

      Theorem versions_lookupOccurrence : forall I (n : N.t) (q : Package.t),
          (exists p vs,
           Reduced.DependencyRel.In (p, (ReducedN.Occurrence n q, vs))
                         (reduceDeps I)) \/
          ReducedN.Occurrence n q =
            ReducedN.Occurrence (fst (inst_root I)) (inst_root I) ->
          Reduced.versions (reduceReal I) (ReducedN.Occurrence n q) =
          Reduced.versions (reduceReal (occurrenceSubInst I n q))
            (ReducedN.Occurrence n q).
      Proof.
        intros I n q Hreach.
        assert (Hq : PackageSet.In q (origins I)).
        { destruct Hreach as [[p [vs Hin]] | Heq].
          - apply (reduceDeps_dependee_potentialOrigin I p
                     (ReducedN.Occurrence n q) vs q Hin).
            left; exists n; reflexivity.
          - injection Heq as _ ->.
            apply mem_origins; left; reflexivity. }
        apply Reduced.VSet.ext; intro v.
        rewrite !Reduced.mem_versions.
        split.
        - intro Hin.
          destruct (occurrence_mem_reduceReal I n v q Hin) as [HR _].
          apply mem_reduceReal; constructor;
            cbn [occurrenceSubInst inst_real inst_root].
          + apply PackageSetFibred.mem_tailFibre; split;
              [exact HR | reflexivity].
          + apply mem_origins; left; reflexivity.
        - intro Hin; apply mem_reduceReal; constructor; [| exact Hq].
          apply mem_reduceReal in Hin; inversion Hin as [n1 v1 q1 HR | |];
            subst.
          exact (PackageSetFibred.tailFibre_subset (inst_real I) _ _ HR).
      Qed.

      (* Membership gives R (n, v) and q's origin status for the fibre. *)
      Theorem dependees_lookupOccurrence :
        forall I (n : N.t) (v : V.t) (q : Package.t),
          Reduced.PackageSet.In (ReducedN.Occurrence n q, v) (reduceReal I) ->
          Reduced.dependees (reduceDeps I) (ReducedN.Occurrence n q, v) =
          Reduced.dependees (reduceDeps (occurrencePkgSubInst I (n, v) q))
            (ReducedN.Occurrence n q, v).
      Proof.
        intros I n v q Hmem.
        destruct (occurrence_mem_reduceReal I n v q Hmem) as [HR Hq].
        apply Reduced.dependees_ext; intros [o us].
        rewrite !mem_reduceDeps.
        split; intro H;
          inversion H as [n1 v1 q1 HR1 Hq1 Hpriv Hne
                         | n1 v1 m vs q1 HD1 Hq1 Hc | |]; subst;
          cbn [occurrencePkgSubInst inst_real inst_deps inst_pub inst_root]
            in *.
        - constructor; cbn [occurrencePkgSubInst inst_real inst_deps inst_pub].
          + apply SOppp.singleton_in; reflexivity.
          + apply mem_origins; left; reflexivity.
          + apply priv_tailFibre; exact Hpriv.
          + exact Hne.
        - constructor; cbn [occurrencePkgSubInst inst_deps inst_pub].
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD1 | reflexivity].
          + apply mem_origins; left; reflexivity.
          + apply carried_tailFibre; exact Hc.
        - constructor;
            [exact HR | exact Hq | apply priv_tailFibre; exact Hpriv
            | exact Hne].
        - constructor;
            [exact (DependencyRelFibred.tailFibre_subset (inst_deps I) _ _ HD1)
            | exact Hq | apply carried_tailFibre; exact Hc].
      Qed.

      Theorem versions_lookupIntermediate :
        forall I (n : N.t) (v : V.t) (m : N.t) (q : Package.t),
          (exists p vs,
            Reduced.DependencyRel.In (p, (ReducedN.Intermediate n v m q, vs))
                         (reduceDeps I)) ->
          Reduced.versions (reduceReal I) (ReducedN.Intermediate n v m q) =
          Reduced.versions (reduceReal (intermediateSubInst I n v m q))
            (ReducedN.Intermediate n v m q).
      Proof.
        intros I n v m q Hreach.
        assert (Hq : PackageSet.In q (origins I)).
        { destruct Hreach as [p [vs Hin]].
          apply (reduceDeps_dependee_potentialOrigin I p
                   (ReducedN.Intermediate n v m q) vs q Hin).
          right; exists n, v, m; reflexivity. }
        apply Reduced.VSet.ext; intro u.
        rewrite !Reduced.mem_versions, !mem_reduceReal.
        split.
        - intro H; inversion H as [| n1 v1 m1 vs q1 u1 HD _ Hu |]; subst.
          econstructor; cbn [intermediateSubInst inst_deps]; [| | exact Hu].
          + apply DependencyRelFibred.mem_endsFibre; split; [exact HD | auto].
          + apply mem_origins; left; reflexivity.
        - intro H; inversion H as [| n1 v1 m1 vs q1 u1 HD _ Hu |]; subst.
          econstructor; [| exact Hq | exact Hu].
          exact (DependencyRelFibred.endsFibre_subset (inst_deps I) _ _ _ HD).
      Qed.

      (* Membership is what makes q a potential origin for the fibre. *)
      Theorem dependees_lookupIntermediate :
        forall I (n : N.t) (v : V.t) (m : N.t) (q : Package.t) (u : V.t),
          Reduced.PackageSet.In (ReducedN.Intermediate n v m q, u)
            (reduceReal I) ->
          Reduced.dependees (reduceDeps I) (ReducedN.Intermediate n v m q, u) =
          Reduced.dependees (reduceDeps (intermediatePkgSubInst I (n, v) q))
            (ReducedN.Intermediate n v m q, u).
      Proof.
        intros I n v m q u Hmem.
        assert (Hq : PackageSet.In q (origins I))
          by (apply mem_reduceReal in Hmem; inversion Hmem; assumption).
        apply Reduced.dependees_ext; intros [o us].
        rewrite !mem_reduceDeps.
        split; intro H;
          inversion H as [| | n1 v1 m1 vs q1 u1 HD1 Hq1 Hc Hu1
                         | n1 v1 m1 vs q1 u1 HD1 Hq1 Hc Hu1]; subst;
          cbn [intermediatePkgSubInst inst_deps inst_pub] in *.
        1-2: econstructor; cbn [intermediatePkgSubInst inst_deps inst_pub];
          [apply DependencyRelFibred.mem_tailFibre; split;
            [exact HD1 | reflexivity]
          | apply mem_origins; left; reflexivity
          | apply carried_tailFibre; exact Hc | exact Hu1].
        all: econstructor;
          [exact (DependencyRelFibred.tailFibre_subset (inst_deps I) _ _ HD1)
          | exact Hq | apply carried_tailFibre; exact Hc | exact Hu1].
      Qed.

      Theorem versions_lookupAgreement :
        forall I (n : N.t) (v : V.t) (m : N.t),
          Reduced.versions (reduceReal I) (ReducedN.Agreement n v m) =
          Reduced.versions (reduceReal (agreementSubInst I n v m))
            (ReducedN.Agreement n v m).
      Proof.
        intros I n v m; apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H as [| | n1 v1 m1 vs u1 HD Hu]; subst;
          cbn [agreementSubInst inst_deps] in *.
        - econstructor; cbn [agreementSubInst inst_deps]; [| exact Hu].
          apply DependencyRelFibred.mem_endsFibre; split;
            [exact HD | split; reflexivity].
        - apply DependencyRelFibred.mem_endsFibre in HD; destruct HD as [HD _].
          econstructor; eassumption.
      Qed.

      Theorem dependees_lookupAgreement :
        forall I (n : N.t) (v : V.t) (m : N.t) (u : V.t),
          Reduced.dependees (reduceDeps I) (ReducedN.Agreement n v m, u) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n v m u; apply Reduced.dependees_empty_iff.
        intros [o us] H; apply mem_reduceDeps in H; inversion H.
      Qed.

      Theorem versions_lookupOrig : forall I n,
          Reduced.versions (reduceReal I) (ReducedN.Orig n) =
            Reduced.VSet.empty.
      Proof.
        intros I n; apply Reduced.VSet.ext; intro y.
        rewrite Reduced.mem_versions, mem_reduceReal; split; intro H;
          [inversion H | destruct (Reduced.VSet.empty_spec H)].
      Qed.

      Theorem dependees_lookupOrig : forall I n y,
          Reduced.dependees (reduceDeps I) (ReducedN.Orig n, y) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n y; apply Reduced.dependees_empty_iff; intros [m vs] H.
        apply mem_reduceDeps in H; inversion H.
      Qed.

      Theorem reduceDeps_not_orig : forall I q n vs,
          ~ Reduced.DependencyRel.In (q, (ReducedN.Orig n, vs)) (reduceDeps I).
      Proof. intros I q n vs H; apply mem_reduceDeps in H; inversion H. Qed.

    End Locality.

    Module Lifting.
      Module NEqb := UOTEqb N.

      Definition exactb (I : Inst) (p : Package.t) (m : N.t) : bool :=
        orb (orb (PackageSet.mem p (inst_real I))
               (PackageEqb.eqb p (inst_root I)))
          (PublicDependencyRel.mem (p, m) (inst_pub I)).

      Lemma exactb_iff : forall I p m,
          exactb I p m = true <->
          PackageSet.In p (inst_real I) \/ p = inst_root I \/
          PublicDependencyRel.In (p, m) (inst_pub I).
      Proof.
        intros; unfold exactb.
        rewrite !Bool.orb_true_iff, PackageSet.mem_spec,
          PackageEqb.eqb_true_iff, PublicDependencyRel.mem_spec; tauto.
      Qed.

      (* A private dependency of a package that is neither real nor the root
         is carried at no origin, so the image keeps only the union of its
         version sets, per name, in the Intermediate and Agreement
         packages. *)
      Module SOddd :=
        SetOps Source.DependencyElt Source.DependencyElt Source.DependencyRel
          Source.DependencyRel.
      Definition normalDeps (I : Inst) : Source.DependencyRel.t :=
        Source.DependencyRel.union
          (Source.DependencyRel.filter
             (fun '(p, (m, _)) => exactb I p m) (inst_deps I))
          (SOddd.filterMap (fun '(p, (m, _)) =>
              if exactb I p m then None
              else if VSet.is_empty (Locality.depRange (inst_deps I) p m)
              then None
              else Some (p, (m, Locality.depRange (inst_deps I) p m)))
             (inst_deps I)).

      Lemma mem_normalDeps : forall I p m vs,
          Source.DependencyRel.In (p, (m, vs)) (normalDeps I) <->
          (Source.DependencyRel.In (p, (m, vs)) (inst_deps I) /\
             exactb I p m = true) \/
          ((exists us, Source.DependencyRel.In (p, (m, us)) (inst_deps I)) /\
             exactb I p m = false /\
             VSet.is_empty (Locality.depRange (inst_deps I) p m) = false /\
             vs = Locality.depRange (inst_deps I) p m).
      Proof.
        intros I p m vs; unfold normalDeps.
        rewrite Source.DependencyRel.union_spec,
          Source.DependencyRel.filter_spec', SOddd.mem_filterMap.
        apply or_iff_compat_l; split.
        - intros [[p' [m' us]] [HD Hf]]; cbn beta iota in Hf.
          destruct (exactb I p' m') eqn:He; [discriminate Hf |].
          destruct (VSet.is_empty (Locality.depRange (inst_deps I) p' m'))
            eqn:Hz; [discriminate Hf |].
          injection Hf as E1 E2 E3; subst.
          split; [exists us; exact HD | auto].
        - intros [[us HD] [He [Hz ->]]].
          exists (p, (m, us)); split; [exact HD | cbn beta iota].
          rewrite He, Hz; reflexivity.
      Qed.

      Definition soleOriginb (I : Inst) : bool :=
        negb (PackageSet.exists_
                (fun p => andb (privb (inst_deps I) (inst_pub I) p)
                            (negb (PackageEqb.eqb p (inst_root I))))
                (inst_real I)).

      Lemma soleOriginb_true : forall I,
          soleOriginb I = true ->
          forall p, PackageSet.In p (inst_real I) ->
            Priv (inst_deps I) (inst_pub I) p -> p = inst_root I.
      Proof.
        unfold soleOriginb; intros I H p HR Hpriv.
        apply Bool.negb_true_iff in H.
        destruct (PackageEqb.eqb p (inst_root I)) eqn:E;
          [apply PackageEqb.eqb_true_iff; exact E | exfalso].
        rewrite <- Bool.not_true_iff_false, PackageSet.exists_spec' in H.
        apply H; exists p; split; [exact HR |].
        apply privb_iff in Hpriv; rewrite Hpriv, E; reflexivity.
      Qed.

      Lemma soleOriginb_false : forall I,
          soleOriginb I = false ->
          exists p, PackageSet.In p (inst_real I) /\
            Priv (inst_deps I) (inst_pub I) p /\ p <> inst_root I.
      Proof.
        unfold soleOriginb; intros I H.
        apply Bool.negb_false_iff, PackageSet.exists_spec' in H.
        destruct H as [p [HR Hb]].
        rewrite Bool.andb_true_iff, Bool.negb_true_iff,
          PackageEqb.eqb_false_iff, privb_iff in Hb.
        exists p; tauto.
      Qed.

      Definition publicb (I : Inst) (p : Package.t) (m : N.t) : bool :=
        orb (PublicDependencyRel.mem (p, m) (inst_pub I))
          (andb (soleOriginb I) (PackageEqb.eqb p (inst_root I))).

      Lemma publicb_iff : forall I p m,
          publicb I p m = true <->
          PublicDependencyRel.In (p, m) (inst_pub I) \/
          (soleOriginb I = true /\ p = inst_root I).
      Proof.
        intros; unfold publicb.
        rewrite Bool.orb_true_iff, Bool.andb_true_iff,
          PublicDependencyRel.mem_spec, PackageEqb.eqb_true_iff; reflexivity.
      Qed.

      (* r's dependencies are carried at r whatever their publicity, so
         the image reads pub at r only through a second origin; and pub off
         the dependency relation is read nowhere. *)
      Module SOddu :=
        SetOps Source.DependencyElt PublicDependencyElt Source.DependencyRel
          PublicDependencyRel.
      Definition normalPub (I : Inst) : PublicDependencyRel.t :=
        SOddu.filterMap (fun '(p, (m, _)) =>
            if publicb I p m then Some (p, m) else None)
          (inst_deps I).

      Lemma mem_normalPub : forall I p m,
          PublicDependencyRel.In (p, m) (normalPub I) <->
          (exists vs, Source.DependencyRel.In (p, (m, vs)) (inst_deps I)) /\
          (PublicDependencyRel.In (p, m) (inst_pub I) \/
           (soleOriginb I = true /\ p = inst_root I)).
      Proof.
        intros I p m; unfold normalPub; rewrite SOddu.mem_filterMap.
        split.
        - intros [[p' [m' vs]] [HD Hf]]; cbn beta iota in Hf.
          destruct (publicb I p' m') eqn:Hb; [| discriminate Hf].
          injection Hf as E1 E2; subst.
          split; [exists vs; exact HD | apply publicb_iff; exact Hb].
        - intros [[vs HD] Hb]; exists (p, (m, vs)); split; [exact HD |].
          cbn beta iota; apply publicb_iff in Hb; rewrite Hb; reflexivity.
      Qed.

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps := normalDeps I
         ; inst_pub := normalPub I
         ; inst_root := inst_root I |}.

      Module SOtp :=
        SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        SOtp.filterMap (fun '(x, v) =>
            match x with
            | ReducedN.Occurrence n _ => Some (n, v)
            | _ => None
            end) R'.

      Module SOwv := SetOps V V Reduced.VSet VSet.
      Definition decodeVS (ws : Reduced.VSet.t) : VSet.t :=
        SOwv.map (fun v => v) ws.

      Lemma mem_decodeVS : forall ws v,
          VSet.In v (decodeVS ws) <-> Reduced.VSet.In v ws.
      Proof.
        intros ws v; unfold decodeVS; rewrite SOwv.mem_map.
        split; [intros [u [Hu ->]]; exact Hu |].
        intro H; exists v; split; [exact H | reflexivity].
      Qed.

      Lemma decodeVS_embedVS : forall vs, decodeVS (embedVS vs) = vs.
      Proof.
        intro vs; apply VSet.ext; intro v.
        rewrite mem_decodeVS, mem_embedVS; reflexivity.
      Qed.

      Definition tryInvDep (e : Reduced.DependencyElt.t) :
          option Source.DependencyElt.t :=
        match e with
        | ((ReducedN.Occurrence n _, v), (ReducedN.Intermediate _ _ m _, ws)) =>
            Some ((n, v), (m, decodeVS ws))
        | _ => None
        end.

      Module SOtdd :=
        SetOps Reduced.DependencyElt Source.DependencyElt
          Reduced.DependencyRel Source.DependencyRel.
      Definition carriedDeps (D' : Reduced.DependencyRel.t) :
          Source.DependencyRel.t :=
        SOtdd.filterMap tryInvDep D'.

      Definition carriesb (C : Source.DependencyRel.t) (p : Package.t)
          (m : N.t) : bool :=
        Source.DependencyRel.exists_ (fun '(p', (m', _)) =>
            andb (PackageEqb.eqb p' p) (NEqb.eqb m' m)) C.

      Module SOtpd :=
        SetOps Reduced.Package Source.DependencyElt Reduced.PackageSet
          Source.DependencyRel.
      Definition mergedDeps (R' : Reduced.PackageSet.t)
          (C : Source.DependencyRel.t) : Source.DependencyRel.t :=
        SOtpd.filterMap (fun '(x, _) =>
            match x with
            | ReducedN.Agreement n v m =>
                if carriesb C (n, v) m then None
                else Some ((n, v), (m, decodeVS (Reduced.versions R' x)))
            | _ => None
            end) R'.

      Definition liftDeps (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) : Source.DependencyRel.t :=
        Source.DependencyRel.union (carriedDeps D')
          (mergedDeps R' (carriedDeps D')).

      Definition soleb (r : Package.t) (R' : Reduced.PackageSet.t) : bool :=
        negb (Reduced.PackageSet.exists_ (fun '(x, _) =>
            match x with
            | ReducedN.Occurrence _ q => negb (PackageEqb.eqb q r)
            | _ => false
            end) R').

      Definition tryInvPub (r : Package.t) (sole : bool)
          (e : Reduced.DependencyElt.t) : option PublicDependencyElt.t :=
        match e with
        | ((ReducedN.Occurrence n q, v), (ReducedN.Intermediate _ _ m _, _)) =>
            if orb (negb (PackageEqb.eqb q (n, v)))
                   (andb sole (PackageEqb.eqb q r))
            then Some ((n, v), m) else None
        | _ => None
        end.

      Module SOtdu :=
        SetOps Reduced.DependencyElt PublicDependencyElt
          Reduced.DependencyRel PublicDependencyRel.
      Definition liftPub (r : Package.t) (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) : PublicDependencyRel.t :=
        SOtdu.filterMap (tryInvPub r (soleb r R')) D'.

      (* Two private origins see each other alike, so the image does not
         say which origin is r. *)
      Definition lift (r : Package.t) (I' : Reduced.Inst) : Inst :=
        {| inst_real := liftReal (Reduced.inst_real I')
         ; inst_deps := liftDeps (Reduced.inst_real I') (Reduced.inst_deps I')
         ; inst_pub := liftPub r (Reduced.inst_real I') (Reduced.inst_deps I')
         ; inst_root := r |}.

      Lemma root_origin : forall I,
          PackageSet.In (inst_root I) (origins I).
      Proof. intros; apply mem_origins; left; reflexivity. Qed.

      Lemma carried_exact : forall I p m vs,
          Source.DependencyRel.In (p, (m, vs)) (inst_deps I) ->
          (exists q, PackageSet.In q (origins I) /\
             Carried (inst_pub I) q p m) <->
          exactb I p m = true.
      Proof.
        intros I p m vs HD; rewrite exactb_iff; split.
        - intros [q [Hq [Hpub | <-]]]; [right; right; exact Hpub |].
          apply mem_origins in Hq.
          destruct Hq as [-> | [HR _]]; [right; left; reflexivity | auto].
        - intros [HR | [-> | Hpub]].
          + destruct (privb (inst_deps I) (inst_pub I) p) eqn:Hpv.
            * apply privb_iff in Hpv.
              exists p; split; [apply mem_origins; auto | right; reflexivity].
            * exists (inst_root I); split; [apply root_origin | left].
              apply (not_priv_pub (inst_deps I) (inst_pub I) p m vs);
                [| exact HD].
              intro Hp; apply privb_iff in Hp; congruence.
          + exists (inst_root I); split;
              [apply root_origin | right; reflexivity].
          + exists (inst_root I); split; [apply root_origin | left; exact Hpub].
      Qed.

      Lemma mem_carriedDeps : forall I p m vs,
          Source.DependencyRel.In (p, (m, vs))
            (carriedDeps (reduceDeps I)) <->
          Source.DependencyRel.In (p, (m, vs)) (inst_deps I) /\
            exactb I p m = true.
      Proof.
        intros I p m vs; unfold carriedDeps.
        rewrite SOtdd.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He; revert Hf.
          destruct He as [n v q | n v m' vs' q HD Hq Hc
                         | n v m' vs' q u | n v m' vs' q u];
            unfold tryInvDep; cbn beta iota; intro Hf; try discriminate Hf.
          rewrite decodeVS_embedVS in Hf; injection Hf as E1 E2 E3; subst.
          split; [exact HD |].
          apply (carried_exact I _ _ vs HD); exists q; auto.
        - intros [HD He].
          apply (carried_exact I p m vs HD) in He.
          destruct He as [q [Hq Hc]]; destruct p as [n v].
          exists ((ReducedN.Occurrence n q, v),
                  (ReducedN.Intermediate n v m q, embedVS vs)); split.
          + apply mem_reduceDeps; constructor; assumption.
          + unfold tryInvDep; cbn beta iota; rewrite decodeVS_embedVS;
              reflexivity.
      Qed.

      Lemma carriesb_reduce : forall I p m,
          carriesb (carriedDeps (reduceDeps I)) p m = true <->
          exists vs, Source.DependencyRel.In (p, (m, vs)) (inst_deps I) /\
            exactb I p m = true.
      Proof.
        intros I p m; unfold carriesb.
        rewrite Source.DependencyRel.exists_spec'; split.
        - intros [[p' [m' vs]] [Hin Hb]]; cbn beta iota in Hb.
          rewrite Bool.andb_true_iff, PackageEqb.eqb_true_iff,
            NEqb.eqb_true_iff in Hb.
          destruct Hb as [-> ->].
          apply mem_carriedDeps in Hin; exists vs; exact Hin.
        - intros [vs H]; exists (p, (m, vs)); split;
            [apply mem_carriedDeps; exact H |].
          cbn beta iota; rewrite PackageEqb.eqb_refl, NEqb.eqb_refl;
            reflexivity.
      Qed.

      Lemma agreement_versions : forall I n v m,
          decodeVS (Reduced.versions (reduceReal I)
                      (ReducedN.Agreement n v m)) =
          Locality.depRange (inst_deps I) (n, v) m.
      Proof.
        intros I n v m; apply VSet.ext; intro u.
        rewrite mem_decodeVS, Reduced.mem_versions, mem_reduceReal,
          Locality.mem_depRange.
        split.
        - intro H; inversion H as [| | n1 v1 m1 vs u1 HD Hu]; subst.
          exists vs; auto.
        - intros [vs [HD Hu]]; econstructor; eassumption.
      Qed.

      Lemma mem_mergedDeps : forall R' C n v m vs,
          Source.DependencyRel.In ((n, v), (m, vs)) (mergedDeps R' C) <->
          (exists u, Reduced.PackageSet.In (ReducedN.Agreement n v m, u) R') /\
          carriesb C (n, v) m = false /\
          vs = decodeVS (Reduced.versions R' (ReducedN.Agreement n v m)).
      Proof.
        intros R' C n v m vs; unfold mergedDeps.
        rewrite SOtpd.mem_filterMap; split.
        - intros [[x u] [Hx Hf]]; cbn beta iota in Hf.
          destruct x as [n0 | n' q | n' v' m' q | n' v' m'];
            try discriminate Hf.
          destruct (carriesb C (n', v') m') eqn:Hc; [discriminate Hf |].
          injection Hf as E1 E2 E3 E4; subst.
          split; [exists u; exact Hx | auto].
        - intros [[u Hu] [Hc ->]].
          exists (ReducedN.Agreement n v m, u); split;
            [exact Hu | cbn beta iota].
          rewrite Hc; reflexivity.
      Qed.

      Lemma soleb_reduce : forall I,
          soleb (inst_root I) (reduceReal I) = soleOriginb I.
      Proof.
        intros I; unfold soleb, soleOriginb; f_equal.
        apply Bool.eq_true_iff_eq.
        rewrite Reduced.PackageSet.exists_spec', PackageSet.exists_spec'.
        split.
        - intros [[x w] [Hx Hb]]; cbn beta iota in Hb.
          destruct x as [| n q | | ]; try discriminate Hb.
          apply Bool.negb_true_iff, PackageEqb.eqb_false_iff in Hb.
          apply mem_reduceReal in Hx; inversion Hx as [n1 v1 q1 HR Hq | |];
            subst.
          apply mem_origins in Hq.
          destruct Hq as [-> | [HqR Hpriv]]; [congruence |].
          exists q; split; [exact HqR |].
          rewrite Bool.andb_true_iff, Bool.negb_true_iff,
            PackageEqb.eqb_false_iff, privb_iff; auto.
        - intros [p [HR Hb]].
          rewrite Bool.andb_true_iff, Bool.negb_true_iff,
            PackageEqb.eqb_false_iff, privb_iff in Hb.
          destruct Hb as [Hpriv Hne]; destruct p as [n v].
          exists (ReducedN.Occurrence n (n, v), v); split.
          + apply mem_reduceReal; constructor;
              [exact HR | apply mem_origins; auto].
          + cbn beta iota.
            apply Bool.negb_true_iff, PackageEqb.eqb_false_iff; exact Hne.
      Qed.

      Theorem liftReal_reduceReal : forall I,
          liftReal (reduceReal I) = inst_real I.
      Proof.
        intros I; apply PackageSet.ext; intros [n v].
        unfold liftReal; rewrite SOtp.mem_filterMap; split.
        - intros [[x w] [Hx Hf]]; cbn beta iota in Hf.
          destruct x as [| n' q | | ]; try discriminate Hf.
          injection Hf as E1 E2; subst.
          exact (proj1 (occurrence_mem_reduceReal I _ _ _ Hx)).
        - intro HR; exists (ReducedN.Occurrence n (inst_root I), v);
            split; [| reflexivity].
          apply mem_reduceReal; constructor; [exact HR | apply root_origin].
      Qed.

      Theorem liftDeps_reduceDeps : forall I,
          liftDeps (reduceReal I) (reduceDeps I) = normalDeps I.
      Proof.
        intros I; apply Source.DependencyRel.ext;
          intros [[n v] [m vs]].
        unfold liftDeps.
        rewrite Source.DependencyRel.union_spec, mem_carriedDeps,
          mem_mergedDeps, mem_normalDeps, agreement_versions.
        apply or_iff_compat_l; split.
        - intros [[u Hu] [Hc ->]].
          apply mem_reduceReal in Hu.
          inversion Hu as [| | n1 v1 m1 us u1 HD Hu1]; subst.
          assert (He : exactb I (n, v) m = false).
          { destruct (exactb I (n, v) m) eqn:E; [| reflexivity].
            assert (C : carriesb (carriedDeps (reduceDeps I))
                          (n, v) m = true)
              by (apply carriesb_reduce; exists us; auto).
            congruence. }
          split; [exists us; exact HD |].
          split; [exact He | split; [| reflexivity]].
          apply Bool.not_true_iff_false; rewrite VSet.is_empty_spec.
          intro Hemp; apply (Hemp u), Locality.mem_depRange.
          exists us; auto.
        - intros [[us HD] [He [Hz ->]]].
          split; [| split; [| reflexivity]].
          + destruct (VSet.choose_nonempty _ Hz) as [u Hu].
            apply Locality.mem_depRange in Hu.
            destruct Hu as [us' [HD' Hu']].
            exists u; apply mem_reduceReal; econstructor; eassumption.
          + apply Bool.not_true_iff_false; intro Hc.
            apply carriesb_reduce in Hc; destruct Hc as [us' [_ He']].
            congruence.
      Qed.

      Lemma pub_witness : forall I n v m,
          PublicDependencyRel.In ((n, v), m) (inst_pub I) \/
            (soleOriginb I = true /\ (n, v) = inst_root I) ->
          exists q, PackageSet.In q (origins I) /\
            Carried (inst_pub I) q (n, v) m /\
            orb (negb (PackageEqb.eqb q (n, v)))
              (andb (soleOriginb I) (PackageEqb.eqb q (inst_root I))) = true.
      Proof.
        intros I n v m [Hpub | [Hs Er]].
        - destruct (PackageEqb.eqb (n, v) (inst_root I)) eqn:Er.
          + apply PackageEqb.eqb_true_iff in Er.
            destruct (soleOriginb I) eqn:Hs.
            * exists (inst_root I); split; [apply root_origin |].
              split; [left; exact Hpub |].
              rewrite PackageEqb.eqb_refl; apply Bool.orb_true_iff; right;
                reflexivity.
            * destruct (soleOriginb_false I Hs)
                as [q [HqR [Hpriv Hne]]].
              exists q; split; [apply mem_origins; auto |].
              split; [left; exact Hpub |].
              apply Bool.orb_true_iff; left.
              apply Bool.negb_true_iff, PackageEqb.eqb_false_iff.
              congruence.
          + apply PackageEqb.eqb_false_iff in Er.
            exists (inst_root I); split; [apply root_origin |].
            split; [left; exact Hpub |].
            apply Bool.orb_true_iff; left.
            apply Bool.negb_true_iff, PackageEqb.eqb_false_iff; congruence.
        - exists (inst_root I); split; [apply root_origin |].
          split; [right; exact Er |].
          rewrite Hs, PackageEqb.eqb_refl; apply Bool.orb_true_iff; right;
            reflexivity.
      Qed.

      Theorem liftPub_reduceDeps : forall I,
          liftPub (inst_root I) (reduceReal I) (reduceDeps I) = normalPub I.
      Proof.
        intros I; apply PublicDependencyRel.ext; intros [[n v] m].
        unfold liftPub; rewrite soleb_reduce, SOtdu.mem_filterMap,
          mem_normalPub.
        split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He; revert Hf.
          destruct He as [n1 v1 q | n1 v1 m1 vs q HD Hq Hc
                         | n1 v1 m1 vs q u | n1 v1 m1 vs q u];
            unfold tryInvPub; cbn beta iota; intro Hf; try discriminate Hf.
          destruct (orb (negb (PackageEqb.eqb q (n1, v1)))
                      (andb (soleOriginb I) (PackageEqb.eqb q (inst_root I))))
            eqn:Hb; [| discriminate Hf].
          injection Hf as E1 E2 E3; subst.
          split; [exists vs; exact HD |].
          rewrite Bool.orb_true_iff, Bool.negb_true_iff,
            PackageEqb.eqb_false_iff, Bool.andb_true_iff,
            PackageEqb.eqb_true_iff in Hb.
          destruct Hc as [Hpub | Eq]; [left; exact Hpub | subst q].
          destruct Hb as [Hne | [Hs Er]]; [congruence | right; auto].
        - intros [[vs HD] Hb].
          destruct (pub_witness I n v m Hb) as [q [Hq [Hc Hb']]].
          exists ((ReducedN.Occurrence n q, v),
                  (ReducedN.Intermediate n v m q, embedVS vs)); split.
          + apply mem_reduceDeps; constructor; assumption.
          + unfold tryInvPub; cbn beta iota; rewrite Hb'; reflexivity.
      Qed.

      Theorem visibility_lift_round_trip : forall I,
          lift (inst_root I) (reduce I) = normalForm I.
      Proof.
        intro I; unfold lift, reduce.
        cbn [Reduced.inst_real Reduced.inst_deps].
        rewrite liftReal_reduceReal, liftDeps_reduceDeps, liftPub_reduceDeps;
          reflexivity.
      Qed.

      Lemma normalDeps_real : forall I p m vs,
          PackageSet.In p (inst_real I) ->
          Source.DependencyRel.In (p, (m, vs)) (normalDeps I) <->
          Source.DependencyRel.In (p, (m, vs)) (inst_deps I).
      Proof.
        intros I p m vs HR; rewrite mem_normalDeps.
        assert (He : exactb I p m = true)
          by (apply exactb_iff; left; exact HR).
        rewrite He; split; [| intro HD; left; auto].
        intros [[HD _] | [_ [E _]]]; [exact HD | discriminate E].
      Qed.

      Lemma normal_concurrent_iff : forall I (g : V.t -> V.t) S pi,
          Concurrent.IsResolution
            (Concurrent.MkInst (inst_real I) (normalDeps I) g (inst_root I))
            S pi <->
          Concurrent.IsResolution
            (Concurrent.MkInst (inst_real I) (inst_deps I) g (inst_root I))
            S pi.
      Proof.
        intros I g S pi; split;
          intros [Hsub Hroot Hpc Hpif Hvg Hps]; constructor;
          cbn [Concurrent.inst_real Concurrent.inst_deps Concurrent.inst_gran
            Concurrent.inst_root] in *; try assumption;
          intros p Hp n vs HD; apply (Hpc p Hp n vs);
          apply (normalDeps_real I p n vs (Hsub _ Hp)); exact HD.
      Qed.

      Lemma inSub_mono : forall pub1 pub2 pi p x,
          (forall q n v, ParentRel.In ((n, v), q) pi ->
             PublicDependencyRel.In (q, n) pub1 ->
             PublicDependencyRel.In (q, n) pub2) ->
          InSub pub1 pi p x -> InSub pub2 pi p x.
      Proof.
        intros pub1 pub2 pi p x Hpub H.
        induction H as [| n v He | q n v H IH He Hm];
          [apply Self | apply Children; exact He |].
        exact (PublicPropagation pub2 pi p q n v IH He (Hpub _ _ _ He Hm)).
      Qed.

      Lemma inSub_within : forall pub pi r,
          (forall y x, InSub pub pi r y -> ParentRel.In (x, y) pi ->
             InSub pub pi r x) ->
          forall p, InSub pub pi r p ->
          forall pub' x, InSub pub' pi p x -> InSub pub pi r x.
      Proof.
        intros pub pi r Hcl p Hp pub' x H.
        induction H as [| n v He | q n v H IH He Hm];
          [exact Hp | exact (Hcl _ _ Hp He) | exact (Hcl _ _ IH He)].
      Qed.

      Lemma inSub_closed : forall I S pi,
          Concurrent.IsResolution
            (Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
               (inst_root I)) S pi ->
          Concurrent.ParentDependency
            (Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
               (inst_root I)) pi ->
          soleOriginb I = true ->
          forall y x, InSub (inst_pub I) pi (inst_root I) y ->
            ParentRel.In (x, y) pi -> InSub (inst_pub I) pi (inst_root I) x.
      Proof.
        intros I S pi Hconc Hdep Hs y [n v] Hy He.
        destruct (Package.eq_dec y (inst_root I)) as [-> | Hne];
          [apply Children; exact He |].
        destruct y as [m u].
        destruct (Hdep _ _ _ _ He) as [vs [HD _]].
        apply (PublicPropagation (inst_pub I) pi (inst_root I) (m, u) n v Hy
                 He).
        apply (not_priv_pub (inst_deps I) (inst_pub I) (m, u) n vs);
          [| exact HD].
        intro Hpriv; apply Hne.
        apply (soleOriginb_true I Hs); [| exact Hpriv].
        apply (Concurrent.res_subset _ _ _ Hconc).
        exact (proj2 (Concurrent.res_parent_subset _ _ _ Hconc _ _ He)).
      Qed.

      (* Outside Origin Visibility a package's subgraph can reach r and,
         through r, the children that r's private dependencies hide; and
         outside Parent Dependency a parent edge reads pub where no
         dependency is. The normal form loses both readings. *)
      Theorem visibility_lift_resolutions : forall I S pi,
          OriginVisibility I S pi ->
          Concurrent.ParentDependency
            (Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
               (inst_root I)) pi ->
          IsResolution (normalForm I) S pi <-> IsResolution I S pi.
      Proof.
        intros I S pi Hov Hdep.
        split.
        - intros [Hconc Hvv].
          constructor;
            [exact (proj1 (normal_concurrent_iff I _ S pi) Hconc) |].
          assert (Hf : forall q n v, ParentRel.In ((n, v), q) pi ->
                    PublicDependencyRel.In (q, n) (inst_pub I) ->
                    PublicDependencyRel.In (q, n) (normalPub I)).
          { intros [m u] n v He Hm.
            destruct (Hdep _ _ _ _ He) as [vs [HD _]].
            apply mem_normalPub; split; [exists vs; exact HD | left; exact Hm].
          }
          intros p Hp n v v' H1 H2.
          exact (Hvv p Hp n v v' (inSub_mono _ _ _ _ _ Hf H1)
                   (inSub_mono _ _ _ _ _ Hf H2)).
        - intros [Hconc Hvv].
          constructor;
            [exact (proj2 (normal_concurrent_iff I _ S pi) Hconc) |].
          intros p Hp n v v' H1 H2.
          destruct (soleOriginb I) eqn:Hs.
          + assert (Hrp : InSub (inst_pub I) pi (inst_root I) p).
            { destruct (Hov p Hp) as [q [[-> | [HqS Hpriv]] Hq]];
                [exact Hq |].
              rewrite (soleOriginb_true I Hs q
                         (Concurrent.res_subset _ _ _ Hconc _ HqS)
                         Hpriv) in Hq.
              exact Hq. }
            pose proof (inSub_closed I S pi Hconc Hdep Hs) as Hcl.
            exact (Hvv (inst_root I) (Concurrent.res_root_mem _ _ _ Hconc) n v
                     v' (inSub_within _ _ _ Hcl p Hrp _ _ H1)
                     (inSub_within _ _ _ Hcl p Hrp _ _ H2)).
          + assert (Hb : forall q n v, ParentRel.In ((n, v), q) pi ->
                      PublicDependencyRel.In (q, n) (normalPub I) ->
                      PublicDependencyRel.In (q, n) (inst_pub I)).
            { intros q m u _ H; apply mem_normalPub in H.
              destruct H as [_ [H | [E _]]]; [exact H | congruence]. }
            exact (Hvv p Hp n v v' (inSub_mono _ _ _ _ _ Hb H1)
                     (inSub_mono _ _ _ _ _ Hb H2)).
      Qed.

      Lemma normalDeps_entry : forall I p m vs,
          Source.DependencyRel.In (p, (m, vs)) (normalDeps I) ->
          exists us, Source.DependencyRel.In (p, (m, us)) (inst_deps I).
      Proof.
        intros I p m vs H; apply mem_normalDeps in H.
        destruct H as [[HD _] | [H _]]; [exists vs; exact HD | exact H].
      Qed.

      Lemma exactb_normalPub : forall I p m,
          (exists us, Source.DependencyRel.In (p, (m, us)) (inst_deps I)) ->
          exactb (normalForm I) p m = exactb I p m.
      Proof.
        intros I p m HD; apply Bool.eq_true_iff_eq.
        rewrite !exactb_iff; cbn [normalForm inst_real inst_pub inst_root].
        rewrite mem_normalPub; split.
        - intros [H | [H | [_ [H | [_ H]]]]]; auto.
        - intros [H | [H | H]]; auto.
      Qed.

      Lemma depRange_normalDeps : forall I p m,
          exactb I p m = false ->
          Locality.depRange (normalDeps I) p m =
          Locality.depRange (inst_deps I) p m.
      Proof.
        intros I p m He; apply VSet.ext; intro u.
        rewrite !Locality.mem_depRange; split.
        - intros [vs [H Hu]]; apply mem_normalDeps in H.
          destruct H as [[_ E] | [_ [_ [_ ->]]]]; [congruence |].
          apply Locality.mem_depRange; exact Hu.
        - intros [vs [HD Hu]].
          exists (Locality.depRange (inst_deps I) p m); split;
            [| apply Locality.mem_depRange; exists vs; auto].
          apply mem_normalDeps; right.
          split; [exists vs; exact HD | split; [exact He | split]];
            [| reflexivity].
          apply Bool.not_true_iff_false; rewrite VSet.is_empty_spec.
          intro Hemp; apply (Hemp u), Locality.mem_depRange.
          exists vs; auto.
      Qed.

      Lemma priv_normal : forall I p,
          PackageSet.In p (inst_real I) -> p <> inst_root I ->
          Priv (normalDeps I) (normalPub I) p <->
          Priv (inst_deps I) (inst_pub I) p.
      Proof.
        intros I p HR Hne; unfold Priv.
        setoid_rewrite (normalDeps_real I p _ _ HR).
        setoid_rewrite mem_normalPub; split.
        - intros [m [vs [HD Hn]]]; exists m, vs; split; [exact HD |].
          intro Hp; apply Hn; split; [exists vs; exact HD | left; exact Hp].
        - intros [m [vs [HD Hn]]]; exists m, vs; split; [exact HD |].
          intros [_ [Hp | [_ E]]]; [exact (Hn Hp) | exact (Hne E)].
      Qed.

      Lemma soleOriginb_normal : forall I,
          soleOriginb (normalForm I) = soleOriginb I.
      Proof.
        intros I; unfold soleOriginb; f_equal.
        cbn [normalForm inst_real inst_deps inst_pub inst_root].
        apply Bool.eq_true_iff_eq; rewrite !PackageSet.exists_spec'.
        split; intros [p [HR Hb]]; exists p; split; try exact HR;
          rewrite Bool.andb_true_iff, Bool.negb_true_iff,
            PackageEqb.eqb_false_iff, privb_iff in Hb |- *;
          destruct Hb as [Hpriv Hne]; split; try exact Hne;
          [apply (priv_normal I p HR Hne) |
           apply (priv_normal I p HR Hne)]; exact Hpriv.
      Qed.

      Theorem visibility_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intro I.
        enough (E : normalDeps (normalForm I) = normalDeps I /\
                    normalPub (normalForm I) = normalPub I).
        { destruct E as [E1 E2].
          change (normalForm (normalForm I)) with
            {| inst_real := inst_real I
             ; inst_deps := normalDeps (normalForm I)
             ; inst_pub := normalPub (normalForm I)
             ; inst_root := inst_root I |}.
          rewrite E1, E2; reflexivity. }
        split.
        - apply Source.DependencyRel.ext; intros [p [m vs]].
          rewrite (mem_normalDeps (normalForm I) p m vs).
          change (inst_deps (normalForm I)) with (normalDeps I).
          destruct (exactb I p m) eqn:He.
          + split.
            * intros [[H _] | [[us H] [E _]]]; [exact H |].
              pose proof (exactb_normalPub I p m
                   (normalDeps_entry _ _ _ _ H)) as Ex; congruence.
            * intro H; left; split; [exact H |].
              pose proof (exactb_normalPub I p m
                   (normalDeps_entry _ _ _ _ H)) as Ex; congruence.
          + assert (Hr : Locality.depRange (normalDeps I) p m =
                         Locality.depRange (inst_deps I) p m)
              by exact (depRange_normalDeps I p m He).
            rewrite Hr; split.
            * intros [[H E] | [[us H] [_ [Hz ->]]]].
              -- pose proof (exactb_normalPub I p m
                      (normalDeps_entry _ _ _ _ H)) as Ex; congruence.
              -- apply mem_normalDeps; right.
                 split; [exact (normalDeps_entry _ _ _ _ H) |].
                 split; [exact He | split; [exact Hz | reflexivity]].
            * intro H; apply mem_normalDeps in H.
              destruct H as [[_ E] | [Hex [_ [Hz ->]]]]; [congruence |].
              right; split.
              -- exists (Locality.depRange (inst_deps I) p m).
                 apply mem_normalDeps.
                 right; split; [exact Hex |].
                 split; [exact He | split; [exact Hz | reflexivity]].
              -- split; [| split; [exact Hz | reflexivity]].
                 pose proof (exactb_normalPub I p m Hex) as Ex.
                 congruence.
        - assert (Hs0 : soleOriginb (normalForm I) = soleOriginb I)
            by exact (soleOriginb_normal I).
          apply PublicDependencyRel.ext; intros [p m].
          rewrite (mem_normalPub (normalForm I) p m), Hs0.
          change (inst_deps (normalForm I)) with (normalDeps I).
          change (inst_pub (normalForm I)) with (normalPub I).
          change (inst_root (normalForm I)) with (inst_root I).
          split.
          + intros [[vs H] [Hp | Hs]]; [exact Hp |].
            apply mem_normalPub; split;
              [exact (normalDeps_entry _ _ _ _ H) | right; exact Hs].
          + intro H; split; [| left; exact H].
            apply mem_normalPub in H; destruct H as [[vs HD] Hb].
            exists vs; apply mem_normalDeps; left; split; [exact HD |].
            apply exactb_iff.
            destruct Hb as [Hp | [_ ->]];
              [right; right; exact Hp | right; left; reflexivity].
      Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := (PackageSet.t * ParentRel.t)%type.
    Definition IsResolution (I : Inst) (Sp : Resolution) :=
      IsResolution I (fst Sp) (snd Sp).
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :
        Resolution :=
      (Reduction.visibilityResolution I S, Reduction.parents I S).
    Definition encode (I : Inst) (Sp : Resolution) :=
      Reduction.coreResolution I (fst Sp) (snd Sp).
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.visibility_soundness I S.
    Definition completeness I Sp (_ : CompletenessHyp I) :=
      Reduction.visibility_completeness I (fst Sp) (snd Sp).
  End AsReduction.

  Module AsLift
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := Package.t.
    Definition liftInput := inst_root.
    Definition RoundTripHyp (_ : Inst) := True.
    Definition ResolutionsHyp (I : Inst) (Sp : AsReduction.Resolution) :=
      OriginVisibility I (fst Sp) (snd Sp) /\
      Concurrent.ParentDependency
        (Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
           (inst_root I)) (snd Sp).
    Definition lift := L.lift.
    Definition normalForm := L.normalForm.
    Definition lift_round_trip I (_ : RoundTripHyp I) :=
      L.visibility_lift_round_trip I.
    Definition lift_resolutions I Sp (H : ResolutionsHyp I Sp) :=
      L.visibility_lift_resolutions I (fst Sp) (snd Sp)
        (proj1 H) (proj2 H).
    Definition lift_idempotent := L.visibility_lift_idempotent.
  End AsLift.
End Visibility.
