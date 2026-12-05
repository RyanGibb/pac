From Stdlib Require Import MSets MSetProperties Lia.
From PackageCalculus Require Import Prelude Core Concurrent.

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

  Record IsResolution
      (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t) (r : Package.t)
      (S : PackageSet.t) (pi : ParentRel.t) : Prop :=
    { res_concurrent :
        Concurrent.IsResolution (Concurrent.MkInst R D (fun v => v) r) S pi
    ; res_version_visibility :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (v v' : V.t),
          InSub pub pi p (n, v) -> InSub pub pi p (n, v') -> v = v' }.

  Definition OriginVisibility (D : Source.DependencyRel.t)
      (pub : PublicDependencyRel.t) (r : Package.t)
      (S : PackageSet.t) (pi : ParentRel.t) : Prop :=
    forall p, PackageSet.In p S ->
      exists q, IsOrigin D pub r S q /\ InSub pub pi q p.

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

    Definition origins (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t) (r : Package.t) : PackageSet.t :=
      PackageSet.add r (PackageSet.filter (privb D pub) R).

    Lemma mem_origins : forall R D pub r q,
        PackageSet.In q (origins R D pub r) <->
        q = r \/ (PackageSet.In q R /\ Priv D pub q).
    Proof.
      intros R D pub r q; unfold origins.
      rewrite SOppp.add_in, PackageSet.filter_spec', privb_iff; reflexivity.
    Qed.

    Module OccurrenceName := PairUOT N Package.
    Module IntermediateNameTail := TripleUOT V N Package.
    Module IntermediateName := PairUOT N IntermediateNameTail.
    Module AgreementName := TripleUOT N V N.
    Module OccurrenceNameFacts := UOTCompareFacts OccurrenceName.
    Module IntermediateNameFacts := UOTCompareFacts IntermediateName.
    Module AgreementNameFacts := UOTCompareFacts AgreementName.
    #[local] Hint Rewrite OccurrenceNameFacts.compare_eq_iff
      IntermediateNameFacts.compare_eq_iff
      AgreementNameFacts.compare_eq_iff : cmp_vis.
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

    Module Name.
      Inductive name : Type :=
      | Occurrence (n : N.t) (q : Package.t)
      | Intermediate (n : N.t) (v : V.t) (m : N.t) (q : Package.t)
      | Agreement (n : N.t) (v : V.t) (m : N.t).
      Definition t := name.

      Definition rank (x : t) : nat :=
        match x with
        | Occurrence _ _ => 0
        | Intermediate _ _ _ _ => 1
        | Agreement _ _ _ => 2
        end.

      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq =>
            match x, y with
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
    End Name.

    Module NameOT := UOTFromCompare Name.
    Module Reduced := Core NameOT V.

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
      (Name.Occurrence (fst r) r, snd r).

    Module SOptp :=
      SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition reduceRealOccurrence (R : PackageSet.t) (origins : PackageSet.t)
        : Reduced.PackageSet.t :=
      SOptp.unionMap (fun '(n, v) =>
          SOptp.map (fun q => (Name.Occurrence n q, v)) origins)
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
              SOvtp.map (fun u => (Name.Intermediate n v m q, u)) vs)
            origins)
        D.

    Definition reduceRealAgreement (D : Source.DependencyRel.t) :
        Reduced.PackageSet.t :=
      SOdtp.unionMap (fun '((n, v), (m, vs)) =>
          SOvtp.map (fun u => (Name.Agreement n v m, u)) vs)
        D.

    Definition reduceReal (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (reduceRealOccurrence R (origins R D pub r))
        (Reduced.PackageSet.union
           (reduceRealIntermediate D (origins R D pub r))
           (reduceRealAgreement D)).

    Module SOptd :=
      SetOps Package Reduced.DependencyElt PackageSet Reduced.DependencyRel.
    Definition reduceDepsSelf (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (origins : PackageSet.t) : Reduced.DependencyRel.t :=
      SOptd.unionMap (fun '(n, v) =>
          SOptd.filterMap (fun q =>
              if andb (privb D pub (n, v)) (negb (PackageEqb.eqb q (n, v)))
              then Some ((Name.Occurrence n q, v),
                         (Name.Occurrence n (n, v), Reduced.VSet.singleton v))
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
              then Some ((Name.Occurrence n q, v),
                         (Name.Intermediate n v m q, embedVS vs))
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
                       ((Name.Intermediate n v m q, u),
                        (Name.Occurrence m q, Reduced.VSet.singleton u)))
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
                       ((Name.Intermediate n v m q, u),
                        (Name.Agreement n v m, Reduced.VSet.singleton u)))
                     vs
              else Reduced.DependencyRel.empty)
            origins)
        D.

    Definition reduceDeps (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union (reduceDepsSelf R D pub (origins R D pub r))
        (Reduced.DependencyRel.union
           (reduceDepsOccurrenceToIntermediate D pub (origins R D pub r))
           (Reduced.DependencyRel.union
              (reduceDepsIntermediateToOccurrence D pub (origins R D pub r))
              (reduceDepsIntermediateToAgreement D pub (origins R D pub r)))).

    Lemma mem_reduceRealOccurrence : forall R origins p,
        Reduced.PackageSet.In p (reduceRealOccurrence R origins) <->
        exists n v q, PackageSet.In (n, v) R /\ PackageSet.In q origins /\
          p = (Name.Occurrence n q, v).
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
          VSet.In u vs /\ p = (Name.Intermediate n v m q, u).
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
          p = (Name.Agreement n v m, u).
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
    Inductive RealSpec (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) : Reduced.Package.t -> Prop :=
    | RealOccurrence : forall n v q,
        PackageSet.In (n, v) R -> PackageSet.In q (origins R D pub r) ->
        RealSpec R D pub r (Name.Occurrence n q, v)
    | RealIntermediate : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> VSet.In u vs ->
        RealSpec R D pub r (Name.Intermediate n v m q, u)
    | RealAgreement : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> VSet.In u vs ->
        RealSpec R D pub r (Name.Agreement n v m, u).

    Lemma mem_reduceReal : forall R D pub r p,
        Reduced.PackageSet.In p (reduceReal R D pub r) <-> RealSpec R D pub r p.
    Proof.
      intros R D pub r p; unfold reduceReal.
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
          y = ((Name.Occurrence n q, v),
               (Name.Occurrence n (n, v), Reduced.VSet.singleton v)).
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
          y = ((Name.Occurrence n q, v),
               (Name.Intermediate n v m q, embedVS vs)).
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
          y = ((Name.Intermediate n v m q, u),
               (Name.Occurrence m q, Reduced.VSet.singleton u)).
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
          y = ((Name.Intermediate n v m q, u),
               (Name.Agreement n v m, Reduced.VSet.singleton u)).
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
    Inductive DepsSpec (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) : Reduced.DependencyElt.t -> Prop :=
    | DepsSelf : forall n v q,
        PackageSet.In (n, v) R -> PackageSet.In q (origins R D pub r) ->
        Priv D pub (n, v) -> q <> (n, v) ->
        DepsSpec R D pub r
          ((Name.Occurrence n q, v),
           (Name.Occurrence n (n, v), Reduced.VSet.singleton v))
    | DepsOccurrenceToIntermediate : forall n v m vs q,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> Carried pub q (n, v) m ->
        DepsSpec R D pub r
          ((Name.Occurrence n q, v), (Name.Intermediate n v m q, embedVS vs))
    | DepsIntermediateToOccurrence : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> Carried pub q (n, v) m ->
        VSet.In u vs ->
        DepsSpec R D pub r
          ((Name.Intermediate n v m q, u),
           (Name.Occurrence m q, Reduced.VSet.singleton u))
    | DepsIntermediateToAgreement : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> Carried pub q (n, v) m ->
        VSet.In u vs ->
        DepsSpec R D pub r
          ((Name.Intermediate n v m q, u),
           (Name.Agreement n v m, Reduced.VSet.singleton u)).

    Lemma mem_reduceDeps : forall R D pub r y,
        Reduced.DependencyRel.In y (reduceDeps R D pub r) <->
          DepsSpec R D pub r y.
    Proof.
      intros R D pub r y; unfold reduceDeps.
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

    Lemma occurrence_mem_reduceReal : forall R D pub r n v q,
        Reduced.PackageSet.In (Name.Occurrence n q, v) (reduceReal R D pub r) ->
        PackageSet.In (n, v) R /\ PackageSet.In q (origins R D pub r).
    Proof.
      intros R D pub r n v q H; apply mem_reduceReal in H.
      inversion H; subst; auto.
    Qed.

    Lemma mem_reduceDeps_self : forall R D pub r n v q,
        PackageSet.In (n, v) R -> PackageSet.In q (origins R D pub r) ->
        Priv D pub (n, v) -> q <> (n, v) ->
        Reduced.DependencyRel.In ((Name.Occurrence n q, v),
                     (Name.Occurrence n (n, v), Reduced.VSet.singleton v))
          (reduceDeps R D pub r).
    Proof. intros; apply mem_reduceDeps; constructor; assumption. Qed.

    Lemma mem_reduceDeps_occurrence2intermediate : forall R D pub r n v m vs q,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> Carried pub q (n, v) m ->
        Reduced.DependencyRel.In ((Name.Occurrence n q, v),
                     (Name.Intermediate n v m q, embedVS vs))
          (reduceDeps R D pub r).
    Proof. intros; apply mem_reduceDeps; constructor; assumption. Qed.

    Lemma mem_reduceDeps_intermediate2occurrence :
        forall R D pub r n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> Carried pub q (n, v) m ->
        VSet.In u vs ->
        Reduced.DependencyRel.In ((Name.Intermediate n v m q, u),
                     (Name.Occurrence m q, Reduced.VSet.singleton u))
          (reduceDeps R D pub r).
    Proof. intros; apply mem_reduceDeps; econstructor; eassumption. Qed.

    Lemma mem_reduceDeps_intermediate2agreement : forall R D pub r n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> Carried pub q (n, v) m ->
        VSet.In u vs ->
        Reduced.DependencyRel.In ((Name.Intermediate n v m q, u),
                     (Name.Agreement n v m, Reduced.VSet.singleton u))
          (reduceDeps R D pub r).
    Proof. intros; apply mem_reduceDeps; econstructor; eassumption. Qed.

    Definition visibilityResolution (R : PackageSet.t)
        (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t) (r : Package.t) (S : Reduced.PackageSet.t)
          : PackageSet.t :=
      SOppp.filterExists
        (fun '(n, v) q => Reduced.PackageSet.mem (Name.Occurrence n q, v) S)
        (origins R D pub r) R.

    Lemma mem_visibilityResolution : forall R D pub r S n v,
        PackageSet.In (n, v) (visibilityResolution R D pub r S) <->
        PackageSet.In (n, v) R /\
        (exists q, PackageSet.In q (origins R D pub r) /\
           Reduced.PackageSet.In (Name.Occurrence n q, v) S).
    Proof.
      intros R D pub r S n v; unfold visibilityResolution.
      rewrite SOppp.mem_filterExists.
      apply and_iff_compat_l; split;
        (intros [q [Hq Hm]]; exists q; split;
         [exact Hq | apply Reduced.PackageSet.mem_spec; exact Hm]).
    Qed.

    Lemma occurrence_mem_visibilityResolution : forall R D pub r S n v q,
        Reduced.PackageSet.Subset S (reduceReal R D pub r) ->
        Reduced.PackageSet.In (Name.Occurrence n q, v) S ->
        PackageSet.In (n, v) (visibilityResolution R D pub r S).
    Proof.
      intros R D pub r S n v q Hsub Hocc.
      destruct (occurrence_mem_reduceReal R D pub r n v q (Hsub _ Hocc))
        as [HR Hq].
      apply mem_visibilityResolution; split; [exact HR |].
      exists q; split; [exact Hq | exact Hocc].
    Qed.

    Definition parentGuardb (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) (S : Reduced.PackageSet.t) (n : N.t) (v : V.t)
          (m : N.t) (u : V.t)
        : bool :=
      andb (Reduced.PackageSet.mem (Name.Agreement n v m, u) S)
        (PackageSet.mem (n, v) (visibilityResolution R D pub r S)).

    Lemma parentGuardb_iff : forall R D pub r S n v m u,
        parentGuardb R D pub r S n v m u = true <->
        Reduced.PackageSet.In (Name.Agreement n v m, u) S /\
        PackageSet.In (n, v) (visibilityResolution R D pub r S).
    Proof.
      intros R D pub r S n v m u; unfold parentGuardb.
      rewrite Bool.andb_true_iff, Reduced.PackageSet.mem_spec,
        PackageSet.mem_spec;
        reflexivity.
    Qed.

    Module SOdpp := Concurrent.Reduction.SOdpp.
    Module SOvpp := Concurrent.Reduction.SOvpp.
    Definition parents (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) (S : Reduced.PackageSet.t) : ParentRel.t :=
      SOdpp.unionMap (fun '((n, v), (m, vs)) =>
          SOvpp.filterMap (fun u =>
              if parentGuardb R D pub r S n v m u
              then Some ((m, u), (n, v))
              else None)
            vs)
        D.

    Lemma mem_parents : forall R D pub r S m u n v,
        ParentRel.In ((m, u), (n, v)) (parents R D pub r S) <->
        exists vs, Source.DependencyRel.In ((n, v), (m, vs)) D /\
          VSet.In u vs /\
          PackageSet.In (n, v) (visibilityResolution R D pub r S) /\
          Reduced.PackageSet.In (Name.Agreement n v m, u) S.
    Proof.
      intros R D pub r S m u n v; unfold parents; rewrite SOdpp.mem_unionMap.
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

    Lemma occurrence_step : forall R D pub r S (n : N.t) (v : V.t) (m : N.t)
        (vs : VSet.t) (q : Package.t),
        Reduced.IsResolution
          (Reduced.MkInst (reduceReal R D pub r) (reduceDeps R D pub r)
             (embedRoot r)) S ->
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) ->
        Carried pub q (n, v) m ->
        Reduced.PackageSet.In (Name.Occurrence n q, v) S ->
        exists u, VSet.In u vs /\
          Reduced.PackageSet.In (Name.Intermediate n v m q, u) S /\
          Reduced.PackageSet.In (Name.Agreement n v m, u) S /\
          Reduced.PackageSet.In (Name.Occurrence m q, u) S.
    Proof.
      intros R D pub r S n v m vs q Hres HD Hq Hc Hocc.
      destruct Hres as [Hsub Hroot Hdc Huniq].
      destruct (Hdc _ Hocc _ _
                  (mem_reduceDeps_occurrence2intermediate R D pub r n v m vs q
                     HD Hq Hc))
        as [u [Hu HintS]].
      apply mem_embedVS in Hu.
      destruct (Hdc _ HintS _ _
                  (mem_reduceDeps_intermediate2agreement R D pub r n v m vs q u
                     HD Hq Hc Hu))
        as [w1 [Hw1 HagrS]].
      apply SOvv.singleton_in in Hw1; subst w1.
      destruct (Hdc _ HintS _ _
                  (mem_reduceDeps_intermediate2occurrence R D pub r n v m vs q u
                     HD Hq Hc Hu))
        as [w2 [Hw2 HoccS]].
      apply SOvv.singleton_in in Hw2; subst w2.
      exists u; repeat split; assumption.
    Qed.

    Lemma occurrence_step_at : forall R D pub r S (n : N.t) (v : V.t)
        (m : N.t) (vs : VSet.t) (q : Package.t) (u : V.t),
        Reduced.IsResolution
          (Reduced.MkInst (reduceReal R D pub r) (reduceDeps R D pub r)
             (embedRoot r)) S ->
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) ->
        Carried pub q (n, v) m ->
        Reduced.PackageSet.In (Name.Occurrence n q, v) S ->
        Reduced.PackageSet.In (Name.Agreement n v m, u) S ->
        VSet.In u vs /\ Reduced.PackageSet.In (Name.Occurrence m q, u) S.
    Proof.
      intros R D pub r S n v m vs q u Hres HD Hq Hc Hocc Hagr.
      destruct (occurrence_step R D pub r S n v m vs q Hres HD Hq Hc Hocc)
        as [u' [Hu' [_ [Hagr' Hocc']]]].
      destruct Hres as [_ _ _ Huniq].
      assert (u' = u) as -> by exact (Huniq _ _ _ Hagr' Hagr).
      split; [exact Hu' | exact Hocc'].
    Qed.

    Lemma self_occurrence :
        forall R D pub r S (n : N.t) (v : V.t) (q : Package.t),
        Reduced.IsResolution
          (Reduced.MkInst (reduceReal R D pub r) (reduceDeps R D pub r)
             (embedRoot r)) S ->
        PackageSet.In (n, v) R -> PackageSet.In q (origins R D pub r) ->
        Priv D pub (n, v) ->
        Reduced.PackageSet.In (Name.Occurrence n q, v) S ->
        Reduced.PackageSet.In (Name.Occurrence n (n, v), v) S.
    Proof.
      intros R D pub r S n v q Hres HR Hq Hpriv Hocc.
      destruct (Package.eq_dec q (n, v)) as [-> | NE]; [exact Hocc |].
      destruct Hres as [Hsub Hroot Hdc Huniq].
      destruct (Hdc _ Hocc _ _
                  (mem_reduceDeps_self R D pub r n v q HR Hq Hpriv NE))
        as [w [Hw HwS]].
      apply SOvv.singleton_in in Hw; subst w; exact HwS.
    Qed.

    Lemma base_occurrence : forall R D pub r S (n : N.t) (v : V.t),
        Reduced.IsResolution
          (Reduced.MkInst (reduceReal R D pub r) (reduceDeps R D pub r)
             (embedRoot r)) S ->
        PackageSet.In (n, v) (visibilityResolution R D pub r S) ->
        exists q, PackageSet.In q (origins R D pub r) /\
          Reduced.PackageSet.In (Name.Occurrence n q, v) S /\
          (forall (m : N.t) (vs : VSet.t),
             Source.DependencyRel.In ((n, v), (m, vs)) D ->
               Carried pub q (n, v) m).
    Proof.
      intros R D pub r S n v Hres Hp.
      apply mem_visibilityResolution in Hp.
      destruct Hp as [HR [q0 [Hq Hocc]]].
      destruct (privb D pub (n, v)) eqn:Hpb.
      - apply privb_iff in Hpb.
        exists (n, v); split;
          [apply mem_origins; right; split; assumption |].
        split;
          [exact (self_occurrence R D pub r S n v q0 Hres HR Hq Hpb Hocc) |].
        intros m vs _; right; reflexivity.
      - exists q0; split; [exact Hq | split; [exact Hocc |]].
        intros m vs HD; left.
        apply (not_priv_pub D pub (n, v) m vs); [| exact HD].
        intro Hpr; apply privb_iff in Hpr; congruence.
    Qed.

    Lemma inSub_occurrence : forall R D pub r S (n : N.t) (v : V.t)
        (q : Package.t) (m : N.t) (u : V.t),
        Reduced.IsResolution
          (Reduced.MkInst (reduceReal R D pub r) (reduceDeps R D pub r)
             (embedRoot r)) S ->
        PackageSet.In q (origins R D pub r) ->
        Reduced.PackageSet.In (Name.Occurrence n q, v) S ->
        (forall (o : N.t) (vs : VSet.t),
           Source.DependencyRel.In ((n, v), (o, vs)) D ->
             Carried pub q (n, v) o) ->
        InSub pub (parents R D pub r S) (n, v) (m, u) ->
        Reduced.PackageSet.In (Name.Occurrence m q, u) S.
    Proof.
      intros R D pub r S n v q m0 u0 Hres Hq Hocc Htr Hins.
      enough (H : forall p, InSub pub (parents R D pub r S) (n, v) p ->
                  Reduced.PackageSet.In (Name.Occurrence (fst p) q, snd p) S)
        by exact (H (m0, u0) Hins).
      clear m0 u0 Hins; intros p Hins.
      induction Hins as [| m u He | p' m u Hp IH He Hm].
      - exact Hocc.
      - apply mem_parents in He.
        destruct He as (vs2 & HD & _ & _ & Hagr).
        exact (proj2 (occurrence_step_at R D pub r S n v m vs2 q u Hres HD
                        Hq (Htr m vs2 HD) Hocc Hagr)).
      - destruct p' as [n' v'].
        apply mem_parents in He.
        destruct He as (vs2 & HD & _ & _ & Hagr).
        exact (proj2 (occurrence_step_at R D pub r S n' v' m vs2 q u Hres HD
                        Hq (or_introl Hm) IH Hagr)).
    Qed.

    Theorem visibility_soundness :
      forall (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t) (r : Package.t)
             (S : Reduced.PackageSet.t),
        Reduced.IsResolution
          (Reduced.MkInst (reduceReal R D pub r) (reduceDeps R D pub r)
             (embedRoot r)) S ->
        IsResolution R D pub r (visibilityResolution R D pub r S)
          (parents R D pub r S).
    Proof.
      intros R D pub r S Hres.
      pose proof Hres as Hres0.
      destruct Hres0 as [Hsub Hroot Hdc Huniq].
      constructor.
      - constructor.
        + intros [n v] Hp; apply mem_visibilityResolution in Hp.
          exact (proj1 Hp).
        + destruct r as [n_r v_r].
          exact (occurrence_mem_visibilityResolution R D pub (n_r, v_r) S n_r
                   v_r (n_r, v_r) Hsub Hroot).
        + intros [n v] Hp m vs HD.
          destruct (base_occurrence R D pub r S n v Hres Hp)
            as [q [Hq [Hocc Htr]]].
          destruct (occurrence_step R D pub r S n v m vs q Hres HD Hq
                      (Htr m vs HD) Hocc) as [u [Hu [_ [Hagr Hcp]]]].
          exists u; split; [exact Hu | split].
          * exact (occurrence_mem_visibilityResolution R D pub r S m u q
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
          destruct (base_occurrence R D pub r S n v Hres Hnv)
            as [q [Hq [Hocc Htr]]].
          destruct (occurrence_step_at R D pub r S n v m vs q u Hres HD Hq
                      (Htr m vs HD) Hocc Hagr) as [_ Hcp2].
          exact (occurrence_mem_visibilityResolution R D pub r S m u q
                   Hsub Hcp2).
      - intros [n' v''] Hp n v v' Hv Hv'.
        destruct (base_occurrence R D pub r S n' v'' Hres Hp)
          as [q [Hq [Hocc Htr]]].
        assert (H1 : Reduced.PackageSet.In (Name.Occurrence n q, v) S)
          by exact (inSub_occurrence R D pub r S n' v'' q n v Hres Hq Hocc
                      Htr Hv).
        assert (H2 : Reduced.PackageSet.In (Name.Occurrence n q, v') S)
          by exact (inSub_occurrence R D pub r S n' v'' q n v' Hres Hq Hocc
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
              then Some (Name.Occurrence n q, v)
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
                       then Some (Name.Intermediate n v m q, u)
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
                   then Some (Name.Agreement n v m, u)
                   else None)
                 vs
          else Reduced.PackageSet.empty)
        D.

    Definition coreResolution (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) (S : PackageSet.t) (pi : ParentRel.t) :
          Reduced.PackageSet.t :=
      Reduced.PackageSet.union
        (coreResolutionOccurrence D pub r S pi (origins R D pub r))
        (Reduced.PackageSet.union
           (coreResolutionIntermediate D pub r S pi
              (origins R D pub r))
           (coreResolutionAgreement D S pi)).

    Lemma mem_coreResolutionOccurrence : forall D pub r S pi origins p,
        Reduced.PackageSet.In p
          (coreResolutionOccurrence D pub r S pi origins) <->
        exists n v q, PackageSet.In (n, v) S /\ PackageSet.In q origins /\
          IsOrigin D pub r S q /\ InSub pub pi q (n, v) /\
          p = (Name.Occurrence n q, v).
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
          p = (Name.Intermediate n v m q, u).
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
          p = (Name.Agreement n v m, u).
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

    Inductive CoreSpec (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t)
        (r : Package.t) (S : PackageSet.t) (pi : ParentRel.t) :
          Reduced.Package.t -> Prop :=
    | CoreOccurrence : forall n v q,
        PackageSet.In (n, v) S -> PackageSet.In q (origins R D pub r) ->
        IsOrigin D pub r S q -> InSub pub pi q (n, v) ->
        CoreSpec R D pub r S pi (Name.Occurrence n q, v)
    | CoreIntermediate : forall n v m vs q u,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        PackageSet.In q (origins R D pub r) -> VSet.In u vs ->
        IsOrigin D pub r S q -> InSub pub pi q (n, v) ->
        Carried pub q (n, v) m -> ParentRel.In ((m, u), (n, v)) pi ->
        CoreSpec R D pub r S pi (Name.Intermediate n v m q, u)
    | CoreAgreement : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> VSet.In u vs ->
        PackageSet.In (n, v) S -> ParentRel.In ((m, u), (n, v)) pi ->
        CoreSpec R D pub r S pi (Name.Agreement n v m, u).

    Lemma mem_coreResolution : forall R D pub r S pi p,
        Reduced.PackageSet.In p (coreResolution R D pub r S pi) <->
        CoreSpec R D pub r S pi p.
    Proof.
      intros R D pub r S pi p; unfold coreResolution.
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
      forall (R : PackageSet.t) (D : Source.DependencyRel.t)
        (pub : PublicDependencyRel.t) (r : Package.t)
             (S : PackageSet.t) (pi : ParentRel.t),
        IsResolution R D pub r S pi ->
        Reduced.IsResolution
          (Reduced.MkInst (reduceReal R D pub r) (reduceDeps R D pub r)
             (embedRoot r)) (coreResolution R D pub r S pi).
    Proof.
      intros R D pub r S pi Hres.
      destruct Hres as [Hconc Hvv].
      destruct Hconc as [Hsub Hroot Hpc Hpif Hvg Hps].
      cbn [Concurrent.inst_real Concurrent.inst_deps Concurrent.inst_gran
        Concurrent.inst_root] in *.
      constructor.
      - intros p Hp; apply mem_coreResolution in Hp; apply mem_reduceReal.
        destruct Hp; econstructor; try apply Hsub; eassumption.
      - destruct r as [n_r v_r].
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
          [exact (Hvv _ (isOrigin_mem D pub r S _ Ho1 Hroot) _ _ _
                    Hins1 Hins2) | |].
        all: exact (Hpif _ _ _ _ Hpi1 Hpi2).
    Qed.

    Lemma visibilityResolution_coreResolution_iff : forall R D pub r S pi,
        IsResolution R D pub r S pi ->
        forall p,
          PackageSet.In p
            (visibilityResolution R D pub r (coreResolution R D pub r S pi))
          <-> PackageSet.In p S /\
              exists q, IsOrigin D pub r S q /\ InSub pub pi q p.
    Proof.
      intros R D pub r S pi [[Hsub _ _ _ _ _] _] [n v].
      rewrite mem_visibilityResolution; split.
      - intros [_ [q [_ Hocc]]]; apply mem_coreResolution in Hocc.
        inversion Hocc; subst.
        split; [assumption | eexists; split; eassumption].
      - intros [HS [q [Ho Hins]]]; split; [exact (Hsub _ HS) |].
        assert (Hq : PackageSet.In q (origins R D pub r)).
        { apply mem_origins.
          destruct Ho as [-> | [HqS Hpriv]]; [left; reflexivity | right].
          split; [exact (Hsub _ HqS) | exact Hpriv]. }
        exists q; split; [exact Hq |].
        apply mem_coreResolution; constructor; assumption.
    Qed.

    Lemma parents_coreResolution_iff : forall R D pub r S pi,
        IsResolution R D pub r S pi ->
        forall m u n v,
          ParentRel.In ((m, u), (n, v))
            (parents R D pub r (coreResolution R D pub r S pi))
          <-> ParentRel.In ((m, u), (n, v)) pi /\
              (exists vs, Source.DependencyRel.In ((n, v), (m, vs)) D /\
                VSet.In u vs) /\
              exists q, IsOrigin D pub r S q /\ InSub pub pi q (n, v).
    Proof.
      intros R D pub r S pi Hres m u n v.
      assert (Hdec := visibilityResolution_coreResolution_iff R D pub r S pi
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
        apply mem_coreResolution; exact (CoreAgreement R D pub r S pi
                                           n v m vs u HD Hu HnS Hpi).
    Qed.

    Theorem visibility_retraction : forall R D pub r S pi,
        IsResolution R D pub r S pi -> OriginVisibility D pub r S pi ->
        Concurrent.ParentDependency (Concurrent.MkInst R D (fun v => v) r)
          pi ->
        visibilityResolution R D pub r (coreResolution R D pub r S pi) = S /\
        parents R D pub r (coreResolution R D pub r S pi) = pi.
    Proof.
      intros R D pub r S pi Hres Hvis Hdep; split.
      - apply PackageSet.ext; intro p.
        rewrite (visibilityResolution_coreResolution_iff R D pub r S pi Hres).
        split; [intros [H _]; exact H | intro H; exact (conj H (Hvis p H))].
      - apply ParentRel.ext; intros [[m u] [n v]].
        rewrite (parents_coreResolution_iff R D pub r S pi Hres).
        split; [intros [H _]; exact H | intro H].
        split; [exact H | split; [exact (Hdep _ _ _ _ H) | apply Hvis]].
        exact (proj2 (Concurrent.res_parent_subset _ _ _
                        (res_concurrent _ _ _ _ _ _ Hres) _ _ H)).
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
        forall R D pub r (p : Reduced.Package.t) (o : Name.t)
          (vs' : Reduced.VSet.t)
               (q : Package.t),
          Reduced.DependencyRel.In (p, (o, vs')) (reduceDeps R D pub r) ->
          (exists n : N.t, o = Name.Occurrence n q) \/
          (exists (n : N.t) (v : V.t) (m : N.t),
              o = Name.Intermediate n v m q) ->
          PackageSet.In q (origins R D pub r).
      Proof.
        intros R D pub r p o vs' q Hin Hname; apply mem_reduceDeps in Hin.
        inversion Hin; subst;
          destruct Hname as [[n2 Hn] | [n2 [v2 [m2 Hn]]]];
          try discriminate Hn; injection Hn; intros; subst;
          first [assumption
                | apply mem_origins; right; split; assumption].
      Qed.

      Theorem versions_lookupOccurrence :
        forall R D pub (m : N.t) (u : V.t) (n : N.t) (q : Package.t),
          (exists p vs, Reduced.DependencyRel.In (p, (Name.Occurrence n q, vs))
                         (reduceDeps R D pub (m, u))) \/
          Name.Occurrence n q = Name.Occurrence m (m, u) ->
          Reduced.versions (reduceReal R D pub (m, u)) (Name.Occurrence n q) =
          Reduced.versions
            (reduceReal (PackageSetFibred.tailFibre R n)
              Source.DependencyRel.empty PublicDependencyRel.empty q)
            (Name.Occurrence n q).
      Proof.
        intros R D pub n_r v_r n q Hreach; set (r := (n_r, v_r)) in *.
        assert (Hq : PackageSet.In q (origins R D pub r)).
        { destruct Hreach as [[p [vs Hin]] | Heq].
          - apply (reduceDeps_dependee_potentialOrigin R D pub r p
                     (Name.Occurrence n q) vs q Hin).
            left; exists n; reflexivity.
          - injection Heq as _ ->.
            apply mem_origins; left; reflexivity. }
        apply Reduced.VSet.ext; intro v.
        rewrite !Reduced.mem_versions.
        split.
        - intro Hin.
          destruct (occurrence_mem_reduceReal R D pub r n v q Hin) as [HR _].
          apply mem_reduceReal; constructor.
          + apply PackageSetFibred.mem_tailFibre; split;
              [exact HR | reflexivity].
          + apply mem_origins; left; reflexivity.
        - intro Hin; apply mem_reduceReal; constructor; [| exact Hq].
          apply mem_reduceReal in Hin; inversion Hin as [n1 v1 q1 HR | |];
            subst.
          exact (PackageSetFibred.tailFibre_subset R _ _ HR).
      Qed.

      (* Membership gives R (n, v) and q's origin status for the fibre. *)
      Theorem dependees_lookupOccurrence :
        forall R D pub r (n : N.t) (v : V.t) (q : Package.t),
          Reduced.PackageSet.In (Name.Occurrence n q, v)
            (reduceReal R D pub r) ->
          Reduced.dependees (reduceDeps R D pub r) (Name.Occurrence n q, v) =
          Reduced.dependees
            (reduceDeps (PackageSet.singleton (n, v))
               (DependencyRelFibred.tailFibre D (n, v))
               (PublicDependencyRelFibred.tailFibre pub (n, v)) q)
            (Name.Occurrence n q, v).
      Proof.
        intros R D pub r n v q Hmem.
        destruct (occurrence_mem_reduceReal R D pub r n v q Hmem) as [HR Hq].
        apply Reduced.dependees_ext; intros [o us].
        rewrite !mem_reduceDeps.
        split; intro H;
          inversion H as [n1 v1 q1 HR1 Hq1 Hpriv Hne
                         | n1 v1 m vs q1 HD1 Hq1 Hc | |]; subst.
        - constructor.
          + apply SOppp.singleton_in; reflexivity.
          + apply mem_origins; left; reflexivity.
          + apply priv_tailFibre; exact Hpriv.
          + exact Hne.
        - constructor.
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD1 | reflexivity].
          + apply mem_origins; left; reflexivity.
          + apply carried_tailFibre; exact Hc.
        - constructor;
            [exact HR | exact Hq | apply priv_tailFibre; exact Hpriv
            | exact Hne].
        - constructor;
            [exact (DependencyRelFibred.tailFibre_subset D _ _ HD1) | exact Hq
            | apply carried_tailFibre; exact Hc].
      Qed.

      Theorem versions_lookupIntermediate :
        forall R D pub r (n : N.t) (v : V.t) (m : N.t) (q : Package.t),
          (exists p vs,
            Reduced.DependencyRel.In (p, (Name.Intermediate n v m q, vs))
                         (reduceDeps R D pub r)) ->
          Reduced.versions (reduceReal R D pub r) (Name.Intermediate n v m q) =
          Reduced.versions
            (reduceReal PackageSet.empty
              (DependencyRelFibred.endsFibre D (n, v) m)
               PublicDependencyRel.empty q)
            (Name.Intermediate n v m q).
      Proof.
        intros R D pub r n v m q Hreach.
        assert (Hq : PackageSet.In q (origins R D pub r)).
        { destruct Hreach as [p [vs Hin]].
          apply (reduceDeps_dependee_potentialOrigin R D pub r p
                   (Name.Intermediate n v m q) vs q Hin).
          right; exists n, v, m; reflexivity. }
        apply Reduced.VSet.ext; intro u.
        rewrite !Reduced.mem_versions, !mem_reduceReal.
        split.
        - intro H; inversion H as [| n1 v1 m1 vs q1 u1 HD _ Hu |]; subst.
          econstructor; [| | exact Hu].
          + apply DependencyRelFibred.mem_endsFibre; split; [exact HD | auto].
          + apply mem_origins; left; reflexivity.
        - intro H; inversion H as [| n1 v1 m1 vs q1 u1 HD _ Hu |]; subst.
          econstructor; [| exact Hq | exact Hu].
          exact (DependencyRelFibred.endsFibre_subset D _ _ _ HD).
      Qed.

      (* Membership is what makes q a potential origin for the fibre. *)
      Theorem dependees_lookupIntermediate :
        forall R D pub r (n : N.t) (v : V.t) (m : N.t)
          (q : Package.t) (u : V.t),
          Reduced.PackageSet.In (Name.Intermediate n v m q, u)
            (reduceReal R D pub r) ->
          Reduced.dependees (reduceDeps R D pub r)
            (Name.Intermediate n v m q, u) =
          Reduced.dependees
            (reduceDeps PackageSet.empty
               (DependencyRelFibred.tailFibre D (n, v))
               (PublicDependencyRelFibred.tailFibre pub (n, v)) q)
            (Name.Intermediate n v m q, u).
      Proof.
        intros R D pub r n v m q u Hmem.
        assert (Hq : PackageSet.In q (origins R D pub r))
          by (apply mem_reduceReal in Hmem; inversion Hmem; assumption).
        apply Reduced.dependees_ext; intros [o us].
        rewrite !mem_reduceDeps.
        split; intro H;
          inversion H as [| | n1 v1 m1 vs q1 u1 HD1 Hq1 Hc Hu1
                         | n1 v1 m1 vs q1 u1 HD1 Hq1 Hc Hu1]; subst.
        1-2: econstructor;
          [apply DependencyRelFibred.mem_tailFibre; split;
            [exact HD1 | reflexivity]
          | apply mem_origins; left; reflexivity
          | apply carried_tailFibre; exact Hc | exact Hu1].
        all: econstructor;
          [exact (DependencyRelFibred.tailFibre_subset D _ _ HD1) | exact Hq
          | apply carried_tailFibre; exact Hc | exact Hu1].
      Qed.

      Theorem versions_lookupAgreement :
        forall R D pub r (n : N.t) (v : V.t) (m : N.t),
          Reduced.versions (reduceReal R D pub r) (Name.Agreement n v m) =
          Reduced.versions
            (reduceReal PackageSet.empty
              (DependencyRelFibred.endsFibre D (n, v) m)
               PublicDependencyRel.empty r)
            (Name.Agreement n v m).
      Proof.
        intros R D pub r n v m; apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H as [| | n1 v1 m1 vs u1 HD Hu]; subst.
        - econstructor; [| exact Hu].
          apply DependencyRelFibred.mem_endsFibre; split;
            [exact HD | split; reflexivity].
        - apply DependencyRelFibred.mem_endsFibre in HD; destruct HD as [HD _].
          econstructor; eassumption.
      Qed.

      Theorem dependees_lookupAgreement :
        forall R D pub r (n : N.t) (v : V.t) (m : N.t) (u : V.t),
          Reduced.dependees (reduceDeps R D pub r) (Name.Agreement n v m, u) =
          Reduced.DependeeSet.empty.
      Proof.
        intros R D pub r n v m u; apply Reduced.dependees_empty_iff.
        intros [o us] H; apply mem_reduceDeps in H; inversion H.
      Qed.

    End Locality.

    Module Lifting.
      Module NEqb := UOTEqb N.

      Definition exactb (R : PackageSet.t) (pub : PublicDependencyRel.t)
          (r p : Package.t) (m : N.t) : bool :=
        orb (orb (PackageSet.mem p R) (PackageEqb.eqb p r))
          (PublicDependencyRel.mem (p, m) pub).

      Lemma exactb_iff : forall R pub r p m,
          exactb R pub r p m = true <->
          PackageSet.In p R \/ p = r \/ PublicDependencyRel.In (p, m) pub.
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
      Definition normalDeps (R : PackageSet.t) (D : Source.DependencyRel.t)
          (pub : PublicDependencyRel.t) (r : Package.t) :
          Source.DependencyRel.t :=
        Source.DependencyRel.union
          (Source.DependencyRel.filter
             (fun '(p, (m, _)) => exactb R pub r p m) D)
          (SOddd.filterMap (fun '(p, (m, _)) =>
              if exactb R pub r p m then None
              else if VSet.is_empty (Locality.depRange D p m) then None
              else Some (p, (m, Locality.depRange D p m)))
             D).

      Lemma mem_normalDeps : forall R D pub r p m vs,
          Source.DependencyRel.In (p, (m, vs)) (normalDeps R D pub r) <->
          (Source.DependencyRel.In (p, (m, vs)) D /\
             exactb R pub r p m = true) \/
          ((exists us, Source.DependencyRel.In (p, (m, us)) D) /\
             exactb R pub r p m = false /\
             VSet.is_empty (Locality.depRange D p m) = false /\
             vs = Locality.depRange D p m).
      Proof.
        intros R D pub r p m vs; unfold normalDeps.
        rewrite Source.DependencyRel.union_spec,
          Source.DependencyRel.filter_spec', SOddd.mem_filterMap.
        apply or_iff_compat_l; split.
        - intros [[p' [m' us]] [HD Hf]]; cbn beta iota in Hf.
          destruct (exactb R pub r p' m') eqn:He; [discriminate Hf |].
          destruct (VSet.is_empty (Locality.depRange D p' m')) eqn:Hz;
            [discriminate Hf |].
          injection Hf as E1 E2 E3; subst.
          split; [exists us; exact HD | auto].
        - intros [[us HD] [He [Hz ->]]].
          exists (p, (m, us)); split; [exact HD | cbn beta iota].
          rewrite He, Hz; reflexivity.
      Qed.

      Definition soleOriginb (R : PackageSet.t) (D : Source.DependencyRel.t)
          (pub : PublicDependencyRel.t) (r : Package.t) : bool :=
        negb (PackageSet.exists_
                (fun p => andb (privb D pub p) (negb (PackageEqb.eqb p r)))
                R).

      Lemma soleOriginb_true : forall R D pub r,
          soleOriginb R D pub r = true ->
          forall p, PackageSet.In p R -> Priv D pub p -> p = r.
      Proof.
        unfold soleOriginb; intros R D pub r H p HR Hpriv.
        apply Bool.negb_true_iff in H.
        destruct (PackageEqb.eqb p r) eqn:E;
          [apply PackageEqb.eqb_true_iff; exact E | exfalso].
        rewrite <- Bool.not_true_iff_false, PackageSet.exists_spec' in H.
        apply H; exists p; split; [exact HR |].
        apply privb_iff in Hpriv; rewrite Hpriv, E; reflexivity.
      Qed.

      Lemma soleOriginb_false : forall R D pub r,
          soleOriginb R D pub r = false ->
          exists p, PackageSet.In p R /\ Priv D pub p /\ p <> r.
      Proof.
        unfold soleOriginb; intros R D pub r H.
        apply Bool.negb_false_iff, PackageSet.exists_spec' in H.
        destruct H as [p [HR Hb]].
        rewrite Bool.andb_true_iff, Bool.negb_true_iff,
          PackageEqb.eqb_false_iff, privb_iff in Hb.
        exists p; tauto.
      Qed.

      Definition publicb (R : PackageSet.t) (D : Source.DependencyRel.t)
          (pub : PublicDependencyRel.t) (r p : Package.t) (m : N.t) : bool :=
        orb (PublicDependencyRel.mem (p, m) pub)
          (andb (soleOriginb R D pub r) (PackageEqb.eqb p r)).

      Lemma publicb_iff : forall R D pub r p m,
          publicb R D pub r p m = true <->
          PublicDependencyRel.In (p, m) pub \/
          (soleOriginb R D pub r = true /\ p = r).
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
      Definition normalPub (R : PackageSet.t) (D : Source.DependencyRel.t)
          (pub : PublicDependencyRel.t) (r : Package.t) :
          PublicDependencyRel.t :=
        SOddu.filterMap (fun '(p, (m, _)) =>
            if publicb R D pub r p m then Some (p, m) else None)
          D.

      Lemma mem_normalPub : forall R D pub r p m,
          PublicDependencyRel.In (p, m) (normalPub R D pub r) <->
          (exists vs, Source.DependencyRel.In (p, (m, vs)) D) /\
          (PublicDependencyRel.In (p, m) pub \/
           (soleOriginb R D pub r = true /\ p = r)).
      Proof.
        intros R D pub r p m; unfold normalPub; rewrite SOddu.mem_filterMap.
        split.
        - intros [[p' [m' vs]] [HD Hf]]; cbn beta iota in Hf.
          destruct (publicb R D pub r p' m') eqn:Hb; [| discriminate Hf].
          injection Hf as E1 E2; subst.
          split; [exists vs; exact HD | apply publicb_iff; exact Hb].
        - intros [[vs HD] Hb]; exists (p, (m, vs)); split; [exact HD |].
          cbn beta iota; apply publicb_iff in Hb; rewrite Hb; reflexivity.
      Qed.

      Definition normalForm
          (I : PackageSet.t * Source.DependencyRel.t *
               PublicDependencyRel.t * Package.t) :
          PackageSet.t * Source.DependencyRel.t * PublicDependencyRel.t *
            Package.t :=
        let '(R, D, pub, r) := I in
        (R, normalDeps R D pub r, normalPub R D pub r, r).

      Definition tryInvRoot (r' : Reduced.Package.t) : option Package.t :=
        match r' with
        | (Name.Occurrence _ q, _) => Some q
        | _ => None
        end.

      Module SOtp :=
        SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        SOtp.filterMap (fun '(x, v) =>
            match x with
            | Name.Occurrence n _ => Some (n, v)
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
        | ((Name.Occurrence n _, v), (Name.Intermediate _ _ m _, ws)) =>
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
            | Name.Agreement n v m =>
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
            | Name.Occurrence _ q => negb (PackageEqb.eqb q r)
            | _ => false
            end) R').

      Definition tryInvPub (r : Package.t) (sole : bool)
          (e : Reduced.DependencyElt.t) : option PublicDependencyElt.t :=
        match e with
        | ((Name.Occurrence n q, v), (Name.Intermediate _ _ m _, _)) =>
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
         say which origin is r: the core root does. *)
      Definition lift (r' : Reduced.Package.t) (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) :
          option (PackageSet.t * Source.DependencyRel.t *
                  PublicDependencyRel.t * Package.t) :=
        match tryInvRoot r' with
        | Some r => Some (liftReal R', liftDeps R' D', liftPub r R' D', r)
        | None => None
        end.

      Lemma root_origin : forall R D pub r,
          PackageSet.In r (origins R D pub r).
      Proof. intros; apply mem_origins; left; reflexivity. Qed.

      Lemma carried_exact : forall R D pub r p m vs,
          Source.DependencyRel.In (p, (m, vs)) D ->
          (exists q, PackageSet.In q (origins R D pub r) /\
             Carried pub q p m) <->
          exactb R pub r p m = true.
      Proof.
        intros R D pub r p m vs HD; rewrite exactb_iff; split.
        - intros [q [Hq [Hpub | <-]]]; [right; right; exact Hpub |].
          apply mem_origins in Hq.
          destruct Hq as [-> | [HR _]]; [right; left; reflexivity | auto].
        - intros [HR | [-> | Hpub]].
          + destruct (privb D pub p) eqn:Hpv.
            * apply privb_iff in Hpv.
              exists p; split; [apply mem_origins; auto | right; reflexivity].
            * exists r; split; [apply root_origin | left].
              apply (not_priv_pub D pub p m vs); [| exact HD].
              intro Hp; apply privb_iff in Hp; congruence.
          + exists r; split; [apply root_origin | right; reflexivity].
          + exists r; split; [apply root_origin | left; exact Hpub].
      Qed.

      Lemma mem_carriedDeps : forall R D pub r p m vs,
          Source.DependencyRel.In (p, (m, vs))
            (carriedDeps (reduceDeps R D pub r)) <->
          Source.DependencyRel.In (p, (m, vs)) D /\
            exactb R pub r p m = true.
      Proof.
        intros R D pub r p m vs; unfold carriedDeps.
        rewrite SOtdd.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He; revert Hf.
          destruct He as [n v q | n v m' vs' q HD Hq Hc
                         | n v m' vs' q u | n v m' vs' q u];
            unfold tryInvDep; cbn beta iota; intro Hf; try discriminate Hf.
          rewrite decodeVS_embedVS in Hf; injection Hf as E1 E2 E3; subst.
          split; [exact HD |].
          apply (carried_exact R D pub r _ _ vs HD); exists q; auto.
        - intros [HD He].
          apply (carried_exact R D pub r p m vs HD) in He.
          destruct He as [q [Hq Hc]]; destruct p as [n v].
          exists ((Name.Occurrence n q, v),
                  (Name.Intermediate n v m q, embedVS vs)); split.
          + apply mem_reduceDeps; constructor; assumption.
          + unfold tryInvDep; cbn beta iota; rewrite decodeVS_embedVS;
              reflexivity.
      Qed.

      Lemma carriesb_reduce : forall R D pub r p m,
          carriesb (carriedDeps (reduceDeps R D pub r)) p m = true <->
          exists vs, Source.DependencyRel.In (p, (m, vs)) D /\
            exactb R pub r p m = true.
      Proof.
        intros R D pub r p m; unfold carriesb.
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

      Lemma agreement_versions : forall R D pub r n v m,
          decodeVS (Reduced.versions (reduceReal R D pub r)
                      (Name.Agreement n v m)) =
          Locality.depRange D (n, v) m.
      Proof.
        intros R D pub r n v m; apply VSet.ext; intro u.
        rewrite mem_decodeVS, Reduced.mem_versions, mem_reduceReal,
          Locality.mem_depRange.
        split.
        - intro H; inversion H as [| | n1 v1 m1 vs u1 HD Hu]; subst.
          exists vs; auto.
        - intros [vs [HD Hu]]; econstructor; eassumption.
      Qed.

      Lemma mem_mergedDeps : forall R' C n v m vs,
          Source.DependencyRel.In ((n, v), (m, vs)) (mergedDeps R' C) <->
          (exists u, Reduced.PackageSet.In (Name.Agreement n v m, u) R') /\
          carriesb C (n, v) m = false /\
          vs = decodeVS (Reduced.versions R' (Name.Agreement n v m)).
      Proof.
        intros R' C n v m vs; unfold mergedDeps.
        rewrite SOtpd.mem_filterMap; split.
        - intros [[x u] [Hx Hf]]; cbn beta iota in Hf.
          destruct x as [n' q | n' v' m' q | n' v' m']; try discriminate Hf.
          destruct (carriesb C (n', v') m') eqn:Hc; [discriminate Hf |].
          injection Hf as E1 E2 E3 E4; subst.
          split; [exists u; exact Hx | auto].
        - intros [[u Hu] [Hc ->]].
          exists (Name.Agreement n v m, u); split; [exact Hu | cbn beta iota].
          rewrite Hc; reflexivity.
      Qed.

      Lemma soleb_reduce : forall R D pub r,
          soleb r (reduceReal R D pub r) = soleOriginb R D pub r.
      Proof.
        intros R D pub r; unfold soleb, soleOriginb; f_equal.
        apply Bool.eq_true_iff_eq.
        rewrite Reduced.PackageSet.exists_spec', PackageSet.exists_spec'.
        split.
        - intros [[x w] [Hx Hb]]; cbn beta iota in Hb.
          destruct x as [n q | | ]; try discriminate Hb.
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
          exists (Name.Occurrence n (n, v), v); split.
          + apply mem_reduceReal; constructor;
              [exact HR | apply mem_origins; auto].
          + cbn beta iota.
            apply Bool.negb_true_iff, PackageEqb.eqb_false_iff; exact Hne.
      Qed.

      Theorem liftReal_reduceReal : forall R D pub r,
          liftReal (reduceReal R D pub r) = R.
      Proof.
        intros R D pub r; apply PackageSet.ext; intros [n v].
        unfold liftReal; rewrite SOtp.mem_filterMap; split.
        - intros [[x w] [Hx Hf]]; cbn beta iota in Hf.
          destruct x as [n' q | | ]; try discriminate Hf.
          injection Hf as E1 E2; subst.
          exact (proj1 (occurrence_mem_reduceReal R D pub r _ _ _ Hx)).
        - intro HR; exists (Name.Occurrence n r, v); split; [| reflexivity].
          apply mem_reduceReal; constructor; [exact HR | apply root_origin].
      Qed.

      Theorem liftDeps_reduceDeps : forall R D pub r,
          liftDeps (reduceReal R D pub r) (reduceDeps R D pub r) =
          normalDeps R D pub r.
      Proof.
        intros R D pub r; apply Source.DependencyRel.ext;
          intros [[n v] [m vs]].
        unfold liftDeps.
        rewrite Source.DependencyRel.union_spec, mem_carriedDeps,
          mem_mergedDeps, mem_normalDeps, agreement_versions.
        apply or_iff_compat_l; split.
        - intros [[u Hu] [Hc ->]].
          apply mem_reduceReal in Hu.
          inversion Hu as [| | n1 v1 m1 us u1 HD Hu1]; subst.
          assert (He : exactb R pub r (n, v) m = false).
          { destruct (exactb R pub r (n, v) m) eqn:E; [| reflexivity].
            assert (C : carriesb (carriedDeps (reduceDeps R D pub r))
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

      Lemma pub_witness : forall R D pub r n v m,
          PublicDependencyRel.In ((n, v), m) pub \/
            (soleOriginb R D pub r = true /\ (n, v) = r) ->
          exists q, PackageSet.In q (origins R D pub r) /\
            Carried pub q (n, v) m /\
            orb (negb (PackageEqb.eqb q (n, v)))
              (andb (soleOriginb R D pub r) (PackageEqb.eqb q r)) = true.
      Proof.
        intros R D pub r n v m [Hpub | [Hs Er]].
        - destruct (PackageEqb.eqb (n, v) r) eqn:Er.
          + apply PackageEqb.eqb_true_iff in Er.
            destruct (soleOriginb R D pub r) eqn:Hs.
            * exists r; split; [apply root_origin |].
              split; [left; exact Hpub |].
              rewrite PackageEqb.eqb_refl; apply Bool.orb_true_iff; right;
                reflexivity.
            * destruct (soleOriginb_false R D pub r Hs)
                as [q [HqR [Hpriv Hne]]].
              exists q; split; [apply mem_origins; auto |].
              split; [left; exact Hpub |].
              apply Bool.orb_true_iff; left.
              apply Bool.negb_true_iff, PackageEqb.eqb_false_iff.
              congruence.
          + apply PackageEqb.eqb_false_iff in Er.
            exists r; split; [apply root_origin |].
            split; [left; exact Hpub |].
            apply Bool.orb_true_iff; left.
            apply Bool.negb_true_iff, PackageEqb.eqb_false_iff; congruence.
        - exists r; split; [apply root_origin |].
          split; [right; exact Er |].
          rewrite Hs, PackageEqb.eqb_refl; apply Bool.orb_true_iff; right;
            reflexivity.
      Qed.

      Theorem liftPub_reduceDeps : forall R D pub r,
          liftPub r (reduceReal R D pub r) (reduceDeps R D pub r) =
          normalPub R D pub r.
      Proof.
        intros R D pub r; apply PublicDependencyRel.ext; intros [[n v] m].
        unfold liftPub; rewrite soleb_reduce, SOtdu.mem_filterMap,
          mem_normalPub.
        split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He; revert Hf.
          destruct He as [n1 v1 q | n1 v1 m1 vs q HD Hq Hc
                         | n1 v1 m1 vs q u | n1 v1 m1 vs q u];
            unfold tryInvPub; cbn beta iota; intro Hf; try discriminate Hf.
          destruct (orb (negb (PackageEqb.eqb q (n1, v1)))
                      (andb (soleOriginb R D pub r) (PackageEqb.eqb q r)))
            eqn:Hb; [| discriminate Hf].
          injection Hf as E1 E2 E3; subst.
          split; [exists vs; exact HD |].
          rewrite Bool.orb_true_iff, Bool.negb_true_iff,
            PackageEqb.eqb_false_iff, Bool.andb_true_iff,
            PackageEqb.eqb_true_iff in Hb.
          destruct Hc as [Hpub | Eq]; [left; exact Hpub | subst q].
          destruct Hb as [Hne | [Hs Er]]; [congruence | right; auto].
        - intros [[vs HD] Hb].
          destruct (pub_witness R D pub r n v m Hb) as [q [Hq [Hc Hb']]].
          exists ((Name.Occurrence n q, v),
                  (Name.Intermediate n v m q, embedVS vs)); split.
          + apply mem_reduceDeps; constructor; assumption.
          + unfold tryInvPub; cbn beta iota; rewrite Hb'; reflexivity.
      Qed.

      Theorem visibility_lift_reduce : forall R D pub r,
          lift (embedRoot r) (reduceReal R D pub r) (reduceDeps R D pub r) =
          Some (normalForm (R, D, pub, r)).
      Proof.
        intros R D pub r; unfold lift, embedRoot, tryInvRoot; cbn beta iota.
        rewrite liftReal_reduceReal, liftDeps_reduceDeps, liftPub_reduceDeps;
          reflexivity.
      Qed.

      Lemma normalDeps_real : forall R D pub r p m vs,
          PackageSet.In p R ->
          Source.DependencyRel.In (p, (m, vs)) (normalDeps R D pub r) <->
          Source.DependencyRel.In (p, (m, vs)) D.
      Proof.
        intros R D pub r p m vs HR; rewrite mem_normalDeps.
        assert (He : exactb R pub r p m = true)
          by (apply exactb_iff; left; exact HR).
        rewrite He; split; [| intro HD; left; auto].
        intros [[HD _] | [_ [E _]]]; [exact HD | discriminate E].
      Qed.

      Lemma normal_concurrent_iff : forall R D pub r (g : V.t -> V.t) S pi,
          Concurrent.IsResolution
            (Concurrent.MkInst R (normalDeps R D pub r) g r) S pi <->
          Concurrent.IsResolution (Concurrent.MkInst R D g r) S pi.
      Proof.
        intros R D pub r g S pi; split;
          intros [Hsub Hroot Hpc Hpif Hvg Hps]; constructor;
          cbn [Concurrent.inst_real Concurrent.inst_deps Concurrent.inst_gran
            Concurrent.inst_root] in *; try assumption;
          intros p Hp n vs HD; apply (Hpc p Hp n vs);
          apply (normalDeps_real R D pub r p n vs (Hsub _ Hp)); exact HD.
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

      Lemma inSub_closed : forall R D pub r S pi,
          Concurrent.IsResolution (Concurrent.MkInst R D (fun v => v) r) S pi ->
          Concurrent.ParentDependency (Concurrent.MkInst R D (fun v => v) r)
            pi ->
          soleOriginb R D pub r = true ->
          forall y x, InSub pub pi r y -> ParentRel.In (x, y) pi ->
            InSub pub pi r x.
      Proof.
        intros R D pub r S pi Hconc Hdep Hs y [n v] Hy He.
        destruct (Package.eq_dec y r) as [-> | Hne];
          [apply Children; exact He |].
        destruct y as [m u].
        destruct (Hdep _ _ _ _ He) as [vs [HD _]].
        apply (PublicPropagation pub pi r (m, u) n v Hy He).
        apply (not_priv_pub D pub (m, u) n vs); [| exact HD].
        intro Hpriv; apply Hne.
        apply (soleOriginb_true R D pub r Hs); [| exact Hpriv].
        apply (Concurrent.res_subset _ _ _ Hconc).
        exact (proj2 (Concurrent.res_parent_subset _ _ _ Hconc _ _ He)).
      Qed.

      (* Outside Origin Visibility a package's subgraph can reach r and,
         through r, the children that r's private dependencies hide; and
         outside Parent Dependency a parent edge reads pub where no
         dependency is. The normal form loses both readings. *)
      Theorem visibility_lift_reduce_resolution_iff : forall R D pub r S pi,
          OriginVisibility D pub r S pi ->
          Concurrent.ParentDependency (Concurrent.MkInst R D (fun v => v) r)
            pi ->
          (let '(R', D', pub', r') := normalForm (R, D, pub, r) in
           IsResolution R' D' pub' r' S pi) <-> IsResolution R D pub r S pi.
      Proof.
        intros R D pub r S pi Hov Hdep; unfold normalForm; cbn beta iota.
        split.
        - intros [Hconc Hvv].
          constructor;
            [exact (proj1 (normal_concurrent_iff _ _ _ _ _ _ _) Hconc) |].
          assert (Hf : forall q n v, ParentRel.In ((n, v), q) pi ->
                    PublicDependencyRel.In (q, n) pub ->
                    PublicDependencyRel.In (q, n) (normalPub R D pub r)).
          { intros [m u] n v He Hm.
            destruct (Hdep _ _ _ _ He) as [vs [HD _]].
            apply mem_normalPub; split; [exists vs; exact HD | left; exact Hm].
          }
          intros p Hp n v v' H1 H2.
          exact (Hvv p Hp n v v' (inSub_mono _ _ _ _ _ Hf H1)
                   (inSub_mono _ _ _ _ _ Hf H2)).
        - intros [Hconc Hvv].
          constructor;
            [exact (proj2 (normal_concurrent_iff _ _ _ _ _ _ _) Hconc) |].
          intros p Hp n v v' H1 H2.
          destruct (soleOriginb R D pub r) eqn:Hs.
          + assert (Hrp : InSub pub pi r p).
            { destruct (Hov p Hp) as [q [[-> | [HqS Hpriv]] Hq]]; [exact Hq |].
              rewrite (soleOriginb_true R D pub r Hs q
                         (Concurrent.res_subset _ _ _ Hconc _ HqS)
                         Hpriv) in Hq.
              exact Hq. }
            pose proof (inSub_closed R D pub r S pi Hconc Hdep Hs) as Hcl.
            exact (Hvv r (Concurrent.res_root_mem _ _ _ Hconc) n v v'
                     (inSub_within _ _ _ Hcl p Hrp _ _ H1)
                     (inSub_within _ _ _ Hcl p Hrp _ _ H2)).
          + assert (Hb : forall q n v, ParentRel.In ((n, v), q) pi ->
                      PublicDependencyRel.In (q, n) (normalPub R D pub r) ->
                      PublicDependencyRel.In (q, n) pub).
            { intros q m u _ H; apply mem_normalPub in H.
              destruct H as [_ [H | [E _]]]; [exact H | congruence]. }
            exact (Hvv p Hp n v v' (inSub_mono _ _ _ _ _ Hb H1)
                     (inSub_mono _ _ _ _ _ Hb H2)).
      Qed.

      Lemma normalDeps_entry : forall R D pub r p m vs,
          Source.DependencyRel.In (p, (m, vs)) (normalDeps R D pub r) ->
          exists us, Source.DependencyRel.In (p, (m, us)) D.
      Proof.
        intros R D pub r p m vs H; apply mem_normalDeps in H.
        destruct H as [[HD _] | [H _]]; [exists vs; exact HD | exact H].
      Qed.

      Lemma exactb_normalPub : forall R D pub r p m,
          (exists us, Source.DependencyRel.In (p, (m, us)) D) ->
          exactb R (normalPub R D pub r) r p m = exactb R pub r p m.
      Proof.
        intros R D pub r p m HD; apply Bool.eq_true_iff_eq.
        rewrite !exactb_iff, mem_normalPub; split.
        - intros [H | [H | [_ [H | [_ H]]]]]; auto.
        - intros [H | [H | H]]; auto.
      Qed.

      Lemma depRange_normalDeps : forall R D pub r p m,
          exactb R pub r p m = false ->
          Locality.depRange (normalDeps R D pub r) p m =
          Locality.depRange D p m.
      Proof.
        intros R D pub r p m He; apply VSet.ext; intro u.
        rewrite !Locality.mem_depRange; split.
        - intros [vs [H Hu]]; apply mem_normalDeps in H.
          destruct H as [[_ E] | [_ [_ [_ ->]]]]; [congruence |].
          apply Locality.mem_depRange; exact Hu.
        - intros [vs [HD Hu]].
          exists (Locality.depRange D p m); split;
            [| apply Locality.mem_depRange; exists vs; auto].
          apply mem_normalDeps; right.
          split; [exists vs; exact HD | split; [exact He | split]];
            [| reflexivity].
          apply Bool.not_true_iff_false; rewrite VSet.is_empty_spec.
          intro Hemp; apply (Hemp u), Locality.mem_depRange.
          exists vs; auto.
      Qed.

      Lemma priv_normal : forall R D pub r p,
          PackageSet.In p R -> p <> r ->
          Priv (normalDeps R D pub r) (normalPub R D pub r) p <->
          Priv D pub p.
      Proof.
        intros R D pub r p HR Hne; unfold Priv.
        setoid_rewrite (normalDeps_real R D pub r p _ _ HR).
        setoid_rewrite mem_normalPub; split.
        - intros [m [vs [HD Hn]]]; exists m, vs; split; [exact HD |].
          intro Hp; apply Hn; split; [exists vs; exact HD | left; exact Hp].
        - intros [m [vs [HD Hn]]]; exists m, vs; split; [exact HD |].
          intros [_ [Hp | [_ E]]]; [exact (Hn Hp) | exact (Hne E)].
      Qed.

      Lemma soleOriginb_normal : forall R D pub r,
          soleOriginb R (normalDeps R D pub r) (normalPub R D pub r) r =
          soleOriginb R D pub r.
      Proof.
        intros R D pub r; unfold soleOriginb; f_equal.
        apply Bool.eq_true_iff_eq; rewrite !PackageSet.exists_spec'.
        split; intros [p [HR Hb]]; exists p; split; try exact HR;
          rewrite Bool.andb_true_iff, Bool.negb_true_iff,
            PackageEqb.eqb_false_iff, privb_iff in Hb |- *;
          destruct Hb as [Hpriv Hne]; split; try exact Hne;
          [apply (priv_normal R D pub r p HR Hne) |
           apply (priv_normal R D pub r p HR Hne)]; exact Hpriv.
      Qed.

      Theorem visibility_lift_reduce_idem : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intros [[[R D] pub] r]; unfold normalForm; cbn beta iota.
        set (Dn := normalDeps R D pub r); set (Pn := normalPub R D pub r).
        enough (E : normalDeps R Dn Pn r = Dn /\ normalPub R Dn Pn r = Pn)
          by (destruct E as [-> ->]; reflexivity).
        split.
        - apply Source.DependencyRel.ext; intros [p [m vs]].
          rewrite (mem_normalDeps R Dn Pn r p m vs).
          destruct (exactb R pub r p m) eqn:He.
          + split.
            * intros [[H _] | [[us H] [E _]]]; [exact H |].
              pose proof (exactb_normalPub R D pub r p m
                   (normalDeps_entry _ _ _ _ _ _ _ H)) as Ex;
                fold Pn in Ex; congruence.
            * intro H; left; split; [exact H |].
              pose proof (exactb_normalPub R D pub r p m
                   (normalDeps_entry _ _ _ _ _ _ _ H)) as Ex;
                fold Pn in Ex; congruence.
          + assert (Hr : Locality.depRange Dn p m = Locality.depRange D p m)
              by exact (depRange_normalDeps R D pub r p m He).
            rewrite Hr; split.
            * intros [[H E] | [[us H] [_ [Hz ->]]]].
              -- pose proof (exactb_normalPub R D pub r p m
                      (normalDeps_entry _ _ _ _ _ _ _ H)) as Ex;
                   fold Pn in Ex; congruence.
              -- apply mem_normalDeps; right.
                 split; [exact (normalDeps_entry _ _ _ _ _ _ _ H) |].
                 split; [exact He | split; [exact Hz | reflexivity]].
            * intro H; apply mem_normalDeps in H.
              destruct H as [[_ E] | [Hex [_ [Hz ->]]]]; [congruence |].
              right; split.
              -- exists (Locality.depRange D p m); apply mem_normalDeps.
                 right; split; [exact Hex |].
                 split; [exact He | split; [exact Hz | reflexivity]].
              -- split; [| split; [exact Hz | reflexivity]].
                 pose proof (exactb_normalPub R D pub r p m Hex) as Ex.
                 fold Pn in Ex; congruence.
        - assert (Hs0 : soleOriginb R Dn Pn r = soleOriginb R D pub r)
            by exact (soleOriginb_normal R D pub r).
          apply PublicDependencyRel.ext; intros [p m].
          rewrite (mem_normalPub R Dn Pn r p m), Hs0; split.
          + intros [[vs H] [Hp | Hs]]; [exact Hp |].
            apply mem_normalPub; split;
              [exact (normalDeps_entry _ _ _ _ _ _ _ H) | right; exact Hs].
          + intro H; split; [| left; exact H].
            apply mem_normalPub in H; destruct H as [[vs HD] Hb].
            exists vs; apply mem_normalDeps; left; split; [exact HD |].
            apply exactb_iff.
            destruct Hb as [Hp | [_ ->]];
              [right; right; exact Hp | right; left; reflexivity].
      Qed.
    End Lifting.
  End Reduction.
End Visibility.
