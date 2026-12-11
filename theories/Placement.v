From Stdlib Require Import MSets List Lia PeanoNat.
From Stdlib Require FMapAVL FMapFacts OrdersAlt.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

Create HintDb cmp_plc.
Create Rewrite HintDb cmp_plc.

Module Placement (N V : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  (* A location is stored deepest name first, so its parent is its tail. *)
  Module Location := ListUOT N.
  Module LayoutElt := PairUOT Location Package.
  Module LayoutRel := FSetUOT LayoutElt.

  Definition par (l : Location.t) : Location.t :=
    match l with nil => nil | _ :: l' => l' end.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : Source.DependencyRel.t
    ; inst_peers : Source.DependencyRel.t
    ; inst_optDeps : Source.DependencyRel.t
    ; inst_optPeers : Source.DependencyRel.t
    ; inst_root : Package.t }.

  Definition rel (I : Inst) (peer optional : bool) : Source.DependencyRel.t :=
    match peer, optional with
    | false, false => inst_deps I
    | true, false => inst_peers I
    | false, true => inst_optDeps I
    | true, true => inst_optPeers I
    end.

  Definition land (peer : bool) (l : Location.t) : Location.t :=
    if peer then par l else l.

  Module SOlp := SetOps LayoutElt Package LayoutRel PackageSet.
  Definition occupants (L : LayoutRel.t) (l : Location.t) (a : N.t) : VSet.t :=
    Source.versions
      (SOlp.filterMap (fun '(l', p) =>
           if Location.eq_dec l' l then Some p else None) L)
      a.

  Lemma mem_occupants : forall L l a v,
      VSet.In v (occupants L l a) <-> LayoutRel.In (l, (a, v)) L.
  Proof.
    intros L l a v; unfold occupants.
    rewrite Source.mem_versions, SOlp.mem_filterMap; split.
    - intros [[l' p] [Hin H]]; cbn beta iota in H.
      destruct (Location.eq_dec l' l) as [-> |]; [| discriminate H].
      injection H as ->; exact Hin.
    - intro H; exists (l, (a, v)); split; [exact H | cbn beta iota].
      apply dec_refl.
  Qed.

  Fixpoint walk (L : LayoutRel.t) (l : Location.t) (a : N.t)
      : option (Location.t * V.t) :=
    match VSet.choose (occupants L l a) with
    | Some v => Some (l, v)
    | None => match l with nil => None | _ :: l' => walk L l' a end
    end.

  Inductive Suffix (l' : Location.t) : Location.t -> Prop :=
  | SuffixRefl : Suffix l' l'
  | SuffixCons : forall b l, Suffix l' l -> Suffix l' (b :: l).

  Definition Resolves (L : LayoutRel.t) (l la : Location.t) (n : N.t)
      (vs : VSet.t)
      : Prop :=
    exists l' u, walk L l n = Some (l', u) /\ Suffix l' la /\ VSet.In u vs.

  Definition Meets (L : LayoutRel.t) (l la : Location.t) (n : N.t) (vs : VSet.t)
      (optional : bool) : Prop :=
    Resolves L l la n vs \/ (optional = true /\ walk L l n = None).

  Definition Holds (I : Inst) (L : LayoutRel.t) (l : Location.t)
      (p : Package.t) : Prop :=
    forall peer optional n vs,
      Source.DependencyRel.In (p, (n, vs)) (rel I peer optional) ->
      Meets L l (land peer l) n vs optional.

  Record IsResolution (I : Inst) (L : LayoutRel.t) : Prop :=
    { res_subset :
        forall l p, LayoutRel.In (l, p) L -> PackageSet.In p (inst_real I)
    ; res_location_unique :
        forall l a v v', LayoutRel.In (l, (a, v)) L ->
          LayoutRel.In (l, (a, v')) L ->
        v = v'
    ; res_tree :
        forall b l p, LayoutRel.In (b :: l, p) L ->
        exists u, LayoutRel.In (l, (b, u)) L
    ; res_root : Holds I L nil (inst_root I)
    ; res_dep_resolution :
        forall l a v, LayoutRel.In (l, (a, v)) L -> Holds I L (a :: l) (a, v) }.

  Definition Depth (depth : nat) (L : LayoutRel.t) : Prop :=
    forall l p, LayoutRel.In (l, p) L -> length l < depth.

  Lemma suffix_length : forall l' l, Suffix l' l -> length l' <= length l.
  Proof. induction 1; cbn [length]; lia. Qed.

  Lemma walk_found : forall L l a l' u,
      walk L l a = Some (l', u) -> LayoutRel.In (l', (a, u)) L /\ Suffix l' l.
  Proof.
    intros L l a; induction l as [| b l IH]; intros l' u H; cbn [walk] in H.
    - destruct (VSet.choose (occupants L nil a)) as [v |] eqn:Hc;
        [| discriminate H].
      injection H as <- <-; split; [| constructor].
      apply mem_occupants, VSet.choose_spec1; exact Hc.
    - destruct (VSet.choose (occupants L (b :: l) a)) as [v |] eqn:Hc.
      + injection H as <- <-; split; [| constructor].
        apply mem_occupants, VSet.choose_spec1; exact Hc.
      + destruct (IH _ _ H) as [Hin Hs].
        split; [exact Hin | constructor; exact Hs].
  Qed.

  Lemma suffix_trans : forall l1 l2 l3,
      Suffix l1 l2 -> Suffix l2 l3 -> Suffix l1 l3.
  Proof.
    intros l1 l2 l3 H1 H2; induction H2; [exact H1 | constructor; assumption].
  Qed.

  Definition Edge (I : Inst) (p : Package.t) (n : N.t) : Prop :=
    exists peer optional vs,
      Source.DependencyRel.In (p, (n, vs)) (rel I peer optional).

  Inductive Reaches (I : Inst) (L : LayoutRel.t) : LayoutElt.t -> Prop :=
  | ReachesRoot : forall n l' u,
      Edge I (inst_root I) n -> walk L nil n = Some (l', u) ->
      Reaches I L (l', (n, u))
  | ReachesStep : forall l a v n l' u,
      Reaches I L (l, (a, v)) -> Edge I (a, v) n ->
      walk L (a :: l) n = Some (l', u) -> Reaches I L (l', (n, u)).

  Lemma reaches_in : forall I L o, Reaches I L o -> LayoutRel.In o L.
  Proof.
    intros I L o H; destruct H as [n l' u _ Hw | l a v n l' u _ _ Hw];
      exact (proj1 (walk_found _ _ _ _ _ Hw)).
  Qed.

  Lemma reaches_parented : forall I L l a v, Reaches I L (l, (a, v)) ->
      forall b l', Suffix (b :: l') (a :: l) ->
      exists u, LayoutRel.In (l', (b, u)) L.
  Proof.
    intros I L l a v H.
    assert (Hg : forall o, Reaches I L o ->
               forall b l', Suffix (b :: l') (fst (snd o) :: fst o) ->
               exists u, LayoutRel.In (l', (b, u)) L).
    { intros o Ho; induction Ho as [n l0 u _ Hw | l1 a0 v0 n l0 u _ IH _ Hw];
        intros b l' Hs; cbn [fst snd] in *;
        apply walk_found in Hw; destruct Hw as [Hin Hs0];
        inversion Hs as [| b2 l2 Hs1]; subst;
        try (exists u; exact Hin).
      - inversion Hs0; subst; inversion Hs1.
      - exact (IH b l' (suffix_trans _ _ _ Hs1 Hs0)). }
    exact (Hg (l, (a, v)) H).
  Qed.

  Lemma walk_restrict : forall L L' l a l' u,
      (forall o, LayoutRel.In o L' -> LayoutRel.In o L) ->
      (forall l a v v', LayoutRel.In (l, (a, v)) L ->
        LayoutRel.In (l, (a, v')) L ->
         v = v') ->
      walk L l a = Some (l', u) -> LayoutRel.In (l', (a, u)) L' ->
      walk L' l a = Some (l', u).
  Proof.
    intros L L' l a l' u Hsub Hocc.
    assert (Hnone : forall l, VSet.choose (occupants L l a) = None ->
               VSet.choose (occupants L' l a) = None).
    { intros l0 Hc; apply VSet.choose_spec2 in Hc.
      destruct (VSet.choose (occupants L' l0 a)) as [v |] eqn:Hc';
        [| reflexivity].
      apply VSet.choose_spec1, mem_occupants, Hsub in Hc'.
      destruct (Hc v); apply mem_occupants; exact Hc'. }
    assert (Hsome : forall l v, VSet.choose (occupants L l a) = Some v ->
               LayoutRel.In (l, (a, v)) L' ->
               VSet.choose (occupants L' l a) = Some v).
    { intros l0 v Hc Hin; apply VSet.choose_spec1, mem_occupants in Hc.
      destruct (VSet.choose (occupants L' l0 a)) as [v' |] eqn:Hc'.
      - apply VSet.choose_spec1, mem_occupants, Hsub in Hc'.
        rewrite (Hocc _ _ _ _ Hc' Hc); reflexivity.
      - apply VSet.choose_spec2 in Hc'; destruct (Hc' v).
        apply mem_occupants; exact Hin. }
    induction l as [| b l IH]; intros Hw Hin; cbn [walk] in Hw |- *.
    - destruct (VSet.choose (occupants L nil a)) as [v |] eqn:Hc;
        [| discriminate Hw].
      injection Hw as <- <-; rewrite (Hsome _ _ Hc Hin); reflexivity.
    - destruct (VSet.choose (occupants L (b :: l) a)) as [v |] eqn:Hc.
      + injection Hw as <- <-; rewrite (Hsome _ _ Hc Hin); reflexivity.
      + rewrite (Hnone _ Hc); exact (IH Hw Hin).
  Qed.

  Lemma walk_none_restrict : forall L L' l a,
      (forall o, LayoutRel.In o L' -> LayoutRel.In o L) ->
      walk L l a = None -> walk L' l a = None.
  Proof.
    intros L L' l a Hsub.
    assert (Hnone : forall l, VSet.choose (occupants L l a) = None ->
               VSet.choose (occupants L' l a) = None).
    { intros l0 Hc; apply VSet.choose_spec2 in Hc.
      destruct (VSet.choose (occupants L' l0 a)) as [v |] eqn:Hc';
        [| reflexivity].
      apply VSet.choose_spec1, mem_occupants, Hsub in Hc'.
      destruct (Hc v); apply mem_occupants; exact Hc'. }
    induction l as [| b l IH]; intro Hw; cbn [walk] in Hw |- *;
      destruct (VSet.choose (occupants L _ a)) eqn:Hc; try discriminate Hw;
      rewrite (Hnone _ Hc); [reflexivity | exact (IH Hw)].
  Qed.

  Definition Settled (I : Inst) (L : LayoutRel.t) (l : Location.t) : Prop :=
    forall b l' u, Suffix (b :: l') l -> LayoutRel.In (l', (b, u)) L ->
    Reaches I L (l', (b, u)).

  Lemma reaches_settled : forall I L,
      (forall l a v v', LayoutRel.In (l, (a, v)) L ->
        LayoutRel.In (l, (a, v')) L ->
         v = v') ->
      forall l a v, Reaches I L (l, (a, v)) -> Settled I L (a :: l).
  Proof.
    intros I L Hocc.
    assert (Hstep : forall l n l' u, Settled I L l ->
               walk L l n = Some (l', u) -> Reaches I L (l', (n, u)) ->
               Settled I L (n :: l')).
    { intros l n l' u Hset Hw Hr b l'' u' Hs Hin.
      inversion Hs as [| b0 l0 Hs']; subst.
      - assert (u' = u) as -> by exact (Hocc _ _ _ _ Hin (reaches_in _ _ _ Hr)).
        exact Hr.
      - apply (Hset b l'' u'); [| exact Hin].
        exact (suffix_trans _ _ _ Hs' (proj2 (walk_found _ _ _ _ _ Hw))). }
    enough (Hg : forall o, Reaches I L o -> Settled I L (fst (snd o) :: fst o))
      by (intros l a v H; exact (Hg _ H)).
    intros o H; induction H as [n l' u He Hw | l a v n l' u Hr IH He Hw];
      cbn [fst snd] in *.
    - apply (Hstep nil n l' u);
        [| exact Hw | exact (ReachesRoot I L n l' u He Hw)].
      intros b l u' Hs; inversion Hs.
    - apply (Hstep (a :: l) n l' u IH Hw).
      exact (ReachesStep I L l a v n l' u Hr He Hw).
  Qed.

  Lemma reaches_resolution : forall I L L',
      (forall l p, LayoutRel.In (l, p) L -> PackageSet.In p (inst_real I)) ->
      (forall l a v v', LayoutRel.In (l, (a, v)) L ->
        LayoutRel.In (l, (a, v')) L ->
         v = v') ->
      Holds I L nil (inst_root I) ->
      (forall l a v, LayoutRel.In (l, (a, v)) L -> Holds I L (a :: l) (a, v)) ->
      (forall o, LayoutRel.In o L' <-> LayoutRel.In o L /\ Reaches I L o) ->
      IsResolution I L'.
  Proof.
    intros I L L' Hsub Hocc Hroot Hdeps HL'.
    assert (HinL : forall o, LayoutRel.In o L' -> LayoutRel.In o L)
      by (intros o H; exact (proj1 (proj1 (HL' o) H))).
    assert (Hin' : forall o, Reaches I L o -> LayoutRel.In o L')
      by (intros o H; apply HL'; split; [exact (reaches_in _ _ _ H) | exact H]).
    assert (Hholds : forall l p, Holds I L l p ->
               (forall n l' u, Edge I p n -> walk L l n = Some (l', u) ->
                  Reaches I L (l', (n, u))) ->
               Holds I L' l p).
    { intros l p Hh Hr peer optional n vs HE.
      assert (He : Edge I p n) by (exists peer, optional, vs; exact HE).
      destruct (Hh _ _ _ _ HE) as [[l' [u [Hw [Hs Hu]]]] | [Ho Hw]].
      - left; exists l', u; split; [| split; assumption].
        apply (walk_restrict L L' l n l' u HinL Hocc Hw), Hin'.
        exact (Hr _ _ _ He Hw).
      - right; split; [exact Ho |].
        exact (walk_none_restrict L L' l n HinL Hw). }
    constructor.
    - intros l p H; exact (Hsub _ _ (HinL _ H)).
    - intros l a v v' H H'; exact (Hocc _ _ _ _ (HinL _ H) (HinL _ H')).
    - intros b l [a v] H; apply HL' in H; destruct H as [_ Hr].
      destruct (reaches_parented I L _ _ _ Hr b l) as [u Hu];
        [constructor; constructor |].
      exists u; apply Hin'.
      apply (reaches_settled I L Hocc _ _ _ Hr b l u); [| exact Hu].
      cbn [fst snd]; constructor; constructor.
    - apply (Hholds _ _ Hroot); intros n l' u He Hw.
      exact (ReachesRoot I L n l' u He Hw).
    - intros l a v H; apply HL' in H; destruct H as [HL Hr].
      apply (Hholds _ _ (Hdeps _ _ _ HL)); intros n l' u He Hw.
      exact (ReachesStep I L l a v n l' u Hr He Hw).
  Qed.

  Theorem reaches_restriction : forall I L L',
      IsResolution I L ->
      (forall o, LayoutRel.In o L' <-> LayoutRel.In o L /\ Reaches I L o) ->
      IsResolution I L'.
  Proof.
    intros I L L' [Hsub Hocc _ Hroot Hdeps].
    exact (reaches_resolution I L L' Hsub Hocc Hroot Hdeps).
  Qed.

  Definition allRel (I : Inst) : Source.DependencyRel.t :=
    Source.DependencyRel.union
      (Source.DependencyRel.union (inst_deps I) (inst_peers I))
      (Source.DependencyRel.union (inst_optDeps I) (inst_optPeers I)).

  Lemma mem_allRel : forall I p n vs,
      Source.DependencyRel.In (p, (n, vs)) (allRel I) <->
      exists peer optional,
        Source.DependencyRel.In (p, (n, vs)) (rel I peer optional).
  Proof.
    intros I p n vs; unfold allRel;
      rewrite !Source.DependencyRel.union_spec; split.
    - intros [[H | H] | [H | H]];
        [exists false, false | exists true, false
        | exists false, true | exists true, true]; exact H.
    - intros [[|] [[|] H]]; cbn [rel] in H; tauto.
  Qed.

  Module SOdl :=
    SetOps Source.DependencyElt LayoutElt Source.DependencyRel LayoutRel.
  Definition landings (I : Inst) (L : LayoutRel.t) (l : Location.t)
      (p : Package.t)
      : LayoutRel.t :=
    SOdl.filterMap (fun '(q, (n, _)) =>
        if Package.eq_dec q p
        then match walk L l n with
             | Some (l', u) => Some (l', (n, u))
             | None => None
             end
        else None)
      (allRel I).

  Lemma mem_landings : forall I L l p o,
      LayoutRel.In o (landings I L l p) <->
      exists n l' u, Edge I p n /\ walk L l n = Some (l', u) /\
        o = (l', (n, u)).
  Proof.
    intros I L l p o; unfold landings; rewrite SOdl.mem_filterMap; split.
    - intros [[q [n vs]] [Hin H]]; cbn beta iota in H.
      destruct (Package.eq_dec q p) as [-> |]; [| discriminate H].
      destruct (walk L l n) as [[l' u] |] eqn:Hw; [| discriminate H].
      injection H as <-; exists n, l', u.
      split; [| split; [exact Hw | reflexivity]].
      apply mem_allRel in Hin; destruct Hin as [peer [optional H]].
      exists peer, optional, vs; exact H.
    - intros [n [l' [u [[peer [optional [vs He]]] [Hw ->]]]]].
      exists (p, (n, vs)); split;
        [apply mem_allRel; exists peer, optional; exact He |].
      cbn beta iota; rewrite dec_refl, Hw; reflexivity.
  Qed.

  Module SOll := SetOps LayoutElt LayoutElt LayoutRel LayoutRel.
  Definition reachStep (I : Inst) (L os : LayoutRel.t) : LayoutRel.t :=
    LayoutRel.union (landings I L nil (inst_root I))
      (SOll.unionMap (fun o => landings I L (fst (snd o) :: fst o) (snd o))
         os).

  Fixpoint reachN (I : Inst) (L : LayoutRel.t) (k : nat) : LayoutRel.t :=
    match k with
    | O => LayoutRel.empty
    | S k' => reachStep I L (reachN I L k')
    end.

  (* Fixpoints recurse structurally, so the closure iterates on fuel: a
     round that adds an occupant of L grows the set, so S (cardinal L)
     rounds reach the fixpoint (reachN_grows). *)
  Definition reachable (I : Inst) (L : LayoutRel.t) : LayoutRel.t :=
    reachN I L (S (LayoutRel.cardinal L)).

  Module LayoutRelProperties :=
    MSetProperties.WPropertiesOn LayoutElt LayoutRel.

  Lemma mem_reachStep : forall I L os o,
      LayoutRel.In o (reachStep I L os) <->
      LayoutRel.In o (landings I L nil (inst_root I)) \/
      exists l a v, LayoutRel.In (l, (a, v)) os /\
        LayoutRel.In o (landings I L (a :: l) (a, v)).
  Proof.
    intros I L os o; unfold reachStep; rewrite LayoutRel.union_spec,
      SOll.mem_unionMap; split.
    - intros [H | [[l [a v]] [Hx H]]]; [left; exact H |].
      right; exists l, a, v; split; [exact Hx | exact H].
    - intros [H | [l [a [v [Hx H]]]]]; [left; exact H |].
      right; exists (l, (a, v)); split; [exact Hx | exact H].
  Qed.

  Lemma reachStep_mono : forall I L os os',
      LayoutRel.Subset os os' ->
      LayoutRel.Subset (reachStep I L os) (reachStep I L os').
  Proof.
    intros I L os os' H o; rewrite !mem_reachStep.
    intros [Ho | [l [a [v [Hx Ho]]]]]; [left; exact Ho |].
    right; exists l, a, v; split; [exact (H _ Hx) | exact Ho].
  Qed.

  Lemma reachN_chain : forall I L k,
      LayoutRel.Subset (reachN I L k) (reachN I L (S k)).
  Proof.
    intros I L k; induction k as [| k IH]; cbn [reachN].
    - exact (LayoutRel.empty_subset _).
    - exact (reachStep_mono I L _ _ IH).
  Qed.

  Lemma reachN_reaches : forall I L k o,
      LayoutRel.In o (reachN I L k) -> Reaches I L o.
  Proof.
    intros I L k; induction k as [| k IH]; intros o H; cbn [reachN] in H;
      [destruct (LayoutRel.empty_spec H) |].
    apply mem_reachStep in H; destruct H as [H | [l [a [v [Hx H]]]]];
      apply mem_landings in H; destruct H as [n [l' [u [He [Hw ->]]]]].
    - exact (ReachesRoot I L n l' u He Hw).
    - exact (ReachesStep I L l a v n l' u (IH _ Hx) He Hw).
  Qed.

  Lemma reachN_stable : forall I L k,
      LayoutRel.Subset (reachN I L (S k)) (reachN I L k) ->
      LayoutRel.Subset (reachN I L (S (S k))) (reachN I L (S k)).
  Proof.
    intros I L k H.
    assert (E : reachN I L (S k) = reachN I L k)
      by (apply LayoutRel.ext; intro o; split;
          [apply H | apply reachN_chain]).
    change (reachN I L (S (S k))) with (reachStep I L (reachN I L (S k))).
    rewrite E; exact H.
  Qed.

  Lemma reachN_grows : forall I L k,
      LayoutRel.Subset (reachN I L (S k)) (reachN I L k) \/
      k <= LayoutRel.cardinal (reachN I L k).
  Proof.
    intros I L k; induction k as [| k IH]; [right; apply Nat.le_0_l |].
    destruct IH as [IH | IH]; [left; exact (reachN_stable I L k IH) |].
    destruct (LayoutRel.exists_ (fun o => negb (LayoutRel.mem o (reachN I L k)))
                (reachN I L (S k))) eqn:Hx.
    - right; apply LayoutRel.exists_spec' in Hx; destruct Hx as [o [Ho Hn]].
      apply Bool.negb_true_iff in Hn.
      assert (Hno : ~ LayoutRel.In o (reachN I L k))
        by (intro Hin; apply LayoutRel.mem_spec in Hin; congruence).
      assert (Hlt : LayoutRel.cardinal (reachN I L k) <
                    LayoutRel.cardinal (reachN I L (S k)))
        by (eapply LayoutRelProperties.subset_cardinal_lt;
            [exact (reachN_chain I L k) | exact Ho | exact Hno]).
      lia.
    - left; apply reachN_stable; intros o Ho.
      destruct (LayoutRel.mem o (reachN I L k)) eqn:Hm;
        [apply LayoutRel.mem_spec; exact Hm |].
      assert (LayoutRel.exists_ (fun o => negb (LayoutRel.mem o (reachN I L k)))
                (reachN I L (S k)) = true) as C
        by (apply LayoutRel.exists_spec'; exists o;
            split; [exact Ho | rewrite Hm; reflexivity]).
      congruence.
  Qed.

  Lemma reachN_in : forall I L k, LayoutRel.Subset (reachN I L k) L.
  Proof.
    intros I L k o H; exact (reaches_in _ _ _ (reachN_reaches _ _ _ _ H)).
  Qed.

  Theorem mem_reachable : forall I L o,
      LayoutRel.In o (reachable I L) <-> LayoutRel.In o L /\ Reaches I L o.
  Proof.
    intros I L o; split.
    - intro H; pose proof (reachN_reaches _ _ _ _ H) as Hr.
      split; [exact (reaches_in _ _ _ Hr) | exact Hr].
    - intros [_ H]; unfold reachable.
      assert (Hfix : forall k, k = LayoutRel.cardinal L ->
                 LayoutRel.Subset (reachStep I L (reachN I L (S k)))
                   (reachN I L (S k))).
      { intros k ->.
        destruct (reachN_grows I L (S (LayoutRel.cardinal L))) as [Hs | Hle];
          [exact Hs |].
        assert (Hc :
          LayoutRel.cardinal (reachN I L (S (LayoutRel.cardinal L))) <=
                     LayoutRel.cardinal L)
          by (eapply LayoutRelProperties.subset_cardinal;
            exact (reachN_in I L _)).
        lia. }
      specialize (Hfix _ eq_refl).
      induction H as [n l' u He Hw | l a v n l' u _ IH He Hw];
        apply Hfix, mem_reachStep.
      + left; apply mem_landings; exists n, l', u; auto.
      + right; exists l, a, v; split; [exact IH |].
        apply mem_landings; exists n, l', u; auto.
  Qed.

  (* occupants filters the whole layout, at every step of every walk; an
     index built once looks each location up instead.  It keeps a location's
     every version, so it agrees with occupants on any layout, not only one
     with a version per location. *)
  Module LocationName := PairUOT Location N.
  Module LocationNameBackport := OrdersAlt.Backport_OT LocationName.
  Module LocationMap := FMapAVL.Make LocationNameBackport.
  Module LocationMapFacts := FMapFacts.WFacts_fun LocationMap.E LocationMap.

  Definition occupantsIx (ix : LocationMap.t VSet.t) (l : Location.t) (a : N.t)
      : VSet.t :=
    match LocationMap.find (l, a) ix with
    | Some vs => vs
    | None => VSet.empty
    end.

  Definition index (L : LayoutRel.t) : LocationMap.t VSet.t :=
    LayoutRel.fold (fun o ix =>
        let '(l, (a, v)) := o in
        LocationMap.add (l, a) (VSet.add v (occupantsIx ix l a)) ix)
      L (LocationMap.empty VSet.t).

  Fixpoint walkIx (ix : LocationMap.t VSet.t) (l : Location.t) (a : N.t)
      : option (Location.t * V.t) :=
    match VSet.choose (occupantsIx ix l a) with
    | Some v => Some (l, v)
    | None => match l with nil => None | _ :: l' => walkIx ix l' a end
    end.

  Lemma occupantsIx_add : forall ix l' a' vs l a,
      occupantsIx (LocationMap.add (l', a') vs ix) l a =
      if LocationName.eq_dec (l', a') (l, a) then vs else occupantsIx ix l a.
  Proof.
    intros ix l' a' vs l a; unfold occupantsIx; rewrite LocationMapFacts.add_o.
    destruct (LocationMap.E.eq_dec (l', a') (l, a)) as [E | NE],
      (LocationName.eq_dec (l', a') (l, a)) as [E' | NE'];
      [reflexivity | destruct (NE' E) | destruct (NE E') | reflexivity].
  Qed.

  Lemma occupantsIx_index : forall L l a,
      occupantsIx (index L) l a = occupants L l a.
  Proof.
    intros L l a; apply VSet.ext; intro v; rewrite mem_occupants.
    unfold index; rewrite LayoutRel.fold_spec, <- LayoutRel.elements_spec1,
      SetoidList.InA_alt.
    assert (G : forall os ix,
               VSet.In v (occupantsIx (List.fold_left (fun ix o =>
                   let '(l, (a, v)) := o in
                   LocationMap.add (l, a) (VSet.add v (occupantsIx ix l a)) ix)
                 os ix) l a) <->
               VSet.In v (occupantsIx ix l a) \/ List.In (l, (a, v)) os).
    { induction os as [| [l' [a' v']] os IH]; intro ix;
        cbn [List.fold_left List.In]; [tauto |].
      rewrite IH, occupantsIx_add.
      destruct (LocationName.eq_dec (l', a') (l, a)) as [E | NE].
      - injection E as -> ->; rewrite VSet.add_spec.
        split; [intros [[-> | H] | H]; auto |].
        intros [H | [E | H]]; auto; injection E as ->; auto.
      - split; [intros [H | H]; auto |].
        intros [H | [E | H]]; auto; injection E as -> -> ->.
        destruct (NE eq_refl). }
    etransitivity; [exact (G _ _) |].
    unfold occupantsIx at 1; rewrite LocationMapFacts.empty_o.
    split; [intros [H | H]; [destruct (VSet.empty_spec H) |] | intro H].
    - exists (l, (a, v)); split; [reflexivity | exact H].
    - right; destruct H as [o [<- H]]; exact H.
  Qed.

  Lemma walkIx_index : forall L l a, walkIx (index L) l a = walk L l a.
  Proof.
    intros L l a; induction l as [| b l IH]; cbn [walkIx walk];
      rewrite occupantsIx_index; [reflexivity |].
    rewrite IH; reflexivity.
  Qed.

  (* reachable runs S (cardinal L) rounds, each over the whole relation, too
     slow for a driver to run.  reachableBy visits each occupant once, and
     reads its edges' directories from dirs, which a driver supplies from
     its lookups; given they are the instance's, the two agree. *)
  Definition landingsBy (dirs : Package.t -> list N.t)
      (ix : LocationMap.t VSet.t) (l : Location.t) (p : Package.t)
      : list LayoutElt.t :=
    List.fold_right (fun n acc =>
        match walkIx ix l n with
        | Some (l', u) => (l', (n, u)) :: acc
        | None => acc
        end) nil (dirs p).

  Definition visit (st : LayoutRel.t * list LayoutElt.t) (o : LayoutElt.t)
      : LayoutRel.t * list LayoutElt.t :=
    if LayoutRel.mem o (fst st) then st else
      (LayoutRel.add o (fst st), o :: snd st).

  Fixpoint reachW (dirs : Package.t -> list N.t) (ix : LocationMap.t VSet.t)
      (fuel : nat) (seen : LayoutRel.t) (todo : list LayoutElt.t) :
        LayoutRel.t :=
    match fuel, todo with
    | O, _ | _, nil => seen
    | S k, (l, (a, v)) :: todo' =>
        let '(seen', todo'') :=
          List.fold_left visit (landingsBy dirs ix (a :: l) (a, v))
            (seen, todo') in
        reachW dirs ix k seen' todo''
    end.

  (* a round visits one occupant and queues only occupants of L not yet
     seen, so cardinal L rounds empty the queue (reachW_spec) *)
  Definition reachableBy (dirs : Package.t -> list N.t) (root : Package.t)
      (L : LayoutRel.t) : LayoutRel.t :=
    let ix := index L in
    let '(seen, todo) :=
      List.fold_left visit (landingsBy dirs ix nil root)
        (LayoutRel.empty, nil) in
    reachW dirs ix (LayoutRel.cardinal L) seen todo.

  Lemma mem_landingsBy : forall dirs L l p o,
      List.In o (landingsBy dirs (index L) l p) <->
      exists n l' u, List.In n (dirs p) /\ walk L l n = Some (l', u) /\
        o = (l', (n, u)).
  Proof.
    intros dirs L l p o; unfold landingsBy.
    induction (dirs p) as [| n ns IH]; cbn [List.fold_right].
    - split; [intros [] | intros [n [l' [u [[] _]]]]].
    - rewrite (walkIx_index L l n).
      destruct (walk L l n) as [[l' u] |] eqn:Hw.
      + cbn [List.In]; rewrite IH; split.
        * intros [<- | [m [l1 [u1 [Hm [Hw1 ->]]]]]];
            [exists n, l', u | exists m, l1, u1]; cbn [List.In]; auto.
        * intros [m [l1 [u1 [[<- | Hm] [Hw1 ->]]]]].
          -- left; rewrite Hw in Hw1; injection Hw1 as -> ->; reflexivity.
          -- right; exists m, l1, u1; auto.
      + rewrite IH; split.
        * intros [m [l1 [u1 [Hm [Hw1 ->]]]]]; exists m, l1, u1.
          cbn [List.In]; auto.
        * intros [m [l1 [u1 [[<- | Hm] [Hw1 ->]]]]];
            [rewrite Hw in Hw1; discriminate Hw1 |].
          exists m, l1, u1; auto.
  Qed.

  Lemma visit_fold : forall os seen queue seen' queue',
      List.fold_left visit os (seen, queue) = (seen', queue') ->
      (forall o, LayoutRel.In o seen' <->
         LayoutRel.In o seen \/ List.In o os) /\
      (forall o, List.In o queue' <->
         List.In o queue \/ (List.In o os /\ ~ LayoutRel.In o seen)) /\
      length queue' + LayoutRel.cardinal seen =
        length queue + LayoutRel.cardinal seen'.
  Proof.
    induction os as [| o' os IH]; intros seen queue seen' queue' H;
      cbn [List.fold_left] in H.
    - injection H as <- <-; cbn [List.In]; split; [| split]; [tauto | tauto |].
      reflexivity.
    - assert (E : visit (seen, queue) o' =
                  if LayoutRel.mem o' seen then (seen, queue) else
                    (LayoutRel.add o' seen, o' :: queue))
        by reflexivity.
      rewrite E in H; clear E.
      destruct (LayoutRel.mem o' seen) eqn:Hm.
      + apply LayoutRel.mem_spec in Hm.
        destruct (IH _ _ _ _ H) as [Hseen' [Hqueue' Hc]].
        split; [| split; [| exact Hc]]; intro o;
          [rewrite Hseen' | rewrite Hqueue'];
          cbn [List.In]; split; try tauto.
        * intros [Ho | [<- | Ho]]; tauto.
        * intros [Ho | [[<- | Ho] Hn]]; tauto.
      + assert (Hn : ~ LayoutRel.In o' seen)
          by (intro Ho'; apply LayoutRel.mem_spec in Ho'; congruence).
        destruct (IH _ _ _ _ H) as [Hseen' [Hqueue' Hc]].
        split; [| split].
        * intro o; rewrite Hseen', LayoutRel.add_spec; cbn [List.In].
          split; [intros [[-> | Ho] | Ho]; tauto | intros [Ho | [<- | Ho]]];
            auto.
        * intro o; rewrite Hqueue', LayoutRel.add_spec; cbn [List.In].
          destruct (LayoutElt.eq_dec o o') as [-> | Hoo']; [tauto |].
          assert (o' <> o) by congruence; tauto.
        * rewrite (LayoutRelProperties.add_cardinal_2 Hn) in Hc;
            cbn [length] in Hc; lia.
  Qed.

  Section ReachableBy.
    Variables (I : Inst) (L : LayoutRel.t) (dirs : Package.t -> list N.t).
    Hypothesis Hdirs : forall p n,
        (p = inst_root I \/ exists l, LayoutRel.In (l, p) L) ->
        List.In n (dirs p) <-> Edge I p n.

    Let Inv (seen : LayoutRel.t) (todo : list LayoutElt.t) : Prop :=
      (forall o, LayoutRel.In o seen -> Reaches I L o) /\
      (forall o, List.In o todo -> LayoutRel.In o seen) /\
      (forall o, List.In o (landingsBy dirs (index L) nil (inst_root I)) ->
         LayoutRel.In o seen) /\
      (forall l a v o, LayoutRel.In (l, (a, v)) seen ->
         ~ List.In (l, (a, v)) todo ->
         List.In o (landingsBy dirs (index L) (a :: l) (a, v)) ->
         LayoutRel.In o seen).

    Lemma landingsBy_root : forall o,
        List.In o (landingsBy dirs (index L) nil (inst_root I)) <->
        exists n l' u, Edge I (inst_root I) n /\ walk L nil n = Some (l', u) /\
          o = (l', (n, u)).
    Proof.
      intro o; rewrite mem_landingsBy.
      split; intros [n [l' [u [He H]]]]; exists n, l', u;
        (split; [| exact H]); apply Hdirs; auto.
    Qed.

    Lemma landingsBy_occupant : forall l a v o, LayoutRel.In (l, (a, v)) L ->
        List.In o (landingsBy dirs (index L) (a :: l) (a, v)) <->
        exists n l' u, Edge I (a, v) n /\ walk L (a :: l) n = Some (l', u) /\
          o = (l', (n, u)).
    Proof.
      intros l a v o Hl; rewrite mem_landingsBy.
      split; intros [n [l' [u [He H]]]]; exists n, l', u;
        (split; [| exact H]); apply Hdirs; eauto.
    Qed.

    Lemma reachW_done : forall seen, Inv seen nil ->
        forall o, LayoutRel.In o seen <-> Reaches I L o.
    Proof.
      intros seen [Hr [_ [Hroot Hcl]]] o; split; [exact (Hr o) |].
      intro H; induction H as [n l' u He Hw | l a v n l' u Hrl IH He Hw].
      - apply Hroot, landingsBy_root; exists n, l', u; auto.
      - apply (Hcl l a v _ IH (fun H => H)).
        apply landingsBy_occupant; [exact (reaches_in _ _ _ Hrl) |].
        exists n, l', u; auto.
    Qed.

    Lemma reachW_spec : forall fuel seen todo, Inv seen todo ->
        length todo + LayoutRel.cardinal L <= fuel + LayoutRel.cardinal seen ->
        forall o,
          LayoutRel.In o (reachW dirs (index L) fuel seen todo) <->
            Reaches I L o.
    Proof.
      induction fuel as [| k IH]; intros seen todo Hinv Hc.
      - assert (Hle : LayoutRel.cardinal seen <= LayoutRel.cardinal L).
        { apply LayoutRelProperties.subset_cardinal; intros o Ho.
          exact (reaches_in _ _ _ (proj1 Hinv _ Ho)). }
        destruct todo as [| o todo]; [| cbn [length] in Hc; lia].
        exact (reachW_done _ Hinv).
      - destruct todo as [| [l [a v]] todo']; [exact (reachW_done _ Hinv) |].
        cbn [reachW].
        destruct (List.fold_left visit
                    (landingsBy dirs (index L) (a :: l) (a, v))
                    (seen, todo')) as [seen' todo''] eqn:Hf.
        destruct (visit_fold _ _ _ _ _ Hf) as [Hs [Ht Hc']].
        destruct Hinv as [Hr [Htodo [Hroot Hcl]]].
        assert (Hx : LayoutRel.In (l, (a, v)) seen)
          by (apply Htodo; left; reflexivity).
        apply IH; [| cbn [length] in Hc; lia].
        split; [| split; [| split]].
        + intros o Ho; apply Hs in Ho; destruct Ho as [Ho | Ho]; [exact (Hr _ Ho) |].
          pose proof (Hr _ Hx) as Hrx.
          apply (landingsBy_occupant l a v o (reaches_in _ _ _ Hrx)) in Ho.
          destruct Ho as [n [l' [u [He [Hw ->]]]]].
          exact (ReachesStep I L l a v n l' u Hrx He Hw).
        + intros o Ho; apply Hs; apply Ht in Ho.
          destruct Ho as [Ho | [Ho _]]; [left; apply Htodo; right; exact Ho |].
          right; exact Ho.
        + intros o Ho; apply Hs; left; exact (Hroot _ Ho).
        + intros l1 a1 v1 o H1 Hn1 Ho; apply Hs.
          apply Hs in H1; destruct H1 as [H1 | H1].
          * destruct (LayoutElt.eq_dec (l1, (a1, v1)) (l, (a, v))) as [E | NE].
            -- injection E as -> -> ->; right; exact Ho.
            -- left; apply (Hcl l1 a1 v1 o H1); [| exact Ho].
               intros [E | Hin]; [exact (NE (eq_sym E)) |].
               apply Hn1, Ht; left; exact Hin.
          * destruct (LayoutRel.mem (l1, (a1, v1)) seen) eqn:Hm.
            -- apply LayoutRel.mem_spec in Hm.
               destruct (LayoutElt.eq_dec (l1, (a1, v1)) (l, (a, v)))
                 as [E | NE].
               ++ injection E as -> -> ->; right; exact Ho.
               ++ left; apply (Hcl l1 a1 v1 o Hm); [| exact Ho].
                  intros [E | Hin]; [exact (NE (eq_sym E)) |].
                  apply Hn1, Ht; left; exact Hin.
            -- exfalso; apply Hn1, Ht; right; split; [exact H1 |].
               intro Hin; apply LayoutRel.mem_spec in Hin; congruence.
    Qed.

    Theorem reachableBy_reachable :
        reachableBy dirs (inst_root I) L = reachable I L.
    Proof.
      apply LayoutRel.ext; intro o; rewrite mem_reachable; unfold reachableBy.
      cbv zeta.
      destruct (List.fold_left visit
                  (landingsBy dirs (index L) nil (inst_root I))
                  (LayoutRel.empty, nil)) as [seen todo] eqn:Hf.
      destruct (visit_fold _ _ _ _ _ Hf) as [Hs [Ht Hc]].
      assert (Hseen : forall o', LayoutRel.In o' seen <->
                 List.In o' (landingsBy dirs (index L) nil (inst_root I))).
      { intro o'; rewrite Hs; split; [| auto].
        intros [H | H]; [destruct (LayoutRel.empty_spec H) | exact H]. }
      rewrite (reachW_spec (LayoutRel.cardinal L) seen todo).
      - split; [intro H; split; [exact (reaches_in _ _ _ H) | exact H] |].
        intros [_ H]; exact H.
      - split; [| split; [| split]].
        + intros o' Ho'; apply Hseen, landingsBy_root in Ho'.
          destruct Ho' as [n [l' [u [He [Hw ->]]]]].
          exact (ReachesRoot I L n l' u He Hw).
        + intros o' Ho'; apply Ht in Ho'; destruct Ho' as [[] | [Ho' _]].
          apply Hseen; exact Ho'.
        + intros o' Ho'; apply Hseen; exact Ho'.
        + intros l a v o' H Hn; exfalso; apply Hn, Ht; right.
          split; [apply Hseen; exact H | exact (@LayoutRel.empty_spec _)].
      - rewrite LayoutRelProperties.empty_cardinal in Hc;
          cbn [length] in Hc; lia.
    Qed.
  End ReachableBy.

  Module Reduction.
    Module LocationFacts := UOTCompareFacts Location.

    Module Shallow <: ComparableType.
      Definition t := Location.t.
      Definition compare (l1 l2 : t) : comparison :=
        lex (Nat.compare (length l2) (length l1)) (Location.compare l1 l2).

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof.
        intros x y; unfold compare;
          rewrite lex_eq_iff, LocationFacts.compare_eq_iff.
        split; [tauto | intros ->; split;
                        [apply Nat.compare_eq_iff | ]; reflexivity].
      Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof.
        intros x y; unfold compare.
        rewrite lex_opp, (Nat.compare_antisym (length y) (length x)).
        f_equal; apply LocationFacts.compare_antisym.
      Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof.
        intros x y z; unfold compare.
        apply (@lex_lt_trans nat Location.t (fun n m => Nat.compare m n)
                 Location.compare (length x) (length y) (length z) x y z).
        - intros n m; rewrite Nat.compare_eq_iff; split; intro; congruence.
        - cbv beta; rewrite !Nat.compare_lt_iff; lia.
        - apply LocationFacts.compare_lt_trans.
      Qed.
    End Shallow.
    Module ShallowOT := UOTFromCompare Shallow.

    Module FoundVersion := PairUOT ShallowOT V.
    Module LocationNameFacts := UOTCompareFacts LocationName.
    Module FoundVersionFacts := UOTCompareFacts FoundVersion.
    Module VFacts := UOTCompareFacts V.
    Module NFacts := UOTCompareFacts N.
    #[local] Hint Rewrite LocationNameFacts.compare_eq_iff
      FoundVersionFacts.compare_eq_iff
      VFacts.compare_eq_iff NFacts.compare_eq_iff : cmp_plc.
    #[local] Hint Extern 1 =>
      cmp_by LocationNameFacts.compare_antisym : cmp_plc.
    #[local] Hint Extern 1 =>
      cmp_by FoundVersionFacts.compare_antisym : cmp_plc.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_plc.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_plc.
    #[local] Hint Extern 1 =>
      cmp_by LocationNameFacts.compare_lt_trans : cmp_plc.
    #[local] Hint Extern 1 =>
      cmp_by FoundVersionFacts.compare_lt_trans : cmp_plc.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_plc.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_plc.

    Module ReducedN.
      (* Root keeps the root's name, so that the core determines the
         source's root.  Orig is a name the reduction never produces:
         another ecosystem's name, entering the core. *)
      Inductive name : Type :=
      | Orig (n : N.t)
      | Root (a : N.t)
      | Location (l : Location.t) (a : N.t)
      | Walk (l : Location.t) (a : N.t).
      Definition t := name.

      Definition rank (x : t) : nat :=
        match x with
        | Orig _ => 0
        | Root _ => 1
        | Location _ _ => 2
        | Walk _ _ => 3
        end.

      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq => match x, y with
                | Orig n1, Orig n2 => N.compare n1 n2
                | Root a1, Root a2 => N.compare a1 a2
                | Location l1 a1, Location l2 a2 =>
                    LocationName.compare (l1, a1) (l2, a2)
                | Walk l1 a1, Walk l2 a2 =>
                    LocationName.compare (l1, a1) (l2, a2)
                | _, _ => Eq
                end
        | c => c
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_plc. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_plc. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_plc. Qed.
    End ReducedN.

    Module ReducedV.
      Inductive version : Type :=
      | Occupant (v : V.t)
      | Found (l : Location.t) (v : V.t)
      | Bot.
      Definition t := version.

      Definition rank (x : t) : nat :=
        match x with Occupant _ => 0 | Found _ _ => 1 | Bot => 2 end.

      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq => match x, y with
                | Occupant v1, Occupant v2 => V.compare v1 v2
                | Found l1 v1, Found l2 v2 =>
                    FoundVersion.compare (l1, v1) (l2, v2)
                | _, _ => Eq
                end
        | c => c
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_plc. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_plc. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_plc. Qed.
    End ReducedV.

    Module ReducedN_OT := UOTFromCompare ReducedN.
    Module ReducedV_OT := UOTFromCompare ReducedV.
    Module Reduced := Core ReducedN_OT ReducedV_OT.

    Module NSet := FSetUOT N.
    Module SOpn := SetOps Package N PackageSet NSet.
    Module SOdn := SetOps Source.DependencyElt N Source.DependencyRel NSet.
    Module SOnn := SetOps N N NSet NSet.
    Definition relNames (E : Source.DependencyRel.t) : NSet.t :=
      SOdn.map (fun e => fst (snd e)) E.

    Definition locationNames (I : Inst) : NSet.t :=
      NSet.union (SOpn.map fst (inst_real I))
        (NSet.union
           (NSet.union (relNames (inst_deps I)) (relNames (inst_peers I)))
           (NSet.union (relNames (inst_optDeps I))
              (relNames (inst_optPeers I)))).

    Lemma locationNames_repo : forall I a v,
        PackageSet.In (a, v) (inst_real I) -> NSet.In a (locationNames I).
    Proof.
      intros I a v H; apply NSet.union_spec; left.
      apply SOpn.mem_map; exists (a, v); split; [exact H | reflexivity].
    Qed.

    Lemma locationNames_deps : forall I peer optional p n vs,
        Source.DependencyRel.In (p, (n, vs)) (rel I peer optional) ->
          NSet.In n (locationNames I).
    Proof.
      intros I peer optional p n vs H; apply NSet.union_spec; right.
      assert (Hn : NSet.In n (relNames (rel I peer optional)))
        by (apply SOdn.mem_map; exists (p, (n, vs)); split;
            [exact H | reflexivity]).
      rewrite !NSet.union_spec.
      destruct peer, optional; cbn [rel] in Hn; tauto.
    Qed.

    Definition LocationPath (I : Inst) (l : Location.t) : Prop :=
      List.Forall (fun b => NSet.In b (locationNames I)) l.

    Definition InRange (I : Inst) (depth : nat) (n : ReducedN.t) : Prop :=
      match n with
      | ReducedN.Orig _ => False
      | ReducedN.Root a => a = fst (inst_root I)
      | ReducedN.Location l a | ReducedN.Walk l a =>
          length l <= depth /\ LocationPath I (a :: l)
      end.

    (* The core's repository is a finite set, so the names under the depth
       bound are enumerated rather than characterised, and the reduction is
       its lookups aggregated over them (reduceReal, reduceDeps) rather than
       an inductive of reduced packages. *)
    Fixpoint within (ns : list N.t) (depth : nat) : list Location.t :=
      nil :: match depth with
             | O => nil
             | S d' => List.flat_map (fun l => List.map (fun a => a :: l) ns)
                         (within ns d')
             end.

    Lemma in_within : forall ns depth l,
        List.In l (within ns depth) <->
        length l <= depth /\ List.Forall (fun b => List.In b ns) l.
    Proof.
      intros ns depth; induction depth as [| depth IH]; intros [| a l];
        cbn [within List.In length].
      - split; [intros _; split; [lia | constructor] | left; reflexivity].
      - split; [intros [H | []]; discriminate H | intros [H _]; lia].
      - split; [intros _; split; [lia | constructor] | left; reflexivity].
      - rewrite List.in_flat_map, List.Forall_cons_iff; split.
        + intros [H | [l' [Hl' Ha]]]; [discriminate H |].
          apply List.in_map_iff in Ha; destruct Ha as [a' [E Ha']].
          injection E as <- <-; apply IH in Hl'; destruct Hl' as [Hlen Hk].
          split; [lia | split; assumption].
        + intros [Hlen [Ha Hk]]; right; exists l; split.
          * apply IH; split; [lia | exact Hk].
          * apply List.in_map_iff; exists a; split; [reflexivity | exact Ha].
    Qed.

    Definition rangeNames (I : Inst) (depth : nat) : list ReducedN.t :=
      let ns := NSet.elements (locationNames I) in
      ReducedN.Root (fst (inst_root I)) :: List.flat_map (fun l =>
          List.flat_map
            (fun a => ReducedN.Location l a :: ReducedN.Walk l a :: nil) ns)
        (within ns depth).

    Lemma in_rangeNames : forall I depth n,
        List.In n (rangeNames I depth) <-> InRange I depth n.
    Proof.
      intros I depth n; unfold rangeNames, InRange, LocationPath; cbn [List.In].
      assert (Hns : forall l,
                 List.Forall
                   (fun b => List.In b (NSet.elements (locationNames I))) l <->
                 List.Forall (fun b => NSet.In b (locationNames I)) l).
      { intro l; rewrite !List.Forall_forall.
        setoid_rewrite SOnn.elements_in; reflexivity. }
      rewrite List.in_flat_map.
      destruct n as [n0 | r | l a | l a]; cbn beta iota; split.
      1: intros [H | [l' [_ H]]]; [discriminate H |];
        apply List.in_flat_map in H; destruct H as [a' [_ H]];
        destruct H as [H | [H | []]]; discriminate H.
      1: intros [].
      1: intros [H | [l' [_ H]]]; [injection H as ->; reflexivity |];
        apply List.in_flat_map in H; destruct H as [a' [_ H]];
        destruct H as [H | [H | []]]; discriminate H.
      1: intros ->; left; reflexivity.
      1, 3: intros [H | [l' [Hl' H]]]; [discriminate H |];
        apply List.in_flat_map in H; destruct H as [a' [Ha' H]];
        destruct H as [H | [H | []]]; try discriminate H;
        injection H as <- <-; apply in_within in Hl';
        destruct Hl' as [Hlen Hk]; split; [exact Hlen |];
        apply List.Forall_cons;
        [apply SOnn.elements_in; exact Ha' | apply Hns; exact Hk].
      all: intros [Hlen Hk]; right; exists l; split;
        [apply in_within; split;
         [exact Hlen | apply Hns; exact (List.Forall_inv_tail Hk)] |];
        apply List.in_flat_map; exists a; split;
        [apply SOnn.elements_in; exact (List.Forall_inv Hk)
        | cbn [List.In]; first [left; reflexivity | right; left; reflexivity]].
    Qed.

    Module SOvt := SetOps V ReducedV_OT VSet Reduced.VSet.
    Fixpoint along (keep : Location.t -> bool) (l : Location.t) (vs : VSet.t)
        : Reduced.VSet.t :=
      Reduced.VSet.union
        (if keep l then SOvt.map (ReducedV.Found l) vs else Reduced.VSet.empty)
        (match l with nil => Reduced.VSet.empty | _ :: l' =>
          along keep l' vs end).

    Lemma mem_along : forall keep l vs v,
        Reduced.VSet.In v (along keep l vs) <->
        exists l' u, Suffix l' l /\ keep l' = true /\ VSet.In u vs /\
          v = ReducedV.Found l' u.
    Proof.
      intros keep l vs v; induction l as [| b l IH]; cbn [along];
        rewrite Reduced.VSet.union_spec, SOvt.in_if_empty, SOvt.mem_map.
      - split.
        + intros [[Hk [u [Hu ->]]] | H];
            [| destruct (Reduced.VSet.empty_spec H)].
          exists nil, u; split; [constructor | auto].
        + intros [l' [u [Hs [Hk [Hu ->]]]]]; inversion Hs; subst.
          left; split; [exact Hk | exists u; auto].
      - rewrite IH; split.
        + intros [[Hk [u [Hu ->]]] | [l' [u [Hs H]]]].
          * exists (b :: l), u; split; [constructor | auto].
          * exists l', u; split; [constructor; exact Hs | exact H].
        + intros [l' [u [Hs [Hk [Hu ->]]]]]; inversion Hs; subst;
            [left; split; [exact Hk | exists u; auto]
            | right; exists l', u; auto].
    Qed.

    Definition versions (I : Inst) (depth : nat) (n : ReducedN.t) :
        Reduced.VSet.t :=
      match n with
      | ReducedN.Orig _ => Reduced.VSet.empty
      | ReducedN.Root _ =>
          Reduced.VSet.singleton (ReducedV.Occupant (snd (inst_root I)))
      | ReducedN.Location l a =>
          Reduced.VSet.add ReducedV.Bot
            (if Nat.ltb (length l) depth
             then SOvt.map ReducedV.Occupant (Source.versions (inst_real I) a)
             else Reduced.VSet.empty)
      | ReducedN.Walk l a =>
          Reduced.VSet.add ReducedV.Bot
            (along (fun l' => Nat.ltb (length l') depth) l
               (Source.versions (inst_real I) a))
      end.

    Lemma mem_versions_location : forall I depth l a u,
        Reduced.VSet.In u (versions I depth (ReducedN.Location l a)) <->
        u = ReducedV.Bot \/
        exists v, length l < depth /\ PackageSet.In (a, v) (inst_real I) /\
          u = ReducedV.Occupant v.
    Proof.
      intros; cbn [versions].
      rewrite SOvt.add_in, SOvt.in_if_empty, SOvt.mem_map, Nat.ltb_lt.
      setoid_rewrite Source.mem_versions; firstorder.
    Qed.

    Lemma mem_versions_walk : forall I depth l a v,
        Reduced.VSet.In v (versions I depth (ReducedN.Walk l a)) <->
        v = ReducedV.Bot \/
        exists l' u, Suffix l' l /\ length l' < depth /\
          PackageSet.In (a, u) (inst_real I) /\ v = ReducedV.Found l' u.
    Proof.
      intros; cbn [versions]; rewrite SOvt.add_in, mem_along.
      setoid_rewrite Nat.ltb_lt; setoid_rewrite Source.mem_versions;
        reflexivity.
    Qed.

    Module SOvp :=
      SetOps ReducedV_OT Reduced.Package Reduced.VSet Reduced.PackageSet.
    Definition reduceReal (I : Inst) (depth : nat) : Reduced.PackageSet.t :=
      Reduced.PackageSet.unions
        (List.map (fun n => SOvp.map (fun v => (n, v)) (versions I depth n))
           (rangeNames I depth)).

    Lemma mem_reduceReal : forall I depth n v,
        Reduced.PackageSet.In (n, v) (reduceReal I depth) <->
        InRange I depth n /\ Reduced.VSet.In v (versions I depth n).
    Proof.
      intros I depth n v; unfold reduceReal;
        rewrite Reduced.PackageSet.mem_unions; split.
      - intros [ps [Hps Hv]]; apply List.in_map_iff in Hps.
        destruct Hps as [m [<- Hm]]; apply SOvp.mem_map in Hv.
        destruct Hv as [v' [Hv' E]]; injection E as -> ->.
        split; [apply in_rangeNames; exact Hm | exact Hv'].
      - intros [Hn Hv]; exists (SOvp.map (fun v => (n, v)) (versions I depth n)).
        split; [apply List.in_map_iff; exists n; split;
                [reflexivity | apply in_rangeNames; exact Hn] |].
        apply SOvp.mem_map; exists v; split; [exact Hv | reflexivity].
    Qed.

    Definition accept (l : Location.t) (vs : VSet.t) : Reduced.VSet.t :=
      along (fun _ => true) l vs.

    Definition optAccept (optional : bool) (la : Location.t) (vs : VSet.t)
        : Reduced.VSet.t :=
      if optional then Reduced.VSet.add ReducedV.Bot (accept la vs) else
        accept la vs.

    Lemma mem_optAccept : forall optional la vs v,
        Reduced.VSet.In v (optAccept optional la vs) <->
        (optional = true /\ v = ReducedV.Bot) \/
          Reduced.VSet.In v (accept la vs).
    Proof.
      intros [|] la vs v; cbn [optAccept].
      - rewrite SOvt.add_in; split.
        + intros [H | H]; [left; split; [reflexivity | exact H] |].
          right; exact H.
        + intros [[_ H] | H]; [left; exact H | right; exact H].
      - split; [intro H; right; exact H |].
        intros [[E _] | H]; [discriminate E | exact H].
    Qed.

    Module SOdh :=
      SetOps Source.DependencyElt Reduced.Dependee Source.DependencyRel
      Reduced.DependeeSet.
    Definition atoms (optional : bool) (E : Source.DependencyRel.t)
        (p : Package.t)
        (l la : Location.t) : Reduced.DependeeSet.t :=
      SOdh.filterMap (fun '(q, (n, vs)) =>
          if Package.eq_dec q p then Some
            (ReducedN.Walk l n, optAccept optional la vs)
          else None)
        E.

    Lemma mem_atoms : forall optional E p l la h,
        Reduced.DependeeSet.In h (atoms optional E p l la) <->
        exists n vs, Source.DependencyRel.In (p, (n, vs)) E /\
          h = (ReducedN.Walk l n, optAccept optional la vs).
    Proof.
      intros optional E p l la h; unfold atoms; rewrite SOdh.mem_filterMap;
        split.
      - intros [[q [n vs]] [He H]]; cbn beta iota in H.
        destruct (Package.eq_dec q p) as [-> |]; [| discriminate H].
        injection H as <-; exists n, vs; split; [exact He | reflexivity].
      - intros [n [vs [He ->]]]; exists (p, (n, vs)); split; [exact He |].
        cbn beta iota; apply dec_refl.
    Qed.

    Definition kindAtoms (I : Inst) (peer optional : bool) (p : Package.t)
        (l : Location.t) : Reduced.DependeeSet.t :=
      atoms optional (rel I peer optional) p l (land peer l).

    Definition edgeAtoms (I : Inst) (p : Package.t) (l : Location.t)
        : Reduced.DependeeSet.t :=
      Reduced.DependeeSet.union
        (Reduced.DependeeSet.union (kindAtoms I false false p l)
           (kindAtoms I true false p l))
        (Reduced.DependeeSet.union (kindAtoms I false true p l)
           (kindAtoms I true true p l)).

    Lemma mem_edgeAtoms : forall I p l h,
        Reduced.DependeeSet.In h (edgeAtoms I p l) <->
        exists peer optional n vs,
          Source.DependencyRel.In (p, (n, vs)) (rel I peer optional) /\
          h = (ReducedN.Walk l n, optAccept optional (land peer l) vs).
    Proof.
      intros I p l h; unfold edgeAtoms, kindAtoms.
      rewrite !Reduced.DependeeSet.union_spec, !mem_atoms; split.
      - intros [[H | H] | [H | H]]; destruct H as [n [vs H]];
          eexists _, _, n, vs; exact H.
      - intros [peer [optional [n [vs H]]]].
        destruct peer, optional;
          [right; right | left; right | right; left | left; left];
          exists n, vs; exact H.
    Qed.

    Definition walkDeps (l : Location.t) (a : N.t) (v : ReducedV.t)
        : Reduced.DependeeSet.t :=
      match v with
      | ReducedV.Occupant _ => Reduced.DependeeSet.empty
      | ReducedV.Found l' u =>
          if Location.eq_dec l' l
          then Reduced.DependeeSet.singleton
                 (ReducedN.Location l a,
                  Reduced.VSet.singleton (ReducedV.Occupant u))
          else Reduced.DependeeSet.add
            (ReducedN.Location l a, Reduced.VSet.singleton ReducedV.Bot)
                 (Reduced.DependeeSet.singleton
                    (ReducedN.Walk (par l) a, Reduced.VSet.singleton v))
      | ReducedV.Bot =>
          Reduced.DependeeSet.add
            (ReducedN.Location l a, Reduced.VSet.singleton ReducedV.Bot)
            (match l with
             | nil => Reduced.DependeeSet.empty
             | _ :: l' =>
                 Reduced.DependeeSet.singleton
                   (ReducedN.Walk l' a, Reduced.VSet.singleton ReducedV.Bot)
             end)
      end.

    Definition dependees (I : Inst) (q : Reduced.Package.t) :
        Reduced.DependeeSet.t :=
      match q with
      | (ReducedN.Root _, ReducedV.Occupant _) => edgeAtoms I (inst_root I) nil
      | (ReducedN.Location l a, ReducedV.Occupant v) =>
        edgeAtoms I (a, v) (a :: l)
      | (ReducedN.Walk l a, v) => walkDeps l a v
      | _ => Reduced.DependeeSet.empty
      end.

    Module SOpd :=
      SetOps Reduced.Package Reduced.DependencyElt Reduced.PackageSet
      Reduced.DependencyRel.
    Module SOhd :=
      SetOps Reduced.Dependee Reduced.DependencyElt Reduced.DependeeSet
      Reduced.DependencyRel.
    Definition reduceDeps (I : Inst) (depth : nat) : Reduced.DependencyRel.t :=
      SOpd.unionMap (fun q => SOhd.map (fun h => (q, h)) (dependees I q))
        (reduceReal I depth).

    Lemma mem_reduceDeps : forall I depth q h,
        Reduced.DependencyRel.In (q, h) (reduceDeps I depth) <->
        Reduced.PackageSet.In q (reduceReal I depth) /\ Reduced.DependeeSet.In h (dependees I q).
    Proof.
      intros I depth q h; unfold reduceDeps; rewrite SOpd.mem_unionMap; split.
      - intros [q' [Hq H]]; apply SOhd.mem_map in H.
        destruct H as [h' [Hh E]]; injection E as -> ->; split; assumption.
      - intros [Hq Hh]; exists q; split; [exact Hq |].
        apply SOhd.mem_map; exists h; split; [exact Hh | reflexivity].
    Qed.

    Lemma dependees_reduceDeps : forall I depth q,
        Reduced.PackageSet.In q (reduceReal I depth) ->
        Reduced.dependees (reduceDeps I depth) q = dependees I q.
    Proof.
      intros I depth q Hq; apply Reduced.DependeeSet.ext; intro h.
      rewrite Reduced.mem_dependees, mem_reduceDeps; tauto.
    Qed.

    Definition rootPkg (I : Inst) : Reduced.Package.t :=
      (ReducedN.Root (fst (inst_root I)),
       ReducedV.Occupant (snd (inst_root I))).

    Definition reduce (I : Inst) (depth : nat) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I depth) (reduceDeps I depth) (rootPkg I).

    Definition tryOccupant (q : Reduced.Package.t) : option LayoutElt.t :=
      match q with
      | (ReducedN.Location l a, ReducedV.Occupant v) => Some (l, (a, v))
      | _ => None
      end.

    Definition embedOccupant (o : LayoutElt.t) : Reduced.Package.t :=
      (ReducedN.Location (fst o) (fst (snd o)),
       ReducedV.Occupant (snd (snd o))).

    Module SOpl :=
      SetOps Reduced.Package LayoutElt Reduced.PackageSet LayoutRel.
    Definition placementResolution (S : Reduced.PackageSet.t) : LayoutRel.t :=
      SOpl.filterMap tryOccupant S.

    Lemma mem_placementResolution : forall S l a v,
        LayoutRel.In (l, (a, v)) (placementResolution S) <->
        Reduced.PackageSet.In (ReducedN.Location l a, ReducedV.Occupant v) S.
    Proof.
      intros S l a v; unfold placementResolution.
      apply (SOpl.mem_filterMap_inv tryOccupant embedOccupant).
      - intros [l' [a' v']]; reflexivity.
      - intros [[| | l1 a1 | l1 a1] [v1 | l2 v2 |]] o H; try discriminate H.
        injection H as <-; reflexivity.
    Qed.

    Lemma choose_decode : forall S l a v,
        Reduced.VersionUnique S ->
        Reduced.PackageSet.In (ReducedN.Location l a, v) S ->
        VSet.choose (occupants (placementResolution S) l a) =
        match v with ReducedV.Occupant u => Some u | _ => None end.
    Proof.
      intros S l a v Huniq Hv.
      assert (Hocc : forall u,
                 VSet.In u (occupants (placementResolution S) l a) <->
                 v = ReducedV.Occupant u).
      { intro u; rewrite mem_occupants, mem_placementResolution.
        split; [intro H; exact (Huniq _ _ _ Hv H) | intros <-; exact Hv]. }
      destruct (VSet.choose (occupants (placementResolution S) l a))
        as [u |] eqn:Hc.
      - apply VSet.choose_spec1, Hocc in Hc; subst v; reflexivity.
      - apply VSet.choose_spec2 in Hc.
        destruct v as [u | |]; try reflexivity.
        exfalso; apply (Hc u), Hocc; reflexivity.
    Qed.

    Definition walkOf (v : ReducedV.t) : option (Location.t * V.t) :=
      match v with ReducedV.Found l u => Some (l, u) | _ => None end.

    Lemma walk_decode : forall I depth S,
        Reduced.IsResolution (reduce I depth) S ->
        forall l a v, Reduced.PackageSet.In (ReducedN.Walk l a, v) S ->
        walk (placementResolution S) l a = walkOf v.
    Proof.
      intros I depth S [Hsub _ Hdep Huniq] l a.
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      assert (Hone : forall l0 w n v,
        Reduced.PackageSet.In (ReducedN.Walk l0 a, w) S ->
                 Reduced.DependeeSet.In (n, Reduced.VSet.singleton v)
                   (walkDeps l0 a w) ->
                 Reduced.PackageSet.In (n, v) S).
      { intros l0 w n v Hq Hh.
        destruct (Hdep _ Hq n (Reduced.VSet.singleton v)) as [w' [Hw' HS]];
          [apply mem_reduceDeps; split; [exact (Hsub _ Hq) | exact Hh] |].
        apply Reduced.VSet.singleton_spec in Hw'; subst w'; exact HS. }
      induction l as [| b l IH]; intros w Hw;
        pose proof (proj2 (proj1 (mem_reduceReal I depth _ _) (Hsub _ Hw))) as Hv;
        apply mem_versions_walk in Hv;
        destruct Hv as [-> | [l' [u [Hs [_ [_ ->]]]]]]; cbn [walk walkOf].
      - rewrite (choose_decode S nil a ReducedV.Bot Huniq); [reflexivity |].
        apply (Hone _ _ _ _ Hw); cbn [walkDeps].
        apply Reduced.DependeeSet.add_spec; left; reflexivity.
      - inversion Hs; subst.
        rewrite (choose_decode S nil a (ReducedV.Occupant u) Huniq);
          [reflexivity |].
        apply (Hone _ _ _ _ Hw); cbn [walkDeps]; rewrite dec_refl.
        apply Reduced.DependeeSet.singleton_spec; reflexivity.
      - rewrite (choose_decode S (b :: l) a ReducedV.Bot Huniq).
        + apply (IH ReducedV.Bot), (Hone _ _ _ _ Hw); cbn [walkDeps].
          apply Reduced.DependeeSet.add_spec; right.
          apply Reduced.DependeeSet.singleton_spec; reflexivity.
        + apply (Hone _ _ _ _ Hw); cbn [walkDeps].
          apply Reduced.DependeeSet.add_spec; left; reflexivity.
      - destruct (Location.eq_dec l' (b :: l)) as [-> | NE].
        + rewrite (choose_decode S (b :: l) a (ReducedV.Occupant u) Huniq);
            [reflexivity |].
          apply (Hone _ _ _ _ Hw); cbn [walkDeps]; rewrite dec_refl.
          apply Reduced.DependeeSet.singleton_spec; reflexivity.
        + assert (Hd : walkDeps (b :: l) a (ReducedV.Found l' u) =
                       Reduced.DependeeSet.add
                         (ReducedN.Location (b :: l) a,
                           Reduced.VSet.singleton ReducedV.Bot)
                         (Reduced.DependeeSet.singleton
                            (ReducedN.Walk l a,
                             Reduced.VSet.singleton (ReducedV.Found l' u))))
            by (cbn [walkDeps]; destruct (Location.eq_dec l' (b :: l));
                [contradiction | reflexivity]).
          rewrite (choose_decode S (b :: l) a ReducedV.Bot Huniq).
          * apply (IH (ReducedV.Found l' u)), (Hone _ _ _ _ Hw); rewrite Hd.
            apply Reduced.DependeeSet.add_spec; right.
            apply Reduced.DependeeSet.singleton_spec; reflexivity.
          * apply (Hone _ _ _ _ Hw); rewrite Hd.
            apply Reduced.DependeeSet.add_spec; left; reflexivity.
    Qed.

    Lemma holds_decode : forall I depth S l p,
        Reduced.IsResolution (reduce I depth) S ->
        (forall n' vs', Reduced.DependeeSet.In (n', vs') (edgeAtoms I p l) ->
           exists v, Reduced.VSet.In v vs' /\
             Reduced.PackageSet.In (n', v) S) ->
        Holds I (placementResolution S) l p.
    Proof.
      intros I depth S l p Hres Hcl peer optional n vs HE.
      assert (Ha : Reduced.DependeeSet.In
                     (ReducedN.Walk l n, optAccept optional (land peer l) vs)
                     (edgeAtoms I p l))
        by (apply mem_edgeAtoms; exists peer, optional, n, vs;
            split; [exact HE | reflexivity]).
      destruct (Hcl _ _ Ha) as [w [Hw HS]].
      pose proof (walk_decode I depth S Hres _ _ _ HS) as Hwalk.
      apply mem_optAccept in Hw; destruct Hw as [[Ho ->] | Hw].
      - right; split; [exact Ho | exact Hwalk].
      - unfold accept in Hw; apply mem_along in Hw.
        destruct Hw as [l' [u [Hs [_ [Hu ->]]]]].
        left; exists l', u; split; [exact Hwalk |].
        split; [exact Hs | exact Hu].
    Qed.

    Lemma placementResolution_location : forall I depth S,
        Reduced.IsResolution (reduce I depth) S ->
        forall l a v, LayoutRel.In (l, (a, v)) (placementResolution S) ->
        length l < depth /\ PackageSet.In (a, v) (inst_real I).
    Proof.
      intros I depth S [Hsub _ _ _] l a v H.
      unfold reduce in Hsub; cbn [Reduced.inst_real] in Hsub.
      apply mem_placementResolution, Hsub, mem_reduceReal in H.
      destruct H as [_ H]; apply mem_versions_location in H.
      destruct H as [H | [v' [Hl [Hr E]]]]; [discriminate H |].
      injection E as <-; split; assumption.
    Qed.

    Theorem placement_soundness : forall I depth S,
        Reduced.IsResolution (reduce I depth) S ->
        IsResolution I (reachable I (placementResolution S)) /\
        Depth depth (reachable I (placementResolution S)).
    Proof.
      intros I depth S Hres; pose proof Hres as [Hsub Hroot Hdep Huniq].
      unfold reduce in Hsub, Hroot, Hdep;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root]
          in Hsub, Hroot, Hdep.
      assert (Hcl : forall q n vs, Reduced.PackageSet.In q S ->
                 Reduced.DependeeSet.In (n, vs) (dependees I q) ->
                 exists w, Reduced.VSet.In w vs /\
                   Reduced.PackageSet.In (n, w) S)
        by (intros q n vs Hq Hh; apply (Hdep _ Hq), mem_reduceDeps;
            split; [exact (Hsub _ Hq) | exact Hh]).
      pose proof (placementResolution_location I depth S Hres) as Hloc.
      split;
        [| intros l [a v] H; apply mem_reachable in H;
           exact (proj1 (Hloc _ _ _ (proj1 H)))].
      apply (reaches_resolution I (placementResolution S));
        [| | | | intro o; apply mem_reachable].
      - intros l [a v] H; exact (proj2 (Hloc _ _ _ H)).
      - intros l a v v' H H'; apply mem_placementResolution in H, H'.
        pose proof (Huniq _ _ _ H H') as E; injection E as E; exact E.
      - apply (holds_decode I depth S _ _ Hres); intros n vs Hh.
        exact (Hcl _ _ _ Hroot Hh).
      - intros l a v H; apply mem_placementResolution in H.
        apply (holds_decode I depth S _ _ Hres); intros n vs Hh.
        exact (Hcl _ _ _ H Hh).
    Qed.

    Definition value (I : Inst) (L : LayoutRel.t) (n : ReducedN.t) :
      ReducedV.t :=
      match n with
      | ReducedN.Orig _ => ReducedV.Bot
      | ReducedN.Root _ => ReducedV.Occupant (snd (inst_root I))
      | ReducedN.Location l a =>
          match VSet.choose (occupants L l a) with
          | Some v => ReducedV.Occupant v
          | None => ReducedV.Bot
          end
      | ReducedN.Walk l a =>
          match walk L l a with
          | Some (l', u) => ReducedV.Found l' u
          | None => ReducedV.Bot
          end
      end.

    Definition coreResolution (I : Inst) (depth : nat) (L : LayoutRel.t)
        : Reduced.PackageSet.t :=
      Reduced.PackageSet.ofList (List.map (fun n => (n, value I L n)) (rangeNames I depth)).

    Lemma mem_coreResolution : forall I depth L n v,
        Reduced.PackageSet.In (n, v) (coreResolution I depth L) <->
        InRange I depth n /\ v = value I L n.
    Proof.
      intros I depth L n v; unfold coreResolution.
      rewrite Reduced.PackageSet.mem_ofList, List.in_map_iff,
        <- in_rangeNames; split.
      - intros [m [E Hm]]; injection E as <- <-; split; [exact Hm | reflexivity].
      - intros [Hn ->]; exists n; split; [reflexivity | exact Hn].
    Qed.

    Lemma choose_occupants : forall I L l a v, IsResolution I L ->
        LayoutRel.In (l, (a, v)) L -> VSet.choose (occupants L l a) = Some v.
    Proof.
      intros I L l a v [_ Hocc _ _ _] H.
      destruct (VSet.choose (occupants L l a)) as [v' |] eqn:Hc.
      - apply VSet.choose_spec1, mem_occupants in Hc.
        f_equal; exact (Hocc _ _ _ _ Hc H).
      - apply VSet.choose_spec2 in Hc.
        destruct (Hc v); apply mem_occupants; exact H.
    Qed.

    Lemma resolves_met : forall I depth L l la n vs,
        length l <= depth -> LocationPath I (n :: l) -> Resolves L l la n vs ->
        exists v, Reduced.VSet.In v (accept la vs) /\
          Reduced.PackageSet.In (ReducedN.Walk l n, v)
            (coreResolution I depth L).
    Proof.
      intros I depth L l la n vs Hlen Hk [l' [u [Hw [Hs Hu]]]].
      exists (ReducedV.Found l' u); split.
      - apply mem_along; exists l', u.
        split; [exact Hs |].
        split; [reflexivity | split; [exact Hu | reflexivity]].
      - apply mem_coreResolution; split; [split; assumption |].
        cbn [value]; rewrite Hw; reflexivity.
    Qed.

    Lemma holds_met : forall I depth L l p,
        length l <= depth -> LocationPath I l -> Holds I L l p ->
        forall n' vs', Reduced.DependeeSet.In (n', vs') (edgeAtoms I p l) ->
        exists v, Reduced.VSet.In v vs' /\ Reduced.PackageSet.In (n', v) (coreResolution I depth L).
    Proof.
      intros I depth L l p Hlen Hk Hh n' vs' Hn'.
      apply mem_edgeAtoms in Hn';
        destruct Hn' as [peer [optional [n [vs [HE E]]]]].
      injection E as -> ->.
      assert (Hr : InRange I depth (ReducedN.Walk l n))
        by (split; [exact Hlen |];
            apply List.Forall_cons;
            [exact (locationNames_deps I peer optional p n vs HE) | exact Hk]).
      destruct (Hh _ _ _ _ HE) as [Hres | [Ho Hw]].
      - destruct (resolves_met I depth L l (land peer l) n vs Hlen
                    (proj2 Hr) Hres) as [w [Hw HS]].
        exists w; split; [apply mem_optAccept; right; exact Hw | exact HS].
      - exists ReducedV.Bot; split; [apply mem_optAccept; left; split;
                                    [exact Ho | reflexivity] |].
        apply mem_coreResolution; split; [exact Hr |].
        cbn [value]; rewrite Hw; reflexivity.
    Qed.

    Lemma walk_par_inRange : forall I depth l a,
        InRange I depth (ReducedN.Walk l a) -> InRange I depth (ReducedN.Walk (par l) a).
    Proof.
      intros I depth [| b l] a [Hlen Hk]; [split; assumption |].
      cbn [par length] in *; split; [lia |].
      apply List.Forall_cons;
        [exact (List.Forall_inv Hk)
        | exact (List.Forall_inv_tail (List.Forall_inv_tail Hk))].
    Qed.

    Theorem placement_completeness : forall I depth L,
        IsResolution I L -> Depth depth L ->
        Reduced.IsResolution (reduce I depth) (coreResolution I depth L).
    Proof.
      intros I depth L [Hsub _ _ Hroot Hdeps] Hdepth.
      assert (Hmet : forall n vs, InRange I depth n -> Reduced.VSet.In (value I L n) vs ->
                 exists w, Reduced.VSet.In w vs /\
                   Reduced.PackageSet.In (n, w) (coreResolution I depth L))
        by (intros n vs Hn Hw; exists (value I L n); split;
            [exact Hw | apply mem_coreResolution; split;
                        [exact Hn | reflexivity]]).
      unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros [n w] Hq; apply mem_coreResolution in Hq; destruct Hq as [Hn ->].
        apply mem_reduceReal; split; [exact Hn |].
        destruct n as [| | l a | l a]; cbn [value].
        + destruct Hn.
        + apply Reduced.VSet.singleton_spec; reflexivity.
        + apply mem_versions_location.
          destruct (VSet.choose (occupants L l a)) as [v |] eqn:Hc;
            [right | left; reflexivity].
          apply VSet.choose_spec1, mem_occupants in Hc.
          exists v; split; [exact (Hdepth _ _ Hc) |].
          split; [exact (Hsub _ _ Hc) | reflexivity].
        + apply mem_versions_walk.
          destruct (walk L l a) as [[l' u] |] eqn:Hw;
            [right | left; reflexivity].
          apply walk_found in Hw; destruct Hw as [Hin Hs].
          exists l', u; split; [exact Hs |].
          split; [exact (Hdepth _ _ Hin) |].
          split; [exact (Hsub _ _ Hin) | reflexivity].
      - apply mem_coreResolution; split; [reflexivity | reflexivity].
      - intros [n w] Hq n' vs Hh; apply mem_coreResolution in Hq.
        destruct Hq as [Hn ->]; apply mem_reduceDeps in Hh.
        destruct Hh as [_ Hh].
        destruct n as [| | l a | l a]; cbn [value dependees] in Hh.
        + destruct Hn.
        + apply (holds_met I depth L nil (inst_root I));
            [cbn [length]; lia | constructor | exact Hroot | exact Hh].
        + destruct (VSet.choose (occupants L l a)) as [v |] eqn:Hc;
            [| destruct (Reduced.DependeeSet.empty_spec Hh)].
          apply VSet.choose_spec1, mem_occupants in Hc.
          destruct Hn as [Hlen Hk]; pose proof (Hdepth _ _ Hc).
          apply (holds_met I depth L (a :: l) (a, v));
            [cbn [length]; lia | exact Hk | exact (Hdeps _ _ _ Hc) | exact Hh].
        + assert (Hup := walk_par_inRange I depth l a Hn).
          destruct (VSet.choose (occupants L l a)) as [v |] eqn:Hc.
          * assert (Hw : walk L l a = Some (l, v))
              by (destruct l; cbn [walk]; rewrite Hc; reflexivity).
            rewrite Hw in Hh; cbn [walkDeps] in Hh; rewrite dec_refl in Hh.
            apply Reduced.DependeeSet.singleton_spec in Hh;
              injection Hh as -> ->.
            apply Hmet; [exact Hn |].
            cbn [value]; rewrite Hc; apply Reduced.VSet.singleton_spec;
              reflexivity.
          * assert (Hbot : forall vs', Reduced.VSet.In ReducedV.Bot vs' ->
                      exists w, Reduced.VSet.In w vs' /\
                        Reduced.PackageSet.In (ReducedN.Location l a, w) (coreResolution I depth L))
              by (intros vs' Hb; apply Hmet;
                  [exact Hn | cbn [value]; rewrite Hc; exact Hb]).
            destruct l as [| b l]; cbn [walk] in Hh; rewrite Hc in Hh.
            -- cbn [walkDeps] in Hh; apply Reduced.DependeeSet.add_spec in Hh.
               destruct Hh as [Hh | Hh];
                 [| destruct (Reduced.DependeeSet.empty_spec Hh)].
               injection Hh as -> ->.
               apply Hbot, Reduced.VSet.singleton_spec; reflexivity.
            -- destruct (walk L l a) as [[l' u] |] eqn:Hw;
                 cbn [walkDeps par] in Hh, Hup.
               ++ destruct (Location.eq_dec l' (b :: l)) as [E | NE].
                  { apply walk_found in Hw; destruct Hw as [_ Hs].
                    apply suffix_length in Hs; subst l'.
                    cbn [length] in Hs; lia. }
                  apply Reduced.DependeeSet.add_spec in Hh.
                  rewrite Reduced.DependeeSet.singleton_spec in Hh.
                  destruct Hh as [Hh | Hh]; injection Hh as -> ->;
                    [apply Hbot, Reduced.VSet.singleton_spec; reflexivity |].
                  apply Hmet; [exact Hup |].
                  cbn [value]; rewrite Hw; apply Reduced.VSet.singleton_spec;
                    reflexivity.
               ++ apply Reduced.DependeeSet.add_spec in Hh.
                  rewrite Reduced.DependeeSet.singleton_spec in Hh.
                  destruct Hh as [Hh | Hh]; injection Hh as -> ->;
                    [apply Hbot, Reduced.VSet.singleton_spec; reflexivity |].
                  apply Hmet; [exact Hup |].
                  cbn [value]; rewrite Hw; apply Reduced.VSet.singleton_spec;
                    reflexivity.
      - intros n w w' H H'; apply mem_coreResolution in H, H'.
        destruct H as [_ ->], H' as [_ ->]; reflexivity.
    Qed.

    Lemma keyed_layout : forall I L l a v, IsResolution I L ->
        LayoutRel.In (l, (a, v)) L -> LocationPath I (a :: l).
    Proof.
      intros I L l; induction l as [| b l IH]; intros a v Hres H;
        pose proof Hres as [Hsub _ Htree _ _];
        apply List.Forall_cons;
        try exact (locationNames_repo I _ _ (Hsub _ _ H));
        [constructor |].
      destruct (Htree _ _ _ H) as [u Hu]; exact (IH _ _ Hres Hu).
    Qed.

    Theorem placement_retraction : forall I depth L,
        IsResolution I L -> Depth depth L ->
        placementResolution (coreResolution I depth L) = L.
    Proof.
      intros I depth L Hres Hdepth; apply LayoutRel.ext; intros [l [a v]].
      rewrite mem_placementResolution, mem_coreResolution; cbn [value].
      split.
      - intros [_ E].
        destruct (VSet.choose (occupants L l a)) as [v' |] eqn:Hc;
          [| discriminate E].
        injection E as <-; apply mem_occupants, VSet.choose_spec1; exact Hc.
      - intro H; rewrite (choose_occupants I L l a v Hres H).
        split; [| reflexivity].
        pose proof (Hdepth _ _ H).
        split; [lia | exact (keyed_layout I L l a v Hres H)].
    Qed.

    Lemma edgeAtoms_inRange : forall I depth l p n' vs',
        length l <= depth -> LocationPath I l ->
        Reduced.DependeeSet.In (n', vs') (edgeAtoms I p l) ->
        InRange I depth n'.
    Proof.
      intros I depth l p n' vs' Hlen Hk Hh.
      apply mem_edgeAtoms in Hh;
        destruct Hh as [peer [optional [n [vs [HE E]]]]].
      injection E as -> _; split; [exact Hlen |].
      apply List.Forall_cons;
        [exact (locationNames_deps I peer optional p n vs HE) | exact Hk].
    Qed.

    Lemma dependees_inRange : forall I depth q n vs,
        Reduced.PackageSet.In q (reduceReal I depth) ->
        Reduced.DependeeSet.In (n, vs) (dependees I q) -> InRange I depth n.
    Proof.
      intros I depth [m w] n vs Hq Hh.
      apply mem_reduceReal in Hq; destruct Hq as [Hm Hw].
      destruct m as [| | l a | l a].
      - destruct Hm.
      - destruct w; cbn [dependees] in Hh;
          try destruct (Reduced.DependeeSet.empty_spec Hh).
        apply (edgeAtoms_inRange I depth nil (inst_root I) n vs);
          [cbn [length]; lia | constructor | exact Hh].
      - destruct Hm as [Hlen Hk]; apply mem_versions_location in Hw.
        destruct Hw as [-> | [v [Hl [_ ->]]]]; cbn [dependees] in Hh;
          [destruct (Reduced.DependeeSet.empty_spec Hh) |].
        apply (edgeAtoms_inRange I depth (a :: l) (a, v) n vs);
          [cbn [length]; lia | exact Hk | exact Hh].
      - pose proof (walk_par_inRange I depth l a Hm) as Hup.
        destruct w as [v | l' u |]; cbn [dependees walkDeps] in Hh;
          [destruct (Reduced.DependeeSet.empty_spec Hh) | |].
        + destruct (Location.eq_dec l' l).
          * apply Reduced.DependeeSet.singleton_spec in Hh;
              injection Hh as -> _.
            exact Hm.
          * apply Reduced.DependeeSet.add_spec in Hh.
            rewrite Reduced.DependeeSet.singleton_spec in Hh.
            destruct Hh as [Hh | Hh]; injection Hh as -> _;
              [exact Hm | exact Hup].
        + apply Reduced.DependeeSet.add_spec in Hh.
          destruct Hh as [Hh | Hh]; [injection Hh as -> _; exact Hm |].
          destruct l as [| b l];
            [destruct (Reduced.DependeeSet.empty_spec Hh) |].
          apply Reduced.DependeeSet.singleton_spec in Hh; injection Hh as -> _.
          exact Hup.
    Qed.

    Inductive Reached (I : Inst) (depth : nat) : Reduced.Package.t -> Prop :=
    | reached_root : Reached I depth (rootPkg I)
    | reached_dependee : forall q n vs v,
        Reached I depth q -> Reduced.DependeeSet.In (n, vs) (dependees I q) ->
        Reduced.VSet.In v (versions I depth n) -> Reached I depth (n, v).

    Theorem reached_reduceReal : forall I depth q,
        Reached I depth q -> Reduced.PackageSet.In q (reduceReal I depth).
    Proof.
      intros I depth q H; induction H as [| q n vs v _ IH Hh Hv];
        apply mem_reduceReal.
      - split; [reflexivity | apply Reduced.VSet.singleton_spec; reflexivity].
      - split; [exact (dependees_inRange I depth q n vs IH Hh) | exact Hv].
    Qed.

    Theorem lookup_resolution : forall I depth S,
        (forall q, Reduced.PackageSet.In q S -> Reached I depth q) ->
        Reduced.PackageSet.In (rootPkg I) S ->
        (forall q, Reduced.PackageSet.In q S ->
         forall n vs, Reduced.DependeeSet.In (n, vs) (dependees I q) ->
         exists v, Reduced.VSet.In v vs /\ Reduced.PackageSet.In (n, v) S) ->
        Reduced.VersionUnique S ->
        Reduced.IsResolution (reduce I depth) S.
    Proof.
      intros I depth S Hreach HrS Hclo Huniq; unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros q Hs; exact (reached_reduceReal I depth q (Hreach q Hs)).
      - exact HrS.
      - intros q Hs n vs Hd; apply mem_reduceDeps in Hd.
        exact (Hclo q Hs n vs (proj2 Hd)).
      - exact Huniq.
    Qed.

    Module Locality.
      Module PackageSetFibred := FibredRel N V Package PackageSet.
      Module DependencyRelFibred :=
        FibredRel Package Source.Dependee Source.DependencyElt
        Source.DependencyRel.

      Definition nameSubInst (I : Inst) (a : N.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) a
         ; inst_deps := Source.DependencyRel.empty
         ; inst_peers := Source.DependencyRel.empty
         ; inst_optDeps := Source.DependencyRel.empty
         ; inst_optPeers := Source.DependencyRel.empty
         ; inst_root := inst_root I |}.

      Definition occupantSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_peers := DependencyRelFibred.tailFibre (inst_peers I) p
         ; inst_optDeps := DependencyRelFibred.tailFibre (inst_optDeps I) p
         ; inst_optPeers := DependencyRelFibred.tailFibre (inst_optPeers I) p
         ; inst_root := inst_root I |}.

      Definition Reached (I : Inst) (depth : nat) (n : ReducedN.t) : Prop :=
        exists q vs, Reduced.DependencyRel.In (q, (n, vs)) (reduceDeps I depth).

      Lemma versions_fibre : forall R a,
          Source.versions (PackageSetFibred.tailFibre R a) a =
            Source.versions R a.
      Proof.
        intros R a; apply Source.versions_ext; intro v.
        rewrite PackageSetFibred.mem_tailFibre.
        split; [intros [H _]; exact H | intro H; split; [exact H | reflexivity]].
      Qed.

      Lemma atoms_fibre : forall optional E p l la,
          atoms optional (DependencyRelFibred.tailFibre E p) p l la =
            atoms optional E p l la.
      Proof.
        intros optional E p l la; apply Reduced.DependeeSet.ext; intro h.
        rewrite !mem_atoms.
        split; intros [n [vs [HE ->]]]; exists n, vs; (split; [| reflexivity]).
        - apply DependencyRelFibred.mem_tailFibre in HE; exact (proj1 HE).
        - apply DependencyRelFibred.mem_tailFibre; split;
            [exact HE | reflexivity].
      Qed.

      Lemma edgeAtoms_sub : forall I l p,
          edgeAtoms (occupantSubInst I p) p l = edgeAtoms I p l.
      Proof.
        intros I l p; unfold edgeAtoms, kindAtoms; cbn [rel occupantSubInst
          inst_deps inst_peers inst_optDeps inst_optPeers].
        rewrite !atoms_fibre; reflexivity.
      Qed.

      Lemma reached_inRange : forall I depth n, Reached I depth n -> InRange I depth n.
      Proof.
        intros I depth n [q [vs Hvs]]; apply mem_reduceDeps in Hvs.
        exact (dependees_inRange I depth q n vs (proj1 Hvs) (proj2 Hvs)).
      Qed.

      Lemma versions_reduceReal : forall I depth n, InRange I depth n ->
          Reduced.versions (reduceReal I depth) n = versions I depth n.
      Proof.
        intros I depth n Hn; apply Reduced.VSet.ext; intro w.
        rewrite Reduced.mem_versions, mem_reduceReal; tauto.
      Qed.

      Theorem versions_lookupRoot : forall I depth,
          Reduced.versions (reduceReal I depth)
            (ReducedN.Root (fst (inst_root I))) =
          Reduced.versions
            (reduceReal
               {| inst_real := PackageSet.empty
                ; inst_deps := Source.DependencyRel.empty
                ; inst_peers := Source.DependencyRel.empty
                ; inst_optDeps := Source.DependencyRel.empty
                ; inst_optPeers := Source.DependencyRel.empty
                ; inst_root := inst_root I |} depth)
            (ReducedN.Root (fst (inst_root I))).
      Proof.
        intros I depth; rewrite !versions_reduceReal by reflexivity.
        reflexivity.
      Qed.

      Theorem versions_lookupLocation : forall I depth l a,
          Reached I depth (ReducedN.Location l a) ->
          Reduced.versions (reduceReal I depth) (ReducedN.Location l a) =
          versions (nameSubInst I a) depth (ReducedN.Location l a).
      Proof.
        intros I depth l a H.
        rewrite (versions_reduceReal I depth _ (reached_inRange I depth _ H)).
        cbn [versions nameSubInst inst_real]; rewrite versions_fibre.
        reflexivity.
      Qed.

      Theorem versions_lookupWalk : forall I depth l a,
          Reached I depth (ReducedN.Walk l a) ->
          Reduced.versions (reduceReal I depth) (ReducedN.Walk l a) =
          versions (nameSubInst I a) depth (ReducedN.Walk l a).
      Proof.
        intros I depth l a H.
        rewrite (versions_reduceReal I depth _ (reached_inRange I depth _ H)).
        cbn [versions nameSubInst inst_real]; rewrite versions_fibre.
        reflexivity.
      Qed.

      Theorem dependees_lookupRoot : forall I depth,
          Reduced.dependees (reduceDeps I depth) (rootPkg I) =
          dependees (occupantSubInst I (inst_root I)) (rootPkg I).
      Proof.
        intros I depth; rewrite dependees_reduceDeps.
        - exact (eq_sym (edgeAtoms_sub I nil (inst_root I))).
        - apply mem_reduceReal; split; [reflexivity |].
          apply Reduced.VSet.singleton_spec; reflexivity.
      Qed.

      Theorem dependees_lookupLocation : forall I depth l a v,
          Reduced.PackageSet.In (ReducedN.Location l a, ReducedV.Occupant v)
            (reduceReal I depth) ->
          Reduced.dependees (reduceDeps I depth)
            (ReducedN.Location l a, ReducedV.Occupant v) =
          dependees (occupantSubInst I (a, v))
            (ReducedN.Location l a, ReducedV.Occupant v).
      Proof.
        intros I depth l a v H; rewrite (dependees_reduceDeps I depth _ H).
        exact (eq_sym (edgeAtoms_sub I (a :: l) (a, v))).
      Qed.

      Theorem dependees_lookupAbsent : forall I depth l a,
          Reduced.dependees (reduceDeps I depth)
            (ReducedN.Location l a, ReducedV.Bot) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I depth l a; apply Reduced.dependees_empty_iff; intros h H.
        apply mem_reduceDeps in H; destruct H as [_ H].
        destruct (Reduced.DependeeSet.empty_spec H).
      Qed.

      Theorem dependees_lookupWalk : forall I depth l a w,
          Reduced.PackageSet.In (ReducedN.Walk l a, w) (reduceReal I depth) ->
          Reduced.dependees (reduceDeps I depth) (ReducedN.Walk l a, w) =
          dependees
            {| inst_real := PackageSet.empty
             ; inst_deps := Source.DependencyRel.empty
             ; inst_peers := Source.DependencyRel.empty
             ; inst_optDeps := Source.DependencyRel.empty
             ; inst_optPeers := Source.DependencyRel.empty
             ; inst_root := inst_root I |}
            (ReducedN.Walk l a, w).
      Proof.
        intros I depth l a w H; rewrite (dependees_reduceDeps I depth _ H).
        reflexivity.
      Qed.

      Theorem versions_lookupOrig : forall I depth n,
          Reduced.versions (reduceReal I depth) (ReducedN.Orig n) =
          Reduced.VSet.empty.
      Proof.
        intros I depth n; apply Reduced.VSet.ext; intro w.
        rewrite Reduced.mem_versions, mem_reduceReal; split;
          [intros [[] _] | intro H; destruct (Reduced.VSet.empty_spec H)].
      Qed.

      Theorem dependees_lookupOrig : forall I depth n w,
          Reduced.dependees (reduceDeps I depth) (ReducedN.Orig n, w) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I depth n w; apply Reduced.dependees_empty_iff; intros h H.
        apply mem_reduceDeps, proj1, mem_reduceReal in H.
        destruct H as [[] _].
      Qed.

      Theorem reduceDeps_not_orig : forall I depth q n vs,
          ~ Reduced.DependencyRel.In (q, (ReducedN.Orig n, vs))
              (reduceDeps I depth).
      Proof.
        intros I depth q n vs H; apply mem_reduceDeps in H.
        exact (dependees_inRange I depth q _ vs (proj1 H) (proj2 H)).
      Qed.
    End Locality.

    Module Lifting.
      Module PackageEqb := UOTEqb Package.
      Module LocationEqb := UOTEqb Location.

      Definition dependerb (I : Inst) (p : Package.t) : bool :=
        orb (PackageSet.mem p (inst_real I)) (PackageEqb.eqb p (inst_root I)).

      Definition peerKeptb (I : Inst) (p : Package.t) (vs : VSet.t) : bool :=
        andb (PackageSet.mem p (inst_real I)) (negb (VSet.is_empty vs)).

      (* Only occupants and the root are checked, at their own locations;
         a peer dependency with no versions is met only when absent, which
         does not depend on where it lands; and the root's location is nil,
         where land ignores peer. *)
      Definition normalRel (I : Inst) (peer optional : bool) :
          Source.DependencyRel.t :=
        if peer
        then Source.DependencyRel.filter
               (fun '(p, (_, vs)) => peerKeptb I p vs) (rel I true optional)
        else Source.DependencyRel.union
               (Source.DependencyRel.filter
                  (fun '(p, _) => dependerb I p) (rel I false optional))
               (Source.DependencyRel.filter
                  (fun '(p, (_, vs)) =>
                     andb (dependerb I p) (negb (peerKeptb I p vs)))
                  (rel I true optional)).

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps := normalRel I false false
         ; inst_peers := normalRel I true false
         ; inst_optDeps := normalRel I false true
         ; inst_optPeers := normalRel I true true
         ; inst_root := inst_root I |}.

      Lemma rel_normalForm : forall I peer optional,
          rel (normalForm I) peer optional = normalRel I peer optional.
      Proof. intros I [|] [|]; reflexivity. Qed.

      Lemma mem_normalRel : forall I peer optional p n vs,
          Source.DependencyRel.In (p, (n, vs)) (normalRel I peer optional) <->
          dependerb I p = true /\
          exists peer0,
            Source.DependencyRel.In (p, (n, vs)) (rel I peer0 optional) /\
            peer = andb peer0 (peerKeptb I p vs).
      Proof.
        intros I peer optional p n vs; unfold normalRel; destruct peer.
        - rewrite Source.DependencyRel.filter_spec'; cbn beta iota; split.
          + intros [Hin Hk]; split.
            * unfold peerKeptb in Hk; unfold dependerb.
              apply Bool.andb_true_iff in Hk; rewrite (proj1 Hk); reflexivity.
            * exists true; split; [exact Hin | rewrite Hk; reflexivity].
          + intros [_ [[|] [Hin E]]]; [| discriminate E].
            split; [exact Hin | symmetry; exact E].
        - rewrite Source.DependencyRel.union_spec,
            !Source.DependencyRel.filter_spec'; cbn beta iota; split.
          + intros [[Hin Hd] | [Hin Hk]].
            * split; [exact Hd | exists false; split; [exact Hin |]].
              reflexivity.
            * apply Bool.andb_true_iff in Hk; destruct Hk as [Hd Hk].
              apply Bool.negb_true_iff in Hk.
              split; [exact Hd | exists true; split; [exact Hin |]].
              rewrite Hk; reflexivity.
          + intros [Hd [[|] [Hin E]]]; [right | left; auto].
            cbn [andb] in E.
            split; [exact Hin | rewrite Hd, <- E; reflexivity].
      Qed.

      Lemma meets_empty : forall L l la la' n vs optional,
          VSet.is_empty vs = true ->
          Meets L l la n vs optional -> Meets L l la' n vs optional.
      Proof.
        intros L l la la' n vs optional Hz [[l' [u [_ [_ Hu]]]] | H];
          [| right; exact H].
        apply VSet.is_empty_spec in Hz; destruct (Hz u Hu).
      Qed.

      Lemma meets_land : forall I L l p n vs optional peer0,
          PackageSet.In p (inst_real I) \/ (p = inst_root I /\ l = nil) ->
          Meets L l (land (andb peer0 (peerKeptb I p vs)) l) n vs optional <->
          Meets L l (land peer0 l) n vs optional.
      Proof.
        intros I L l p n vs optional peer0 Hp.
        destruct (peerKeptb I p vs) eqn:Hk;
          [rewrite Bool.andb_true_r; reflexivity |].
        rewrite Bool.andb_false_r; destruct peer0; [cbn [land] | reflexivity].
        unfold peerKeptb in Hk; apply Bool.andb_false_iff in Hk.
        destruct Hk as [Hk | Hk].
        - destruct Hp as [HR | [_ ->]]; [| reflexivity].
          apply PackageSet.mem_spec in HR; congruence.
        - apply Bool.negb_false_iff in Hk.
          split; apply meets_empty; exact Hk.
      Qed.

      Lemma holds_normal : forall I L l p,
          PackageSet.In p (inst_real I) \/ (p = inst_root I /\ l = nil) ->
          Holds (normalForm I) L l p <-> Holds I L l p.
      Proof.
        intros I L l p Hp; unfold Holds.
        assert (Hd : dependerb I p = true).
        { unfold dependerb; apply Bool.orb_true_iff.
          destruct Hp as [HR | [-> _]];
            [left; apply PackageSet.mem_spec; exact HR
            | right; apply PackageEqb.eqb_refl]. }
        split.
        - intros H peer0 optional n vs Hin.
          apply (meets_land I L l p n vs optional peer0 Hp).
          apply H; rewrite rel_normalForm; apply mem_normalRel.
          split; [exact Hd | exists peer0; auto].
        - intros H peer optional n vs Hin.
          rewrite rel_normalForm in Hin; apply mem_normalRel in Hin.
          destruct Hin as [_ [peer0 [Hin ->]]].
          apply (meets_land I L l p n vs optional peer0 Hp).
          exact (H peer0 optional n vs Hin).
      Qed.

      Theorem placement_lift_resolutions : forall I L,
          IsResolution (normalForm I) L <-> IsResolution I L.
      Proof.
        intros I L; split; intros [Hsub Hu Ht Hroot Hdep];
          constructor; try assumption.
        - apply (holds_normal I L nil (inst_root I)); [right; auto |].
          exact Hroot.
        - intros l a v Hin; apply (holds_normal I L (a :: l) (a, v));
            [left; exact (Hsub _ _ Hin) | exact (Hdep _ _ _ Hin)].
        - apply (holds_normal I L nil (inst_root I)); [right; auto |].
          exact Hroot.
        - intros l a v Hin; apply (holds_normal I L (a :: l) (a, v));
            [left; exact (Hsub _ _ Hin) | exact (Hdep _ _ _ Hin)].
      Qed.

      Theorem placement_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intro I.
        assert (E : forall peer optional,
                   normalRel (normalForm I) peer optional =
                   normalRel I peer optional).
        { intros peer optional; apply Source.DependencyRel.ext.
          intros [p [n vs]]; rewrite !mem_normalRel.
          change (dependerb (normalForm I) p) with (dependerb I p).
          change (peerKeptb (normalForm I) p vs) with (peerKeptb I p vs).
          split.
          - intros [Hd [peer0 [Hin E]]].
            rewrite rel_normalForm, mem_normalRel in Hin.
            destruct Hin as [_ [peer1 [Hin ->]]].
            split; [exact Hd | exists peer1; split; [exact Hin |]].
            rewrite E; destruct peer1, (peerKeptb I p vs); reflexivity.
          - intros [Hd [peer1 [Hin E]]].
            split; [exact Hd | exists peer; split].
            + rewrite rel_normalForm, mem_normalRel.
              split; [exact Hd | exists peer1; auto].
            + rewrite E; destruct peer1, (peerKeptb I p vs); reflexivity. }
        change (MkInst (inst_real I) (normalRel (normalForm I) false false)
                  (normalRel (normalForm I) true false)
                  (normalRel (normalForm I) false true)
                  (normalRel (normalForm I) true true) (inst_root I) =
                normalForm I).
        rewrite !E; reflexivity.
      Qed.

      Module SOtp :=
        SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        SOtp.filterMap (fun q =>
            match q with
            | (ReducedN.Location nil a, ReducedV.Occupant v) => Some (a, v)
            | _ => None
            end) R'.

      Module SOwv := SetOps ReducedV_OT V Reduced.VSet VSet.
      Definition decodeFound (ws : Reduced.VSet.t) : VSet.t :=
        SOwv.filterMap (fun w =>
            match w with
            | ReducedV.Found nil u => Some u
            | _ => None
            end) ws.

      Definition foundAtb (l : Location.t) (ws : Reduced.VSet.t) : bool :=
        Reduced.VSet.exists_ (fun w =>
            match w with
            | ReducedV.Found l' _ => LocationEqb.eqb l' l
            | _ => false
            end) ws.

      Definition decodePeer (l : Location.t) (ws : Reduced.VSet.t) : bool :=
        andb (negb (VSet.is_empty (decodeFound ws))) (negb (foundAtb l ws)).

      Definition decodeAtom (peer optional : bool) (p : Package.t)
          (l : Location.t) (n : N.t) (ws : Reduced.VSet.t) :
          option Source.DependencyElt.t :=
        if andb (Bool.eqb (decodePeer l ws) peer)
             (Bool.eqb (Reduced.VSet.mem ReducedV.Bot ws) optional)
        then Some (p, (n, decodeFound ws))
        else None.

      Definition tryInvAtom (x : N.t) (Rl : PackageSet.t)
          (peer optional : bool) (e : Reduced.DependencyElt.t) :
          option Source.DependencyElt.t :=
        match e with
        | ((ReducedN.Location nil a, ReducedV.Occupant v),
           (ReducedN.Walk l n, ws)) =>
            decodeAtom peer optional (a, v) l n ws
        | ((ReducedN.Root _, ReducedV.Occupant v), (ReducedN.Walk l n, ws)) =>
            if PackageSet.mem (x, v) Rl then None
            else decodeAtom peer optional (x, v) l n ws
        | _ => None
        end.

      Module SOtdd :=
        SetOps Reduced.DependencyElt Source.DependencyElt
          Reduced.DependencyRel Source.DependencyRel.
      Definition liftRel (x : N.t) (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) (peer optional : bool) :
          Source.DependencyRel.t :=
        SOtdd.filterMap (tryInvAtom x (liftReal R') peer optional) D'.

      Definition lift (r : Package.t) (I' : Reduced.Inst) : Inst :=
        let R' := Reduced.inst_real I' in
        let D' := Reduced.inst_deps I' in
        {| inst_real := liftReal R'
         ; inst_deps := liftRel (fst r) R' D' false false
         ; inst_peers := liftRel (fst r) R' D' true false
         ; inst_optDeps := liftRel (fst r) R' D' false true
         ; inst_optPeers := liftRel (fst r) R' D' true true
         ; inst_root := r |}.

      Definition realAt (I : Inst) (depth : nat) : PackageSet.t :=
        if Nat.ltb 0 depth then inst_real I else PackageSet.empty.

      Definition withReal (I : Inst) (R : PackageSet.t) : Inst :=
        {| inst_real := R
         ; inst_deps := inst_deps I
         ; inst_peers := inst_peers I
         ; inst_optDeps := inst_optDeps I
         ; inst_optPeers := inst_optPeers I
         ; inst_root := inst_root I |}.

      Lemma suffix_nil : forall l, Suffix nil l.
      Proof. induction l; constructor; assumption. Qed.

      Lemma mem_decodeFound : forall ws u,
          VSet.In u (decodeFound ws) <->
          Reduced.VSet.In (ReducedV.Found nil u) ws.
      Proof.
        intros ws u; unfold decodeFound; rewrite SOwv.mem_filterMap; split.
        - intros [[v | [| b l] u' |] [Hw E]]; try discriminate E.
          injection E as ->; exact Hw.
        - intro H; exists (ReducedV.Found nil u); auto.
      Qed.

      Lemma mem_accept : forall la vs w,
          Reduced.VSet.In w (accept la vs) <->
          exists l' u, Suffix l' la /\ VSet.In u vs /\ w = ReducedV.Found l' u.
      Proof.
        intros la vs w; unfold accept; rewrite mem_along; split.
        - intros [l' [u [Hs [_ H]]]]; exists l', u; auto.
        - intros [l' [u [Hs H]]]; exists l', u; auto.
      Qed.

      Lemma decodeFound_optAccept : forall optional la vs,
          decodeFound (optAccept optional la vs) = vs.
      Proof.
        intros optional la vs; apply VSet.ext; intro u.
        rewrite mem_decodeFound, mem_optAccept, mem_accept; split.
        - intros [[_ E] | [l' [u' [_ [Hu E]]]]]; [discriminate E |].
          injection E as _ ->; exact Hu.
        - intro Hu; right; exists nil, u; split; [apply suffix_nil | auto].
      Qed.

      Lemma mem_bot_optAccept : forall optional la vs,
          Reduced.VSet.mem ReducedV.Bot (optAccept optional la vs) = optional.
      Proof.
        intros optional la vs.
        destruct (Reduced.VSet.mem ReducedV.Bot (optAccept optional la vs))
          eqn:E.
        - apply Reduced.VSet.mem_spec, mem_optAccept in E.
          destruct E as [[-> _] | E]; [reflexivity |].
          apply mem_accept in E; destruct E as [l' [u [_ [_ E]]]];
            discriminate E.
        - destruct optional; [| reflexivity].
          rewrite <- E; apply Reduced.VSet.mem_spec.
          apply mem_optAccept; left; auto.
      Qed.

      Lemma foundAtb_optAccept : forall l optional la vs,
          foundAtb l (optAccept optional la vs) = true <->
          Suffix l la /\ exists u, VSet.In u vs.
      Proof.
        intros l optional la vs; unfold foundAtb.
        rewrite Reduced.VSet.exists_spec'; split.
        - intros [w [Hw Hb]]; apply mem_optAccept in Hw.
          destruct Hw as [[_ ->] | Hw]; [discriminate Hb |].
          apply mem_accept in Hw; destruct Hw as [l' [u [Hs [Hu ->]]]].
          apply LocationEqb.eqb_true_iff in Hb; subst l'.
          split; [exact Hs | exists u; exact Hu].
        - intros [Hs [u Hu]]; exists (ReducedV.Found l u); split.
          + apply mem_optAccept; right; apply mem_accept.
            exists l, u; auto.
          + apply LocationEqb.eqb_refl.
      Qed.

      Lemma decodePeer_location : forall a optional peer vs,
          decodePeer (a :: nil) (optAccept optional (land peer (a :: nil)) vs)
          = andb peer (negb (VSet.is_empty vs)).
      Proof.
        intros a optional peer vs; unfold decodePeer.
        rewrite decodeFound_optAccept.
        destruct (VSet.is_empty vs) eqn:Hz;
          [rewrite Bool.andb_false_r; reflexivity |].
        destruct peer; cbn [land par].
        - destruct (foundAtb (a :: nil) (optAccept optional nil vs)) eqn:Hf;
            [| reflexivity].
          apply foundAtb_optAccept in Hf; destruct Hf as [Hs _].
          inversion Hs.
        - assert (Hf : foundAtb (a :: nil) (optAccept optional (a :: nil) vs)
                       = true).
          { apply foundAtb_optAccept; split; [constructor |].
            exact (VSet.choose_nonempty _ Hz). }
          rewrite Hf; reflexivity.
      Qed.

      Lemma decodePeer_root : forall optional la vs,
          decodePeer nil (optAccept optional la vs) = false.
      Proof.
        intros optional la vs; unfold decodePeer.
        rewrite decodeFound_optAccept.
        destruct (VSet.is_empty vs) eqn:Hz; [reflexivity |].
        assert (Hf : foundAtb nil (optAccept optional la vs) = true).
        { apply foundAtb_optAccept; split; [apply suffix_nil |].
          exact (VSet.choose_nonempty _ Hz). }
        rewrite Hf; reflexivity.
      Qed.

      Lemma decodeAtom_some : forall peer optional p l n ws e,
          decodeAtom peer optional p l n ws = Some e <->
          decodePeer l ws = peer /\
          Reduced.VSet.mem ReducedV.Bot ws = optional /\
          e = (p, (n, decodeFound ws)).
      Proof.
        intros; unfold decodeAtom.
        rewrite if_some_iff, Bool.andb_true_iff, !Bool.eqb_true_iff.
        split; [intros [[H1 H2] H3]; auto | intros [H1 [H2 H3]]; auto].
      Qed.

      Lemma mem_location_reduceReal : forall I depth a v,
          Reduced.PackageSet.In (ReducedN.Location nil a, ReducedV.Occupant v)
            (reduceReal I depth) <->
          PackageSet.In (a, v) (realAt I depth).
      Proof.
        intros I depth a v; rewrite mem_reduceReal, mem_versions_location.
        unfold realAt, InRange.
        destruct (Nat.ltb 0 depth) eqn:Hd;
          [apply Nat.ltb_lt in Hd | apply Nat.ltb_ge in Hd]; split.
        - intros [_ [E | [v' [_ [HR E]]]]]; [discriminate E |].
          injection E as ->; exact HR.
        - intro HR; split.
          + cbn [length]; split; [lia |].
            constructor; [exact (locationNames_repo I a v HR) | constructor].
          + right; exists v; cbn [length]; auto.
        - intros [_ [E | [v' [Hl _]]]]; [discriminate E | cbn [length] in Hl].
          lia.
        - intro H; destruct (PackageSet.empty_spec H).
      Qed.

      Theorem liftReal_reduceReal : forall I depth,
          liftReal (reduceReal I depth) = realAt I depth.
      Proof.
        intros I depth; apply PackageSet.ext; intros [a v].
        unfold liftReal; rewrite SOtp.mem_filterMap; split.
        - intros [[[| | [| b l] a' | l a'] [v' | l' u |]] [Hq E]];
            try discriminate E.
          injection E as -> ->; apply mem_location_reduceReal; exact Hq.
        - intro H; exists (ReducedN.Location nil a, ReducedV.Occupant v).
          split; [apply mem_location_reduceReal; exact H | reflexivity].
      Qed.

      Lemma mem_liftRel : forall I depth peer optional p n vs,
          Source.DependencyRel.In (p, (n, vs))
            (liftRel (fst (inst_root I)) (reduceReal I depth)
               (reduceDeps I depth) peer optional) <->
          Source.DependencyRel.In (p, (n, vs))
            (normalRel (withReal I (realAt I depth)) peer optional).
      Proof.
        intros I depth peer optional p n vs.
        set (I' := withReal I (realAt I depth)).
        assert (Hrel : forall peer0 optional0,
                   rel I' peer0 optional0 = rel I peer0 optional0)
          by (intros [|] [|]; reflexivity).
        destruct I as [R0 D0 P0 OD0 OP0 [x vr]].
        unfold liftRel; rewrite liftReal_reduceReal, SOtdd.mem_filterMap,
          mem_normalRel.
        cbn [fst inst_root].
        split.
        - intros [[[qn qv] [hn ws]] [He Hf]].
          apply mem_reduceDeps in He; destruct He as [Hq Hh].
          destruct qn as [| | [| b l0] a | l0 a];
            destruct qv as [v | l1 u |]; destruct hn as [| | l2 a2 | l n'];
            unfold tryInvAtom in Hf; cbn beta iota in Hf;
            try discriminate Hf.
          + apply mem_reduceReal in Hq; destruct Hq as [_ Hq].
            cbn [versions inst_root snd] in Hq.
            apply Reduced.VSet.singleton_spec in Hq; injection Hq as Ev.
            subst v.
            cbn [dependees inst_root] in Hh; apply mem_edgeAtoms in Hh.
            destruct Hh as [peer0 [o0 [n0 [vs0 [Hin E]]]]].
            injection E as -> -> ->.
            match type of Hf with
            | context [PackageSet.mem ?k ?s] =>
                destruct (PackageSet.mem k s) eqn:Hm; [discriminate Hf |]
            end.
            apply decodeAtom_some in Hf.
            rewrite decodePeer_root, mem_bot_optAccept,
              decodeFound_optAccept in Hf.
            destruct Hf as [<- [<- E]]; injection E as E1 E2 E3; subst.
            split.
            * unfold dependerb; apply Bool.orb_true_iff; right.
              apply PackageEqb.eqb_refl.
            * exists peer0; rewrite Hrel; split; [exact Hin |].
              unfold peerKeptb; cbn [inst_real I' withReal].
              rewrite Hm; destruct peer0; reflexivity.
          + apply mem_location_reduceReal in Hq.
            cbn [dependees] in Hh; apply mem_edgeAtoms in Hh.
            destruct Hh as [peer0 [o0 [n0 [vs0 [Hin E]]]]].
            injection E as -> -> ->.
            apply decodeAtom_some in Hf.
            rewrite decodePeer_location, mem_bot_optAccept,
              decodeFound_optAccept in Hf.
            destruct Hf as [<- [<- E]]; injection E as E1 E2 E3; subst.
            assert (Hm : PackageSet.mem (a, v) (inst_real I') = true)
              by (apply PackageSet.mem_spec; exact Hq).
            split.
            * unfold dependerb; rewrite Hm; reflexivity.
            * exists peer0; rewrite Hrel; split; [exact Hin |].
              unfold peerKeptb; rewrite Hm; reflexivity.
        - intros [Hd [peer0 [Hin ->]]]; rewrite Hrel in Hin.
          destruct (PackageSet.mem p (inst_real I')) eqn:Hm.
          + apply PackageSet.mem_spec in Hm; destruct p as [a v].
            exists ((ReducedN.Location nil a, ReducedV.Occupant v),
                    (ReducedN.Walk (a :: nil) n,
                     optAccept optional (land peer0 (a :: nil)) vs)).
            split.
            * apply mem_reduceDeps; split;
                [apply mem_location_reduceReal; exact Hm |].
              cbn [dependees]; apply mem_edgeAtoms.
              exists peer0, optional, n, vs; auto.
            * unfold tryInvAtom; cbn beta iota.
              apply decodeAtom_some.
              rewrite decodePeer_location, mem_bot_optAccept,
                decodeFound_optAccept.
              unfold peerKeptb; apply PackageSet.mem_spec in Hm; rewrite Hm.
              auto.
          + unfold dependerb in Hd; rewrite Hm in Hd; cbn [orb] in Hd.
            apply PackageEqb.eqb_true_iff in Hd.
            change (inst_root I') with (x, vr) in Hd; subst p.
            exists ((ReducedN.Root x, ReducedV.Occupant vr),
                    (ReducedN.Walk nil n,
                     optAccept optional (land peer0 nil) vs)).
            split.
            * apply mem_reduceDeps; split.
              -- apply mem_reduceReal; split; [reflexivity |].
                 apply Reduced.VSet.singleton_spec; reflexivity.
              -- cbn [dependees inst_root]; apply mem_edgeAtoms.
                 exists peer0, optional, n, vs; auto.
            * unfold tryInvAtom; cbn beta iota.
              change (inst_real I') with (realAt
                (MkInst R0 D0 P0 OD0 OP0 (x, vr)) depth) in Hm.
              rewrite Hm; apply decodeAtom_some.
              rewrite decodePeer_root, mem_bot_optAccept,
                decodeFound_optAccept.
              unfold peerKeptb.
              change (inst_real I') with (realAt
                (MkInst R0 D0 P0 OD0 OP0 (x, vr)) depth).
              rewrite Hm, Bool.andb_false_r; auto.
      Qed.

      Theorem liftRel_reduceDeps : forall I depth peer optional,
          liftRel (fst (inst_root I)) (reduceReal I depth) (reduceDeps I depth)
            peer optional =
          normalRel (withReal I (realAt I depth)) peer optional.
      Proof.
        intros I depth peer optional; apply Source.DependencyRel.ext.
        intros [p [n vs]]; apply mem_liftRel.
      Qed.

      Theorem lift_reduce_realAt : forall I depth,
          lift (inst_root I) (reduce I depth) =
          normalForm (withReal I (realAt I depth)).
      Proof.
        intros I depth; unfold lift, reduce.
        cbn [Reduced.inst_real Reduced.inst_deps].
        rewrite liftReal_reduceReal, !liftRel_reduceDeps.
        destruct I as [R0 D0 P0 OD0 OP0 [x vr]]; reflexivity.
      Qed.

      (* At depth 0 no location holds an occupant, so the image keeps no
         real package, and lift_reduce_realAt returns the normal form of I
         with no real packages. *)
      Theorem placement_lift_round_trip : forall I depth, 0 < depth ->
          lift (inst_root I) (reduce I depth) = normalForm I.
      Proof.
        intros I depth Hd; rewrite lift_reduce_realAt.
        unfold realAt; apply Nat.ltb_lt in Hd; rewrite Hd.
        destruct I; reflexivity.
      Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := (Inst * nat)%type.
    Definition Resolution := LayoutRel.t.
    Definition IsResolution (I : Inst) (L : Resolution) :=
      IsResolution (fst I) L /\ Depth (snd I) L.
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce (I : Inst) := Reduction.reduce (fst I) (snd I).
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :=
      reachable (fst I) (Reduction.placementResolution S).
    Definition encode (I : Inst) := Reduction.coreResolution (fst I) (snd I).
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.placement_soundness (fst I) (snd I) S.
    Definition completeness I L (_ : CompletenessHyp I)
        (H : IsResolution I L) :=
      Reduction.placement_completeness (fst I) (snd I) L (proj1 H) (proj2 H).
  End AsReduction.

  Module AsLift
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := (Package.t * nat)%type.
    Definition liftInput (I : AsReduction.Inst) : LiftInput :=
      (inst_root (fst I), snd I).
    Definition RoundTripHyp (I : AsReduction.Inst) := 0 < snd I.
    Definition ResolutionsHyp (_ : AsReduction.Inst)
        (_ : AsReduction.Resolution) := True.
    Definition lift (J : LiftInput) (I' : Reduction.Reduced.Inst) :
        AsReduction.Inst :=
      (L.lift (fst J) I', snd J).
    Definition normalForm (I : AsReduction.Inst) : AsReduction.Inst :=
      (L.normalForm (fst I), snd I).
    Definition lift_round_trip I (H : RoundTripHyp I) :
        lift (liftInput I) (AsReduction.reduce I) = normalForm I :=
      f_equal (fun J => (J, snd I))
        (L.placement_lift_round_trip (fst I) (snd I) H).
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :
        AsReduction.IsResolution (normalForm I) S <->
        AsReduction.IsResolution I S :=
      and_iff_compat_r (Depth (snd I) S)
        (L.placement_lift_resolutions (fst I) S).
    Definition lift_idempotent I :
        normalForm (normalForm I) = normalForm I :=
      f_equal (fun J => (J, snd I)) (L.placement_lift_idempotent (fst I)).
  End AsLift.
End Placement.

