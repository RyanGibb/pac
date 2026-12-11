From Stdlib Require Import MSets.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

Create HintDb cmp_conc.
Create Rewrite HintDb cmp_conc.

Module Concurrent (N V : UsualOrderedType) (G : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Module ParentElt := PairUOT Package Package.
  Module ParentRel := FSetUOT ParentElt.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : Source.DependencyRel.t
    ; inst_gran : V.t -> G.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) (pi : ParentRel.t) :
      Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_parent_closure :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (vs : VSet.t),
          Source.DependencyRel.In (p, (n, vs)) (inst_deps I) ->
          exists v, VSet.In v vs /\
            PackageSet.In (n, v) S /\ ParentRel.In ((n, v), p) pi
    ; res_pi_functional :
        forall n v v' p,
          ParentRel.In ((n, v), p) pi -> ParentRel.In ((n, v'), p) pi -> v = v'
    ; res_version_granularity :
        forall (n : N.t) (v v' : V.t),
          PackageSet.In (n, v) S -> PackageSet.In (n, v') S -> v <>
            v' -> inst_gran I v <> inst_gran I v'
    ; res_parent_subset :
        forall q p, ParentRel.In (q, p) pi -> PackageSet.In q S /\
          PackageSet.In p S }.

  Definition ParentDependency (I : Inst) (pi : ParentRel.t) : Prop :=
    forall m u n v, ParentRel.In ((m, u), (n, v)) pi ->
      exists vs, Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) /\
        VSet.In u vs.

  Module Reduction.
    Definition IsSplit (g : V.t -> G.t) (vs : VSet.t) : Prop :=
      exists u u', VSet.In u vs /\ VSet.In u' vs /\ g u <> g u'.

    Definition IsDirect (g : V.t -> G.t) (vs : VSet.t) : Prop :=
      forall u u', VSet.In u vs -> VSet.In u' vs -> g u = g u'.

    Module GEqb := UOTEqb G.
    Definition granEqb : G.t -> G.t -> bool := GEqb.eqb.

    Lemma granEqb_iff : forall w w', granEqb w w' = true <-> w = w'.
    Proof. exact GEqb.eqb_true_iff. Qed.

    Definition isSplitb (g : V.t -> G.t) (vs : VSet.t) : bool :=
      VSet.exists_ (fun u1 =>
        VSet.exists_ (fun u2 => negb (granEqb (g u1) (g u2))) vs) vs.

    Definition isDirectb (g : V.t -> G.t) (vs : VSet.t) : bool :=
      VSet.for_all (fun u1 =>
        VSet.for_all (fun u2 => granEqb (g u1) (g u2)) vs) vs.

    Lemma isSplitb_iff : forall g vs, isSplitb g vs = true <-> IsSplit g vs.
    Proof.
      intros g vs; unfold isSplitb, IsSplit.
      rewrite VSet.exists_spec'.
      split.
      - intros [u1 [Hu1 H1]].
        rewrite VSet.exists_spec' in H1.
        destruct H1 as [u2 [Hu2 H2]].
        exists u1, u2; repeat split; try assumption.
        apply Bool.negb_true_iff in H2.
        intro E; rewrite <- granEqb_iff in E; congruence.
      - intros [u1 [u2 [Hu1 [Hu2 Hne]]]].
        exists u1; split; [exact Hu1 |].
        rewrite VSet.exists_spec'.
        exists u2; split; [exact Hu2 |].
        apply Bool.negb_true_iff, Bool.not_true_iff_false.
        intro E; exact (Hne (proj1 (granEqb_iff _ _) E)).
    Qed.

    Lemma isSplitb_false_iff : forall g vs,
        isSplitb g vs = false <-> IsDirect g vs.
    Proof.
      intros g vs; split.
      - intros H u1 u2 Hu1 Hu2.
        destruct (G.eq_dec (g u1) (g u2)) as [E | NE]; [exact E |].
        assert (isSplitb g vs = true) as Ht
          by (apply isSplitb_iff; exists u1, u2; auto).
        congruence.
      - intro H; destruct (isSplitb g vs) eqn:E; [| reflexivity].
        apply isSplitb_iff in E; destruct E as [u1 [u2 [Hu1 [Hu2 Hne]]]].
        contradiction (Hne (H u1 u2 Hu1 Hu2)).
    Qed.

    Lemma isDirectb_iff : forall g vs, isDirectb g vs = true <-> IsDirect g vs.
    Proof.
      intros g vs; unfold isDirectb, IsDirect.
      rewrite VSet.for_all_spec'.
      split.
      - intros H u1 u2 Hu1 Hu2.
        specialize (H u1 Hu1).
        rewrite VSet.for_all_spec' in H.
        exact (proj1 (granEqb_iff _ _) (H u2 Hu2)).
      - intros H u1 Hu1.
        rewrite VSet.for_all_spec'.
        intros u2 Hu2; apply granEqb_iff; apply H; assumption.
    Qed.

    Module GranularName := PairUOT N G.
    Module IntermediateName := TripleUOT N V N.
    Module GranularNameFacts := UOTCompareFacts GranularName.
    Module IntermediateNameFacts := UOTCompareFacts IntermediateName.
    Module NFacts := UOTCompareFacts N.
    #[local] Hint Rewrite GranularNameFacts.compare_eq_iff
      IntermediateNameFacts.compare_eq_iff NFacts.compare_eq_iff : cmp_conc.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_conc.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_conc.
    #[local] Hint Extern 1 =>
      cmp_by GranularNameFacts.compare_antisym : cmp_conc.
    #[local] Hint Extern 1 =>
      cmp_by IntermediateNameFacts.compare_antisym : cmp_conc.
    #[local] Hint Extern 1 =>
      cmp_by GranularNameFacts.compare_lt_trans : cmp_conc.
    #[local] Hint Extern 1 =>
      cmp_by IntermediateNameFacts.compare_lt_trans : cmp_conc.

    (* Orig is a name the reduction never produces: another ecosystem's
       name, entering the core. *)
    Module ReducedN.
      Inductive name : Type :=
      | Orig (n : N.t)
      | Granular (n : N.t) (w : G.t)
      | Intermediate (n : N.t) (v : V.t) (m : N.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, _ => Lt
        | _, Orig _ => Gt
        | Granular n1 w1, Granular n2 w2 =>
            GranularName.compare (n1, w1) (n2, w2)
        | Granular _ _, Intermediate _ _ _ => Lt
        | Intermediate _ _ _, Granular _ _ => Gt
        | Intermediate n1 v1 m1, Intermediate n2 v2 m2 =>
            IntermediateName.compare (n1, (v1, m1)) (n2, (v2, m2))
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_conc. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_conc. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_conc. Qed.
    End ReducedN.

    Module GFacts := UOTCompareFacts G.
    Module VFacts := UOTCompareFacts V.
    #[local] Hint Rewrite GFacts.compare_eq_iff
      VFacts.compare_eq_iff : cmp_conc.
    #[local] Hint Extern 1 => cmp_by GFacts.compare_antisym : cmp_conc.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_conc.
    #[local] Hint Extern 1 => cmp_by GFacts.compare_lt_trans : cmp_conc.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_conc.

    Module ReducedV.
      Inductive version : Type :=
      | Orig (v : V.t)
      | Gran (w : G.t).
      Definition t := version.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig v1, Orig v2 => V.compare v1 v2
        | Orig _, Gran _ => Lt
        | Gran _, Orig _ => Gt
        | Gran w1, Gran w2 => G.compare w1 w2
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_conc. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_conc. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_conc. Qed.
    End ReducedV.

    Module ReducedN_OT := UOTFromCompare ReducedN.
    Module ReducedV_OT := UOTFromCompare ReducedV.
    Module Reduced := Core ReducedN_OT ReducedV_OT.

    Definition embedPkg (g : V.t -> G.t) (p : Package.t) : Reduced.Package.t :=
      (ReducedN.Granular (fst p) (g (snd p)), ReducedV.Orig (snd p)).

    Module SOptp :=
      SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition embedSet (g : V.t -> G.t) (R : PackageSet.t) :
        Reduced.PackageSet.t :=
      SOptp.map (embedPkg g) R.

    Module SOvcv := SetOps V ReducedV_OT VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvcv.map ReducedV.Orig vs.

    Definition gransOfVS (g : V.t -> G.t) (vs : VSet.t) : Reduced.VSet.t :=
      SOvcv.map (fun u => ReducedV.Gran (g u)) vs.

    Definition filterGran (g : V.t -> G.t) (w : V.t) (vs : VSet.t) : VSet.t :=
      VSet.filter (fun u => granEqb (g u) (g w)) vs.

    Module SOvtp := SetOps V Reduced.Package VSet Reduced.PackageSet.
    Module SOdtp :=
      SetOps Source.DependencyElt Reduced.Package Source.DependencyRel
      Reduced.PackageSet.
    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (inst_gran I) (inst_real I))
        (SOdtp.unionMap (fun '((n, v), (m, vs)) =>
             if isSplitb (inst_gran I) vs
             then SOvtp.map (fun u =>
                      (ReducedN.Intermediate n v m,
                       ReducedV.Gran (inst_gran I u)))
                    vs
             else Reduced.PackageSet.empty)
           (inst_deps I)).

    Module SOvtd := SetOps V Reduced.DependencyElt VSet Reduced.DependencyRel.
    Module SOdtd :=
      SetOps Source.DependencyElt Reduced.DependencyElt Source.DependencyRel
      Reduced.DependencyRel.
    Definition reduceDepsDirect (D : Source.DependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOdtd.unionMap (fun '((n, v), (m, vs)) =>
          if isDirectb g vs
          then SOvtd.map (fun u =>
                   ((ReducedN.Granular n (g v), ReducedV.Orig v),
                    (ReducedN.Granular m (g u), embedVS vs)))
                 vs
          else Reduced.DependencyRel.empty)
        D.

    Definition reduceDepsSplitEntry (D : Source.DependencyRel.t)
        (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOdtd.filterMap (fun '((n, v), (m, vs)) =>
          if isSplitb g vs
          then Some ((ReducedN.Granular n (g v), ReducedV.Orig v),
                     (ReducedN.Intermediate n v m, gransOfVS g vs))
          else None)
        D.

    Definition reduceDepsSplitFanout (D : Source.DependencyRel.t)
        (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOdtd.unionMap (fun '((n, v), (m, vs)) =>
          if isSplitb g vs
          then SOvtd.map (fun u =>
                   ((ReducedN.Intermediate n v m, ReducedV.Gran (g u)),
                    (ReducedN.Granular m (g u), embedVS (filterGran g u vs))))
                 vs
          else Reduced.DependencyRel.empty)
        D.

    Definition reduceDepsEmpty (D : Source.DependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOdtd.filterMap (fun '((n, v), (m, vs)) =>
          if VSet.is_empty vs
          then Some ((ReducedN.Granular n (g v), ReducedV.Orig v),
                     (ReducedN.Intermediate n v m, Reduced.VSet.empty))
          else None)
        D.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union (reduceDepsDirect (inst_deps I) (inst_gran I))
        (Reduced.DependencyRel.union
           (reduceDepsSplitEntry (inst_deps I) (inst_gran I))
           (Reduced.DependencyRel.union
              (reduceDepsSplitFanout (inst_deps I) (inst_gran I))
              (reduceDepsEmpty (inst_deps I) (inst_gran I)))).

    Lemma mem_filterGran : forall g w vs u,
        VSet.In u (filterGran g w vs) <-> VSet.In u vs /\ g u = g w.
    Proof.
      intros g w vs u; unfold filterGran.
      rewrite VSet.filter_spec'.
      rewrite granEqb_iff; reflexivity.
    Qed.
    Inductive ReducedPkg (R : PackageSet.t) (D : Source.DependencyRel.t)
        (g : V.t -> G.t) :
        Reduced.Package.t -> Prop :=
    | PkgEmbed : forall n v, PackageSet.In (n, v) R ->
        ReducedPkg R D g (ReducedN.Granular n (g v), ReducedV.Orig v)
    | PkgIntermediate : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> IsSplit g vs ->
          VSet.In u vs ->
        ReducedPkg R D g (ReducedN.Intermediate n v m, ReducedV.Gran (g u)).

    Lemma mem_reduceReal : forall I q,
        Reduced.PackageSet.In q (reduceReal I) <->
        ReducedPkg (inst_real I) (inst_deps I) (inst_gran I) q.
    Proof.
      intros I q; unfold reduceReal, embedSet.
      rewrite Reduced.PackageSet.union_spec, SOptp.mem_map, SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [Hp ->]] | [[[n v] [m vs]] [HD Hh]]];
          [apply PkgEmbed; exact Hp |].
        cbn beta iota in Hh; apply SOdtp.in_if_empty in Hh as [Hs Hm].
        apply SOvtp.mem_map in Hm; destruct Hm as [u [Hu ->]].
        apply isSplitb_iff in Hs; eapply PkgIntermediate; eassumption.
      - destruct 1 as [n v Hp | n v m vs u HD Hs Hu];
          [left; exists (n, v); auto | right].
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOdtp.in_if_empty; rewrite isSplitb_iff, SOvtp.mem_map; eauto.
    Qed.

    Inductive ReducedEdge (D : Source.DependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyElt.t -> Prop :=
    | EdgeDirect : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> IsDirect g vs ->
          VSet.In u vs ->
        ReducedEdge D g ((ReducedN.Granular n (g v), ReducedV.Orig v),
                         (ReducedN.Granular m (g u), embedVS vs))
    | EdgeSplitEntry : forall n v m vs,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> IsSplit g vs ->
        ReducedEdge D g ((ReducedN.Granular n (g v), ReducedV.Orig v),
                         (ReducedN.Intermediate n v m, gransOfVS g vs))
    | EdgeSplitFanout : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> IsSplit g vs ->
          VSet.In u vs ->
        ReducedEdge D g ((ReducedN.Intermediate n v m, ReducedV.Gran (g u)),
                         (ReducedN.Granular m (g u),
                          embedVS (filterGran g u vs)))
    | EdgeEmpty : forall n v m,
        Source.DependencyRel.In ((n, v), (m, VSet.empty)) D ->
        ReducedEdge D g ((ReducedN.Granular n (g v), ReducedV.Orig v),
                         (ReducedN.Intermediate n v m, Reduced.VSet.empty)).

    Lemma mem_reduceDeps : forall I y,
        Reduced.DependencyRel.In y (reduceDeps I) <->
        ReducedEdge (inst_deps I) (inst_gran I) y.
    Proof.
      intros I y; unfold reduceDeps, reduceDepsDirect, reduceDepsSplitEntry,
        reduceDepsSplitFanout, reduceDepsEmpty.
      rewrite !Reduced.DependencyRel.union_spec, !SOdtd.mem_unionMap,
        !SOdtd.mem_filterMap.
      split.
      - intros [H | [H | [H | H]]]; destruct H as [[[n v] [m vs]] [HD H]];
          cbn beta iota in H.
        + apply SOdtd.in_if_empty in H as [Hd Hm].
          apply SOvtd.mem_map in Hm; destruct Hm as [u [Hu ->]].
          apply isDirectb_iff in Hd; apply EdgeDirect; assumption.
        + destruct (isSplitb (inst_gran I) vs) eqn:Hs; [| discriminate].
          injection H as <-; apply isSplitb_iff in Hs.
          apply EdgeSplitEntry; assumption.
        + apply SOdtd.in_if_empty in H as [Hs Hm].
          apply SOvtd.mem_map in Hm; destruct Hm as [u [Hu ->]].
          apply isSplitb_iff in Hs; apply EdgeSplitFanout; assumption.
        + destruct (VSet.is_empty vs) eqn:He; [| discriminate].
          injection H as <-; apply VSet.is_empty_iff in He; subst vs.
          apply EdgeEmpty; assumption.
      - destruct 1 as [n v m vs u HD Hd Hu | n v m vs HD Hs
                      | n v m vs u HD Hs Hu | n v m HD];
          [left | right; left | right; right; left | right; right; right].
        + exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
          apply SOdtd.in_if_empty; rewrite isDirectb_iff, SOvtd.mem_map; eauto.
        + exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
          apply isSplitb_iff in Hs; rewrite Hs; reflexivity.
        + exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
          apply SOdtd.in_if_empty; rewrite isSplitb_iff, SOvtd.mem_map; eauto.
        + exists ((n, v), (m, VSet.empty)); split; [exact HD | simpl];
            reflexivity.
    Qed.

    Definition tryInvPkg (g : V.t -> G.t) (p : Reduced.Package.t) :
        option Package.t :=
      match p with
      | (ReducedN.Granular n w, ReducedV.Orig v) =>
          if G.eq_dec w (g v) then Some (n, v) else None
      | _ => None
      end.

    Lemma tryInvPkg_embed : forall g p, tryInvPkg g (embedPkg g p) = Some p.
    Proof.
      intros g [n v]; unfold tryInvPkg, embedPkg; cbn [fst snd].
      apply dec_refl.
    Qed.

    Lemma tryInvPkg_some : forall g (p' : Reduced.Package.t) (p : Package.t),
        tryInvPkg g p' = Some p -> embedPkg g p = p'.
    Proof.
      intros g [[n0 | n w | n v m] [v' | w']] p H; cbn [tryInvPkg] in H;
        try discriminate.
      destruct (G.eq_dec w (g v')) as [-> | NE]; [| discriminate].
      injection H as <-; reflexivity.
    Qed.

    Module SOtpp :=
      SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
    Lemma embedPkg_injective : forall g (p q : Package.t),
        embedPkg g p = embedPkg g q -> p = q.
    Proof.
      intro g;
        exact (SOtpp.emb_injective (tryInvPkg g) (embedPkg g)
                 (tryInvPkg_embed g)).
    Qed.

    Definition concurrentResolution (g : V.t -> G.t) (S : Reduced.PackageSet.t)
        : PackageSet.t :=
      SOtpp.filterMap (tryInvPkg g) S.

    Lemma mem_concurrentResolution :
        forall g (S : Reduced.PackageSet.t) (p : Package.t),
        PackageSet.In p (concurrentResolution g S) <->
          Reduced.PackageSet.In (embedPkg g p) S.
    Proof.
      intro g; unfold concurrentResolution.
      exact (SOtpp.mem_filterMap_inv (tryInvPkg g) (embedPkg g)
               (tryInvPkg_embed g) (tryInvPkg_some g)).
    Qed.

    Definition piGuardb (g : V.t -> G.t) (S : Reduced.PackageSet.t)
        (n : N.t) (v : V.t) (m : N.t) (vs : VSet.t) (u : V.t) : bool :=
      andb (Reduced.PackageSet.mem (ReducedN.Granular m (g u), ReducedV.Orig u)
            S)
        (andb (Reduced.PackageSet.mem
               (ReducedN.Granular n (g v), ReducedV.Orig v) S)
           (implb (isSplitb g vs)
              (VSet.exists_ (fun u0 =>
                   andb (Reduced.PackageSet.mem
                           (ReducedN.Intermediate n v m, ReducedV.Gran (g u0))
                             S)
                     (granEqb (g u) (g u0)))
                 vs))).

    Lemma piGuardb_iff : forall g S n v m vs u,
        piGuardb g S n v m vs u = true <->
        Reduced.PackageSet.In (ReducedN.Granular m (g u), ReducedV.Orig u) S /\
        Reduced.PackageSet.In (ReducedN.Granular n (g v), ReducedV.Orig v) S /\
        (IsSplit g vs ->
           exists u0, VSet.In u0 vs /\
             Reduced.PackageSet.In
               (ReducedN.Intermediate n v m, ReducedV.Gran (g u0)) S /\
             g u = g u0).
    Proof.
      intros g S n v m vs u; unfold piGuardb.
      rewrite !Bool.andb_true_iff, Bool.implb_true_iff,
        !Reduced.PackageSet.mem_spec,
        isSplitb_iff.
      rewrite VSet.exists_spec'.
      split.
      - intros [H1 [H2 H3]]; repeat split; try assumption.
        intro Hs; destruct (H3 Hs) as [u0 [Hu0 Hb]].
        apply Bool.andb_true_iff in Hb; destruct Hb as [Hm Hg].
        apply Reduced.PackageSet.mem_spec in Hm.
        exists u0; repeat split; try assumption.
        exact (proj1 (granEqb_iff _ _) Hg).
      - intros [H1 [H2 H3]]; repeat split; try assumption.
        intro Hs; destruct (H3 Hs) as [u0 [Hu0 [Hm Hg]]].
        exists u0; split; [exact Hu0 |].
        apply Bool.andb_true_iff; split.
        + apply Reduced.PackageSet.mem_spec; exact Hm.
        + apply granEqb_iff; exact Hg.
    Qed.

    Module SOvpp := SetOps V ParentElt VSet ParentRel.
    Module SOdpp :=
      SetOps Source.DependencyElt ParentElt Source.DependencyRel ParentRel.
    Definition parents (I : Inst) (S : Reduced.PackageSet.t) : ParentRel.t :=
      SOdpp.unionMap (fun '((n, v), (m, vs)) =>
          SOvpp.filterMap (fun u =>
              if piGuardb (inst_gran I) S n v m vs u
              then Some ((m, u), (n, v))
              else None)
            vs)
        (inst_deps I).

    Lemma mem_parents : forall I S m u n v,
        ParentRel.In ((m, u), (n, v)) (parents I S) <->
        exists vs, Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) /\
          VSet.In u vs /\
          Reduced.PackageSet.In
            (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v) S /\
          Reduced.PackageSet.In
            (ReducedN.Granular m (inst_gran I u), ReducedV.Orig u) S /\
          (IsSplit (inst_gran I) vs ->
             Reduced.PackageSet.In
               (ReducedN.Intermediate n v m, ReducedV.Gran (inst_gran I u)) S).
    Proof.
      intros I S m u n v; unfold parents; rewrite SOdpp.mem_unionMap.
      split.
      - intros [[[n' v'] [m' vs]] [HeD Hh]]; cbn beta iota in Hh.
        apply SOvpp.mem_filterMap_if in Hh; destruct Hh as [u' [Hu [Hg E]]].
        injection E as <- <- <- <-.
        apply piGuardb_iff in Hg; destruct Hg as (HuS & HvS & Hsc).
        exists vs; repeat split; try assumption.
        intro Hs; destruct (Hsc Hs) as (u0 & _ & Hi & ->); exact Hi.
      - intros (vs & HD & Hu & HvS & HuS & Hsc).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOvpp.mem_filterMap_if; exists u; rewrite piGuardb_iff.
        split; [exact Hu | split; [| reflexivity]].
        split; [exact HuS | split; [exact HvS |]].
        intro Hs; exists u; auto.
    Qed.

    Lemma embedPkg_mem_reduceReal : forall I (p : Package.t),
        Reduced.PackageSet.In (embedPkg (inst_gran I) p) (reduceReal I) ->
          PackageSet.In p (inst_real I).
    Proof.
      intros I [n v] H; apply mem_reduceReal in H.
      unfold embedPkg in H; cbn [fst snd] in H.
      inversion H; subst; assumption.
    Qed.

    Lemma mem_reduceDeps_direct : forall I n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
          IsDirect (inst_gran I) vs -> VSet.In u vs ->
        Reduced.DependencyRel.In
          ((ReducedN.Granular n (inst_gran I v), ReducedV.Orig v),
           (ReducedN.Granular m (inst_gran I u), embedVS vs))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps, EdgeDirect; assumption. Qed.

    Lemma mem_reduceDeps_split1 : forall I n v m vs,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
          IsSplit (inst_gran I) vs ->
        Reduced.DependencyRel.In
          ((ReducedN.Granular n (inst_gran I v), ReducedV.Orig v),
           (ReducedN.Intermediate n v m, gransOfVS (inst_gran I) vs))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps, EdgeSplitEntry; assumption. Qed.

    Lemma mem_reduceDeps_split2 : forall I n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
          IsSplit (inst_gran I) vs -> VSet.In u vs ->
        Reduced.DependencyRel.In
          ((ReducedN.Intermediate n v m, ReducedV.Gran (inst_gran I u)),
           (ReducedN.Granular m (inst_gran I u),
            embedVS (filterGran (inst_gran I) u vs)))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps, EdgeSplitFanout; assumption. Qed.

    Lemma mem_reduceDeps_empty : forall I n v m,
        Source.DependencyRel.In ((n, v), (m, VSet.empty)) (inst_deps I) ->
        Reduced.DependencyRel.In
          ((ReducedN.Granular n (inst_gran I v), ReducedV.Orig v),
           (ReducedN.Intermediate n v m, Reduced.VSet.empty))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps, EdgeEmpty; assumption. Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I)
        (embedPkg (inst_gran I) (inst_root I)).

    Theorem concurrent_soundness :
      forall I (S : Reduced.PackageSet.t),
        Source.FunctionalInName (inst_deps I) ->
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (concurrentResolution (inst_gran I) S) (parents I S).
    Proof.
      intros I S Hfunc Hres.
      destruct Hres as [Hsub Hroot Hdep Huniq].
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      constructor.
      - intros p Hp; apply mem_concurrentResolution in Hp.
        exact (embedPkg_mem_reduceReal I p (Hsub _ Hp)).
      - apply mem_concurrentResolution; exact Hroot.
      - intros [n v] Hp m vs Hdep0.
        apply mem_concurrentResolution in Hp;
          unfold embedPkg in Hp; simpl in Hp.
        destruct (VSet.is_empty vs) eqn:Hemp.
        + apply VSet.is_empty_iff in Hemp; subst vs.
          destruct (Hdep _ Hp _ _ (mem_reduceDeps_empty I n v m Hdep0))
            as [v' [Hv' _]].
          destruct (SOvcv.empty_in _ Hv').
        + destruct (isSplitb (inst_gran I) vs) eqn:Hs.
          * apply isSplitb_iff in Hs.
            destruct (Hdep _ Hp _ _
                (mem_reduceDeps_split1 I n v m vs Hdep0 Hs))
              as [v' [Hv' Hv'S]].
            unfold gransOfVS in Hv'; apply SOvcv.mem_map in Hv';
              destruct Hv' as [u0 [Hu0 ->]].
            destruct (Hdep _ Hv'S _ _
                (mem_reduceDeps_split2 I n v m vs u0 Hdep0 Hs Hu0))
              as [v'' [Hv'' Hv''S]].
            unfold embedVS in Hv''; apply SOvcv.mem_map in Hv'';
              destruct Hv'' as [u [Hu ->]].
            apply mem_filterGran in Hu; destruct Hu as [Hu Hgu].
            assert (Reduced.PackageSet.In
              (ReducedN.Granular m (inst_gran I u), ReducedV.Orig u) S)
              as HuS
              by (rewrite Hgu; exact Hv''S).
            exists u; split; [exact Hu | split].
            -- apply mem_concurrentResolution; exact HuS.
            -- apply mem_parents.
               exists vs.
               repeat split; try assumption.
               intros _; rewrite Hgu; exact Hv'S.
          * pose proof (proj1 (isSplitb_false_iff (inst_gran I) vs) Hs)
              as Hdir.
            destruct (VSet.choose vs) as [u0 |] eqn:Hch.
            2:{ apply VSet.choose_spec2 in Hch.
                rewrite <- VSet.is_empty_spec in Hch; congruence. }
            pose proof (VSet.choose_spec1 Hch) as Hu0.
            destruct (Hdep _ Hp _ _
                (mem_reduceDeps_direct I n v m vs u0 Hdep0 Hdir Hu0))
              as [v' [Hv' Hv'S]].
            unfold embedVS in Hv'; apply SOvcv.mem_map in Hv';
              destruct Hv' as [u [Hu ->]].
            pose proof (Hdir u u0 Hu Hu0) as Hgu.
            assert (Reduced.PackageSet.In
              (ReducedN.Granular m (inst_gran I u), ReducedV.Orig u) S)
              as HuS
              by (rewrite Hgu; exact Hv'S).
            exists u; split; [exact Hu | split].
            -- apply mem_concurrentResolution; exact HuS.
            -- apply mem_parents.
               exists vs.
               repeat split; try assumption.
               intro Hsplit; exfalso.
               destruct Hsplit as [u1 [u2 [Hu1 [Hu2 Hne]]]].
               exact (Hne (Hdir u1 u2 Hu1 Hu2)).
      - intros m u u' [n v] H1 H2.
        apply mem_parents in H1, H2.
        destruct H1 as (vs & HD1 & Hu & _ & HuS & Hsc).
        destruct H2 as (vs' & HD2 & Hu' & _ & Hu'S & Hsc').
        assert (vs' = vs) as -> by exact (Hfunc _ _ _ _ HD2 HD1).
        assert (inst_gran I u' = inst_gran I u) as Hg.
        { destruct (isSplitb (inst_gran I) vs) eqn:Hs.
          - apply isSplitb_iff in Hs.
            assert (ReducedV.Gran (inst_gran I u') =
                    ReducedV.Gran (inst_gran I u)) as Hg0
              by exact (Huniq _ _ _ (Hsc' Hs) (Hsc Hs)).
            injection Hg0 as Hg0; exact Hg0.
          - exact (proj1 (isSplitb_false_iff (inst_gran I) vs) Hs u' u Hu'
                     Hu). }
        rewrite Hg in Hu'S.
        pose proof (Huniq _ _ _ HuS Hu'S) as He.
        injection He as He; exact He.
      - intros n v v' Hv Hv' Hne Hg.
        apply mem_concurrentResolution in Hv, Hv'; unfold embedPkg in Hv, Hv';
          simpl in Hv, Hv'.
        rewrite Hg in Hv.
        pose proof (Huniq _ _ _ Hv Hv') as He.
        injection He as He; exact (Hne He).
      - intros [m u] [n v] Hcp.
        apply mem_parents in Hcp.
        destruct Hcp as (vs & _ & _ & HvS & HuS & _).
        split; apply mem_concurrentResolution; [exact HuS | exact HvS].
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t)
        (pi : ParentRel.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (SOptp.map (embedPkg (inst_gran I)) S)
        (SOdtp.unionMap (fun '((n, v), (m, vs)) =>
             if andb (isSplitb (inst_gran I) vs) (PackageSet.mem (n, v) S)
             then SOvtp.filterMap (fun u =>
                      if andb (PackageSet.mem (m, u) S)
                           (ParentRel.mem ((m, u), (n, v)) pi)
                      then Some (ReducedN.Intermediate n v m,
                                 ReducedV.Gran (inst_gran I u))
                      else None)
                    vs
             else Reduced.PackageSet.empty)
           (inst_deps I)).

    Inductive CorePkg (S : PackageSet.t) (pi : ParentRel.t)
        (D : Source.DependencyRel.t)
        (g : V.t -> G.t) : Reduced.Package.t -> Prop :=
    | CoreGranular : forall n v, PackageSet.In (n, v) S ->
        CorePkg S pi D g (ReducedN.Granular n (g v), ReducedV.Orig v)
    | CoreIntermediate : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> PackageSet.In (n, v) S ->
        IsSplit g vs -> PackageSet.In (m, u) S -> VSet.In u vs ->
        ParentRel.In ((m, u), (n, v)) pi ->
        CorePkg S pi D g (ReducedN.Intermediate n v m, ReducedV.Gran (g u)).

    Lemma mem_coreResolution : forall I S pi (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution I S pi) <->
          CorePkg S pi (inst_deps I) (inst_gran I) q.
    Proof.
      intros I S pi q; unfold coreResolution.
      rewrite Reduced.PackageSet.union_spec, SOptp.mem_map, SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [HpS ->]] | [[[n v] [m vs]] [HD Hh]]];
          [apply CoreGranular; exact HpS |].
        cbn beta iota in Hh; apply SOdtp.in_if_empty in Hh as [Hg Hm].
        apply SOvtp.mem_filterMap_if in Hm; destruct Hm as [u [Hu [Hb ->]]].
        rewrite Bool.andb_true_iff, isSplitb_iff, PackageSet.mem_spec in Hg.
        rewrite Bool.andb_true_iff, PackageSet.mem_spec,
          ParentRel.mem_spec in Hb.
        eapply CoreIntermediate; try eassumption; tauto.
      - destruct 1 as [n v HpS | n v m vs u HD Hnv Hs Hmu Hu Hpi];
          [left; exists (n, v); auto | right].
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOdtp.in_if_empty; rewrite SOvtp.mem_filterMap_if.
        rewrite Bool.andb_true_iff, isSplitb_iff, PackageSet.mem_spec.
        split; [tauto |]; exists u.
        rewrite Bool.andb_true_iff, PackageSet.mem_spec, ParentRel.mem_spec.
        repeat split; auto.
    Qed.

    Lemma mem_coreResolution_granular : forall I S pi n v,
        PackageSet.In (n, v) S ->
        Reduced.PackageSet.In
          (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v)
          (coreResolution I S pi).
    Proof. intros; apply mem_coreResolution, CoreGranular; assumption. Qed.

    Lemma mem_coreResolution_intermediate : forall I S pi n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In (n, v) S -> IsSplit (inst_gran I) vs ->
        PackageSet.In (m, u) S -> VSet.In u vs ->
        ParentRel.In ((m, u), (n, v)) pi ->
        Reduced.PackageSet.In
          (ReducedN.Intermediate n v m, ReducedV.Gran (inst_gran I u))
          (coreResolution I S pi).
    Proof. intros; apply mem_coreResolution; econstructor; eassumption. Qed.

    Theorem concurrent_completeness :
      forall I (S : PackageSet.t) (pi : ParentRel.t),
        IsResolution I S pi ->
        Reduced.IsResolution (reduce I) (coreResolution I S pi).
    Proof.
      intros I S pi Hres.
      destruct Hres as [Hsub Hroot Hpc Hpif Hvg Hps].
      unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros q Hq; apply mem_reduceReal; apply mem_coreResolution in Hq.
        destruct Hq as [n v Hnv | n v m vs u HD Hnv Hs Hmu Hu Hpi];
          [apply PkgEmbed, Hsub, Hnv | eapply PkgIntermediate; eassumption].
      - destruct I as [R D g [n_r v_r]].
        exact (mem_coreResolution_granular _ S pi n_r v_r Hroot).
      - intros q Hq m'' vs'' Hd.
        apply mem_coreResolution in Hq; apply mem_reduceDeps in Hd.
        destruct Hq as [n v Hnv | n v m vs u HD Hnv Hs Hmu Hu Hpi].
        + inversion Hd as [n' v' m' vs' u' HD' Hdir' Hu' | n' v' m' vs' HD' Hs'
                          | | n' v' m' HD']; subst.
          * destruct (Hpc _ Hnv _ _ HD') as [u [Huv [HmuS Hpiu]]].
            exists (ReducedV.Orig u); split.
            { unfold embedVS; apply SOvcv.mem_map;
                exists u; split; [exact Huv | reflexivity]. }
            { rewrite <- (Hdir' u u' Huv Hu').
              exact (mem_coreResolution_granular I S pi m' u HmuS). }
          * destruct (Hpc _ Hnv _ _ HD') as [u [Huv [HmuS Hpiu]]].
            exists (ReducedV.Gran (inst_gran I u)); split.
            { unfold gransOfVS; apply SOvcv.mem_map;
                exists u; split; [exact Huv | reflexivity]. }
            { exact (mem_coreResolution_intermediate I S pi n v m' vs' u
                       HD' Hnv Hs' HmuS Huv Hpiu). }
          * destruct (Hpc _ Hnv _ _ HD') as [u [Huv _]].
            destruct (VSet.empty_spec Huv).
        + inversion Hd as [| | n' v' m' vs' u' HD' Hs' Hu' |]; subst.
          match goal with Hg : inst_gran I u' = inst_gran I u |- _ =>
            rename Hg into Hgu end.
          destruct (Hpc _ Hnv _ _ HD') as [w [Hw [_ Hpiw]]].
          assert (w = u) as -> by exact (Hpif _ _ _ _ Hpiw Hpi).
          exists (ReducedV.Orig u); split.
          { unfold embedVS; apply SOvcv.mem_map; exists u; split;
              [| reflexivity].
            apply mem_filterGran; split; [exact Hw | symmetry; exact Hgu]. }
          { rewrite Hgu.
            exact (mem_coreResolution_granular I S pi m u Hmu). }
      - intros n v v' H1 H2.
        apply mem_coreResolution in H1, H2.
        inversion H1
          as [n1 v1 Hm1 | n1 v1 m1 vs1 u1 Hd1 Hnv1 Hs1 Hmu1 Hu1 Hpi1]; subst;
          inversion H2
          as [n2 v2 Hm2 | n2 v2 m2 vs2 u2 Hd2 Hnv2 Hs2 Hmu2 Hu2 Hpi2]; subst.
        + destruct (V.eq_dec v1 v2) as [-> | NE]; [reflexivity | exfalso].
          apply (Hvg n1 v1 v2 Hm1 Hm2 NE); congruence.
        + rewrite (Hpif _ _ _ _ Hpi1 Hpi2); reflexivity.
    Qed.

    Lemma concurrentResolution_coreResolution : forall I S pi,
        concurrentResolution (inst_gran I) (coreResolution I S pi) = S.
    Proof.
      intros I S pi; apply PackageSet.ext; intros [n v].
      rewrite mem_concurrentResolution, mem_coreResolution.
      unfold embedPkg; cbn [fst snd].
      split; [intro H; inversion H; assumption | apply CoreGranular].
    Qed.

    Lemma coreResolution_granular_inv : forall I S pi n v,
        Reduced.PackageSet.In
          (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v)
          (coreResolution I S pi) ->
        PackageSet.In (n, v) S.
    Proof.
      intros I S pi n v H; apply mem_coreResolution in H.
      inversion H; assumption.
    Qed.

    Lemma coreResolution_intermediate_inv : forall I S pi n v m w,
        Reduced.PackageSet.In (ReducedN.Intermediate n v m, ReducedV.Gran w)
          (coreResolution I S pi) ->
        exists u, PackageSet.In (m, u) S /\ ParentRel.In ((m, u), (n, v)) pi /\
          inst_gran I u = w.
    Proof.
      intros I S pi n v m w H; apply mem_coreResolution in H.
      inversion H; subst; eauto.
    Qed.

    Lemma parents_coreResolution_iff : forall I S pi,
        IsResolution I S pi ->
        forall m u n v,
          ParentRel.In ((m, u), (n, v)) (parents I (coreResolution I S pi))
          <-> ParentRel.In ((m, u), (n, v)) pi /\
              exists vs,
                Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) /\
                VSet.In u vs.
    Proof.
      intros I S pi [_ _ Hpc _ Hvg Hps] m u n v; rewrite mem_parents.
      split.
      - intros (vs & HD & Hu & Hnv & Hmu & Hsplit).
        split; [| exists vs; split; assumption].
        apply coreResolution_granular_inv in Hnv, Hmu.
        destruct (isSplitb (inst_gran I) vs) eqn:Es.
        + apply isSplitb_iff in Es.
          pose proof (Hsplit Es) as Hint.
          apply coreResolution_intermediate_inv in Hint.
          destruct Hint as (u1 & Hmu1 & Hpi1 & Hg1).
          destruct (V.eq_dec u u1) as [-> | NE]; [exact Hpi1 | exfalso].
          apply (Hvg m u u1 Hmu Hmu1 NE); congruence.
        + apply isSplitb_false_iff in Es.
          destruct (Hpc _ Hnv _ _ HD) as (w & Hw & HwS & Hpiw).
          destruct (V.eq_dec u w) as [-> | NE]; [exact Hpiw | exfalso].
          exact (Hvg m u w Hmu HwS NE (Es u w Hu Hw)).
      - intros [Hpi (vs & HD & Hu)].
        destruct (Hps _ _ Hpi) as [HmS HnS].
        exists vs.
        split; [exact HD |].
        split; [exact Hu |].
        split; [exact (mem_coreResolution_granular I S pi n v HnS) |].
        split; [exact (mem_coreResolution_granular I S pi m u HmS) |].
        intro Hs.
        exact (mem_coreResolution_intermediate I S pi n v m vs u
                 HD HnS Hs HmS Hu Hpi).
    Qed.

    Theorem concurrent_retraction : forall I S pi,
        IsResolution I S pi -> ParentDependency I pi ->
        concurrentResolution (inst_gran I) (coreResolution I S pi) = S /\
        parents I (coreResolution I S pi) = pi.
    Proof.
      intros I S pi Hres Hdep.
      split; [apply concurrentResolution_coreResolution |].
      apply ParentRel.ext; intros [[m u] [n v]].
      rewrite (parents_coreResolution_iff _ _ _ Hres).
      split; [intros [H _]; exact H | intro H; exact (conj H (Hdep _ _ _ _ H))].
    Qed.

    Module Locality.
      Lemma reduceDeps_mono : forall I I' (y : Reduced.DependencyElt.t),
          inst_gran I' = inst_gran I ->
          Source.DependencyRel.Subset (inst_deps I') (inst_deps I) ->
          Reduced.DependencyRel.In y (reduceDeps I') ->
          Reduced.DependencyRel.In y (reduceDeps I).
      Proof.
        intros I I' y Hg HD; revert y.
        unfold reduceDeps, reduceDepsDirect, reduceDepsSplitEntry,
          reduceDepsSplitFanout, reduceDepsEmpty; rewrite Hg.
        repeat apply SOdtd.union_subset.
        - apply SOdtd.unionMap_mono; [exact HD | intros x z Hz; exact Hz].
        - apply SOdtd.filterMap_mono; [exact HD | intros x z Hz; exact Hz].
        - apply SOdtd.unionMap_mono; [exact HD | intros x z Hz; exact Hz].
        - apply SOdtd.filterMap_mono; [exact HD | intros x z Hz; exact Hz].
      Qed.

      Module DependencyRelFibred :=
        FibredLabelledRel Package N VSet.AsUOT Source.DependencyElt
          Source.DependencyRel.
      Include GranularityFibre N V G Package PackageSet.

      Definition granularSubInst (I : Inst) (n : N.t) (w : G.t) : Inst :=
        {| inst_real := granFibre (inst_gran I) (inst_real I) n w
         ; inst_deps := Source.DependencyRel.empty
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition intermediateSubInst (I : Inst) (n : N.t) (v : V.t)
          (m : N.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.endsFibre (inst_deps I) (n, v) m
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Theorem versions_lookupGranular : forall I (n : N.t) (w : G.t),
          Reduced.versions (reduceReal I) (ReducedN.Granular n w) =
          Reduced.versions (reduceReal (granularSubInst I n w))
            (ReducedN.Granular n w).
      Proof.
        intros I n w; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal;
          cbn [granularSubInst inst_real inst_deps inst_gran].
        split; intro H; inversion H as [m u HR |]; subst; apply PkgEmbed.
        - apply mem_granFibre; auto.
        - apply mem_granFibre in HR; tauto.
      Qed.

      Theorem dependees_lookupGranular : forall I n v,
          Reduced.dependees (reduceDeps I)
            (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v) =
          Reduced.dependees (reduceDeps (pkgSubInst I (n, v)))
            (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v).
      Proof.
        intros I n v; apply Reduced.dependees_ext; intros [m vs].
        split; [| apply reduceDeps_mono;
                  [reflexivity | apply DependencyRelFibred.tailFibre_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        cbn [pkgSubInst inst_deps inst_gran].
        inversion H; subst;
          [apply EdgeDirect | apply EdgeSplitEntry | apply EdgeEmpty];
          try assumption;
          apply DependencyRelFibred.mem_tailFibre;
            (split; [assumption | reflexivity]).
      Qed.

      Theorem dependees_lookupGranularGran : forall I n (w w' : G.t),
          Reduced.dependees (reduceDeps I)
            (ReducedN.Granular n w, ReducedV.Gran w') =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n w w'; apply Reduced.dependees_empty_iff; intros [m vs] H.
        apply mem_reduceDeps in H; inversion H.
      Qed.

      Theorem versions_lookupIntermediate : forall I n v m,
          Reduced.versions (reduceReal I) (ReducedN.Intermediate n v m) =
          Reduced.versions (reduceReal (intermediateSubInst I n v m))
            (ReducedN.Intermediate n v m).
      Proof.
        intros I n v m; apply Reduced.versions_ext; intro w.
        rewrite !mem_reduceReal;
          cbn [intermediateSubInst inst_real inst_deps inst_gran].
        split; intro H; inversion H as [| n' v' m' vs u HD Hs Hu]; subst;
          apply (PkgIntermediate _ _ _ n v m vs u); try assumption.
        - apply DependencyRelFibred.mem_endsFibre.
          split; [exact HD | split; reflexivity].
        - apply DependencyRelFibred.mem_endsFibre in HD; tauto.
      Qed.

      Theorem dependees_lookupIntermediate : forall I n v m w,
          Reduced.dependees (reduceDeps I)
            (ReducedN.Intermediate n v m, ReducedV.Gran w) =
          Reduced.dependees (reduceDeps (intermediateSubInst I n v m))
            (ReducedN.Intermediate n v m, ReducedV.Gran w).
      Proof.
        intros I n v m w; apply Reduced.dependees_ext; intros [m0 vs'].
        split; [| apply reduceDeps_mono;
                  [reflexivity | apply DependencyRelFibred.endsFibre_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        cbn [intermediateSubInst inst_deps inst_gran].
        inversion H as [| | n' v' m' vs u HD Hs Hu |]; subst.
        apply EdgeSplitFanout; try assumption.
        apply DependencyRelFibred.mem_endsFibre.
        split; [exact HD | split; reflexivity].
      Qed.

      Theorem dependees_lookupIntermediateOrig : forall I n v m u,
          Reduced.dependees (reduceDeps I)
            (ReducedN.Intermediate n v m, ReducedV.Orig u) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n v m u; apply Reduced.dependees_empty_iff; intros [m0 vs] H.
        apply mem_reduceDeps in H; inversion H.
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
      Module SOvv := SetOps ReducedV_OT V Reduced.VSet VSet.
      Definition decodeVS (ws : Reduced.VSet.t) : VSet.t :=
        SOvv.filterMap (fun w => match w with
                                 | ReducedV.Orig v => Some v
                                 | ReducedV.Gran _ => None
                                 end) ws.

      Lemma mem_decodeVS : forall ws (v : V.t),
          VSet.In v (decodeVS ws) <-> Reduced.VSet.In (ReducedV.Orig v) ws.
      Proof.
        intros ws v; unfold decodeVS; rewrite SOvv.mem_filterMap; split.
        - intros [[u | w] [Hw E]]; [injection E as ->; exact Hw | discriminate].
        - intro H; exists (ReducedV.Orig v); split; [exact H | reflexivity].
      Qed.

      Lemma decodeVS_embedVS : forall vs, decodeVS (embedVS vs) = vs.
      Proof.
        intro vs; apply VSet.ext; intro v.
        rewrite mem_decodeVS; unfold embedVS; rewrite SOvcv.mem_map; split.
        - intros [u [Hu E]]; injection E as ->; exact Hu.
        - intro H; exists v; auto.
      Qed.

      Definition liftReal (g : V.t -> G.t) (R' : Reduced.PackageSet.t) :
          PackageSet.t :=
        concurrentResolution g R'.

      Module SOtdv := SetOps Reduced.DependencyElt V Reduced.DependencyRel VSet.
      Definition gatherVs (D' : Reduced.DependencyRel.t) (i : ReducedN.t) :
          VSet.t :=
        SOtdv.unionMap (fun '((i', _), (_, ws)) =>
            if ReducedN_OT.eq_dec i' i then decodeVS ws else VSet.empty) D'.

      Definition tryInvDep (D' : Reduced.DependencyRel.t)
          (e : Reduced.DependencyElt.t) : option Source.DependencyElt.t :=
        match e with
        | ((ReducedN.Granular n _, ReducedV.Orig v),
           (ReducedN.Granular m _, ws)) =>
            Some ((n, v), (m, decodeVS ws))
        | (_, (ReducedN.Intermediate n v m, ws)) =>
            if Reduced.VSet.is_empty ws then Some ((n, v), (m, VSet.empty))
            else None
        | ((ReducedN.Intermediate n v m, _), _) =>
            Some ((n, v), (m, gatherVs D' (ReducedN.Intermediate n v m)))
        | _ => None
        end.

      Module SOtdd :=
        SetOps Reduced.DependencyElt Source.DependencyElt
          Reduced.DependencyRel Source.DependencyRel.
      Definition liftDeps (D' : Reduced.DependencyRel.t) :
          Source.DependencyRel.t :=
        SOtdd.filterMap (tryInvDep D') D'.

      Definition lift (g : V.t -> G.t) (r : Package.t) (I' : Reduced.Inst) :
          Inst :=
        {| inst_real := liftReal g (Reduced.inst_real I')
         ; inst_deps := liftDeps (Reduced.inst_deps I')
         ; inst_gran := g
         ; inst_root := r |}.

      Theorem liftReal_reduceReal : forall I,
          liftReal (inst_gran I) (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intros [n v].
        unfold liftReal; rewrite mem_concurrentResolution.
        split; [apply embedPkg_mem_reduceReal |].
        intro H; apply mem_reduceReal; exact (PkgEmbed _ _ _ n v H).
      Qed.

      (* Two dependencies of one package on one name share an intermediate. *)
      Lemma gatherVs_reduceDeps : forall I n v m vs,
          Source.FunctionalInName (inst_deps I) ->
          Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
          IsSplit (inst_gran I) vs ->
          gatherVs (reduceDeps I) (ReducedN.Intermediate n v m) = vs.
      Proof.
        intros I n v m vs Hfunc HD Hs; apply VSet.ext; intro w.
        unfold gatherVs; rewrite SOtdv.mem_unionMap; split.
        - intros [[[i x] [y ws]] [He Hw]]; cbn beta iota in Hw.
          destruct (ReducedN_OT.eq_dec i (ReducedN.Intermediate n v m)) as
            [-> | NE];
            [| destruct (SOtdv.empty_in _ Hw)].
          apply mem_reduceDeps in He.
          inversion He as [| | n' v' m' vs' u HD' Hs' Hu |]; subst.
          rewrite decodeVS_embedVS, mem_filterGran in Hw.
          rewrite <- (Hfunc _ _ _ _ HD' HD); tauto.
        - intro Hw.
          exists ((ReducedN.Intermediate n v m, ReducedV.Gran (inst_gran I w)),
                  (ReducedN.Granular m (inst_gran I w),
                   embedVS (filterGran (inst_gran I) w vs))).
          split; [apply mem_reduceDeps, EdgeSplitFanout; assumption |].
          cbn beta iota.
          destruct (ReducedN_OT.eq_dec _ _) as [_ | NE]; [| contradiction NE;
                                                      reflexivity].
          rewrite decodeVS_embedVS, mem_filterGran; auto.
      Qed.

      Lemma is_empty_gransOfVS : forall g vs,
          IsSplit g vs -> Reduced.VSet.is_empty (gransOfVS g vs) = false.
      Proof.
        intros g vs [u [u' [Hu _]]].
        apply Bool.not_true_iff_false; rewrite Reduced.VSet.is_empty_iff.
        intro E; apply (SOvcv.empty_in (ReducedV.Gran (g u))); rewrite <- E.
        unfold gransOfVS; apply SOvcv.mem_map; exists u; auto.
      Qed.

      Lemma is_empty_empty :
          Reduced.VSet.is_empty Reduced.VSet.empty = true.
      Proof. apply Reduced.VSet.is_empty_iff; reflexivity. Qed.

      Theorem liftDeps_reduceDeps : forall I,
          Source.FunctionalInName (inst_deps I) ->
          liftDeps (reduceDeps I) = inst_deps I.
      Proof.
        intros I Hfunc; apply Source.DependencyRel.ext;
          intros [[n v] [m vs]].
        unfold liftDeps; rewrite SOtdd.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He.
          destruct He as [n' v' m' vs' u HD Hd Hu | n' v' m' vs' HD Hs
                         | n' v' m' vs' u HD Hs Hu | n' v' m' HD];
            unfold tryInvDep in Hf; cbn beta iota in Hf.
          + rewrite decodeVS_embedVS in Hf; injection Hf as -> -> -> ->.
            exact HD.
          + rewrite is_empty_gransOfVS in Hf by exact Hs; discriminate Hf.
          + rewrite (gatherVs_reduceDeps I n' v' m' vs' Hfunc HD Hs) in Hf.
            injection Hf as -> -> -> ->; exact HD.
          + rewrite is_empty_empty in Hf.
            injection Hf as -> -> -> <-; exact HD.
        - intro HD; destruct (VSet.is_empty vs) eqn:Hemp.
          + apply VSet.is_empty_iff in Hemp; subst vs.
            exists ((ReducedN.Granular n (inst_gran I v), ReducedV.Orig v),
                    (ReducedN.Intermediate n v m, Reduced.VSet.empty)).
            split; [apply mem_reduceDeps, EdgeEmpty; exact HD |].
            unfold tryInvDep; cbn beta iota.
            rewrite is_empty_empty; reflexivity.
          + destruct (VSet.choose_nonempty _ Hemp) as [u Hu].
            destruct (isSplitb (inst_gran I) vs) eqn:Hs.
            * apply isSplitb_iff in Hs.
              exists ((ReducedN.Intermediate n v m,
                       ReducedV.Gran (inst_gran I u)),
                      (ReducedN.Granular m (inst_gran I u),
                       embedVS (filterGran (inst_gran I) u vs))).
              split; [apply mem_reduceDeps, EdgeSplitFanout; assumption |].
              unfold tryInvDep; cbn beta iota.
              rewrite (gatherVs_reduceDeps I n v m vs Hfunc HD Hs).
              reflexivity.
            * apply isSplitb_false_iff in Hs.
              exists ((ReducedN.Granular n (inst_gran I v), ReducedV.Orig v),
                      (ReducedN.Granular m (inst_gran I u), embedVS vs)).
              split; [apply mem_reduceDeps, EdgeDirect; assumption |].
              unfold tryInvDep; cbn beta iota.
              rewrite decodeVS_embedVS; reflexivity.
      Qed.

      Definition normalForm (I : Inst) : Inst := I.

      Theorem concurrent_lift_round_trip : forall I,
          Source.FunctionalInName (inst_deps I) ->
          lift (inst_gran I) (inst_root I) (reduce I) = normalForm I.
      Proof.
        intros I Hfunc; unfold lift, reduce, normalForm.
        cbn [Reduced.inst_real Reduced.inst_deps].
        rewrite liftReal_reduceReal, (liftDeps_reduceDeps I Hfunc).
        destruct I; reflexivity.
      Qed.

      Theorem concurrent_lift_resolutions : forall I S pi,
          IsResolution (normalForm I) S pi <-> IsResolution I S pi.
      Proof. intros I S pi; apply iff_refl. Qed.

      Theorem concurrent_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof. intro I; reflexivity. Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := (PackageSet.t * ParentRel.t)%type.
    Definition IsResolution (I : Inst) (Sp : Resolution) :=
      IsResolution I (fst Sp) (snd Sp).
    Definition SoundnessHyp (I : Inst) := Source.FunctionalInName (inst_deps I).
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :
        Resolution :=
      (Reduction.concurrentResolution (inst_gran I) S, Reduction.parents I S).
    Definition encode (I : Inst) (Sp : Resolution) :=
      Reduction.coreResolution I (fst Sp) (snd Sp).
    Definition soundness I S (H : SoundnessHyp I) :=
      Reduction.concurrent_soundness I S H.
    Definition completeness I Sp (_ : CompletenessHyp I) :=
      Reduction.concurrent_completeness I (fst Sp) (snd Sp).
  End AsReduction.

  Module AsLift
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := ((V.t -> G.t) * Package.t)%type.
    Definition liftInput (I : Inst) : LiftInput := (inst_gran I, inst_root I).
    Definition RoundTripHyp (I : Inst) :=
      Source.FunctionalInName (inst_deps I).
    Definition ResolutionsHyp (_ : Inst) (_ : AsReduction.Resolution) :=
      True.
    Definition lift (J : LiftInput) := L.lift (fst J) (snd J).
    Definition normalForm := L.normalForm.
    Definition lift_round_trip I (H : RoundTripHyp I) :=
      L.concurrent_lift_round_trip I H.
    Definition lift_resolutions I Sp
        (_ : ResolutionsHyp I Sp) :=
      L.concurrent_lift_resolutions I (fst Sp) (snd Sp).
    Definition lift_idempotent := L.concurrent_lift_idempotent.
  End AsLift.
End Concurrent.
