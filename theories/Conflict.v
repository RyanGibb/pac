From Stdlib Require Import Orders.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

Create HintDb cmp_conf.
Create Rewrite HintDb cmp_conf.

Module Conflict (N V : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Module ConflictElt := PairUOT Package Source.Dependee.
  Module ConflictRel := FSetUOT ConflictElt.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : Source.DependencyRel.t
    ; inst_conf : ConflictRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_core :
        Source.IsResolution
          (Source.MkInst (inst_real I) (inst_deps I) (inst_root I)) S
    ; res_conflict_avoidance :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (vs : VSet.t),
          ConflictRel.In (p, (n, vs)) (inst_conf I) ->
          ~ (exists v, VSet.In v vs /\ PackageSet.In (n, v) S) }.

  Module Reduction.
    Module VFacts := UOTCompareFacts V.
    #[local] Hint Rewrite VFacts.compare_eq_iff : cmp_conf.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_conf.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_conf.

    Module Version.
      Inductive version : Type :=
      | Orig (v : V.t)
      | Bot.
      Definition t := version.

      Definition rank (x : t) : nat :=
        match x with Orig _ => 0 | Bot => 1 end.

      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq => match x, y with
                | Orig v1, Orig v2 => V.compare v1 v2
                | _, _ => Eq
                end
        | c => c
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_conf. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_conf. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_conf. Qed.
    End Version.

    Module VersionOT := UOTFromCompare Version.
    Module Reduced := Core N VersionOT.
    Module NSet := Source.NSet.

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
        (fst p, Version.Orig (snd p)).

    Module SOpt := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition embedSet (S : PackageSet.t) : Reduced.PackageSet.t :=
        SOpt.map embedPkg S.

    Module SOvt := SetOps V VersionOT VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
        SOvt.map Version.Orig vs.

    Module SOpn := SetOps Package N PackageSet NSet.
    Module SOdn := SetOps Source.DependencyElt N Source.DependencyRel NSet.
    Module SOcn := SetOps ConflictElt N ConflictRel NSet.
    Definition instNames (I : Inst) : NSet.t :=
      NSet.union (SOpn.map fst (inst_real I))
        (NSet.union (SOdn.map (fun '(_, (n, _)) => n) (inst_deps I))
           (SOcn.map (fun '(_, (n, _)) => n) (inst_conf I))).

    Module SOnt := SetOps N Reduced.Package NSet Reduced.PackageSet.
    Definition absentPkgs (ns : NSet.t) : Reduced.PackageSet.t :=
      SOnt.map (fun n => (n, Version.Bot)) ns.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (inst_real I))
        (absentPkgs (instNames I)).

    Lemma mem_instNames : forall I (n : N.t),
        NSet.In n (instNames I) <->
        (exists u, PackageSet.In (n, u) (inst_real I)) \/
        (exists p vs, Source.DependencyRel.In (p, (n, vs)) (inst_deps I)) \/
        (exists p vs, ConflictRel.In (p, (n, vs)) (inst_conf I)).
    Proof.
      intros I n; unfold instNames.
      rewrite !NSet.union_spec, SOpn.mem_map, SOdn.mem_map, SOcn.mem_map.
      split.
      - intros [[[m v] [HR Hm]] | [[[p [m vs]] [HD Hm]] | [[p [m vs]] [HG Hm]]]];
          simpl in Hm; subst.
        + left; exists v; exact HR.
        + right; left; exists p, vs; exact HD.
        + right; right; exists p, vs; exact HG.
      - intros [[v HR] | [[p [vs HD]] | [p [vs HG]]]].
        + left; exists (n, v); split; [exact HR | reflexivity].
        + right; left; exists (p, (n, vs)); split; [exact HD | reflexivity].
        + right; right; exists (p, (n, vs)); split; [exact HG | reflexivity].
    Qed.

    Lemma mem_absentPkgs : forall ns (p : Reduced.Package.t),
        Reduced.PackageSet.In p (absentPkgs ns) <->
        exists n, NSet.In n ns /\ p = (n, Version.Bot).
    Proof. intros ns p; unfold absentPkgs; apply SOnt.mem_map. Qed.

    Lemma mem_reduceReal :
      forall I (q : Reduced.Package.t),
        Reduced.PackageSet.In q (reduceReal I) <->
        (exists p, PackageSet.In p (inst_real I) /\ q = embedPkg p) \/
        (exists n, NSet.In n (instNames I) /\ q = (n, Version.Bot)).
    Proof.
      intros; unfold reduceReal, embedSet.
      rewrite Reduced.PackageSet.union_spec, SOpt.mem_map, mem_absentPkgs;
        reflexivity.
    Qed.

    Module SOdtd :=
      SetOps Source.DependencyElt Reduced.DependencyElt Source.DependencyRel
      Reduced.DependencyRel.
    Definition origEdges (D : Source.DependencyRel.t) :
        Reduced.DependencyRel.t :=
      SOdtd.map (fun '(p, (n, vs)) => (embedPkg p, (n, embedVS vs))) D.

    Definition complementVS (R : PackageSet.t) (n : N.t) (vs : VSet.t) :
        Reduced.VSet.t :=
      Reduced.VSet.add Version.Bot
        (embedVS (VSet.diff (Source.versions R n) vs)).

    Module SOctd :=
      SetOps ConflictElt Reduced.DependencyElt ConflictRel
      Reduced.DependencyRel.
    Definition conflictEdges (R : PackageSet.t) (G : ConflictRel.t) :
        Reduced.DependencyRel.t :=
      SOctd.map (fun '(p, (n, vs)) => (embedPkg p, (n, complementVS R n vs))) G.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union (origEdges (inst_deps I))
        (conflictEdges (inst_real I) (inst_conf I)).

    Lemma mem_complementVS : forall R n vs (v : Version.t),
        Reduced.VSet.In v (complementVS R n vs) <->
        v = Version.Bot \/
        exists u, PackageSet.In (n, u) R /\ ~ VSet.In u vs /\ v =
          Version.Orig u.
    Proof.
      intros R n vs v; unfold complementVS.
      rewrite SOvt.add_in; unfold embedVS; rewrite SOvt.mem_map.
      split.
      - intros [-> | [u [Hu ->]]]; [left; reflexivity | right].
        apply VSet.diff_spec in Hu; destruct Hu as [Hu Hnv].
        apply Source.mem_versions in Hu.
        exists u; auto.
      - intros [-> | [u [HR [Hnv ->]]]]; [left; reflexivity | right].
        exists u; split; [| reflexivity].
        apply VSet.diff_spec; split; [apply Source.mem_versions; exact HR | exact Hnv].
    Qed.

    Lemma mem_origEdges :
        forall (D : Source.DependencyRel.t) (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (origEdges D) <->
        exists p n vs, Source.DependencyRel.In (p, (n, vs)) D /\
          y = (embedPkg p, (n, embedVS vs)).
    Proof.
      intros D y; unfold origEdges; rewrite SOdtd.mem_map.
      split.
      - intros [[q [n vs]] [HD Hy]]; cbn beta iota in Hy.
        exists q, n, vs; split; [exact HD | exact Hy].
      - intros [p [n [vs [HD ->]]]].
        exists (p, (n, vs)); split; [exact HD | reflexivity].
    Qed.

    Lemma mem_conflictEdges :
        forall R (G : ConflictRel.t) (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (conflictEdges R G) <->
        exists p n vs, ConflictRel.In (p, (n, vs)) G /\
          y = (embedPkg p, (n, complementVS R n vs)).
    Proof.
      intros R G y; unfold conflictEdges; rewrite SOctd.mem_map.
      split.
      - intros [[q [n vs]] [HG Hy]]; cbn beta iota in Hy.
        exists q, n, vs; split; [exact HG | exact Hy].
      - intros [p [n [vs [HG ->]]]].
        exists (p, (n, vs)); split; [exact HG | reflexivity].
    Qed.

    Lemma mem_reduceDeps : forall I (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (reduceDeps I) <->
        (exists p n vs, Source.DependencyRel.In (p, (n, vs)) (inst_deps I) /\
           y = (embedPkg p, (n, embedVS vs))) \/
        (exists p n vs, ConflictRel.In (p, (n, vs)) (inst_conf I) /\
           y = (embedPkg p, (n, complementVS (inst_real I) n vs))).
    Proof.
      intros I y; unfold reduceDeps.
      rewrite Reduced.DependencyRel.union_spec, mem_origEdges,
        mem_conflictEdges.
      tauto.
    Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedPkg (inst_root I)).

    Definition tryInvPkg (p : Reduced.Package.t) : option Package.t :=
      match p with
      | (n, Version.Orig v) => Some (n, v)
      | (_, Version.Bot) => None
      end.

    Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma tryInvPkg_some : forall (p' : Reduced.Package.t) (p : Package.t),
        tryInvPkg p' = Some p -> embedPkg p = p'.
    Proof.
      intros [n [v | ]] p H; simpl in H; try discriminate.
      injection H as <-; reflexivity.
    Qed.

    Module SOtp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
    Lemma embedPkg_injective :
      forall p q : Package.t, embedPkg p = embedPkg q -> p = q.
    Proof. exact (SOtp.emb_injective tryInvPkg embedPkg tryInvPkg_embed). Qed.

    Definition conflictResolution (S : Reduced.PackageSet.t) : PackageSet.t :=
      SOtp.filterMap tryInvPkg S.

    Lemma mem_conflictResolution :
        forall (S : Reduced.PackageSet.t) (p : Package.t),
        PackageSet.In p (conflictResolution S) <->
          Reduced.PackageSet.In (embedPkg p) S.
    Proof.
      unfold conflictResolution.
      exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Lemma embedPkg_mem_real : forall (p : Package.t) I,
        Reduced.PackageSet.In (embedPkg p) (reduceReal I) ->
          PackageSet.In p (inst_real I).
    Proof.
      intros p I H; apply mem_reduceReal in H.
      destruct H as [[q [HqR Hq]] | [n [_ Hq]]].
      - apply embedPkg_injective in Hq; subst q; exact HqR.
      - destruct p; unfold embedPkg in Hq; simpl in Hq; congruence.
    Qed.

    Theorem conflict_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (conflictResolution S).
    Proof.
      intros I S [Hsub Hroot Hdep Huniq].
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      constructor.
      - constructor; cbn [Source.inst_real Source.inst_deps Source.inst_root].
        + intros p Hp; apply mem_conflictResolution in Hp.
          exact (embedPkg_mem_real p I (Hsub _ Hp)).
        + apply mem_conflictResolution; exact Hroot.
        + intros p Hp m vs HD; apply mem_conflictResolution in Hp.
          assert (Hd : Reduced.DependencyRel.In (embedPkg p, (m, embedVS vs))
                         (reduceDeps I))
            by (apply mem_reduceDeps; left; exists p, m, vs;
                split; [exact HD | reflexivity]).
          destruct (Hdep _ Hp _ _ Hd) as [v' [Hv' Hv'S]].
          unfold embedVS in Hv'; apply SOvt.mem_map in Hv';
            destruct Hv' as [v [Hv ->]].
          exists v; split;
            [exact Hv | apply mem_conflictResolution; exact Hv'S].
        + intros n v v' Hv Hv'; apply mem_conflictResolution in Hv, Hv'.
          assert (E : Version.Orig v = Version.Orig v')
            by (apply (Huniq n); assumption).
          injection E as E; exact E.
      - intros p Hp n vs Hg [u [Hu HuS]].
        apply mem_conflictResolution in Hp, HuS.
        assert (Hd :
          Reduced.DependencyRel.In
            (embedPkg p, (n, complementVS (inst_real I) n vs))
            (reduceDeps I))
          by (apply mem_reduceDeps; right; exists p, n, vs;
              split; [exact Hg | reflexivity]).
        destruct (Hdep _ Hp _ _ Hd) as [w [Hw HwS]].
        assert (E : w = Version.Orig u) by (apply (Huniq n); assumption).
        subst w; apply mem_complementVS in Hw.
        destruct Hw as [Hw | [u' [_ [Hnv E]]]]; [discriminate Hw |].
        injection E as <-; exact (Hnv Hu).
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t) :
        Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet S)
        (absentPkgs (Source.absentIn S (instNames I))).

    Lemma mem_coreResolution :
      forall I S (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution I S) <->
        (exists p, PackageSet.In p S /\ q = embedPkg p) \/
        (exists n, NSet.In n (instNames I) /\
           (forall u, ~ PackageSet.In (n, u) S) /\ q = (n, Version.Bot)).
    Proof.
      intros I S q; unfold coreResolution, embedSet.
      rewrite Reduced.PackageSet.union_spec, SOpt.mem_map, mem_absentPkgs.
      split.
      - intros [H | [n [Hn ->]]]; [left; exact H | right].
        apply Source.mem_absentIn in Hn; destruct Hn as [Hn Hnone].
        exists n; auto.
      - intros [H | [n [Hn [Hnone ->]]]]; [left; exact H | right].
        exists n; split; [| reflexivity].
        apply Source.mem_absentIn; auto.
    Qed.

    Lemma embed_mem_coreResolution_inv :
      forall I S (p : Package.t),
        Reduced.PackageSet.In (embedPkg p) (coreResolution I S) ->
          PackageSet.In p S.
    Proof.
      intros I S p H; apply mem_coreResolution in H.
      destruct H as [[q [HqS Hq]] | [n [_ [_ Hq]]]].
      - apply embedPkg_injective in Hq; subst q; exact HqS.
      - destruct p; unfold embedPkg in Hq; simpl in Hq; congruence.
    Qed.

    Theorem conflict_completeness :
      forall I (S : PackageSet.t),
        IsResolution I S ->
        Reduced.IsResolution (reduce I) (coreResolution I S).
    Proof.
      intros I S [[Hsub Hroot Hdep Huniq] Havoid].
      cbn [Source.inst_real Source.inst_deps Source.inst_root] in *.
      unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p' Hp'; apply mem_coreResolution in Hp'; apply mem_reduceReal.
        destruct Hp' as [[p [HpS ->]] | [n [Hn [_ ->]]]].
        + left; exists p; split; [apply Hsub; exact HpS | reflexivity].
        + right; exists n; auto.
      - apply mem_coreResolution; left; exists (inst_root I); auto.
      - intros q Hq m vs' Hd; apply mem_reduceDeps in Hd.
        destruct Hd as [[p [m0 [vs [HD Hy]]]] | [p [n [vs [HG Hy]]]]];
          injection Hy as -> -> ->.
        + assert (HpS : PackageSet.In p S)
            by (apply (embed_mem_coreResolution_inv I S p); exact Hq).
          destruct (Hdep p HpS m0 vs HD) as [v [Hv HvS]].
          exists (Version.Orig v); split.
          * unfold embedVS; apply SOvt.mem_map; exists v; auto.
          * apply mem_coreResolution; left; exists (m0, v); auto.
        + assert (HpS : PackageSet.In p S)
            by (apply (embed_mem_coreResolution_inv I S p); exact Hq).
          destruct (Source.hasNameb S n) eqn:E.
          * apply Source.hasNameb_true in E; destruct E as [u Hu].
            exists (Version.Orig u); split.
            -- apply mem_complementVS; right; exists u.
               split; [apply Hsub; exact Hu | split; [| reflexivity]].
               intro Huv; apply (Havoid p HpS n vs HG); exists u; auto.
            -- apply mem_coreResolution; left; exists (n, u); auto.
          * rewrite <- Bool.not_true_iff_false, Source.hasNameb_true in E.
            exists Version.Bot;
              split; [apply mem_complementVS; left; reflexivity |].
            apply mem_coreResolution; right; exists n.
            split; [| split; [| reflexivity]].
            -- apply mem_instNames; right; right; exists p, vs; exact HG.
            -- intros v Hv; apply E; exists v; exact Hv.
      - intros n' v' v'' Hv' Hv''.
        apply mem_coreResolution in Hv', Hv''.
        destruct Hv' as [[[n v] [HpS Hp]] | [m [_ [Hnone Hp]]]];
          destruct Hv'' as [[[n'' v'''] [Hp'S Hp']] | [m' [_ [Hnone' Hp']]]];
          unfold embedPkg in *; cbn [fst snd] in *.
        + injection Hp as -> ->; injection Hp' as -> ->.
          f_equal; exact (Huniq _ _ _ HpS Hp'S).
        + injection Hp as -> ->; injection Hp' as -> ->.
          exfalso; exact (Hnone' _ HpS).
        + injection Hp as -> ->; injection Hp' as -> ->.
          exfalso; exact (Hnone _ Hp'S).
        + congruence.
    Qed.

    Theorem conflict_retraction : forall I S,
        conflictResolution (coreResolution I S) = S.
    Proof.
      intros I S; apply PackageSet.ext; intro p.
      rewrite mem_conflictResolution.
      split; [exact (embed_mem_coreResolution_inv I S p) |].
      intro H; apply mem_coreResolution; left; exists p; split;
        [exact H | reflexivity].
    Qed.

    Module Locality.
      Module PackageSetFibred := FibredRel N V Package PackageSet.
      Module DependencyRelFibred :=
        FibredRel Package Source.Dependee Source.DependencyElt
        Source.DependencyRel.
      Module ConflictRelFibred :=
        FibredLabelledRel Package N VSet.AsUOT ConflictElt ConflictRel.

      Definition conflictNames (G : ConflictRel.t) : NSet.t :=
        SOcn.map (fun '(_, (n, _)) => n) G.

      Lemma mem_conflictNames : forall G n,
          NSet.In n (conflictNames G) <->
          exists p vs, ConflictRel.In (p, (n, vs)) G.
      Proof.
        intros G n; unfold conflictNames; rewrite SOcn.mem_map; split.
        - intros [[p [m vs]] [HG Hm]]; cbn beta iota in Hm; subst m.
          exists p, vs; exact HG.
        - intros [p [vs HG]]; exists (p, (n, vs)); split;
            [exact HG | reflexivity].
      Qed.

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := Source.DependencyRel.empty
         ; inst_conf := ConflictRel.empty
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real :=
             Source.namePreimage (inst_real I)
               (conflictNames (ConflictRelFibred.tailFibre (inst_conf I) p))
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_conf := ConflictRelFibred.tailFibre (inst_conf I) p
         ; inst_root := inst_root I |}.

      Lemma reachable_instNames : forall I (n : N.t),
          (exists p vs,
            Reduced.DependencyRel.In (p, (n, vs)) (reduceDeps I)) ->
          NSet.In n (instNames I).
      Proof.
        intros I n [p [vs' Hd]]; apply mem_reduceDeps in Hd.
        apply mem_instNames.
        destruct Hd as [[q [m [vs [HD Hy]]]] | [q [m [vs [HG Hy]]]]];
          injection Hy as _ <- _.
        - right; left; exists q, vs; exact HD.
        - right; right; exists q, vs; exact HG.
      Qed.

      Lemma versions_reduceReal_bot : forall I (n : N.t),
          Reduced.VSet.add Version.Bot (Reduced.versions (reduceReal I) n) =
          Reduced.VSet.add Version.Bot
            (embedVS (Source.versions (inst_real I) n)).
      Proof.
        intros I n; apply Reduced.VSet.ext; intro w.
        rewrite !SOvt.add_in, Reduced.mem_versions, mem_reduceReal.
        unfold embedVS; rewrite SOvt.mem_map.
        split.
        - intros [-> | [[[m u] [HR Hq]] | [m [_ Hq]]]];
            [left; reflexivity | |].
          + unfold embedPkg in Hq; cbn [fst snd] in Hq.
            injection Hq as -> ->.
            right; exists u; split; [apply Source.mem_versions; exact HR |].
            reflexivity.
          + injection Hq as -> ->; left; reflexivity.
        - intros [-> | [v [Hv ->]]]; [left; reflexivity |].
          right; left; exists (n, v); split; [| reflexivity].
          apply Source.mem_versions; exact Hv.
      Qed.

      Theorem versions_lookupOrig :
        forall I (m : N.t) (u : V.t) (n : N.t),
          PackageSet.In (m, u) (inst_real I) ->
          (exists p vs,
            Reduced.DependencyRel.In (p, (n, vs)) (reduceDeps I)) \/
          n = m ->
          Reduced.versions (reduceReal I) n =
          Reduced.VSet.add Version.Bot
            (Reduced.versions (reduceReal (nameSubInst I n)) n).
      Proof.
        intros I m u n Hr Hreach.
        rewrite versions_reduceReal_bot; cbn [nameSubInst inst_real].
        assert (Hn : NSet.In n (instNames I)).
        { destruct Hreach as [Hreach | ->];
            [exact (reachable_instNames I n Hreach) |].
          apply mem_instNames; left; exists u; exact Hr. }
        apply Reduced.VSet.ext; intro w.
        rewrite Reduced.mem_versions, mem_reduceReal, SOvt.add_in.
        unfold embedVS; rewrite SOvt.mem_map.
        split.
        - intros [[[m' u'] [HR Hq]] | [m' [_ Hq]]].
          + unfold embedPkg in Hq; cbn [fst snd] in Hq.
            injection Hq as -> ->.
            right; exists u'; split; [| reflexivity].
            apply Source.mem_versions, PackageSetFibred.mem_tailFibre; auto.
          + injection Hq as -> ->; left; reflexivity.
        - intros [-> | [v [Hv ->]]].
          + right; exists n; auto.
          + apply Source.mem_versions, PackageSetFibred.mem_tailFibre in Hv.
            destruct Hv as [Hv _].
            left; exists (n, v); split; [exact Hv | reflexivity].
      Qed.

      Theorem dependees_lookupOrig : forall I (n : N.t) (v : V.t),
          Reduced.dependees (reduceDeps I) (embedPkg (n, v)) =
          Reduced.dependees (reduceDeps (pkgSubInst I (n, v)))
            (embedPkg (n, v)).
      Proof.
        intros I n v; apply Reduced.dependees_ext; intros [m vs'].
        assert (Hc : forall n' vs,
                  ConflictRel.In ((n, v), (n', vs)) (inst_conf I) ->
                  complementVS (Source.namePreimage (inst_real I)
                    (conflictNames
                      (ConflictRelFibred.tailFibre (inst_conf I) (n, v))))
                    n' vs =
                  complementVS (inst_real I) n' vs).
        { intros n' vs HG; unfold complementVS.
          rewrite Source.versions_namePreimage; [reflexivity |].
          apply mem_conflictNames; exists (n, v), vs.
          apply ConflictRelFibred.mem_tailFibre; auto. }
        rewrite !mem_reduceDeps; cbn [pkgSubInst inst_real inst_deps inst_conf].
        split; intros [[q [n' [vs [HD Hy]]]] | [q [n' [vs [HG Hy]]]]];
          destruct q as [m' u]; unfold embedPkg in Hy; simpl in Hy;
          injection Hy as <- <- -> ->; [left | right | left | right];
          exists (n, v), n', vs.
        - split; [apply DependencyRelFibred.mem_tailFibre; auto | reflexivity].
        - split; [apply ConflictRelFibred.mem_tailFibre; auto |].
          rewrite Hc; [reflexivity | exact HG].
        - apply DependencyRelFibred.mem_tailFibre in HD;
            destruct HD as [HD _]; auto.
        - apply ConflictRelFibred.mem_tailFibre in HG; destruct HG as [HG _].
          rewrite Hc by exact HG; auto.
      Qed.

      Theorem dependees_lookupAbsent : forall I (n : N.t),
          Reduced.dependees (reduceDeps I) (n, Version.Bot) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n; apply Reduced.dependees_empty_iff; intros [m vs'] H.
        apply mem_reduceDeps in H.
        destruct H as [[q [n' [vs [_ Hy]]]] | [q [n' [vs [_ Hy]]]]];
          destruct q; unfold embedPkg in Hy; simpl in Hy; congruence.
      Qed.
    End Locality.

    Module Lifting.
      Module SOvv := SetOps VersionOT V Reduced.VSet VSet.
      Definition decodeVS (ws : Reduced.VSet.t) : VSet.t :=
        SOvv.filterMap (fun w => match w with
                                 | Version.Orig v => Some v
                                 | Version.Bot => None
                                 end) ws.

      Lemma mem_decodeVS : forall ws (v : V.t),
          VSet.In v (decodeVS ws) <-> Reduced.VSet.In (Version.Orig v) ws.
      Proof.
        intros ws v; unfold decodeVS; rewrite SOvv.mem_filterMap; split.
        - intros [[u | ] [Hw E]]; [injection E as ->; exact Hw | discriminate].
        - intro H; exists (Version.Orig v); split; [exact H | reflexivity].
      Qed.

      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        conflictResolution R'.

      Definition tryInvDep (e : Reduced.DependencyElt.t) :
          option Source.DependencyElt.t :=
        match e with
        | ((n, Version.Orig v), (m, ws)) =>
            if Reduced.VSet.mem Version.Bot ws then None
            else Some ((n, v), (m, decodeVS ws))
        | _ => None
        end.

      Definition tryInvConf (R : PackageSet.t) (e : Reduced.DependencyElt.t) :
          option ConflictElt.t :=
        match e with
        | ((n, Version.Orig v), (m, ws)) =>
            if Reduced.VSet.mem Version.Bot ws
            then Some ((n, v), (m, VSet.diff (Source.versions R m)
                                     (decodeVS ws)))
            else None
        | _ => None
        end.

      Module SOtdd :=
        SetOps Reduced.DependencyElt Source.DependencyElt
          Reduced.DependencyRel Source.DependencyRel.
      Definition liftDeps (D' : Reduced.DependencyRel.t) :
          Source.DependencyRel.t :=
        SOtdd.filterMap tryInvDep D'.

      Module SOtdc :=
        SetOps Reduced.DependencyElt ConflictElt Reduced.DependencyRel
          ConflictRel.
      Definition liftConf (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) : ConflictRel.t :=
        SOtdc.filterMap (tryInvConf (liftReal R')) D'.

      Definition lift (I' : Reduced.Inst) : option Inst :=
        match tryInvPkg (Reduced.inst_root I') with
        | Some r =>
            Some {| inst_real := liftReal (Reduced.inst_real I')
                  ; inst_deps := liftDeps (Reduced.inst_deps I')
                  ; inst_conf :=
                      liftConf (Reduced.inst_real I') (Reduced.inst_deps I')
                  ; inst_root := r |}
        | None => None
        end.

      Module SOcc := SetOps ConflictElt ConflictElt ConflictRel ConflictRel.
      Definition restrictReal (R : PackageSet.t) (G : ConflictRel.t) :
          ConflictRel.t :=
        SOcc.map (fun '(p, (n, vs)) =>
            (p, (n, VSet.inter vs (Source.versions R n)))) G.

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps := inst_deps I
         ; inst_conf := restrictReal (inst_real I) (inst_conf I)
         ; inst_root := inst_root I |}.

      Lemma decodeVS_embedVS : forall vs, decodeVS (embedVS vs) = vs.
      Proof.
        intro vs; apply VSet.ext; intro v.
        rewrite mem_decodeVS; unfold embedVS; rewrite SOvt.mem_map; split.
        - intros [u [Hu E]]; injection E as ->; exact Hu.
        - intro H; exists v; auto.
      Qed.

      Lemma decodeVS_complementVS : forall R n vs,
          decodeVS (complementVS R n vs) =
          VSet.diff (Source.versions R n) vs.
      Proof.
        intros R n vs; apply VSet.ext; intro v.
        rewrite mem_decodeVS, mem_complementVS, VSet.diff_spec,
          Source.mem_versions.
        split.
        - intros [E | [u [HR [Hu E]]]]; [discriminate E |].
          injection E as ->; auto.
        - intros [HR Hv]; right; exists v; auto.
      Qed.

      Lemma bot_embedVS : forall vs,
          Reduced.VSet.mem Version.Bot (embedVS vs) = false.
      Proof.
        intro vs; apply Bool.not_true_iff_false.
        rewrite Reduced.VSet.mem_spec; unfold embedVS; rewrite SOvt.mem_map.
        intros [v [_ E]]; discriminate E.
      Qed.

      Lemma bot_complementVS : forall R n vs,
          Reduced.VSet.mem Version.Bot (complementVS R n vs) = true.
      Proof.
        intros R n vs; apply Reduced.VSet.mem_spec, mem_complementVS; left;
          reflexivity.
      Qed.

      Lemma tryInvDep_origEdge : forall p n vs,
          tryInvDep (embedPkg p, (n, embedVS vs)) = Some (p, (n, vs)).
      Proof.
        intros [m u] n vs; unfold tryInvDep, embedPkg; cbn [fst snd].
        rewrite bot_embedVS, decodeVS_embedVS; reflexivity.
      Qed.

      Lemma tryInvDep_conflictEdge : forall R p n vs,
          tryInvDep (embedPkg p, (n, complementVS R n vs)) = None.
      Proof.
        intros R [m u] n vs; unfold tryInvDep, embedPkg; cbn [fst snd].
        rewrite bot_complementVS; reflexivity.
      Qed.

      Lemma tryInvConf_origEdge : forall R0 p n vs,
          tryInvConf R0 (embedPkg p, (n, embedVS vs)) = None.
      Proof.
        intros R0 [m u] n vs; unfold tryInvConf, embedPkg; cbn [fst snd].
        rewrite bot_embedVS; reflexivity.
      Qed.

      Lemma tryInvConf_conflictEdge : forall R p n vs,
          tryInvConf R (embedPkg p, (n, complementVS R n vs)) =
          Some (p, (n, VSet.inter vs (Source.versions R n))).
      Proof.
        intros R [m u] n vs; unfold tryInvConf, embedPkg; cbn [fst snd].
        rewrite bot_complementVS, decodeVS_complementVS; do 3 f_equal.
        apply VSet.ext; intro v.
        rewrite VSet.diff_spec, VSet.diff_spec, VSet.inter_spec.
        destruct (VSet.mem v vs) eqn:E;
          [apply VSet.mem_spec in E
          | apply Bool.not_true_iff_false in E; rewrite VSet.mem_spec in E];
          tauto.
      Qed.

      Theorem liftReal_reduceReal : forall I,
          liftReal (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intro p.
        unfold liftReal; rewrite mem_conflictResolution.
        split; [apply embedPkg_mem_real |].
        intro H; apply mem_reduceReal; left; exists p; auto.
      Qed.

      Theorem liftDeps_reduceDeps : forall I,
          liftDeps (reduceDeps I) = inst_deps I.
      Proof.
        intro I; apply Source.DependencyRel.ext; intros [p [n vs]].
        unfold liftDeps; rewrite SOtdd.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He.
          destruct He as [[q [m [us [HD ->]]]] | [q [m [us [HG ->]]]]].
          + rewrite tryInvDep_origEdge in Hf; injection Hf as -> -> ->.
            exact HD.
          + rewrite tryInvDep_conflictEdge in Hf; discriminate Hf.
        - intro HD; exists (embedPkg p, (n, embedVS vs)); split;
            [| apply tryInvDep_origEdge].
          apply mem_reduceDeps; left; exists p, n, vs; auto.
      Qed.

      Theorem liftConf_reduceDeps : forall I,
          liftConf (reduceReal I) (reduceDeps I) =
          restrictReal (inst_real I) (inst_conf I).
      Proof.
        intro I; unfold liftConf; rewrite liftReal_reduceReal.
        apply ConflictRel.ext; intros [p [n vs]].
        rewrite SOtdc.mem_filterMap; unfold restrictReal; rewrite SOcc.mem_map.
        split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He.
          destruct He as [[q [m [us [HD ->]]]] | [q [m [us [HG ->]]]]].
          + rewrite tryInvConf_origEdge in Hf; discriminate Hf.
          + rewrite tryInvConf_conflictEdge in Hf; injection Hf as <- <- <-.
            exists (q, (m, us)); auto.
        - intros [[q [m us]] [HG E]]; cbn beta iota in E.
          injection E as -> -> ->.
          exists (embedPkg q, (m, complementVS (inst_real I) m us)); split;
            [| apply tryInvConf_conflictEdge].
          apply mem_reduceDeps; right; exists q, m, us; auto.
      Qed.

      Theorem conflict_lift_reduce : forall I,
          lift (reduce I) = Some (normalForm I).
      Proof.
        intro I; unfold lift, reduce, normalForm.
        cbn [Reduced.inst_root Reduced.inst_real Reduced.inst_deps].
        rewrite tryInvPkg_embed, liftReal_reduceReal, liftDeps_reduceDeps,
          liftConf_reduceDeps.
        reflexivity.
      Qed.

      Theorem conflict_lift_reduce_resolution_iff : forall I S,
          IsResolution (normalForm I) S <-> IsResolution I S.
      Proof.
        intros I S.
        split; intros [Hcore Havoid]; constructor;
          cbn [normalForm inst_real inst_deps inst_conf inst_root] in *;
          try exact Hcore.
        - intros p Hp n vs HG [v [Hv HvS]].
          apply (Havoid p Hp n
                   (VSet.inter vs (Source.versions (inst_real I) n))).
          + unfold restrictReal; apply SOcc.mem_map.
            exists (p, (n, vs)); auto.
          + exists v; split; [| exact HvS].
            apply VSet.inter_spec; split; [exact Hv |].
            apply Source.mem_versions.
            exact (Source.res_subset _ _ Hcore _ HvS).
        - intros p Hp n vs' HG [v [Hv HvS]].
          unfold restrictReal in HG; apply SOcc.mem_map in HG.
          destruct HG as [[q [m vs]] [HG E]]; cbn beta iota in E.
          injection E as <- <- ->.
          apply VSet.inter_spec in Hv; destruct Hv as [Hv _].
          exact (Havoid p Hp n vs HG (ex_intro _ v (conj Hv HvS))).
      Qed.

      Lemma complementVS_inter : forall R n vs,
          complementVS R n (VSet.inter vs (Source.versions R n)) =
          complementVS R n vs.
      Proof.
        intros R n vs; unfold complementVS; do 2 f_equal.
        apply VSet.ext; intro v.
        rewrite !VSet.diff_spec, VSet.inter_spec; tauto.
      Qed.

      Theorem conflict_reduce_lift_reduce : forall I,
          reduceReal (normalForm I) = reduceReal I /\
          reduceDeps (normalForm I) = reduceDeps I.
      Proof.
        intro I; split.
        - assert (Hn : forall n, NSet.In n (instNames (normalForm I))
                                 <-> NSet.In n (instNames I)).
          { intro n; rewrite !mem_instNames;
              cbn [normalForm inst_real inst_deps inst_conf].
            unfold restrictReal.
            split; (intros [H | [H | (p & vs & H)]];
                    [left; exact H | right; left; exact H | right; right]).
            - apply SOcc.mem_map in H.
              destruct H as [[q [m us]] [HG E]]; cbn beta iota in E.
              injection E as E1 E2 E3; subst; eauto.
            - exists p, (VSet.inter vs (Source.versions (inst_real I) n)).
              apply SOcc.mem_map; exists (p, (n, vs)); auto. }
          apply Reduced.PackageSet.ext; intro q; rewrite !mem_reduceReal.
          cbn [normalForm inst_real].
          split; (intros [H | (n & H & E)];
                  [left; exact H | right; exists n; split; [| exact E]]);
            apply Hn; exact H.
        - apply Reduced.DependencyRel.ext; intro y; rewrite !mem_reduceDeps.
          cbn [normalForm inst_real inst_deps inst_conf].
          split; (intros [H | (p & n & vs & HG & ->)]; [left; exact H | right]).
          + unfold restrictReal in HG; apply SOcc.mem_map in HG.
            destruct HG as [[q [m us]] [HG E]]; cbn beta iota in E.
            injection E as E1 E2 E3; subst.
            do 3 eexists; split; [exact HG |].
            rewrite complementVS_inter; reflexivity.
          + exists p, n, (VSet.inter vs (Source.versions (inst_real I) n)).
            rewrite complementVS_inter; split; [| reflexivity].
            unfold restrictReal; apply SOcc.mem_map.
            exists (p, (n, vs)); auto.
      Qed.

      Theorem conflict_lift_reduce_idem : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intros [R D G r]; unfold normalForm;
          cbn [inst_real inst_deps inst_conf inst_root]; f_equal.
        apply ConflictRel.ext; intros [p [n vs]]; unfold restrictReal.
        rewrite !SOcc.mem_map; split.
        - intros [[q [m us]] [HG E]]; cbn beta iota in E.
          injection E as -> -> ->.
          apply SOcc.mem_map in HG.
          destruct HG as [[q' [m' us']] [HG E]]; cbn beta iota in E.
          injection E as -> -> ->.
          exists (q', (m', us')); split; [exact HG | cbn beta iota].
          do 2 f_equal; apply VSet.ext; intro v.
          rewrite !VSet.inter_spec; tauto.
        - intros [[q [m us]] [HG E]]; cbn beta iota in E.
          injection E as -> -> ->.
          exists (q, (m, VSet.inter us (Source.versions R m))); split.
          + apply SOcc.mem_map; exists (q, (m, us)); auto.
          + cbn beta iota; do 2 f_equal; apply VSet.ext; intro v.
            rewrite !VSet.inter_spec; tauto.
      Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := PackageSet.t.
    Definition IsResolution := IsResolution.
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition RetractionHyp (_ : Inst) (_ : Resolution) := True.
    Definition ResolutionEq := @eq Resolution.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) := Reduction.conflictResolution.
    Definition encode := Reduction.coreResolution.
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.conflict_soundness I S.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.conflict_completeness I S.
    Definition retraction I S (_ : IsResolution I S) (_ : RetractionHyp I S) :=
      Reduction.conflict_retraction I S.
  End AsReduction.

  Module AsLift
      <: Signatures.Lift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := unit.
    Definition liftInput (_ : Inst) := tt.
    Definition LiftReduceHyp (_ : Inst) := True.
    Definition ResolutionIffHyp (_ : Inst) (_ : PackageSet.t) := True.
    Definition lift (_ : LiftInput) := L.lift.
    Definition normalForm := L.normalForm.
    Definition lift_reduce I (_ : LiftReduceHyp I) :=
      L.conflict_lift_reduce I.
    Definition lift_reduce_resolution_iff I S (_ : ResolutionIffHyp I S) :=
      L.conflict_lift_reduce_resolution_iff I S.
    Definition lift_reduce_idem := L.conflict_lift_reduce_idem.
  End AsLift.
End Conflict.
