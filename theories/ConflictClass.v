From Stdlib Require Import Orders.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

Create HintDb cmp_cls.
Create Rewrite HintDb cmp_cls.

Module ConflictClass (N V : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Module ConflictClassElt := PairUOT Package N.
  Module ConflictClassRel := FSetUOT ConflictClassElt.

  Definition ClassExclusion (Om : ConflictClassRel.t)
      (S : PackageSet.t) : Prop :=
    forall (k : N.t) (p q : Package.t), PackageSet.In p S ->
      PackageSet.In q S ->
      ConflictClassRel.In (p, k) Om -> ConflictClassRel.In (q, k) Om -> p = q.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : Source.DependencyRel.t
    ; inst_cls : ConflictClassRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_core :
        Source.IsResolution
          (Source.MkInst (inst_real I) (inst_deps I) (inst_root I)) S
    ; res_class_exclusion : ClassExclusion (inst_cls I) S }.

  Module Reduction.
    Module NFacts := UOTCompareFacts N.
    Module VFacts := UOTCompareFacts V.
    #[local] Hint Rewrite NFacts.compare_eq_iff VFacts.compare_eq_iff : cmp_cls.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_cls.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_cls.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_cls.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_cls.

    Module Name.
      Inductive name : Type :=
      | Orig (n : N.t)
      | Class (k : N.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, Class _ => Lt
        | Class _, Orig _ => Gt
        | Class k1, Class k2 => N.compare k1 k2
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_cls. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_cls. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_cls. Qed.
    End Name.

    Module Version.
      Inductive version : Type :=
      | Orig (v : V.t)
      | Name (n : N.t).
      Definition t := version.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig v1, Orig v2 => V.compare v1 v2
        | Orig _, Name _ => Lt
        | Name _, Orig _ => Gt
        | Name n1, Name n2 => N.compare n1 n2
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_cls. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_cls. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_cls. Qed.
    End Version.

    Module NameOT := UOTFromCompare Name.
    Module VersionOT := UOTFromCompare Version.
    Module Reduced := Core NameOT VersionOT.

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
      (Name.Orig (fst p), Version.Orig (snd p)).

    Module SOpt := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition embedSet (S : PackageSet.t) : Reduced.PackageSet.t :=
        SOpt.map embedPkg S.

    Module SOvt := SetOps V VersionOT VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
        SOvt.map Version.Orig vs.

    Module SOit :=
      SetOps ConflictClassElt Reduced.Package ConflictClassRel
      Reduced.PackageSet.
    Definition classPkgs (ps : PackageSet.t) (Om : ConflictClassRel.t) :
        Reduced.PackageSet.t :=
      SOit.filterMap (fun '(q, k) =>
          if PackageSet.mem q ps
          then Some (Name.Class k, Version.Name (fst q))
          else None)
        Om.

    Lemma mem_classPkgs : forall ps Om (p : Reduced.Package.t),
        Reduced.PackageSet.In p (classPkgs ps Om) <->
        exists n v k, ConflictClassRel.In ((n, v), k) Om /\
          PackageSet.In (n, v) ps /\
          p = (Name.Class k, Version.Name n).
    Proof.
      intros ps Om p; unfold classPkgs; rewrite SOit.mem_filterMap.
      split.
      - intros [[[n v] k] [Hc Hp]]; cbn beta iota in Hp.
        destruct (PackageSet.mem (n, v) ps) eqn:Hm; [| discriminate].
        injection Hp as <-.
        exists n, v, k; split; [exact Hc |].
        split; [apply PackageSet.mem_spec; exact Hm | reflexivity].
      - intros [n [v [k [Hc [Hq ->]]]]].
        exists ((n, v), k); split; [exact Hc | cbn beta iota].
        rewrite (proj2 (PackageSet.mem_spec _ _) Hq); reflexivity.
    Qed.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (inst_real I))
        (classPkgs (inst_real I) (inst_cls I)).

    Lemma mem_reduceReal : forall I (p' : Reduced.Package.t),
        Reduced.PackageSet.In p' (reduceReal I) <->
        (exists p, PackageSet.In p (inst_real I) /\ p' = embedPkg p) \/
        (exists n v k, ConflictClassRel.In ((n, v), k) (inst_cls I) /\
          PackageSet.In (n, v) (inst_real I) /\
           p' = (Name.Class k, Version.Name n)).
    Proof.
      intros; unfold reduceReal, embedSet.
      rewrite Reduced.PackageSet.union_spec, SOpt.mem_map, mem_classPkgs;
        reflexivity.
    Qed.

    Module SOdtd :=
      SetOps Source.DependencyElt Reduced.DependencyElt Source.DependencyRel
      Reduced.DependencyRel.
    Definition origEdges (D : Source.DependencyRel.t) :
        Reduced.DependencyRel.t :=
      SOdtd.map (fun '(p, (n, vs)) => (embedPkg p, (Name.Orig n, embedVS vs)))
        D.

    Module SOitd :=
      SetOps ConflictClassElt Reduced.DependencyElt ConflictClassRel
      Reduced.DependencyRel.
    Definition classEdges (Om : ConflictClassRel.t) : Reduced.DependencyRel.t :=
      SOitd.map (fun '(q, k) =>
          (embedPkg q,
           (Name.Class k, Reduced.VSet.singleton (Version.Name (fst q)))))
        Om.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union (origEdges (inst_deps I))
        (classEdges (inst_cls I)).

    Lemma mem_origEdges :
        forall (D : Source.DependencyRel.t) (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (origEdges D) <->
        exists p n vs, Source.DependencyRel.In (p, (n, vs)) D /\
          y = (embedPkg p, (Name.Orig n, embedVS vs)).
    Proof.
      intros D y; unfold origEdges; rewrite SOdtd.mem_map.
      split.
      - intros [[q [n vs]] [HD Hy]]; cbn beta iota in Hy.
        exists q, n, vs; split; [exact HD | exact Hy].
      - intros [p [n [vs [HD ->]]]].
        exists (p, (n, vs)); split; [exact HD | reflexivity].
    Qed.

    Lemma mem_classEdges : forall Om (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (classEdges Om) <->
        exists n v k, ConflictClassRel.In ((n, v), k) Om /\
          y = (embedPkg (n, v),
               (Name.Class k, Reduced.VSet.singleton (Version.Name n))).
    Proof.
      intros Om y; unfold classEdges; rewrite SOitd.mem_map.
      split.
      - intros [[[n v] k] [Hc Hy]]; cbn beta iota in Hy.
        exists n, v, k; split; [exact Hc | exact Hy].
      - intros [n [v [k [Hc ->]]]].
        exists ((n, v), k); split; [exact Hc | reflexivity].
    Qed.

    Lemma mem_reduceDeps : forall I (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (reduceDeps I) <->
        (exists p n vs, Source.DependencyRel.In (p, (n, vs)) (inst_deps I) /\
           y = (embedPkg p, (Name.Orig n, embedVS vs))) \/
        (exists n v k, ConflictClassRel.In ((n, v), k) (inst_cls I) /\
           y = (embedPkg (n, v),
                (Name.Class k, Reduced.VSet.singleton (Version.Name n)))).
    Proof.
      intros; unfold reduceDeps.
      rewrite Reduced.DependencyRel.union_spec, mem_origEdges, mem_classEdges;
        reflexivity.
    Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedPkg (inst_root I)).

    Definition tryInvPkg (p : Reduced.Package.t) : option Package.t :=
      match p with
      | (Name.Orig n, Version.Orig v) => Some (n, v)
      | _ => None
      end.

    Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma tryInvPkg_some : forall (p' : Reduced.Package.t) (p : Package.t),
        tryInvPkg p' = Some p -> embedPkg p = p'.
    Proof.
      intros [[n | k] [v | n']] p H; simpl in H; try discriminate.
      injection H as <-; reflexivity.
    Qed.

    Module SOtp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
    Lemma embedPkg_injective :
      forall p q : Package.t, embedPkg p = embedPkg q -> p = q.
    Proof. exact (SOtp.emb_injective tryInvPkg embedPkg tryInvPkg_embed). Qed.

    Definition conflictClassResolution (S : Reduced.PackageSet.t) :
        PackageSet.t :=
      SOtp.filterMap tryInvPkg S.

    Lemma mem_conflictClassResolution :
        forall (S : Reduced.PackageSet.t) (p : Package.t),
        PackageSet.In p (conflictClassResolution S) <->
          Reduced.PackageSet.In (embedPkg p) S.
    Proof.
      unfold conflictClassResolution.
      exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Lemma embedPkg_mem_real : forall (p : Package.t) I,
        Reduced.PackageSet.In (embedPkg p) (reduceReal I) ->
          PackageSet.In p (inst_real I).
    Proof.
      intros p I H; apply mem_reduceReal in H.
      destruct H as [[q [HqR Hq]] | [n [v [k [_ [_ Hp']]]]]].
      - apply embedPkg_injective in Hq; subst q; exact HqR.
      - discriminate Hp'.
    Qed.

    Theorem conflict_class_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (conflictClassResolution S).
    Proof.
      intros I S [Hsub Hroot Hdep Huniq].
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      assert (Hcls : forall q k,
                 PackageSet.In q (conflictClassResolution S) ->
                 ConflictClassRel.In (q, k) (inst_cls I) ->
                 Reduced.PackageSet.In (Name.Class k, Version.Name (fst q)) S).
      { intros [n v] k Hq Hc; apply mem_conflictClassResolution in Hq.
        assert (Hd : Reduced.DependencyRel.In
                       (embedPkg (n, v),
                        (Name.Class k, Reduced.VSet.singleton (Version.Name n)))
                       (reduceDeps I))
          by (apply mem_reduceDeps; right; exists n, v, k;
              split; [exact Hc | reflexivity]).
        destruct (Hdep _ Hq _ _ Hd) as [w [Hw HwS]].
        rewrite SOvt.singleton_in in Hw; subst w; exact HwS. }
      assert (Hvu : Source.VersionUnique (conflictClassResolution S)).
      { intros n v v' Hv Hv'; apply mem_conflictClassResolution in Hv, Hv'.
        assert (E : Version.Orig v = Version.Orig v')
          by (apply (Huniq (Name.Orig n)); assumption).
        injection E as E; exact E. }
      constructor.
      - constructor.
        + intros p Hp; apply mem_conflictClassResolution in Hp.
          exact (embedPkg_mem_real p I (Hsub _ Hp)).
        + apply mem_conflictClassResolution; exact Hroot.
        + intros p Hp m vs HD; apply mem_conflictClassResolution in Hp.
          assert (Hd :
            Reduced.DependencyRel.In (embedPkg p, (Name.Orig m, embedVS vs))
                         (reduceDeps I))
            by (apply mem_reduceDeps; left; exists p, m, vs;
                split; [exact HD | reflexivity]).
          destruct (Hdep _ Hp _ _ Hd) as [w [Hw HwS]].
          unfold embedVS in Hw; apply SOvt.mem_map in Hw;
            destruct Hw as [v [Hv ->]].
          exists v; split;
            [exact Hv | apply mem_conflictClassResolution; exact HwS].
        + exact Hvu.
      - intros k [n v] [m u] Hp Hq Hpk Hqk.
        assert (E : Version.Name n = Version.Name m)
          by exact (Huniq (Name.Class k) _ _ (Hcls _ k Hp Hpk)
            (Hcls _ k Hq Hqk)).
        injection E as <-.
        rewrite (Hvu n v u Hp Hq); reflexivity.
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t) :
        Reduced.PackageSet.t :=
      reduceReal
        {| inst_real := S
         ; inst_deps := inst_deps I
         ; inst_cls := inst_cls I
         ; inst_root := inst_root I |}.

    Theorem conflict_class_completeness :
      forall I (S : PackageSet.t),
        IsResolution I S ->
        Reduced.IsResolution (reduce I) (coreResolution I S).
    Proof.
      intros [R D Om r] S [[Hsub Hroot Hdep Huniq] Hexcl].
      unfold coreResolution, reduce;
        cbn [inst_real inst_deps inst_cls inst_root] in *.
      constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p' Hp'; apply mem_reduceReal in Hp'; apply mem_reduceReal.
        destruct Hp' as [[p [Hp ->]] | [n [v [k [Hc [Hq ->]]]]]].
        + left; exists p; split; [exact (Hsub _ Hp) | reflexivity].
        + right; exists n, v, k; split; [exact Hc |].
          split; [exact (Hsub _ Hq) | reflexivity].
      - apply mem_reduceReal; left; exists r; split;
          [exact Hroot | reflexivity].
      - intros p' Hp' m vs' Hd; apply mem_reduceDeps in Hd.
        destruct Hd as [[p [n [vs [HD Hyd]]]] | [m' [u [k [Hc Hyd]]]]];
          injection Hyd as -> -> ->.
        + apply embedPkg_mem_real in Hp'.
          destruct (Hdep p Hp' n vs HD) as [v [Hv HvS]].
          exists (Version.Orig v); split.
          * unfold embedVS; apply SOvt.mem_map; exists v; auto.
          * apply mem_reduceReal; left; exists (n, v);
              split; [exact HvS | reflexivity].
        + apply embedPkg_mem_real in Hp'.
          exists (Version.Name m'); split.
          * apply SOvt.singleton_in; reflexivity.
          * apply mem_reduceReal; right; exists m', u, k;
              split; [exact Hc | split; [exact Hp' | reflexivity]].
      - intros n' w w' Hw Hw'; apply mem_reduceReal in Hw, Hw'.
        destruct Hw as [[p [Hp E]] | [m [u [k [Hc [Hq E]]]]]];
          destruct Hw' as [[p' [Hp' E']] | [m' [u' [k' [Hc' [Hq' E']]]]]];
          unfold embedPkg in *; try congruence.
        + destruct p as [n v], p' as [n'' v']; cbn [fst snd] in E, E'.
          assert (n'' = n) as -> by congruence.
          rewrite (Huniq n v v' Hp Hp') in E; congruence.
        + assert (k' = k) as -> by congruence.
          injection (Hexcl k _ _ Hq Hq' Hc Hc') as -> _; congruence.
    Qed.

    Theorem conflict_class_retraction : forall I (S : PackageSet.t),
        conflictClassResolution (coreResolution I S) = S.
    Proof.
      intros I S; apply PackageSet.ext; intro p.
      rewrite mem_conflictClassResolution; unfold coreResolution.
      split; [exact (embedPkg_mem_real p _) |].
      intro H; apply mem_reduceReal; left; exists p; split;
        [exact H | reflexivity].
    Qed.

    Module Locality.
      Module DependencyRelFibred :=
        FibredRel Package Source.Dependee Source.DependencyElt
        Source.DependencyRel.
      Module ConflictClassRelFibred :=
        FibredRel Package N ConflictClassElt ConflictClassRel.
      Module PackageSetFibred := FibredRel N V Package PackageSet.

      Module ConflictClassRelKeyPreimage :=
        PreimageOfKeys ConflictClassElt Package ConflictClassRel PackageSet.
      Definition inClass (R : PackageSet.t)
          (Om : ConflictClassRel.t) (k : N.t) :
          PackageSet.t :=
        ConflictClassRelKeyPreimage.ofKeys (fun q => (q, k)) Om R.

      Lemma mem_inClass : forall R Om (k : N.t) (q : Package.t),
          PackageSet.In q (inClass R Om k) <->
          PackageSet.In q R /\ ConflictClassRel.In (q, k) Om.
      Proof. intros; unfold inClass;
        apply ConflictClassRelKeyPreimage.mem_ofKeys. Qed.

      Module NEqb := UOTEqb N.
      Module ConflictClassRelPreimage :=
        Preimage ConflictClassElt ConflictClassRel.
      Definition classRelAt (Om : ConflictClassRel.t) (k : N.t) :
          ConflictClassRel.t :=
        ConflictClassRelPreimage.preimage snd (fun k' => NEqb.eqb k' k) Om.

      Lemma mem_classRelAt : forall Om (k k' : N.t) (q : Package.t),
          ConflictClassRel.In (q, k') (classRelAt Om k) <->
          ConflictClassRel.In (q, k') Om /\ k' = k.
      Proof.
        intros; unfold classRelAt;
          rewrite ConflictClassRelPreimage.mem_preimage;
          cbn [snd].
        rewrite NEqb.eqb_true_iff; reflexivity.
      Qed.

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := Source.DependencyRel.empty
         ; inst_cls := ConflictClassRel.empty
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_cls := ConflictClassRelFibred.tailFibre (inst_cls I) p
         ; inst_root := inst_root I |}.

      Definition classSubInst (I : Inst) (k : N.t) : Inst :=
        {| inst_real := inClass (inst_real I) (inst_cls I) k
         ; inst_deps := Source.DependencyRel.empty
         ; inst_cls := classRelAt (inst_cls I) k
         ; inst_root := inst_root I |}.

      Module SOpv := SetOps Package VersionOT PackageSet Reduced.VSet.
      Lemma versions_cls : forall I (k : N.t),
          Reduced.versions (reduceReal I) (Name.Class k) =
          SOpv.map (fun '(n, _) => Version.Name n)
            (inClass (inst_real I) (inst_cls I) k).
      Proof.
        intros I k; apply Reduced.VSet.ext; intro w.
        rewrite Reduced.mem_versions, mem_reduceReal, SOpv.mem_map.
        split.
        - intros [[p [_ Hp]] | [n [v [k' [Hc [Hq Hp']]]]]]; [discriminate Hp |].
          injection Hp' as -> ->.
          exists (n, v); split; [apply mem_inClass; auto | reflexivity].
        - intros [[n v] [Hq ->]]; apply mem_inClass in Hq.
          right; exists n, v, k; tauto.
      Qed.

      Theorem versions_lookupOrig : forall I (n : N.t),
          Reduced.versions (reduceReal I) (Name.Orig n) =
          Reduced.versions (reduceReal (nameSubInst I n)) (Name.Orig n).
      Proof.
        intros I n; apply Reduced.versions_ext; intro w.
        rewrite !mem_reduceReal; cbn [nameSubInst inst_real inst_cls].
        split.
        - intros [[[m u] [HR Hq]] | [m [u [k [_ [_ Hp']]]]]];
            [| discriminate Hp'].
          unfold embedPkg in Hq; cbn [fst snd] in Hq.
          injection Hq as -> ->.
          left; exists (m, u); split;
            [apply PackageSetFibred.mem_tailFibre; split;
              [exact HR | reflexivity]
            | reflexivity].
        - intros [[p [HR Hp]] | [m [u [k [Hc _]]]]].
          + apply PackageSetFibred.tailFibre_subset in HR.
            left; exists p; split; [exact HR | exact Hp].
          + destruct (ConflictClassRel.empty_spec Hc).
      Qed.

      Theorem dependees_lookupOrig : forall I (p : Package.t),
          Reduced.dependees (reduceDeps I) (embedPkg p) =
          Reduced.dependees (reduceDeps (pkgSubInst I p)) (embedPkg p).
      Proof.
        intros I p; apply Reduced.dependees_ext; intros [m vs'].
        rewrite !mem_reduceDeps; cbn [pkgSubInst inst_deps inst_cls].
        split.
        - intros [[q [n [vs [HD Hy]]]] | [m' [u [k [Hc Hy]]]]].
          + assert (q = p) as -> by (apply embedPkg_injective; congruence).
            left; exists p, n, vs; split; [| exact Hy].
            apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD | reflexivity].
          + assert ((m', u) = p) as <-
              by (apply embedPkg_injective; congruence).
            right; exists m', u, k; split; [| exact Hy].
            apply ConflictClassRelFibred.mem_tailFibre; split;
              [exact Hc | reflexivity].
        - intros [[q [n [vs [HD Hy]]]] | [m' [u [k [Hc Hy]]]]].
          + apply DependencyRelFibred.tailFibre_subset in HD.
            left; exists q, n, vs; split; [exact HD | exact Hy].
          + apply ConflictClassRelFibred.tailFibre_subset in Hc.
            right; exists m', u, k; split; [exact Hc | exact Hy].
      Qed.

      Theorem versions_lookupClass : forall I (k : N.t),
          Reduced.versions (reduceReal I) (Name.Class k) =
          Reduced.versions (reduceReal (classSubInst I k)) (Name.Class k).
      Proof.
        intros I k; rewrite !versions_cls.
        cbn [classSubInst inst_real inst_cls]; f_equal.
        apply PackageSet.ext; intro q.
        rewrite !mem_inClass, mem_classRelAt; intuition.
      Qed.

      Theorem dependees_lookupClass :
        forall I (k : N.t) (n : Version.t),
          Reduced.dependees (reduceDeps I) (Name.Class k, n) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I k n; apply Reduced.dependees_empty_iff; intros h H.
        apply mem_reduceDeps in H.
        destruct H as [[q [m [vs [_ Hy]]]] | [m [u [k' [_ Hy]]]]];
          unfold embedPkg in Hy; congruence.
      Qed.
    End Locality.

    Module Lifting.
      Module SOvv := SetOps VersionOT V Reduced.VSet VSet.
      Definition decodeVS (ws : Reduced.VSet.t) : VSet.t :=
        SOvv.filterMap (fun w => match w with
                                 | Version.Orig v => Some v
                                 | Version.Name _ => None
                                 end) ws.

      Lemma decodeVS_embedVS : forall vs, decodeVS (embedVS vs) = vs.
      Proof.
        intro vs; apply VSet.ext; intro v.
        unfold decodeVS; rewrite SOvv.mem_filterMap; split.
        - intros [[u | n] [Hw E]]; [| discriminate E].
          injection E as Eu; subst u.
          unfold embedVS in Hw; apply SOvt.mem_map in Hw.
          destruct Hw as [u [Hu Eu]]; injection Eu as Eu; subst u; exact Hu.
        - intro H; exists (Version.Orig v); split; [| reflexivity].
          unfold embedVS; apply SOvt.mem_map; exists v; auto.
      Qed.

      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        conflictClassResolution R'.

      Definition tryInvDep (e : Reduced.DependencyElt.t) :
          option Source.DependencyElt.t :=
        match e with
        | ((Name.Orig n, Version.Orig v), (Name.Orig m, ws)) =>
            Some ((n, v), (m, decodeVS ws))
        | _ => None
        end.

      Definition tryInvClass (e : Reduced.DependencyElt.t) :
          option ConflictClassElt.t :=
        match e with
        | ((Name.Orig n, Version.Orig v), (Name.Class k, _)) =>
            Some ((n, v), k)
        | _ => None
        end.

      Module SOtdd :=
        SetOps Reduced.DependencyElt Source.DependencyElt
          Reduced.DependencyRel Source.DependencyRel.
      Definition liftDeps (D' : Reduced.DependencyRel.t) :
          Source.DependencyRel.t :=
        SOtdd.filterMap tryInvDep D'.

      Module SOtdi :=
        SetOps Reduced.DependencyElt ConflictClassElt Reduced.DependencyRel
          ConflictClassRel.
      Definition liftClass (D' : Reduced.DependencyRel.t) :
          ConflictClassRel.t :=
        SOtdi.filterMap tryInvClass D'.

      Definition lift (I' : Reduced.Inst) : option Inst :=
        match tryInvPkg (Reduced.inst_root I') with
        | Some r =>
            Some {| inst_real := liftReal (Reduced.inst_real I')
                  ; inst_deps := liftDeps (Reduced.inst_deps I')
                  ; inst_cls := liftClass (Reduced.inst_deps I')
                  ; inst_root := r |}
        | None => None
        end.

      Theorem liftReal_reduceReal : forall I,
          liftReal (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intro p.
        unfold liftReal; rewrite mem_conflictClassResolution.
        split; [apply embedPkg_mem_real |].
        intro H; apply mem_reduceReal; left; exists p; auto.
      Qed.

      Theorem liftDeps_reduceDeps : forall I,
          liftDeps (reduceDeps I) = inst_deps I.
      Proof.
        intro I; apply Source.DependencyRel.ext; intros [p [n vs]].
        unfold liftDeps; rewrite SOtdd.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He.
          destruct He as [[[m u] [m' [us [HD ->]]]] | [m [u [k [_ ->]]]]];
            unfold tryInvDep, embedPkg in Hf; cbn [fst snd] in Hf;
            [| discriminate Hf].
          rewrite decodeVS_embedVS in Hf; injection Hf as Ep En Evs; subst.
          exact HD.
        - intro HD; exists (embedPkg p, (Name.Orig n, embedVS vs)); split.
          + apply mem_reduceDeps; left; exists p, n, vs; auto.
          + destruct p as [m u]; unfold tryInvDep, embedPkg; cbn [fst snd].
            rewrite decodeVS_embedVS; reflexivity.
      Qed.

      Theorem liftClass_reduceDeps : forall I,
          liftClass (reduceDeps I) = inst_cls I.
      Proof.
        intro I; apply ConflictClassRel.ext; intros [p k].
        unfold liftClass; rewrite SOtdi.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He.
          destruct He as [[[m u] [m' [us [_ ->]]]] | [m [u [k' [Hc ->]]]]];
            unfold tryInvClass, embedPkg in Hf; cbn [fst snd] in Hf;
            [discriminate Hf |].
          injection Hf as Ep Ek; subst; exact Hc.
        - intro Hc; destruct p as [m u].
          exists (embedPkg (m, u),
                  (Name.Class k, Reduced.VSet.singleton (Version.Name m))).
          split; [| reflexivity].
          apply mem_reduceDeps; right; exists m, u, k; auto.
      Qed.

      Definition normalForm (I : Inst) : Inst := I.

      Theorem conflict_class_lift_reduce : forall I,
          lift (reduce I) = Some (normalForm I).
      Proof.
        intro I; unfold lift, reduce, normalForm.
        cbn [Reduced.inst_root Reduced.inst_real Reduced.inst_deps].
        rewrite tryInvPkg_embed, liftReal_reduceReal, liftDeps_reduceDeps,
          liftClass_reduceDeps.
        destruct I; reflexivity.
      Qed.

      Theorem conflict_class_lift_reduce_resolution_iff : forall I S,
          IsResolution (normalForm I) S <-> IsResolution I S.
      Proof. intros I S; apply iff_refl. Qed.

      Theorem conflict_class_lift_reduce_idem : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof. intro I; reflexivity. Qed.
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
    Definition decode (_ : Inst) := Reduction.conflictClassResolution.
    Definition encode := Reduction.coreResolution.
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.conflict_class_soundness I S.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.conflict_class_completeness I S.
    Definition retraction I S (_ : IsResolution I S) (_ : RetractionHyp I S) :=
      Reduction.conflict_class_retraction I S.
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
      L.conflict_class_lift_reduce I.
    Definition lift_reduce_resolution_iff I S (_ : ResolutionIffHyp I S) :=
      L.conflict_class_lift_reduce_resolution_iff I S.
    Definition lift_reduce_idem := L.conflict_class_lift_reduce_idem.
  End AsLift.
End ConflictClass.
