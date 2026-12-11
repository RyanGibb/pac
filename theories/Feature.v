From Stdlib Require Import MSets.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

Create HintDb cmp_feat.
Create Rewrite HintDb cmp_feat.

Module Feature (N V F : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Module FSet := FSetUOT F.

  Module Featured := PairUOT Package FSet.AsUOT.
  Module FeaturedSet := FSetUOT Featured.

  Module PackageF := PairUOT Package F.
  Module SupportRel := FSetUOT PackageF.

  Module DependeeTail := PairUOT VSet.AsUOT FSet.AsUOT.
  Module Dependee := PairUOT N DependeeTail.
  Module ParameterisedDependencyElt := PairUOT Package Dependee.
  Module ParameterisedDependencyRel := FSetUOT ParameterisedDependencyElt.

  Module AdditionalDependencyElt := PairUOT PackageF Dependee.
  Module AdditionalDependencyRel := FSetUOT AdditionalDependencyElt.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_support : SupportRel.t
    ; inst_depsF : ParameterisedDependencyRel.t
    ; inst_depsA : AdditionalDependencyRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : FeaturedSet.t) : Prop :=
    { res_subset :
        forall p fs, FeaturedSet.In (p, fs) S -> PackageSet.In p (inst_real I)
    ; res_root_mem : FeaturedSet.In (inst_root I, FSet.empty) S
    ; res_param_dep_closure :
        forall p fs_p, FeaturedSet.In (p, fs_p) S ->
        forall n vs fs,
          ParameterisedDependencyRel.In (p, (n, (vs, fs))) (inst_depsF I) ->
        exists v, VSet.In v vs /\
          exists fs', FSet.Subset fs fs' /\ FeaturedSet.In ((n, v), fs') S
    ; res_addl_dep_closure :
        forall p fs_p, FeaturedSet.In (p, fs_p) S ->
        forall f, FSet.In f fs_p ->
        forall n vs fs,
          AdditionalDependencyRel.In ((p, f), (n, (vs, fs))) (inst_depsA I) ->
        exists v, VSet.In v vs /\
          exists fs', FSet.Subset fs fs' /\ FeaturedSet.In ((n, v), fs') S
    ; res_feature_unification :
        forall n v v' fs fs',
          FeaturedSet.In ((n, v), fs) S ->
          FeaturedSet.In ((n, v'), fs') S -> fs = fs'
    ; res_version_unique :
        forall n v v' fs fs',
          FeaturedSet.In ((n, v), fs) S ->
          FeaturedSet.In ((n, v'), fs') S -> v = v'
    ; res_support_mem :
        forall p fs f,
          FeaturedSet.In (p, fs) S -> FSet.In f fs ->
          SupportRel.In (p, f) (inst_support I) }.

  Module Reduction.
    Module FeaturePackageName := PairUOT N F.
    Module FeaturePackageNameFacts := UOTCompareFacts FeaturePackageName.
    Module NFacts := UOTCompareFacts N.
    #[local] Hint Rewrite FeaturePackageNameFacts.compare_eq_iff
      NFacts.compare_eq_iff : cmp_feat.
    #[local] Hint Extern 1 =>
      cmp_by FeaturePackageNameFacts.compare_antisym : cmp_feat.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_feat.
    #[local] Hint Extern 1 =>
      cmp_by FeaturePackageNameFacts.compare_lt_trans : cmp_feat.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_feat.

    Module ReducedN.
      Inductive name : Type :=
      | Orig (n : N.t)
      | FeaturePackage (n : N.t) (f : F.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, FeaturePackage _ _ => Lt
        | FeaturePackage _ _, Orig _ => Gt
        | FeaturePackage n1 f1, FeaturePackage n2 f2 =>
            FeaturePackageName.compare (n1, f1) (n2, f2)
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_feat. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_feat. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_feat. Qed.
    End ReducedN.
    Module ReducedN_OT := UOTFromCompare ReducedN.

    Module Reduced := Core ReducedN_OT V.

    (* The core is a distinct instantiation even though versions are
       unchanged, so version sets are rebuilt element-wise. *)
    Module SOvt := SetOps V V VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvt.map (fun v => v) vs.

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
      let '(n, v) := p in (ReducedN.Orig n, v).

    Module SOpt := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition embedSet (S : PackageSet.t) : Reduced.PackageSet.t :=
      SOpt.map embedPkg S.

    Module SOst :=
      SetOps PackageF Reduced.Package SupportRel Reduced.PackageSet.
    Definition featurePackageReal (R : PackageSet.t)
        (support : SupportRel.t) : Reduced.PackageSet.t :=
      SOst.filterMap (fun '((n, v), f) =>
          if PackageSet.mem (n, v) R
          then Some (ReducedN.FeaturePackage n f, v)
          else None)
        support.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (inst_real I))
        (featurePackageReal (inst_real I) (inst_support I)).

    Module SOsd :=
      SetOps PackageF Reduced.DependencyElt SupportRel Reduced.DependencyRel.
    Definition supportEdges (R : PackageSet.t)
        (support : SupportRel.t) : Reduced.DependencyRel.t :=
      SOsd.filterMap (fun '((n, v), f) =>
          if PackageSet.mem (n, v) R
          then Some ((ReducedN.FeaturePackage n f, v),
                     (ReducedN.Orig n, Reduced.VSet.singleton v))
          else None)
        support.

    Module SOfh := SetOps F Reduced.Dependee FSet Reduced.DependeeSet.
    Definition targets (m : N.t) (vs : VSet.t) (fs : FSet.t) :
        Reduced.DependeeSet.t :=
      if FSet.is_empty fs
      then Reduced.DependeeSet.singleton (ReducedN.Orig m, embedVS vs)
      else SOfh.map (fun f' => (ReducedN.FeaturePackage m f', embedVS vs)) fs.

    Module SOhd :=
      SetOps Reduced.Dependee Reduced.DependencyElt Reduced.DependeeSet
      Reduced.DependencyRel.
    Module SOfd :=
      SetOps ParameterisedDependencyElt Reduced.DependencyElt
      ParameterisedDependencyRel Reduced.DependencyRel.
    Definition parameterisedDepEdges (Df : ParameterisedDependencyRel.t) :
        Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '(p, (n, (vs, fs))) =>
          SOhd.map (fun h => (embedPkg p, h)) (targets n vs fs))
        Df.

    Module SOad :=
      SetOps AdditionalDependencyElt Reduced.DependencyElt
      AdditionalDependencyRel Reduced.DependencyRel.
    Definition additionalDepEdges (Da : AdditionalDependencyRel.t) :
        Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOhd.map (fun h => ((ReducedN.FeaturePackage n f, v), h))
            (targets m vs fs))
        Da.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union (supportEdges (inst_real I) (inst_support I))
        (Reduced.DependencyRel.union (parameterisedDepEdges (inst_depsF I))
           (additionalDepEdges (inst_depsA I))).

    Lemma mem_embedVS : forall vs v, Reduced.VSet.In v (embedVS vs) <->
        VSet.In v vs.
    Proof.
      intros vs v; unfold embedVS.
      exact (SOvt.mem_map_inj (fun w => w) vs v (fun u w H => H)).
    Qed.

    Lemma mem_targets : forall m vs fs h,
        Reduced.DependeeSet.In h (targets m vs fs) <->
        (FSet.is_empty fs = true /\ h = (ReducedN.Orig m, embedVS vs)) \/
        (FSet.is_empty fs = false /\
         exists f', FSet.In f' fs /\
           h = (ReducedN.FeaturePackage m f', embedVS vs)).
    Proof.
      intros m vs fs h; unfold targets.
      destruct (FSet.is_empty fs).
      - rewrite SOfh.singleton_in; split.
        + intro H; left; split; [reflexivity | exact H].
        + intros [[_ H] | [E _]]; [exact H | discriminate E].
      - rewrite SOfh.mem_map; split.
        + intros [f' [Hf' ->]]; right; split; [reflexivity |].
          exists f'; split; [exact Hf' | reflexivity].
        + intros [[E _] | [_ [f' [Hf' ->]]]]; [discriminate E |].
          exists f'; split; [exact Hf' | reflexivity].
    Qed.

    Lemma mem_featurePackageReal : forall R support q,
        Reduced.PackageSet.In q (featurePackageReal R support) <->
        exists n v f, SupportRel.In ((n, v), f) support /\
          PackageSet.In (n, v) R /\
          q = (ReducedN.FeaturePackage n f, v).
    Proof.
      intros R support q; unfold featurePackageReal; rewrite SOst.mem_filterMap.
      split.
      - intros [[[n v] f] [Hs Hq]]; cbn beta iota in Hq.
        destruct (PackageSet.mem (n, v) R) eqn:Em; [| discriminate].
        injection Hq as <-; apply PackageSet.mem_spec in Em;
          exists n, v, f; auto.
      - intros [n [v [f [Hs [HR ->]]]]]; exists ((n, v), f).
        split; [exact Hs | cbn beta iota].
        apply PackageSet.mem_spec in HR; rewrite HR; reflexivity.
    Qed.

    Lemma mem_reduceReal : forall I q,
        Reduced.PackageSet.In q (reduceReal I) <->
        (exists p, PackageSet.In p (inst_real I) /\ q = embedPkg p) \/
        (exists n v f, SupportRel.In ((n, v), f) (inst_support I) /\
           PackageSet.In (n, v) (inst_real I) /\
           q = (ReducedN.FeaturePackage n f, v)).
    Proof.
      intros I q; unfold reduceReal, embedSet.
      rewrite Reduced.PackageSet.union_spec, SOpt.mem_map,
        mem_featurePackageReal; reflexivity.
    Qed.

    Lemma mem_reduceReal_orig : forall I n v,
        Reduced.PackageSet.In (ReducedN.Orig n, v) (reduceReal I) <->
        PackageSet.In (n, v) (inst_real I).
    Proof.
      intros I n v; rewrite mem_reduceReal; split.
      - intros [[[n' v'] [HR E]] | [n' [v' [f' [_ [_ E]]]]]]; cbn in E;
          [injection E as -> ->; exact HR | discriminate E].
      - intro HR; left; exists (n, v); split; [exact HR | reflexivity].
    Qed.

    Lemma mem_reduceReal_featurePackage : forall I n f v,
        Reduced.PackageSet.In (ReducedN.FeaturePackage n f, v)
          (reduceReal I) <->
        SupportRel.In ((n, v), f) (inst_support I) /\
        PackageSet.In (n, v) (inst_real I).
    Proof.
      intros I n f v; rewrite mem_reduceReal; split.
      - intros [[[n' v'] [_ E]] | [n' [v' [f' [Hs [HR E]]]]]]; cbn in E;
          [discriminate E | injection E as -> -> ->; auto].
      - intros [Hs HR]; right; exists n, v, f; auto.
    Qed.

    Inductive EncodedEdge (I : Inst) : Reduced.DependencyElt.t -> Prop :=
    | EdgeSupport : forall n v f,
        SupportRel.In ((n, v), f) (inst_support I) ->
        PackageSet.In (n, v) (inst_real I) ->
        EncodedEdge I
          ((ReducedN.FeaturePackage n f, v),
           (ReducedN.Orig n, Reduced.VSet.singleton v))
    | EdgeParameterisedOrig : forall n v m vs,
        ParameterisedDependencyRel.In ((n, v), (m, (vs, FSet.empty)))
          (inst_depsF I) ->
        EncodedEdge I
          ((ReducedN.Orig n, v), (ReducedN.Orig m, embedVS vs))
    | EdgeParameterisedFeaturePackage : forall n v m vs fs f',
        ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) (inst_depsF I) ->
        FSet.is_empty fs = false -> FSet.In f' fs ->
        EncodedEdge I
          ((ReducedN.Orig n, v), (ReducedN.FeaturePackage m f', embedVS vs))
    | EdgeAdditionalOrig : forall n v f m vs,
        AdditionalDependencyRel.In (((n, v), f), (m, (vs, FSet.empty)))
          (inst_depsA I) ->
        EncodedEdge I
          ((ReducedN.FeaturePackage n f, v), (ReducedN.Orig m, embedVS vs))
    | EdgeAdditionalFeaturePackage : forall n v f m vs fs f',
        AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
        FSet.is_empty fs = false -> FSet.In f' fs ->
        EncodedEdge I
          ((ReducedN.FeaturePackage n f, v),
           (ReducedN.FeaturePackage m f', embedVS vs)).

    Lemma mem_reduceDeps : forall I (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (reduceDeps I) <-> EncodedEdge I y.
    Proof.
      intros I y; unfold reduceDeps, supportEdges,
        parameterisedDepEdges, additionalDepEdges.
      rewrite !Reduced.DependencyRel.union_spec, SOsd.mem_filterMap,
        SOfd.mem_unionMap, SOad.mem_unionMap.
      split.
      - intros [[[[n v] f] [Hs Hy]] | [[[[n v] [m [vs fs]]] [Hd Hy]]
          | [[[[n v] f] [m [vs fs]]] [Hd Hy]]]];
          cbn beta iota delta [embedPkg] in Hy.
        + destruct (PackageSet.mem (n, v) (inst_real I)) eqn:E;
            [| discriminate].
          injection Hy as <-; apply PackageSet.mem_spec in E.
          apply EdgeSupport; assumption.
        + apply SOhd.mem_map in Hy as [h [Hh ->]]; cbn beta.
          apply mem_targets in Hh as [[E ->] | [E [f [Hf ->]]]].
          * apply FSet.is_empty_iff in E; subst fs.
            apply EdgeParameterisedOrig; exact Hd.
          * eapply EdgeParameterisedFeaturePackage; eassumption.
        + apply SOhd.mem_map in Hy as [h [Hh ->]]; cbn beta.
          apply mem_targets in Hh as [[E ->] | [E [f' [Hf' ->]]]].
          * apply FSet.is_empty_iff in E; subst fs.
            apply EdgeAdditionalOrig; exact Hd.
          * eapply EdgeAdditionalFeaturePackage; eassumption.
      - intros [n v f Hs HR | n v m vs Hd | n v m vs fs f Hd E Hf
          | n v f m vs Hd | n v f m vs fs f' Hd E Hf'].
        + left; exists ((n, v), f); split; [exact Hs | cbn beta iota].
          apply PackageSet.mem_spec in HR; rewrite HR; reflexivity.
        + right; left; exists ((n, v), (m, (vs, FSet.empty))).
          split; [exact Hd | cbn beta iota; apply SOhd.mem_map].
          exists (ReducedN.Orig m, embedVS vs); split; [| reflexivity].
          apply mem_targets; left.
          split; [apply FSet.is_empty_iff; reflexivity | reflexivity].
        + right; left; exists ((n, v), (m, (vs, fs))).
          split; [exact Hd | cbn beta iota; apply SOhd.mem_map].
          exists (ReducedN.FeaturePackage m f, embedVS vs); split;
            [| reflexivity].
          apply mem_targets; right.
          split; [exact E | exists f; split; [exact Hf | reflexivity]].
        + do 2 right; exists (((n, v), f), (m, (vs, FSet.empty))).
          split; [exact Hd | cbn beta iota; apply SOhd.mem_map].
          exists (ReducedN.Orig m, embedVS vs); split; [| reflexivity].
          apply mem_targets; left.
          split; [apply FSet.is_empty_iff; reflexivity | reflexivity].
        + do 2 right; exists (((n, v), f), (m, (vs, fs))).
          split; [exact Hd | cbn beta iota; apply SOhd.mem_map].
          exists (ReducedN.FeaturePackage m f', embedVS vs); split;
            [| reflexivity].
          apply mem_targets; right.
          split; [exact E | exists f'; split; [exact Hf' | reflexivity]].
    Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedPkg (inst_root I)).

    Module SOtf := SetOps Reduced.Package F Reduced.PackageSet FSet.
    (* Decoding reads the features off the resolution rather than sieving the
       feature universe by membership in it: the two agree, but only this
       direction is defined when F is unbounded, as a package ecosystem's
       feature names are. *)
    Definition featsOf (n : N.t) (v : V.t)
        (S : Reduced.PackageSet.t) : FSet.t :=
      SOtf.filterMap (fun q =>
          match q with
          | (ReducedN.FeaturePackage n' f, v') =>
              if Reduced.Package.eq_dec (ReducedN.FeaturePackage n' f, v')
                (ReducedN.FeaturePackage n f, v)
              then Some f
              else None
          | _ => None
          end)
        S.

    Lemma featsOf_spec : forall n v S f,
        FSet.In f (featsOf n v S) <->
          Reduced.PackageSet.In (ReducedN.FeaturePackage n f, v) S.
    Proof.
      intros n v S f; unfold featsOf; rewrite SOtf.mem_filterMap.
      split.
      - intros [[[n' | n' f'] v'] [HS He]]; cbn beta iota in He;
          [discriminate |].
        destruct (Reduced.Package.eq_dec (ReducedN.FeaturePackage n' f', v')
          (ReducedN.FeaturePackage n f', v))
          as [E | NE]; [| discriminate].
        injection He as <-; rewrite <- E; exact HS.
      - intro HS; exists (ReducedN.FeaturePackage n f, v);
          split; [exact HS | cbn beta iota; apply dec_refl].
    Qed.

    Module SOts :=
      SetOps Reduced.Package Featured Reduced.PackageSet FeaturedSet.
    Definition featureResolution (S : Reduced.PackageSet.t) : FeaturedSet.t :=
      SOts.filterMap (fun p =>
          match p with
          | (ReducedN.Orig n, v) => Some ((n, v), featsOf n v S)
          | _ => None
          end)
        S.

    Lemma mem_featureResolution : forall (S : Reduced.PackageSet.t) n v fs,
        FeaturedSet.In ((n, v), fs) (featureResolution S) <->
        Reduced.PackageSet.In (ReducedN.Orig n, v) S /\ fs = featsOf n v S.
    Proof.
      intros S n v fs; unfold featureResolution; rewrite SOts.mem_filterMap.
      split.
      - intros [[[n' | n' f] v'] [HeS Hy]]; cbn beta iota in Hy;
          [| discriminate].
        injection Hy as <- <- <-; split; [exact HeS | reflexivity].
      - intros [HS ->].
        exists (ReducedN.Orig n, v); split; [exact HS | reflexivity].
    Qed.

    Lemma dep_closure_step : forall R D r S q n vs fs,
        Reduced.IsResolution (Reduced.MkInst R D r) S ->
        (forall m f v,
         Reduced.PackageSet.In (ReducedN.FeaturePackage m f, v) S ->
           Reduced.PackageSet.In (ReducedN.Orig m, v) S) ->
        Reduced.PackageSet.In q S ->
        (fs = FSet.empty ->
          Reduced.DependencyRel.In (q, (ReducedN.Orig n, embedVS vs)) D) ->
        (forall f, FSet.is_empty fs = false -> FSet.In f fs ->
           Reduced.DependencyRel.In
             (q, (ReducedN.FeaturePackage n f, embedVS vs)) D) ->
        exists v, VSet.In v vs /\
          exists fs', FSet.Subset fs fs' /\
            FeaturedSet.In ((n, v), fs') (featureResolution S).
    Proof.
      intros R D r S q n vs fs [_ _ Hdep Huniq] HfeatOrig HqS Horig Hfeat.
      destruct (FSet.is_empty fs) eqn:E.
      - apply FSet.is_empty_iff in E.
        destruct (Hdep _ HqS _ _ (Horig E)) as [v [Hv HvS]].
        exists v; split; [apply mem_embedVS; exact Hv |].
        exists (featsOf n v S); split.
        + subst fs; intros f Hf; destruct (FSet.empty_spec Hf).
        + apply mem_featureResolution; split; [exact HvS | reflexivity].
      - destruct (FSet.choose_nonempty _ E) as [f0 Hf0].
        destruct (Hdep _ HqS _ _ (Hfeat f0 eq_refl Hf0)) as [v [Hv HvS]].
        apply mem_embedVS in Hv; apply HfeatOrig in HvS.
        exists v; split; [exact Hv |].
        exists (featsOf n v S); split.
        + intros f Hf; apply featsOf_spec.
          destruct (Hdep _ HqS _ _ (Hfeat f eq_refl Hf)) as [v' [_ Hv'S]].
          rewrite (Huniq _ _ _ HvS (HfeatOrig _ _ _ Hv'S)); exact Hv'S.
        + apply mem_featureResolution; split; [exact HvS | reflexivity].
    Qed.

    Theorem feature_soundness :
      forall (I : Inst) (S : Reduced.PackageSet.t),
        (forall f, ~ SupportRel.In (inst_root I, f) (inst_support I)) ->
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (featureResolution S).
    Proof.
      intros I S Hnosupp Hres; unfold reduce in Hres.
      pose proof Hres as [Hsub Hroot Hdep Huniq].
      cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root]
        in Hsub, Hroot, Hdep.
      assert (HorigR : forall n v,
                 Reduced.PackageSet.In (ReducedN.Orig n, v) S ->
                   PackageSet.In (n, v) (inst_real I))
        by (intros n v HS; exact (proj1 (mem_reduceReal_orig _ _ _)
                                    (Hsub _ HS))).
      assert (HfeatR : forall n f v,
                 Reduced.PackageSet.In (ReducedN.FeaturePackage n f, v) S ->
                 SupportRel.In ((n, v), f) (inst_support I) /\
                 PackageSet.In (n, v) (inst_real I))
        by (intros n f v HS;
            exact (proj1 (mem_reduceReal_featurePackage _ _ _ _)
                     (Hsub _ HS))).
      assert (HfeatOrig : forall n f v,
                 Reduced.PackageSet.In (ReducedN.FeaturePackage n f, v) S ->
                 Reduced.PackageSet.In (ReducedN.Orig n, v) S).
      { intros n f v HS; destruct (HfeatR _ _ _ HS) as [Hs HR].
        assert (Hd : Reduced.DependencyRel.In
                       ((ReducedN.FeaturePackage n f, v),
                        (ReducedN.Orig n, Reduced.VSet.singleton v))
                       (reduceDeps I))
          by (apply mem_reduceDeps, EdgeSupport; assumption).
        destruct (Hdep _ HS _ _ Hd) as [v0 [Hv0 Hv0S]].
        rewrite SOvt.singleton_in in Hv0; subst v0.
        exact Hv0S. }
      constructor.
      - intros [n v] fs Hmem.
        apply mem_featureResolution in Hmem; destruct Hmem as [HS _].
        exact (HorigR n v HS).
      - destruct (inst_root I) as [n_r v_r] eqn:Er.
        rewrite ?Er in Hnosupp, Hroot.
        assert (Hfe : featsOf n_r v_r S = FSet.empty).
        { apply FSet.ext; intro f; rewrite featsOf_spec; split; intro H.
          + exfalso; exact (Hnosupp f (proj1 (HfeatR _ _ _ H))).
          + exfalso; exact (FSet.empty_spec H). }
        rewrite <- Hfe.
        apply mem_featureResolution; split; [exact Hroot | reflexivity].
      - intros [n' v] fs_p Hmem n vs fs Hdf.
        apply mem_featureResolution in Hmem; destruct Hmem as [HpS ->].
        apply (dep_closure_step _ _ _ S _ n vs fs Hres HfeatOrig HpS);
          [intro; subst fs | intros f E Hf]; apply mem_reduceDeps;
          [apply EdgeParameterisedOrig
          | eapply EdgeParameterisedFeaturePackage]; eassumption.
      - intros [n' v] fs_p Hmem f Hf n vs fs Hda.
        apply mem_featureResolution in Hmem; destruct Hmem as [HpS ->].
        rewrite featsOf_spec in Hf.
        apply (dep_closure_step _ _ _ S _ n vs fs Hres HfeatOrig Hf);
          [intro; subst fs | intros f' E Hf']; apply mem_reduceDeps;
          [apply EdgeAdditionalOrig | eapply EdgeAdditionalFeaturePackage];
          eassumption.
      - intros n v v' fs fs' H1 H2.
        apply mem_featureResolution in H1; destruct H1 as [HS1 ->].
        apply mem_featureResolution in H2; destruct H2 as [HS2 ->].
        assert (Ev : v = v') by exact (Huniq (ReducedN.Orig n) v v' HS1 HS2).
        rewrite Ev; reflexivity.
      - intros n v v' fs fs' H1 H2.
        apply mem_featureResolution in H1; destruct H1 as [HS1 _].
        apply mem_featureResolution in H2; destruct H2 as [HS2 _].
        exact (Huniq (ReducedN.Orig n) v v' HS1 HS2).
      - intros [n v] fs f Hmem Hf.
        apply mem_featureResolution in Hmem; destruct Hmem as [HS ->].
        rewrite featsOf_spec in Hf.
        exact (proj1 (HfeatR _ _ _ Hf)).
    Qed.

    Module SOsw :=
      SetOps Featured Reduced.Package FeaturedSet Reduced.PackageSet.
    Module SOft := SetOps F Reduced.Package FSet Reduced.PackageSet.
    Definition coreResolution (S_f : FeaturedSet.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union
        (SOsw.map (fun '((n, v), _) => (ReducedN.Orig n, v)) S_f)
        (SOsw.unionMap (fun '((n, v), fs) =>
             SOft.map (fun f => (ReducedN.FeaturePackage n f, v)) fs)
           S_f).

    Lemma mem_coreResolution : forall S_f (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution S_f) <->
        (exists n v fs,
           FeaturedSet.In ((n, v), fs) S_f /\ q = (ReducedN.Orig n, v)) \/
        (exists n v fs f, FeaturedSet.In ((n, v), fs) S_f /\ FSet.In f fs /\
           q = (ReducedN.FeaturePackage n f, v)).
    Proof.
      intros S_f q; unfold coreResolution.
      rewrite Reduced.PackageSet.union_spec, SOsw.mem_map, SOsw.mem_unionMap.
      split.
      - intros [[[[n v] fs0] [HxS Hy]] | [[[n v] fs0] [HxS Hy]]];
          cbn beta iota in Hy.
        + left; exists n, v, fs0; split; [exact HxS | exact Hy].
        + apply SOft.mem_map in Hy; destruct Hy as [f [Hf Hy]].
          right; exists n, v, fs0, f;
            split; [exact HxS | split; [exact Hf | exact Hy]].
      - intros [[n [v [fs [HxS ->]]]] | [n [v [fs [f [HxS [Hf ->]]]]]]].
        + left; exists ((n, v), fs); split; [exact HxS | reflexivity].
        + right; exists ((n, v), fs); split; [exact HxS | cbn beta iota].
          apply SOft.mem_map; exists f; split; [exact Hf | reflexivity].
    Qed.

    Theorem feature_completeness :
      forall (I : Inst) (S_f : FeaturedSet.t),
        IsResolution I S_f ->
        Reduced.IsResolution (reduce I) (coreResolution S_f).
    Proof.
      intros I S_f Hres.
      destruct Hres as [Hsubset Hrootm Hdepc Haddlc Hfu Hvu Hsm].
      destruct (inst_root I) as [n_r v_r] eqn:Er.
      rewrite ?Er in Hrootm.
      unfold reduce; rewrite Er.
      constructor; cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros q Hq; rewrite mem_coreResolution in Hq.
        destruct Hq as [[n [v [fs [HS ->]]]] | [n [v [fs [f [HS [Hf ->]]]]]]].
        + apply mem_reduceReal_orig; exact (Hsubset _ _ HS).
        + apply mem_reduceReal_featurePackage;
            exact (conj (Hsm _ fs f HS Hf) (Hsubset _ _ HS)).
      - rewrite mem_coreResolution.
        left; exists n_r, v_r, FSet.empty; split; [exact Hrootm | reflexivity].
      - intros q Hq m vs Hd.
        rewrite mem_coreResolution in Hq; rewrite mem_reduceDeps in Hd.
        destruct Hq as [[n [v [fs [HS ->]]]] |
                        [n [v [fs [f0 [HS [Hf0 ->]]]]]]];
          inversion Hd; subst.
        + destruct (Hdepc _ _ HS _ _ _ ltac:(eassumption))
            as [v' [Hv' [fs' [_ Hfs']]]].
          exists v'; split; [apply mem_embedVS; exact Hv' |].
          rewrite mem_coreResolution; left.
          do 3 eexists; split; [exact Hfs' | reflexivity].
        + destruct (Hdepc _ _ HS _ _ _ ltac:(eassumption))
            as [v' [Hv' [fs' [Hsub' Hfs']]]].
          exists v'; split; [apply mem_embedVS; exact Hv' |].
          rewrite mem_coreResolution; right.
          do 4 eexists; split; [exact Hfs' |].
          split; [apply Hsub'; eassumption | reflexivity].
        + eexists; split; [apply SOvt.singleton_in; reflexivity |].
          rewrite mem_coreResolution; left.
          do 3 eexists; split; [exact HS | reflexivity].
        + destruct (Haddlc _ _ HS _ Hf0 _ _ _ ltac:(eassumption))
            as [v' [Hv' [fs' [_ Hfs']]]].
          exists v'; split; [apply mem_embedVS; exact Hv' |].
          rewrite mem_coreResolution; left.
          do 3 eexists; split; [exact Hfs' | reflexivity].
        + destruct (Haddlc _ _ HS _ Hf0 _ _ _ ltac:(eassumption))
            as [v' [Hv' [fs' [Hsub' Hfs']]]].
          exists v'; split; [apply mem_embedVS; exact Hv' |].
          rewrite mem_coreResolution; right.
          do 4 eexists; split; [exact Hfs' |].
          split; [apply Hsub'; eassumption | reflexivity].
      - intros n v1 v2 H1 H2.
        rewrite mem_coreResolution in H1, H2.
        destruct H1 as [[n1 [w1 [fs1 [HS1 Hq1]]]] |
                        [n1 [w1 [fs1 [f1 [HS1 [Hf1 Hq1]]]]]]];
          destruct H2 as [[n2 [w2 [fs2 [HS2 Hq2]]]] |
                          [n2 [w2 [fs2 [f2 [HS2 [Hf2 Hq2]]]]]]].
        + injection Hq1 as E1 E2; subst n v1.
          injection Hq2 as E3 E4; subst n2 v2.
          exact (Hvu _ _ _ _ _ HS1 HS2).
        + injection Hq1 as E1 E2; subst n v1.
          discriminate Hq2.
        + injection Hq1 as E1 E2; subst n v1.
          discriminate Hq2.
        + injection Hq1 as E1 E2; subst n v1.
          injection Hq2 as E3 E4 E5; subst n2 f2 v2.
          exact (Hvu _ _ _ _ _ HS1 HS2).
    Qed.

    Theorem feature_retraction :
      forall I S_f,
        IsResolution I S_f ->
        featureResolution (coreResolution S_f) = S_f.
    Proof.
      intros I S_f Hres.
      assert (Hfeats : forall n v fs, FeaturedSet.In ((n, v), fs) S_f ->
                 featsOf n v (coreResolution S_f) = fs).
      { intros n v fs HS; apply FSet.ext; intro f.
        rewrite featsOf_spec, mem_coreResolution; split.
        - intros [[n' [v' [fs' [_ E]]]] | [n' [v' [fs' [f' [HS' [Hf E]]]]]]];
            [discriminate E |].
          injection E as <- <- <-.
          rewrite <- (res_feature_unification _ _ Hres
                        n v v fs fs' HS HS') in Hf.
          exact Hf.
        - intro Hf; right; exists n, v, fs, f; auto. }
      apply FeaturedSet.ext; intros [[n v] fs].
      rewrite mem_featureResolution; split.
      - intros [Hc ->].
        rewrite mem_coreResolution in Hc.
        destruct Hc as [[n' [v' [fs' [HS E]]]] | [n' [v' [fs' [f [_ [_ E]]]]]]];
          [| discriminate E].
        injection E as <- <-; rewrite (Hfeats _ _ _ HS); exact HS.
      - intro HS; split.
        + apply mem_coreResolution; left; exists n, v, fs; auto.
        + rewrite (Hfeats _ _ _ HS); reflexivity.
    Qed.

    Module Locality.
      Lemma reduceDeps_mono :
        forall I I' (y : Reduced.DependencyElt.t),
          PackageSet.Subset (inst_real I') (inst_real I) ->
          SupportRel.Subset (inst_support I') (inst_support I) ->
          ParameterisedDependencyRel.Subset (inst_depsF I') (inst_depsF I) ->
          AdditionalDependencyRel.Subset (inst_depsA I') (inst_depsA I) ->
          Reduced.DependencyRel.In y (reduceDeps I') ->
          Reduced.DependencyRel.In y (reduceDeps I).
      Proof.
        intros I I' y HR Hs HDf HDa; revert y.
        unfold reduceDeps, supportEdges, parameterisedDepEdges,
          additionalDepEdges.
        repeat apply SOsd.union_subset.
        - apply SOsd.filterMap_mono; [exact Hs |].
          intros [[n v] f] z Hz; cbn beta iota in Hz |- *.
          destruct (PackageSet.mem (n, v) (inst_real I')) eqn:Em;
            [| discriminate Hz].
          rewrite PackageSet.mem_spec in Em; apply HR in Em.
          rewrite <- PackageSet.mem_spec in Em; rewrite Em; exact Hz.
        - apply SOfd.unionMap_mono; [exact HDf | intros x z Hz; exact Hz].
        - apply SOad.unionMap_mono; [exact HDa | intros x z Hz; exact Hz].
      Qed.

      Module ParameterisedDependencyRelFibred :=
        FibredLabelledRel Package N DependeeTail ParameterisedDependencyElt
          ParameterisedDependencyRel.
      Module PackageSetFibred := FibredRel N V Package PackageSet.
      Module SupportRelFibred := FibredRel Package F PackageF SupportRel.
      Module AdditionalDependencyRelFibred :=
        FibredLabelledRel PackageF N DependeeTail AdditionalDependencyElt
          AdditionalDependencyRel.
      Definition supportFibre (support : SupportRel.t) (n : N.t) (f : F.t)
          : SupportRel.t :=
        SupportRel.filter (fun '((m, _), f') =>
            if N.eq_dec m n then if F.eq_dec f' f then true else false
            else false)
          support.

      Lemma mem_supportFibre :
        forall support (n m : N.t) (v : V.t) (f f' : F.t),
          SupportRel.In ((m, v), f') (supportFibre support n f) <->
          SupportRel.In ((m, v), f') support /\ m = n /\ f' = f.
      Proof.
        intros support n m v f f'; unfold supportFibre.
        rewrite SupportRel.filter_spec'; cbn beta iota.
        destruct (N.eq_dec m n); [destruct (F.eq_dec f' f) |];
          intuition congruence.
      Qed.

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_support := SupportRel.empty
         ; inst_depsF := ParameterisedDependencyRel.empty
         ; inst_depsA := AdditionalDependencyRel.empty
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_support := SupportRel.empty
         ; inst_depsF :=
             ParameterisedDependencyRelFibred.tailFibre (inst_depsF I) p
         ; inst_depsA := AdditionalDependencyRel.empty
         ; inst_root := inst_root I |}.

      Definition featureNameSubInst (I : Inst) (n : N.t) (f : F.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_support := supportFibre (inst_support I) n f
         ; inst_depsF := ParameterisedDependencyRel.empty
         ; inst_depsA := AdditionalDependencyRel.empty
         ; inst_root := inst_root I |}.

      Definition featurePkgSubInst (I : Inst) (p : Package.t) (f : F.t) :
          Inst :=
        {| inst_real := PackageSet.singleton p
         ; inst_support := SupportRel.singleton (p, f)
         ; inst_depsF := ParameterisedDependencyRel.empty
         ; inst_depsA :=
             AdditionalDependencyRelFibred.tailFibre (inst_depsA I) (p, f)
         ; inst_root := inst_root I |}.

      Theorem versions_lookupOrig : forall I n,
          Reduced.versions (reduceReal I) (ReducedN.Orig n) =
          Reduced.versions (reduceReal (nameSubInst I n)) (ReducedN.Orig n).
      Proof.
        intros I n; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal_orig; cbn [nameSubInst inst_real].
        rewrite PackageSetFibred.mem_tailFibre; intuition.
      Qed.

      Theorem dependees_lookupOrig : forall I (n : N.t) (v : V.t),
          Reduced.dependees (reduceDeps I) (ReducedN.Orig n, v) =
          Reduced.dependees (reduceDeps (pkgSubInst I (n, v)))
            (ReducedN.Orig n, v).
      Proof.
        intros I n v; apply Reduced.dependees_ext; intros [m vs].
        split; [| apply reduceDeps_mono;
                  cbn [pkgSubInst inst_real inst_support inst_depsF
                    inst_depsA];
                  [apply PackageSet.empty_subset
                  | apply SupportRel.empty_subset
                  | apply ParameterisedDependencyRelFibred.tailFibre_subset
                  | apply AdditionalDependencyRel.empty_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - apply EdgeParameterisedOrig; cbn [pkgSubInst inst_depsF].
          apply ParameterisedDependencyRelFibred.mem_tailFibre;
            split; [eassumption | reflexivity].
        - eapply EdgeParameterisedFeaturePackage;
            [cbn [pkgSubInst inst_depsF];
             apply ParameterisedDependencyRelFibred.mem_tailFibre;
               split; [eassumption | reflexivity]
            | eassumption | eassumption].
      Qed.

      Theorem versions_lookupFeaturePackage : forall I n f,
          Reduced.versions (reduceReal I) (ReducedN.FeaturePackage n f) =
          Reduced.versions (reduceReal (featureNameSubInst I n f))
            (ReducedN.FeaturePackage n f).
      Proof.
        intros I n f; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal_featurePackage;
          cbn [featureNameSubInst inst_real inst_support].
        rewrite mem_supportFibre, PackageSetFibred.mem_tailFibre; intuition.
      Qed.

      Lemma dependees_lookupFeaturePackage_any : forall I n v f,
          Reduced.dependees (reduceDeps I) (ReducedN.FeaturePackage n f, v) =
          Reduced.dependees
            (reduceDeps
               {| inst_real := PackageSetFibred.idFibre (inst_real I) (n, v)
                ; inst_support :=
                    SupportRelFibred.idFibre (inst_support I) ((n, v), f)
                ; inst_depsF := ParameterisedDependencyRel.empty
                ; inst_depsA :=
                    AdditionalDependencyRelFibred.tailFibre (inst_depsA I)
                      ((n, v), f)
                ; inst_root := inst_root I |})
            (ReducedN.FeaturePackage n f, v).
      Proof.
        intros I n v f; apply Reduced.dependees_ext; intros [m vs].
        split; [| apply reduceDeps_mono;
                  cbn [inst_real inst_support inst_depsF inst_depsA];
                  [apply PackageSetFibred.idFibre_subset
                  | apply SupportRelFibred.idFibre_subset
                  | apply ParameterisedDependencyRel.empty_subset
                  | apply AdditionalDependencyRelFibred.tailFibre_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - apply EdgeSupport; cbn [inst_real inst_support];
            [apply SupportRelFibred.mem_idFibre |
              apply PackageSetFibred.mem_idFibre];
            (split; [eassumption | reflexivity]).
        - apply EdgeAdditionalOrig; cbn [inst_depsA].
          apply AdditionalDependencyRelFibred.mem_tailFibre;
            split; [eassumption | reflexivity].
        - eapply EdgeAdditionalFeaturePackage;
            [cbn [inst_depsA];
             apply AdditionalDependencyRelFibred.mem_tailFibre;
               split; [eassumption | reflexivity]
            | eassumption | eassumption].
      Qed.

      (* The membership premise is what collapses the fibres to singletons. *)
      Theorem dependees_lookupFeaturePackage : forall I n v f,
          Reduced.PackageSet.In (ReducedN.FeaturePackage n f, v)
            (reduceReal I) ->
          Reduced.dependees (reduceDeps I) (ReducedN.FeaturePackage n f, v) =
          Reduced.dependees (reduceDeps (featurePkgSubInst I (n, v) f))
            (ReducedN.FeaturePackage n f, v).
      Proof.
        intros I n v f Hin.
        apply mem_reduceReal_featurePackage in Hin; destruct Hin as [Hs HR].
        assert (PackageSetFibred.idFibre (inst_real I) (n, v) =
          PackageSet.singleton (n, v)) as ER.
        { apply PackageSet.ext; intro p.
          rewrite PackageSetFibred.mem_idFibre, PackageSet.singleton_spec.
          split; [intros [_ E]; exact E
                 | intro E; split; [rewrite E; exact HR | exact E]]. }
        assert (SupportRelFibred.idFibre (inst_support I) ((n, v), f)
                = SupportRel.singleton ((n, v), f)) as ES.
        { apply SupportRel.ext; intro x.
          rewrite SupportRelFibred.mem_idFibre, SupportRel.singleton_spec.
          split; [intros [_ E]; exact E
                 | intro E; split; [rewrite E; exact Hs | exact E]]. }
        rewrite dependees_lookupFeaturePackage_any, ER, ES; reflexivity.
      Qed.

    End Locality.

    Module Lifting.
      (* Support over a package outside R leaves no trace in the reduction. *)
      Definition GroundedIn (support : SupportRel.t) (R : PackageSet.t)
          : Prop :=
        forall p f, SupportRel.In (p, f) support -> PackageSet.In p R.

      (* Entries on one name would pool their required features' edges. *)
      Definition ParameterisedFunctionalInName
          (Df : ParameterisedDependencyRel.t) : Prop :=
        forall p n vs fs vs' fs',
          ParameterisedDependencyRel.In (p, (n, (vs, fs))) Df ->
          ParameterisedDependencyRel.In (p, (n, (vs', fs'))) Df ->
          vs = vs' /\ fs = fs'.

      (* Entries on one name would pool their required features' edges. *)
      Definition AdditionalFunctionalInName
          (Da : AdditionalDependencyRel.t) : Prop :=
        forall pf n vs fs vs' fs',
          AdditionalDependencyRel.In (pf, (n, (vs, fs))) Da ->
          AdditionalDependencyRel.In (pf, (n, (vs', fs'))) Da ->
          vs = vs' /\ fs = fs'.

      (* Such an entry aliases the base requirement the reduction emits. *)
      Definition BaseIrredundant (Da : AdditionalDependencyRel.t)
          (R : PackageSet.t) (support : SupportRel.t) : Prop :=
        forall n v f,
          SupportRel.In ((n, v), f) support -> PackageSet.In (n, v) R ->
          ~ AdditionalDependencyRel.In
              (((n, v), f), (n, (VSet.singleton v, FSet.empty))) Da.

      Definition tryInvPkg (q : Reduced.Package.t) : option Package.t :=
        match q with
        | (ReducedN.Orig n, v) => Some (n, v)
        | _ => None
        end.

      Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
      Proof. intros [n v]; reflexivity. Qed.

      Lemma tryInvPkg_some : forall q p,
          tryInvPkg q = Some p -> embedPkg p = q.
      Proof.
        intros [[n | n f] v] p H; cbn in H; [| discriminate].
        injection H as <-; reflexivity.
      Qed.

      Module SOrp :=
        SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        SOrp.filterMap tryInvPkg R'.

      Lemma mem_liftReal : forall R' p,
          PackageSet.In p (liftReal R') <->
          Reduced.PackageSet.In (embedPkg p) R'.
      Proof.
        unfold liftReal.
        exact (SOrp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
                 tryInvPkg_some).
      Qed.

      Module SOrs :=
        SetOps Reduced.Package PackageF Reduced.PackageSet SupportRel.
      Definition liftSupport (R' : Reduced.PackageSet.t) : SupportRel.t :=
        SOrs.filterMap (fun q =>
            match q with
            | (ReducedN.FeaturePackage n f, v) => Some ((n, v), f)
            | _ => None
            end)
          R'.

      Lemma mem_liftSupport : forall R' n v f,
          SupportRel.In ((n, v), f) (liftSupport R') <->
          Reduced.PackageSet.In (ReducedN.FeaturePackage n f, v) R'.
      Proof.
        intros R' n v f; unfold liftSupport; rewrite SOrs.mem_filterMap.
        split.
        - intros [[[n' | n' f'] v'] [H E]]; cbn beta iota in E;
            [discriminate |].
          injection E as -> -> ->; exact H.
        - intro H; exists (ReducedN.FeaturePackage n f, v).
          split; [exact H | reflexivity].
      Qed.

      Module SOtv := SetOps V V Reduced.VSet VSet.
      Definition liftVS (ws : Reduced.VSet.t) : VSet.t :=
        SOtv.map (fun v => v) ws.

      Lemma liftVS_embedVS : forall vs, liftVS (embedVS vs) = vs.
      Proof.
        intro vs; apply VSet.ext; intro v; unfold liftVS.
        rewrite SOtv.mem_map; split.
        - intros [w [Hw ->]]; exact (proj1 (mem_embedVS vs w) Hw).
        - intro Hv; exists v.
          split; [exact (proj2 (mem_embedVS vs v) Hv) | reflexivity].
      Qed.

      Lemma liftVS_singleton : forall v,
          liftVS (Reduced.VSet.singleton v) = VSet.singleton v.
      Proof.
        intro v; apply VSet.ext; intro u; unfold liftVS.
        rewrite SOtv.mem_map, SOtv.singleton_in; split.
        - intros [w [Hw ->]]; exact (proj1 (SOvt.singleton_in v w) Hw).
        - intros ->; exists v.
          split; [apply SOvt.singleton_in | ]; reflexivity.
      Qed.

      Module DependencyEltFacts := UOTCompareFacts Reduced.DependencyElt.
      Module SOdf := SetOps Reduced.DependencyElt F Reduced.DependencyRel FSet.
      Definition gatherFs (D' : Reduced.DependencyRel.t)
          (q : Reduced.Package.t) (m : N.t) (ws : Reduced.VSet.t) : FSet.t :=
        SOdf.filterMap (fun y =>
            match y with
            | (_, (ReducedN.FeaturePackage _ f, _)) =>
                match Reduced.DependencyElt.compare y
                        (q, (ReducedN.FeaturePackage m f, ws)) with
                | Eq => Some f
                | _ => None
                end
            | _ => None
            end)
          D'.

      Lemma mem_gatherFs : forall D' q m ws f,
          FSet.In f (gatherFs D' q m ws) <->
          Reduced.DependencyRel.In (q, (ReducedN.FeaturePackage m f, ws)) D'.
      Proof.
        intros D' q m ws f; unfold gatherFs; rewrite SOdf.mem_filterMap.
        split.
        - intros [[q' [[m' | m' f'] ws']] [Hy E]]; cbn beta iota in E;
            [discriminate |].
          destruct (Reduced.DependencyElt.compare _ _) eqn:C;
            try discriminate.
          apply DependencyEltFacts.compare_eq_iff in C.
          injection E as <-; rewrite <- C; exact Hy.
        - intro H; exists (q, (ReducedN.FeaturePackage m f, ws)).
          split; [exact H | cbn beta iota].
          assert (C : Reduced.DependencyElt.compare
                        (q, (ReducedN.FeaturePackage m f, ws))
                        (q, (ReducedN.FeaturePackage m f, ws)) = Eq)
            by (apply DependencyEltFacts.compare_eq_iff; reflexivity).
          rewrite C; reflexivity.
      Qed.

      Lemma nonempty_of_mem : forall fs f,
          FSet.In f fs -> FSet.is_empty fs = false.
      Proof.
        intros fs f Hf; destruct (FSet.is_empty fs) eqn:E; [| reflexivity].
        apply FSet.is_empty_iff in E; subst fs.
        destruct (FSet.empty_spec Hf).
      Qed.

      Lemma gatherFs_orig : forall I n v m vs fs,
          ParameterisedFunctionalInName (inst_depsF I) ->
          ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
            (inst_depsF I) ->
          gatherFs (reduceDeps I) (ReducedN.Orig n, v) m (embedVS vs) = fs.
      Proof.
        intros I n v m vs fs Hfn Hd; apply FSet.ext; intro f.
        rewrite mem_gatherFs, mem_reduceDeps; split.
        - intro H; inversion H as [| | n0 v0 m0 vs0 fs0 f0 Hd0 _ Hf0 | |];
            subst.
          destruct (Hfn _ _ _ _ _ _ Hd0 Hd) as [_ <-]; exact Hf0.
        - intro Hf; eapply EdgeParameterisedFeaturePackage;
            [exact Hd | exact (nonempty_of_mem _ _ Hf) | exact Hf].
      Qed.

      Lemma gatherFs_featurePackage : forall I n v f m vs fs,
          AdditionalFunctionalInName (inst_depsA I) ->
          AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
            (inst_depsA I) ->
          gatherFs (reduceDeps I) (ReducedN.FeaturePackage n f, v) m
            (embedVS vs)
          = fs.
      Proof.
        intros I n v f m vs fs Hfn Hd; apply FSet.ext; intro f'.
        rewrite mem_gatherFs, mem_reduceDeps; split.
        - intro H;
            inversion H as [| | | | n0 v0 f0 m0 vs0 fs0 f1 Hd0 _ Hf1];
            subst.
          destruct (Hfn _ _ _ _ _ _ Hd0 Hd) as [_ <-]; exact Hf1.
        - intro Hf; eapply EdgeAdditionalFeaturePackage;
            [exact Hd | exact (nonempty_of_mem _ _ Hf) | exact Hf].
      Qed.

      Module SOfl :=
        SetOps Reduced.DependencyElt ParameterisedDependencyElt
          Reduced.DependencyRel ParameterisedDependencyRel.
      Definition liftDepsF (D' : Reduced.DependencyRel.t)
          : ParameterisedDependencyRel.t :=
        SOfl.filterMap (fun '(q, (h, ws)) =>
            match q, h with
            | (ReducedN.Orig n, v), ReducedN.Orig m =>
                Some ((n, v), (m, (liftVS ws, FSet.empty)))
            | (ReducedN.Orig n, v), ReducedN.FeaturePackage m _ =>
                Some ((n, v), (m, (liftVS ws, gatherFs D' q m ws)))
            | _, _ => None
            end)
          D'.

      Module SOal :=
        SetOps Reduced.DependencyElt AdditionalDependencyElt
          Reduced.DependencyRel AdditionalDependencyRel.
      Definition liftDepsARaw (D' : Reduced.DependencyRel.t)
          : AdditionalDependencyRel.t :=
        SOal.filterMap (fun '(q, (h, ws)) =>
            match q, h with
            | (ReducedN.FeaturePackage n f, v), ReducedN.Orig m =>
                Some (((n, v), f), (m, (liftVS ws, FSet.empty)))
            | (ReducedN.FeaturePackage n f, v), ReducedN.FeaturePackage m _ =>
                Some (((n, v), f), (m, (liftVS ws, gatherFs D' q m ws)))
            | _, _ => None
            end)
          D'.

      Module SOsa :=
        SetOps PackageF AdditionalDependencyElt SupportRel
          AdditionalDependencyRel.
      Definition baseDeps (R : PackageSet.t) (support : SupportRel.t)
          : AdditionalDependencyRel.t :=
        SOsa.filterMap (fun '((n, v), f) =>
            if PackageSet.mem (n, v) R
            then Some (((n, v), f), (n, (VSet.singleton v, FSet.empty)))
            else None)
          support.

      Lemma mem_baseDeps : forall R support x,
          AdditionalDependencyRel.In x (baseDeps R support) <->
          exists n v f, SupportRel.In ((n, v), f) support /\
            PackageSet.In (n, v) R /\
            x = (((n, v), f), (n, (VSet.singleton v, FSet.empty))).
      Proof.
        intros R support x; unfold baseDeps; rewrite SOsa.mem_filterMap.
        split.
        - intros [[[n v] f] [Hs Hx]]; cbn beta iota in Hx.
          destruct (PackageSet.mem (n, v) R) eqn:Em; [| discriminate].
          injection Hx as <-; apply PackageSet.mem_spec in Em.
          exists n, v, f; auto.
        - intros (n & v & f & Hs & HR & ->); exists ((n, v), f).
          split; [exact Hs | cbn beta iota].
          apply PackageSet.mem_spec in HR; rewrite HR; reflexivity.
      Qed.

      Definition liftDepsA (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) : AdditionalDependencyRel.t :=
        AdditionalDependencyRel.diff (liftDepsARaw D')
          (baseDeps (liftReal R') (liftSupport R')).

      Definition lift (r : Package.t) (I' : Reduced.Inst) : Inst :=
        {| inst_real := liftReal (Reduced.inst_real I')
         ; inst_support := liftSupport (Reduced.inst_real I')
         ; inst_depsF := liftDepsF (Reduced.inst_deps I')
         ; inst_depsA := liftDepsA (Reduced.inst_real I') (Reduced.inst_deps I')
         ; inst_root := r |}.

      Theorem liftReal_reduceReal : forall I,
          liftReal (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intros [n v].
        rewrite mem_liftReal; exact (mem_reduceReal_orig I n v).
      Qed.

      Theorem liftSupport_reduceReal : forall I,
          liftSupport (reduceReal I) =
          SupportRel.filter (fun '(p, _) => PackageSet.mem p (inst_real I))
            (inst_support I).
      Proof.
        intro I; apply SupportRel.ext; intros [[n v] f].
        rewrite mem_liftSupport, mem_reduceReal_featurePackage,
          SupportRel.filter_spec'; cbn beta iota.
        rewrite PackageSet.mem_spec; reflexivity.
      Qed.

      Theorem liftSupport_reduceReal_grounded : forall I,
          GroundedIn (inst_support I) (inst_real I) ->
          liftSupport (reduceReal I) = inst_support I.
      Proof.
        intros I Hg; apply SupportRel.ext; intros [[n v] f].
        rewrite mem_liftSupport, mem_reduceReal_featurePackage; split;
          [intros [Hs _]; exact Hs | intro Hs; split; [exact Hs |]].
        exact (Hg _ _ Hs).
      Qed.

      Theorem liftDepsF_reduceDeps : forall I,
          ParameterisedFunctionalInName (inst_depsF I) ->
          liftDepsF (reduceDeps I) = inst_depsF I.
      Proof.
        intros I Hfn; apply ParameterisedDependencyRel.ext.
        intros [[n v] [m [vs fs]]]; unfold liftDepsF.
        rewrite SOfl.mem_filterMap; split.
        - intros [[[[n' | n' f'] v'] [[m' | m' f''] ws]] [Hy E]];
            cbn beta iota in E; try discriminate;
            injection E as <- <- <- <- <-; apply mem_reduceDeps in Hy.
          + inversion Hy as [| n0 v0 m0 vs0 Hd0 | | |]; subst.
            rewrite liftVS_embedVS; exact Hd0.
          + inversion Hy as [| | n0 v0 m0 vs0 fs0 f0 Hd0 _ _ | |]; subst.
            rewrite liftVS_embedVS; erewrite (gatherFs_orig I) by eassumption.
            exact Hd0.
        - intro Hd; destruct (FSet.is_empty fs) eqn:E.
          + apply FSet.is_empty_iff in E; subst fs.
            exists ((ReducedN.Orig n, v), (ReducedN.Orig m, embedVS vs)); split;
              [apply mem_reduceDeps, EdgeParameterisedOrig; exact Hd |].
            cbn beta iota; rewrite liftVS_embedVS; reflexivity.
          + destruct (FSet.choose_nonempty _ E) as [f Hf].
            exists ((ReducedN.Orig n, v),
                    (ReducedN.FeaturePackage m f, embedVS vs));
              split;
              [apply mem_reduceDeps;
                 eapply EdgeParameterisedFeaturePackage; eassumption |].
            cbn beta iota.
            rewrite liftVS_embedVS; erewrite (gatherFs_orig I) by eassumption.
            reflexivity.
      Qed.

      Theorem liftDepsARaw_reduceDeps : forall I,
          AdditionalFunctionalInName (inst_depsA I) ->
          liftDepsARaw (reduceDeps I) =
          AdditionalDependencyRel.union (inst_depsA I)
            (baseDeps (inst_real I) (inst_support I)).
      Proof.
        intros I Hfn; apply AdditionalDependencyRel.ext.
        intros [[[n v] f] [m [vs fs]]]; unfold liftDepsARaw.
        rewrite SOal.mem_filterMap, AdditionalDependencyRel.union_spec,
          mem_baseDeps; split.
        - intros [[[[n' | n' f'] v'] [[m' | m' f''] ws]] [Hy E]];
            cbn beta iota in E; try discriminate;
            injection E as <- <- <- <- <- <-; apply mem_reduceDeps in Hy.
          + inversion Hy as [n0 v0 f0 Hs HR | | | n0 v0 f0 m0 vs0 Hd0 |];
              subst.
            * right; do 3 eexists; split; [exact Hs |].
              split; [exact HR | rewrite liftVS_singleton; reflexivity].
            * left; rewrite liftVS_embedVS; exact Hd0.
          + inversion Hy as [| | | | n0 v0 f0 m0 vs0 fs0 f1 Hd0 _ _]; subst.
            left; rewrite liftVS_embedVS;
              erewrite (gatherFs_featurePackage I) by eassumption.
            exact Hd0.
        - intros [Hd | (n0 & v0 & f0 & Hs & HR & E)].
          + destruct (FSet.is_empty fs) eqn:E.
            * apply FSet.is_empty_iff in E; subst fs.
              exists ((ReducedN.FeaturePackage n f, v),
                      (ReducedN.Orig m, embedVS vs)); split;
                [apply mem_reduceDeps, EdgeAdditionalOrig; exact Hd |].
              cbn beta iota; rewrite liftVS_embedVS; reflexivity.
            * destruct (FSet.choose_nonempty _ E) as [f' Hf'].
              exists ((ReducedN.FeaturePackage n f, v),
                      (ReducedN.FeaturePackage m f', embedVS vs)); split;
                [apply mem_reduceDeps;
                   eapply EdgeAdditionalFeaturePackage; eassumption |].
              cbn beta iota; rewrite liftVS_embedVS;
                erewrite (gatherFs_featurePackage I) by eassumption.
              reflexivity.
          + injection E as -> -> -> -> -> ->.
            exists ((ReducedN.FeaturePackage n0 f0, v0),
                    (ReducedN.Orig n0, Reduced.VSet.singleton v0)); split;
              [apply mem_reduceDeps, EdgeSupport; assumption |].
            cbn beta iota; rewrite liftVS_singleton; reflexivity.
      Qed.

      Lemma baseDeps_liftSupport : forall I,
          baseDeps (inst_real I) (liftSupport (reduceReal I)) =
          baseDeps (inst_real I) (inst_support I).
      Proof.
        intro I; apply AdditionalDependencyRel.ext; intro x.
        rewrite !mem_baseDeps; split;
          intros (n & v & f & Hs & HR & ->); exists n, v, f;
          (split; [| split; [exact HR | reflexivity]]).
        - rewrite mem_liftSupport, mem_reduceReal_featurePackage in Hs.
          exact (proj1 Hs).
        - rewrite mem_liftSupport, mem_reduceReal_featurePackage.
          split; [exact Hs | exact HR].
      Qed.

      Theorem liftDepsA_reduceDeps : forall I,
          AdditionalFunctionalInName (inst_depsA I) ->
          BaseIrredundant (inst_depsA I) (inst_real I) (inst_support I) ->
          liftDepsA (reduceReal I) (reduceDeps I) = inst_depsA I.
      Proof.
        intros I Hfn Hirr; unfold liftDepsA.
        rewrite (liftDepsARaw_reduceDeps I Hfn),
          liftReal_reduceReal, baseDeps_liftSupport.
        apply AdditionalDependencyRel.ext; intro x.
        rewrite AdditionalDependencyRel.diff_spec,
          AdditionalDependencyRel.union_spec; split.
        - intros [[H | H] Hn]; [exact H | contradiction].
        - intro H; split; [left; exact H |].
          intro Hb; apply mem_baseDeps in Hb.
          destruct Hb as (n & v & f & Hs & HR & ->).
          exact (Hirr _ _ _ Hs HR H).
      Qed.

      Definition restrictSupport (R : PackageSet.t) (support : SupportRel.t)
          : SupportRel.t :=
        SupportRel.filter (fun '(p, _) => PackageSet.mem p R) support.

      Lemma mem_restrictSupport : forall R support n v f,
          SupportRel.In ((n, v), f) (restrictSupport R support) <->
          SupportRel.In ((n, v), f) support /\ PackageSet.In (n, v) R.
      Proof.
        intros R support n v f; unfold restrictSupport.
        rewrite SupportRel.filter_spec'; cbn beta iota.
        rewrite PackageSet.mem_spec; reflexivity.
      Qed.

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_support := restrictSupport (inst_real I) (inst_support I)
         ; inst_depsF := inst_depsF I
         ; inst_depsA :=
             AdditionalDependencyRel.diff (inst_depsA I)
               (baseDeps (inst_real I) (inst_support I))
         ; inst_root := inst_root I |}.

      Theorem feature_lift_round_trip : forall I,
          ParameterisedFunctionalInName (inst_depsF I) ->
          AdditionalFunctionalInName (inst_depsA I) ->
          lift (inst_root I) (reduce I) = normalForm I.
      Proof.
        intros I Hf Ha; unfold lift, reduce, liftDepsA, normalForm.
        cbn [Reduced.inst_real Reduced.inst_deps].
        rewrite liftReal_reduceReal, baseDeps_liftSupport,
          liftSupport_reduceReal, liftDepsF_reduceDeps,
          liftDepsARaw_reduceDeps by assumption.
        destruct I as [R support Df Da r];
          cbn [inst_real inst_support inst_depsF inst_depsA inst_root].
        assert (E : AdditionalDependencyRel.diff
                      (AdditionalDependencyRel.union Da (baseDeps R support))
                      (baseDeps R support) =
                    AdditionalDependencyRel.diff Da (baseDeps R support)).
        { apply AdditionalDependencyRel.ext; intro x.
          rewrite !AdditionalDependencyRel.diff_spec,
            AdditionalDependencyRel.union_spec; tauto. }
        rewrite E; reflexivity.
      Qed.

      Theorem feature_lift_reduce_id : forall I,
          GroundedIn (inst_support I) (inst_real I) ->
          BaseIrredundant (inst_depsA I) (inst_real I) (inst_support I) ->
          normalForm I = I.
      Proof.
        intros [R support Df Da r] Hg Hirr; unfold normalForm.
        cbn [inst_real inst_support inst_depsF inst_depsA inst_root] in *.
        assert (restrictSupport R support = support) as ->.
        { apply SupportRel.ext; intros [[n v] f].
          rewrite mem_restrictSupport; split; [tauto |].
          intro Hs; exact (conj Hs (Hg _ _ Hs)). }
        assert (AdditionalDependencyRel.diff Da (baseDeps R support) = Da)
          as ->.
        { apply AdditionalDependencyRel.ext; intro x.
          rewrite AdditionalDependencyRel.diff_spec; split; [tauto |].
          intro H; split; [exact H |].
          intro Hb; apply mem_baseDeps in Hb.
          destruct Hb as (n & v & f & Hs & HR & ->).
          exact (Hirr _ _ _ Hs HR H). }
        reflexivity.
      Qed.

      Lemma embedVS_singleton : forall v,
          embedVS (VSet.singleton v) = Reduced.VSet.singleton v.
      Proof.
        intro v; apply Reduced.VSet.ext; intro u.
        rewrite mem_embedVS, VSet.singleton_spec, Reduced.VSet.singleton_spec.
        reflexivity.
      Qed.

      Theorem feature_reduce_lift_reduce : forall I,
          reduceReal (normalForm I) = reduceReal I /\
          reduceDeps (normalForm I) = reduceDeps I.
      Proof.
        intros [R support Df Da r]; split.
        - apply Reduced.PackageSet.ext; intro q; rewrite !mem_reduceReal.
          cbn [normalForm inst_real inst_support].
          split; (intros [H | (n & v & f & Hs & HR & ->)];
                  [left; exact H | right; exists n, v, f]).
          + apply mem_restrictSupport in Hs; destruct Hs as [Hs _]; auto.
          + rewrite mem_restrictSupport; auto.
        - apply Reduced.DependencyRel.ext; intro y; rewrite !mem_reduceDeps.
          split; destruct 1 as [n v f Hs HR | n v m vs Hd
                               | n v m vs fs f' Hd E Hf
                               | n v f m vs Hd | n v f m vs fs f' Hd E Hf];
            cbn [normalForm inst_real inst_support inst_depsF inst_depsA]
              in *.
          + apply mem_restrictSupport in Hs.
            apply EdgeSupport; apply Hs.
          + apply EdgeParameterisedOrig; exact Hd.
          + eapply EdgeParameterisedFeaturePackage; eassumption.
          + apply AdditionalDependencyRel.diff_spec in Hd.
            apply EdgeAdditionalOrig; exact (proj1 Hd).
          + apply AdditionalDependencyRel.diff_spec in Hd.
            eapply EdgeAdditionalFeaturePackage;
              [exact (proj1 Hd) | exact E | exact Hf].
          + apply EdgeSupport; cbn [inst_real inst_support];
              [apply mem_restrictSupport; auto | exact HR].
          + apply EdgeParameterisedOrig; exact Hd.
          + eapply EdgeParameterisedFeaturePackage; eassumption.
          + destruct (AdditionalDependencyRel.mem
                        (((n, v), f), (m, (vs, FSet.empty)))
                        (baseDeps R support)) eqn:Hb.
            * apply AdditionalDependencyRel.mem_spec, mem_baseDeps in Hb.
              destruct Hb as (n0 & v0 & f0 & Hs & HR & E).
              injection E; intros; subst.
              rewrite embedVS_singleton.
              apply EdgeSupport; cbn [inst_real inst_support];
                [apply mem_restrictSupport; auto | exact HR].
            * apply EdgeAdditionalOrig; cbn [inst_depsA].
              apply AdditionalDependencyRel.diff_spec.
              split; [exact Hd |].
              rewrite <- AdditionalDependencyRel.mem_spec.
              exact (fun Hm => diff_false_true (eq_trans (eq_sym Hb) Hm)).
          + eapply EdgeAdditionalFeaturePackage; [| exact E | exact Hf].
            cbn [inst_depsA].
            apply AdditionalDependencyRel.diff_spec; split; [exact Hd |].
            intro Hb; apply mem_baseDeps in Hb.
            destruct Hb as (n0 & v0 & f0 & _ & _ & E').
            injection E'; intros; subst.
            assert (FSet.is_empty FSet.empty = true)
              by (apply FSet.is_empty_iff; reflexivity).
            congruence.
      Qed.

      Theorem feature_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intro I; apply feature_lift_reduce_id;
          cbn [normalForm inst_real inst_support inst_depsA].
        - intros [n v] f Hs; apply mem_restrictSupport in Hs; exact (proj2 Hs).
        - intros n v f Hs HR Hd.
          apply AdditionalDependencyRel.diff_spec in Hd; apply (proj2 Hd).
          apply mem_baseDeps; exists n, v, f; split; [| auto].
          apply mem_restrictSupport in Hs; exact (proj1 Hs).
      Qed.

      Theorem feature_lift_resolutions : forall I S,
          IsResolution (normalForm I) S <-> IsResolution I S.
      Proof.
        intros [R support Df Da r] S; split;
          intros [Hsub Hroot Hpc Hac Hfu Hvu Hsm];
          cbn [normalForm inst_real inst_support inst_depsF inst_depsA
            inst_root] in *;
          constructor;
          cbn [normalForm inst_real inst_support inst_depsF inst_depsA
            inst_root];
          try assumption.
        - intros p fs_p Hp f Hf n vs fs Hd.
          destruct (AdditionalDependencyRel.mem ((p, f), (n, (vs, fs)))
                      (baseDeps R support)) eqn:Hb.
          + apply AdditionalDependencyRel.mem_spec, mem_baseDeps in Hb.
            destruct Hb as (n0 & v0 & f0 & _ & _ & E).
            injection E; intros; subst.
            exists v0; split; [apply VSet.singleton_spec; reflexivity |].
            exists fs_p; split; [| exact Hp].
            intros x Hx; destruct (FSet.empty_spec Hx).
          + apply (Hac p fs_p Hp f Hf n vs fs).
            apply AdditionalDependencyRel.diff_spec; split; [exact Hd |].
            rewrite <- AdditionalDependencyRel.mem_spec, Hb; discriminate.
        - intros [n v] fs f Hp Hf.
          apply (Hsm _ _ _ Hp), mem_restrictSupport in Hf; exact (proj1 Hf).
        - intros p fs_p Hp f Hf n vs fs Hd.
          apply AdditionalDependencyRel.diff_spec in Hd.
          exact (Hac p fs_p Hp f Hf n vs fs (proj1 Hd)).
        - intros [n v] fs f Hp Hf.
          apply mem_restrictSupport; split; [exact (Hsm _ _ _ Hp Hf) |].
          exact (Hsub _ _ Hp).
      Qed.
    End Lifting.
  End Reduction.

  (* Merging normalises an instance to one dependency per depender and
     name: the version sets intersect and the feature sets unite.  One
     version and one feature set of a name meet them all, so resolutions
     are kept. *)
  Module Merge.
    (* Both dependency relations, keyed by a package or a package's
       feature. *)
    Module On (K : UsualOrderedType)
        (E : UsualOrderedType with Definition t := (K.t * Dependee.t)%type)
        (R : SetsOn E).
      Module RS := SetSpecs E R.
      Module SOv := SetOps E V R VSet.
      Module SOf := SetOps E F R FSet.
      Module SOe := SetOps E E R R.

      Definition mergedVS (D : R.t) (k : K.t) (n : N.t) : VSet.t :=
        VSet.filter (fun v => R.for_all (fun '(k', (m, (vs, _))) =>
            if K.eq_dec k' k
            then if N.eq_dec m n then VSet.mem v vs else true
            else true) D)
          (SOv.unionMap (fun '(k', (m, (vs, _))) =>
             if K.eq_dec k' k
             then if N.eq_dec m n then vs else VSet.empty
             else VSet.empty) D).

      Definition mergedFS (D : R.t) (k : K.t) (n : N.t) : FSet.t :=
        SOf.unionMap (fun '(k', (m, (_, fs))) =>
            if K.eq_dec k' k
            then if N.eq_dec m n then fs else FSet.empty
            else FSet.empty) D.

      Definition merge (D : R.t) : R.t :=
        SOe.map (fun '(k, (n, _)) => (k, (n, (mergedVS D k n, mergedFS D k n))))
          D.

      Lemma mem_mergedVS : forall D k n v,
          VSet.In v (mergedVS D k n) <->
          (exists vs fs, R.In (k, (n, (vs, fs))) D) /\
          (forall vs fs, R.In (k, (n, (vs, fs))) D -> VSet.In v vs).
      Proof.
        intros D k n v; unfold mergedVS.
        rewrite VSet.filter_spec', SOv.mem_unionMap, RS.for_all_spec'.
        split.
        - intros [[[k' [m [vs fs]]] [Hd Hv]] Hall]; cbn beta iota in Hv.
          destruct (K.eq_dec k' k) as [-> | _];
            [| destruct (VSet.empty_spec Hv)].
          destruct (N.eq_dec m n) as [-> | _];
            [| destruct (VSet.empty_spec Hv)].
          split; [exists vs, fs; exact Hd |].
          intros vs' fs' Hd'; specialize (Hall _ Hd'); cbn beta iota in Hall.
          rewrite !dec_refl in Hall; apply VSet.mem_spec; exact Hall.
        - intros [[vs [fs Hd]] Hall]; split.
          + exists (k, (n, (vs, fs))); split; [exact Hd | cbn beta iota].
            rewrite !dec_refl; exact (Hall _ _ Hd).
          + intros [k' [m [vs' fs']]] Hd'; cbn beta iota.
            destruct (K.eq_dec k' k) as [-> | _]; [| reflexivity].
            destruct (N.eq_dec m n) as [-> | _]; [| reflexivity].
            apply VSet.mem_spec; exact (Hall _ _ Hd').
      Qed.

      Lemma mem_mergedFS : forall D k n f,
          FSet.In f (mergedFS D k n) <->
          exists vs fs, R.In (k, (n, (vs, fs))) D /\ FSet.In f fs.
      Proof.
        intros D k n f; unfold mergedFS; rewrite SOf.mem_unionMap; split.
        - intros [[k' [m [vs fs]]] [Hd Hf]]; cbn beta iota in Hf.
          destruct (K.eq_dec k' k) as [-> | _];
            [| destruct (FSet.empty_spec Hf)].
          destruct (N.eq_dec m n) as [-> | _];
            [| destruct (FSet.empty_spec Hf)].
          exists vs, fs; split; assumption.
        - intros [vs [fs [Hd Hf]]]; exists (k, (n, (vs, fs))).
          split; [exact Hd | cbn beta iota].
          rewrite !dec_refl; exact Hf.
      Qed.

      Lemma mem_merge : forall D k n vs fs,
          R.In (k, (n, (vs, fs))) (merge D) <->
          (exists vs0 fs0, R.In (k, (n, (vs0, fs0))) D) /\
          vs = mergedVS D k n /\ fs = mergedFS D k n.
      Proof.
        intros D k n vs fs; unfold merge; rewrite SOe.mem_map; split.
        - intros [[k' [m [vs0 fs0]]] [Hd E]]; cbn beta iota in E.
          injection E; intros; subst.
          split; [exists vs0, fs0; exact Hd | split; reflexivity].
        - intros [[vs0 [fs0 Hd]] [-> ->]].
          exists (k, (n, (vs0, fs0))); split; [exact Hd | reflexivity].
      Qed.

      Lemma merge_functional : forall D k n vs fs vs' fs',
          R.In (k, (n, (vs, fs))) (merge D) ->
          R.In (k, (n, (vs', fs'))) (merge D) -> vs = vs' /\ fs = fs'.
      Proof.
        intros D k n vs fs vs' fs' H H'.
        apply mem_merge in H, H'.
        destruct H as [_ [-> ->]], H' as [_ [-> ->]]; split; reflexivity.
      Qed.

      (* A depender's dependencies are met exactly when its merged ones
         are, given that P with T picks one version and feature set of a
         name. *)
      Lemma closure_merge : forall D k (P : N.t -> V.t -> FSet.t -> Prop)
          (T : N.t -> V.t -> Prop),
          (forall n v v' fs fs', P n v fs -> T n v -> P n v' fs' -> T n v' ->
             v = v' /\ fs = fs') ->
          (forall n vs fs, R.In (k, (n, (vs, fs))) (merge D) ->
             exists v, VSet.In v vs /\
               (exists fs', FSet.Subset fs fs' /\ P n v fs') /\ T n v) <->
          (forall n vs fs, R.In (k, (n, (vs, fs))) D ->
             exists v, VSet.In v vs /\
               (exists fs', FSet.Subset fs fs' /\ P n v fs') /\ T n v).
      Proof.
        intros D k P T Hu; split; intros H n vs fs Hd.
        - assert (Hm : R.In (k, (n, (mergedVS D k n, mergedFS D k n)))
                         (merge D))
            by (apply mem_merge; split; [exists vs, fs; exact Hd |];
                split; reflexivity).
          destruct (H n _ _ Hm) as [v [Hv [[fs' [Hs HP]] HT]]].
          exists v; split; [exact (proj2 (proj1 (mem_mergedVS _ _ _ _) Hv)
                                     vs fs Hd) |].
          split; [| exact HT]; exists fs'; split; [| exact HP].
          intros f Hf; apply Hs, mem_mergedFS; exists vs, fs; auto.
        - apply mem_merge in Hd; destruct Hd as [[vs0 [fs0 H0]] [-> ->]].
          destruct (H n vs0 fs0 H0) as [v [_ [[fs' [_ HP]] HT]]].
          exists v; split; [| split; [exists fs'; split; [| exact HP] |
                                       exact HT]].
          + apply mem_mergedVS; split; [exists vs0, fs0; exact H0 |].
            intros vs1 fs1 H1.
            destruct (H n vs1 fs1 H1) as [v1 [Hv1 [[fs1' [_ HP1]] HT1]]].
            destruct (Hu _ _ _ _ _ HP1 HT1 HP HT) as [<- _]; exact Hv1.
          + intros f Hf; apply mem_mergedFS in Hf.
            destruct Hf as [vs1 [fs1 [H1 Hf1]]].
            destruct (H n vs1 fs1 H1) as [v1 [_ [[fs1' [Hs1 HP1]] HT1]]].
            destruct (Hu _ _ _ _ _ HP1 HT1 HP HT) as [_ <-].
            exact (Hs1 f Hf1).
      Qed.
    End On.

    Module Param :=
      On Package ParameterisedDependencyElt ParameterisedDependencyRel.
    Module Addl := On PackageF AdditionalDependencyElt AdditionalDependencyRel.

    Definition merge (I : Inst) : Inst :=
      MkInst (inst_real I) (inst_support I) (Param.merge (inst_depsF I))
        (Addl.merge (inst_depsA I)) (inst_root I).

    Theorem merge_functionalInName : forall I,
        Reduction.Lifting.ParameterisedFunctionalInName
          (inst_depsF (merge I)) /\
        Reduction.Lifting.AdditionalFunctionalInName (inst_depsA (merge I)).
    Proof.
      intro I; split; intros k n vs fs vs' fs'.
      - exact (Param.merge_functional (inst_depsF I) k n vs fs vs' fs').
      - exact (Addl.merge_functional (inst_depsA I) k n vs fs vs' fs').
    Qed.

    (* Feature's closures, as closure_merge reads them. *)
    Lemma closure_iff : forall (Q : N.t -> VSet.t -> FSet.t -> Prop)
        (S : FeaturedSet.t),
        (forall n vs fs, Q n vs fs ->
           exists v, VSet.In v vs /\
             exists fs', FSet.Subset fs fs' /\ FeaturedSet.In ((n, v), fs') S)
        <->
        (forall n vs fs, Q n vs fs ->
           exists v, VSet.In v vs /\
             (exists fs', FSet.Subset fs fs' /\
                FeaturedSet.In ((n, v), fs') S) /\ True).
    Proof.
      intros Q S; split; intros H n vs fs Hq;
        destruct (H n vs fs Hq) as [v [Hv Hf]]; exists v; split; auto.
      exact (proj1 Hf).
    Qed.

    Theorem merge_resolution_iff : forall I S,
        IsResolution (merge I) S <-> IsResolution I S.
    Proof.
      intros [R sup Df Da r] S; unfold merge;
        cbn [inst_real inst_support inst_depsF inst_depsA inst_root].
      split; intros [Hsub Hroot Hpar Hadd Hfu Hvu Hsup];
        (assert (Hu : forall n v v' fs fs',
                   FeaturedSet.In ((n, v), fs) S -> True ->
                   FeaturedSet.In ((n, v'), fs') S -> True ->
                   v = v' /\ fs = fs')
           by (intros n v v' fs fs' H _ H' _;
               exact (conj (Hvu _ _ _ _ _ H H') (Hfu _ _ _ _ _ H H'))));
        constructor; cbn [inst_real inst_support inst_depsF inst_depsA
                          inst_root]; try assumption.
      - intros p fs_p Hp; apply closure_iff.
        refine (proj1 (Param.closure_merge Df p
                         (fun n v fs => FeaturedSet.In ((n, v), fs) S)
                         (fun _ _ => True) Hu) _).
        cbv beta; apply closure_iff; exact (Hpar p fs_p Hp).
      - intros p fs_p Hp f Hf; apply closure_iff.
        refine (proj1 (Addl.closure_merge Da (p, f)
                         (fun n v fs => FeaturedSet.In ((n, v), fs) S)
                         (fun _ _ => True) Hu) _).
        cbv beta; apply closure_iff; exact (Hadd p fs_p Hp f Hf).
      - intros p fs_p Hp; apply closure_iff.
        refine (proj2 (Param.closure_merge Df p
                         (fun n v fs => FeaturedSet.In ((n, v), fs) S)
                         (fun _ _ => True) Hu) _).
        cbv beta; apply closure_iff; exact (Hpar p fs_p Hp).
      - intros p fs_p Hp f Hf; apply closure_iff.
        refine (proj2 (Addl.closure_merge Da (p, f)
                         (fun n v fs => FeaturedSet.In ((n, v), fs) S)
                         (fun _ _ => True) Hu) _).
        cbv beta; apply closure_iff; exact (Hadd p fs_p Hp f Hf).
    Qed.
  End Merge.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := FeaturedSet.t.
    Definition IsResolution := IsResolution.
    Definition SoundnessHyp (I : Inst) :=
      forall f, ~ SupportRel.In (inst_root I, f) (inst_support I).
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) := Reduction.featureResolution.
    Definition encode (_ : Inst) := Reduction.coreResolution.
    Definition soundness I S (H : SoundnessHyp I) :=
      Reduction.feature_soundness I S H.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.feature_completeness I S.
  End AsReduction.

  Module AsLift
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := Package.t.
    Definition liftInput := inst_root.
    Definition RoundTripHyp (I : Inst) :=
      (forall f, ~ SupportRel.In (inst_root I, f) (inst_support I)) /\
      L.ParameterisedFunctionalInName (inst_depsF I) /\
      L.AdditionalFunctionalInName (inst_depsA I).
    Definition ResolutionsHyp (_ : Inst) (_ : FeaturedSet.t) := True.
    Definition lift := L.lift.
    Definition normalForm := L.normalForm.
    Definition lift_round_trip I (H : RoundTripHyp I) :=
      L.feature_lift_round_trip I (proj1 (proj2 H)) (proj2 (proj2 H)).
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      L.feature_lift_resolutions I S.
    Definition lift_idempotent := L.feature_lift_idempotent.
  End AsLift.
End Feature.
