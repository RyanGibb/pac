From Stdlib Require Import MSets.
From PackageCalculus Require Import Prelude Core Feature.

Create HintDb cmp_fconc.
Create Rewrite HintDb cmp_fconc.
Create HintDb fc_mem.

Module ConcurrentFeature (N V F G : UsualOrderedType).
  Module Feature := Feature N V F.
  Module Source := Feature.Source.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Module ParentElt := PairUOT Package Package.
  Module ParentRel := FSetUOT ParentElt.

  Record IsResolution
      (R : PackageSet.t) (support : Feature.SupportRel.t)
      (Df : Feature.ParameterisedDependencyRel.t)
        (Da : Feature.AdditionalDependencyRel.t)
      (g : V.t -> G.t) (r : Package.t)
      (S : Feature.FeaturedSet.t) (pi : ParentRel.t) : Prop :=
    { res_subset : forall p fs, Feature.FeaturedSet.In (p, fs) S ->
        PackageSet.In p R
    ; res_root_mem : Feature.FeaturedSet.In (r, Feature.FSet.empty) S
    ; res_parent_closure :
        (forall p fs_p, Feature.FeaturedSet.In (p, fs_p) S ->
         forall n vs fs,
           Feature.ParameterisedDependencyRel.In (p, (n, (vs, fs))) Df ->
         exists v, VSet.In v vs /\
           (exists fs', Feature.FSet.Subset fs fs' /\
              Feature.FeaturedSet.In ((n, v), fs') S) /\
           ParentRel.In ((n, v), p) pi) /\
        (forall p fs_p, Feature.FeaturedSet.In (p, fs_p) S ->
         forall f, Feature.FSet.In f fs_p ->
         forall n vs fs,
           Feature.AdditionalDependencyRel.In ((p, f), (n, (vs, fs))) Da ->
         exists v, VSet.In v vs /\
           (exists fs', Feature.FSet.Subset fs fs' /\
              Feature.FeaturedSet.In ((n, v), fs') S) /\
           ParentRel.In ((n, v), p) pi)
    ; res_pi_functional :
        forall n v v' p,
          ParentRel.In ((n, v), p) pi -> ParentRel.In ((n, v'), p) pi -> v = v'
    ; res_version_granularity :
        forall n v v' fs fs',
          Feature.FeaturedSet.In ((n, v), fs) S ->
          Feature.FeaturedSet.In ((n, v'), fs') S ->
          v <> v' -> g v <> g v'
    ; res_feature_unification :
        forall n v fs fs',
          Feature.FeaturedSet.In ((n, v), fs) S ->
          Feature.FeaturedSet.In ((n, v), fs') S -> fs = fs'
    ; res_support_mem :
        forall p fs f,
          Feature.FeaturedSet.In (p, fs) S -> Feature.FSet.In f fs ->
          Feature.SupportRel.In (p, f) support
    ; res_parent_subset :
        forall q p, ParentRel.In (q, p) pi ->
          (exists fs_q, Feature.FeaturedSet.In (q, fs_q) S) /\
          (exists fs_p, Feature.FeaturedSet.In (p, fs_p) S) }.

  Definition ParentDependency (Df : Feature.ParameterisedDependencyRel.t)
      (Da : Feature.AdditionalDependencyRel.t) (S : Feature.FeaturedSet.t)
        (pi : ParentRel.t)
      : Prop :=
    forall m u n v, ParentRel.In ((m, u), (n, v)) pi ->
      (exists vs fs,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df) \/
      (exists fs_p f vs fs, Feature.FeaturedSet.In ((n, v), fs_p) S /\
         Feature.FSet.In f fs_p /\
         Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da).

  Module Reduction.
    Module GranularOriginalName := PairUOT N G.
    Module GranularOriginalNameFacts := UOTCompareFacts GranularOriginalName.
    Module GranularFeaturePackageName := TripleUOT N F G.
    Module GranularFeaturePackageNameFacts :=
      UOTCompareFacts GranularFeaturePackageName.
    Module IntermediateName := TripleUOT N V N.
    Module IntermediateNameFacts := UOTCompareFacts IntermediateName.
    Module ParameterisedIntermediateNameTail := TripleUOT V N F.
    Module ParameterisedIntermediateName :=
      PairUOT N ParameterisedIntermediateNameTail.
    Module ParameterisedIntermediateNameFacts :=
      UOTCompareFacts ParameterisedIntermediateName.
    Module AdditionalIntermediateNameTail := TripleUOT F N F.
    Module AdditionalIntermediateName :=
      TripleUOT N V AdditionalIntermediateNameTail.
    Module AdditionalIntermediateNameFacts :=
      UOTCompareFacts AdditionalIntermediateName.
    #[local] Hint Rewrite GranularOriginalNameFacts.compare_eq_iff
      GranularFeaturePackageNameFacts.compare_eq_iff
      IntermediateNameFacts.compare_eq_iff
        ParameterisedIntermediateNameFacts.compare_eq_iff
      AdditionalIntermediateNameFacts.compare_eq_iff : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by GranularOriginalNameFacts.compare_antisym : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by GranularFeaturePackageNameFacts.compare_antisym : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by IntermediateNameFacts.compare_antisym : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by ParameterisedIntermediateNameFacts.compare_antisym : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by AdditionalIntermediateNameFacts.compare_antisym : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by GranularOriginalNameFacts.compare_lt_trans : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by GranularFeaturePackageNameFacts.compare_lt_trans : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by IntermediateNameFacts.compare_lt_trans : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by ParameterisedIntermediateNameFacts.compare_lt_trans : cmp_fconc.
    #[local] Hint Extern 1 =>
      cmp_by AdditionalIntermediateNameFacts.compare_lt_trans : cmp_fconc.

    Module Name.
      Inductive name : Type :=
      | GranularOrig (n : N.t) (w : G.t)
      | GranularFeaturePackage (n : N.t) (f : F.t) (w : G.t)
      | Intermediate (n : N.t) (v : V.t) (m : N.t)
      | IntermediateF (n : N.t) (v : V.t) (m : N.t) (f : F.t)
      | IntermediateA (n : N.t) (v : V.t) (f : F.t) (m : N.t) (f' : F.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | GranularOrig n1 w1, GranularOrig n2 w2 =>
            GranularOriginalName.compare (n1, w1) (n2, w2)
        | GranularOrig _ _, _ => Lt
        | GranularFeaturePackage _ _ _, GranularOrig _ _ => Gt
        | GranularFeaturePackage n1 f1 w1, GranularFeaturePackage n2 f2 w2 =>
            GranularFeaturePackageName.compare (n1, (f1, w1)) (n2, (f2, w2))
        | GranularFeaturePackage _ _ _, _ => Lt
        | Intermediate n1 v1 m1, Intermediate n2 v2 m2 =>
            IntermediateName.compare (n1, (v1, m1)) (n2, (v2, m2))
        | Intermediate _ _ _, GranularOrig _ _ => Gt
        | Intermediate _ _ _, GranularFeaturePackage _ _ _ => Gt
        | Intermediate _ _ _, _ => Lt
        | IntermediateF n1 v1 m1 f1, IntermediateF n2 v2 m2 f2 =>
            ParameterisedIntermediateName.compare (n1, (v1, (m1, f1)))
              (n2, (v2, (m2, f2)))
        | IntermediateF _ _ _ _, IntermediateA _ _ _ _ _ => Lt
        | IntermediateF _ _ _ _, _ => Gt
        | IntermediateA n1 v1 f1 m1 g1, IntermediateA n2 v2 f2 m2 g2 =>
            AdditionalIntermediateName.compare (n1, (v1, (f1, (m1, g1))))
              (n2, (v2, (f2, (m2, g2))))
        | IntermediateA _ _ _ _ _, _ => Gt
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_fconc. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_fconc. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_fconc. Qed.
    End Name.
    Module NameOT := UOTFromCompare Name.

    Module Reduced := Core NameOT V.

    Definition granularOf (g : V.t -> G.t)
        (q : Feature.Reduction.Reduced.Package.t)
        : Reduced.Package.t :=
      match q with
      | (Feature.Reduction.Name.Orig n, v) =>
          (Name.GranularOrig n (g v), v)
      | (Feature.Reduction.Name.FeaturePackage n f, v) =>
          (Name.GranularFeaturePackage n f (g v), v)
      end.

    Definition embedOrigPkg (g : V.t -> G.t) (p : Package.t) :
        Reduced.Package.t :=
      let '(n, v) := p in (Name.GranularOrig n (g v), v).

    Definition singVS (v : V.t) : Reduced.VSet.t := Reduced.VSet.singleton v.

    Module SOvv := SetOps V V VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvv.map (fun v => v) vs.

    Module SOqp :=
      SetOps Feature.Reduction.Reduced.Package Reduced.Package
        Feature.Reduction.Reduced.PackageSet Reduced.PackageSet.
    Definition granularReal (R : PackageSet.t) (support : Feature.SupportRel.t)
        (g : V.t -> G.t) : Reduced.PackageSet.t :=
      SOqp.map (granularOf g) (Feature.Reduction.reduceReal R support).

    Module SOvp := SetOps V Reduced.Package VSet Reduced.PackageSet.
    Module SOfp :=
      SetOps Feature.ParameterisedDependencyElt Reduced.Package
      Feature.ParameterisedDependencyRel Reduced.PackageSet.
    Definition fIntermediateReal (Df : Feature.ParameterisedDependencyRel.t) :
        Reduced.PackageSet.t :=
      SOfp.unionMap (fun '((n, v), (m, (vs, _))) =>
          SOvp.map (fun u => (Name.Intermediate n v m, u)) vs)
        Df.

    Module SOfsp := SetOps F Reduced.Package Feature.FSet Reduced.PackageSet.
    Definition fIntermediateFeatReal
        (Df : Feature.ParameterisedDependencyRel.t) : Reduced.PackageSet.t :=
      SOfp.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOvp.unionMap (fun u =>
              SOfsp.map (fun f => (Name.IntermediateF n v m f, u)) fs)
            vs)
        Df.

    Module SOap :=
      SetOps Feature.AdditionalDependencyElt Reduced.Package
      Feature.AdditionalDependencyRel Reduced.PackageSet.
    Definition aIntermediateReal (Da : Feature.AdditionalDependencyRel.t) :
        Reduced.PackageSet.t :=
      SOap.unionMap (fun '(((n, v), _), (m, (vs, _))) =>
          SOvp.map (fun u => (Name.Intermediate n v m, u)) vs)
        Da.

    Definition aIntermediateFeatReal (Da : Feature.AdditionalDependencyRel.t) :
        Reduced.PackageSet.t :=
      SOap.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOvp.unionMap (fun u =>
              SOfsp.map (fun f' => (Name.IntermediateA n v f m f', u)) fs)
            vs)
        Da.

    Definition reduceReal
        (R : PackageSet.t) (support : Feature.SupportRel.t)
        (Df : Feature.ParameterisedDependencyRel.t)
          (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (granularReal R support g)
        (Reduced.PackageSet.union (fIntermediateReal Df)
           (Reduced.PackageSet.union (fIntermediateFeatReal Df)
              (Reduced.PackageSet.union (aIntermediateReal Da)
                 (aIntermediateFeatReal Da)))).

    Module SOsd :=
      SetOps Feature.PackageF Reduced.DependencyElt Feature.SupportRel
      Reduced.DependencyRel.
    Definition supportEdges (R : PackageSet.t) (support : Feature.SupportRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOsd.filterMap (fun '((n, v), f) =>
          if PackageSet.mem (n, v) R
          then Some ((Name.GranularFeaturePackage n f (g v), v),
                     (Name.GranularOrig n (g v), singVS v))
          else None)
        support.

    Module SOfd :=
      SetOps Feature.ParameterisedDependencyElt Reduced.DependencyElt
      Feature.ParameterisedDependencyRel Reduced.DependencyRel.
    Definition fDepToIntermediateEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.map (fun '((n, v), (m, (vs, _))) =>
          ((Name.GranularOrig n (g v), v),
           (Name.Intermediate n v m, embedVS vs)))
        Df.

    Module SOvd := SetOps V Reduced.DependencyElt VSet Reduced.DependencyRel.
    Definition fIntermediateToOrigEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, _))) =>
          SOvd.map (fun u =>
              ((Name.Intermediate n v m, u),
               (Name.GranularOrig m (g u), singVS u)))
            vs)
        Df.

    Module SOfsd :=
      SetOps F Reduced.DependencyElt Feature.FSet Reduced.DependencyRel.
    Definition fDepToIntermediateFeatEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOfsd.map (fun f =>
              ((Name.GranularOrig n (g v), v),
               (Name.IntermediateF n v m f, embedVS vs)))
            fs)
        Df.

    Definition fIntermediateToFeatEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOvd.unionMap (fun u =>
              SOfsd.map (fun f =>
                  ((Name.IntermediateF n v m f, u),
                   (Name.GranularFeaturePackage m f (g u), singVS u)))
                fs)
            vs)
        Df.

    Definition fIntermediateFeatToIntermediateEdges
        (Df : Feature.ParameterisedDependencyRel.t) : Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOfsd.unionMap (fun f =>
              SOvd.map (fun u =>
                  ((Name.IntermediateF n v m f, u),
                   (Name.Intermediate n v m, singVS u)))
                vs)
            fs)
        Df.

    Module SOad :=
      SetOps Feature.AdditionalDependencyElt Reduced.DependencyElt
      Feature.AdditionalDependencyRel Reduced.DependencyRel.
    Definition aDepToIntermediateEdges (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOad.map (fun '(((n, v), f), (m, (vs, _))) =>
          ((Name.GranularFeaturePackage n f (g v), v),
           (Name.Intermediate n v m, embedVS vs)))
        Da.

    Definition aIntermediateToOrigEdges (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), _), (m, (vs, _))) =>
          SOvd.map (fun u =>
              ((Name.Intermediate n v m, u),
               (Name.GranularOrig m (g u), singVS u)))
            vs)
        Da.

    Definition aDepToIntermediateFeatEdges
        (Da : Feature.AdditionalDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOfsd.map (fun f' =>
              ((Name.GranularFeaturePackage n f (g v), v),
               (Name.IntermediateA n v f m f', embedVS vs)))
            fs)
        Da.

    Definition aIntermediateToFeatEdges (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOvd.unionMap (fun u =>
              SOfsd.map (fun f' =>
                  ((Name.IntermediateA n v f m f', u),
                   (Name.GranularFeaturePackage m f' (g u), singVS u)))
                fs)
            vs)
        Da.

    Definition aIntermediateFeatToIntermediateEdges
        (Da : Feature.AdditionalDependencyRel.t) : Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOfsd.unionMap (fun f' =>
              SOvd.map (fun u =>
                  ((Name.IntermediateA n v f m f', u),
                   (Name.Intermediate n v m, singVS u)))
                vs)
            fs)
        Da.

    Definition reduceDeps
        (R : PackageSet.t) (support : Feature.SupportRel.t)
        (Df : Feature.ParameterisedDependencyRel.t)
          (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union (supportEdges R support g)
        (Reduced.DependencyRel.union (fDepToIntermediateEdges Df g)
         (Reduced.DependencyRel.union (fIntermediateToOrigEdges Df g)
          (Reduced.DependencyRel.union (fDepToIntermediateFeatEdges Df g)
           (Reduced.DependencyRel.union (fIntermediateToFeatEdges Df g)
            (Reduced.DependencyRel.union
               (fIntermediateFeatToIntermediateEdges Df)
             (Reduced.DependencyRel.union (aDepToIntermediateEdges Da g)
              (Reduced.DependencyRel.union (aIntermediateToOrigEdges Da g)
               (Reduced.DependencyRel.union (aDepToIntermediateFeatEdges Da g)
                (Reduced.DependencyRel.union (aIntermediateToFeatEdges Da g)
                   (aIntermediateFeatToIntermediateEdges Da)))))))))).

    Lemma mem_embedVS : forall vs v, Reduced.VSet.In v (embedVS vs) <->
        VSet.In v vs.
    Proof.
      intros vs v; unfold embedVS.
      exact (SOvv.mem_map_inj (fun u => u) vs v (fun u w H => H)).
    Qed.

    Lemma mem_singVS : forall v u, Reduced.VSet.In u (singVS v) <-> u = v.
    Proof. intros v u; exact (SOvv.singleton_in v u). Qed.

    (* The encodings are unions of map, unionMap and guarded filterMap over
       tuples.  mem_open takes a membership apart into its witnesses;
       mem_close rebuilds one disjunct of a union from the hypotheses and
       fails on any other, so pick_close finds the component by what it
       contains rather than by its position in the union. *)
    Ltac split_pairs :=
      repeat match goal with
      | x : ?T |- _ =>
          lazymatch eval hnf in T with
          | prod _ _ => destruct x
          | Feature.Reduction.Name.name => destruct x
          end
      end.

    Ltac mem_open :=
      repeat progress (
        mem_destruct; split_pairs; cbn beta iota delta [granularOf] in *;
        rewrite ?SOvp.mem_map, ?SOvp.mem_unionMap, ?SOvp.mem_filterMap,
          ?SOfsp.mem_map, ?SOfsp.mem_unionMap, ?SOvd.mem_map,
          ?SOvd.mem_unionMap, ?SOfsd.mem_map, ?SOfsd.mem_unionMap in *;
        try match goal with
            | H : (if ?b then _ else _) = Some _ |- _ =>
                destruct b eqn:?; [| discriminate H]
            | H : PackageSet.mem _ _ = true |- _ =>
                apply PackageSet.mem_spec in H
            end).

    Ltac mem_close :=
      repeat first
        [ reflexivity
        | progress cbn beta iota delta [granularOf]
        | rewrite SOvp.mem_map | rewrite SOvp.mem_unionMap
        | rewrite SOvp.mem_filterMap | rewrite SOfsp.mem_map
        | rewrite SOfsp.mem_unionMap | rewrite SOvd.mem_map
        | rewrite SOvd.mem_unionMap | rewrite SOfsd.mem_map
        | rewrite SOfsd.mem_unionMap
        | match goal with
          | H : ?b = true |- context [if ?b then _ else _] => rewrite H
          | |- context [PackageSet.mem ?x ?s] =>
              replace (PackageSet.mem x s) with true
                by (symmetry; apply PackageSet.mem_spec; assumption)
          end
        | eexists; split; [eassumption |] ].

    Ltac pick_close :=
      first [ solve [mem_close] | left; solve [mem_close]
            | right; pick_close ].

    Inductive RealMember (R : PackageSet.t) (support : Feature.SupportRel.t)
        (Df : Feature.ParameterisedDependencyRel.t)
          (Da : Feature.AdditionalDependencyRel.t) (g : V.t -> G.t) :
        Reduced.Package.t -> Prop :=
    | RealOrig : forall n v,
        Feature.Reduction.Reduced.PackageSet.In
          (Feature.Reduction.Name.Orig n, v)
          (Feature.Reduction.reduceReal R support) ->
        RealMember R support Df Da g (Name.GranularOrig n (g v), v)
    | RealFeaturePackage : forall n f v,
        Feature.Reduction.Reduced.PackageSet.In
          (Feature.Reduction.Name.FeaturePackage n f, v)
          (Feature.Reduction.reduceReal R support) ->
        RealMember R support Df Da g (Name.GranularFeaturePackage n f (g v), v)
    | RealFIntermediate : forall n v m vs fs u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          VSet.In u vs ->
        RealMember R support Df Da g (Name.Intermediate n v m, u)
    | RealFIntermediateF : forall n v m vs fs u f,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          VSet.In u vs ->
        Feature.FSet.In f fs ->
        RealMember R support Df Da g (Name.IntermediateF n v m f, u)
    | RealAIntermediate : forall n v f m vs fs u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
          VSet.In u vs ->
        RealMember R support Df Da g (Name.Intermediate n v m, u)
    | RealAIntermediateA : forall n v f m vs fs u f',
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
          VSet.In u vs ->
        Feature.FSet.In f' fs ->
        RealMember R support Df Da g (Name.IntermediateA n v f m f', u).
    #[local] Hint Constructors RealMember : fc_mem.

    Lemma mem_reduceReal : forall R support Df Da g (p : Reduced.Package.t),
        Reduced.PackageSet.In p (reduceReal R support Df Da g) <->
        RealMember R support Df Da g p.
    Proof.
      intros R support Df Da g p; unfold reduceReal, granularReal,
        fIntermediateReal, fIntermediateFeatReal, aIntermediateReal,
        aIntermediateFeatReal.
      rewrite !Reduced.PackageSet.union_spec, SOqp.mem_map, !SOfp.mem_unionMap,
        !SOap.mem_unionMap.
      split.
      - intro H;
          repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end;
          mem_open; eauto with fc_mem.
      - destruct 1; pick_close.
    Qed.

    (* One constructor per edge family emitted by reduceDeps: the tailFibre
       proofs invert on the depender, so the families must be named rather
       than positions in an eleven-way disjunction. *)
    Inductive EncodedEdge (R : PackageSet.t) (support : Feature.SupportRel.t)
        (Df : Feature.ParameterisedDependencyRel.t)
          (Da : Feature.AdditionalDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyElt.t -> Prop :=
    | EdgeSupport : forall n v f,
        Feature.SupportRel.In ((n, v), f) support -> PackageSet.In (n, v) R ->
        EncodedEdge R support Df Da g
          ((Name.GranularFeaturePackage n f (g v), v),
           (Name.GranularOrig n (g v), singVS v))
    | EdgeFDepToIntermediate : forall n v m vs fs,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
        EncodedEdge R support Df Da g
          ((Name.GranularOrig n (g v), v),
           (Name.Intermediate n v m, embedVS vs))
    | EdgeFIntermediateToOrig : forall n v m vs fs u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          VSet.In u vs ->
        EncodedEdge R support Df Da g
          ((Name.Intermediate n v m, u),
           (Name.GranularOrig m (g u), singVS u))
    | EdgeFDepToIntermediateFeat : forall n v m vs fs f,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          Feature.FSet.In f fs ->
        EncodedEdge R support Df Da g
          ((Name.GranularOrig n (g v), v),
           (Name.IntermediateF n v m f, embedVS vs))
    | EdgeFIntermediateToFeat : forall n v m vs fs u f,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          VSet.In u vs ->
        Feature.FSet.In f fs ->
        EncodedEdge R support Df Da g
          ((Name.IntermediateF n v m f, u),
           (Name.GranularFeaturePackage m f (g u), singVS u))
    | EdgeFIntermediateFeatToIntermediate : forall n v m vs fs f u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          Feature.FSet.In f fs ->
        VSet.In u vs ->
        EncodedEdge R support Df Da g
          ((Name.IntermediateF n v m f, u),
           (Name.Intermediate n v m, singVS u))
    | EdgeADepToIntermediate : forall n v f m vs fs,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
        EncodedEdge R support Df Da g
          ((Name.GranularFeaturePackage n f (g v), v),
           (Name.Intermediate n v m, embedVS vs))
    | EdgeAIntermediateToOrig : forall n v f m vs fs u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
          VSet.In u vs ->
        EncodedEdge R support Df Da g
          ((Name.Intermediate n v m, u),
           (Name.GranularOrig m (g u), singVS u))
    | EdgeADepToIntermediateFeat : forall n v f m vs fs f',
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
        Feature.FSet.In f' fs ->
        EncodedEdge R support Df Da g
          ((Name.GranularFeaturePackage n f (g v), v),
           (Name.IntermediateA n v f m f', embedVS vs))
    | EdgeAIntermediateToFeat : forall n v f m vs fs u f',
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
          VSet.In u vs ->
        Feature.FSet.In f' fs ->
        EncodedEdge R support Df Da g
          ((Name.IntermediateA n v f m f', u),
           (Name.GranularFeaturePackage m f' (g u), singVS u))
    | EdgeAIntermediateFeatToIntermediate : forall n v f m vs fs f' u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
        Feature.FSet.In f' fs -> VSet.In u vs ->
        EncodedEdge R support Df Da g
          ((Name.IntermediateA n v f m f', u),
           (Name.Intermediate n v m, singVS u)).
    #[local] Hint Constructors EncodedEdge : fc_mem.

    Lemma mem_reduceDeps :
        forall R support Df Da g (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (reduceDeps R support Df Da g) <->
        EncodedEdge R support Df Da g y.
    Proof.
      intros R support Df Da g y; unfold reduceDeps, supportEdges,
        fDepToIntermediateEdges, fIntermediateToOrigEdges,
        fDepToIntermediateFeatEdges, fIntermediateToFeatEdges,
        fIntermediateFeatToIntermediateEdges, aDepToIntermediateEdges,
        aIntermediateToOrigEdges, aDepToIntermediateFeatEdges,
        aIntermediateToFeatEdges, aIntermediateFeatToIntermediateEdges.
      rewrite !Reduced.DependencyRel.union_spec, SOsd.mem_filterMap,
        SOfd.mem_map,
        !SOfd.mem_unionMap, SOad.mem_map, !SOad.mem_unionMap.
      split.
      - intro H;
          repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end;
          mem_open; eauto with fc_mem.
      - destruct 1; pick_close.
    Qed.

    Module SOtf := SetOps Reduced.Package F Reduced.PackageSet Feature.FSet.
    (* As in Feature: decode by scanning the resolution, so nothing here needs
       the feature universe to be enumerable. *)
    Definition featsOf (g : V.t -> G.t) (n : N.t) (v : V.t)
        (S : Reduced.PackageSet.t) : Feature.FSet.t :=
      SOtf.filterMap (fun q =>
          match q with
          | (Name.GranularFeaturePackage n' f w, v') =>
              if Reduced.Package.eq_dec (Name.GranularFeaturePackage n' f w, v')
                   (Name.GranularFeaturePackage n f (g v), v)
              then Some f
              else None
          | _ => None
          end)
        S.

    Module SOts :=
      SetOps Reduced.Package Feature.Featured Reduced.PackageSet
      Feature.FeaturedSet.
    Definition concurrentFeatureResolution (g : V.t -> G.t)
        (S : Reduced.PackageSet.t) : Feature.FeaturedSet.t :=
      SOts.filterMap (fun p =>
          match p with
          | (Name.GranularOrig n w, v) =>
              if G.eq_dec w (g v) then Some ((n, v), featsOf g n v S) else None
          | _ => None
          end)
        S.

    Module SOvpp := SetOps V ParentElt VSet ParentRel.
    Definition parentsOf (S : Reduced.PackageSet.t) (n : N.t)
        (v : V.t) (m : N.t)
        (vs : VSet.t) : ParentRel.t :=
      SOvpp.filterMap (fun u =>
          if Reduced.PackageSet.mem (Name.Intermediate n v m, u) S
          then Some ((m, u), (n, v))
          else None)
        vs.

    Module SOfpp :=
      SetOps Feature.ParameterisedDependencyElt ParentElt
      Feature.ParameterisedDependencyRel ParentRel.
    Module SOapp :=
      SetOps Feature.AdditionalDependencyElt ParentElt
      Feature.AdditionalDependencyRel ParentRel.
    Definition parents (Df : Feature.ParameterisedDependencyRel.t)
        (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) (S : Reduced.PackageSet.t) : ParentRel.t :=
      ParentRel.union
        (SOfpp.unionMap (fun '((n, v), (m, (vs, _))) =>
             if Reduced.PackageSet.mem (Name.GranularOrig n (g v), v) S
             then parentsOf S n v m vs
             else ParentRel.empty)
           Df)
        (SOapp.unionMap (fun '(((n, v), f), (m, (vs, _))) =>
             if Reduced.PackageSet.mem
                  (Name.GranularFeaturePackage n f (g v), v) S
             then parentsOf S n v m vs
             else ParentRel.empty)
           Da).

    Lemma featsOf_spec : forall g n v S f,
        Feature.FSet.In f (featsOf g n v S) <->
        Reduced.PackageSet.In (Name.GranularFeaturePackage n f (g v), v) S.
    Proof.
      intros g n v S f; unfold featsOf; rewrite SOtf.mem_filterMap.
      split.
      - intros [[[n' w | n' f' w | n' v' m | n' v' m f' | n' v' f' m f''] u]
                 [HS He]]; cbn beta iota in He; try discriminate.
        destruct (Reduced.Package.eq_dec
                    (Name.GranularFeaturePackage n' f' w, u)
                    (Name.GranularFeaturePackage n f' (g v), v)) as [E | NE];
          [| discriminate].
        injection He as <-; rewrite <- E; exact HS.
      - intro HS; exists (Name.GranularFeaturePackage n f (g v), v);
          split; [exact HS | cbn beta iota; apply dec_refl].
    Qed.

    Lemma mem_concurrentFeatureResolution :
      forall g (S : Reduced.PackageSet.t) n v fs,
        Feature.FeaturedSet.In ((n, v), fs)
          (concurrentFeatureResolution g S) <->
        Reduced.PackageSet.In (Name.GranularOrig n (g v), v) S /\ fs =
          featsOf g n v S.
    Proof.
      intros g S n v fs; unfold concurrentFeatureResolution;
        rewrite SOts.mem_filterMap.
      split.
      - intros [[[n0 w | n0 f w | n0 v1 m | n0 v1 m f | n0 v1 f m f'] v0]
                  [HeS Hy]];
          cbn beta iota in Hy; try discriminate.
        destruct (G.eq_dec w (g v0)) as [-> | NE]; [| discriminate].
        injection Hy as <- <- <-; split; [exact HeS | reflexivity].
      - intros [HS ->].
        exists (Name.GranularOrig n (g v), v);
          split; [exact HS | cbn beta iota; apply dec_refl].
    Qed.

    Lemma mem_parentsOf : forall S n v m vs m' u n' v',
        ParentRel.In ((m', u), (n', v')) (parentsOf S n v m vs) <->
        VSet.In u vs /\ Reduced.PackageSet.In (Name.Intermediate n v m, u) S /\
        m' = m /\ n' = n /\ v' = v.
    Proof.
      intros S n v m vs m' u n' v'; unfold parentsOf.
      rewrite SOvpp.mem_filterMap_if;
        setoid_rewrite Reduced.PackageSet.mem_spec; split.
      - intros (u' & Hu & Hi & E); injection E as -> -> -> ->; auto.
      - intros (Hu & Hi & -> & -> & ->); exists u; auto.
    Qed.

    Lemma mem_parents : forall Df Da g (S : Reduced.PackageSet.t) m u n v,
        ParentRel.In ((m, u), (n, v)) (parents Df Da g S) <->
        Reduced.PackageSet.In (Name.Intermediate n v m, u) S /\
        ((exists vs fs,
          Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df /\
            VSet.In u vs /\
              Reduced.PackageSet.In (Name.GranularOrig n (g v), v) S) \/
         (exists f vs fs,
           Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da /\
            VSet.In u vs /\
            Reduced.PackageSet.In
              (Name.GranularFeaturePackage n f (g v), v) S)).
    Proof.
      intros Df Da g S m u n v; unfold parents.
      rewrite ParentRel.union_spec, SOfpp.mem_unionMap, SOapp.mem_unionMap.
      split.
      - intros [([[n' v'] [m' [vs fs]]] & HD & Hh)
               | ([[[n' v'] f] [m' [vs fs]]] & HA & Hh)];
          cbn beta iota in Hh; apply SOvpp.in_if_empty in Hh;
          rewrite Reduced.PackageSet.mem_spec, mem_parentsOf in Hh;
          destruct Hh as (Hs & Hu & Hi & -> & -> & ->);
          (split; [exact Hi |]);
          [left; exists vs, fs | right; exists f, vs, fs]; auto.
      - intros [Hi [(vs & fs & HD & Hu & Hs) | (f & vs & fs & HA & Hu & Hs)]];
          [left; exists ((n, v), (m, (vs, fs)))
          | right; exists (((n, v), f), (m, (vs, fs)))];
          (split; [assumption | cbn beta iota]);
          apply SOvpp.in_if_empty;
            rewrite Reduced.PackageSet.mem_spec, mem_parentsOf;
          repeat split; assumption.
    Qed.

    Lemma parent_closure_step :
      forall R D r g S pi (q : Reduced.Package.t) n v m vs fs
        (j : F.t -> Name.t),
        Reduced.IsResolution R D r S -> Reduced.PackageSet.In q S ->
        (forall u, VSet.In u vs ->
           Reduced.PackageSet.In (Name.Intermediate n v m, u) S ->
           ParentRel.In ((m, u), (n, v)) pi) ->
        Reduced.DependencyRel.In (q, (Name.Intermediate n v m, embedVS vs)) D ->
        (forall u, VSet.In u vs ->
           Reduced.DependencyRel.In ((Name.Intermediate n v m, u),
                        (Name.GranularOrig m (g u), singVS u)) D) ->
        (forall f, Feature.FSet.In f fs ->
           Reduced.DependencyRel.In (q, (j f, embedVS vs)) D) ->
        (forall f u, Feature.FSet.In f fs -> VSet.In u vs ->
           Reduced.DependencyRel.In
             ((j f, u), (Name.Intermediate n v m, singVS u)) D) ->
        (forall f u, Feature.FSet.In f fs -> VSet.In u vs ->
           Reduced.DependencyRel.In ((j f, u),
                        (Name.GranularFeaturePackage m f (g u), singVS u)) D) ->
        exists u, VSet.In u vs /\
          (exists fs', Feature.FSet.Subset fs fs' /\
             Feature.FeaturedSet.In ((m, u), fs')
               (concurrentFeatureResolution g S)) /\
          ParentRel.In ((m, u), (n, v)) pi.
    Proof.
      intros R D r g S pi q n v m vs fs j [_ _ Hdep Huniq] HqS Hin Hd
        Hto Hfd Hback Hfwd.
      destruct (Hdep _ HqS _ _ Hd) as [u [Hu HiS]]; rewrite mem_embedVS in Hu.
      destruct (Hdep _ HiS _ _ (Hto u Hu)) as [w [Hw HoS]].
      apply mem_singVS in Hw; subst w.
      exists u; split; [exact Hu | split].
      - exists (featsOf g m u S); split.
        + intros f Hf; apply featsOf_spec.
          destruct (Hdep _ HqS _ _ (Hfd f Hf)) as [u1 [Hu1 HfS]].
          rewrite mem_embedVS in Hu1.
          destruct (Hdep _ HfS _ _ (Hback f u1 Hf Hu1)) as [w [Hw Hi1S]].
          apply mem_singVS in Hw; subst w.
          assert (u1 = u) as -> by exact (Huniq _ _ _ Hi1S HiS).
          destruct (Hdep _ HfS _ _ (Hfwd f u Hf Hu)) as [w [Hw HgS]].
          apply mem_singVS in Hw; subst w; exact HgS.
        + apply mem_concurrentFeatureResolution;
            split; [exact HoS | reflexivity].
      - exact (Hin u Hu HiS).
    Qed.

    Theorem concurrent_feature_soundness :
      forall (R : PackageSet.t) (support : Feature.SupportRel.t)
             (Df : Feature.ParameterisedDependencyRel.t)
               (Da : Feature.AdditionalDependencyRel.t)
             (g : V.t -> G.t) (r : Package.t) (S : Reduced.PackageSet.t),
        (forall f, ~ Feature.SupportRel.In (r, f) support) ->
        Reduced.IsResolution (reduceReal R support Df Da g)
          (reduceDeps R support Df Da g)
          (embedOrigPkg g r) S ->
        IsResolution R support Df Da g r
          (concurrentFeatureResolution g S) (parents Df Da g S).
    Proof.
      intros R support Df Da g r S Hnosupp Hres.
      pose proof Hres as [Hsub Hroot Hdep Huniq].
      destruct r as [n_r v_r].
      unfold embedOrigPkg in Hroot; simpl in Hroot.
      assert (HorigR : forall n v,
                 Reduced.PackageSet.In (Name.GranularOrig n (g v), v) S ->
                 PackageSet.In (n, v) R).
      { intros n v HS; pose proof (Hsub _ HS) as HF.
        apply mem_reduceReal in HF; inversion HF; subst.
        eapply Feature.Reduction.mem_reduceReal_orig; eassumption. }
      assert (HfeatSup : forall n f v,
                 Reduced.PackageSet.In
                   (Name.GranularFeaturePackage n f (g v), v) S ->
                 Feature.SupportRel.In ((n, v), f) support /\
                   PackageSet.In (n, v) R).
      { intros n f v HS; pose proof (Hsub _ HS) as HF.
        apply mem_reduceReal in HF; inversion HF; subst.
        eapply Feature.Reduction.mem_reduceReal_featurePackage; eassumption. }
      constructor.
      - intros [n v] fs Hmem.
        rewrite mem_concurrentFeatureResolution in Hmem.
        destruct Hmem as [HS _].
        exact (HorigR n v HS).
      - assert (Hfe : featsOf g n_r v_r S = Feature.FSet.empty).
        { apply Feature.FSet.ext; intro f; rewrite featsOf_spec; split; intro H.
          - exfalso; exact (Hnosupp f (proj1 (HfeatSup n_r f v_r H))).
          - exfalso; exact (Feature.FSet.empty_spec H). }
        rewrite <- Hfe.
        rewrite mem_concurrentFeatureResolution; split;
          [exact Hroot | reflexivity].
      - split.
        + intros [n v] fs_p Hmem m vs fs Hdf.
          rewrite mem_concurrentFeatureResolution in Hmem.
          destruct Hmem as [HpS ->].
          apply (parent_closure_step _ _ _ g S _ _ n v m vs fs
                   (Name.IntermediateF n v m) Hres HpS
                   (fun u Hu Hi => proj2 (mem_parents Df Da g S m u n v)
                      (conj Hi (or_introl (ex_intro _ vs (ex_intro _ fs
                         (conj Hdf (conj Hu HpS))))))));
            intros; apply mem_reduceDeps;
            [eapply EdgeFDepToIntermediate | eapply EdgeFIntermediateToOrig
            | eapply EdgeFDepToIntermediateFeat
            | eapply EdgeFIntermediateFeatToIntermediate
            | eapply EdgeFIntermediateToFeat]; eassumption.
        + intros [n v] fs_p Hmem f Hf m vs fs Hda.
          rewrite mem_concurrentFeatureResolution in Hmem.
          destruct Hmem as [HpS ->].
          rewrite featsOf_spec in Hf.
          apply (parent_closure_step _ _ _ g S _ _ n v m vs fs
                   (Name.IntermediateA n v f m) Hres Hf
                   (fun u Hu Hi => proj2 (mem_parents Df Da g S m u n v)
                      (conj Hi (or_intror (ex_intro _ f (ex_intro _ vs
                         (ex_intro _ fs (conj Hda (conj Hu Hf)))))))));
            intros; apply mem_reduceDeps;
            [eapply EdgeADepToIntermediate | eapply EdgeAIntermediateToOrig
            | eapply EdgeADepToIntermediateFeat
            | eapply EdgeAIntermediateFeatToIntermediate
            | eapply EdgeAIntermediateToFeat]; eassumption.
      - intros m u u' p H1 H2.
        destruct p as [n v].
        apply mem_parents in H1, H2.
        exact (Huniq (Name.Intermediate n v m) _ _ (proj1 H1) (proj1 H2)).
      - intros n v v' fs fs' H1 H2 Hne Hg.
        rewrite mem_concurrentFeatureResolution in H1, H2.
        destruct H1 as [HS1 _]; destruct H2 as [HS2 _].
        rewrite Hg in HS1.
        assert (E : v = v')
          by exact (Huniq (Name.GranularOrig n (g v')) _ _ HS1 HS2).
        exact (Hne E).
      - intros n v fs fs' H1 H2.
        rewrite mem_concurrentFeatureResolution in H1, H2.
        destruct H1 as [HS1 ->]; destruct H2 as [HS2 ->].
        reflexivity.
      - intros [n v] fs f Hmem Hf.
        rewrite mem_concurrentFeatureResolution in Hmem.
        destruct Hmem as [HS1 ->].
        rewrite featsOf_spec in Hf.
        exact (proj1 (HfeatSup n f v Hf)).
      - intros [m u] [n v] Hpi; apply mem_parents in Hpi.
        assert (Hin : forall n' v',
                  Reduced.PackageSet.In (Name.GranularOrig n' (g v'), v') S ->
                  exists fs, Feature.FeaturedSet.In ((n', v'), fs)
                               (concurrentFeatureResolution g S))
          by (intros n' v' HS; exists (featsOf g n' v' S);
              apply mem_concurrentFeatureResolution; auto).
        destruct Hpi as [Hi [(vs & fs & HD & Hu & Hp)
                             | (f & vs & fs & HA & Hu & Hf)]];
          split; apply Hin.
        + destruct (Hdep _ Hi _ _ (proj2 (mem_reduceDeps _ _ _ _ _ _)
                     (EdgeFIntermediateToOrig _ _ _ _ _ n v m vs fs u HD Hu)))
            as [w [Hw HwS]].
          apply mem_singVS in Hw; subst w; exact HwS.
        + exact Hp.
        + destruct (Hdep _ Hi _ _ (proj2 (mem_reduceDeps _ _ _ _ _ _)
                     (EdgeAIntermediateToOrig _ _ _ _ _ n v f m vs fs u HA Hu)))
            as [w [Hw HwS]].
          apply mem_singVS in Hw; subst w; exact HwS.
        + destruct (HfeatSup _ _ _ Hf) as [Hs HR].
          destruct (Hdep _ Hf _ _ (proj2 (mem_reduceDeps _ _ _ _ _ _)
                     (EdgeSupport _ _ _ _ _ n v f Hs HR)))
            as [w [Hw HwS]].
          apply mem_singVS in Hw; subst w; exact HwS.
    Qed.

    Module PackageEqb := UOTEqb Package.

    Definition inSb (S_CF : Feature.FeaturedSet.t) (p : Package.t) : bool :=
      Feature.FeaturedSet.exists_ (fun '(q, _) => PackageEqb.eqb q p) S_CF.

    Definition takenWithb
        (S_CF : Feature.FeaturedSet.t) (fs : Feature.FSet.t)
          (q : Package.t) : bool :=
      Feature.FeaturedSet.exists_ (fun '(q', fs') =>
          andb (PackageEqb.eqb q' q) (Feature.FSet.subset fs fs'))
        S_CF.

    Definition activeb (S_CF : Feature.FeaturedSet.t) (pi : ParentRel.t)
        (p : Package.t) (fs : Feature.FSet.t) (m : N.t) (u : V.t) : bool :=
      andb (inSb S_CF p)
        (andb (takenWithb S_CF fs (m, u)) (ParentRel.mem ((m, u), p) pi)).

    Module SOsw :=
      SetOps Feature.Featured Reduced.Package Feature.FeaturedSet
      Reduced.PackageSet.
    Definition coreResolution (Df : Feature.ParameterisedDependencyRel.t)
        (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) (S_CF : Feature.FeaturedSet.t) (pi : ParentRel.t) :
        Reduced.PackageSet.t :=
      Reduced.PackageSet.union
        (SOsw.map (fun '((n, v), _) => (Name.GranularOrig n (g v), v)) S_CF)
        (Reduced.PackageSet.union
           (SOsw.unionMap (fun '((n, v), fs) =>
                SOfsp.map
                  (fun f => (Name.GranularFeaturePackage n f (g v), v)) fs)
              S_CF)
           (Reduced.PackageSet.union
              (SOfp.unionMap (fun '((n, v), (m, (vs, fs))) =>
                   SOvp.filterMap (fun u =>
                       if activeb S_CF pi (n, v) fs m u
                       then Some (Name.Intermediate n v m, u)
                       else None)
                     vs)
                 Df)
              (Reduced.PackageSet.union
                 (SOap.unionMap (fun '(((n, v), _), (m, (vs, fs))) =>
                      SOvp.filterMap (fun u =>
                          if activeb S_CF pi (n, v) fs m u
                          then Some (Name.Intermediate n v m, u)
                          else None)
                        vs)
                    Da)
                 (Reduced.PackageSet.union
                    (SOfp.unionMap (fun '((n, v), (m, (vs, fs))) =>
                         SOfsp.unionMap (fun f =>
                             SOvp.filterMap (fun u =>
                                 if activeb S_CF pi (n, v) fs m u
                                 then Some (Name.IntermediateF n v m f, u)
                                 else None)
                               vs)
                           fs)
                       Df)
                    (SOap.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
                         SOfsp.unionMap (fun f' =>
                             SOvp.filterMap (fun u =>
                                 if activeb S_CF pi (n, v) fs m u
                                 then Some (Name.IntermediateA n v f m f', u)
                                 else None)
                               vs)
                           fs)
                       Da))))).

    Lemma inSb_iff : forall S_CF p,
        inSb S_CF p = true <-> exists fs_p,
          Feature.FeaturedSet.In (p, fs_p) S_CF.
    Proof.
      intros S_CF p; unfold inSb.
      rewrite Feature.FeaturedSet.exists_spec'.
      unfold Feature.FeaturedSet.Exists; split.
      - intros [[q fs_q] [Hq Hb]]; cbn beta iota in Hb.
        apply PackageEqb.eqb_true_iff in Hb as ->; exists fs_q; exact Hq.
      - intros [fs_p H]; exists (p, fs_p); split;
          [exact H | apply PackageEqb.eqb_refl].
    Qed.

    Lemma takenWithb_iff : forall S_CF fs q,
        takenWithb S_CF fs q = true <->
        exists fs',
          Feature.FSet.Subset fs fs' /\ Feature.FeaturedSet.In (q, fs') S_CF.
    Proof.
      intros S_CF fs q; unfold takenWithb.
      rewrite Feature.FeaturedSet.exists_spec'.
      unfold Feature.FeaturedSet.Exists; split.
      - intros [[q' fs'] [Hq Hb]]; cbn beta iota in Hb.
        apply Bool.andb_true_iff in Hb; destruct Hb as [Hb1 Hb2].
        apply PackageEqb.eqb_true_iff in Hb1 as ->.
        apply Feature.FSet.subset_spec in Hb2.
        exists fs'; split; assumption.
      - intros [fs' [Hsub H]]; exists (q, fs'); split;
          [exact H | cbn beta iota].
        apply Bool.andb_true_iff; split;
          [apply PackageEqb.eqb_refl | apply Feature.FSet.subset_spec;
            exact Hsub].
    Qed.

    Lemma activeb_iff : forall S_CF pi p fs m u,
        activeb S_CF pi p fs m u = true <->
        (exists fs_p, Feature.FeaturedSet.In (p, fs_p) S_CF) /\
        (exists fs', Feature.FSet.Subset fs fs' /\
           Feature.FeaturedSet.In ((m, u), fs') S_CF) /\
        ParentRel.In ((m, u), p) pi.
    Proof.
      intros S_CF pi p fs m u; unfold activeb.
      rewrite !Bool.andb_true_iff, inSb_iff, takenWithb_iff,
        ParentRel.mem_spec.
      tauto.
    Qed.

    Inductive CoreMember (S_CF : Feature.FeaturedSet.t) (pi : ParentRel.t)
        (Df : Feature.ParameterisedDependencyRel.t)
          (Da : Feature.AdditionalDependencyRel.t) (g : V.t -> G.t) :
        Reduced.Package.t -> Prop :=
    | CoreOrig : forall n v fs,
        Feature.FeaturedSet.In ((n, v), fs) S_CF ->
        CoreMember S_CF pi Df Da g (Name.GranularOrig n (g v), v)
    | CoreFeaturePackage : forall n v fs f,
        Feature.FeaturedSet.In ((n, v), fs) S_CF -> Feature.FSet.In f fs ->
        CoreMember S_CF pi Df Da g (Name.GranularFeaturePackage n f (g v), v)
    | CoreFIntermediate : forall n v m vs fs u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          VSet.In u vs ->
        activeb S_CF pi (n, v) fs m u = true ->
        CoreMember S_CF pi Df Da g (Name.Intermediate n v m, u)
    | CoreAIntermediate : forall n v f m vs fs u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
          VSet.In u vs ->
        activeb S_CF pi (n, v) fs m u = true ->
        CoreMember S_CF pi Df Da g (Name.Intermediate n v m, u)
    | CoreFIntermediateF : forall n v m vs fs f u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df ->
          Feature.FSet.In f fs ->
        VSet.In u vs -> activeb S_CF pi (n, v) fs m u = true ->
        CoreMember S_CF pi Df Da g (Name.IntermediateF n v m f, u)
    | CoreAIntermediateA : forall n v f m vs fs f' u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs))) Da ->
        Feature.FSet.In f' fs -> VSet.In u vs ->
        activeb S_CF pi (n, v) fs m u = true ->
        CoreMember S_CF pi Df Da g (Name.IntermediateA n v f m f', u).
    #[local] Hint Constructors CoreMember : fc_mem.

    Lemma mem_coreResolution : forall S_CF pi Df Da g (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution Df Da g S_CF pi) <->
        CoreMember S_CF pi Df Da g q.
    Proof.
      intros S_CF pi Df Da g q; unfold coreResolution.
      rewrite !Reduced.PackageSet.union_spec, SOsw.mem_map, SOsw.mem_unionMap,
        !SOfp.mem_unionMap, !SOap.mem_unionMap.
      split.
      - intro H;
          repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end;
          mem_open; eauto with fc_mem.
      - destruct 1; pick_close.
    Qed.

    Theorem concurrent_feature_completeness :
      forall (R : PackageSet.t) (support : Feature.SupportRel.t)
             (Df : Feature.ParameterisedDependencyRel.t)
               (Da : Feature.AdditionalDependencyRel.t)
             (g : V.t -> G.t) (r : Package.t)
             (S_CF : Feature.FeaturedSet.t) (pi : ParentRel.t),
        IsResolution R support Df Da g r S_CF pi ->
        Reduced.IsResolution (reduceReal R support Df Da g)
          (reduceDeps R support Df Da g)
          (embedOrigPkg g r) (coreResolution Df Da g S_CF pi).
    Proof.
      intros R support Df Da g r S_CF pi Hres.
      destruct Hres as [Hsubset Hrootm [Hpc Hpca] Hpif Hvg Hfu Hsm _].
      destruct r as [n_r v_r].
      constructor.
      - intros q Hq; apply mem_coreResolution in Hq; apply mem_reduceReal.
        destruct Hq as [n v fs HS | n v fs f HS Hf | n v m vs fs u HD Hu _
          | n v f m vs fs u HD Hu _ | n v m vs fs f u HD Hf Hu _
          | n v f m vs fs f' u HD Hf' Hu _].
        + apply RealOrig, Feature.Reduction.mem_reduceReal_orig.
          exact (Hsubset _ _ HS).
        + apply RealFeaturePackage,
            Feature.Reduction.mem_reduceReal_featurePackage.
          exact (conj (Hsm _ fs f HS Hf) (Hsubset _ _ HS)).
        + eapply RealFIntermediate; eassumption.
        + eapply RealAIntermediate; eassumption.
        + eapply RealFIntermediateF; eassumption.
        + eapply RealAIntermediateA; eassumption.
      - apply mem_coreResolution; unfold embedOrigPkg.
        eapply CoreOrig; exact Hrootm.
      - intros q Hq m' vs' Hd.
        apply mem_coreResolution in Hq; apply mem_reduceDeps in Hd.
        destruct Hq as [n v fs HS | n v fs f HS Hf
          | n v m vs fs u HD Hu Hc | n v f m vs fs u HD Hu Hc
          | n v m vs fs f u HD Hf Hu Hc | n v f m vs fs f' u HD Hf' Hu Hc].
        + inversion Hd; subst.
          * destruct (Hpc _ _ HS _ _ _ ltac:(eassumption))
              as [u [Hu [Htk Hpi]]].
            exists u; split; [apply mem_embedVS; exact Hu |].
            apply mem_coreResolution; eapply CoreFIntermediate;
              [eassumption | exact Hu | apply activeb_iff; eauto].
          * destruct (Hpc _ _ HS _ _ _ ltac:(eassumption))
              as [u [Hu [Htk Hpi]]].
            exists u; split; [apply mem_embedVS; exact Hu |].
            apply mem_coreResolution; eapply CoreFIntermediateF;
              [eassumption | eassumption | exact Hu
              | apply activeb_iff; eauto].
        + inversion Hd; subst.
          * eexists; split; [apply mem_singVS; reflexivity |].
            apply mem_coreResolution; eapply CoreOrig; exact HS.
          * destruct (Hpca _ _ HS _ Hf _ _ _ ltac:(eassumption))
              as [u [Hu [Htk Hpi]]].
            exists u; split; [apply mem_embedVS; exact Hu |].
            apply mem_coreResolution; eapply CoreAIntermediate;
              [eassumption | exact Hu | apply activeb_iff; eauto].
          * destruct (Hpca _ _ HS _ Hf _ _ _ ltac:(eassumption))
              as [u [Hu [Htk Hpi]]].
            exists u; split; [apply mem_embedVS; exact Hu |].
            apply mem_coreResolution; eapply CoreAIntermediateA;
              [eassumption | eassumption | exact Hu
              | apply activeb_iff; eauto].
        + inversion Hd; subst;
            apply activeb_iff in Hc as [_ [[fs' [_ HS']] _]];
            eexists; (split; [apply mem_singVS; reflexivity |]);
            apply mem_coreResolution; eapply CoreOrig; exact HS'.
        + inversion Hd; subst;
            apply activeb_iff in Hc as [_ [[fs' [_ HS']] _]];
            eexists; (split; [apply mem_singVS; reflexivity |]);
            apply mem_coreResolution; eapply CoreOrig; exact HS'.
        + inversion Hd; subst;
            eexists; (split; [apply mem_singVS; reflexivity |]);
            apply mem_coreResolution.
          * apply activeb_iff in Hc as [_ [[fs' [Hsub' HS']] _]].
            eapply CoreFeaturePackage; [exact HS' | exact (Hsub' _ Hf)].
          * eapply CoreFIntermediate; [exact HD | exact Hu | exact Hc].
        + inversion Hd; subst;
            eexists; (split; [apply mem_singVS; reflexivity |]);
            apply mem_coreResolution.
          * apply activeb_iff in Hc as [_ [[fs' [Hsub' HS']] _]].
            eapply CoreFeaturePackage; [exact HS' | exact (Hsub' _ Hf')].
          * eapply CoreAIntermediate; [exact HD | exact Hu | exact Hc].
      - intros n v v' H1 H2.
        apply mem_coreResolution in H1, H2.
        inversion H1; subst; inversion H2; subst;
          repeat match goal with
                 | H : activeb _ _ _ _ _ _ = true |- _ =>
                     apply activeb_iff in H; destruct H as [_ [_ ?]]
                 end;
          try (eapply Hpif; eassumption).
        all: match goal with |- ?a = ?b =>
               destruct (V.eq_dec a b) as [| NE]; [assumption | exfalso];
               eapply (Hvg _ a b);
                 [eassumption | eassumption | exact NE | congruence]
             end.
    Qed.

    Lemma concurrentFeatureResolution_coreResolution :
      forall R support Df Da g r S_CF pi,
        IsResolution R support Df Da g r S_CF pi ->
        concurrentFeatureResolution g (coreResolution Df Da g S_CF pi) = S_CF.
    Proof.
      intros R support Df Da g r S_CF pi Hres.
      assert (Hfeats : forall n v fs,
        Feature.FeaturedSet.In ((n, v), fs) S_CF ->
                 featsOf g n v (coreResolution Df Da g S_CF pi) = fs).
      { intros n v fs HS; apply Feature.FSet.ext; intro f.
        rewrite featsOf_spec, mem_coreResolution; split.
        - intro Hc; inversion Hc; subst.
          match goal with
          | H1 : Feature.FeaturedSet.In (?p, ?fs1) S_CF,
            H2 : Feature.FeaturedSet.In (?p, ?fs2) S_CF,
            Hf : Feature.FSet.In ?x ?fs2 |- Feature.FSet.In ?x ?fs1 =>
              rewrite <- (res_feature_unification _ _ _ _ _ _ _ _ Hres
                            _ _ _ _ H1 H2) in Hf; exact Hf
          end.
        - intro Hf; exact (CoreFeaturePackage _ _ _ _ _ n v fs f HS Hf). }
      apply Feature.FeaturedSet.ext; intros [[n v] fs].
      rewrite mem_concurrentFeatureResolution; split.
      - intros [Hc ->].
        rewrite mem_coreResolution in Hc; inversion Hc; subst.
        match goal with
        | HS : Feature.FeaturedSet.In ((_, _), _) S_CF |- _ =>
            rewrite (Hfeats _ _ _ HS); exact HS
        end.
      - intro HS; split.
        + apply mem_coreResolution; exact (CoreOrig _ _ _ _ _ n v fs HS).
        + rewrite (Hfeats _ _ _ HS); reflexivity.
    Qed.

    Lemma parents_coreResolution_iff :
      forall R support Df Da g r S_CF pi,
        IsResolution R support Df Da g r S_CF pi ->
        forall m u n v,
          ParentRel.In ((m, u), (n, v))
            (parents Df Da g (coreResolution Df Da g S_CF pi))
          <-> ParentRel.In ((m, u), (n, v)) pi /\
          ((exists vs fs,
            Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs))) Df) \/
           (exists fs_p f vs fs, Feature.FeaturedSet.In ((n, v), fs_p) S_CF /\
              Feature.FSet.In f fs_p /\
              Feature.AdditionalDependencyRel.In
                (((n, v), f), (m, (vs, fs))) Da)).
    Proof.
      intros R support Df Da g r S_CF pi Hres m u n v; rewrite mem_parents.
      split.
      - intros [H Hdep]; split.
        { apply mem_coreResolution in H; inversion H; subst;
            match goal with
            | Hw : activeb _ _ _ _ _ _ = true |- _ =>
                apply activeb_iff in Hw; destruct Hw as (_ & _ & Hpi);
                exact Hpi
            end. }
        destruct Hdep
          as [(vs & fs & HD & _ & Hs) | (f & vs & fs & HA & _ & Hs)].
        + left; exists vs, fs; exact HD.
        + apply mem_coreResolution in Hs; inversion Hs; subst.
          right; do 4 eexists; split; [eassumption |].
          split; [| exact HA]; eassumption.
      - intros [Hpi [(vs & fs & HD) | (fs_p & f & vs & fs & Hp & Hf & HA)]].
        + destruct (proj2 (res_parent_subset _ _ _ _ _ _ _ _ Hres _ _ Hpi))
            as [fs_p Hp].
          destruct (proj1 (res_parent_closure _ _ _ _ _ _ _ _ Hres)
                      _ _ Hp _ _ _ HD)
            as (w & Hw & Htk & Hpiw).
          assert (w = u) as ->
            by exact (res_pi_functional _ _ _ _ _ _ _ _ Hres _ _ _ _ Hpiw Hpi).
          split.
          * apply mem_coreResolution,
              (CoreFIntermediate _ _ _ _ _ n v m vs fs u HD Hw).
            apply activeb_iff; split; [exists fs_p; exact Hp |].
            split; [exact Htk | exact Hpi].
          * left; exists vs, fs; split; [exact HD | split; [exact Hw |]].
            apply mem_coreResolution; exact (CoreOrig _ _ _ _ _ n v fs_p Hp).
        + destruct (proj2 (res_parent_closure _ _ _ _ _ _ _ _ Hres)
                      _ _ Hp _ Hf _ _ _ HA)
            as (w & Hw & Htk & Hpiw).
          assert (w = u) as ->
            by exact (res_pi_functional _ _ _ _ _ _ _ _ Hres _ _ _ _ Hpiw Hpi).
          split.
          * apply mem_coreResolution,
              (CoreAIntermediate _ _ _ _ _ n v f m vs fs u HA Hw).
            apply activeb_iff; split; [exists fs_p; exact Hp |].
            split; [exact Htk | exact Hpi].
          * right; exists f, vs, fs; split; [exact HA | split; [exact Hw |]].
            apply mem_coreResolution.
            exact (CoreFeaturePackage _ _ _ _ _ n v fs_p f Hp Hf).
    Qed.

    Theorem concurrent_feature_retraction :
      forall R support Df Da g r S_CF pi,
        IsResolution R support Df Da g r S_CF pi ->
        ParentDependency Df Da S_CF pi ->
        concurrentFeatureResolution g (coreResolution Df Da g S_CF pi) = S_CF
        /\ parents Df Da g (coreResolution Df Da g S_CF pi) = pi.
    Proof.
      intros R support Df Da g r S_CF pi Hres Hdep.
      split; [exact (concurrentFeatureResolution_coreResolution
                       _ _ _ _ _ _ _ _ Hres) |].
      apply ParentRel.ext; intros [[m u] [n v]].
      rewrite (parents_coreResolution_iff _ _ _ _ _ _ _ _ Hres).
      split; [intros [H _]; exact H | intro H; exact (conj H (Hdep _ _ _ _ H))].
    Qed.

    Module Locality.
      Module NEqb := UOTEqb N.
      Definition pkgNodeFibre (Da : Feature.AdditionalDependencyRel.t)
          (p : Package.t) (m : N.t) :
          Feature.AdditionalDependencyRel.t :=
        Feature.AdditionalDependencyRel.filter
          (fun '((q, _), (m', _)) => andb (PackageEqb.eqb q p) (NEqb.eqb m' m))
          Da.

      Lemma mem_pkgNodeFibre :
        forall Da (p q : Package.t) (f : F.t) (m m' : N.t)
          (d : Feature.DependeeTail.t),
          Feature.AdditionalDependencyRel.In ((q, f), (m', d))
            (pkgNodeFibre Da p m) <->
          Feature.AdditionalDependencyRel.In ((q, f), (m', d)) Da /\ q =
            p /\ m' = m.
      Proof.
        intros Da p q f m m' d; unfold pkgNodeFibre.
        rewrite Feature.AdditionalDependencyRel.filter_spec'; cbn beta iota.
        rewrite Bool.andb_true_iff, PackageEqb.eqb_true_iff, NEqb.eqb_true_iff.
        tauto.
      Qed.

      Lemma reduceDeps_mono :
        forall R R' support support' Df Df' Da Da' g
          (y : Reduced.DependencyElt.t),
          PackageSet.Subset R' R ->
            Feature.SupportRel.Subset support' support ->
          Feature.ParameterisedDependencyRel.Subset Df' Df ->
            Feature.AdditionalDependencyRel.Subset Da' Da ->
          Reduced.DependencyRel.In y (reduceDeps R' support' Df' Da' g) ->
          Reduced.DependencyRel.In y (reduceDeps R support Df Da g).
      Proof.
        intros R R' support support' Df Df' Da Da' g y HR Hsup HDf HDa;
          revert y.
        unfold reduceDeps, supportEdges, fDepToIntermediateEdges,
          fIntermediateToOrigEdges, fDepToIntermediateFeatEdges,
          fIntermediateToFeatEdges, fIntermediateFeatToIntermediateEdges,
          aDepToIntermediateEdges, aIntermediateToOrigEdges,
          aDepToIntermediateFeatEdges, aIntermediateToFeatEdges,
          aIntermediateFeatToIntermediateEdges.
        repeat apply SOsd.union_subset.
        - apply SOsd.filterMap_mono; [exact Hsup |].
          intros [[n v] f] z Hz; cbn beta iota in Hz |- *.
          destruct (PackageSet.mem (n, v) R') eqn:Em; [| discriminate Hz].
          rewrite PackageSet.mem_spec in Em; apply HR in Em.
          rewrite <- PackageSet.mem_spec in Em; rewrite Em; exact Hz.
        - apply SOfd.map_mono; [exact HDf | intros x; reflexivity].
        - apply SOfd.unionMap_mono; [exact HDf | intros x z Hz; exact Hz].
        - apply SOfd.unionMap_mono; [exact HDf | intros x z Hz; exact Hz].
        - apply SOfd.unionMap_mono; [exact HDf | intros x z Hz; exact Hz].
        - apply SOfd.unionMap_mono; [exact HDf | intros x z Hz; exact Hz].
        - apply SOad.map_mono; [exact HDa | intros x; reflexivity].
        - apply SOad.unionMap_mono; [exact HDa | intros x z Hz; exact Hz].
        - apply SOad.unionMap_mono; [exact HDa | intros x z Hz; exact Hz].
        - apply SOad.unionMap_mono; [exact HDa | intros x z Hz; exact Hz].
        - apply SOad.unionMap_mono; [exact HDa | intros x z Hz; exact Hz].
      Qed.

      Include GranularityFibre N V G Package PackageSet.

      Theorem versions_lookupGranularOrig : forall R support Df Da g n w,
          Reduced.versions (reduceReal R support Df Da g)
            (Name.GranularOrig n w) =
          Reduced.versions
            (reduceReal (granFibre g R n w) Feature.SupportRel.empty
               Feature.ParameterisedDependencyRel.empty
                 Feature.AdditionalDependencyRel.empty g)
            (Name.GranularOrig n w).
      Proof.
        intros R support Df Da g n w; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst; apply RealOrig;
          rewrite Feature.Reduction.mem_reduceReal_orig in *;
          rewrite mem_granFibre in *; intuition.
      Qed.

      Module ParameterisedDependencyRelFibred :=
        Feature.Reduction.Locality.ParameterisedDependencyRelFibred.
      Theorem dependees_lookupGranularOrig : forall R support Df Da g n v,
          Reduced.dependees (reduceDeps R support Df Da g)
            (Name.GranularOrig n (g v), v) =
          Reduced.dependees
            (reduceDeps PackageSet.empty Feature.SupportRel.empty
               (ParameterisedDependencyRelFibred.tailFibre Df (n, v))
               Feature.AdditionalDependencyRel.empty g)
            (Name.GranularOrig n (g v), v).
      Proof.
        intros R support Df Da g n v; apply Reduced.dependees_ext;
          intros [m vs].
        split; [| apply reduceDeps_mono;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply ParameterisedDependencyRelFibred.tailFibre_subset
                  | apply Feature.AdditionalDependencyRel.empty_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - eapply EdgeFDepToIntermediate;
            apply ParameterisedDependencyRelFibred.mem_tailFibre;
            split; [eassumption | reflexivity].
        - eapply EdgeFDepToIntermediateFeat;
            [apply ParameterisedDependencyRelFibred.mem_tailFibre;
               split; [eassumption | reflexivity]
            | eassumption].
      Qed.

      Module PackageSetFibred := Feature.Reduction.Locality.PackageSetFibred.
      Module SupportRelFibred := Feature.Reduction.Locality.SupportRelFibred.
      Module AdditionalDependencyRelFibred :=
        Feature.Reduction.Locality.AdditionalDependencyRelFibred.
      Theorem versions_lookupGranularFeaturePackage :
        forall R support Df Da g n f w,
          Reduced.versions (reduceReal R support Df Da g)
            (Name.GranularFeaturePackage n f w) =
          Reduced.versions
            (reduceReal (granFibre g R n w)
               (Feature.Reduction.Locality.supportFibre support n f)
               Feature.ParameterisedDependencyRel.empty
                 Feature.AdditionalDependencyRel.empty g)
            (Name.GranularFeaturePackage n f w).
      Proof.
        intros R support Df Da g n f w; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst; apply RealFeaturePackage;
          rewrite Feature.Reduction.mem_reduceReal_featurePackage in *;
          rewrite mem_granFibre,
            Feature.Reduction.Locality.mem_supportFibre in *;
          intuition.
      Qed.

      Lemma dependees_lookupGranularFeaturePackage_any :
        forall R support Df Da g n v f,
          Reduced.dependees (reduceDeps R support Df Da g)
            (Name.GranularFeaturePackage n f (g v), v) =
          Reduced.dependees
            (reduceDeps (PackageSetFibred.idFibre R (n, v))
               (SupportRelFibred.idFibre support ((n, v), f))
               Feature.ParameterisedDependencyRel.empty
               (AdditionalDependencyRelFibred.tailFibre Da ((n, v), f)) g)
            (Name.GranularFeaturePackage n f (g v), v).
      Proof.
        intros R support Df Da g n v f; apply Reduced.dependees_ext;
          intros [m vs].
        split; [| apply reduceDeps_mono;
                  [apply PackageSetFibred.idFibre_subset
                  | apply SupportRelFibred.idFibre_subset
                  | apply Feature.ParameterisedDependencyRel.empty_subset
                  | apply AdditionalDependencyRelFibred.tailFibre_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - apply EdgeSupport;
            [apply SupportRelFibred.mem_idFibre;
               split; [eassumption | reflexivity]
            | apply PackageSetFibred.mem_idFibre; split;
                [eassumption | reflexivity]].
        - eapply EdgeADepToIntermediate;
            apply AdditionalDependencyRelFibred.mem_tailFibre;
            split; [eassumption | reflexivity].
        - eapply EdgeADepToIntermediateFeat;
            [apply AdditionalDependencyRelFibred.mem_tailFibre;
               split; [eassumption | reflexivity]
            | eassumption].
      Qed.

      (* The membership premise is what collapses the fibres to singletons. *)
      Theorem dependees_lookupGranularFeaturePackage :
        forall R support Df Da g n v f,
          Reduced.PackageSet.In (Name.GranularFeaturePackage n f (g v), v)
            (reduceReal R support Df Da g) ->
          Reduced.dependees (reduceDeps R support Df Da g)
            (Name.GranularFeaturePackage n f (g v), v) =
          Reduced.dependees
            (reduceDeps (PackageSet.singleton (n, v))
               (Feature.SupportRel.singleton ((n, v), f))
               Feature.ParameterisedDependencyRel.empty
               (AdditionalDependencyRelFibred.tailFibre Da ((n, v), f)) g)
            (Name.GranularFeaturePackage n f (g v), v).
      Proof.
        intros R support Df Da g n v f Hin.
        assert (Feature.SupportRel.In ((n, v), f) support /\
          PackageSet.In (n, v) R)
          as [Hs HR].
        { apply mem_reduceReal in Hin; inversion Hin; subst.
          eapply Feature.Reduction.mem_reduceReal_featurePackage; eassumption. }
        assert (PackageSetFibred.idFibre R (n, v) =
          PackageSet.singleton (n, v)) as ER.
        { apply PackageSet.ext; intro p.
          rewrite PackageSetFibred.mem_idFibre, PackageSet.singleton_spec.
          split; [intros [_ E]; exact E
                 | intro E; split; [rewrite E; exact HR | exact E]]. }
        assert (SupportRelFibred.idFibre support ((n, v), f)
                = Feature.SupportRel.singleton ((n, v), f)) as ES.
        { apply Feature.SupportRel.ext; intro x.
          rewrite SupportRelFibred.mem_idFibre,
            Feature.SupportRel.singleton_spec.
          split; [intros [_ E]; exact E
                 | intro E; split; [rewrite E; exact Hs | exact E]]. }
        rewrite dependees_lookupGranularFeaturePackage_any, ER, ES; reflexivity.
      Qed.

      Theorem versions_lookupIntermediate : forall R support Df Da g n v m,
          Reduced.versions (reduceReal R support Df Da g)
            (Name.Intermediate n v m) =
          Reduced.versions
            (reduceReal PackageSet.empty Feature.SupportRel.empty
               (ParameterisedDependencyRelFibred.endsFibre Df (n, v) m)
               (pkgNodeFibre Da (n, v) m) g)
            (Name.Intermediate n v m).
      Proof.
        intros R support Df Da g n v m; apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst.
        - eapply RealFIntermediate; [| eassumption].
          apply ParameterisedDependencyRelFibred.mem_endsFibre;
            split; [eassumption | split; reflexivity].
        - eapply RealAIntermediate; [| eassumption].
          apply mem_pkgNodeFibre; split; [eassumption | split; reflexivity].
        - match goal with
          | Hx : Feature.ParameterisedDependencyRel.In _
              (ParameterisedDependencyRelFibred.endsFibre _ _ _) |- _ =>
              apply ParameterisedDependencyRelFibred.mem_endsFibre in Hx;
                destruct Hx as [Hx _]
          end.
          eapply RealFIntermediate; eassumption.
        - match goal with
          | Hx : Feature.AdditionalDependencyRel.In _
              (pkgNodeFibre _ _ _) |- _ =>
              apply mem_pkgNodeFibre in Hx; destruct Hx as [Hx _]
          end.
          eapply RealAIntermediate; eassumption.
      Qed.

      Theorem dependees_lookupIntermediate : forall R support Df Da g n v m u,
          Reduced.dependees (reduceDeps R support Df Da g)
            (Name.Intermediate n v m, u) =
          Reduced.dependees
            (reduceDeps PackageSet.empty Feature.SupportRel.empty
               (ParameterisedDependencyRelFibred.endsFibre Df (n, v) m)
               (pkgNodeFibre Da (n, v) m) g)
            (Name.Intermediate n v m, u).
      Proof.
        intros R support Df Da g n v m u.
        apply Reduced.dependees_ext; intros [m' vs].
        split; [| apply reduceDeps_mono;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply ParameterisedDependencyRelFibred.endsFibre_subset
                  | intros [[q f0] [m0 d]] Hq; apply mem_pkgNodeFibre in Hq;
                    destruct Hq as [Hq _]; exact Hq]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - eapply EdgeFIntermediateToOrig;
            [apply ParameterisedDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption].
        - eapply EdgeAIntermediateToOrig;
            [apply mem_pkgNodeFibre; split; [eassumption | split; reflexivity]
            | eassumption].
      Qed.

      Theorem versions_lookupIntermediateF : forall R support Df Da g n v m f',
          Reduced.versions (reduceReal R support Df Da g)
            (Name.IntermediateF n v m f') =
          Reduced.versions
            (reduceReal PackageSet.empty Feature.SupportRel.empty
               (ParameterisedDependencyRelFibred.endsFibre Df (n, v) m)
               Feature.AdditionalDependencyRel.empty g)
            (Name.IntermediateF n v m f').
      Proof.
        intros R support Df Da g n v m f'; apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst.
        - eapply RealFIntermediateF; [| eassumption | eassumption].
          apply ParameterisedDependencyRelFibred.mem_endsFibre;
            split; [eassumption | split; reflexivity].
        - match goal with
          | Hx : Feature.ParameterisedDependencyRel.In _
              (ParameterisedDependencyRelFibred.endsFibre _ _ _) |- _ =>
              apply ParameterisedDependencyRelFibred.mem_endsFibre in Hx;
                destruct Hx as [Hx _]
          end.
          eapply RealFIntermediateF; eassumption.
      Qed.

      Theorem dependees_lookupIntermediateF :
        forall R support Df Da g n v m f' u,
          Reduced.dependees (reduceDeps R support Df Da g)
            (Name.IntermediateF n v m f', u) =
          Reduced.dependees
            (reduceDeps PackageSet.empty Feature.SupportRel.empty
               (ParameterisedDependencyRelFibred.endsFibre Df (n, v) m)
               Feature.AdditionalDependencyRel.empty g)
            (Name.IntermediateF n v m f', u).
      Proof.
        intros R support Df Da g n v m f' u.
        apply Reduced.dependees_ext; intros [m' vs].
        split; [| apply reduceDeps_mono;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply ParameterisedDependencyRelFibred.endsFibre_subset
                  | apply Feature.AdditionalDependencyRel.empty_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - eapply EdgeFIntermediateToFeat;
            [apply ParameterisedDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
        - eapply EdgeFIntermediateFeatToIntermediate;
            [apply ParameterisedDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
      Qed.

      Theorem versions_lookupIntermediateA :
        forall R support Df Da g n v f m f',
          Reduced.versions (reduceReal R support Df Da g)
            (Name.IntermediateA n v f m f') =
          Reduced.versions
            (reduceReal PackageSet.empty Feature.SupportRel.empty
              Feature.ParameterisedDependencyRel.empty
               (AdditionalDependencyRelFibred.endsFibre Da ((n, v), f) m) g)
            (Name.IntermediateA n v f m f').
      Proof.
        intros R support Df Da g n v f m f';
          apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst.
        - eapply RealAIntermediateA; [| eassumption | eassumption].
          apply AdditionalDependencyRelFibred.mem_endsFibre;
            split; [eassumption | split; reflexivity].
        - match goal with
          | Hx : Feature.AdditionalDependencyRel.In _
              (AdditionalDependencyRelFibred.endsFibre _ _ _) |- _ =>
              apply AdditionalDependencyRelFibred.mem_endsFibre in Hx;
                destruct Hx as [Hx _]
          end.
          eapply RealAIntermediateA; eassumption.
      Qed.

      Theorem dependees_lookupIntermediateA :
        forall R support Df Da g n v f m f' u,
          Reduced.dependees (reduceDeps R support Df Da g)
            (Name.IntermediateA n v f m f', u) =
          Reduced.dependees
            (reduceDeps PackageSet.empty Feature.SupportRel.empty
              Feature.ParameterisedDependencyRel.empty
               (AdditionalDependencyRelFibred.endsFibre Da ((n, v), f) m) g)
            (Name.IntermediateA n v f m f', u).
      Proof.
        intros R support Df Da g n v f m f' u.
        apply Reduced.dependees_ext; intros [m' vs].
        split; [| apply reduceDeps_mono;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply Feature.ParameterisedDependencyRel.empty_subset
                  | apply AdditionalDependencyRelFibred.endsFibre_subset]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - eapply EdgeAIntermediateToFeat;
            [apply AdditionalDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
        - eapply EdgeAIntermediateFeatToIntermediate;
            [apply AdditionalDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
      Qed.

    End Locality.

    Module Lifting.
      Module GFacts := UOTCompareFacts G.

      (* The names carry v beside g v, so g is only checked, never inverted. *)
      Definition tryInvOrig (g : V.t -> G.t) (q : Reduced.Package.t)
          : option Package.t :=
        match q with
        | (Name.GranularOrig n w, v) =>
            match G.compare w (g v) with Eq => Some (n, v) | _ => None end
        | _ => None
        end.

      Lemma tryInvOrig_embed : forall g p,
          tryInvOrig g (embedOrigPkg g p) = Some p.
      Proof.
        intros g [n v]; cbn.
        rewrite (proj2 (GFacts.compare_eq_iff _ _) eq_refl); reflexivity.
      Qed.

      Lemma tryInvOrig_some : forall g q p,
          tryInvOrig g q = Some p -> embedOrigPkg g p = q.
      Proof.
        intros g [[n w | n f w | n v' m | n v' m f | n v' f m f'] v] p H;
          cbn in H; try discriminate.
        destruct (G.compare w (g v)) eqn:C; try discriminate.
        apply GFacts.compare_eq_iff in C as ->.
        injection H as <-; reflexivity.
      Qed.

      Module SOrp :=
        SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
      Definition liftReal (g : V.t -> G.t) (R' : Reduced.PackageSet.t)
          : PackageSet.t :=
        SOrp.filterMap (tryInvOrig g) R'.

      Lemma mem_liftReal : forall g R' n v,
          PackageSet.In (n, v) (liftReal g R') <->
          Reduced.PackageSet.In (Name.GranularOrig n (g v), v) R'.
      Proof.
        intros g R' n v; unfold liftReal.
        exact (SOrp.mem_filterMap_inv (tryInvOrig g) (embedOrigPkg g)
                 (tryInvOrig_embed g) (tryInvOrig_some g) R' (n, v)).
      Qed.

      Definition embedFeaturePkg (g : V.t -> G.t) (x : Feature.PackageF.t)
          : Reduced.Package.t :=
        let '((n, v), f) := x in (Name.GranularFeaturePackage n f (g v), v).

      Definition tryInvFeaturePkg (g : V.t -> G.t) (q : Reduced.Package.t)
          : option Feature.PackageF.t :=
        match q with
        | (Name.GranularFeaturePackage n f w, v) =>
            match G.compare w (g v) with
            | Eq => Some ((n, v), f)
            | _ => None
            end
        | _ => None
        end.

      Lemma tryInvFeaturePkg_embed : forall g x,
          tryInvFeaturePkg g (embedFeaturePkg g x) = Some x.
      Proof.
        intros g [[n v] f]; cbn.
        rewrite (proj2 (GFacts.compare_eq_iff _ _) eq_refl); reflexivity.
      Qed.

      Lemma tryInvFeaturePkg_some : forall g q x,
          tryInvFeaturePkg g q = Some x -> embedFeaturePkg g x = q.
      Proof.
        intros g [[n w | n f w | n v' m | n v' m f | n v' f m f'] v] x H;
          cbn in H; try discriminate.
        destruct (G.compare w (g v)) eqn:C; try discriminate.
        apply GFacts.compare_eq_iff in C as ->.
        injection H as <-; reflexivity.
      Qed.

      Module SOrs :=
        SetOps Reduced.Package Feature.PackageF Reduced.PackageSet
          Feature.SupportRel.
      Definition liftSupport (g : V.t -> G.t) (R' : Reduced.PackageSet.t)
          : Feature.SupportRel.t :=
        SOrs.filterMap (tryInvFeaturePkg g) R'.

      Lemma mem_liftSupport : forall g R' n v f,
          Feature.SupportRel.In ((n, v), f) (liftSupport g R') <->
          Reduced.PackageSet.In (Name.GranularFeaturePackage n f (g v), v) R'.
      Proof.
        intros g R' n v f; unfold liftSupport.
        exact (SOrs.mem_filterMap_inv (tryInvFeaturePkg g)
                 (embedFeaturePkg g) (tryInvFeaturePkg_embed g)
                 (tryInvFeaturePkg_some g) R' ((n, v), f)).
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

      Lemma embedVS_inj : forall vs vs', embedVS vs = embedVS vs' -> vs = vs'.
      Proof.
        intros vs vs' E.
        rewrite <- (liftVS_embedVS vs), <- (liftVS_embedVS vs'), E.
        reflexivity.
      Qed.

      Module DependencyEltFacts := UOTCompareFacts Reduced.DependencyElt.
      Module SOdf :=
        SetOps Reduced.DependencyElt F Reduced.DependencyRel Feature.FSet.
      Definition gatherF (D' : Reduced.DependencyRel.t)
          (q : Reduced.Package.t) (n : N.t) (v : V.t) (m : N.t)
          (ws : Reduced.VSet.t) : Feature.FSet.t :=
        SOdf.filterMap (fun y =>
            match y with
            | (_, (Name.IntermediateF _ _ _ f, _)) =>
                match Reduced.DependencyElt.compare y
                        (q, (Name.IntermediateF n v m f, ws)) with
                | Eq => Some f
                | _ => None
                end
            | _ => None
            end)
          D'.

      Definition gatherA (D' : Reduced.DependencyRel.t)
          (q : Reduced.Package.t) (n : N.t) (v : V.t) (f : F.t) (m : N.t)
          (ws : Reduced.VSet.t) : Feature.FSet.t :=
        SOdf.filterMap (fun y =>
            match y with
            | (_, (Name.IntermediateA _ _ _ _ f', _)) =>
                match Reduced.DependencyElt.compare y
                        (q, (Name.IntermediateA n v f m f', ws)) with
                | Eq => Some f'
                | _ => None
                end
            | _ => None
            end)
          D'.

      Lemma compare_refl_eq : forall y,
          Reduced.DependencyElt.compare y y = Eq.
      Proof. intro y; apply DependencyEltFacts.compare_eq_iff; reflexivity. Qed.

      Lemma mem_gatherF : forall D' q n v m ws f,
          Feature.FSet.In f (gatherF D' q n v m ws) <->
          Reduced.DependencyRel.In (q, (Name.IntermediateF n v m f, ws)) D'.
      Proof.
        intros D' q n v m ws f; unfold gatherF; rewrite SOdf.mem_filterMap.
        split.
        - intros [[q' [h ws']] [Hy E]]; destruct h; cbn beta iota in E;
            try discriminate.
          destruct (Reduced.DependencyElt.compare _ _) eqn:C;
            try discriminate.
          apply DependencyEltFacts.compare_eq_iff in C.
          injection E as <-; rewrite <- C; exact Hy.
        - intro H; exists (q, (Name.IntermediateF n v m f, ws)).
          split; [exact H | cbn beta iota; rewrite compare_refl_eq].
          reflexivity.
      Qed.

      Lemma mem_gatherA : forall D' q n v f m ws f',
          Feature.FSet.In f' (gatherA D' q n v f m ws) <->
          Reduced.DependencyRel.In (q, (Name.IntermediateA n v f m f', ws))
            D'.
      Proof.
        intros D' q n v f m ws f'; unfold gatherA; rewrite SOdf.mem_filterMap.
        split.
        - intros [[q' [h ws']] [Hy E]]; destruct h; cbn beta iota in E;
            try discriminate.
          destruct (Reduced.DependencyElt.compare _ _) eqn:C;
            try discriminate.
          apply DependencyEltFacts.compare_eq_iff in C.
          injection E as <-; rewrite <- C; exact Hy.
        - intro H; exists (q, (Name.IntermediateA n v f m f', ws)).
          split; [exact H | cbn beta iota; rewrite compare_refl_eq].
          reflexivity.
      Qed.

      Module SOfl :=
        SetOps Reduced.DependencyElt Feature.ParameterisedDependencyElt
          Reduced.DependencyRel Feature.ParameterisedDependencyRel.
      Definition liftDepsF (D' : Reduced.DependencyRel.t)
          : Feature.ParameterisedDependencyRel.t :=
        SOfl.filterMap (fun '(q, (h, ws)) =>
            match q, h with
            | (Name.GranularOrig _ _, _), Name.Intermediate n v m =>
                Some ((n, v), (m, (liftVS ws, gatherF D' q n v m ws)))
            | _, _ => None
            end)
          D'.

      Module SOal :=
        SetOps Reduced.DependencyElt Feature.AdditionalDependencyElt
          Reduced.DependencyRel Feature.AdditionalDependencyRel.
      Definition liftDepsA (D' : Reduced.DependencyRel.t)
          : Feature.AdditionalDependencyRel.t :=
        SOal.filterMap (fun '(q, (h, ws)) =>
            match q, h with
            | (Name.GranularFeaturePackage _ f _, _), Name.Intermediate n v m =>
                Some (((n, v), f), (m, (liftVS ws, gatherA D' q n v f m ws)))
            | _, _ => None
            end)
          D'.

      Definition lift (g : V.t -> G.t) (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) :
          PackageSet.t * Feature.SupportRel.t *
            Feature.ParameterisedDependencyRel.t *
            Feature.AdditionalDependencyRel.t :=
        (liftReal g R', liftSupport g R', liftDepsF D', liftDepsA D').

      Definition restrictReal (R : PackageSet.t)
          (support : Feature.SupportRel.t) : Feature.SupportRel.t :=
        Feature.SupportRel.filter (fun '(p, _) => PackageSet.mem p R) support.

      Lemma mem_restrictReal : forall R support p f,
          Feature.SupportRel.In (p, f) (restrictReal R support) <->
          Feature.SupportRel.In (p, f) support /\ PackageSet.In p R.
      Proof.
        intros R support p f; unfold restrictReal.
        rewrite Feature.SupportRel.filter_spec'; cbn beta iota.
        rewrite PackageSet.mem_spec; reflexivity.
      Qed.

      Module ParameterisedEltFacts :=
        UOTCompareFacts Feature.ParameterisedDependencyElt.
      Module SOpf :=
        SetOps Feature.ParameterisedDependencyElt F
          Feature.ParameterisedDependencyRel Feature.FSet.
      Definition mergedFsF (Df : Feature.ParameterisedDependencyRel.t)
          (p : Package.t) (m : N.t) (vs : VSet.t) : Feature.FSet.t :=
        SOpf.unionMap (fun '(p', (m', (vs', fs'))) =>
            match Feature.ParameterisedDependencyElt.compare
                    (p', (m', (vs', Feature.FSet.empty)))
                    (p, (m, (vs, Feature.FSet.empty))) with
            | Eq => fs'
            | _ => Feature.FSet.empty
            end)
          Df.

      Module SOpp :=
        SetOps Feature.ParameterisedDependencyElt
          Feature.ParameterisedDependencyElt
          Feature.ParameterisedDependencyRel
          Feature.ParameterisedDependencyRel.
      (* Entries agreeing on depender, name and version set share their
         intermediate, so the reduction keeps only their features' union. *)
      Definition mergeDepsF (Df : Feature.ParameterisedDependencyRel.t)
          : Feature.ParameterisedDependencyRel.t :=
        SOpp.map (fun '(p, (m, (vs, _))) =>
            (p, (m, (vs, mergedFsF Df p m vs))))
          Df.

      Module AdditionalEltFacts :=
        UOTCompareFacts Feature.AdditionalDependencyElt.
      Module SOaf :=
        SetOps Feature.AdditionalDependencyElt F
          Feature.AdditionalDependencyRel Feature.FSet.
      Definition mergedFsA (Da : Feature.AdditionalDependencyRel.t)
          (pf : Feature.PackageF.t) (m : N.t) (vs : VSet.t) : Feature.FSet.t :=
        SOaf.unionMap (fun '(pf', (m', (vs', fs'))) =>
            match Feature.AdditionalDependencyElt.compare
                    (pf', (m', (vs', Feature.FSet.empty)))
                    (pf, (m, (vs, Feature.FSet.empty))) with
            | Eq => fs'
            | _ => Feature.FSet.empty
            end)
          Da.

      Module SOaa :=
        SetOps Feature.AdditionalDependencyElt Feature.AdditionalDependencyElt
          Feature.AdditionalDependencyRel Feature.AdditionalDependencyRel.
      Definition mergeDepsA (Da : Feature.AdditionalDependencyRel.t)
          : Feature.AdditionalDependencyRel.t :=
        SOaa.map (fun '(pf, (m, (vs, _))) =>
            (pf, (m, (vs, mergedFsA Da pf m vs))))
          Da.

      Lemma mem_mergedFsF : forall Df p m vs f,
          Feature.FSet.In f (mergedFsF Df p m vs) <->
          exists fs, Feature.ParameterisedDependencyRel.In (p, (m, (vs, fs))) Df
            /\ Feature.FSet.In f fs.
      Proof.
        intros Df p m vs f; unfold mergedFsF; rewrite SOpf.mem_unionMap.
        split.
        - intros [[p' [m' [vs' fs']]] [Hd Hf]]; cbn beta iota in Hf.
          destruct (Feature.ParameterisedDependencyElt.compare _ _) eqn:C;
            try destruct (SOpf.empty_in _ Hf).
          apply ParameterisedEltFacts.compare_eq_iff in C.
          injection C; intros; subst; exists fs'; split; assumption.
        - intros [fs [Hd Hf]]; exists (p, (m, (vs, fs))).
          split; [exact Hd | cbn beta iota].
          match goal with
          | |- context [match ?c with Eq => _ | _ => _ end] =>
              replace c with Eq
                by (symmetry; apply ParameterisedEltFacts.compare_eq_iff;
                    reflexivity)
          end.
          exact Hf.
      Qed.

      Lemma mem_mergedFsA : forall Da pf m vs f,
          Feature.FSet.In f (mergedFsA Da pf m vs) <->
          exists fs, Feature.AdditionalDependencyRel.In (pf, (m, (vs, fs))) Da
            /\ Feature.FSet.In f fs.
      Proof.
        intros Da pf m vs f; unfold mergedFsA; rewrite SOaf.mem_unionMap.
        split.
        - intros [[pf' [m' [vs' fs']]] [Hd Hf]]; cbn beta iota in Hf.
          destruct (Feature.AdditionalDependencyElt.compare _ _) eqn:C;
            try destruct (SOaf.empty_in _ Hf).
          apply AdditionalEltFacts.compare_eq_iff in C.
          injection C; intros; subst; exists fs'; split; assumption.
        - intros [fs [Hd Hf]]; exists (pf, (m, (vs, fs))).
          split; [exact Hd | cbn beta iota].
          match goal with
          | |- context [match ?c with Eq => _ | _ => _ end] =>
              replace c with Eq
                by (symmetry; apply AdditionalEltFacts.compare_eq_iff;
                    reflexivity)
          end.
          exact Hf.
      Qed.

      Lemma mem_mergeDepsF : forall Df p m vs fs,
          Feature.ParameterisedDependencyRel.In (p, (m, (vs, fs)))
            (mergeDepsF Df) <->
          (exists fs0,
            Feature.ParameterisedDependencyRel.In (p, (m, (vs, fs0))) Df) /\
          fs = mergedFsF Df p m vs.
      Proof.
        intros Df p m vs fs; unfold mergeDepsF; rewrite SOpp.mem_map.
        split.
        - intros [[p' [m' [vs' fs']]] [Hd E]]; cbn beta iota in E.
          injection E; intros; subst.
          split; [exists fs'; exact Hd | reflexivity].
        - intros [[fs0 Hd] ->]; exists (p, (m, (vs, fs0))).
          split; [exact Hd | reflexivity].
      Qed.

      Lemma mem_mergeDepsA : forall Da pf m vs fs,
          Feature.AdditionalDependencyRel.In (pf, (m, (vs, fs)))
            (mergeDepsA Da) <->
          (exists fs0,
            Feature.AdditionalDependencyRel.In (pf, (m, (vs, fs0))) Da) /\
          fs = mergedFsA Da pf m vs.
      Proof.
        intros Da pf m vs fs; unfold mergeDepsA; rewrite SOaa.mem_map.
        split.
        - intros [[pf' [m' [vs' fs']]] [Hd E]]; cbn beta iota in E.
          injection E; intros; subst.
          split; [exists fs'; exact Hd | reflexivity].
        - intros [[fs0 Hd] ->]; exists (pf, (m, (vs, fs0))).
          split; [exact Hd | reflexivity].
      Qed.

      Definition normalForm (R : PackageSet.t)
          (support : Feature.SupportRel.t)
          (Df : Feature.ParameterisedDependencyRel.t)
          (Da : Feature.AdditionalDependencyRel.t) :
          PackageSet.t * Feature.SupportRel.t *
            Feature.ParameterisedDependencyRel.t *
            Feature.AdditionalDependencyRel.t :=
        (R, restrictReal R support, mergeDepsF Df, mergeDepsA Da).

      Theorem liftReal_reduceReal : forall R support Df Da g,
          liftReal g (reduceReal R support Df Da g) = R.
      Proof.
        intros R support Df Da g; apply PackageSet.ext; intros [n v].
        rewrite mem_liftReal, mem_reduceReal; split.
        - intro H; inversion H; subst.
          eapply Feature.Reduction.mem_reduceReal_orig; eassumption.
        - intro HR; apply RealOrig, Feature.Reduction.mem_reduceReal_orig.
          exact HR.
      Qed.

      Theorem liftSupport_reduceReal : forall R support Df Da g,
          liftSupport g (reduceReal R support Df Da g) =
          restrictReal R support.
      Proof.
        intros R support Df Da g; apply Feature.SupportRel.ext.
        intros [[n v] f].
        rewrite mem_liftSupport, mem_restrictReal, mem_reduceReal; split.
        - intro H; inversion H; subst.
          apply Feature.Reduction.mem_reduceReal_featurePackage; assumption.
        - intro H; apply RealFeaturePackage,
            Feature.Reduction.mem_reduceReal_featurePackage.
          exact H.
      Qed.

      Lemma gatherF_reduceDeps : forall R support Df Da g n v m vs,
          gatherF (reduceDeps R support Df Da g)
            (Name.GranularOrig n (g v), v) n v m (embedVS vs) =
          mergedFsF Df (n, v) m vs.
      Proof.
        intros R support Df Da g n v m vs; apply Feature.FSet.ext; intro f.
        rewrite mem_gatherF, mem_reduceDeps, mem_mergedFsF; split.
        - intro H; inversion H; subst.
          match goal with
          | E : embedVS _ = embedVS _ |- _ => apply embedVS_inj in E; subst
          end.
          eexists; split; eassumption.
        - intros (fs & Hd & Hf); eapply EdgeFDepToIntermediateFeat; eassumption.
      Qed.

      Lemma gatherA_reduceDeps : forall R support Df Da g n v f m vs,
          gatherA (reduceDeps R support Df Da g)
            (Name.GranularFeaturePackage n f (g v), v) n v f m (embedVS vs) =
          mergedFsA Da ((n, v), f) m vs.
      Proof.
        intros R support Df Da g n v f m vs; apply Feature.FSet.ext;
          intro f'.
        rewrite mem_gatherA, mem_reduceDeps, mem_mergedFsA; split.
        - intro H; inversion H; subst.
          match goal with
          | E : embedVS _ = embedVS _ |- _ => apply embedVS_inj in E; subst
          end.
          eexists; split; eassumption.
        - intros (fs & Hd & Hf); eapply EdgeADepToIntermediateFeat; eassumption.
      Qed.

      Theorem liftDepsF_reduceDeps : forall R support Df Da g,
          liftDepsF (reduceDeps R support Df Da g) = mergeDepsF Df.
      Proof.
        intros R support Df Da g; apply Feature.ParameterisedDependencyRel.ext.
        intros [[n v] [m [vs fs]]]; unfold liftDepsF.
        rewrite SOfl.mem_filterMap, mem_mergeDepsF; split.
        - intros [[[h1 u] [h2 ws]] [Hy E]]; destruct h1, h2;
            cbn beta iota in E; try discriminate E.
          injection E as <- <- <- <- <-; apply mem_reduceDeps in Hy.
          inversion Hy; subst.
          rewrite liftVS_embedVS, gatherF_reduceDeps.
          split; [eexists; eassumption | reflexivity].
        - intros [[fs0 Hd] ->].
          exists ((Name.GranularOrig n (g v), v),
                  (Name.Intermediate n v m, embedVS vs)); split;
            [apply mem_reduceDeps; eapply EdgeFDepToIntermediate; exact Hd |].
          cbn beta iota; rewrite liftVS_embedVS, gatherF_reduceDeps.
          reflexivity.
      Qed.

      Theorem liftDepsA_reduceDeps : forall R support Df Da g,
          liftDepsA (reduceDeps R support Df Da g) = mergeDepsA Da.
      Proof.
        intros R support Df Da g; apply Feature.AdditionalDependencyRel.ext.
        intros [[[n v] f] [m [vs fs]]]; unfold liftDepsA.
        rewrite SOal.mem_filterMap, mem_mergeDepsA; split.
        - intros [[[h1 u] [h2 ws]] [Hy E]]; destruct h1, h2;
            cbn beta iota in E; try discriminate E.
          injection E as <- <- <- <- <- <-; apply mem_reduceDeps in Hy.
          inversion Hy; subst.
          rewrite liftVS_embedVS, gatherA_reduceDeps.
          split; [eexists; eassumption | reflexivity].
        - intros [[fs0 Hd] ->].
          exists ((Name.GranularFeaturePackage n f (g v), v),
                  (Name.Intermediate n v m, embedVS vs)); split;
            [apply mem_reduceDeps; eapply EdgeADepToIntermediate; exact Hd |].
          cbn beta iota; rewrite liftVS_embedVS, gatherA_reduceDeps.
          reflexivity.
      Qed.

      Theorem concurrent_feature_lift_reduce : forall R support Df Da g,
          lift g (reduceReal R support Df Da g) (reduceDeps R support Df Da g)
          = normalForm R support Df Da.
      Proof.
        intros R support Df Da g; unfold lift, normalForm.
        rewrite liftReal_reduceReal, liftSupport_reduceReal,
          liftDepsF_reduceDeps, liftDepsA_reduceDeps.
        reflexivity.
      Qed.

      Theorem concurrent_feature_lift_reduce_resolution_iff :
        forall R support Df Da g r S pi,
          IsResolution R (restrictReal R support) (mergeDepsF Df)
            (mergeDepsA Da) g r S pi <->
          IsResolution R support Df Da g r S pi.
      Proof.
        intros R support Df Da g r S pi; split;
          intros [Hsub Hroot [Hcf Hca] Hfun Hgran Hunif Hsupp Hps];
          constructor; try assumption.
        - split.
          + intros p fs_p HS n vs fs Hd.
            assert (Hm : Feature.ParameterisedDependencyRel.In
                           (p, (n, (vs, mergedFsF Df p n vs))) (mergeDepsF Df))
              by (apply mem_mergeDepsF; split; [exists fs |]; auto).
            destruct (Hcf _ _ HS _ _ _ Hm)
              as (v & Hv & (fs' & Hs' & HS') & Hpi).
            exists v; split; [exact Hv | split; [| exact Hpi]].
            exists fs'; split; [| exact HS'].
            intros f Hf; apply Hs', mem_mergedFsF; exists fs; auto.
          + intros p fs_p HS f0 Hf0 n vs fs Hd.
            assert (Hm : Feature.AdditionalDependencyRel.In
                           ((p, f0), (n, (vs, mergedFsA Da (p, f0) n vs)))
                           (mergeDepsA Da))
              by (apply mem_mergeDepsA; split; [exists fs |]; auto).
            destruct (Hca _ _ HS _ Hf0 _ _ _ Hm)
              as (v & Hv & (fs' & Hs' & HS') & Hpi).
            exists v; split; [exact Hv | split; [| exact Hpi]].
            exists fs'; split; [| exact HS'].
            intros f Hf; apply Hs', mem_mergedFsA; exists fs; auto.
        - intros p fs f HS Hf.
          exact (proj1 (proj1 (mem_restrictReal _ _ _ _) (Hsupp _ _ _ HS Hf))).
        - split.
          + intros p fs_p HS n vs fs Hm.
            apply mem_mergeDepsF in Hm; destruct Hm as [[fs0 Hd0] ->].
            destruct (Hcf _ _ HS _ _ _ Hd0)
              as (v & Hv & (fs' & _ & HS') & Hpi).
            exists v; split; [exact Hv | split; [| exact Hpi]].
            exists fs'; split; [| exact HS'].
            intros f Hf; apply mem_mergedFsF in Hf.
            destruct Hf as (fs1 & Hd1 & Hf1).
            destruct (Hcf _ _ HS _ _ _ Hd1)
              as (v1 & _ & (fs1' & Hs1 & HS1) & Hpi1).
            assert (v1 = v) as -> by exact (Hfun _ _ _ _ Hpi1 Hpi).
            rewrite (Hunif _ _ _ _ HS' HS1); exact (Hs1 _ Hf1).
          + intros p fs_p HS f0 Hf0 n vs fs Hm.
            apply mem_mergeDepsA in Hm; destruct Hm as [[fs0 Hd0] ->].
            destruct (Hca _ _ HS _ Hf0 _ _ _ Hd0)
              as (v & Hv & (fs' & _ & HS') & Hpi).
            exists v; split; [exact Hv | split; [| exact Hpi]].
            exists fs'; split; [| exact HS'].
            intros f Hf; apply mem_mergedFsA in Hf.
            destruct Hf as (fs1 & Hd1 & Hf1).
            destruct (Hca _ _ HS _ Hf0 _ _ _ Hd1)
              as (v1 & _ & (fs1' & Hs1 & HS1) & Hpi1).
            assert (v1 = v) as -> by exact (Hfun _ _ _ _ Hpi1 Hpi).
            rewrite (Hunif _ _ _ _ HS' HS1); exact (Hs1 _ Hf1).
        - intros p fs f HS Hf; apply mem_restrictReal.
          exact (conj (Hsupp _ _ _ HS Hf) (Hsub _ _ HS)).
      Qed.

      Lemma restrictReal_idem : forall R support,
          restrictReal R (restrictReal R support) = restrictReal R support.
      Proof.
        intros R support; apply Feature.SupportRel.ext; intros [p f].
        rewrite !mem_restrictReal; tauto.
      Qed.

      Lemma mergedFsF_mergeDepsF : forall Df p m vs,
          mergedFsF (mergeDepsF Df) p m vs = mergedFsF Df p m vs.
      Proof.
        intros Df p m vs; apply Feature.FSet.ext; intro f.
        rewrite (mem_mergedFsF (mergeDepsF Df)); split.
        - intros (fs & Hd & Hf); apply mem_mergeDepsF in Hd.
          destruct Hd as [_ ->]; exact Hf.
        - intro Hf; exists (mergedFsF Df p m vs); split; [| exact Hf].
          apply mem_mergedFsF in Hf; destruct Hf as (fs & Hd & _).
          apply mem_mergeDepsF; split; [exists fs; exact Hd | reflexivity].
      Qed.

      Lemma mergedFsA_mergeDepsA : forall Da pf m vs,
          mergedFsA (mergeDepsA Da) pf m vs = mergedFsA Da pf m vs.
      Proof.
        intros Da pf m vs; apply Feature.FSet.ext; intro f.
        rewrite (mem_mergedFsA (mergeDepsA Da)); split.
        - intros (fs & Hd & Hf); apply mem_mergeDepsA in Hd.
          destruct Hd as [_ ->]; exact Hf.
        - intro Hf; exists (mergedFsA Da pf m vs); split; [| exact Hf].
          apply mem_mergedFsA in Hf; destruct Hf as (fs & Hd & _).
          apply mem_mergeDepsA; split; [exists fs; exact Hd | reflexivity].
      Qed.

      Lemma mergeDepsF_idem : forall Df,
          mergeDepsF (mergeDepsF Df) = mergeDepsF Df.
      Proof.
        intro Df; apply Feature.ParameterisedDependencyRel.ext.
        intros [p [m [vs fs]]].
        rewrite (mem_mergeDepsF (mergeDepsF Df)), (mem_mergeDepsF Df),
          mergedFsF_mergeDepsF; split.
        - intros [[fs0 Hd] ->]; apply mem_mergeDepsF in Hd.
          split; [exact (proj1 Hd) | reflexivity].
        - intros [Hex ->]; split; [| reflexivity].
          exists (mergedFsF Df p m vs); apply mem_mergeDepsF.
          split; [exact Hex | reflexivity].
      Qed.

      Lemma mergeDepsA_idem : forall Da,
          mergeDepsA (mergeDepsA Da) = mergeDepsA Da.
      Proof.
        intro Da; apply Feature.AdditionalDependencyRel.ext.
        intros [pf [m [vs fs]]].
        rewrite (mem_mergeDepsA (mergeDepsA Da)), (mem_mergeDepsA Da),
          mergedFsA_mergeDepsA; split.
        - intros [[fs0 Hd] ->]; apply mem_mergeDepsA in Hd.
          split; [exact (proj1 Hd) | reflexivity].
        - intros [Hex ->]; split; [| reflexivity].
          exists (mergedFsA Da pf m vs); apply mem_mergeDepsA.
          split; [exact Hex | reflexivity].
      Qed.

      Theorem concurrent_feature_lift_reduce_idem : forall R support Df Da,
          normalForm R (restrictReal R support) (mergeDepsF Df)
            (mergeDepsA Da) =
          normalForm R support Df Da.
      Proof.
        intros R support Df Da; unfold normalForm.
        rewrite restrictReal_idem, mergeDepsF_idem, mergeDepsA_idem.
        reflexivity.
      Qed.

      Lemma mergedFsF_functional : forall Df p m vs fs,
          Feature.Reduction.Lifting.ParameterisedFunctionalInName Df ->
          Feature.ParameterisedDependencyRel.In (p, (m, (vs, fs))) Df ->
          mergedFsF Df p m vs = fs.
      Proof.
        intros Df p m vs fs Hfn Hd; apply Feature.FSet.ext; intro f.
        rewrite mem_mergedFsF; split.
        - intros (fs1 & Hd1 & Hf).
          destruct (Hfn _ _ _ _ _ _ Hd1 Hd) as [_ <-]; exact Hf.
        - intro Hf; exists fs; split; assumption.
      Qed.

      Lemma mergedFsA_functional : forall Da pf m vs fs,
          Feature.Reduction.Lifting.AdditionalFunctionalInName Da ->
          Feature.AdditionalDependencyRel.In (pf, (m, (vs, fs))) Da ->
          mergedFsA Da pf m vs = fs.
      Proof.
        intros Da pf m vs fs Hfn Hd; apply Feature.FSet.ext; intro f.
        rewrite mem_mergedFsA; split.
        - intros (fs1 & Hd1 & Hf).
          destruct (Hfn _ _ _ _ _ _ Hd1 Hd) as [_ <-]; exact Hf.
        - intro Hf; exists fs; split; assumption.
      Qed.

      Theorem normalForm_id : forall R support Df Da,
          Feature.Reduction.Lifting.GroundedIn support R ->
          Feature.Reduction.Lifting.ParameterisedFunctionalInName Df ->
          Feature.Reduction.Lifting.AdditionalFunctionalInName Da ->
          normalForm R support Df Da = (R, support, Df, Da).
      Proof.
        intros R support Df Da Hg HfF HfA; unfold normalForm.
        assert (restrictReal R support = support) as ->.
        { apply Feature.SupportRel.ext; intros [p f].
          rewrite mem_restrictReal; split; [tauto |].
          intro H; exact (conj H (Hg _ _ H)). }
        assert (mergeDepsF Df = Df) as ->.
        { apply Feature.ParameterisedDependencyRel.ext.
          intros [p [m [vs fs]]]; rewrite mem_mergeDepsF; split.
          - intros [[fs0 Hd] ->].
            rewrite (mergedFsF_functional _ _ _ _ _ HfF Hd); exact Hd.
          - intro Hd; split; [exists fs; exact Hd |].
            symmetry; exact (mergedFsF_functional _ _ _ _ _ HfF Hd). }
        assert (mergeDepsA Da = Da) as ->.
        { apply Feature.AdditionalDependencyRel.ext.
          intros [pf [m [vs fs]]]; rewrite mem_mergeDepsA; split.
          - intros [[fs0 Hd] ->].
            rewrite (mergedFsA_functional _ _ _ _ _ HfA Hd); exact Hd.
          - intro Hd; split; [exists fs; exact Hd |].
            symmetry; exact (mergedFsA_functional _ _ _ _ _ HfA Hd). }
        reflexivity.
      Qed.

      Theorem concurrent_feature_lift_reduce_id : forall R support Df Da g,
          Feature.Reduction.Lifting.GroundedIn support R ->
          Feature.Reduction.Lifting.ParameterisedFunctionalInName Df ->
          Feature.Reduction.Lifting.AdditionalFunctionalInName Da ->
          lift g (reduceReal R support Df Da g) (reduceDeps R support Df Da g)
          = (R, support, Df, Da).
      Proof.
        intros R support Df Da g Hg HfF HfA.
        rewrite concurrent_feature_lift_reduce.
        exact (normalForm_id _ _ _ _ Hg HfF HfA).
      Qed.

      Lemma mergeDepsF_of : forall Df p m vs fs,
          Feature.ParameterisedDependencyRel.In (p, (m, (vs, fs))) Df ->
          Feature.ParameterisedDependencyRel.In
            (p, (m, (vs, mergedFsF Df p m vs))) (mergeDepsF Df).
      Proof.
        intros Df p m vs fs Hd; apply mem_mergeDepsF.
        split; [exists fs; exact Hd | reflexivity].
      Qed.

      Lemma mergeDepsA_of : forall Da pf m vs fs,
          Feature.AdditionalDependencyRel.In (pf, (m, (vs, fs))) Da ->
          Feature.AdditionalDependencyRel.In
            (pf, (m, (vs, mergedFsA Da pf m vs))) (mergeDepsA Da).
      Proof.
        intros Da pf m vs fs Hd; apply mem_mergeDepsA.
        split; [exists fs; exact Hd | reflexivity].
      Qed.

      Lemma mergedFsF_of : forall Df p m vs fs f,
          Feature.ParameterisedDependencyRel.In (p, (m, (vs, fs))) Df ->
          Feature.FSet.In f fs -> Feature.FSet.In f (mergedFsF Df p m vs).
      Proof.
        intros Df p m vs fs f Hd Hf; apply mem_mergedFsF; exists fs; auto.
      Qed.

      Lemma mergedFsA_of : forall Da pf m vs fs f,
          Feature.AdditionalDependencyRel.In (pf, (m, (vs, fs))) Da ->
          Feature.FSet.In f fs -> Feature.FSet.In f (mergedFsA Da pf m vs).
      Proof.
        intros Da pf m vs fs f Hd Hf; apply mem_mergedFsA; exists fs; auto.
      Qed.

      Ltac nf_open :=
        repeat match goal with
        | H : Feature.ParameterisedDependencyRel.In _ (mergeDepsF _) |- _ =>
            apply mem_mergeDepsF in H; destruct H as [[? ?] ?]; subst
        | H : Feature.AdditionalDependencyRel.In _ (mergeDepsA _) |- _ =>
            apply mem_mergeDepsA in H; destruct H as [[? ?] ?]; subst
        | H : Feature.FSet.In _ (mergedFsF _ _ _ _) |- _ =>
            apply mem_mergedFsF in H; destruct H as (? & ? & ?)
        | H : Feature.FSet.In _ (mergedFsA _ _ _ _) |- _ =>
            apply mem_mergedFsA in H; destruct H as (? & ? & ?)
        | H : Feature.SupportRel.In _ (restrictReal _ _) |- _ =>
            apply mem_restrictReal in H; destruct H
        end.

      Ltac nf_close :=
        first [ eassumption
              | apply mem_restrictReal; split; eassumption
              | eapply mergeDepsF_of; eassumption
              | eapply mergeDepsA_of; eassumption
              | eapply mergedFsF_of; eassumption
              | eapply mergedFsA_of; eassumption ].

      Theorem reduceReal_normalForm : forall R support Df Da g,
          reduceReal R (restrictReal R support) (mergeDepsF Df)
            (mergeDepsA Da) g =
          reduceReal R support Df Da g.
      Proof.
        intros R support Df Da g; apply Reduced.PackageSet.ext; intro q.
        rewrite !mem_reduceReal; split; destruct 1.
        1, 7: apply RealOrig;
          rewrite Feature.Reduction.mem_reduceReal_orig in *; assumption.
        1, 6: apply RealFeaturePackage;
          rewrite Feature.Reduction.mem_reduceReal_featurePackage,
            ?mem_restrictReal in *; tauto.
        all: nf_open.
        all: first
          [ eapply RealFIntermediate; nf_close
          | eapply RealAIntermediate; nf_close
          | eapply RealFIntermediateF; nf_close
          | eapply RealAIntermediateA; nf_close ].
      Qed.

      Theorem reduceDeps_normalForm : forall R support Df Da g,
          reduceDeps R (restrictReal R support) (mergeDepsF Df)
            (mergeDepsA Da) g =
          reduceDeps R support Df Da g.
      Proof.
        intros R support Df Da g; apply Reduced.DependencyRel.ext; intro y.
        rewrite !mem_reduceDeps; split; destruct 1; nf_open;
          first [ eapply EdgeSupport; nf_close
                | eapply EdgeFDepToIntermediate; nf_close
                | eapply EdgeFIntermediateToOrig; nf_close
                | eapply EdgeFDepToIntermediateFeat; nf_close
                | eapply EdgeFIntermediateToFeat; nf_close
                | eapply EdgeFIntermediateFeatToIntermediate; nf_close
                | eapply EdgeADepToIntermediate; nf_close
                | eapply EdgeAIntermediateToOrig; nf_close
                | eapply EdgeADepToIntermediateFeat; nf_close
                | eapply EdgeAIntermediateToFeat; nf_close
                | eapply EdgeAIntermediateFeatToIntermediate; nf_close ].
      Qed.
    End Lifting.
  End Reduction.
End ConcurrentFeature.
