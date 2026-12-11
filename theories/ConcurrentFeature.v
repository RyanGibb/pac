From Stdlib Require Import MSets.
From PackageCalculus Require Import Prelude Core Feature.
From PackageCalculus Require Signatures.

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

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_support : Feature.SupportRel.t
    ; inst_depsF : Feature.ParameterisedDependencyRel.t
    ; inst_depsA : Feature.AdditionalDependencyRel.t
    ; inst_gran : V.t -> G.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : Feature.FeaturedSet.t)
      (pi : ParentRel.t) : Prop :=
    { res_subset : forall p fs, Feature.FeaturedSet.In (p, fs) S ->
        PackageSet.In p (inst_real I)
    ; res_root_mem : Feature.FeaturedSet.In (inst_root I, Feature.FSet.empty) S
    ; res_parent_closure :
        (forall p fs_p, Feature.FeaturedSet.In (p, fs_p) S ->
         forall n vs fs,
           Feature.ParameterisedDependencyRel.In (p, (n, (vs, fs)))
             (inst_depsF I) ->
         exists v, VSet.In v vs /\
           (exists fs', Feature.FSet.Subset fs fs' /\
              Feature.FeaturedSet.In ((n, v), fs') S) /\
           ParentRel.In ((n, v), p) pi) /\
        (forall p fs_p, Feature.FeaturedSet.In (p, fs_p) S ->
         forall f, Feature.FSet.In f fs_p ->
         forall n vs fs,
           Feature.AdditionalDependencyRel.In ((p, f), (n, (vs, fs)))
             (inst_depsA I) ->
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
          v <> v' -> inst_gran I v <> inst_gran I v'
    ; res_feature_unification :
        forall n v fs fs',
          Feature.FeaturedSet.In ((n, v), fs) S ->
          Feature.FeaturedSet.In ((n, v), fs') S -> fs = fs'
    ; res_support_mem :
        forall p fs f,
          Feature.FeaturedSet.In (p, fs) S -> Feature.FSet.In f fs ->
          Feature.SupportRel.In (p, f) (inst_support I)
    ; res_parent_subset :
        forall q p, ParentRel.In (q, p) pi ->
          (exists fs_q, Feature.FeaturedSet.In (q, fs_q) S) /\
          (exists fs_p, Feature.FeaturedSet.In (p, fs_p) S) }.

  Definition ParentDependency (I : Inst) (S : Feature.FeaturedSet.t)
      (pi : ParentRel.t) : Prop :=
    forall m u n v, ParentRel.In ((m, u), (n, v)) pi ->
      (exists vs fs,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I)) \/
      (exists fs_p f vs fs, Feature.FeaturedSet.In ((n, v), fs_p) S /\
         Feature.FSet.In f fs_p /\
         Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
           (inst_depsA I)).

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
    Module NFacts := UOTCompareFacts N.
    #[local] Hint Rewrite NFacts.compare_eq_iff : cmp_fconc.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_fconc.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_fconc.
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

    (* Orig is a name the reduction never produces: another ecosystem's
       name, entering the core. *)
    Module ReducedN.
      Inductive name : Type :=
      | Orig (n : N.t)
      | GranularOrig (n : N.t) (w : G.t)
      | GranularFeaturePackage (n : N.t) (f : F.t) (w : G.t)
      | Intermediate (n : N.t) (v : V.t) (m : N.t)
      | IntermediateF (n : N.t) (v : V.t) (m : N.t) (f : F.t)
      | IntermediateA (n : N.t) (v : V.t) (f : F.t) (m : N.t) (f' : F.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, _ => Lt
        | _, Orig _ => Gt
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
    End ReducedN.
    Module ReducedN_OT := UOTFromCompare ReducedN.

    Module Reduced := Core ReducedN_OT V.

    Definition granularOf (g : V.t -> G.t)
        (q : Feature.Reduction.Reduced.Package.t)
        : Reduced.Package.t :=
      match q with
      | (Feature.Reduction.ReducedN.Orig n, v) =>
          (ReducedN.GranularOrig n (g v), v)
      | (Feature.Reduction.ReducedN.FeaturePackage n f, v) =>
          (ReducedN.GranularFeaturePackage n f (g v), v)
      end.

    Definition embedOrigPkg (g : V.t -> G.t) (p : Package.t) :
        Reduced.Package.t :=
      let '(n, v) := p in (ReducedN.GranularOrig n (g v), v).

    Definition singVS (v : V.t) : Reduced.VSet.t := Reduced.VSet.singleton v.

    Module SOvv := SetOps V V VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvv.map (fun v => v) vs.

    Module SOqp :=
      SetOps Feature.Reduction.Reduced.Package Reduced.Package
        Feature.Reduction.Reduced.PackageSet Reduced.PackageSet.
    Definition granularReal (I : Inst) : Reduced.PackageSet.t :=
      SOqp.map (granularOf (inst_gran I))
        (Feature.Reduction.reduceReal
           (Feature.MkInst (inst_real I) (inst_support I) (inst_depsF I)
              (inst_depsA I) (inst_root I))).

    Module SOvp := SetOps V Reduced.Package VSet Reduced.PackageSet.
    Module SOfp :=
      SetOps Feature.ParameterisedDependencyElt Reduced.Package
      Feature.ParameterisedDependencyRel Reduced.PackageSet.
    Definition fIntermediateReal (Df : Feature.ParameterisedDependencyRel.t) :
        Reduced.PackageSet.t :=
      SOfp.unionMap (fun '((n, v), (m, (vs, _))) =>
          SOvp.map (fun u => (ReducedN.Intermediate n v m, u)) vs)
        Df.

    Module SOfsp := SetOps F Reduced.Package Feature.FSet Reduced.PackageSet.
    Definition fIntermediateFeatReal
        (Df : Feature.ParameterisedDependencyRel.t) : Reduced.PackageSet.t :=
      SOfp.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOvp.unionMap (fun u =>
              SOfsp.map (fun f => (ReducedN.IntermediateF n v m f, u)) fs)
            vs)
        Df.

    Module SOap :=
      SetOps Feature.AdditionalDependencyElt Reduced.Package
      Feature.AdditionalDependencyRel Reduced.PackageSet.
    Definition aIntermediateReal (Da : Feature.AdditionalDependencyRel.t) :
        Reduced.PackageSet.t :=
      SOap.unionMap (fun '(((n, v), _), (m, (vs, _))) =>
          SOvp.map (fun u => (ReducedN.Intermediate n v m, u)) vs)
        Da.

    Definition aIntermediateFeatReal (Da : Feature.AdditionalDependencyRel.t) :
        Reduced.PackageSet.t :=
      SOap.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOvp.unionMap (fun u =>
              SOfsp.map (fun f' => (ReducedN.IntermediateA n v f m f', u)) fs)
            vs)
        Da.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (granularReal I)
        (Reduced.PackageSet.union (fIntermediateReal (inst_depsF I))
           (Reduced.PackageSet.union (fIntermediateFeatReal (inst_depsF I))
              (Reduced.PackageSet.union (aIntermediateReal (inst_depsA I))
                 (aIntermediateFeatReal (inst_depsA I))))).

    Module SOsd :=
      SetOps Feature.PackageF Reduced.DependencyElt Feature.SupportRel
      Reduced.DependencyRel.
    Definition supportEdges (R : PackageSet.t) (support : Feature.SupportRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOsd.filterMap (fun '((n, v), f) =>
          if PackageSet.mem (n, v) R
          then Some ((ReducedN.GranularFeaturePackage n f (g v), v),
                     (ReducedN.GranularOrig n (g v), singVS v))
          else None)
        support.

    Module SOfd :=
      SetOps Feature.ParameterisedDependencyElt Reduced.DependencyElt
      Feature.ParameterisedDependencyRel Reduced.DependencyRel.
    Definition fDepToIntermediateEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.map (fun '((n, v), (m, (vs, _))) =>
          ((ReducedN.GranularOrig n (g v), v),
           (ReducedN.Intermediate n v m, embedVS vs)))
        Df.

    Module SOvd := SetOps V Reduced.DependencyElt VSet Reduced.DependencyRel.
    Definition fIntermediateToOrigEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, _))) =>
          SOvd.map (fun u =>
              ((ReducedN.Intermediate n v m, u),
               (ReducedN.GranularOrig m (g u), singVS u)))
            vs)
        Df.

    Module SOfsd :=
      SetOps F Reduced.DependencyElt Feature.FSet Reduced.DependencyRel.
    Definition fDepToIntermediateFeatEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOfsd.map (fun f =>
              ((ReducedN.GranularOrig n (g v), v),
               (ReducedN.IntermediateF n v m f, embedVS vs)))
            fs)
        Df.

    Definition fIntermediateToFeatEdges
        (Df : Feature.ParameterisedDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOvd.unionMap (fun u =>
              SOfsd.map (fun f =>
                  ((ReducedN.IntermediateF n v m f, u),
                   (ReducedN.GranularFeaturePackage m f (g u), singVS u)))
                fs)
            vs)
        Df.

    Definition fIntermediateFeatToIntermediateEdges
        (Df : Feature.ParameterisedDependencyRel.t) : Reduced.DependencyRel.t :=
      SOfd.unionMap (fun '((n, v), (m, (vs, fs))) =>
          SOfsd.unionMap (fun f =>
              SOvd.map (fun u =>
                  ((ReducedN.IntermediateF n v m f, u),
                   (ReducedN.Intermediate n v m, singVS u)))
                vs)
            fs)
        Df.

    Module SOad :=
      SetOps Feature.AdditionalDependencyElt Reduced.DependencyElt
      Feature.AdditionalDependencyRel Reduced.DependencyRel.
    Definition aDepToIntermediateEdges (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOad.map (fun '(((n, v), f), (m, (vs, _))) =>
          ((ReducedN.GranularFeaturePackage n f (g v), v),
           (ReducedN.Intermediate n v m, embedVS vs)))
        Da.

    Definition aIntermediateToOrigEdges (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), _), (m, (vs, _))) =>
          SOvd.map (fun u =>
              ((ReducedN.Intermediate n v m, u),
               (ReducedN.GranularOrig m (g u), singVS u)))
            vs)
        Da.

    Definition aDepToIntermediateFeatEdges
        (Da : Feature.AdditionalDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOfsd.map (fun f' =>
              ((ReducedN.GranularFeaturePackage n f (g v), v),
               (ReducedN.IntermediateA n v f m f', embedVS vs)))
            fs)
        Da.

    Definition aIntermediateToFeatEdges (Da : Feature.AdditionalDependencyRel.t)
        (g : V.t -> G.t) : Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOvd.unionMap (fun u =>
              SOfsd.map (fun f' =>
                  ((ReducedN.IntermediateA n v f m f', u),
                   (ReducedN.GranularFeaturePackage m f' (g u), singVS u)))
                fs)
            vs)
        Da.

    Definition aIntermediateFeatToIntermediateEdges
        (Da : Feature.AdditionalDependencyRel.t) : Reduced.DependencyRel.t :=
      SOad.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
          SOfsd.unionMap (fun f' =>
              SOvd.map (fun u =>
                  ((ReducedN.IntermediateA n v f m f', u),
                   (ReducedN.Intermediate n v m, singVS u)))
                vs)
            fs)
        Da.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union
        (supportEdges (inst_real I) (inst_support I) (inst_gran I))
      (Reduced.DependencyRel.union
         (fDepToIntermediateEdges (inst_depsF I) (inst_gran I))
      (Reduced.DependencyRel.union
         (fIntermediateToOrigEdges (inst_depsF I) (inst_gran I))
      (Reduced.DependencyRel.union
         (fDepToIntermediateFeatEdges (inst_depsF I) (inst_gran I))
      (Reduced.DependencyRel.union
         (fIntermediateToFeatEdges (inst_depsF I) (inst_gran I))
      (Reduced.DependencyRel.union
         (fIntermediateFeatToIntermediateEdges (inst_depsF I))
      (Reduced.DependencyRel.union
         (aDepToIntermediateEdges (inst_depsA I) (inst_gran I))
      (Reduced.DependencyRel.union
         (aIntermediateToOrigEdges (inst_depsA I) (inst_gran I))
      (Reduced.DependencyRel.union
         (aDepToIntermediateFeatEdges (inst_depsA I) (inst_gran I))
      (Reduced.DependencyRel.union
         (aIntermediateToFeatEdges (inst_depsA I) (inst_gran I))
         (aIntermediateFeatToIntermediateEdges (inst_depsA I))))))))))).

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
          | Feature.Reduction.ReducedN.name => destruct x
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

    Inductive RealMember (I : Inst) : Reduced.Package.t -> Prop :=
    | RealOrig : forall n v,
        Feature.Reduction.Reduced.PackageSet.In
          (Feature.Reduction.ReducedN.Orig n, v)
          (Feature.Reduction.reduceReal
             (Feature.MkInst (inst_real I) (inst_support I) (inst_depsF I)
                (inst_depsA I) (inst_root I))) ->
        RealMember I (ReducedN.GranularOrig n (inst_gran I v), v)
    | RealFeaturePackage : forall n f v,
        Feature.Reduction.Reduced.PackageSet.In
          (Feature.Reduction.ReducedN.FeaturePackage n f, v)
          (Feature.Reduction.reduceReal
             (Feature.MkInst (inst_real I) (inst_support I) (inst_depsF I)
                (inst_depsA I) (inst_root I))) ->
        RealMember I (ReducedN.GranularFeaturePackage n f (inst_gran I v), v)
    | RealFIntermediate : forall n v m vs fs u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          VSet.In u vs ->
        RealMember I (ReducedN.Intermediate n v m, u)
    | RealFIntermediateF : forall n v m vs fs u f,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          VSet.In u vs ->
        Feature.FSet.In f fs ->
        RealMember I (ReducedN.IntermediateF n v m f, u)
    | RealAIntermediate : forall n v f m vs fs u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
          VSet.In u vs ->
        RealMember I (ReducedN.Intermediate n v m, u)
    | RealAIntermediateA : forall n v f m vs fs u f',
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
          VSet.In u vs ->
        Feature.FSet.In f' fs ->
        RealMember I (ReducedN.IntermediateA n v f m f', u).
    #[local] Hint Constructors RealMember : fc_mem.

    Lemma mem_reduceReal : forall I (p : Reduced.Package.t),
        Reduced.PackageSet.In p (reduceReal I) <-> RealMember I p.
    Proof.
      intros I p; unfold reduceReal, granularReal,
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
    Inductive EncodedEdge (I : Inst) : Reduced.DependencyElt.t -> Prop :=
    | EdgeSupport : forall n v f,
        Feature.SupportRel.In ((n, v), f) (inst_support I) ->
        PackageSet.In (n, v) (inst_real I) ->
        EncodedEdge I
          ((ReducedN.GranularFeaturePackage n f (inst_gran I v), v),
           (ReducedN.GranularOrig n (inst_gran I v), singVS v))
    | EdgeFDepToIntermediate : forall n v m vs fs,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
        EncodedEdge I
          ((ReducedN.GranularOrig n (inst_gran I v), v),
           (ReducedN.Intermediate n v m, embedVS vs))
    | EdgeFIntermediateToOrig : forall n v m vs fs u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          VSet.In u vs ->
        EncodedEdge I
          ((ReducedN.Intermediate n v m, u),
           (ReducedN.GranularOrig m (inst_gran I u), singVS u))
    | EdgeFDepToIntermediateFeat : forall n v m vs fs f,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          Feature.FSet.In f fs ->
        EncodedEdge I
          ((ReducedN.GranularOrig n (inst_gran I v), v),
           (ReducedN.IntermediateF n v m f, embedVS vs))
    | EdgeFIntermediateToFeat : forall n v m vs fs u f,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          VSet.In u vs ->
        Feature.FSet.In f fs ->
        EncodedEdge I
          ((ReducedN.IntermediateF n v m f, u),
           (ReducedN.GranularFeaturePackage m f (inst_gran I u), singVS u))
    | EdgeFIntermediateFeatToIntermediate : forall n v m vs fs f u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          Feature.FSet.In f fs ->
        VSet.In u vs ->
        EncodedEdge I
          ((ReducedN.IntermediateF n v m f, u),
           (ReducedN.Intermediate n v m, singVS u))
    | EdgeADepToIntermediate : forall n v f m vs fs,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
        EncodedEdge I
          ((ReducedN.GranularFeaturePackage n f (inst_gran I v), v),
           (ReducedN.Intermediate n v m, embedVS vs))
    | EdgeAIntermediateToOrig : forall n v f m vs fs u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
          VSet.In u vs ->
        EncodedEdge I
          ((ReducedN.Intermediate n v m, u),
           (ReducedN.GranularOrig m (inst_gran I u), singVS u))
    | EdgeADepToIntermediateFeat : forall n v f m vs fs f',
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
        Feature.FSet.In f' fs ->
        EncodedEdge I
          ((ReducedN.GranularFeaturePackage n f (inst_gran I v), v),
           (ReducedN.IntermediateA n v f m f', embedVS vs))
    | EdgeAIntermediateToFeat : forall n v f m vs fs u f',
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
          VSet.In u vs ->
        Feature.FSet.In f' fs ->
        EncodedEdge I
          ((ReducedN.IntermediateA n v f m f', u),
           (ReducedN.GranularFeaturePackage m f' (inst_gran I u), singVS u))
    | EdgeAIntermediateFeatToIntermediate : forall n v f m vs fs f' u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
        Feature.FSet.In f' fs -> VSet.In u vs ->
        EncodedEdge I
          ((ReducedN.IntermediateA n v f m f', u),
           (ReducedN.Intermediate n v m, singVS u)).
    #[local] Hint Constructors EncodedEdge : fc_mem.

    Lemma mem_reduceDeps : forall I (y : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In y (reduceDeps I) <-> EncodedEdge I y.
    Proof.
      intros I y; unfold reduceDeps, supportEdges,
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

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I)
        (embedOrigPkg (inst_gran I) (inst_root I)).

    Module SOtf := SetOps Reduced.Package F Reduced.PackageSet Feature.FSet.
    (* As in Feature: decode by scanning the resolution, so nothing here needs
       the feature universe to be enumerable. *)
    Definition featsOf (g : V.t -> G.t) (n : N.t) (v : V.t)
        (S : Reduced.PackageSet.t) : Feature.FSet.t :=
      SOtf.filterMap (fun q =>
          match q with
          | (ReducedN.GranularFeaturePackage n' f w, v') =>
              if Reduced.Package.eq_dec
                (ReducedN.GranularFeaturePackage n' f w, v')
                   (ReducedN.GranularFeaturePackage n f (g v), v)
              then Some f
              else None
          | _ => None
          end)
        S.

    Module SOts :=
      SetOps Reduced.Package Feature.Featured Reduced.PackageSet
      Feature.FeaturedSet.
    Definition concurrentFeatureResolution (I : Inst)
        (S : Reduced.PackageSet.t) : Feature.FeaturedSet.t :=
      SOts.filterMap (fun p =>
          match p with
          | (ReducedN.GranularOrig n w, v) =>
              if G.eq_dec w (inst_gran I v)
              then Some ((n, v), featsOf (inst_gran I) n v S)
              else None
          | _ => None
          end)
        S.

    Module SOvpp := SetOps V ParentElt VSet ParentRel.
    Definition parentsOf (S : Reduced.PackageSet.t) (n : N.t)
        (v : V.t) (m : N.t)
        (vs : VSet.t) : ParentRel.t :=
      SOvpp.filterMap (fun u =>
          if Reduced.PackageSet.mem (ReducedN.Intermediate n v m, u) S
          then Some ((m, u), (n, v))
          else None)
        vs.

    Module SOfpp :=
      SetOps Feature.ParameterisedDependencyElt ParentElt
      Feature.ParameterisedDependencyRel ParentRel.
    Module SOapp :=
      SetOps Feature.AdditionalDependencyElt ParentElt
      Feature.AdditionalDependencyRel ParentRel.
    Definition parents (I : Inst) (S : Reduced.PackageSet.t) : ParentRel.t :=
      ParentRel.union
        (SOfpp.unionMap (fun '((n, v), (m, (vs, _))) =>
             if Reduced.PackageSet.mem
                  (ReducedN.GranularOrig n (inst_gran I v), v) S
             then parentsOf S n v m vs
             else ParentRel.empty)
           (inst_depsF I))
        (SOapp.unionMap (fun '(((n, v), f), (m, (vs, _))) =>
             if Reduced.PackageSet.mem
                  (ReducedN.GranularFeaturePackage n f (inst_gran I v), v) S
             then parentsOf S n v m vs
             else ParentRel.empty)
           (inst_depsA I)).

    Lemma featsOf_spec : forall g n v S f,
        Feature.FSet.In f (featsOf g n v S) <->
        Reduced.PackageSet.In (ReducedN.GranularFeaturePackage n f (g v), v) S.
    Proof.
      intros g n v S f; unfold featsOf; rewrite SOtf.mem_filterMap.
      split.
      - intros [[[n0 | n' w | n' f' w | n' v' m | n' v' m f'
                  | n' v' f' m f''] u]
                 [HS He]]; cbn beta iota in He; try discriminate.
        destruct (Reduced.Package.eq_dec
                    (ReducedN.GranularFeaturePackage n' f' w, u)
                    (ReducedN.GranularFeaturePackage n f' (g v), v)) as
                      [E | NE];
          [| discriminate].
        injection He as <-; rewrite <- E; exact HS.
      - intro HS; exists (ReducedN.GranularFeaturePackage n f (g v), v);
          split; [exact HS | cbn beta iota; apply dec_refl].
    Qed.

    Lemma mem_concurrentFeatureResolution :
      forall I (S : Reduced.PackageSet.t) n v fs,
        Feature.FeaturedSet.In ((n, v), fs)
          (concurrentFeatureResolution I S) <->
        Reduced.PackageSet.In (ReducedN.GranularOrig n (inst_gran I v), v) S /\
        fs = featsOf (inst_gran I) n v S.
    Proof.
      intros I S n v fs; unfold concurrentFeatureResolution;
        rewrite SOts.mem_filterMap.
      split.
      - intros [[[n00 | n0 w | n0 f w | n0 v1 m | n0 v1 m f | n0 v1 f m f'] v0]
                  [HeS Hy]];
          cbn beta iota in Hy; try discriminate.
        destruct (G.eq_dec w (inst_gran I v0)) as [-> | NE]; [| discriminate].
        injection Hy as <- <- <-; split; [exact HeS | reflexivity].
      - intros [HS ->].
        exists (ReducedN.GranularOrig n (inst_gran I v), v);
          split; [exact HS | cbn beta iota; apply dec_refl].
    Qed.

    Lemma mem_parentsOf : forall S n v m vs m' u n' v',
        ParentRel.In ((m', u), (n', v')) (parentsOf S n v m vs) <->
        VSet.In u vs /\
          Reduced.PackageSet.In (ReducedN.Intermediate n v m, u) S /\
        m' = m /\ n' = n /\ v' = v.
    Proof.
      intros S n v m vs m' u n' v'; unfold parentsOf.
      rewrite SOvpp.mem_filterMap_if;
        setoid_rewrite Reduced.PackageSet.mem_spec; split.
      - intros (u' & Hu & Hi & E); injection E as -> -> -> ->; auto.
      - intros (Hu & Hi & -> & -> & ->); exists u; auto.
    Qed.

    Lemma mem_parents : forall I (S : Reduced.PackageSet.t) m u n v,
        ParentRel.In ((m, u), (n, v)) (parents I S) <->
        Reduced.PackageSet.In (ReducedN.Intermediate n v m, u) S /\
        ((exists vs fs,
          Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
            (inst_depsF I) /\
            VSet.In u vs /\
              Reduced.PackageSet.In
                (ReducedN.GranularOrig n (inst_gran I v), v) S) \/
         (exists f vs fs,
           Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
             (inst_depsA I) /\
            VSet.In u vs /\
            Reduced.PackageSet.In
              (ReducedN.GranularFeaturePackage n f (inst_gran I v), v) S)).
    Proof.
      intros I S m u n v; unfold parents.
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
      forall R D r I S pi (q : Reduced.Package.t) n v m vs fs
        (j : F.t -> ReducedN.t),
        Reduced.IsResolution
          (Reduced.MkInst R D r) S -> Reduced.PackageSet.In q S ->
        (forall u, VSet.In u vs ->
           Reduced.PackageSet.In (ReducedN.Intermediate n v m, u) S ->
           ParentRel.In ((m, u), (n, v)) pi) ->
        Reduced.DependencyRel.In (q, (ReducedN.Intermediate n v m, embedVS vs))
          D ->
        (forall u, VSet.In u vs ->
           Reduced.DependencyRel.In ((ReducedN.Intermediate n v m, u),
             (ReducedN.GranularOrig m (inst_gran I u), singVS u)) D) ->
        (forall f, Feature.FSet.In f fs ->
           Reduced.DependencyRel.In (q, (j f, embedVS vs)) D) ->
        (forall f u, Feature.FSet.In f fs -> VSet.In u vs ->
           Reduced.DependencyRel.In
             ((j f, u), (ReducedN.Intermediate n v m, singVS u)) D) ->
        (forall f u, Feature.FSet.In f fs -> VSet.In u vs ->
           Reduced.DependencyRel.In ((j f, u),
             (ReducedN.GranularFeaturePackage m f (inst_gran I u), singVS u))
               D) ->
        exists u, VSet.In u vs /\
          (exists fs', Feature.FSet.Subset fs fs' /\
             Feature.FeaturedSet.In ((m, u), fs')
               (concurrentFeatureResolution I S)) /\
          ParentRel.In ((m, u), (n, v)) pi.
    Proof.
      intros R D r I S pi q n v m vs fs j [_ _ Hdep Huniq] HqS Hin Hd
        Hto Hfd Hback Hfwd.
      cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in Hdep.
      destruct (Hdep _ HqS _ _ Hd) as [u [Hu HiS]]; rewrite mem_embedVS in Hu.
      destruct (Hdep _ HiS _ _ (Hto u Hu)) as [w [Hw HoS]].
      apply mem_singVS in Hw; subst w.
      exists u; split; [exact Hu | split].
      - exists (featsOf (inst_gran I) m u S); split.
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
      forall (I : Inst) (S : Reduced.PackageSet.t),
        (forall f, ~ Feature.SupportRel.In (inst_root I, f) (inst_support I)) ->
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (concurrentFeatureResolution I S) (parents I S).
    Proof.
      intros I S Hnosupp Hres; unfold reduce in Hres.
      pose proof Hres as [Hsub Hroot Hdep Huniq].
      cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root]
        in Hsub, Hroot, Hdep.
      assert (HorigR : forall n v,
                 Reduced.PackageSet.In
                   (ReducedN.GranularOrig n (inst_gran I v), v) S ->
                 PackageSet.In (n, v) (inst_real I)).
      { intros n v HS; pose proof (Hsub _ HS) as HF.
        apply mem_reduceReal in HF; inversion HF; subst.
        match goal with
        | H : Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
            apply Feature.Reduction.mem_reduceReal_orig in H; exact H
        end. }
      assert (HfeatSup : forall n f v,
                 Reduced.PackageSet.In
                   (ReducedN.GranularFeaturePackage n f (inst_gran I v), v) S ->
                 Feature.SupportRel.In ((n, v), f) (inst_support I) /\
                   PackageSet.In (n, v) (inst_real I)).
      { intros n f v HS; pose proof (Hsub _ HS) as HF.
        apply mem_reduceReal in HF; inversion HF; subst.
        match goal with
        | H : Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
            apply Feature.Reduction.mem_reduceReal_featurePackage in H;
            exact H
        end. }
      constructor.
      - intros [n v] fs Hmem.
        rewrite mem_concurrentFeatureResolution in Hmem.
        destruct Hmem as [HS _].
        exact (HorigR n v HS).
      - destruct (inst_root I) as [n_r v_r] eqn:Er.
        rewrite ?Er in Hnosupp, Hroot.
        assert (Hfe : featsOf (inst_gran I) n_r v_r S = Feature.FSet.empty).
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
          apply (parent_closure_step _ _ _ I S _ _ n v m vs fs
                   (ReducedN.IntermediateF n v m) Hres HpS
                   (fun u Hu Hi => proj2 (mem_parents I S m u n v)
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
          apply (parent_closure_step _ _ _ I S _ _ n v m vs fs
                   (ReducedN.IntermediateA n v f m) Hres Hf
                   (fun u Hu Hi => proj2 (mem_parents I S m u n v)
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
        exact (Huniq (ReducedN.Intermediate n v m) _ _ (proj1 H1) (proj1 H2)).
      - intros n v v' fs fs' H1 H2 Hne Hg.
        rewrite mem_concurrentFeatureResolution in H1, H2.
        destruct H1 as [HS1 _]; destruct H2 as [HS2 _].
        rewrite Hg in HS1.
        assert (E : v = v')
          by exact (Huniq (ReducedN.GranularOrig n (inst_gran I v')) _ _ HS1
                    HS2).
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
                  Reduced.PackageSet.In
                    (ReducedN.GranularOrig n' (inst_gran I v'), v') S ->
                  exists fs, Feature.FeaturedSet.In ((n', v'), fs)
                               (concurrentFeatureResolution I S))
          by (intros n' v' HS; exists (featsOf (inst_gran I) n' v' S);
              apply mem_concurrentFeatureResolution; auto).
        destruct Hpi as [Hi [(vs & fs & HD & Hu & Hp)
                             | (f & vs & fs & HA & Hu & Hf)]];
          split; apply Hin.
        + destruct (Hdep _ Hi _ _ (proj2 (mem_reduceDeps _ _)
                     (EdgeFIntermediateToOrig _ n v m vs fs u HD Hu)))
            as [w [Hw HwS]].
          apply mem_singVS in Hw; subst w; exact HwS.
        + exact Hp.
        + destruct (Hdep _ Hi _ _ (proj2 (mem_reduceDeps _ _)
                     (EdgeAIntermediateToOrig _ n v f m vs fs u HA Hu)))
            as [w [Hw HwS]].
          apply mem_singVS in Hw; subst w; exact HwS.
        + destruct (HfeatSup _ _ _ Hf) as [Hs HR].
          destruct (Hdep _ Hf _ _ (proj2 (mem_reduceDeps _ _)
                     (EdgeSupport _ n v f Hs HR)))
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
    Definition coreResolution (I : Inst) (S_CF : Feature.FeaturedSet.t)
        (pi : ParentRel.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union
        (SOsw.map (fun '((n, v), _) =>
             (ReducedN.GranularOrig n (inst_gran I v), v)) S_CF)
        (Reduced.PackageSet.union
           (SOsw.unionMap (fun '((n, v), fs) =>
                SOfsp.map
                  (fun f =>
                     (ReducedN.GranularFeaturePackage n f (inst_gran I v), v))
                  fs)
              S_CF)
           (Reduced.PackageSet.union
              (SOfp.unionMap (fun '((n, v), (m, (vs, fs))) =>
                   SOvp.filterMap (fun u =>
                       if activeb S_CF pi (n, v) fs m u
                       then Some (ReducedN.Intermediate n v m, u)
                       else None)
                     vs)
                 (inst_depsF I))
              (Reduced.PackageSet.union
                 (SOap.unionMap (fun '(((n, v), _), (m, (vs, fs))) =>
                      SOvp.filterMap (fun u =>
                          if activeb S_CF pi (n, v) fs m u
                          then Some (ReducedN.Intermediate n v m, u)
                          else None)
                        vs)
                    (inst_depsA I))
                 (Reduced.PackageSet.union
                    (SOfp.unionMap (fun '((n, v), (m, (vs, fs))) =>
                         SOfsp.unionMap (fun f =>
                             SOvp.filterMap (fun u =>
                                 if activeb S_CF pi (n, v) fs m u
                                 then Some (ReducedN.IntermediateF n v m f, u)
                                 else None)
                               vs)
                           fs)
                       (inst_depsF I))
                    (SOap.unionMap (fun '(((n, v), f), (m, (vs, fs))) =>
                         SOfsp.unionMap (fun f' =>
                             SOvp.filterMap (fun u =>
                                 if activeb S_CF pi (n, v) fs m u
                                 then Some (ReducedN.IntermediateA n v f m f',
                                            u)
                                 else None)
                               vs)
                           fs)
                       (inst_depsA I)))))).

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

    Inductive CoreMember (I : Inst) (S_CF : Feature.FeaturedSet.t)
        (pi : ParentRel.t) : Reduced.Package.t -> Prop :=
    | CoreOrig : forall n v fs,
        Feature.FeaturedSet.In ((n, v), fs) S_CF ->
        CoreMember I S_CF pi (ReducedN.GranularOrig n (inst_gran I v), v)
    | CoreFeaturePackage : forall n v fs f,
        Feature.FeaturedSet.In ((n, v), fs) S_CF -> Feature.FSet.In f fs ->
        CoreMember I S_CF pi
          (ReducedN.GranularFeaturePackage n f (inst_gran I v), v)
    | CoreFIntermediate : forall n v m vs fs u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          VSet.In u vs ->
        activeb S_CF pi (n, v) fs m u = true ->
        CoreMember I S_CF pi (ReducedN.Intermediate n v m, u)
    | CoreAIntermediate : forall n v f m vs fs u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
          VSet.In u vs ->
        activeb S_CF pi (n, v) fs m u = true ->
        CoreMember I S_CF pi (ReducedN.Intermediate n v m, u)
    | CoreFIntermediateF : forall n v m vs fs f u,
        Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (inst_depsF I) ->
          Feature.FSet.In f fs ->
        VSet.In u vs -> activeb S_CF pi (n, v) fs m u = true ->
        CoreMember I S_CF pi (ReducedN.IntermediateF n v m f, u)
    | CoreAIntermediateA : forall n v f m vs fs f' u,
        Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (inst_depsA I) ->
        Feature.FSet.In f' fs -> VSet.In u vs ->
        activeb S_CF pi (n, v) fs m u = true ->
        CoreMember I S_CF pi (ReducedN.IntermediateA n v f m f', u).
    #[local] Hint Constructors CoreMember : fc_mem.

    Lemma mem_coreResolution : forall I S_CF pi (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution I S_CF pi) <->
        CoreMember I S_CF pi q.
    Proof.
      intros I S_CF pi q; unfold coreResolution.
      rewrite !Reduced.PackageSet.union_spec, SOsw.mem_map, SOsw.mem_unionMap,
        !SOfp.mem_unionMap, !SOap.mem_unionMap.
      split.
      - intro H;
          repeat match goal with H : _ \/ _ |- _ => destruct H as [H | H] end;
          mem_open; eauto with fc_mem.
      - destruct 1; pick_close.
    Qed.

    Theorem concurrent_feature_completeness :
      forall (I : Inst) (S_CF : Feature.FeaturedSet.t) (pi : ParentRel.t),
        IsResolution I S_CF pi ->
        Reduced.IsResolution (reduce I) (coreResolution I S_CF pi).
    Proof.
      intros I S_CF pi Hres.
      destruct Hres as [Hsubset Hrootm [Hpc Hpca] Hpif Hvg Hfu Hsm _].
      destruct (inst_root I) as [n_r v_r] eqn:Er.
      rewrite ?Er in Hrootm.
      unfold reduce; rewrite Er.
      constructor; cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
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
      forall I S_CF pi,
        IsResolution I S_CF pi ->
        concurrentFeatureResolution I (coreResolution I S_CF pi) = S_CF.
    Proof.
      intros I S_CF pi Hres.
      assert (Hfeats : forall n v fs,
        Feature.FeaturedSet.In ((n, v), fs) S_CF ->
                 featsOf (inst_gran I) n v (coreResolution I S_CF pi) = fs).
      { intros n v fs HS; apply Feature.FSet.ext; intro f.
        rewrite featsOf_spec, mem_coreResolution; split.
        - intro Hc; inversion Hc; subst.
          match goal with
          | H1 : Feature.FeaturedSet.In (?p, ?fs1) S_CF,
            H2 : Feature.FeaturedSet.In (?p, ?fs2) S_CF,
            Hf : Feature.FSet.In ?x ?fs2 |- Feature.FSet.In ?x ?fs1 =>
              rewrite <- (res_feature_unification _ _ _ Hres
                            _ _ _ _ H1 H2) in Hf; exact Hf
          end.
        - intro Hf; exact (CoreFeaturePackage _ _ _ n v fs f HS Hf). }
      apply Feature.FeaturedSet.ext; intros [[n v] fs].
      rewrite mem_concurrentFeatureResolution; split.
      - intros [Hc ->].
        rewrite mem_coreResolution in Hc; inversion Hc; subst.
        match goal with
        | HS : Feature.FeaturedSet.In ((_, _), _) S_CF |- _ =>
            rewrite (Hfeats _ _ _ HS); exact HS
        end.
      - intro HS; split.
        + apply mem_coreResolution; exact (CoreOrig _ _ _ n v fs HS).
        + rewrite (Hfeats _ _ _ HS); reflexivity.
    Qed.

    Lemma parents_coreResolution_iff :
      forall I S_CF pi,
        IsResolution I S_CF pi ->
        forall m u n v,
          ParentRel.In ((m, u), (n, v)) (parents I (coreResolution I S_CF pi))
          <-> ParentRel.In ((m, u), (n, v)) pi /\
          ((exists vs fs,
            Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
              (inst_depsF I)) \/
           (exists fs_p f vs fs, Feature.FeaturedSet.In ((n, v), fs_p) S_CF /\
              Feature.FSet.In f fs_p /\
              Feature.AdditionalDependencyRel.In
                (((n, v), f), (m, (vs, fs))) (inst_depsA I))).
    Proof.
      intros I S_CF pi Hres m u n v; rewrite mem_parents.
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
        + destruct (proj2 (res_parent_subset _ _ _ Hres _ _ Hpi))
            as [fs_p Hp].
          destruct (proj1 (res_parent_closure _ _ _ Hres)
                      _ _ Hp _ _ _ HD)
            as (w & Hw & Htk & Hpiw).
          assert (w = u) as ->
            by exact (res_pi_functional _ _ _ Hres _ _ _ _ Hpiw Hpi).
          split.
          * apply mem_coreResolution,
              (CoreFIntermediate _ _ _ n v m vs fs u HD Hw).
            apply activeb_iff; split; [exists fs_p; exact Hp |].
            split; [exact Htk | exact Hpi].
          * left; exists vs, fs; split; [exact HD | split; [exact Hw |]].
            apply mem_coreResolution; exact (CoreOrig _ _ _ n v fs_p Hp).
        + destruct (proj2 (res_parent_closure _ _ _ Hres)
                      _ _ Hp _ Hf _ _ _ HA)
            as (w & Hw & Htk & Hpiw).
          assert (w = u) as ->
            by exact (res_pi_functional _ _ _ Hres _ _ _ _ Hpiw Hpi).
          split.
          * apply mem_coreResolution,
              (CoreAIntermediate _ _ _ n v f m vs fs u HA Hw).
            apply activeb_iff; split; [exists fs_p; exact Hp |].
            split; [exact Htk | exact Hpi].
          * right; exists f, vs, fs; split; [exact HA | split; [exact Hw |]].
            apply mem_coreResolution.
            exact (CoreFeaturePackage _ _ _ n v fs_p f Hp Hf).
    Qed.

    Theorem concurrent_feature_retraction :
      forall I S_CF pi,
        IsResolution I S_CF pi ->
        ParentDependency I S_CF pi ->
        concurrentFeatureResolution I (coreResolution I S_CF pi) = S_CF
        /\ parents I (coreResolution I S_CF pi) = pi.
    Proof.
      intros I S_CF pi Hres Hdep.
      split; [exact (concurrentFeatureResolution_coreResolution
                       _ _ _ Hres) |].
      apply ParentRel.ext; intros [[m u] [n v]].
      rewrite (parents_coreResolution_iff _ _ _ Hres).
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
        forall I I' (y : Reduced.DependencyElt.t),
          PackageSet.Subset (inst_real I') (inst_real I) ->
          Feature.SupportRel.Subset (inst_support I') (inst_support I) ->
          Feature.ParameterisedDependencyRel.Subset (inst_depsF I')
            (inst_depsF I) ->
          Feature.AdditionalDependencyRel.Subset (inst_depsA I')
            (inst_depsA I) ->
          inst_gran I' = inst_gran I ->
          Reduced.DependencyRel.In y (reduceDeps I') ->
          Reduced.DependencyRel.In y (reduceDeps I).
      Proof.
        intros I I' y HR Hsup HDf HDa Hg; revert y.
        unfold reduceDeps, supportEdges, fDepToIntermediateEdges,
          fIntermediateToOrigEdges, fDepToIntermediateFeatEdges,
          fIntermediateToFeatEdges, fIntermediateFeatToIntermediateEdges,
          aDepToIntermediateEdges, aIntermediateToOrigEdges,
          aDepToIntermediateFeatEdges, aIntermediateToFeatEdges,
          aIntermediateFeatToIntermediateEdges.
        rewrite Hg.
        repeat apply SOsd.union_subset.
        - apply SOsd.filterMap_mono; [exact Hsup |].
          intros [[n v] f] z Hz; cbn beta iota in Hz |- *.
          destruct (PackageSet.mem (n, v) (inst_real I')) eqn:Em;
            [| discriminate Hz].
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

      Module ParameterisedDependencyRelFibred :=
        Feature.Reduction.Locality.ParameterisedDependencyRelFibred.
      Module PackageSetFibred := Feature.Reduction.Locality.PackageSetFibred.
      Module SupportRelFibred := Feature.Reduction.Locality.SupportRelFibred.
      Module AdditionalDependencyRelFibred :=
        Feature.Reduction.Locality.AdditionalDependencyRelFibred.

      Definition nameSubInst (I : Inst) (n : N.t) (w : G.t) : Inst :=
        {| inst_real := granFibre (inst_gran I) (inst_real I) n w
         ; inst_support := Feature.SupportRel.empty
         ; inst_depsF := Feature.ParameterisedDependencyRel.empty
         ; inst_depsA := Feature.AdditionalDependencyRel.empty
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_support := Feature.SupportRel.empty
         ; inst_depsF :=
             ParameterisedDependencyRelFibred.tailFibre (inst_depsF I) p
         ; inst_depsA := Feature.AdditionalDependencyRel.empty
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition featureNameSubInst (I : Inst) (n : N.t) (f : F.t)
          (w : G.t) : Inst :=
        {| inst_real := granFibre (inst_gran I) (inst_real I) n w
         ; inst_support :=
             Feature.Reduction.Locality.supportFibre (inst_support I) n f
         ; inst_depsF := Feature.ParameterisedDependencyRel.empty
         ; inst_depsA := Feature.AdditionalDependencyRel.empty
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition featurePkgSubInst (I : Inst) (p : Package.t) (f : F.t) :
          Inst :=
        {| inst_real := PackageSet.singleton p
         ; inst_support := Feature.SupportRel.singleton (p, f)
         ; inst_depsF := Feature.ParameterisedDependencyRel.empty
         ; inst_depsA :=
             AdditionalDependencyRelFibred.tailFibre (inst_depsA I) (p, f)
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition intermediateSubInst (I : Inst) (p : Package.t) (m : N.t) :
          Inst :=
        {| inst_real := PackageSet.empty
         ; inst_support := Feature.SupportRel.empty
         ; inst_depsF :=
             ParameterisedDependencyRelFibred.endsFibre (inst_depsF I) p m
         ; inst_depsA := pkgNodeFibre (inst_depsA I) p m
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition intermediateFSubInst (I : Inst) (p : Package.t) (m : N.t) :
          Inst :=
        {| inst_real := PackageSet.empty
         ; inst_support := Feature.SupportRel.empty
         ; inst_depsF :=
             ParameterisedDependencyRelFibred.endsFibre (inst_depsF I) p m
         ; inst_depsA := Feature.AdditionalDependencyRel.empty
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition intermediateASubInst (I : Inst) (p : Package.t) (f : F.t)
          (m : N.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_support := Feature.SupportRel.empty
         ; inst_depsF := Feature.ParameterisedDependencyRel.empty
         ; inst_depsA :=
             AdditionalDependencyRelFibred.endsFibre (inst_depsA I) (p, f) m
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Ltac sub_cbn :=
        unfold nameSubInst, pkgSubInst, featureNameSubInst, featurePkgSubInst,
          intermediateSubInst, intermediateFSubInst, intermediateASubInst
          in *;
        cbn [Feature.inst_real Feature.inst_support inst_real inst_support
          inst_depsF inst_depsA inst_gran] in *.

      Theorem versions_lookupGranularOrig : forall I n w,
          Reduced.versions (reduceReal I) (ReducedN.GranularOrig n w) =
          Reduced.versions (reduceReal (nameSubInst I n w))
            (ReducedN.GranularOrig n w).
      Proof.
        intros I n w; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst; sub_cbn; subst;
          refine (RealOrig _ _ _ _);
          rewrite Feature.Reduction.mem_reduceReal_orig in *; sub_cbn;
          rewrite mem_granFibre in *; intuition.
      Qed.

      Theorem dependees_lookupGranularOrig : forall I n v,
          Reduced.dependees (reduceDeps I)
            (ReducedN.GranularOrig n (inst_gran I v), v) =
          Reduced.dependees (reduceDeps (pkgSubInst I (n, v)))
            (ReducedN.GranularOrig n (inst_gran I v), v).
      Proof.
        intros I n v; apply Reduced.dependees_ext; intros [m vs].
        split; [| apply reduceDeps_mono; sub_cbn;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply ParameterisedDependencyRelFibred.tailFibre_subset
                  | apply Feature.AdditionalDependencyRel.empty_subset
                  | reflexivity]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - refine (EdgeFDepToIntermediate _ _ _ _ _ _ _); sub_cbn;
            apply ParameterisedDependencyRelFibred.mem_tailFibre;
            split; [eassumption | reflexivity].
        - refine (EdgeFDepToIntermediateFeat _ _ _ _ _ _ _ _ _);
            [sub_cbn; apply ParameterisedDependencyRelFibred.mem_tailFibre;
               split; [eassumption | reflexivity]
            | eassumption].
      Qed.

      Theorem versions_lookupGranularFeaturePackage : forall I n f w,
          Reduced.versions (reduceReal I)
            (ReducedN.GranularFeaturePackage n f w) =
          Reduced.versions (reduceReal (featureNameSubInst I n f w))
            (ReducedN.GranularFeaturePackage n f w).
      Proof.
        intros I n f w; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst; sub_cbn; subst;
          refine (RealFeaturePackage _ _ _ _ _);
          rewrite Feature.Reduction.mem_reduceReal_featurePackage in *;
          sub_cbn;
          rewrite mem_granFibre,
            Feature.Reduction.Locality.mem_supportFibre in *;
          intuition.
      Qed.

      Lemma dependees_lookupGranularFeaturePackage_any : forall I n v f,
          Reduced.dependees (reduceDeps I)
            (ReducedN.GranularFeaturePackage n f (inst_gran I v), v) =
          Reduced.dependees
            (reduceDeps
               {| inst_real := PackageSetFibred.idFibre (inst_real I) (n, v)
                ; inst_support :=
                    SupportRelFibred.idFibre (inst_support I) ((n, v), f)
                ; inst_depsF := Feature.ParameterisedDependencyRel.empty
                ; inst_depsA :=
                    AdditionalDependencyRelFibred.tailFibre (inst_depsA I)
                      ((n, v), f)
                ; inst_gran := inst_gran I
                ; inst_root := inst_root I |})
            (ReducedN.GranularFeaturePackage n f (inst_gran I v), v).
      Proof.
        intros I n v f; apply Reduced.dependees_ext; intros [m vs].
        split; [| apply reduceDeps_mono; sub_cbn;
                  [apply PackageSetFibred.idFibre_subset
                  | apply SupportRelFibred.idFibre_subset
                  | apply Feature.ParameterisedDependencyRel.empty_subset
                  | apply AdditionalDependencyRelFibred.tailFibre_subset
                  | reflexivity]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - refine (EdgeSupport _ _ _ _ _ _); sub_cbn;
            [apply SupportRelFibred.mem_idFibre;
               split; [eassumption | reflexivity]
            | apply PackageSetFibred.mem_idFibre; split;
                [eassumption | reflexivity]].
        - refine (EdgeADepToIntermediate _ _ _ _ _ _ _ _); sub_cbn;
            apply AdditionalDependencyRelFibred.mem_tailFibre;
            split; [eassumption | reflexivity].
        - refine (EdgeADepToIntermediateFeat _ _ _ _ _ _ _ _ _ _);
            [sub_cbn; apply AdditionalDependencyRelFibred.mem_tailFibre;
               split; [eassumption | reflexivity]
            | eassumption].
      Qed.

      (* The membership premise is what collapses the fibres to singletons. *)
      Theorem dependees_lookupGranularFeaturePackage : forall I n v f,
          Reduced.PackageSet.In
            (ReducedN.GranularFeaturePackage n f (inst_gran I v), v)
            (reduceReal I) ->
          Reduced.dependees (reduceDeps I)
            (ReducedN.GranularFeaturePackage n f (inst_gran I v), v) =
          Reduced.dependees (reduceDeps (featurePkgSubInst I (n, v) f))
            (ReducedN.GranularFeaturePackage n f (inst_gran I v), v).
      Proof.
        intros I n v f Hin.
        assert (Feature.SupportRel.In ((n, v), f) (inst_support I) /\
          PackageSet.In (n, v) (inst_real I))
          as [Hs HR].
        { apply mem_reduceReal in Hin; inversion Hin; subst.
          match goal with
          | H : Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
              apply Feature.Reduction.mem_reduceReal_featurePackage in H;
              exact H
          end. }
        assert (PackageSetFibred.idFibre (inst_real I) (n, v) =
          PackageSet.singleton (n, v)) as ER.
        { apply PackageSet.ext; intro p.
          rewrite PackageSetFibred.mem_idFibre, PackageSet.singleton_spec.
          split; [intros [_ E]; exact E
                 | intro E; split; [rewrite E; exact HR | exact E]]. }
        assert (SupportRelFibred.idFibre (inst_support I) ((n, v), f)
                = Feature.SupportRel.singleton ((n, v), f)) as ES.
        { apply Feature.SupportRel.ext; intro x.
          rewrite SupportRelFibred.mem_idFibre,
            Feature.SupportRel.singleton_spec.
          split; [intros [_ E]; exact E
                 | intro E; split; [rewrite E; exact Hs | exact E]]. }
        rewrite dependees_lookupGranularFeaturePackage_any, ER, ES; reflexivity.
      Qed.

      Theorem versions_lookupIntermediate : forall I n v m,
          Reduced.versions (reduceReal I) (ReducedN.Intermediate n v m) =
          Reduced.versions (reduceReal (intermediateSubInst I (n, v) m))
            (ReducedN.Intermediate n v m).
      Proof.
        intros I n v m; apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst; sub_cbn.
        - eapply RealFIntermediate; [| eassumption]; sub_cbn.
          apply ParameterisedDependencyRelFibred.mem_endsFibre;
            split; [eassumption | split; reflexivity].
        - eapply RealAIntermediate; [| eassumption]; sub_cbn.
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

      Theorem dependees_lookupIntermediate : forall I n v m u,
          Reduced.dependees (reduceDeps I) (ReducedN.Intermediate n v m, u) =
          Reduced.dependees (reduceDeps (intermediateSubInst I (n, v) m))
            (ReducedN.Intermediate n v m, u).
      Proof.
        intros I n v m u.
        apply Reduced.dependees_ext; intros [m' vs].
        split; [| apply reduceDeps_mono; sub_cbn;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply ParameterisedDependencyRelFibred.endsFibre_subset
                  | intros [[q f0] [m0 d]] Hq; apply mem_pkgNodeFibre in Hq;
                    destruct Hq as [Hq _]; exact Hq
                  | reflexivity]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - refine (EdgeFIntermediateToOrig _ _ _ _ _ _ _ _ _);
            [sub_cbn; apply ParameterisedDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption].
        - refine (EdgeAIntermediateToOrig _ _ _ _ _ _ _ _ _ _);
            [sub_cbn; apply mem_pkgNodeFibre;
               split; [eassumption | split; reflexivity]
            | eassumption].
      Qed.

      Theorem versions_lookupIntermediateF : forall I n v m f',
          Reduced.versions (reduceReal I) (ReducedN.IntermediateF n v m f') =
          Reduced.versions (reduceReal (intermediateFSubInst I (n, v) m))
            (ReducedN.IntermediateF n v m f').
      Proof.
        intros I n v m f'; apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst; sub_cbn.
        - eapply RealFIntermediateF; [| eassumption | eassumption]; sub_cbn.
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

      Theorem dependees_lookupIntermediateF : forall I n v m f' u,
          Reduced.dependees (reduceDeps I)
            (ReducedN.IntermediateF n v m f', u) =
          Reduced.dependees (reduceDeps (intermediateFSubInst I (n, v) m))
            (ReducedN.IntermediateF n v m f', u).
      Proof.
        intros I n v m f' u.
        apply Reduced.dependees_ext; intros [m' vs].
        split; [| apply reduceDeps_mono; sub_cbn;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply ParameterisedDependencyRelFibred.endsFibre_subset
                  | apply Feature.AdditionalDependencyRel.empty_subset
                  | reflexivity]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - refine (EdgeFIntermediateToFeat _ _ _ _ _ _ _ _ _ _ _);
            [sub_cbn; apply ParameterisedDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
        - eapply EdgeFIntermediateFeatToIntermediate;
            [sub_cbn; apply ParameterisedDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
      Qed.

      Theorem versions_lookupIntermediateA : forall I n v f m f',
          Reduced.versions (reduceReal I) (ReducedN.IntermediateA n v f m f') =
          Reduced.versions (reduceReal (intermediateASubInst I (n, v) f m))
            (ReducedN.IntermediateA n v f m f').
      Proof.
        intros I n v f m f'; apply Reduced.versions_ext; intro u.
        rewrite !mem_reduceReal.
        split; intro H; inversion H; subst; sub_cbn.
        - eapply RealAIntermediateA; [| eassumption | eassumption]; sub_cbn.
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

      Theorem dependees_lookupIntermediateA : forall I n v f m f' u,
          Reduced.dependees (reduceDeps I)
            (ReducedN.IntermediateA n v f m f', u) =
          Reduced.dependees (reduceDeps (intermediateASubInst I (n, v) f m))
            (ReducedN.IntermediateA n v f m f', u).
      Proof.
        intros I n v f m f' u.
        apply Reduced.dependees_ext; intros [m' vs].
        split; [| apply reduceDeps_mono; sub_cbn;
                  [apply PackageSet.empty_subset
                  | apply Feature.SupportRel.empty_subset
                  | apply Feature.ParameterisedDependencyRel.empty_subset
                  | apply AdditionalDependencyRelFibred.endsFibre_subset
                  | reflexivity]].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        inversion H; subst.
        - refine (EdgeAIntermediateToFeat _ _ _ _ _ _ _ _ _ _ _ _);
            [sub_cbn; apply AdditionalDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
        - eapply EdgeAIntermediateFeatToIntermediate;
            [sub_cbn; apply AdditionalDependencyRelFibred.mem_endsFibre;
               split; [eassumption | split; reflexivity]
            | eassumption | eassumption].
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
      Module GFacts := UOTCompareFacts G.

      (* The names carry v beside g v, so g is only checked, never inverted. *)
      Definition tryInvOrig (g : V.t -> G.t) (q : Reduced.Package.t)
          : option Package.t :=
        match q with
        | (ReducedN.GranularOrig n w, v) =>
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
        intros g [[n0 | n w | n f w | n v' m | n v' m f | n v' f m f'] v] p H;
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
          Reduced.PackageSet.In (ReducedN.GranularOrig n (g v), v) R'.
      Proof.
        intros g R' n v; unfold liftReal.
        exact (SOrp.mem_filterMap_inv (tryInvOrig g) (embedOrigPkg g)
                 (tryInvOrig_embed g) (tryInvOrig_some g) R' (n, v)).
      Qed.

      Definition embedFeaturePkg (g : V.t -> G.t) (x : Feature.PackageF.t)
          : Reduced.Package.t :=
        let '((n, v), f) := x in (ReducedN.GranularFeaturePackage n f (g v), v).

      Definition tryInvFeaturePkg (g : V.t -> G.t) (q : Reduced.Package.t)
          : option Feature.PackageF.t :=
        match q with
        | (ReducedN.GranularFeaturePackage n f w, v) =>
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
        intros g [[n0 | n w | n f w | n v' m | n v' m f | n v' f m f'] v] x H;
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
          Reduced.PackageSet.In (ReducedN.GranularFeaturePackage n f (g v), v)
            R'.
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
            | (_, (ReducedN.IntermediateF _ _ _ f, _)) =>
                match Reduced.DependencyElt.compare y
                        (q, (ReducedN.IntermediateF n v m f, ws)) with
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
            | (_, (ReducedN.IntermediateA _ _ _ _ f', _)) =>
                match Reduced.DependencyElt.compare y
                        (q, (ReducedN.IntermediateA n v f m f', ws)) with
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
          Reduced.DependencyRel.In (q, (ReducedN.IntermediateF n v m f, ws)) D'.
      Proof.
        intros D' q n v m ws f; unfold gatherF; rewrite SOdf.mem_filterMap.
        split.
        - intros [[q' [h ws']] [Hy E]]; destruct h; cbn beta iota in E;
            try discriminate.
          destruct (Reduced.DependencyElt.compare _ _) eqn:C;
            try discriminate.
          apply DependencyEltFacts.compare_eq_iff in C.
          injection E as <-; rewrite <- C; exact Hy.
        - intro H; exists (q, (ReducedN.IntermediateF n v m f, ws)).
          split; [exact H | cbn beta iota; rewrite compare_refl_eq].
          reflexivity.
      Qed.

      Lemma mem_gatherA : forall D' q n v f m ws f',
          Feature.FSet.In f' (gatherA D' q n v f m ws) <->
          Reduced.DependencyRel.In (q, (ReducedN.IntermediateA n v f m f', ws))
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
        - intro H; exists (q, (ReducedN.IntermediateA n v f m f', ws)).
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
            | (ReducedN.GranularOrig _ _, _), ReducedN.Intermediate n v m =>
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
            | (ReducedN.GranularFeaturePackage _ f _, _),
              ReducedN.Intermediate n v m =>
                Some (((n, v), f), (m, (liftVS ws, gatherA D' q n v f m ws)))
            | _, _ => None
            end)
          D'.

      Definition lift (g : V.t -> G.t) (r : Package.t) (I' : Reduced.Inst) :
          Inst :=
        {| inst_real := liftReal g (Reduced.inst_real I')
         ; inst_support := liftSupport g (Reduced.inst_real I')
         ; inst_depsF := liftDepsF (Reduced.inst_deps I')
         ; inst_depsA := liftDepsA (Reduced.inst_deps I')
         ; inst_gran := g
         ; inst_root := r |}.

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

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_support := restrictReal (inst_real I) (inst_support I)
         ; inst_depsF := mergeDepsF (inst_depsF I)
         ; inst_depsA := mergeDepsA (inst_depsA I)
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Theorem liftReal_reduceReal : forall I,
          liftReal (inst_gran I) (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intros [n v].
        rewrite mem_liftReal, mem_reduceReal; split.
        - intro H; inversion H; subst.
          match goal with
          | H : Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
              apply Feature.Reduction.mem_reduceReal_orig in H; exact H
          end.
        - intro HR; apply RealOrig, Feature.Reduction.mem_reduceReal_orig.
          exact HR.
      Qed.

      Theorem liftSupport_reduceReal : forall I,
          liftSupport (inst_gran I) (reduceReal I) =
          restrictReal (inst_real I) (inst_support I).
      Proof.
        intro I; apply Feature.SupportRel.ext.
        intros [[n v] f].
        rewrite mem_liftSupport, mem_restrictReal, mem_reduceReal; split.
        - intro H; inversion H; subst.
          match goal with
          | H : Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
              apply Feature.Reduction.mem_reduceReal_featurePackage in H;
              exact H
          end.
        - intro H; apply RealFeaturePackage,
            Feature.Reduction.mem_reduceReal_featurePackage.
          exact H.
      Qed.

      Lemma gatherF_reduceDeps : forall I n v m vs,
          gatherF (reduceDeps I)
            (ReducedN.GranularOrig n (inst_gran I v), v) n v m (embedVS vs) =
          mergedFsF (inst_depsF I) (n, v) m vs.
      Proof.
        intros I n v m vs; apply Feature.FSet.ext; intro f.
        rewrite mem_gatherF, mem_reduceDeps, mem_mergedFsF; split.
        - intro H; inversion H; subst.
          match goal with
          | E : embedVS _ = embedVS _ |- _ => apply embedVS_inj in E; subst
          end.
          eexists; split; eassumption.
        - intros (fs & Hd & Hf); eapply EdgeFDepToIntermediateFeat; eassumption.
      Qed.

      Lemma gatherA_reduceDeps : forall I n v f m vs,
          gatherA (reduceDeps I)
            (ReducedN.GranularFeaturePackage n f (inst_gran I v), v) n v f m
            (embedVS vs) =
          mergedFsA (inst_depsA I) ((n, v), f) m vs.
      Proof.
        intros I n v f m vs; apply Feature.FSet.ext; intro f'.
        rewrite mem_gatherA, mem_reduceDeps, mem_mergedFsA; split.
        - intro H; inversion H; subst.
          match goal with
          | E : embedVS _ = embedVS _ |- _ => apply embedVS_inj in E; subst
          end.
          eexists; split; eassumption.
        - intros (fs & Hd & Hf); eapply EdgeADepToIntermediateFeat; eassumption.
      Qed.

      Theorem liftDepsF_reduceDeps : forall I,
          liftDepsF (reduceDeps I) = mergeDepsF (inst_depsF I).
      Proof.
        intro I; apply Feature.ParameterisedDependencyRel.ext.
        intros [[n v] [m [vs fs]]]; unfold liftDepsF.
        rewrite SOfl.mem_filterMap, mem_mergeDepsF; split.
        - intros [[[h1 u] [h2 ws]] [Hy E]]; destruct h1, h2;
            cbn beta iota in E; try discriminate E.
          injection E as <- <- <- <- <-; apply mem_reduceDeps in Hy.
          inversion Hy; subst.
          rewrite liftVS_embedVS, gatherF_reduceDeps.
          split; [eexists; eassumption | reflexivity].
        - intros [[fs0 Hd] ->].
          exists ((ReducedN.GranularOrig n (inst_gran I v), v),
                  (ReducedN.Intermediate n v m, embedVS vs)); split;
            [apply mem_reduceDeps; eapply EdgeFDepToIntermediate; exact Hd |].
          cbn beta iota; rewrite liftVS_embedVS, gatherF_reduceDeps.
          reflexivity.
      Qed.

      Theorem liftDepsA_reduceDeps : forall I,
          liftDepsA (reduceDeps I) = mergeDepsA (inst_depsA I).
      Proof.
        intro I; apply Feature.AdditionalDependencyRel.ext.
        intros [[[n v] f] [m [vs fs]]]; unfold liftDepsA.
        rewrite SOal.mem_filterMap, mem_mergeDepsA; split.
        - intros [[[h1 u] [h2 ws]] [Hy E]]; destruct h1, h2;
            cbn beta iota in E; try discriminate E.
          injection E as <- <- <- <- <- <-; apply mem_reduceDeps in Hy.
          inversion Hy; subst.
          rewrite liftVS_embedVS, gatherA_reduceDeps.
          split; [eexists; eassumption | reflexivity].
        - intros [[fs0 Hd] ->].
          exists ((ReducedN.GranularFeaturePackage n f (inst_gran I v), v),
                  (ReducedN.Intermediate n v m, embedVS vs)); split;
            [apply mem_reduceDeps; eapply EdgeADepToIntermediate; exact Hd |].
          cbn beta iota; rewrite liftVS_embedVS, gatherA_reduceDeps.
          reflexivity.
      Qed.

      Theorem concurrent_feature_lift_round_trip : forall I,
          lift (inst_gran I) (inst_root I) (reduce I) = normalForm I.
      Proof.
        intro I; unfold lift, reduce, normalForm.
        cbn [Reduced.inst_real Reduced.inst_deps].
        rewrite liftReal_reduceReal, liftSupport_reduceReal,
          liftDepsF_reduceDeps, liftDepsA_reduceDeps.
        reflexivity.
      Qed.

      Theorem concurrent_feature_lift_resolutions :
        forall I S pi,
          IsResolution (normalForm I) S pi <-> IsResolution I S pi.
      Proof.
        intros [R support Df Da g r] S pi; unfold normalForm.
        cbn [inst_real inst_support inst_depsF inst_depsA inst_gran inst_root].
        split;
          intros [Hsub Hroot [Hcf Hca] Hfun Hgran Hunif Hsupp Hps];
          cbn [inst_real inst_support inst_depsF inst_depsA inst_gran
            inst_root] in *;
          constructor;
          cbn [inst_real inst_support inst_depsF inst_depsA inst_gran
            inst_root];
          try assumption.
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

      Theorem concurrent_feature_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intros [R support Df Da g r]; unfold normalForm.
        cbn [inst_real inst_support inst_depsF inst_depsA inst_gran inst_root].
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

      Theorem concurrent_feature_lift_reduce_id : forall I,
          Feature.Reduction.Lifting.GroundedIn (inst_support I) (inst_real I) ->
          Feature.Reduction.Lifting.ParameterisedFunctionalInName
            (inst_depsF I) ->
          Feature.Reduction.Lifting.AdditionalFunctionalInName (inst_depsA I) ->
          normalForm I = I.
      Proof.
        intros [R support Df Da g r] Hg HfF HfA; unfold normalForm.
        cbn [inst_real inst_support inst_depsF inst_depsA inst_gran inst_root]
          in *.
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
        cbn [inst_real inst_support inst_depsF inst_depsA inst_gran];
        first [ eassumption
              | apply mem_restrictReal; split; eassumption
              | eapply mergeDepsF_of; eassumption
              | eapply mergeDepsA_of; eassumption
              | eapply mergedFsF_of; eassumption
              | eapply mergedFsA_of; eassumption ].

      Theorem concurrent_feature_reduce_lift_reduce : forall I,
          reduceReal (normalForm I) = reduceReal I /\
          reduceDeps (normalForm I) = reduceDeps I.
      Proof.
        intros [R support Df Da g r]; unfold normalForm.
        cbn [inst_real inst_support inst_depsF inst_depsA inst_gran inst_root].
        split.
        - apply Reduced.PackageSet.ext; intro q.
          rewrite !mem_reduceReal; split; destruct 1;
            cbn [inst_real inst_support inst_depsF inst_depsA inst_gran
              inst_root] in *.
          1, 7: refine (RealOrig _ _ _ _);
            rewrite Feature.Reduction.mem_reduceReal_orig in *;
            cbn [Feature.inst_real inst_real] in *; assumption.
          1, 6: refine (RealFeaturePackage _ _ _ _ _);
            rewrite Feature.Reduction.mem_reduceReal_featurePackage in *;
            cbn [Feature.inst_real Feature.inst_support inst_real
              inst_support] in *;
            rewrite ?mem_restrictReal in *; tauto.
          all: nf_open.
          all: first
            [ eapply RealFIntermediate; nf_close
            | eapply RealAIntermediate; nf_close
            | eapply RealFIntermediateF; nf_close
            | eapply RealAIntermediateA; nf_close ].
        - apply Reduced.DependencyRel.ext; intro y.
          rewrite !mem_reduceDeps; split; destruct 1;
            cbn [inst_real inst_support inst_depsF inst_depsA inst_gran
              inst_root] in *;
            nf_open;
            first [ refine (EdgeSupport _ _ _ _ _ _); nf_close
                  | refine (EdgeFDepToIntermediate _ _ _ _ _ _ _); nf_close
                  | refine (EdgeFIntermediateToOrig _ _ _ _ _ _ _ _ _);
                      nf_close
                  | refine (EdgeFDepToIntermediateFeat _ _ _ _ _ _ _ _ _);
                      nf_close
                  | refine (EdgeFIntermediateToFeat _ _ _ _ _ _ _ _ _ _ _);
                      nf_close
                  | eapply EdgeFIntermediateFeatToIntermediate; nf_close
                  | refine (EdgeADepToIntermediate _ _ _ _ _ _ _ _); nf_close
                  | refine (EdgeAIntermediateToOrig _ _ _ _ _ _ _ _ _ _);
                      nf_close
                  | refine
                      (EdgeADepToIntermediateFeat _ _ _ _ _ _ _ _ _ _);
                      nf_close
                  | refine
                      (EdgeAIntermediateToFeat _ _ _ _ _ _ _ _ _ _ _ _);
                      nf_close
                  | eapply EdgeAIntermediateFeatToIntermediate; nf_close ].
      Qed.
    End Lifting.
  End Reduction.

  (* Feature's merge.  A depender's parents pick one version of a name, and
     feature unification one feature set of it, so resolutions are kept. *)
  Module Merge.
    Module FM := Feature.Merge.

    Definition merge (I : Inst) : Inst :=
      MkInst (inst_real I) (inst_support I) (FM.Param.merge (inst_depsF I))
        (FM.Addl.merge (inst_depsA I)) (inst_gran I) (inst_root I).

    Theorem merge_functionalInName : forall I,
        Feature.Reduction.Lifting.ParameterisedFunctionalInName
          (inst_depsF (merge I)) /\
        Feature.Reduction.Lifting.AdditionalFunctionalInName
          (inst_depsA (merge I)).
    Proof.
      intro I; split; intros k n vs fs vs' fs'.
      - exact (FM.Param.merge_functional (inst_depsF I) k n vs fs vs' fs').
      - exact (FM.Addl.merge_functional (inst_depsA I) k n vs fs vs' fs').
    Qed.

    Theorem merge_resolution_iff : forall I S pi,
        IsResolution (merge I) S pi <-> IsResolution I S pi.
    Proof.
      intros [R sup Df Da g r] S pi; unfold merge;
        cbn [inst_real inst_support inst_depsF inst_depsA inst_gran
             inst_root].
      split; intros [Hsub Hroot [Hpar Hadd] Hpf Hgr Hfu Hsup Hps];
        (assert (Hu : forall p n v v' fs fs',
                   Feature.FeaturedSet.In ((n, v), fs) S ->
                   ParentRel.In ((n, v), p) pi ->
                   Feature.FeaturedSet.In ((n, v'), fs') S ->
                   ParentRel.In ((n, v'), p) pi ->
                   v = v' /\ fs = fs')
           by (intros p n v v' fs fs' H Hp H' Hp';
               pose proof (Hpf _ _ _ _ Hp Hp') as <-;
               exact (conj eq_refl (Hfu _ _ _ _ H H'))));
        constructor; cbn [inst_real inst_support inst_depsF inst_depsA
                          inst_gran inst_root]; try assumption; split.
      - intros p fs_p Hp.
        refine (proj1 (FM.Param.closure_merge Df p
                         (fun n v fs => Feature.FeaturedSet.In ((n, v), fs) S)
                         (fun n v => ParentRel.In ((n, v), p) pi) (Hu p))
                  _).
        exact (Hpar p fs_p Hp).
      - intros p fs_p Hp f Hf.
        refine (proj1 (FM.Addl.closure_merge Da (p, f)
                         (fun n v fs => Feature.FeaturedSet.In ((n, v), fs) S)
                         (fun n v => ParentRel.In ((n, v), p) pi) (Hu p))
                  _).
        exact (Hadd p fs_p Hp f Hf).
      - intros p fs_p Hp.
        refine (proj2 (FM.Param.closure_merge Df p
                         (fun n v fs => Feature.FeaturedSet.In ((n, v), fs) S)
                         (fun n v => ParentRel.In ((n, v), p) pi) (Hu p))
                  _).
        exact (Hpar p fs_p Hp).
      - intros p fs_p Hp f Hf.
        refine (proj2 (FM.Addl.closure_merge Da (p, f)
                         (fun n v fs => Feature.FeaturedSet.In ((n, v), fs) S)
                         (fun n v => ParentRel.In ((n, v), p) pi) (Hu p))
                  _).
        exact (Hadd p fs_p Hp f Hf).
    Qed.
  End Merge.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := (Feature.FeaturedSet.t * ParentRel.t)%type.
    Definition IsResolution (I : Inst) (x : Resolution) :=
      IsResolution I (fst x) (snd x).
    Definition SoundnessHyp (I : Inst) :=
      forall f, ~ Feature.SupportRel.In (inst_root I, f) (inst_support I).
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :
        Resolution :=
      (Reduction.concurrentFeatureResolution I S, Reduction.parents I S).
    Definition encode (I : Inst) (x : Resolution) :=
      Reduction.coreResolution I (fst x) (snd x).
    Definition soundness I S (H : SoundnessHyp I) :=
      Reduction.concurrent_feature_soundness I S H.
    Definition completeness I x (_ : CompletenessHyp I) :=
      Reduction.concurrent_feature_completeness I (fst x) (snd x).
  End AsReduction.

  Module AsLift
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := ((V.t -> G.t) * Package.t)%type.
    Definition liftInput (I : Inst) : LiftInput := (inst_gran I, inst_root I).
    Definition RoundTripHyp (I : Inst) :=
      forall f, ~ Feature.SupportRel.In (inst_root I, f) (inst_support I).
    Definition ResolutionsHyp (_ : Inst) (_ : AsReduction.Resolution) :=
      True.
    Definition lift (J : LiftInput) := L.lift (fst J) (snd J).
    Definition normalForm := L.normalForm.
    Definition lift_round_trip I (_ : RoundTripHyp I) :=
      L.concurrent_feature_lift_round_trip I.
    Definition lift_resolutions I x (_ : ResolutionsHyp I x) :=
      L.concurrent_feature_lift_resolutions I (fst x) (snd x).
    Definition lift_idempotent := L.concurrent_feature_lift_idempotent.
  End AsLift.
End ConcurrentFeature.
