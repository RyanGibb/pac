From Stdlib Require Import Orders List Bool.
From PackageCalculus Require Import Prelude Core Feature.

(* The carrying variant, for Feature.  The lift goes into Feature over the
   reduction's own names, so every core package is a package of W: an
   original package, or a feature package carried as a package of its own.
   Decode and encode are the reduction's own on the feature packages the
   lift recognises, and the identity on everything it carries. *)
Module CarryFeature (N V F : UsualOrderedType).
  Module Fe := Feature N V F.
  Import Fe.Reduction.
  Module C := Fe.Reduction.Reduced.
  Module W := Feature NameOT V F.
  Module NEqb := UOTEqb N.
  Module VEqb := UOTEqb V.

  (* W's packages and the core's are the same pairs. *)
  Definition toCore (p : W.Package.t) : C.Package.t := p.
  Definition fromCore (q : C.Package.t) : W.Package.t := q.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
  Proof. reflexivity. Qed.

  Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
  Proof. reflexivity. Qed.

  (* An instance of Feature, read in the wider names. *)
  Definition embedPkgW (p : Fe.Package.t) : W.Package.t :=
    let '(n, v) := p in (Name.Orig n, v).

  Module SOv := SetOps V V Fe.VSet W.VSet.
  Module SOf := SetOps F F Fe.FSet W.FSet.
  Definition embedVSW (vs : Fe.VSet.t) : W.VSet.t := SOv.map (fun v => v) vs.
  Definition embedFSW (fs : Fe.FSet.t) : W.FSet.t := SOf.map (fun f => f) fs.

  Module SOp := SetOps Fe.Package W.Package Fe.PackageSet W.PackageSet.
  Module SOs := SetOps Fe.PackageF W.PackageF Fe.SupportRel W.SupportRel.
  Module SOdf := SetOps Fe.ParameterisedDependencyElt
    W.ParameterisedDependencyElt Fe.ParameterisedDependencyRel
    W.ParameterisedDependencyRel.
  Module SOda := SetOps Fe.AdditionalDependencyElt
    W.AdditionalDependencyElt Fe.AdditionalDependencyRel
    W.AdditionalDependencyRel.

  Definition embedW (I : Fe.Inst) : W.Inst :=
    W.MkInst (SOp.map embedPkgW (Fe.inst_real I))
      (SOs.map (fun '(p, f) => (embedPkgW p, f)) (Fe.inst_support I))
      (SOdf.map (fun '(p, (n, (vs, fs))) =>
                   (embedPkgW p, (Name.Orig n, (embedVSW vs, embedFSW fs))))
         (Fe.inst_depsF I))
      (SOda.map (fun '((p, f), (n, (vs, fs))) =>
                   ((embedPkgW p, f),
                    (Name.Orig n, (embedVSW vs, embedFSW fs))))
         (Fe.inst_depsA I))
      (embedPkgW (Fe.inst_root I)).

  Module SOr := SetOps Fe.Featured W.Featured Fe.FeaturedSet W.FeaturedSet.
  Definition embedRes (S : Fe.FeaturedSet.t) : W.FeaturedSet.t :=
    SOr.map (fun '(p, fs) => (embedPkgW p, embedFSW fs)) S.

  (* A feature package the lift recognises: J supports its feature on its
     own package. *)
  Definition recognised (J : W.Inst) (n : N.t) (f : F.t) (v : V.t) : bool :=
    W.SupportRel.mem ((Name.Orig n, v), f) (W.inst_support J).

  Module SOe := SetOps W.Featured C.Package W.FeaturedSet C.PackageSet.
  Module SOfc := SetOps F C.Package W.FSet C.PackageSet.

  (* The reduction's encode: a chosen feature f of (Orig n, v) brings its
     feature package, and every chosen package maps to itself.  J is not
     read: a chosen feature is supported in J, so already recognised.  A
     feature of a carried package has no core name. *)
  Definition encodeW (_ : W.Inst) (S : W.FeaturedSet.t) : C.PackageSet.t :=
    C.PackageSet.union (SOe.map (fun '(p, _) => toCore p) S)
      (SOe.unionMap (fun '((m, v), fs) =>
          match m with
          | Name.Orig n => SOfc.map (fun f => (Name.FeaturePackage n f, v)) fs
          | Name.FeaturePackage _ _ => C.PackageSet.empty
          end) S).

  Module SOcf := SetOps C.Package F C.PackageSet W.FSet.
  Definition featsW (J : W.Inst) (n : N.t) (v : V.t) (S' : C.PackageSet.t) :
      W.FSet.t :=
    SOcf.filterMap (fun q =>
        match q with
        | (Name.FeaturePackage n' f, v') =>
            if NEqb.eqb n' n && VEqb.eqb v' v && recognised J n f v
            then Some f else None
        | _ => None
        end) S'.

  Module SOdc := SetOps C.Package W.Featured C.PackageSet W.FeaturedSet.

  (* The reduction's decode: a recognised feature package becomes a feature
     of its own package; every other core package maps to itself, with no
     feature. *)
  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) : W.FeaturedSet.t :=
    SOdc.filterMap (fun q =>
        match q with
        | (Name.Orig n, v) => Some (fromCore q, featsW J n v S')
        | (Name.FeaturePackage n f, v) =>
            if recognised J n f v then None
            else Some (fromCore q, W.FSet.empty)
        end) S'.

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S, W.IsResolution J S -> C.IsResolution I' (encodeW J S).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' -> W.IsResolution J (decodeW J S').

  (* The lift takes only what the reduction erases, here nothing: the
     root it reads off the core. *)
  Definition CarryInput := unit.
  Definition carryInput (_ : Fe.Inst) : CarryInput := tt.

  Definition Liftable (I' : C.Inst) : Prop :=
    exists J, Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : CarryInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, Fe.AsLift.RoundTripHyp I ->
        lift (carryInput I) (Fe.AsReduction.reduce I) =
        embedW (Fe.AsLift.normalForm I).

    Parameter StructuralHyp : CarryInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        Fe.AsReduction.SoundnessHyp I -> Fe.AsReduction.CompletenessHyp I ->
        Fe.AsLift.RoundTripHyp I ->
        StructuralHyp (carryInput I) (Fe.AsReduction.reduce I).

    Parameter lift_correct : forall c I', Liftable I' ->
        StructuralHyp c I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsCarryingLift.

  (* The codec, on the reduction's output. *)
  Lemma mem_embedFSW : forall fs f,
      W.FSet.In f (embedFSW fs) <-> Fe.FSet.In f fs.
  Proof.
    intros fs f; unfold embedFSW.
    exact (SOf.mem_map_inj (fun g => g) fs f (fun a b H => H)).
  Qed.

  Theorem encodeW_embedW : forall I S,
      encodeW (embedW (Lifting.normalForm I)) (embedRes S) =
      coreResolution S.
  Proof.
    intros I S; apply C.PackageSet.ext; intro q.
    unfold encodeW; rewrite C.PackageSet.union_spec, SOe.mem_map,
      SOe.mem_unionMap, mem_coreResolution; split.
    - intros [[y [Hy ->]] | [y [Hy Hq]]]; unfold embedRes in Hy;
        apply SOr.mem_map in Hy; destruct Hy as [[[n v] fs] [HS ->]].
      + left; exists n, v, fs; split; [exact HS | reflexivity].
      + cbn [embedPkgW] in Hq; apply SOfc.mem_map in Hq.
        destruct Hq as [f [Hf ->]]; right; exists n, v, fs, f.
        split; [exact HS | split; [apply mem_embedFSW; exact Hf |]].
        reflexivity.
    - intros [[n [v [fs [HS ->]]]] | [n [v [fs [f [HS [Hf ->]]]]]]].
      + left; exists (embedPkgW (n, v), embedFSW fs); split; [| reflexivity].
        apply SOr.mem_map; exists ((n, v), fs); split;
          [exact HS | reflexivity].
      + right; exists (embedPkgW (n, v), embedFSW fs); split.
        * apply SOr.mem_map; exists ((n, v), fs); split;
            [exact HS | reflexivity].
        * cbn [embedPkgW]; apply SOfc.mem_map; exists f.
          split; [apply mem_embedFSW; exact Hf | reflexivity].
  Qed.

  Lemma recognised_embedW : forall I n f v,
      recognised (embedW (Lifting.normalForm I)) n f v = true <->
      Fe.SupportRel.In ((n, v), f) (Fe.inst_support I) /\
      Fe.PackageSet.In (n, v) (Fe.inst_real I).
  Proof.
    intros I n f v; unfold recognised, embedW, Lifting.normalForm.
    cbn [W.inst_support Fe.inst_support Fe.inst_real].
    rewrite W.SupportRel.mem_spec, SOs.mem_map; split.
    - intros [[[n' v'] f'] [Hs E]]; cbn [embedPkgW] in E.
      injection E as -> -> ->.
      apply Lifting.mem_restrictSupport in Hs; exact Hs.
    - intro H; exists ((n, v), f); split; [| reflexivity].
      apply Lifting.mem_restrictSupport; exact H.
  Qed.

  Lemma mem_featsW : forall J n v S' f,
      W.FSet.In f (featsW J n v S') <->
      C.PackageSet.In (Name.FeaturePackage n f, v) S' /\
      recognised J n f v = true.
  Proof.
    intros J n v S' f; unfold featsW; rewrite SOcf.mem_filterMap; split.
    - intros [[[n' | n' f'] v'] [Hq E]]; cbn beta iota in E;
        [discriminate E |].
      destruct (NEqb.eqb n' n) eqn:En; cbn [andb] in E; [| discriminate E].
      destruct (VEqb.eqb v' v) eqn:Ev; cbn [andb] in E; [| discriminate E].
      destruct (recognised J n f' v) eqn:Er; [| discriminate E].
      injection E as <-.
      apply NEqb.eqb_true_iff in En; apply VEqb.eqb_true_iff in Ev; subst.
      split; [exact Hq | exact Er].
    - intros [Hq Hr]; exists (Name.FeaturePackage n f, v).
      split; [exact Hq | cbn beta iota].
      rewrite NEqb.eqb_refl, VEqb.eqb_refl, Hr; reflexivity.
  Qed.

  (* Every resolution of reduce I lies within its real packages, so every
     feature package in it is recognised. *)
  Theorem decodeW_embedW : forall I (U : C.PackageSet.t),
      C.PackageSet.Subset U (C.inst_real (reduce I)) ->
      decodeW (embedW (Lifting.normalForm I)) U =
      embedRes (featureResolution U).
  Proof.
    intros I U HU.
    assert (Hrec : forall n f v,
              C.PackageSet.In (Name.FeaturePackage n f, v) U ->
              recognised (embedW (Lifting.normalForm I)) n f v = true).
    { intros n f v H; apply recognised_embedW.
      apply HU in H; unfold reduce in H; cbn [C.inst_real] in H.
      apply mem_reduceReal_featurePackage in H; exact H. }
    assert (Hfeats : forall n v,
              featsW (embedW (Lifting.normalForm I)) n v U =
              embedFSW (featsOf n v U)).
    { intros n v; apply W.FSet.ext; intro f.
      rewrite mem_featsW, mem_embedFSW, featsOf_spec; split.
      - intros [H _]; exact H.
      - intro H; split; [exact H | exact (Hrec _ _ _ H)]. }
    apply W.FeaturedSet.ext; intro y.
    unfold decodeW, embedRes; rewrite SOdc.mem_filterMap, SOr.mem_map; split.
    - intros [[[n | n f] v] [Hq E]]; cbn beta iota in E.
      + injection E as <-; exists ((n, v), featsOf n v U); split.
        * apply mem_featureResolution; split; [exact Hq | reflexivity].
        * rewrite Hfeats; reflexivity.
      + rewrite (Hrec _ _ _ Hq) in E; discriminate E.
    - intros [[[n v] fs] [Hy ->]]; apply mem_featureResolution in Hy.
      destruct Hy as [Hq ->].
      exists (Name.Orig n, v); split; [exact Hq | cbn beta iota].
      rewrite Hfeats; reflexivity.
  Qed.
End CarryFeature.
