From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Feature.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Feature's lift.  W is Feature over the reduction's own names,
   so every core package is a package of W: an original package, or a
   feature package carried as a package of its own.  Decode and encode are
   the reduction's own on the feature packages the lift recognises, and the
   identity on everything it carries. *)
Module CarryFeature (N V F : UsualOrderedType).
  Module Fe := Feature N V F.
  Module C := Fe.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus Fe.AsReduction.
    Import Fe.Reduction.
    Module Wide := Feature ReducedN_OT V F.
    Module W := Wide.AsReduction.
    Module NEqb := UOTEqb N.
    Module VEqb := UOTEqb V.

    (* The lift takes only what the reduction erases, here nothing: the
       root it reads off the core. *)
    Definition CarryInput := unit.
    Definition carryInput (_ : Fe.Inst) : CarryInput := tt.

    (* W's packages and the core's are the same pairs. *)
    Definition toCore (p : Wide.Package.t) : C.Package.t := p.
    Definition fromCore (q : C.Package.t) : Wide.Package.t := q.

    Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
    Proof. reflexivity. Qed.

    Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
    Proof. reflexivity. Qed.

    (* An instance of Feature, read in the wider names. *)
    Definition embedPkgW (p : Fe.Package.t) : Wide.Package.t :=
      let '(n, v) := p in (ReducedN.Orig n, v).

    Module SOv := SetOps V V Fe.VSet Wide.VSet.
    Module SOf := SetOps F F Fe.FSet Wide.FSet.
    Definition embedVSW (vs : Fe.VSet.t) : Wide.VSet.t :=
      SOv.map (fun v => v) vs.
    Definition embedFSW (fs : Fe.FSet.t) : Wide.FSet.t :=
      SOf.map (fun f => f) fs.

    Module SOp := SetOps Fe.Package Wide.Package Fe.PackageSet Wide.PackageSet.
    Module SOs := SetOps Fe.PackageF Wide.PackageF Fe.SupportRel
      Wide.SupportRel.
    Module SOdf := SetOps Fe.ParameterisedDependencyElt
      Wide.ParameterisedDependencyElt Fe.ParameterisedDependencyRel
      Wide.ParameterisedDependencyRel.
    Module SOda := SetOps Fe.AdditionalDependencyElt
      Wide.AdditionalDependencyElt Fe.AdditionalDependencyRel
      Wide.AdditionalDependencyRel.

    Definition embedW (I : Fe.Inst) : Wide.Inst :=
      Wide.MkInst (SOp.map embedPkgW (Fe.inst_real I))
        (SOs.map (fun '(p, f) => (embedPkgW p, f)) (Fe.inst_support I))
        (SOdf.map (fun '(p, (n, (vs, fs))) =>
                     (embedPkgW p,
                      (ReducedN.Orig n, (embedVSW vs, embedFSW fs))))
           (Fe.inst_depsF I))
        (SOda.map (fun '((p, f), (n, (vs, fs))) =>
                     ((embedPkgW p, f),
                      (ReducedN.Orig n, (embedVSW vs, embedFSW fs))))
           (Fe.inst_depsA I))
        (embedPkgW (Fe.inst_root I)).

    Module SOr := SetOps Fe.Featured Wide.Featured Fe.FeaturedSet
      Wide.FeaturedSet.
    Definition embedRes (S : Fe.FeaturedSet.t) : Wide.FeaturedSet.t :=
      SOr.map (fun '(p, fs) => (embedPkgW p, embedFSW fs)) S.

    (* A feature package the lift recognises: J supports its feature on its
       own package. *)
    Definition recognised (J : Wide.Inst) (n : N.t) (f : F.t) (v : V.t) :
        bool :=
      Wide.SupportRel.mem ((ReducedN.Orig n, v), f) (Wide.inst_support J).

    Module SOe := SetOps Wide.Featured C.Package Wide.FeaturedSet C.PackageSet.
    Module SOfc := SetOps F C.Package Wide.FSet C.PackageSet.

    (* The reduction's encode: a chosen feature f of (Orig n, v) brings its
       feature package, and every chosen package maps to itself.  J is not
       read: a chosen feature is supported in J, so already recognised.  A
       feature of a carried package has no core name. *)
    Definition encodeW (_ : Wide.Inst) (S : Wide.FeaturedSet.t) :
        C.PackageSet.t :=
      C.PackageSet.union (SOe.map (fun '(p, _) => toCore p) S)
        (SOe.unionMap (fun '((m, v), fs) =>
            match m with
            | ReducedN.Orig n =>
              SOfc.map (fun f => (ReducedN.FeaturePackage n f, v)) fs
            | ReducedN.FeaturePackage _ _ => C.PackageSet.empty
            end) S).

    Module SOcf := SetOps C.Package F C.PackageSet Wide.FSet.
    Definition featsW (J : Wide.Inst) (n : N.t) (v : V.t)
        (S' : C.PackageSet.t) :
        Wide.FSet.t :=
      SOcf.filterMap (fun q =>
          match q with
          | (ReducedN.FeaturePackage n' f, v') =>
              if NEqb.eqb n' n && VEqb.eqb v' v && recognised J n f v
              then Some f else None
          | _ => None
          end) S'.

    Module SOdc := SetOps C.Package Wide.Featured C.PackageSet Wide.FeaturedSet.

    (* The reduction's decode: a recognised feature package becomes a feature
       of its own package; every other core package maps to itself, with no
       feature. *)
    Definition decodeW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.FeaturedSet.t :=
      SOdc.filterMap (fun q =>
          match q with
          | (ReducedN.Orig n, v) => Some (fromCore q, featsW J n v S')
          | (ReducedN.FeaturePackage n f, v) =>
              if recognised J n f v then None
              else Some (fromCore q, Wide.FSet.empty)
          end) S'.

    Lemma mem_embedFSW : forall fs f,
        Wide.FSet.In f (embedFSW fs) <-> Fe.FSet.In f fs.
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
      cbn [Wide.inst_support Fe.inst_support Fe.inst_real].
      rewrite Wide.SupportRel.mem_spec, SOs.mem_map; split.
      - intros [[[n' v'] f'] [Hs E]]; cbn [embedPkgW] in E.
        injection E as -> -> ->.
        apply Lifting.mem_restrictSupport in Hs; exact Hs.
      - intro H; exists ((n, v), f); split; [| reflexivity].
        apply Lifting.mem_restrictSupport; exact H.
    Qed.

    Lemma mem_featsW : forall J n v S' f,
        Wide.FSet.In f (featsW J n v S') <->
        C.PackageSet.In (ReducedN.FeaturePackage n f, v) S' /\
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
      - intros [Hq Hr]; exists (ReducedN.FeaturePackage n f, v).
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
                C.PackageSet.In (ReducedN.FeaturePackage n f, v) U ->
                recognised (embedW (Lifting.normalForm I)) n f v = true).
      { intros n f v H; apply recognised_embedW.
        apply HU in H; unfold reduce in H; cbn [C.inst_real] in H.
        apply mem_reduceReal_featurePackage in H; exact H. }
      assert (Hfeats : forall n v,
                featsW (embedW (Lifting.normalForm I)) n v U =
                embedFSW (featsOf n v U)).
      { intros n v; apply Wide.FSet.ext; intro f.
        rewrite mem_featsW, mem_embedFSW, featsOf_spec; split.
        - intros [H _]; exact H.
        - intro H; split; [exact H | exact (Hrec _ _ _ H)]. }
      apply Wide.FeaturedSet.ext; intro y.
      unfold decodeW, embedRes; rewrite SOdc.mem_filterMap, SOr.mem_map; split.
      - intros [[[n | n f] v] [Hq E]]; cbn beta iota in E.
        + injection E as <-; exists ((n, v), featsOf n v U); split.
          * apply mem_featureResolution; split; [exact Hq | reflexivity].
          * rewrite Hfeats; reflexivity.
        + rewrite (Hrec _ _ _ Hq) in E; discriminate E.
      - intros [[[n v] fs] [Hy ->]]; apply mem_featureResolution in Hy.
        destruct Hy as [Hq ->].
        exists (ReducedN.Orig n, v); split; [exact Hq | cbn beta iota].
        rewrite Hfeats; reflexivity.
    Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus Fe.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import Fe.Reduction Codec.

    Definition RoundTripHyp (I : Fe.AsReduction.Inst) :=
      (forall f, ~ Fe.SupportRel.In (Fe.inst_root I, f) (Fe.inst_support I))
      /\ Lifting.ParameterisedFunctionalInName (Fe.inst_depsF I)
      /\ Lifting.AdditionalFunctionalInName (Fe.inst_depsA I).
    Definition ResolutionsHyp (_ : Fe.AsReduction.Inst)
        (_ : Fe.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      Lifting.feature_lift_resolutions I S.
    Definition lift_idempotent := Lifting.feature_lift_idempotent.

    Module FEqb := UOTEqb F.

    Definition sameFP (m : N.t) (g : F.t) (h : ReducedN.t) : bool :=
      match h with
      | ReducedN.FeaturePackage m' g' => NEqb.eqb m' m && FEqb.eqb g' g
      | ReducedN.Orig _ => false
      end.

    (* Whether the root is (Orig m, b) with (FeaturePackage m g, b) real. *)
    Definition rootFP (I' : C.Inst) (m : N.t) (g : F.t) : bool :=
      match C.inst_root I' with
      | (ReducedN.Orig a, b) =>
          NEqb.eqb a m &&
          C.PackageSet.mem (ReducedN.FeaturePackage m g, b) (C.inst_real I')
      | _ => false
      end.

    (* Feature name (m, g) has the reduction's shape: every real package of
       it has the edge to its own package at exactly its version, the root is
       not of it, and it is no feature of the root, which has none.  Then a
       chosen feature package brings its own package, so it can be read as a
       feature. *)
    Definition recB (I' : C.Inst) (m : N.t) (g : F.t) : bool :=
      C.PackageSet.for_all (fun q =>
          negb (sameFP m g (fst q)) ||
          C.DependencyRel.mem (q, (ReducedN.Orig m, C.VSet.singleton (snd q)))
            (C.inst_deps I'))
        (C.inst_real I') &&
      negb (sameFP m g (fst (C.inst_root I'))) && negb (rootFP I' m g).

    Definition RecogP (I' : C.Inst) (m : N.t) (g : F.t) : Prop :=
      (forall w,
         C.PackageSet.In (ReducedN.FeaturePackage m g, w) (C.inst_real I') ->
         C.DependencyRel.In ((ReducedN.FeaturePackage m g, w),
           (ReducedN.Orig m, C.VSet.singleton w)) (C.inst_deps I')) /\
      fst (C.inst_root I') <> ReducedN.FeaturePackage m g /\
      (forall b, C.inst_root I' = (ReducedN.Orig m, b) ->
         ~ C.PackageSet.In (ReducedN.FeaturePackage m g, b) (C.inst_real I')).

    (* The lift, for any choice of recognised feature names.  Main's lift
       reads the original packages, the recognised feature packages and the
       edges between them; everything else is carried as it is. *)
    Definition Rec := N.t -> F.t -> bool.

    Definition isRec (rec : Rec) (h : ReducedN.t) : bool :=
      match h with
      | ReducedN.Orig _ => true
      | ReducedN.FeaturePackage m g => rec m g
      end.

    Definition mainReal (rec : Rec) (I' : C.Inst) : C.PackageSet.t :=
      C.PackageSet.filter (fun q => isRec rec (fst q)) (C.inst_real I').
    Definition mainDeps (rec : Rec) (I' : C.Inst) : C.DependencyRel.t :=
      C.DependencyRel.filter (fun e => isRec rec (fst (fst e)) &&
                                       isRec rec (fst (snd e)))
        (C.inst_deps I').

    Module SOcw := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.
    Definition carriedReal (rec : Rec) (R' : C.PackageSet.t) :
        Wide.PackageSet.t :=
      SOcw.filterMap (fun q =>
          if isRec rec (fst q) then None else Some (fromCore q)) R'.

    Module SOvw := SetOps V V C.VSet Wide.VSet.
    Definition vsW (ws : C.VSet.t) : Wide.VSet.t := SOvw.map (fun v => v) ws.

    Definition carriedHead (rec : Rec) (h : ReducedN.t) (ws : C.VSet.t) :
        Wide.Dependee.t :=
      match h with
      | ReducedN.FeaturePackage m g =>
          if rec m g then (ReducedN.Orig m, (vsW ws, Wide.FSet.singleton g))
          else (h, (vsW ws, Wide.FSet.empty))
      | ReducedN.Orig m => (h, (vsW ws, Wide.FSet.empty))
      end.

    Module SOdF := SetOps C.DependencyElt Wide.ParameterisedDependencyElt
      C.DependencyRel Wide.ParameterisedDependencyRel.
    Definition carriedF (rec : Rec) (D' : C.DependencyRel.t) :
        Wide.ParameterisedDependencyRel.t :=
      SOdF.filterMap (fun '(q, (h, ws)) =>
          match fst q with
          | ReducedN.Orig _ =>
              if isRec rec h then None
              else Some (fromCore q, carriedHead rec h ws)
          | ReducedN.FeaturePackage n f =>
              if rec n f then None
              else Some (fromCore q, carriedHead rec h ws)
          end) D'.

    Module SOdA := SetOps C.DependencyElt Wide.AdditionalDependencyElt
      C.DependencyRel Wide.AdditionalDependencyRel.
    Definition carriedA (rec : Rec) (D' : C.DependencyRel.t) :
        Wide.AdditionalDependencyRel.t :=
      SOdA.filterMap (fun '(q, (h, ws)) =>
          match q with
          | (ReducedN.FeaturePackage n f, v) =>
              if rec n f && negb (isRec rec h)
              then Some (((ReducedN.Orig n, v), f),
                         (h, (vsW ws, Wide.FSet.empty)))
              else None
          | _ => None
          end) D'.

    Definition liftR (rec : Rec) (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst
        (Wide.PackageSet.union
           (SOp.map embedPkgW (Lifting.liftReal (C.inst_real I')))
           (carriedReal rec (C.inst_real I')))
        (SOs.map (fun '(p, f) => (embedPkgW p, f))
           (Lifting.liftSupport (mainReal rec I')))
        (Wide.ParameterisedDependencyRel.union
           (SOdf.map (fun '(p, (n, (vs, fs))) =>
                        (embedPkgW p,
                         (ReducedN.Orig n, (embedVSW vs, embedFSW fs))))
              (Lifting.liftDepsF (mainDeps rec I')))
           (carriedF rec (C.inst_deps I')))
        (Wide.AdditionalDependencyRel.union
           (SOda.map (fun '((p, f), (n, (vs, fs))) =>
                        ((embedPkgW p, f),
                         (ReducedN.Orig n, (embedVSW vs, embedFSW fs))))
              (Lifting.liftDepsA (mainReal rec I') (mainDeps rec I')))
           (carriedA rec (C.inst_deps I')))
        (fromCore (C.inst_root I')).

    Definition lift (_ : CarryInput) (I' : C.Inst) : Wide.Inst :=
      liftR (recB I') I'.

    (* What the proofs read off a name: whether it names a package of W, and
       what an edge into it becomes. *)
    Definition isW (rec : Rec) (h : ReducedN.t) : bool :=
      match h with
      | ReducedN.Orig _ => true
      | ReducedN.FeaturePackage m g => negb (rec m g)
      end.

    Definition hW (rec : Rec) (h : ReducedN.t) : ReducedN.t :=
      match h with
      | ReducedN.FeaturePackage m g => if rec m g then ReducedN.Orig m else h
      | ReducedN.Orig _ => h
      end.

    Definition VSub (vs : Wide.VSet.t) (ws : C.VSet.t) : Prop :=
      forall v, Wide.VSet.In v vs -> C.VSet.In v ws.
    Definition VSup (vs : Wide.VSet.t) (ws : C.VSet.t) : Prop :=
      forall v, C.VSet.In v ws -> Wide.VSet.In v vs.

    Lemma sameFP_iff : forall m g h,
        sameFP m g h = true <-> h = ReducedN.FeaturePackage m g.
    Proof.
      intros m g [n | n f]; cbn [sameFP]; split; try discriminate.
      - intro H; apply andb_true_iff in H; destruct H as [H1 H2].
        apply NEqb.eqb_true_iff in H1; apply FEqb.eqb_true_iff in H2.
        subst; reflexivity.
      - intro E; injection E as -> ->.
        rewrite NEqb.eqb_refl, FEqb.eqb_refl; reflexivity.
    Qed.

    Lemma rootFP_spec : forall I' m g, rootFP I' m g = false <->
        (forall b, C.inst_root I' = (ReducedN.Orig m, b) ->
           ~ C.PackageSet.In (ReducedN.FeaturePackage m g, b) (C.inst_real I')).
    Proof.
      intros I' m g; unfold rootFP.
      destruct (C.inst_root I') as [[a | a f] b]; split.
      - intros H b' E Hin; injection E as -> <-.
        rewrite NEqb.eqb_refl, (proj2 (C.PackageSet.mem_spec _ _) Hin) in H.
        discriminate H.
      - intro H; destruct (NEqb.eqb a m) eqn:E; [| reflexivity].
        apply NEqb.eqb_true_iff in E; subst a; cbn [andb].
        destruct (C.PackageSet.mem (ReducedN.FeaturePackage m g, b)
                    (C.inst_real I')) eqn:Hm; [| reflexivity].
        apply C.PackageSet.mem_spec in Hm; destruct (H b eq_refl Hm).
      - intros _ b' E; discriminate E.
      - intros _; reflexivity.
    Qed.

    Lemma recB_spec : forall I' m g, recB I' m g = true <-> RecogP I' m g.
    Proof.
      intros I' m g; unfold recB, RecogP.
      rewrite !andb_true_iff, C.PackageSet.for_all_spec', !negb_true_iff,
        rootFP_spec, and_assoc; split.
      - intros [Hall [Hroot H3]]; split; [| split; [| exact H3]].
        + intros w Hw; specialize (Hall _ Hw); cbv beta in Hall.
          cbn [fst snd] in Hall.
          rewrite (proj2 (sameFP_iff m g _) eq_refl) in Hall.
          apply C.DependencyRel.mem_spec; exact Hall.
        + intro E; rewrite E, (proj2 (sameFP_iff m g _) eq_refl) in Hroot.
          discriminate Hroot.
      - intros [Hall [Hroot H3]]; split; [| split; [| exact H3]].
        + intros [h w] Hq; cbv beta; cbn [fst snd].
          destruct (sameFP m g h) eqn:E; [| reflexivity].
          apply sameFP_iff in E; subst h; cbn [negb orb].
          apply C.DependencyRel.mem_spec, Hall; exact Hq.
        + destruct (sameFP m g (fst (C.inst_root I'))) eqn:E; [| reflexivity].
          apply sameFP_iff in E; contradiction.
    Qed.

    Lemma mem_vsW : forall ws v, Wide.VSet.In v (vsW ws) <-> C.VSet.In v ws.
    Proof.
      intros ws v; unfold vsW.
      exact (SOvw.mem_map_inj (fun u => u) ws v (fun a b H => H)).
    Qed.

    Lemma mem_embedVSW : forall vs v,
        Wide.VSet.In v (embedVSW vs) <-> Fe.VSet.In v vs.
    Proof.
      intros vs v; unfold embedVSW.
      exact (SOv.mem_map_inj (fun u => u) vs v (fun a b H => H)).
    Qed.

    Lemma mem_liftVS : forall ws v,
        Fe.VSet.In v (Lifting.liftVS ws) <-> C.VSet.In v ws.
    Proof.
      intros ws v; unfold Lifting.liftVS; rewrite Lifting.SOtv.mem_map; split.
      - intros [w [Hw ->]]; exact Hw.
      - intro H; exists v; split; [exact H | reflexivity].
    Qed.

    Lemma mem_liftDepsF : forall D' n v m vs fs,
        Fe.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (Lifting.liftDepsF D') <->
        (exists ws,
           C.DependencyRel.In ((ReducedN.Orig n, v), (ReducedN.Orig m, ws))
             D' /\
           vs = Lifting.liftVS ws /\ fs = Fe.FSet.empty) \/
        (exists g ws,
           C.DependencyRel.In
             ((ReducedN.Orig n, v), (ReducedN.FeaturePackage m g, ws)) D' /\
           vs = Lifting.liftVS ws /\
           fs = Lifting.gatherFs D' (ReducedN.Orig n, v) m ws).
    Proof.
      intros D' n v m vs fs; unfold Lifting.liftDepsF;
        rewrite Lifting.SOfl.mem_filterMap; split.
      - intros [[[[n' | n' f'] v'] [[m' | m' g] ws]] [He E]];
          cbn beta iota in E; try discriminate E.
        + injection E as <- <- <- <- <-; left; exists ws; auto.
        + injection E as <- <- <- <- <-; right; exists g, ws; auto.
      - intros [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]].
        + exists ((ReducedN.Orig n, v), (ReducedN.Orig m, ws)).
          split; [exact He | reflexivity].
        + exists ((ReducedN.Orig n, v), (ReducedN.FeaturePackage m g, ws)).
          split; [exact He | reflexivity].
    Qed.

    Lemma mem_liftDepsARaw : forall D' n v f m vs fs,
        Fe.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (Lifting.liftDepsARaw D') <->
        (exists ws,
           C.DependencyRel.In
             ((ReducedN.FeaturePackage n f, v), (ReducedN.Orig m, ws)) D' /\
           vs = Lifting.liftVS ws /\ fs = Fe.FSet.empty) \/
        (exists g ws,
           C.DependencyRel.In
             ((ReducedN.FeaturePackage n f, v),
              (ReducedN.FeaturePackage m g, ws)) D' /\
           vs = Lifting.liftVS ws /\
           fs = Lifting.gatherFs D' (ReducedN.FeaturePackage n f, v) m ws).
    Proof.
      intros D' n v f m vs fs; unfold Lifting.liftDepsARaw;
        rewrite Lifting.SOal.mem_filterMap; split.
      - intros [[[[n' | n' f'] v'] [[m' | m' g] ws]] [He E]];
          cbn beta iota in E; try discriminate E.
        + injection E as <- <- <- <- <- <-; left; exists ws; auto.
        + injection E as <- <- <- <- <- <-; right; exists g, ws; auto.
      - intros [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]].
        + exists ((ReducedN.FeaturePackage n f, v), (ReducedN.Orig m, ws)).
          split; [exact He | reflexivity].
        + exists ((ReducedN.FeaturePackage n f, v),
                  (ReducedN.FeaturePackage m g, ws)).
          split; [exact He | reflexivity].
    Qed.

    Lemma mem_liftDepsA : forall R' D' e,
        Fe.AdditionalDependencyRel.In e (Lifting.liftDepsA R' D') <->
        Fe.AdditionalDependencyRel.In e (Lifting.liftDepsARaw D') /\
        ~ Fe.AdditionalDependencyRel.In e
            (Lifting.baseDeps (Lifting.liftReal R') (Lifting.liftSupport R')).
    Proof.
      intros; unfold Lifting.liftDepsA.
      apply Fe.AdditionalDependencyRel.diff_spec.
    Qed.

    Lemma baseDeps_inv : forall R support n v f m vs fs,
        Fe.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (Lifting.baseDeps R support) ->
        m = n /\ vs = Fe.VSet.singleton v /\ fs = Fe.FSet.empty.
    Proof.
      intros R support n v f m vs fs H; apply Lifting.mem_baseDeps in H.
      destruct H as (n0 & v0 & f0 & _ & _ & E).
      injection E; intros; subst; auto.
    Qed.


    Lemma mem_mainReal : forall rec I' q,
        C.PackageSet.In q (mainReal rec I') <->
        C.PackageSet.In q (C.inst_real I') /\ isRec rec (fst q) = true.
    Proof. intros; unfold mainReal; apply C.PackageSet.filter_spec'. Qed.

    Lemma mem_mainDeps : forall rec I' q h ws,
        C.DependencyRel.In (q, (h, ws)) (mainDeps rec I') <->
        C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
        isRec rec (fst q) = true /\ isRec rec h = true.
    Proof.
      intros; unfold mainDeps; rewrite C.DependencyRel.filter_spec'.
      cbn [fst snd]; rewrite andb_true_iff; reflexivity.
    Qed.

    Lemma mem_realR : forall rec I' p,
        Wide.PackageSet.In p (Wide.inst_real (liftR rec I')) <->
        C.PackageSet.In (toCore p) (C.inst_real I') /\ isW rec (fst p) = true.
    Proof.
      intros rec I' [[n | n f] v]; unfold liftR, carriedReal;
        cbn [Wide.inst_real];
        rewrite Wide.PackageSet.union_spec, SOp.mem_map, SOcw.mem_filterMap.
      - split.
        + intros [[[n' v'] [H E]] | [[[n' | n' f'] v'] [H E]]];
            cbn [embedPkgW fst isRec] in E.
          * injection E as -> ->; apply Lifting.mem_liftReal in H.
            split; [exact H | reflexivity].
          * discriminate E.
          * destruct (rec n' f'); discriminate E.
        + intros [H _]; left; exists (n, v).
          split; [apply Lifting.mem_liftReal; exact H | reflexivity].
      - split.
        + intros [[[n' v'] [H E]] | [[[n' | n' f'] v'] [H E]]];
            cbn [embedPkgW fst isRec] in E.
          * discriminate E.
          * discriminate E.
          * destruct (rec n' f') eqn:Er; [discriminate E |].
            unfold fromCore in E; injection E as -> -> ->.
            split; [exact H | cbn [fst isW]; rewrite Er; reflexivity].
        + intros [H Hw]; cbn [fst isW] in Hw; apply negb_true_iff in Hw.
          right; exists (ReducedN.FeaturePackage n f, v); split; [exact H |].
          cbn [fst isRec]; rewrite Hw; reflexivity.
    Qed.

    Lemma mem_supportR : forall rec I' p f,
        Wide.SupportRel.In (p, f) (Wide.inst_support (liftR rec I')) <->
        exists n v, p = (ReducedN.Orig n, v) /\
          C.PackageSet.In (ReducedN.FeaturePackage n f, v) (C.inst_real I') /\
          rec n f = true.
    Proof.
      intros rec I' p f; unfold liftR; cbn [Wide.inst_support].
      rewrite SOs.mem_map; split.
      - intros [[[n v] f'] [H E]]; cbn [embedPkgW] in E.
        injection E as -> ->.
        apply Lifting.mem_liftSupport, mem_mainReal in H.
        destruct H as [H Hr]; cbn [fst isRec] in Hr.
        exists n, v; auto.
      - intros [n [v [-> [H Hr]]]]; exists ((n, v), f); split; [| reflexivity].
        apply Lifting.mem_liftSupport, mem_mainReal.
        split; [exact H | exact Hr].
    Qed.

    Lemma recognised_liftR : forall rec I' n f v,
        recognised (liftR rec I') n f v = true <->
        C.PackageSet.In (ReducedN.FeaturePackage n f, v) (C.inst_real I') /\
        rec n f = true.
    Proof.
      intros; unfold recognised; rewrite Wide.SupportRel.mem_spec, mem_supportR.
      split.
      - intros [n' [v' [E H]]]; injection E as <- <-; exact H.
      - intro H; exists n, v; split; [reflexivity | exact H].
    Qed.

    Lemma vsW_liftVS : forall ws, embedVSW (Lifting.liftVS ws) = vsW ws.
    Proof.
      intro ws; apply Wide.VSet.ext; intro u.
      rewrite mem_embedVSW, mem_liftVS, mem_vsW; reflexivity.
    Qed.

    Lemma embedFSW_empty : embedFSW Fe.FSet.empty = Wide.FSet.empty.
    Proof.
      apply Wide.FSet.ext; intro g; rewrite mem_embedFSW; split; intro H;
        [destruct (Fe.FSet.empty_spec H) | destruct (Wide.FSet.empty_spec H)].
    Qed.

    (* The lift's parameterised dependencies, by membership: an edge
       between packages of W as it stands; an original's edges to
       recognised feature packages of one name at one version set,
       gathered; and a carried feature package's edge to a recognised one,
       one feature each. *)
    Lemma mem_depsFR : forall rec I' p h vs fs,
        Wide.ParameterisedDependencyRel.In (p, (h, (vs, fs)))
          (Wide.inst_depsF (liftR rec I')) <->
        (exists ws,
           C.DependencyRel.In (toCore p, (h, ws)) (C.inst_deps I') /\
           isW rec (fst p) = true /\ isW rec h = true /\
           vs = vsW ws /\ fs = Wide.FSet.empty) \/
        (exists n v m g ws, p = (ReducedN.Orig n, v) /\ h = ReducedN.Orig m /\
           C.DependencyRel.In
             ((ReducedN.Orig n, v), (ReducedN.FeaturePackage m g, ws))
             (C.inst_deps I') /\ rec m g = true /\ vs = vsW ws /\
           forall g', Wide.FSet.In g' fs <->
             C.DependencyRel.In
               ((ReducedN.Orig n, v), (ReducedN.FeaturePackage m g', ws))
               (C.inst_deps I') /\ rec m g' = true) \/
        (exists n f v m g ws, p = (ReducedN.FeaturePackage n f, v) /\
           rec n f = false /\ h = ReducedN.Orig m /\
           C.DependencyRel.In
             ((ReducedN.FeaturePackage n f, v),
              (ReducedN.FeaturePackage m g, ws))
             (C.inst_deps I') /\ rec m g = true /\ vs = vsW ws /\
           fs = Wide.FSet.singleton g).
    Proof.
      intros rec I' p h vs fs; unfold liftR, carriedF; cbn [Wide.inst_depsF].
      rewrite Wide.ParameterisedDependencyRel.union_spec, SOdf.mem_map,
        SOdF.mem_filterMap.
      split.
      - intros [[[[n v] [m [vs0 fs0]]] [Hd E]] | [[q [h0 ws]] [He E]]].
        + cbn [embedPkgW] in E; injection E as -> -> -> ->.
          apply mem_liftDepsF in Hd.
          destruct Hd as [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]];
            apply mem_mainDeps in He; destruct He as [He [_ Hh]].
          * left; exists ws; rewrite vsW_liftVS, embedFSW_empty.
            repeat split; exact He.
          * right; left; exists n, v, m, g, ws.
            do 3 (split; [first [reflexivity | exact He] |]).
            split; [exact Hh | split; [apply vsW_liftVS |]].
            intro g'; rewrite mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps.
            cbn [fst isRec]; intuition.
        + destruct q as [[n | n f] v]; cbn [fst] in E.
          * destruct (isRec rec h0) eqn:Ei; [discriminate E |].
            unfold fromCore in E; injection E as Ep E; subst p.
            destruct h0 as [m | m g]; cbn [isRec] in Ei; [discriminate Ei |].
            cbn [carriedHead] in E; rewrite Ei in E; injection E; intros; subst.
            left; exists ws; cbn [fst isW]; rewrite Ei.
            repeat split; exact He.
          * destruct (rec n f) eqn:Er; [discriminate E |].
            unfold fromCore in E; injection E as Ep E; subst p.
            destruct h0 as [m | m g]; cbn [carriedHead] in E.
            -- injection E; intros; subst; left; exists ws.
               cbn [fst isW]; rewrite Er; repeat split; exact He.
            -- destruct (rec m g) eqn:Eg; injection E; intros; subst.
               ++ right; right; exists n, f, v, m, g, ws.
                  repeat split; assumption.
               ++ left; exists ws; cbn [fst isW]; rewrite Er, Eg.
                  repeat split; exact He.
      - intros [[ws [He [Hp [Hh [-> ->]]]]]
               | [(n & v & m & g & ws & -> & -> & He & Hr & -> & Hfs)
               | (n & f & v & m & g & ws & -> & Hr & -> & He & Hg & -> & ->)]].
        + destruct p as [[n | n f] v]; cbn [fst isW] in Hp.
          * destruct h as [m | m g].
            -- left; exists ((n, v), (m, (Lifting.liftVS ws, Fe.FSet.empty))).
               split.
               ++ apply mem_liftDepsF; left; exists ws; split; [| auto].
                  apply mem_mainDeps; split; [exact He | split; reflexivity].
               ++ cbn [embedPkgW]; rewrite vsW_liftVS, embedFSW_empty.
                  reflexivity.
            -- right; exists
              ((ReducedN.Orig n, v), (ReducedN.FeaturePackage m g, ws)).
               cbn [isW] in Hh; apply negb_true_iff in Hh.
               split; [exact He |]; cbn [fst isRec carriedHead].
               rewrite Hh; reflexivity.
          * apply negb_true_iff in Hp.
            right; exists ((ReducedN.FeaturePackage n f, v), (h, ws)).
            split; [exact He |]; cbn [fst]; rewrite Hp.
            destruct h as [m | m g]; cbn [carriedHead]; [reflexivity |].
            cbn [isW] in Hh; apply negb_true_iff in Hh; rewrite Hh.
            reflexivity.
        + left.
          exists ((n, v), (m, (Lifting.liftVS ws,
            Lifting.gatherFs (mainDeps rec I') (ReducedN.Orig n, v) m ws))).
          split.
          * apply mem_liftDepsF; right; exists g, ws; split; [| auto].
            apply mem_mainDeps.
            split; [exact He | split; [reflexivity | exact Hr]].
          * cbn [embedPkgW]; rewrite vsW_liftVS; do 3 f_equal.
            apply Wide.FSet.ext; intro g'.
            rewrite Hfs, mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps.
            cbn [fst isRec]; intuition.
        + right; exists ((ReducedN.FeaturePackage n f, v),
                         (ReducedN.FeaturePackage m g, ws)).
          split; [exact He |]; cbn [fst carriedHead]; rewrite Hr, Hg.
          reflexivity.
    Qed.

    Lemma liftVS_singleton_iff : forall ws v,
        Lifting.liftVS ws = Fe.VSet.singleton v <-> ws = C.VSet.singleton v.
    Proof.
      intros ws v; split; intro E.
      - apply C.VSet.ext; intro u; rewrite <- mem_liftVS, E.
        rewrite Lifting.SOtv.singleton_in, SOvt.singleton_in; reflexivity.
      - subst ws; apply Lifting.liftVS_singleton.
    Qed.

    (* The lift's additional dependencies, by membership: a recognised
       feature package's edge to a package of W as it stands, but for its
       edge to its own real package; and its edges to recognised feature
       packages of one name at one version set, gathered. *)
    Lemma mem_depsAR : forall rec I' p f h vs fs,
        Wide.AdditionalDependencyRel.In ((p, f), (h, (vs, fs)))
          (Wide.inst_depsA (liftR rec I')) <->
        exists n v, p = (ReducedN.Orig n, v) /\ rec n f = true /\
        ((exists ws,
            C.DependencyRel.In ((ReducedN.FeaturePackage n f, v), (h, ws))
              (C.inst_deps I') /\
            isW rec h = true /\ vs = vsW ws /\ fs = Wide.FSet.empty /\
            ~ (h = ReducedN.Orig n /\ ws = C.VSet.singleton v /\
               C.PackageSet.In (ReducedN.FeaturePackage n f, v)
                 (C.inst_real I') /\
               C.PackageSet.In (ReducedN.Orig n, v) (C.inst_real I'))) \/
         (exists m g ws, h = ReducedN.Orig m /\
            C.DependencyRel.In
              ((ReducedN.FeaturePackage n f, v),
               (ReducedN.FeaturePackage m g, ws))
              (C.inst_deps I') /\ rec m g = true /\ vs = vsW ws /\
            forall g', Wide.FSet.In g' fs <->
              C.DependencyRel.In
                ((ReducedN.FeaturePackage n f, v),
                 (ReducedN.FeaturePackage m g', ws))
                (C.inst_deps I') /\ rec m g' = true)).
    Proof.
      intros rec I' p f h vs fs.
      assert (Hbase : forall n v ws,
        Fe.AdditionalDependencyRel.In
          (((n, v), f), (n, (Lifting.liftVS ws, Fe.FSet.empty)))
          (Lifting.baseDeps (Lifting.liftReal (mainReal rec I'))
             (Lifting.liftSupport (mainReal rec I'))) <->
        rec n f = true /\ ws = C.VSet.singleton v /\
        C.PackageSet.In (ReducedN.FeaturePackage n f, v) (C.inst_real I') /\
        C.PackageSet.In (ReducedN.Orig n, v) (C.inst_real I')).
      { intros n v ws; rewrite Lifting.mem_baseDeps; split.
        - intros (n0 & v0 & f0 & Hs & HR & E).
          assert (Ews : Lifting.liftVS ws = Fe.VSet.singleton v)
            by (injection E; intros; congruence).
          injection E; intros; subst.
          apply Lifting.mem_liftSupport, mem_mainReal in Hs.
          apply Lifting.mem_liftReal, mem_mainReal in HR.
          destruct Hs as [Hs Hr]; cbn [fst isRec] in Hr.
          apply liftVS_singleton_iff in Ews.
          split; [exact Hr | split; [exact Ews |]].
          split; [exact Hs | exact (proj1 HR)].
        - intros (Hr & -> & Hs & HR); exists n, v, f.
          split; [apply Lifting.mem_liftSupport, mem_mainReal;
                  split; [exact Hs | exact Hr] |].
          split; [apply Lifting.mem_liftReal, mem_mainReal;
                  split; [exact HR | reflexivity] |].
          rewrite Lifting.liftVS_singleton; reflexivity. }
      unfold liftR, carriedA; cbn [Wide.inst_depsA].
      rewrite Wide.AdditionalDependencyRel.union_spec, SOda.mem_map,
        SOdA.mem_filterMap.
      split.
      - intros [[[[[n v] f'] [m [vs0 fs0]]] [Hd E]] | [[q [h0 ws]] [He E]]].
        + cbn [embedPkgW] in E; injection E as -> -> -> -> ->.
          exists n, v; apply mem_liftDepsA in Hd; destruct Hd as [Hd Hnb].
          apply mem_liftDepsARaw in Hd.
          destruct Hd as [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]];
            apply mem_mainDeps in He; destruct He as [He [Hr Hh]];
            cbn [fst isRec] in Hr; (split; [reflexivity | split; [exact Hr |]]).
          * left; exists ws; rewrite vsW_liftVS, embedFSW_empty.
            split; [exact He | split; [reflexivity |]].
            split; [reflexivity | split; [reflexivity |]].
            intros (E & Hws & Hs & HR); injection E as ->.
            apply Hnb, Hbase; repeat split; assumption.
          * right; exists m, g, ws.
            split; [reflexivity | split; [exact He | split; [exact Hh |]]].
            split; [apply vsW_liftVS |].
            intro g'; rewrite mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps.
            cbn [fst isRec]; intuition.
        + destruct q as [[n | n f'] v]; cbn beta iota in E; [discriminate E |].
          destruct (rec n f' && negb (isRec rec h0)) eqn:Eb; [| discriminate E].
          apply andb_true_iff in Eb; destruct Eb as [Hr Hi].
          apply negb_true_iff in Hi; injection E; intros; subst.
          exists n, v; split; [reflexivity | split; [exact Hr |]].
          left; exists ws; split; [exact He |].
          destruct h as [m | m g]; cbn [isRec] in Hi; [discriminate Hi |].
          cbn [isW]; rewrite Hi; split; [reflexivity |].
          split; [reflexivity | split; [reflexivity |]].
          intros [E0 _]; discriminate E0.
      - intros (n & v & -> & Hr & [(ws & He & Hh & -> & -> & Hnb)
                                  | (m & g & ws & -> & He & Hg & -> & Hfs)]).
        + destruct h as [m | m g].
          * left; exists (((n, v), f), (m, (Lifting.liftVS ws, Fe.FSet.empty))).
            split.
            -- apply mem_liftDepsA; split.
               ++ apply mem_liftDepsARaw; left; exists ws; split; [| auto].
                  apply mem_mainDeps.
                  split; [exact He | split; [exact Hr | reflexivity]].
               ++ intro H.
                  destruct (baseDeps_inv _ _ _ _ _ _ _ _ H) as [Em _].
                  subst m; apply Hbase in H.
                  destruct H as (_ & Hws & Hs & HR); apply Hnb.
                  repeat split; assumption.
            -- cbn [embedPkgW]; rewrite vsW_liftVS, embedFSW_empty.
               reflexivity.
          * right; exists ((ReducedN.FeaturePackage n f, v),
                           (ReducedN.FeaturePackage m g, ws)).
            cbn [isW] in Hh; apply negb_true_iff in Hh.
            split; [exact He |]; cbn [isRec]; rewrite Hr, Hh.
            reflexivity.
        + left.
          exists (((n, v), f), (m, (Lifting.liftVS ws,
            Lifting.gatherFs (mainDeps rec I') (ReducedN.FeaturePackage n f, v)
              m ws))).
          split.
          * apply mem_liftDepsA; split.
            -- apply mem_liftDepsARaw; right; exists g, ws; split; [| auto].
               apply mem_mainDeps.
               split; [exact He | split; [exact Hr | exact Hg]].
            -- intro H; apply baseDeps_inv in H; destruct H as [_ [_ H]].
               assert (Hin : Fe.FSet.In g (Lifting.gatherFs (mainDeps rec I')
                               (ReducedN.FeaturePackage n f, v) m ws)).
               { apply Lifting.mem_gatherFs, mem_mainDeps.
                 split; [exact He | split; [exact Hr | exact Hg]]. }
               rewrite H in Hin; exact (Fe.FSet.empty_spec Hin).
          * cbn [embedPkgW]; rewrite vsW_liftVS; do 3 f_equal.
            apply Wide.FSet.ext; intro g'.
            rewrite Hfs, mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps.
            cbn [fst isRec]; intuition.
    Qed.

    Lemma mem_encodeW : forall J T q,
        C.PackageSet.In q (encodeW J T) <->
        (exists fs, Wide.FeaturedSet.In (fromCore q, fs) T) \/
        (exists n v fs f, Wide.FeaturedSet.In ((ReducedN.Orig n, v), fs) T /\
           Wide.FSet.In f fs /\ q = (ReducedN.FeaturePackage n f, v)).
    Proof.
      intros J T q; unfold encodeW.
      rewrite C.PackageSet.union_spec, SOe.mem_map, SOe.mem_unionMap; split.
      - intros [[[p fs] [H ->]] | [[[[n | n f'] v] fs] [H Hq]]].
        + left; exists fs; exact H.
        + cbn beta iota in Hq; right; apply SOfc.mem_map in Hq.
          destruct Hq as [f [Hf ->]].
          exists n, v, fs, f; auto.
        + cbn beta iota in Hq; destruct (SOfc.empty_in _ Hq).
      - intros [[fs H] | [n [v [fs [f [H [Hf ->]]]]]]].
        + left; exists (fromCore q, fs); split; [exact H | reflexivity].
        + right; exists ((ReducedN.Orig n, v), fs); split; [exact H |].
          apply SOfc.mem_map; exists f; split; [exact Hf | reflexivity].
    Qed.

    Lemma mem_decodeW : forall J S' h v fs,
        Wide.FeaturedSet.In ((h, v), fs) (decodeW J S') <->
        (exists n, h = ReducedN.Orig n /\
         C.PackageSet.In (ReducedN.Orig n, v) S' /\
           fs = featsW J n v S') \/
        (exists n f, h = ReducedN.FeaturePackage n f /\
           C.PackageSet.In (ReducedN.FeaturePackage n f, v) S' /\
           recognised J n f v = false /\ fs = Wide.FSet.empty).
    Proof.
      intros J S' h v fs; unfold decodeW; rewrite SOdc.mem_filterMap; split.
      - intros [[[n | n f] v'] [H E]]; cbn beta iota in E.
        + unfold fromCore in E; injection E as <- <- <-.
          left; exists n; auto.
        + destruct (recognised J n f v') eqn:Er; [discriminate E |].
          unfold fromCore in E; injection E as <- <- <-.
          right; exists n, f; auto.
      - intros [[n [-> [H ->]]] | [n [f [-> [H [Er ->]]]]]].
        + exists (ReducedN.Orig n, v); split; [exact H | reflexivity].
        + exists (ReducedN.FeaturePackage n f, v); split; [exact H |].
          cbn beta iota; rewrite Er; reflexivity.
    Qed.

    Lemma carriedHead_eq : forall rec h ws,
        carriedHead rec h ws =
        (hW rec h, (vsW ws, snd (snd (carriedHead rec h ws)))).
    Proof.
      intros rec [m | m g] ws; cbn [carriedHead hW]; [reflexivity |].
      destruct (rec m g); reflexivity.
    Qed.

    (* A core edge from a package of W, and the dependency of the lift it
       becomes. *)
    Lemma introF : forall rec I' q h ws,
        C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
        isW rec (fst q) = true ->
        exists vs fs,
          Wide.ParameterisedDependencyRel.In (fromCore q, (hW rec h, (vs, fs)))
            (Wide.inst_depsF (liftR rec I')) /\
          VSub vs ws /\
          (forall m g, h = ReducedN.FeaturePackage m g -> rec m g = true ->
             Wide.FSet.In g fs).
    Proof.
      intros rec I' [[n | n f] v] h ws He Hq; unfold liftR;
        cbn [Wide.inst_depsF].
      - destruct h as [m | m g].
        + exists (embedVSW (Lifting.liftVS ws)), (embedFSW Fe.FSet.empty).
          split; [| split].
          * apply Wide.ParameterisedDependencyRel.union_spec; left.
            apply SOdf.mem_map.
            exists ((n, v), (m, (Lifting.liftVS ws, Fe.FSet.empty))).
            split; [| reflexivity].
            apply mem_liftDepsF; left; exists ws; split; [| auto].
            apply mem_mainDeps; split; [exact He | split; reflexivity].
          * intros u Hu; apply mem_embedVSW, mem_liftVS in Hu; exact Hu.
          * intros m' g' E; discriminate E.
        + destruct (rec m g) eqn:Er.
          * assert (Eh : hW rec (ReducedN.FeaturePackage m g) = ReducedN.Orig m)
              by (cbn [hW]; rewrite Er; reflexivity).
            rewrite Eh.
            exists (embedVSW (Lifting.liftVS ws)),
              (embedFSW (Lifting.gatherFs (mainDeps rec I')
                           (ReducedN.Orig n, v) m ws)).
            split; [| split].
            -- apply Wide.ParameterisedDependencyRel.union_spec; left.
               apply SOdf.mem_map.
               exists ((n, v), (m, (Lifting.liftVS ws,
                 Lifting.gatherFs (mainDeps rec I') (ReducedN.Orig n, v) m
                   ws))).
               split; [| reflexivity].
               apply mem_liftDepsF; right; exists g, ws; split; [| auto].
               apply mem_mainDeps; split; [exact He | split; [reflexivity |]].
               exact Er.
            -- intros u Hu; apply mem_embedVSW, mem_liftVS in Hu; exact Hu.
            -- intros m' g' E _; injection E as <- <-.
               apply mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps.
               split; [exact He | split; [reflexivity | exact Er]].
          * assert (Eh : hW rec (ReducedN.FeaturePackage m g) =
                         ReducedN.FeaturePackage m g)
              by (cbn [hW]; rewrite Er; reflexivity).
            rewrite Eh; exists (vsW ws), Wide.FSet.empty; split; [| split].
            -- apply Wide.ParameterisedDependencyRel.union_spec; right.
               apply SOdF.mem_filterMap.
               exists ((ReducedN.Orig n, v), (ReducedN.FeaturePackage m g, ws)).
               split; [exact He |].
               cbn [fst isRec carriedHead]; rewrite Er; reflexivity.
            -- intros u Hu; apply mem_vsW in Hu; exact Hu.
            -- intros m' g' E Er'; injection E as <- <-; congruence.
      - cbn [fst isW] in Hq; apply negb_true_iff in Hq.
        exists (vsW ws), (snd (snd (carriedHead rec h ws))); split; [| split].
        + apply Wide.ParameterisedDependencyRel.union_spec; right.
          apply SOdF.mem_filterMap.
          exists ((ReducedN.FeaturePackage n f, v), (h, ws)); split;
            [exact He |].
          cbn [fst]; rewrite Hq, <- carriedHead_eq; reflexivity.
        + intros u Hu; apply mem_vsW in Hu; exact Hu.
        + intros m g -> Er; cbn [carriedHead]; rewrite Er; cbn [snd].
          apply SOf.singleton_in; reflexivity.
    Qed.

    (* A core edge from a recognised feature package, and the additional
       dependency it becomes, unless it only restates its own package. *)
    Lemma introA : forall rec I' n f v h ws,
        C.DependencyRel.In ((ReducedN.FeaturePackage n f, v), (h, ws))
          (C.inst_deps I') ->
        rec n f = true ->
        (h = ReducedN.Orig n /\ C.VSet.In v ws) \/
        exists vs fs,
          Wide.AdditionalDependencyRel.In
            (((ReducedN.Orig n, v), f), (hW rec h, (vs, fs)))
            (Wide.inst_depsA (liftR rec I')) /\
          VSub vs ws /\
          (forall m g, h = ReducedN.FeaturePackage m g -> rec m g = true ->
             Wide.FSet.In g fs).
    Proof.
      intros rec I' n f v h ws He Hr; unfold liftR; cbn [Wide.inst_depsA].
      destruct h as [m | m g].
      - assert (Hraw : Fe.AdditionalDependencyRel.In
                  (((n, v), f), (m, (Lifting.liftVS ws, Fe.FSet.empty)))
                  (Lifting.liftDepsARaw (mainDeps rec I'))).
        { apply mem_liftDepsARaw; left; exists ws; split; [| auto].
          apply mem_mainDeps; split; [exact He | split; [exact Hr |]].
          reflexivity. }
        destruct (Fe.AdditionalDependencyRel.mem
                    (((n, v), f), (m, (Lifting.liftVS ws, Fe.FSet.empty)))
                    (Lifting.baseDeps (Lifting.liftReal (mainReal rec I'))
                       (Lifting.liftSupport (mainReal rec I')))) eqn:Hb.
        + left; apply Fe.AdditionalDependencyRel.mem_spec, baseDeps_inv in Hb.
          destruct Hb as [-> [Hws _]]; split; [reflexivity |].
          apply mem_liftVS; rewrite Hws; apply Lifting.SOtv.singleton_in.
          reflexivity.
        + right; exists (embedVSW (Lifting.liftVS ws)),
            (embedFSW Fe.FSet.empty); split; [| split].
          * apply Wide.AdditionalDependencyRel.union_spec; left.
            apply SOda.mem_map.
            exists (((n, v), f), (m, (Lifting.liftVS ws, Fe.FSet.empty))).
            split; [| reflexivity].
            apply mem_liftDepsA; split; [exact Hraw |].
            intro H; apply Fe.AdditionalDependencyRel.mem_spec in H.
            rewrite H in Hb; discriminate Hb.
          * intros u Hu; apply mem_embedVSW, mem_liftVS in Hu; exact Hu.
          * intros m' g' E; discriminate E.
      - right; destruct (rec m g) eqn:Er.
        + assert (Eh : hW rec (ReducedN.FeaturePackage m g) = ReducedN.Orig m)
            by (cbn [hW]; rewrite Er; reflexivity).
          assert (Hg : Fe.FSet.In g (Lifting.gatherFs (mainDeps rec I')
                         (ReducedN.FeaturePackage n f, v) m ws)).
          { apply Lifting.mem_gatherFs, mem_mainDeps.
            split; [exact He | split; [exact Hr | exact Er]]. }
          rewrite Eh; exists (embedVSW (Lifting.liftVS ws)),
            (embedFSW (Lifting.gatherFs (mainDeps rec I')
                         (ReducedN.FeaturePackage n f, v) m ws))
          ; split; [| split].
          * apply Wide.AdditionalDependencyRel.union_spec; left.
            apply SOda.mem_map.
            exists (((n, v), f), (m, (Lifting.liftVS ws,
              Lifting.gatherFs (mainDeps rec I')
                (ReducedN.FeaturePackage n f, v) m ws))).
            split; [| reflexivity].
            apply mem_liftDepsA; split.
            -- apply mem_liftDepsARaw; right; exists g, ws; split; [| auto].
               apply mem_mainDeps.
               split; [exact He | split; [exact Hr | exact Er]].
            -- intro H; apply baseDeps_inv in H; destruct H as [_ [_ H]].
               rewrite H in Hg; exact (Fe.FSet.empty_spec Hg).
          * intros u Hu; apply mem_embedVSW, mem_liftVS in Hu; exact Hu.
          * intros m' g' E _; injection E as <- <-.
            apply mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps.
            split; [exact He | split; [exact Hr | exact Er]].
        + assert (Eh : hW rec (ReducedN.FeaturePackage m g) =
                       ReducedN.FeaturePackage m g)
            by (cbn [hW]; rewrite Er; reflexivity).
          rewrite Eh; exists (vsW ws), Wide.FSet.empty; split; [| split].
          * apply Wide.AdditionalDependencyRel.union_spec; right.
            apply SOdA.mem_filterMap.
            exists ((ReducedN.FeaturePackage n f, v),
                    (ReducedN.FeaturePackage m g, ws)).
            split; [exact He |].
            cbn [isRec]; rewrite Hr, Er; reflexivity.
          * intros u Hu; apply mem_vsW in Hu; exact Hu.
          * intros m' g' E Er'; injection E as <- <-; congruence.
    Qed.

    (* Where a dependency of the lift comes from: an edge to a package of W,
       or edges to recognised feature packages of one name. *)
    Definition HeadFrom (rec : Rec) (I' : C.Inst) (q : C.Package.t)
        (h : ReducedN.t) (vs : Wide.VSet.t) (fs : Wide.FSet.t) : Prop :=
      (exists ws, VSup vs ws /\
         C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
         isW rec h = true /\ forall g, ~ Wide.FSet.In g fs) \/
      (exists m g0 ws, h = ReducedN.Orig m /\ VSup vs ws /\ rec m g0 = true /\
         C.DependencyRel.In (q, (ReducedN.FeaturePackage m g0, ws))
           (C.inst_deps I') /\
         forall g, Wide.FSet.In g fs -> rec m g = true /\
           exists ws', C.DependencyRel.In
             (q, (ReducedN.FeaturePackage m g, ws'))
                         (C.inst_deps I')).

    Lemma headFrom_carried : forall rec I' q h0 ws h vs fs,
        C.DependencyRel.In (q, (h0, ws)) (C.inst_deps I') ->
        carriedHead rec h0 ws = (h, (vs, fs)) ->
        HeadFrom rec I' q h vs fs.
    Proof.
      intros rec I' q [m | m g] ws h vs fs He E; cbn [carriedHead] in E.
      - injection E as <- <- <-; left; exists ws.
        split; [intros u Hu; apply mem_vsW; exact Hu |].
        split; [exact He | split; [reflexivity |]].
        intros g Hg; exact (Wide.FSet.empty_spec Hg).
      - destruct (rec m g) eqn:Er; injection E as <- <- <-.
        + right; exists m, g, ws; split; [reflexivity |].
          split; [intros u Hu; apply mem_vsW; exact Hu |].
          split; [exact Er | split; [exact He |]].
          intros g' Hg'; apply SOf.singleton_in in Hg'; subst g'.
          split; [exact Er | exists ws; exact He].
        + left; exists ws; split; [intros u Hu; apply mem_vsW; exact Hu |].
          split; [exact He | split; [cbn [isW]; rewrite Er; reflexivity |]].
          intros g' Hg'; exact (Wide.FSet.empty_spec Hg').
    Qed.

    Lemma elimF : forall rec I' p h vs fs,
        Wide.ParameterisedDependencyRel.In (p, (h, (vs, fs)))
          (Wide.inst_depsF (liftR rec I')) ->
        isW rec (fst p) = true /\ HeadFrom rec I' (toCore p) h vs fs.
    Proof.
      intros rec I' p h vs fs H; unfold liftR in H.
      cbn [Wide.inst_depsF] in H.
      apply Wide.ParameterisedDependencyRel.union_spec in H.
      destruct H as [H | H].
      - apply SOdf.mem_map in H.
        destruct H as [[[n v] [m [vs0 fs0]]] [Hd E]]; cbn [embedPkgW] in E.
        injection E as -> -> -> ->; split; [reflexivity |].
        apply mem_liftDepsF in Hd.
        destruct Hd as [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]];
          apply mem_mainDeps in He; destruct He as [He [_ Hh]].
        + left; exists ws.
          split; [intros u Hu; apply mem_embedVSW, mem_liftVS; exact Hu |].
          split; [exact He | split; [reflexivity |]].
          intros g Hg; apply mem_embedFSW in Hg; exact (Fe.FSet.empty_spec Hg).
        + right; exists m, g, ws; split; [reflexivity |].
          split; [intros u Hu; apply mem_embedVSW, mem_liftVS; exact Hu |].
          split; [exact Hh | split; [exact He |]].
          intros g' Hg'.
          apply mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps in Hg'.
          destruct Hg' as [He' [_ Hh']]; split; [exact Hh' | exists ws].
          exact He'.
      - apply SOdF.mem_filterMap in H; destruct H as [[q [h0 ws]] [He E]].
        destruct q as [[n | n f] v]; cbn [fst] in E.
        + destruct (isRec rec h0) eqn:Ei; [discriminate E |].
          unfold fromCore in E; injection E as <- E.
          split; [reflexivity | exact (headFrom_carried _ _ _ _ _ _ _ _ He E)].
        + destruct (rec n f) eqn:Er; [discriminate E |].
          unfold fromCore in E; injection E as <- E.
          split; [cbn [fst isW]; rewrite Er; reflexivity |].
          exact (headFrom_carried _ _ _ _ _ _ _ _ He E).
    Qed.

    Lemma elimA : forall rec I' p f h vs fs,
        Wide.AdditionalDependencyRel.In ((p, f), (h, (vs, fs)))
          (Wide.inst_depsA (liftR rec I')) ->
        exists n v, p = (ReducedN.Orig n, v) /\ rec n f = true /\
          HeadFrom rec I' (ReducedN.FeaturePackage n f, v) h vs fs.
    Proof.
      intros rec I' p f h vs fs H; unfold liftR in H.
      cbn [Wide.inst_depsA] in H.
      apply Wide.AdditionalDependencyRel.union_spec in H; destruct H as [H | H].
      - apply SOda.mem_map in H.
        destruct H as [[[[n v] f'] [m [vs0 fs0]]] [Hd E]]; cbn [embedPkgW] in E.
        injection E as -> -> -> -> ->; exists n, v.
        apply mem_liftDepsA in Hd; destruct Hd as [Hd _].
        apply mem_liftDepsARaw in Hd.
        destruct Hd as [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]];
          apply mem_mainDeps in He; destruct He as [He [Hr Hh]];
          (split; [reflexivity | split; [exact Hr |]]).
        + left; exists ws.
          split; [intros u Hu; apply mem_embedVSW, mem_liftVS; exact Hu |].
          split; [exact He | split; [reflexivity |]].
          intros g Hg; apply mem_embedFSW in Hg; exact (Fe.FSet.empty_spec Hg).
        + right; exists m, g, ws; split; [reflexivity |].
          split; [intros u Hu; apply mem_embedVSW, mem_liftVS; exact Hu |].
          split; [exact Hh | split; [exact He |]].
          intros g' Hg'.
          apply mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps in Hg'.
          destruct Hg' as [He' [_ Hh']]; split; [exact Hh' | exists ws].
          exact He'.
      - apply SOdA.mem_filterMap in H; destruct H as [[q [h0 ws]] [He E]].
        destruct q as [[n | n f'] v]; cbn beta iota in E; [discriminate E |].
        destruct (rec n f' && negb (isRec rec h0)) eqn:Eb; [| discriminate E].
        apply andb_true_iff in Eb; destruct Eb as [Hr Hi].
        apply negb_true_iff in Hi.
        injection E as <- <- <- <- <-.
        exists n, v; split; [reflexivity | split; [exact Hr |]].
        left; exists ws; split; [intros u Hu; apply mem_vsW; exact Hu |].
        split; [exact He | split].
        + destruct h0 as [m | m g]; cbn [isRec] in Hi; [discriminate Hi |].
          cbn [isW]; rewrite Hi; reflexivity.
        + intros g Hg; exact (Wide.FSet.empty_spec Hg).
    Qed.

    Theorem liftR_sound : forall rec I' T,
        Wide.IsResolution (liftR rec I') T ->
        C.IsResolution I' (encodeW (liftR rec I') T).
    Proof.
      intros rec I' T [Hsub Hroot Hpc Hac _ Hvu Hsm].
      assert (HP : forall p fs, Wide.FeaturedSet.In (p, fs) T ->
                C.PackageSet.In (toCore p) (encodeW (liftR rec I') T))
        by (intros p fs H; apply mem_encodeW; left; exists fs; exact H).
      assert (HF : forall n v fs f,
                Wide.FeaturedSet.In ((ReducedN.Orig n, v), fs) T ->
                Wide.FSet.In f fs ->
                C.PackageSet.In (ReducedN.FeaturePackage n f, v)
                  (encodeW (liftR rec I') T))
        by (intros n v fs f H Hf; apply mem_encodeW; right;
            exists n, v, fs, f; auto).
      assert (Hfin : forall h ws vs fs, VSub vs ws ->
                (forall m g, h = ReducedN.FeaturePackage m g -> rec m g =
                 true ->
                   Wide.FSet.In g fs) ->
                (exists v, Wide.VSet.In v vs /\ exists fs',
                   Wide.FSet.Subset fs fs' /\
                   Wide.FeaturedSet.In ((hW rec h, v), fs') T) ->
                exists w, C.VSet.In w ws /\
                  C.PackageSet.In (h, w) (encodeW (liftR rec I') T)).
      { intros h ws vs fs Hvs Hg [v [Hv [fs' [Hs' HT]]]].
        exists v; split; [exact (Hvs v Hv) |].
        destruct h as [m | m g]; [exact (HP _ _ HT) |].
        revert HT; cbn [hW]; destruct (rec m g) eqn:Er; intro HT.
        - exact (HF _ _ _ g HT (Hs' g (Hg m g eq_refl Er))).
        - exact (HP _ _ HT). }
      constructor.
      - intros q Hq; apply mem_encodeW in Hq.
        destruct Hq as [[fs H] | [n [v [fs [f [H [Hf ->]]]]]]].
        + exact (proj1 (proj1 (mem_realR rec I' _) (Hsub _ _ H))).
        + destruct (proj1 (mem_supportR rec I' _ _) (Hsm _ _ _ H Hf))
            as [n' [v' [E [Hr _]]]].
          injection E as <- <-; exact Hr.
      - exact (HP _ _ Hroot).
      - intros q Hq h ws He; apply mem_encodeW in Hq.
        destruct Hq as [[fs H] | [n [v [fs [f [H [Hf ->]]]]]]].
        + pose proof (proj2 (proj1 (mem_realR rec I' _) (Hsub _ _ H))) as Hw.
          destruct (introF rec I' q h ws He Hw) as [vs [fs0 [Hd [Hvs Hg]]]].
          exact (Hfin h ws vs fs0 Hvs Hg (Hpc _ _ H _ _ _ Hd)).
        + destruct (proj1 (mem_supportR rec I' _ _) (Hsm _ _ _ H Hf))
            as [n' [v' [E [_ Hr]]]].
          injection E as <- <-.
          destruct (introA rec I' n f v h ws He Hr)
            as [[-> Hv] | [vs [fs0 [Hd [Hvs Hg]]]]].
          * exists v; split; [exact Hv | exact (HP _ _ H)].
          * exact (Hfin h ws vs fs0 Hvs Hg (Hac _ _ H f Hf _ _ _ Hd)).
      - intros nm w w' Hw Hw'; apply mem_encodeW in Hw, Hw'.
        destruct Hw as [[fs H] | [n [v [fs [f [H [Hf E]]]]]]];
          destruct Hw' as [[fs' H'] | [n' [v' [fs' [f' [H' [Hf' E']]]]]]].
        + exact (Hvu _ _ _ _ _ H H').
        + exfalso; injection E' as -> ->.
          pose proof (proj2 (proj1 (mem_realR rec I' _) (Hsub _ _ H))) as Hw.
          cbn [fst isW fromCore] in Hw.
          destruct (proj1 (mem_supportR rec I' _ _) (Hsm _ _ _ H' Hf'))
            as [a [b [Eab [_ Hr]]]].
          injection Eab as <- <-; rewrite Hr in Hw; discriminate Hw.
        + exfalso; injection E as -> ->.
          pose proof (proj2 (proj1 (mem_realR rec I' _) (Hsub _ _ H'))) as Hw.
          cbn [fst isW fromCore] in Hw.
          destruct (proj1 (mem_supportR rec I' _ _) (Hsm _ _ _ H Hf))
            as [a [b [Eab [_ Hr]]]].
          injection Eab as <- <-; rewrite Hr in Hw; discriminate Hw.
        + injection E as -> ->; injection E' as <- <- ->.
          exact (Hvu _ _ _ _ _ H H').
    Qed.

    Definition RecOK (rec : Rec) (I' : C.Inst) : Prop :=
      forall m g, rec m g = true -> RecogP I' m g.
    Definition RootOK (rec : Rec) (I' : C.Inst) : Prop :=
      forall a b g, C.inst_root I' = (ReducedN.Orig a, b) -> rec a g = true ->
        ~ C.PackageSet.In (ReducedN.FeaturePackage a g, b) (C.inst_real I').

    Theorem liftR_complete : forall rec I' S', RecOK rec I' -> RootOK rec I' ->
        C.IsResolution I' S' ->
        Wide.IsResolution (liftR rec I') (decodeW (liftR rec I') S').
    Proof.
      intros rec I' S' Hrec Hroot0 HS.
      pose proof HS as [Hsub Hroot Hdep Huniq].
      assert (Hrg : forall n f v,
                C.PackageSet.In (ReducedN.FeaturePackage n f, v) S' ->
                recognised (liftR rec I') n f v = rec n f).
      { intros n f v H; destruct (rec n f) eqn:Er.
        - apply recognised_liftR; split; [exact (Hsub _ H) | exact Er].
        - destruct (recognised (liftR rec I') n f v) eqn:E; [| reflexivity].
          apply recognised_liftR in E; destruct E as [_ E]; congruence. }
      assert (Hbase : forall m g w, rec m g = true ->
                C.PackageSet.In (ReducedN.FeaturePackage m g, w) S' ->
                C.PackageSet.In (ReducedN.Orig m, w) S').
      { intros m g w Er H; destruct (Hrec _ _ Er) as [Hb _].
        destruct (Hdep _ H _ _ (Hb w (Hsub _ H))) as [u [Hu Hu']].
        apply SOvt.singleton_in in Hu; subst u; exact Hu'. }
      assert (HinS : forall h v fs,
                Wide.FeaturedSet.In ((h, v), fs) (decodeW (liftR rec I') S') ->
                C.PackageSet.In (h, v) S').
      { intros h v fs H; apply mem_decodeW in H.
        destruct H as [[n [-> [H _]]] | [n [f [-> [H _]]]]]; exact H. }
      assert (Hhead : forall q h vs fs, C.PackageSet.In q S' ->
                HeadFrom rec I' q h vs fs ->
                exists v, Wide.VSet.In v vs /\
                  exists fs', Wide.FSet.Subset fs fs' /\
                  Wide.FeaturedSet.In ((h, v), fs')
                    (decodeW (liftR rec I') S')).
      { intros q h vs fs Hq
          [[ws [Hvs [He [Hw Hfs]]]] | [m [g0 [ws [-> [Hvs [Hr0 [He Hfs]]]]]]]].
        - destruct (Hdep _ Hq _ _ He) as [w [Hw' HwS]].
          exists w; split; [exact (Hvs _ Hw') |].
          destruct h as [m | m g].
          + exists (featsW (liftR rec I') m w S').
            split; [intros g Hg; destruct (Hfs g Hg) |].
            apply mem_decodeW; left; exists m; auto.
          + exists Wide.FSet.empty.
            split; [intros g' Hg'; destruct (Hfs g' Hg') |].
            apply mem_decodeW; right; exists m, g.
            split; [reflexivity | split; [exact HwS | split; [| reflexivity]]].
            rewrite (Hrg _ _ _ HwS); cbn [isW] in Hw.
            apply negb_true_iff in Hw; exact Hw.
        - destruct (Hdep _ Hq _ _ He) as [w [Hw' HwS]].
          pose proof (Hbase _ _ _ Hr0 HwS) as HwO.
          exists w; split; [exact (Hvs _ Hw') |].
          exists (featsW (liftR rec I') m w S'); split.
          + intros g Hg; destruct (Hfs g Hg) as [Hr [ws' He']].
            destruct (Hdep _ Hq _ _ He') as [w' [_ Hw'S]].
            pose proof (Huniq _ _ _ HwO (Hbase _ _ _ Hr Hw'S)) as <-.
            apply mem_featsW; split; [exact Hw'S |].
            rewrite (Hrg _ _ _ Hw'S); exact Hr.
          + apply mem_decodeW; left; exists m; auto. }
      constructor.
      - intros [h v] fs H; apply mem_realR; apply mem_decodeW in H.
        destruct H as [[n [-> [H _]]] | [n [f [-> [H [Hr _]]]]]].
        + split; [exact (Hsub _ H) | reflexivity].
        + split; [exact (Hsub _ H) |].
          rewrite (Hrg _ _ _ H) in Hr; cbn [fst isW]; rewrite Hr; reflexivity.
      - change (Wide.FeaturedSet.In (fromCore (C.inst_root I'), Wide.FSet.empty)
                  (decodeW (liftR rec I') S')).
        destruct (C.inst_root I') as [[a | a g] b] eqn:Er.
        + apply mem_decodeW; left; exists a.
          split; [reflexivity | split; [exact Hroot |]].
          apply Wide.FSet.ext; intro g; rewrite mem_featsW; split.
          * intro H; destruct (Wide.FSet.empty_spec H).
          * intros [H Hr]; rewrite (Hrg _ _ _ H) in Hr.
            destruct (Hroot0 a b g Er Hr (Hsub _ H)).
        + destruct (rec a g) eqn:Erg.
          * exfalso; destruct (Hrec _ _ Erg) as [_ Hn]; apply Hn.
            rewrite Er; reflexivity.
          * apply mem_decodeW; right; exists a, g.
            split; [reflexivity | split; [exact Hroot | split]].
            -- rewrite (Hrg _ _ _ Hroot); exact Erg.
            -- reflexivity.
      - intros p fs_p Hp h vs fs Hd.
        destruct (elimF rec I' p h vs fs Hd) as [_ Hh].
        apply (Hhead (toCore p)); [| exact Hh].
        destruct p as [h0 v0]; exact (HinS _ _ _ Hp).
      - intros p fs_p Hp f Hf h vs fs Hd.
        destruct (elimA rec I' p f h vs fs Hd) as [n [v [-> [_ Hh]]]].
        apply (Hhead (ReducedN.FeaturePackage n f, v)); [| exact Hh].
        apply mem_decodeW in Hp.
        destruct Hp as [[n' [E [_ ->]]] | [n' [f' [E _]]]];
          [injection E as <- | discriminate E].
        apply mem_featsW in Hf; exact (proj1 Hf).
      - intros h v v' fs fs' H H'.
        pose proof (Huniq _ _ _ (HinS _ _ _ H) (HinS _ _ _ H')) as <-.
        apply mem_decodeW in H, H'.
        destruct H as [[n [-> [_ ->]]] | [n [f [-> [_ [_ ->]]]]]];
          destruct H' as [[n' [E [_ ->]]] | [n' [f' [E [_ [_ ->]]]]]];
          try discriminate E.
        + injection E as <-; reflexivity.
        + reflexivity.
      - intros h v v' fs fs' H H'.
        exact (Huniq _ _ _ (HinS _ _ _ H) (HinS _ _ _ H')).
      - intros [h v] fs f H Hf; apply mem_supportR.
        apply mem_decodeW in H.
        destruct H as [[n [-> [_ ->]]] | [n [f' [-> [_ [_ ->]]]]]].
        + apply mem_featsW in Hf; destruct Hf as [Hf Hr].
          rewrite (Hrg _ _ _ Hf) in Hr.
          exists n, v.
          split; [reflexivity | split; [exact (Hsub _ Hf) | exact Hr]].
        + destruct (Wide.FSet.empty_spec Hf).
    Qed.

    (* Round-Trip: on a reduction's output every feature name is recognised,
       nothing is carried, and the lift is lift_0, embedded. *)
    Lemma recB_reduce : forall I,
        (forall f,
           ~ Fe.SupportRel.In (Fe.inst_root I, f) (Fe.inst_support I)) ->
        forall m g, recB (reduce I) m g = true.
    Proof.
      intros I Hr m g; apply recB_spec; split; [| split].
      - intros w H; unfold reduce in H |- *.
        cbn [C.inst_real C.inst_deps] in H |- *.
        apply mem_reduceReal_featurePackage in H; destruct H as [Hs HR].
        apply mem_reduceDeps, EdgeSupport; assumption.
      - unfold reduce; cbn [C.inst_root].
        destruct (Fe.inst_root I) as [n v]; cbn; discriminate.
      - intros b Er H; unfold reduce in Er, H.
        cbn [C.inst_root C.inst_real] in Er, H.
        apply mem_reduceReal_featurePackage in H; destruct H as [Hs _].
        revert Er Hr; destruct (Fe.inst_root I) as [a b']; intros Er Hr.
        cbn in Er; injection Er as -> ->; exact (Hr g Hs).
    Qed.

    Lemma mainReal_all : forall rec I', (forall m g, rec m g = true) ->
        mainReal rec I' = C.inst_real I'.
    Proof.
      intros rec I' H; apply C.PackageSet.ext; intro q; rewrite mem_mainReal.
      destruct q as [[n | n f] v]; cbn [fst isRec]; rewrite ?H; tauto.
    Qed.

    Lemma mainDeps_all : forall rec I', (forall m g, rec m g = true) ->
        mainDeps rec I' = C.inst_deps I'.
    Proof.
      intros rec I' H; apply C.DependencyRel.ext; intros [q [h ws]].
      rewrite mem_mainDeps.
      destruct q as [[n | n f] v], h as [m | m g]; cbn [fst isRec];
        rewrite ?H; tauto.
    Qed.

    Lemma carriedReal_all : forall rec R' X, (forall m g, rec m g = true) ->
        Wide.PackageSet.union X (carriedReal rec R') = X.
    Proof.
      intros rec R' X H; apply Wide.PackageSet.ext; intro p.
      rewrite Wide.PackageSet.union_spec; split; [| intro Hp; left; exact Hp].
      intros [Hp | Hp]; [exact Hp | exfalso].
      unfold carriedReal in Hp; apply SOcw.mem_filterMap in Hp.
      destruct Hp as [[[n | n f] v] [_ E]]; cbn [fst isRec] in E;
        rewrite ?H in E; discriminate E.
    Qed.

    Lemma carriedF_all : forall rec D' X, (forall m g, rec m g = true) ->
        Wide.ParameterisedDependencyRel.union X (carriedF rec D') = X.
    Proof.
      intros rec D' X H; apply Wide.ParameterisedDependencyRel.ext; intro e.
      rewrite Wide.ParameterisedDependencyRel.union_spec.
      split; [| intro He; left; exact He].
      intros [He | He]; [exact He | exfalso].
      unfold carriedF in He; apply SOdF.mem_filterMap in He.
      destruct He as [[[[n | n f] v] [[m | m g] ws]] [_ E]];
        cbn [fst isRec] in E; rewrite ?H in E; discriminate E.
    Qed.

    Lemma carriedA_all : forall rec D' X, (forall m g, rec m g = true) ->
        Wide.AdditionalDependencyRel.union X (carriedA rec D') = X.
    Proof.
      intros rec D' X H; apply Wide.AdditionalDependencyRel.ext; intro e.
      rewrite Wide.AdditionalDependencyRel.union_spec.
      split; [| intro He; left; exact He].
      intros [He | He]; [exact He | exfalso].
      unfold carriedA in He; apply SOdA.mem_filterMap in He.
      destruct He as [[[[n | n f] v] [[m | m g] ws]] [_ E]];
        cbn beta iota in E; try discriminate E;
        cbn [isRec] in E; rewrite ?H in E; discriminate E.
    Qed.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (Fe.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros I [Hr [Hf Ha]]; pose proof (recB_reduce I Hr) as Hall.
      change (lift tt (reduce I) = embedW (Lifting.normalForm I)).
      rewrite <- (Lifting.feature_lift_round_trip I Hf Ha).
      unfold lift, liftR, embedW, Lifting.lift.
      rewrite (mainReal_all _ _ Hall), (mainDeps_all _ _ Hall),
        (carriedReal_all _ _ _ Hall), (carriedF_all _ _ _ Hall),
        (carriedA_all _ _ _ Hall).
      cbn [Fe.inst_real Fe.inst_support Fe.inst_depsF Fe.inst_depsA
           Fe.inst_root].
      f_equal.
    Qed.

    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c I' _; split.
      - intros T HT; exact (liftR_sound _ _ _ HT).
      - intros S' HS'; apply liftR_complete; [| | exact HS'].
        + intros m g Hr; apply recB_spec; exact Hr.
        + intros a b g Er Hr; apply recB_spec in Hr.
          exact (proj2 (proj2 Hr) b Er).
    Qed.

    (* The lift can put (m, ws) and (FeaturePackage m f, ws') on one name m
       of W.  Merged, it is functional in name, and correct with the same
       codec: decode reads only the support, which merging keeps, and
       encode reads nothing of J. *)
    Theorem merge_lift_functionalInName : forall c I',
        Wide.Reduction.Lifting.ParameterisedFunctionalInName
          (Wide.inst_depsF (Wide.Merge.merge (lift c I'))) /\
        Wide.Reduction.Lifting.AdditionalFunctionalInName
          (Wide.inst_depsA (Wide.Merge.merge (lift c I'))).
    Proof. intros c I'; apply Wide.Merge.merge_functionalInName. Qed.

    Theorem merge_lift_correct : forall c I',
        C.AsCalculus.FunctionalInName I' ->
        K.Sound (Wide.Merge.merge (lift c I')) I' /\
        K.Complete (Wide.Merge.merge (lift c I')) I'.
    Proof.
      intros c I' Hfn; destruct (lift_correct c I' Hfn) as [Hs Hc]; split.
      - intros T HT; apply Hs, Wide.Merge.merge_resolution_iff; exact HT.
      - intros S' HS'; apply Wide.Merge.merge_resolution_iff.
        exact (Hc S' HS').
    Qed.

    Corollary embedW_correct : forall I, RoundTripHyp I ->
        K.Sound (embedW (Lifting.normalForm I)) (reduce I) /\
        K.Complete (embedW (Lifting.normalForm I)) (reduce I).
    Proof.
      intros I Hrt; pose proof (lift_round_trip I Hrt) as E.
      change (lift tt (reduce I) = embedW (Lifting.normalForm I)) in E.
      rewrite <- E; split.
      - intros T HT; exact (liftR_sound _ _ _ HT).
      - intros S' HS'; apply liftR_complete; [| | exact HS'].
        + intros m g Hr; apply recB_spec; exact Hr.
        + intros a b g Er Hr; apply recB_spec in Hr.
          exact (proj2 (proj2 Hr) b Er).
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryFeature.

Module NatCarry := CarryFeature Nat_as_OT Nat_as_OT Nat_as_OT.

(* The lift on the reduction's output and on core instances it never
   produces.  The resolutions on both sides and the codec between them are
   checked in test/theories/CarryFeatureExamples.v. *)
Module Examples.
  Import NatCarry Fe.Reduction Codec.

  Definition o (n v : nat) : C.Package.t := (ReducedN.Orig n, v).
  Definition fp (n f v : nat) : C.Package.t :=
    (ReducedN.FeaturePackage n f, v).
  Definition cvs (l : list nat) : C.VSet.t := C.VSet.ofList l.
  Definition vs (l : list nat) : Fe.VSet.t := Fe.VSet.ofList l.
  Definition fs (l : list nat) : Fe.FSet.t := Fe.FSet.ofList l.
  Definition wvs (l : list nat) : Wide.VSet.t := Wide.VSet.ofList l.
  Definition wfs (l : list nat) : Wide.FSet.t := Wide.FSet.ofList l.

  Definition nameEq (n m : ReducedN.t) : bool :=
    match ReducedN.compare n m with Eq => true | _ => false end.
  Definition pkgEq (p q : C.Package.t) : bool :=
    nameEq (fst p) (fst q) && Nat.eqb (snd p) (snd q).

  Definition sameW (I J : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real I) (Wide.inst_real J) &&
    Wide.SupportRel.equal (Wide.inst_support I) (Wide.inst_support J) &&
    Wide.ParameterisedDependencyRel.equal (Wide.inst_depsF I)
      (Wide.inst_depsF J) &&
    Wide.AdditionalDependencyRel.equal (Wide.inst_depsA I)
      (Wide.inst_depsA J) &&
    pkgEq (Wide.inst_root I) (Wide.inst_root J).

  Definition mkFe Rl Sl Dfl Dal r : Fe.Inst :=
    Fe.MkInst (Fe.PackageSet.ofList Rl) (Fe.SupportRel.ofList Sl)
      (Fe.ParameterisedDependencyRel.ofList Dfl)
      (Fe.AdditionalDependencyRel.ofList Dal) r.
  Definition mkW Rl Sl Dfl Dal r : Wide.Inst :=
    Wide.MkInst (Wide.PackageSet.ofList Rl) (Wide.SupportRel.ofList Sl)
      (Wide.ParameterisedDependencyRel.ofList Dfl)
      (Wide.AdditionalDependencyRel.ofList Dal) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  (* (a) A reduction: the root (1,1) needs 2 with feature 0, and feature 0
     of (2,1) needs 3.  Every feature name is recognised and the lift is
     featI embedded. *)
  Definition featI := mkFe [(1, 1); (2, 1); (3, 1)] [((2, 1), 0)]
    [((1, 1), (2, (vs [1], fs [0])))]
    [(((2, 1), 0), (3, (vs [1], fs [])))] (1, 1).
  Definition featA := reduce featI.
  Example featA_lift :
    sameW (Lift.lift tt featA) (embedW (Lifting.normalForm featI)) = true.
  Proof. reflexivity. Qed.

  (* (d) A feature package with no edge to its own package: the root needs
     feature 0 of 2 at 1.  Not recognised, so carried. *)
  Definition featD := mkCore [o 1 1; o 2 1; fp 2 0 1]
    [(o 1 1, (ReducedN.FeaturePackage 2 0, cvs [1]))] (o 1 1).
  Example featD_lift : sameW (Lift.lift tt featD)
    (mkW [o 1 1; o 2 1; fp 2 0 1] []
       [(o 1 1, (ReducedN.FeaturePackage 2 0, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.

  (* (e) The reduction of an input whose root supports a feature, which is
     no instance: the root has no features.  Feature package (1,0,1) is of
     the root's own package, so (1, 0) is not recognised and the package is
     carried, with its edge. *)
  Definition featRootI := mkFe [(1, 1)] [((1, 1), 0)] [] [] (1, 1).
  Definition featE := reduce featRootI.
  Example featE_carried : sameW (Lift.lift tt featE)
    (mkW [o 1 1; fp 1 0 1] []
       [(fp 1 0 1, (ReducedN.Orig 1, (wvs [1], wfs [])))] [] (o 1 1)) = true.
  Proof. reflexivity. Qed.

  (* (v) Another version of the root's name with a feature, in a
     reduction: (1, 0) stays recognised, as Round-Trip needs. *)
  Definition featVI := mkFe [(1, 1); (1, 2)] [((1, 2), 0)] [] [] (1, 1).
  Example featV_lift : sameW (Lift.lift tt (reduce featVI))
    (embedW (Lifting.normalForm featVI)) = true.
  Proof. reflexivity. Qed.
End Examples.
