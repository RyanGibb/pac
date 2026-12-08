From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core Feature ConcurrentFeature.

(* The carrying variant, for Concurrent Feature.  The lift goes into
   Concurrent Feature over wider names, N + Name, and versions,
   (V * G) + V.  An original package (n, v) of granule w is (inl n,
   inl (v, w)): the granule moves into the version, so that one name still
   spans every granule, as a dependency needs.  A carried core package
   (h, u) is (inr h, inr u), whose granule is constant, so that it has one
   version, as in the core.  A granular package is carried exactly when
   the instance has no original package of its name.  Decode and encode
   are the reduction's own on what the instance recognises, and the
   identity on the rest. *)
Module CarryConcurrentFeature (N V F G : UsualOrderedType).
  Module CF := ConcurrentFeature N V F G.
  Import CF.Reduction.
  Module C := CF.Reduction.Reduced.
  Module NW := SumUOT N CF.Reduction.NameOT.
  Module VG := PairUOT V G.
  Module VW := SumUOT VG V.
  Module GW := SumUOT G BoolOT.
  Module W := ConcurrentFeature NW VW F GW.
  Module NEqb := UOTEqb N.
  Module VEqb := UOTEqb V.
  Module FEqb := UOTEqb F.
  Module WPEqb := UOTEqb W.Package.

  Definition granW (x : VW.t) : GW.t :=
    match x with inl (_, w) => inl w | inr _ => inr true end.

  (* Core packages and W packages: a granular package goes to its name's
     original when the instance has one, and every other package is
     carried. *)
  Definition toCore (p : W.Package.t) : option C.Package.t :=
    match p with
    | (inl n, inl (v, w)) => Some (Name.GranularOrig n w, v)
    | (inr h, inr u) => Some (h, u)
    | _ => None
    end.

  Definition recName (J : W.Inst) (n : N.t) : bool :=
    W.PackageSet.exists_ (fun p =>
        match p with (inl n', inl _) => NEqb.eqb n n' | _ => false end)
      (W.inst_real J).

  Definition fromCore (J : W.Inst) (q : C.Package.t) : W.Package.t :=
    match q with
    | (Name.GranularOrig n w, v) =>
        if recName J n then (inl n, inl (v, w)) else (inr (fst q), inr v)
    | (h, u) => (inr h, inr u)
    end.

  Definition Consistent (J : W.Inst) (p : W.Package.t) : Prop :=
    match p with
    | (inl n, inl _) => recName J n = true
    | (inr (Name.GranularOrig n _), inr _) => recName J n = false
    | (inr _, inr _) => True
    | _ => False
    end.

  (* An instance of Concurrent Feature, read in the wider types. *)
  Definition embedPkgW (g : V.t -> G.t) (p : CF.Package.t) : W.Package.t :=
    (inl (fst p), inl (snd p, g (snd p))).

  Module SOv := SetOps V VW CF.VSet W.VSet.
  Definition embedVSW (g : V.t -> G.t) (vs : CF.VSet.t) : W.VSet.t :=
    SOv.map (fun u => inl (u, g u)) vs.

  Module SOf := SetOps F F CF.Feature.FSet W.Feature.FSet.
  Definition embedFS (fs : CF.Feature.FSet.t) : W.Feature.FSet.t :=
    SOf.map (fun f => f) fs.

  Module SOp := SetOps CF.Package W.Package CF.PackageSet W.PackageSet.
  Module SOs := SetOps CF.Feature.PackageF W.Feature.PackageF
    CF.Feature.SupportRel W.Feature.SupportRel.
  Module SOdF := SetOps CF.Feature.ParameterisedDependencyElt
    W.Feature.ParameterisedDependencyElt
    CF.Feature.ParameterisedDependencyRel
    W.Feature.ParameterisedDependencyRel.
  Module SOdA := SetOps CF.Feature.AdditionalDependencyElt
    W.Feature.AdditionalDependencyElt CF.Feature.AdditionalDependencyRel
    W.Feature.AdditionalDependencyRel.

  Definition embedW (I : CF.Inst) : W.Inst :=
    let g := CF.inst_gran I in
    W.MkInst (SOp.map (embedPkgW g) (CF.inst_real I))
      (SOs.map (fun '(p, f) => (embedPkgW g p, f)) (CF.inst_support I))
      (SOdF.map (fun '(p, (m, (vs, fs))) =>
           (embedPkgW g p, (inl m, (embedVSW g vs, embedFS fs))))
         (CF.inst_depsF I))
      (SOdA.map (fun '((p, f), (m, (vs, fs))) =>
           ((embedPkgW g p, f), (inl m, (embedVSW g vs, embedFS fs))))
         (CF.inst_depsA I))
      granW (embedPkgW g (CF.inst_root I)).

  Module SOr := SetOps CF.Feature.Featured W.Feature.Featured
    CF.Feature.FeaturedSet W.Feature.FeaturedSet.
  Module SOpi := SetOps CF.ParentElt W.ParentElt CF.ParentRel W.ParentRel.

  Definition embedRes (g : V.t -> G.t) (x : CF.AsReduction.Resolution) :
      W.AsReduction.Resolution :=
    (SOr.map (fun '(p, fs) => (embedPkgW g p, embedFS fs)) (fst x),
     SOpi.map (fun '(q, p) => (embedPkgW g q, embedPkgW g p)) (snd x)).

  (* What an instance recognises, read off it alone: a feature it supports,
     an intermediate of one of its dependencies between originals, and a
     feature intermediate of such a dependency's features. *)
  Definition recGFP (J : W.Inst) (n : N.t) (f : F.t) (w : G.t) (v : V.t) :
      bool :=
    W.Feature.SupportRel.mem ((inl n, inl (v, w)), f) (W.inst_support J).

  Definition isParent (n : N.t) (v : V.t) (p : W.Package.t) : bool :=
    match p with
    | (inl n', inl (v', _)) => NEqb.eqb n n' && VEqb.eqb v v'
    | _ => false
    end.

  Definition isOrigName (m : N.t) (a : NW.t) : bool :=
    match a with inl m' => NEqb.eqb m m' | inr _ => false end.

  Definition recInt (J : W.Inst) (n : N.t) (v : V.t) (m : N.t) : bool :=
    W.Feature.ParameterisedDependencyRel.exists_ (fun '(p, (a, _)) =>
        isParent n v p && isOrigName m a) (W.inst_depsF J) ||
    W.Feature.AdditionalDependencyRel.exists_ (fun '((p, _), (a, _)) =>
        isParent n v p && isOrigName m a) (W.inst_depsA J).

  Definition recIntF (J : W.Inst) (n : N.t) (v : V.t) (m : N.t) (f : F.t) :
      bool :=
    W.Feature.ParameterisedDependencyRel.exists_ (fun '(p, (a, (_, fs))) =>
        isParent n v p && isOrigName m a && W.Feature.FSet.mem f fs)
      (W.inst_depsF J).

  Definition recIntA (J : W.Inst) (n : N.t) (v : V.t) (f : F.t) (m : N.t)
      (f' : F.t) : bool :=
    W.Feature.AdditionalDependencyRel.exists_
      (fun '((p, f0), (a, (_, fs))) =>
         isParent n v p && FEqb.eqb f f0 && isOrigName m a &&
         W.Feature.FSet.mem f' fs)
      (W.inst_depsA J).

  Definition recognised (J : W.Inst) (q : C.Package.t) : bool :=
    match q with
    | (Name.GranularOrig n _, _) => recName J n
    | (Name.GranularFeaturePackage n f w, v) => recGFP J n f w v
    | (Name.Intermediate n v m, _) => recInt J n v m
    | (Name.IntermediateF n v m f, _) => recIntF J n v m f
    | (Name.IntermediateA n v f m f', _) => recIntA J n v f m f'
    end.

  Definition isGO (q : C.Package.t) : bool :=
    match q with (Name.GranularOrig _ _, _) => true | _ => false end.

  (* Kept by decode, as a package: every granular package, and every other
     package that is not recognised. *)
  Definition kept (J : W.Inst) (q : C.Package.t) : bool :=
    isGO q || negb (recognised J q).

  Module SOcf := SetOps C.Package F C.PackageSet W.Feature.FSet.
  Definition featsW (J : W.Inst) (n : N.t) (w : G.t) (v : V.t)
      (S' : C.PackageSet.t) : W.Feature.FSet.t :=
    SOcf.filterMap (fun q =>
        match q with
        | (Name.GranularFeaturePackage n' f w', v') =>
            if C.Package.eq_dec q (Name.GranularFeaturePackage n f w, v)
            then if recGFP J n f w v then Some f else None
            else None
        | _ => None
        end) S'.

  Definition featsDec (J : W.Inst) (q : C.Package.t) (S' : C.PackageSet.t) :
      W.Feature.FSet.t :=
    match q with
    | (Name.GranularOrig n w, v) =>
        if recName J n then featsW J n w v S' else W.Feature.FSet.empty
    | _ => W.Feature.FSet.empty
    end.

  Module SOcF := SetOps C.Package W.Feature.Featured C.PackageSet
    W.Feature.FeaturedSet.
  Definition decSet (J : W.Inst) (S' : C.PackageSet.t) :
      W.Feature.FeaturedSet.t :=
    SOcF.filterMap (fun q =>
        if kept J q then Some (fromCore J q, featsDec J q S') else None) S'.

  (* A W package is in the decoded set when it is the image of a kept
     package of S'. *)
  Definition inDec (J : W.Inst) (S' : C.PackageSet.t) (p : W.Package.t) :
      bool :=
    match toCore p with
    | Some q => C.PackageSet.mem q S' && WPEqb.eqb (fromCore J q) p &&
                kept J q
    | None => false
    end.

  Definition hasFeat (J : W.Inst) (S' : C.PackageSet.t) (p : W.Package.t)
      (f : F.t) : bool :=
    inDec J S' p &&
    match p with
    | (inl n, inl (v, w)) =>
        C.PackageSet.mem (Name.GranularFeaturePackage n f w, v) S' &&
        recGFP J n f w v
    | _ => false
    end.

  Module SOxp := SetOps VW W.ParentElt W.VSet W.ParentRel.
  (* The reduction's parents: a version whose intermediate is chosen. *)
  Definition chosenInt (S' : C.PackageSet.t) (n : N.t) (v : V.t) (m : N.t)
      (p : W.Package.t) (a : NW.t) (vs : W.VSet.t) : W.ParentRel.t :=
    SOxp.filterMap (fun x =>
        match x with
        | inl (u, _) =>
            if C.PackageSet.mem (Name.Intermediate n v m, u) S'
            then Some ((a, x), p) else None
        | inr _ => None
        end) vs.

  (* A carried dependency's parent: whichever version is chosen. *)
  Definition chosenAny (J : W.Inst) (S' : C.PackageSet.t) (p : W.Package.t)
      (a : NW.t) (vs : W.VSet.t) : W.ParentRel.t :=
    SOxp.filterMap (fun x =>
        if inDec J S' (a, x) then Some ((a, x), p) else None) vs.

  Module SOpF := SetOps W.Feature.ParameterisedDependencyElt W.ParentElt
    W.Feature.ParameterisedDependencyRel W.ParentRel.
  Module SOpA := SetOps W.Feature.AdditionalDependencyElt W.ParentElt
    W.Feature.AdditionalDependencyRel W.ParentRel.

  Definition decPi (J : W.Inst) (S' : C.PackageSet.t) : W.ParentRel.t :=
    W.ParentRel.union
      (SOpF.unionMap (fun '(p, (a, (vs, _))) =>
           match p, a with
           | (inl n, inl (v, w)), inl m =>
               if C.PackageSet.mem (Name.GranularOrig n w, v) S'
               then chosenInt S' n v m p a vs else W.ParentRel.empty
           | _, _ =>
               if inDec J S' p then chosenAny J S' p a vs
               else W.ParentRel.empty
           end) (W.inst_depsF J))
      (SOpA.unionMap (fun '((p, f), (a, (vs, _))) =>
           match p, a with
           | (inl n, inl (v, w)), inl m =>
               if C.PackageSet.mem (Name.GranularFeaturePackage n f w, v) S'
               then chosenInt S' n v m p a vs else W.ParentRel.empty
           | _, _ =>
               if hasFeat J S' p f then chosenAny J S' p a vs
               else W.ParentRel.empty
           end) (W.inst_depsA J)).

  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) :
      W.AsReduction.Resolution :=
    (decSet J S', decPi J S').

  (* Encode: each chosen package by toCore, the feature packages of the
     chosen originals' features, and the reduction's intermediates for
     each active dependency between originals.  A carried dependency adds
     nothing: its target is itself chosen. *)
  Module SOwc := SetOps W.Feature.Featured C.Package W.Feature.FeaturedSet
    C.PackageSet.
  Module SOfc := SetOps F C.Package W.Feature.FSet C.PackageSet.
  Module SOxc := SetOps VW C.Package W.VSet C.PackageSet.
  Module SOdc := SetOps W.Feature.ParameterisedDependencyElt C.Package
    W.Feature.ParameterisedDependencyRel C.PackageSet.
  Module SOac := SetOps W.Feature.AdditionalDependencyElt C.Package
    W.Feature.AdditionalDependencyRel C.PackageSet.

  Definition activeInts (S : W.Feature.FeaturedSet.t) (pi : W.ParentRel.t)
      (p : W.Package.t) (fs : W.Feature.FSet.t) (a : NW.t) (vs : W.VSet.t)
      (h : V.t -> C.PackageSet.t) : C.PackageSet.t :=
    SOxc.unionMap (fun x =>
        match x with
        | inl (u, _) =>
            if W.Reduction.activeb S pi p fs a x then h u
            else C.PackageSet.empty
        | inr _ => C.PackageSet.empty
        end) vs.

  Definition encodeW (J : W.Inst) (x : W.AsReduction.Resolution) :
      C.PackageSet.t :=
    let S := fst x in
    let pi := snd x in
    C.PackageSet.union
      (SOwc.filterMap (fun '(p, _) => toCore p) S)
    (C.PackageSet.union
      (SOwc.unionMap (fun '(p, fs) =>
           match p with
           | (inl n, inl (v, w)) =>
               SOfc.map (fun f => (Name.GranularFeaturePackage n f w, v)) fs
           | _ => C.PackageSet.empty
           end) S)
    (C.PackageSet.union
      (SOdc.unionMap (fun '(p, (a, (vs, fs))) =>
           match p, a with
           | (inl n, inl (v, _)), inl m =>
               activeInts S pi p fs a vs (fun u =>
                 C.PackageSet.add (Name.Intermediate n v m, u)
                   (SOfc.map (fun f => (Name.IntermediateF n v m f, u)) fs))
           | _, _ => C.PackageSet.empty
           end) (W.inst_depsF J))
      (SOac.unionMap (fun '((p, f), (a, (vs, fs))) =>
           match p, a with
           | (inl n, inl (v, _)), inl m =>
               activeInts S pi p fs a vs (fun u =>
                 C.PackageSet.add (Name.Intermediate n v m, u)
                   (SOfc.map (fun f' => (Name.IntermediateA n v f m f', u))
                      fs))
           | _, _ => C.PackageSet.empty
           end) (W.inst_depsA J)))).

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall x, W.AsReduction.IsResolution J x ->
      C.IsResolution I' (encodeW J x).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' ->
      W.AsReduction.IsResolution J (decodeW J S').

  Definition Liftable (x : CF.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    exists J, W.AsLift.liftInput J = (granW, embedPkgW (fst x) (snd x)) /\
      Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : CF.AsLift.LiftInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, CF.AsLift.RoundTripHyp I ->
        lift (CF.AsLift.liftInput I) (CF.AsReduction.reduce I) =
        embedW (CF.AsLift.normalForm I).

    Parameter StructuralHyp : CF.AsLift.LiftInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        CF.AsReduction.SoundnessHyp I -> CF.AsReduction.CompletenessHyp I ->
        CF.AsLift.RoundTripHyp I ->
        StructuralHyp (CF.AsLift.liftInput I) (CF.AsReduction.reduce I).

    Parameter lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
  End IsCarryingLift.

  (* fromCore J is a bijection from core packages onto the W packages
     consistent with J, with toCore as its inverse. *)
  Lemma toCore_fromCore : forall J q, toCore (fromCore J q) = Some q.
  Proof.
    intros J [[n w | n f w | n v m | n v m f | n v f m f'] u]; cbn;
      try reflexivity.
    destruct (recName J n); reflexivity.
  Qed.

  Lemma fromCore_consistent : forall J q, Consistent J (fromCore J q).
  Proof.
    intros J [[n w | n f w | n v m | n v m f | n v f m f'] u]; cbn;
      try exact I.
    destruct (recName J n) eqn:E; cbn; exact E.
  Qed.

  Lemma fromCore_toCore : forall J p q, Consistent J p ->
      toCore p = Some q -> fromCore J q = p.
  Proof.
    intros J [[n | h] [[v w] | u]] q Hc E; cbn in Hc, E; try discriminate E;
      injection E as <-.
    - cbn; rewrite Hc; reflexivity.
    - destruct h as [n w | n f w | n v m | n v m f | n v f m f'];
        cbn in Hc |- *; try reflexivity.
      rewrite Hc; reflexivity.
  Qed.

  Section Embedding.
    Variable g : V.t -> G.t.

    Lemma embedPkgW_inj : forall p q, embedPkgW g p = embedPkgW g q -> p = q.
    Proof.
      intros [n v] [n' v'] E; cbn in E; injection E; intros; subst.
      reflexivity.
    Qed.

    Lemma mem_embedVSW : forall vs x, W.VSet.In x (embedVSW g vs) <->
        exists u, x = inl (u, g u) /\ CF.VSet.In u vs.
    Proof.
      intros vs x; unfold embedVSW; rewrite SOv.mem_map.
      split; intros [u [H1 H2]]; exists u; auto.
    Qed.

    Lemma mem_embedVSW_inl : forall vs u w,
        W.VSet.In (inl (u, w)) (embedVSW g vs) <->
        w = g u /\ CF.VSet.In u vs.
    Proof.
      intros vs u w; rewrite mem_embedVSW; split.
      - intros [u' [E H]]; injection E as -> ->; auto.
      - intros [-> H]; exists u; auto.
    Qed.
  End Embedding.

  Lemma mem_embedFS : forall fs f, W.Feature.FSet.In f (embedFS fs) <->
      CF.Feature.FSet.In f fs.
  Proof.
    intros fs f; unfold embedFS.
    exact (SOf.mem_map_inj (fun f => f) fs f (fun a b H => H)).
  Qed.

  Lemma embedFS_inj : forall fs fs', embedFS fs = embedFS fs' -> fs = fs'.
  Proof.
    intros fs fs' E; apply CF.Feature.FSet.ext; intro f.
    rewrite <- !mem_embedFS, E; reflexivity.
  Qed.

  Lemma embedFS_empty : embedFS CF.Feature.FSet.empty = W.Feature.FSet.empty.
  Proof.
    apply W.Feature.FSet.ext; intro f; rewrite mem_embedFS; split; intro H;
      [destruct (CF.Feature.FSet.empty_spec H)
      | destruct (W.Feature.FSet.empty_spec H)].
  Qed.

  Lemma embedFS_subset : forall fs fs',
      W.Feature.FSet.Subset (embedFS fs) (embedFS fs') <->
      CF.Feature.FSet.Subset fs fs'.
  Proof.
    intros fs fs'; split; intros H f Hf;
      apply mem_embedFS; apply H; apply mem_embedFS; exact Hf.
  Qed.

  Section EmbedInst.
    Variable J : CF.Inst.
    Let g := CF.inst_gran J.

    Lemma embedW_real : W.inst_real (embedW J) =
        SOp.map (embedPkgW g) (CF.inst_real J).
    Proof. reflexivity. Qed.

    Lemma mem_embedReal : forall n v w,
        W.PackageSet.In (inl n, inl (v, w)) (W.inst_real (embedW J)) <->
        w = g v /\ CF.PackageSet.In (n, v) (CF.inst_real J).
    Proof.
      intros n v w; rewrite embedW_real, SOp.mem_map; split.
      - intros [[n' v'] [H E]]; cbn in E; injection E as -> -> ->; auto.
      - intros [-> H]; exists (n, v); auto.
    Qed.

    Lemma mem_embedSupport : forall n v w f,
        W.Feature.SupportRel.In ((inl n, inl (v, w)), f)
          (W.inst_support (embedW J)) <->
        w = g v /\ CF.Feature.SupportRel.In ((n, v), f) (CF.inst_support J).
    Proof.
      intros n v w f; cbn [embedW W.inst_support]; rewrite SOs.mem_map.
      split.
      - intros [[[n' v'] f'] [H E]]; cbn in E; injection E as -> -> -> ->.
        auto.
      - intros [-> H]; exists ((n, v), f); auto.
    Qed.

    Lemma mem_embedDepsF : forall p a vs fs,
        W.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
          (W.inst_depsF (embedW J)) <->
        exists n v m vs0 fs0, p = (inl n, inl (v, g v)) /\ a = inl m /\
          vs = embedVSW g vs0 /\ fs = embedFS fs0 /\
          CF.Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs0, fs0)))
            (CF.inst_depsF J).
    Proof.
      intros p a vs fs; cbn [embedW W.inst_depsF]; rewrite SOdF.mem_map.
      split.
      - intros [[[n v] [m [vs0 fs0]]] [H E]]; cbn in E.
        injection E as -> -> -> ->; exists n, v, m, vs0, fs0; auto.
      - intros (n & v & m & vs0 & fs0 & -> & -> & -> & -> & H).
        exists ((n, v), (m, (vs0, fs0))); auto.
    Qed.

    Lemma mem_embedDepsA : forall p f a vs fs,
        W.Feature.AdditionalDependencyRel.In ((p, f), (a, (vs, fs)))
          (W.inst_depsA (embedW J)) <->
        exists n v m vs0 fs0, p = (inl n, inl (v, g v)) /\ a = inl m /\
          vs = embedVSW g vs0 /\ fs = embedFS fs0 /\
          CF.Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs0, fs0)))
            (CF.inst_depsA J).
    Proof.
      intros p f a vs fs; cbn [embedW W.inst_depsA]; rewrite SOdA.mem_map.
      split.
      - intros [[[[n v] f'] [m [vs0 fs0]]] [H E]]; cbn in E.
        injection E as -> -> -> -> ->; exists n, v, m, vs0, fs0; auto.
      - intros (n & v & m & vs0 & fs0 & -> & -> & -> & -> & H).
        exists (((n, v), f), (m, (vs0, fs0))); auto.
    Qed.

    Lemma recName_embedW : forall n v,
        CF.PackageSet.In (n, v) (CF.inst_real J) ->
        recName (embedW J) n = true.
    Proof.
      intros n v H; unfold recName; apply W.PackageSet.exists_spec'.
      exists (inl n, inl (v, g v)); split;
        [apply mem_embedReal; auto | apply NEqb.eqb_refl].
    Qed.

    Lemma recGFP_embedW : forall n f v,
        CF.Feature.SupportRel.In ((n, v), f) (CF.inst_support J) ->
        recGFP (embedW J) n f (g v) v = true.
    Proof.
      intros n f v H; unfold recGFP; apply W.Feature.SupportRel.mem_spec.
      apply mem_embedSupport; auto.
    Qed.

    Lemma isParent_refl : forall n v w, isParent n v (inl n, inl (v, w)) = true.
    Proof.
      intros n v w; cbn; rewrite NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
    Qed.

    Lemma isOrigName_refl : forall m, isOrigName m (inl m) = true.
    Proof. intro m; cbn; apply NEqb.eqb_refl. Qed.

    Lemma recInt_embedW_F : forall n v m vs fs,
        CF.Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (CF.inst_depsF J) ->
        recInt (embedW J) n v m = true.
    Proof.
      intros n v m vs fs H; unfold recInt; apply orb_true_iff; left.
      apply W.Feature.ParameterisedDependencyRel.exists_spec'.
      exists ((inl n, inl (v, g v)), (inl m, (embedVSW g vs, embedFS fs))).
      split; [apply mem_embedDepsF; exists n, v, m, vs, fs; auto |].
      cbn beta iota; rewrite isParent_refl, isOrigName_refl; reflexivity.
    Qed.

    Lemma recInt_embedW_A : forall n v f m vs fs,
        CF.Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (CF.inst_depsA J) ->
        recInt (embedW J) n v m = true.
    Proof.
      intros n v f m vs fs H; unfold recInt; apply orb_true_iff; right.
      apply W.Feature.AdditionalDependencyRel.exists_spec'.
      exists (((inl n, inl (v, g v)), f), (inl m, (embedVSW g vs, embedFS fs))).
      split; [apply mem_embedDepsA; exists n, v, m, vs, fs; auto |].
      cbn beta iota; rewrite isParent_refl, isOrigName_refl; reflexivity.
    Qed.

    Lemma recIntF_embedW : forall n v m vs fs f,
        CF.Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
          (CF.inst_depsF J) -> CF.Feature.FSet.In f fs ->
        recIntF (embedW J) n v m f = true.
    Proof.
      intros n v m vs fs f H Hf; unfold recIntF.
      apply W.Feature.ParameterisedDependencyRel.exists_spec'.
      exists ((inl n, inl (v, g v)), (inl m, (embedVSW g vs, embedFS fs))).
      split; [apply mem_embedDepsF; exists n, v, m, vs, fs; auto |].
      cbn beta iota; rewrite isParent_refl, isOrigName_refl.
      apply W.Feature.FSet.mem_spec, mem_embedFS; exact Hf.
    Qed.

    Lemma recIntA_embedW : forall n v f m vs fs f',
        CF.Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
          (CF.inst_depsA J) -> CF.Feature.FSet.In f' fs ->
        recIntA (embedW J) n v f m f' = true.
    Proof.
      intros n v f m vs fs f' H Hf; unfold recIntA.
      apply W.Feature.AdditionalDependencyRel.exists_spec'.
      exists (((inl n, inl (v, g v)), f), (inl m, (embedVSW g vs, embedFS fs))).
      split; [apply mem_embedDepsA; exists n, v, m, vs, fs; auto |].
      cbn beta iota; rewrite isParent_refl, isOrigName_refl, FEqb.eqb_refl.
      apply W.Feature.FSet.mem_spec, mem_embedFS; exact Hf.
    Qed.

    (* Every package of the reduction's output is recognised by the
       embedding of its input. *)
    Lemma recognised_real : forall q,
        C.PackageSet.In q (reduceReal J) -> recognised (embedW J) q = true.
    Proof.
      intros q H; apply mem_reduceReal in H.
      destruct H as [n v H | n f v H | n v m vs fs u H Hu
        | n v m vs fs u f H Hu Hf | n v f m vs fs u H Hu
        | n v f m vs fs u f' H Hu Hf]; cbn [recognised].
      - apply CF.Feature.Reduction.mem_reduceReal_orig in H.
        exact (recName_embedW n v H).
      - apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H.
        exact (recGFP_embedW n f v (proj1 H)).
      - exact (recInt_embedW_F n v m vs fs H).
      - exact (recIntF_embedW n v m vs fs f H Hf).
      - exact (recInt_embedW_A n v f m vs fs H).
      - exact (recIntA_embedW n v f m vs fs f' H Hf).
    Qed.
  End EmbedInst.

  Lemma mem_featsW : forall J n w v S' f,
      W.Feature.FSet.In f (featsW J n w v S') <->
      C.PackageSet.In (Name.GranularFeaturePackage n f w, v) S' /\
      recGFP J n f w v = true.
  Proof.
    intros J n w v S' f; unfold featsW; rewrite SOcf.mem_filterMap; split.
    - intros [[[n' w' | n' f' w' | n' v' m | n' v' m f' | n' v' f' m f'']
                 u] [Hq E]]; cbn beta iota in E; try discriminate E.
      destruct (C.Package.eq_dec _ _) as [Eq | _]; [| discriminate E].
      injection Eq as -> -> ->.
      destruct (recGFP J n f' w v) eqn:Hr; [| discriminate E].
      injection E as <-; auto.
    - intros [Hq Hr]; exists (Name.GranularFeaturePackage n f w, v).
      split; [exact Hq | cbn beta iota].
      rewrite dec_refl, Hr; reflexivity.
  Qed.

  Lemma mem_decSet : forall J S' p fs,
      W.Feature.FeaturedSet.In (p, fs) (decSet J S') <->
      exists q, C.PackageSet.In q S' /\ kept J q = true /\
        p = fromCore J q /\ fs = featsDec J q S'.
  Proof.
    intros J S' p fs; unfold decSet; rewrite SOcF.mem_filterMap_if; split.
    - intros [q [Hq [Hk E]]]; injection E as -> ->; exists q; auto.
    - intros (q & Hq & Hk & -> & ->); exists q; auto.
  Qed.

  Lemma mem_chosenInt : forall S' n v m p a vs e,
      W.ParentRel.In e (chosenInt S' n v m p a vs) <->
      exists u w, e = ((a, inl (u, w)), p) /\ W.VSet.In (inl (u, w)) vs /\
        C.PackageSet.In (Name.Intermediate n v m, u) S'.
  Proof.
    intros S' n v m p a vs e; unfold chosenInt; rewrite SOxp.mem_filterMap.
    split.
    - intros [[[u w] | u] [Hx E]]; cbn beta iota in E; [| discriminate E].
      destruct (C.PackageSet.mem _ S') eqn:Hm; [| discriminate E].
      injection E as <-; exists u, w; split; [reflexivity |].
      split; [exact Hx | apply C.PackageSet.mem_spec; exact Hm].
    - intros (u & w & -> & Hx & Hm); exists (inl (u, w)).
      split; [exact Hx | cbn beta iota].
      rewrite (proj2 (C.PackageSet.mem_spec _ _) Hm); reflexivity.
  Qed.

  Definition OrigDep (p : W.Package.t) (a : NW.t) : bool :=
    match p, a with (inl _, inl _), inl _ => true | _, _ => false end.

  Lemma mem_decPi : forall J S' e,
      W.ParentRel.In e (decPi J S') <->
      (exists n v w m vs fs,
         W.Feature.ParameterisedDependencyRel.In
           ((inl n, inl (v, w)), (inl m, (vs, fs))) (W.inst_depsF J) /\
         C.PackageSet.In (Name.GranularOrig n w, v) S' /\
         W.ParentRel.In e (chosenInt S' n v m (inl n, inl (v, w)) (inl m) vs))
      \/
      (exists p a vs fs,
         W.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
           (W.inst_depsF J) /\
         OrigDep p a = false /\ inDec J S' p = true /\
         W.ParentRel.In e (chosenAny J S' p a vs))
      \/
      (exists n v w f m vs fs,
         W.Feature.AdditionalDependencyRel.In
           (((inl n, inl (v, w)), f), (inl m, (vs, fs))) (W.inst_depsA J) /\
         C.PackageSet.In (Name.GranularFeaturePackage n f w, v) S' /\
         W.ParentRel.In e (chosenInt S' n v m (inl n, inl (v, w)) (inl m) vs))
      \/
      (exists p f a vs fs,
         W.Feature.AdditionalDependencyRel.In ((p, f), (a, (vs, fs)))
           (W.inst_depsA J) /\
         OrigDep p a = false /\ hasFeat J S' p f = true /\
         W.ParentRel.In e (chosenAny J S' p a vs)).
  Proof.
    intros J S' e; unfold decPi.
    rewrite W.ParentRel.union_spec, SOpF.mem_unionMap, SOpA.mem_unionMap.
    split.
    - intros [[[p [a [vs fs]]] [Hd He]] | [[[p f] [a [vs fs]]] [Hd He]]].
      + destruct p as [[n | h] [[v w] | u]], a as [m | h'];
          cbn beta iota in He; apply SOpF.in_if_empty in He;
          destruct He as [Hb He].
        1: left; apply C.PackageSet.mem_spec in Hb;
             exists n, v, w, m, vs, fs; auto.
        all: right; left; do 4 eexists;
          split; [exact Hd | split; [reflexivity | split; eassumption]].
      + destruct p as [[n | h] [[v w] | u]], a as [m | h'];
          cbn beta iota in He; apply SOpA.in_if_empty in He;
          destruct He as [Hb He].
        1: right; right; left; apply C.PackageSet.mem_spec in Hb;
             exists n, v, w, f, m, vs, fs; auto.
        all: right; right; right; do 5 eexists;
          split; [exact Hd | split; [reflexivity | split; eassumption]].
    - intros [(n & v & w & m & vs & fs & Hd & Hs & He)
             | [(p & a & vs & fs & Hd & Ho & Hp & He)
             | [(n & v & w & f & m & vs & fs & Hd & Hs & He)
             | (p & f & a & vs & fs & Hd & Ho & Hp & He)]]].
      + left; exists ((inl n, inl (v, w)), (inl m, (vs, fs))).
        split; [exact Hd | cbn beta iota].
        apply SOpF.in_if_empty; split;
          [apply C.PackageSet.mem_spec; exact Hs | exact He].
      + left; exists (p, (a, (vs, fs))); split; [exact Hd |].
        destruct p as [[n | h] [[v w] | u]], a as [m | h'];
          cbn in Ho; try discriminate Ho; cbn beta iota;
          apply SOpF.in_if_empty; split; assumption.
      + right; exists (((inl n, inl (v, w)), f), (inl m, (vs, fs))).
        split; [exact Hd | cbn beta iota].
        apply SOpA.in_if_empty; split;
          [apply C.PackageSet.mem_spec; exact Hs | exact He].
      + right; exists ((p, f), (a, (vs, fs))); split; [exact Hd |].
        destruct p as [[n | h] [[v w] | u]], a as [m | h'];
          cbn in Ho; try discriminate Ho; cbn beta iota;
          apply SOpA.in_if_empty; split; assumption.
  Qed.
  Inductive EncW (J : W.Inst) (S : W.Feature.FeaturedSet.t)
      (pi : W.ParentRel.t) : C.Package.t -> Prop :=
  | EncPkg : forall p fs q, W.Feature.FeaturedSet.In (p, fs) S ->
      toCore p = Some q -> EncW J S pi q
  | EncFeat : forall n v w fs f,
      W.Feature.FeaturedSet.In ((inl n, inl (v, w)), fs) S ->
      W.Feature.FSet.In f fs ->
      EncW J S pi (Name.GranularFeaturePackage n f w, v)
  | EncFInt : forall n v w m vs fs u w',
      W.Feature.ParameterisedDependencyRel.In
        ((inl n, inl (v, w)), (inl m, (vs, fs))) (W.inst_depsF J) ->
      W.VSet.In (inl (u, w')) vs ->
      W.Reduction.activeb S pi (inl n, inl (v, w)) fs (inl m)
        (inl (u, w')) = true ->
      EncW J S pi (Name.Intermediate n v m, u)
  | EncFIntF : forall n v w m vs fs u w' f,
      W.Feature.ParameterisedDependencyRel.In
        ((inl n, inl (v, w)), (inl m, (vs, fs))) (W.inst_depsF J) ->
      W.VSet.In (inl (u, w')) vs ->
      W.Reduction.activeb S pi (inl n, inl (v, w)) fs (inl m)
        (inl (u, w')) = true ->
      W.Feature.FSet.In f fs ->
      EncW J S pi (Name.IntermediateF n v m f, u)
  | EncAInt : forall n v w f m vs fs u w',
      W.Feature.AdditionalDependencyRel.In
        (((inl n, inl (v, w)), f), (inl m, (vs, fs))) (W.inst_depsA J) ->
      W.VSet.In (inl (u, w')) vs ->
      W.Reduction.activeb S pi (inl n, inl (v, w)) fs (inl m)
        (inl (u, w')) = true ->
      EncW J S pi (Name.Intermediate n v m, u)
  | EncAIntA : forall n v w f m vs fs u w' f',
      W.Feature.AdditionalDependencyRel.In
        (((inl n, inl (v, w)), f), (inl m, (vs, fs))) (W.inst_depsA J) ->
      W.VSet.In (inl (u, w')) vs ->
      W.Reduction.activeb S pi (inl n, inl (v, w)) fs (inl m)
        (inl (u, w')) = true ->
      W.Feature.FSet.In f' fs ->
      EncW J S pi (Name.IntermediateA n v f m f', u).

  Lemma mem_encodeW : forall J x q,
      C.PackageSet.In q (encodeW J x) <-> EncW J (fst x) (snd x) q.
  Proof.
    intros J x q; unfold encodeW; cbv zeta.
    rewrite !C.PackageSet.union_spec, SOwc.mem_filterMap, SOwc.mem_unionMap,
      SOdc.mem_unionMap, SOac.mem_unionMap.
    split.
    - intros [[[p fs] [H E]] | [[[p fs] [H Hq]] |
              [[[p [a [vs fs]]] [H Hq]] | [[[p f] [a [vs fs]]] [H Hq]]]]].
      + exact (EncPkg _ _ _ p fs q H E).
      + destruct p as [[n | h] [[v w] | u]]; cbn beta iota in Hq;
          try destruct (SOfc.empty_in _ Hq).
        apply SOfc.mem_map in Hq; destruct Hq as [f [Hf ->]].
        exact (EncFeat _ _ _ n v w fs f H Hf).
      + destruct p as [[n | h] [[v w] | u]], a as [m | h'];
          cbn beta iota in Hq; try destruct (SOfc.empty_in _ Hq).
        unfold activeInts in Hq; apply SOxc.mem_unionMap in Hq.
        destruct Hq as [[[u w'] | u] [Hx Hq]]; cbn beta iota in Hq;
          [| destruct (SOfc.empty_in _ Hq)].
        destruct (W.Reduction.activeb _ _ _ _ _ _) eqn:Ha;
          [| destruct (SOfc.empty_in _ Hq)].
        apply C.PackageSet.add_spec in Hq; destruct Hq as [-> | Hq].
        * exact (EncFInt _ _ _ n v w m vs fs u w' H Hx Ha).
        * apply SOfc.mem_map in Hq; destruct Hq as [f [Hf ->]].
          exact (EncFIntF _ _ _ n v w m vs fs u w' f H Hx Ha Hf).
      + destruct p as [[n | h] [[v w] | u]], a as [m | h'];
          cbn beta iota in Hq; try destruct (SOfc.empty_in _ Hq).
        unfold activeInts in Hq; apply SOxc.mem_unionMap in Hq.
        destruct Hq as [[[u w'] | u] [Hx Hq]]; cbn beta iota in Hq;
          [| destruct (SOfc.empty_in _ Hq)].
        destruct (W.Reduction.activeb _ _ _ _ _ _) eqn:Ha;
          [| destruct (SOfc.empty_in _ Hq)].
        apply C.PackageSet.add_spec in Hq; destruct Hq as [-> | Hq].
        * exact (EncAInt _ _ _ n v w f m vs fs u w' H Hx Ha).
        * apply SOfc.mem_map in Hq; destruct Hq as [f' [Hf ->]].
          exact (EncAIntA _ _ _ n v w f m vs fs u w' f' H Hx Ha Hf).
    - intros [p fs q' H E | n v w fs f H Hf | n v w m vs fs u w' H Hx Ha
             | n v w m vs fs u w' f H Hx Ha Hf | n v w f m vs fs u w' H Hx Ha
             | n v w f m vs fs u w' f' H Hx Ha Hf].
      + left; exists (p, fs); split; [exact H | exact E].
      + right; left; exists ((inl n, inl (v, w)), fs); split; [exact H |].
        cbn beta iota; apply SOfc.mem_map; exists f; auto.
      + right; right; left; exists ((inl n, inl (v, w)), (inl m, (vs, fs))).
        split; [exact H | cbn beta iota; unfold activeInts].
        apply SOxc.mem_unionMap; exists (inl (u, w')); split; [exact Hx |].
        cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; left.
        reflexivity.
      + right; right; left; exists ((inl n, inl (v, w)), (inl m, (vs, fs))).
        split; [exact H | cbn beta iota; unfold activeInts].
        apply SOxc.mem_unionMap; exists (inl (u, w')); split; [exact Hx |].
        cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; right.
        apply SOfc.mem_map; exists f; auto.
      + right; right; right.
        exists (((inl n, inl (v, w)), f), (inl m, (vs, fs))).
        split; [exact H | cbn beta iota; unfold activeInts].
        apply SOxc.mem_unionMap; exists (inl (u, w')); split; [exact Hx |].
        cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; left.
        reflexivity.
      + right; right; right.
        exists (((inl n, inl (v, w)), f), (inl m, (vs, fs))).
        split; [exact H | cbn beta iota; unfold activeInts].
        apply SOxc.mem_unionMap; exists (inl (u, w')); split; [exact Hx |].
        cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; right.
        apply SOfc.mem_map; exists f'; auto.
  Qed.

  Lemma mem_embedS : forall g x p' fs',
      W.Feature.FeaturedSet.In (p', fs') (fst (embedRes g x)) <->
      exists p fs, p' = embedPkgW g p /\ fs' = embedFS fs /\
        CF.Feature.FeaturedSet.In (p, fs) (fst x).
  Proof.
    intros g x p' fs'; unfold embedRes; cbn [fst]; rewrite SOr.mem_map.
    split.
    - intros [[p fs] [H E]]; cbn beta iota in E; injection E as -> ->.
      exists p, fs; auto.
    - intros (p & fs & -> & -> & H); exists (p, fs); auto.
  Qed.

  Lemma mem_embedPi : forall g x q' p',
      W.ParentRel.In (q', p') (snd (embedRes g x)) <->
      exists q p, q' = embedPkgW g q /\ p' = embedPkgW g p /\
        CF.ParentRel.In (q, p) (snd x).
  Proof.
    intros g x q' p'; unfold embedRes; cbn [snd]; rewrite SOpi.mem_map.
    split.
    - intros [[q p] [H E]]; cbn beta iota in E; injection E as -> ->.
      exists q, p; auto.
    - intros (q & p & -> & -> & H); exists (q, p); auto.
  Qed.

  Lemma activeb_embed : forall g x n v fs m u,
      W.Reduction.activeb (fst (embedRes g x)) (snd (embedRes g x))
        (inl n, inl (v, g v)) (embedFS fs) (inl m) (inl (u, g u)) =
      CF.Reduction.activeb (fst x) (snd x) (n, v) fs m u.
  Proof.
    intros g x n v fs m u; apply Bool.eq_iff_eq_true.
    rewrite W.Reduction.activeb_iff, CF.Reduction.activeb_iff.
    split.
    - intros ([fs_p Hp] & [fs' [Hs Ht]] & Hpi).
      apply mem_embedS in Hp; destruct Hp as (p0 & fs0 & E & _ & Hp).
      apply (embedPkgW_inj g (n, v)) in E; subst p0.
      apply mem_embedS in Ht; destruct Ht as (q0 & fs1 & E & -> & Ht).
      apply (embedPkgW_inj g (m, u)) in E; subst q0.
      apply mem_embedPi in Hpi; destruct Hpi as (q1 & p1 & E1 & E2 & Hpi).
      apply (embedPkgW_inj g (m, u)) in E1.
      apply (embedPkgW_inj g (n, v)) in E2; subst q1 p1.
      split; [exists fs0; exact Hp |].
      split; [exists fs1; split; [apply embedFS_subset; exact Hs | exact Ht]
             | exact Hpi].
    - intros ([fs_p Hp] & [fs' [Hs Ht]] & Hpi).
      split; [exists (embedFS fs_p); apply mem_embedS;
              exists (n, v), fs_p; auto |].
      split.
      + exists (embedFS fs'); split; [apply embedFS_subset; exact Hs |].
        apply mem_embedS; exists (m, u), fs'; auto.
      + apply mem_embedPi; exists (m, u), (n, v); auto.
  Qed.

  (* The codec on the embedding of any instance is the reduction's: encode
     always, decode on sets of the reduction's real packages. *)
  Theorem encodeW_embedW : forall J x,
      encodeW (embedW J) (embedRes (CF.inst_gran J) x) =
      CF.Reduction.coreResolution J (fst x) (snd x).
  Proof.
    intros J x; apply C.PackageSet.ext; intro q.
    rewrite mem_encodeW, mem_coreResolution.
    split.
    - intros [p fs q' H E | n v w fs f H Hf | n v w m vs fs u w' H Hx Ha
             | n v w m vs fs u w' f H Hx Ha Hf | n v w f m vs fs u w' H Hx Ha
             | n v w f m vs fs u w' f' H Hx Ha Hf].
      + apply mem_embedS in H; destruct H as ([n v] & fs0 & -> & -> & H).
        cbn in E; injection E as <-.
        exact (CoreOrig _ _ _ n v fs0 H).
      + apply mem_embedS in H; destruct H as ([n0 v0] & fs0 & E & -> & H).
        cbn in E; injection E as -> -> ->.
        apply mem_embedFS in Hf.
        exact (CoreFeaturePackage _ _ _ n0 v0 fs0 f H Hf).
      + apply mem_embedDepsF in H.
        destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
        injection E1 as -> -> ->; injection E2 as ->.
        apply mem_embedVSW_inl in Hx; destruct Hx as [-> Hu].
        rewrite activeb_embed in Ha.
        exact (CoreFIntermediate _ _ _ n0 v0 m0 vs0 fs0 u Hd Hu Ha).
      + apply mem_embedDepsF in H.
        destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
        injection E1 as -> -> ->; injection E2 as ->.
        apply mem_embedVSW_inl in Hx; destruct Hx as [-> Hu].
        rewrite activeb_embed in Ha; apply mem_embedFS in Hf.
        exact (CoreFIntermediateF _ _ _ n0 v0 m0 vs0 fs0 f u Hd Hf Hu Ha).
      + apply mem_embedDepsA in H.
        destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
        injection E1 as -> -> ->; injection E2 as ->.
        apply mem_embedVSW_inl in Hx; destruct Hx as [-> Hu].
        rewrite activeb_embed in Ha.
        exact (CoreAIntermediate _ _ _ n0 v0 f m0 vs0 fs0 u Hd Hu Ha).
      + apply mem_embedDepsA in H.
        destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
        injection E1 as -> -> ->; injection E2 as ->.
        apply mem_embedVSW_inl in Hx; destruct Hx as [-> Hu].
        rewrite activeb_embed in Ha; apply mem_embedFS in Hf.
        exact (CoreAIntermediateA _ _ _ n0 v0 f m0 vs0 fs0 f' u Hd Hf Hu Ha).
    - intros [n v fs H | n v fs f H Hf | n v m vs fs u H Hu Ha
             | n v f m vs fs u H Hu Ha | n v m vs fs f u H Hf Hu Ha
             | n v f m vs fs f' u H Hf Hu Ha].
      + apply (EncPkg _ _ _ (embedPkgW (CF.inst_gran J) (n, v)) (embedFS fs));
          [apply mem_embedS; exists (n, v), fs; auto | reflexivity].
      + apply (EncFeat _ _ _ n v (CF.inst_gran J v) (embedFS fs) f);
          [apply mem_embedS; exists (n, v), fs; auto
          | apply mem_embedFS; exact Hf].
      + apply (EncFInt _ _ _ n v (CF.inst_gran J v) m
                 (embedVSW (CF.inst_gran J) vs) (embedFS fs) u
                 (CF.inst_gran J u)).
        * apply mem_embedDepsF; exists n, v, m, vs, fs; auto.
        * apply mem_embedVSW_inl; auto.
        * rewrite activeb_embed; exact Ha.
      + apply (EncAInt _ _ _ n v (CF.inst_gran J v) f m
                 (embedVSW (CF.inst_gran J) vs) (embedFS fs) u
                 (CF.inst_gran J u)).
        * apply mem_embedDepsA; exists n, v, m, vs, fs; auto.
        * apply mem_embedVSW_inl; auto.
        * rewrite activeb_embed; exact Ha.
      + apply (EncFIntF _ _ _ n v (CF.inst_gran J v) m
                 (embedVSW (CF.inst_gran J) vs) (embedFS fs) u
                 (CF.inst_gran J u) f).
        * apply mem_embedDepsF; exists n, v, m, vs, fs; auto.
        * apply mem_embedVSW_inl; auto.
        * rewrite activeb_embed; exact Ha.
        * apply mem_embedFS; exact Hf.
      + apply (EncAIntA _ _ _ n v (CF.inst_gran J v) f m
                 (embedVSW (CF.inst_gran J) vs) (embedFS fs) u
                 (CF.inst_gran J u) f').
        * apply mem_embedDepsA; exists n, v, m, vs, fs; auto.
        * apply mem_embedVSW_inl; auto.
        * rewrite activeb_embed; exact Ha.
        * apply mem_embedFS; exact Hf.
  Qed.

  Lemma featsW_embedW : forall J n v S',
      C.PackageSet.Subset S' (reduceReal J) ->
      featsW (embedW J) n (CF.inst_gran J v) v S' =
      embedFS (featsOf (CF.inst_gran J) n v S').
  Proof.
    intros J n v S' Hsub; apply W.Feature.FSet.ext; intro f.
    rewrite mem_featsW, mem_embedFS, featsOf_spec; split; [tauto |].
    intro H; split; [exact H |].
    exact (recognised_real J _ (Hsub _ H)).
  Qed.

  Theorem decodeW_embedW : forall J S',
      C.PackageSet.Subset S' (reduceReal J) ->
      decodeW (embedW J) S' =
      embedRes (CF.inst_gran J) (CF.AsReduction.decode J S').
  Proof.
    intros J S' Hsub; unfold decodeW, embedRes, CF.AsReduction.decode.
    cbn [fst snd]; f_equal.
    - apply W.Feature.FeaturedSet.ext; intros [p fs].
      rewrite mem_decSet, SOr.mem_map; split.
      + intros (q & Hq & Hk & -> & ->).
        pose proof (recognised_real J q (Hsub _ Hq)) as Hr.
        pose proof (Hsub _ Hq) as Hm; apply mem_reduceReal in Hm.
        destruct Hm as [n v _ | n f v _ | n v m vs fs u _ _
          | n v m vs fs u f _ _ _ | n v f m vs fs u _ _
          | n v f m vs fs u f' _ _ _];
          try (unfold kept in Hk; rewrite Hr in Hk; cbn in Hk;
               discriminate Hk).
        exists ((n, v), featsOf (CF.inst_gran J) n v S'); split;
          [apply mem_concurrentFeatureResolution; auto |].
        cbn [recognised] in Hr; cbn [fromCore featsDec]; rewrite Hr.
        rewrite featsW_embedW by exact Hsub; reflexivity.
      + intros [[[n v] fs0] [Hy E]].
        apply mem_concurrentFeatureResolution in Hy.
        destruct Hy as [Hq ->]; cbn beta iota in E; injection E as -> ->.
        exists (Name.GranularOrig n (CF.inst_gran J v), v).
        pose proof (recognised_real J _ (Hsub _ Hq)) as Hr.
        cbn [recognised] in Hr.
        split; [exact Hq |]; split; [reflexivity |].
        cbn [fromCore featsDec]; rewrite Hr, featsW_embedW by exact Hsub.
        split; reflexivity.
    - apply W.ParentRel.ext; intros [[a x] p].
      rewrite mem_decPi, SOpi.mem_map; split.
      + intros [(n & v & w & m & vs & fs & Hd & Hs & He)
               | [(p' & a' & vs & fs & Hd & Ho & _ & _)
               | [(n & v & w & f & m & vs & fs & Hd & Hs & He)
               | (p' & f & a' & vs & fs & Hd & Ho & _ & _)]]].
        * apply mem_embedDepsF in Hd.
          destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
          injection E1 as -> -> ->; injection E2 as ->.
          apply mem_chosenInt in He; destruct He as (u & w' & E & Hx & Hi).
          apply mem_embedVSW_inl in Hx; destruct Hx as [-> Hu].
          injection E as -> -> ->.
          exists ((m0, u), (n0, v0)); split; [| reflexivity].
          apply mem_parents; split; [exact Hi |].
          left; exists vs0, fs0; auto.
        * apply mem_embedDepsF in Hd.
          destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & -> & -> & _ & _ & _).
          discriminate Ho.
        * apply mem_embedDepsA in Hd.
          destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
          injection E1 as -> -> ->; injection E2 as ->.
          apply mem_chosenInt in He; destruct He as (u & w' & E & Hx & Hi).
          apply mem_embedVSW_inl in Hx; destruct Hx as [-> Hu].
          injection E as -> -> ->.
          exists ((m0, u), (n0, v0)); split; [| reflexivity].
          apply mem_parents; split; [exact Hi |].
          right; exists f, vs0, fs0; auto.
        * apply mem_embedDepsA in Hd.
          destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & -> & -> & _ & _ & _).
          discriminate Ho.
      + intros [[[m u] [n v]] [Hy E]]; cbn in E; injection E as -> -> ->.
        apply mem_parents in Hy.
        destruct Hy as [Hi [(vs & fs & Hd & Hu & Hs)
                           | (f & vs & fs & Ha & Hu & Hs)]].
        * left; exists n, v, (CF.inst_gran J v), m,
            (embedVSW (CF.inst_gran J) vs), (embedFS fs).
          split; [apply mem_embedDepsF; exists n, v, m, vs, fs; auto |].
          split; [exact Hs |].
          apply mem_chosenInt; exists u, (CF.inst_gran J u).
          split; [reflexivity |].
          split; [apply mem_embedVSW_inl; auto | exact Hi].
        * right; right; left; exists n, v, (CF.inst_gran J v), f, m,
            (embedVSW (CF.inst_gran J) vs), (embedFS fs).
          split; [apply mem_embedDepsA; exists n, v, m, vs, fs; auto |].
          split; [exact Hs |].
          apply mem_chosenInt; exists u, (CF.inst_gran J u).
          split; [reflexivity |].
          split; [apply mem_embedVSW_inl; auto | exact Hi].
  Qed.

  Lemma decode_normalForm : forall I S',
      CF.AsReduction.decode (CF.AsLift.normalForm I) S' =
      CF.AsReduction.decode I S'.
  Proof.
    intros I S'; unfold CF.AsReduction.decode; f_equal; try reflexivity.
    apply CF.ParentRel.ext; intros [[m u] [n v]]; rewrite !mem_parents.
    unfold CF.AsLift.normalForm, Lifting.normalForm.
    cbn [CF.inst_depsF CF.inst_depsA CF.inst_gran].
    split; intros [Hi [(vs & fs & Hd & Hu & Hs)
                      | (f & vs & fs & Ha & Hu & Hs)]];
      (split; [exact Hi |]).
    - apply Lifting.mem_mergeDepsF in Hd; destruct Hd as [[fs0 Hd] _].
      left; exists vs, fs0; auto.
    - apply Lifting.mem_mergeDepsA in Ha; destruct Ha as [[fs0 Ha] _].
      right; exists f, vs, fs0; auto.
    - left; exists vs, (Lifting.mergedFsF (CF.inst_depsF I) (n, v) m vs).
      split; [exact (Lifting.mergeDepsF_of _ _ _ _ _ Hd) | auto].
    - right; exists f, vs,
        (Lifting.mergedFsA (CF.inst_depsA I) ((n, v), f) m vs).
      split; [exact (Lifting.mergeDepsA_of _ _ _ _ _ Ha) | auto].
  Qed.

  (* On a reduction output: decode at the embedded normal form is the
     reduction's decode at I, embedded. *)
  Theorem codec_decode : forall I S',
      C.PackageSet.Subset S' (C.inst_real (CF.AsReduction.reduce I)) ->
      decodeW (embedW (CF.AsLift.normalForm I)) S' =
      embedRes (CF.inst_gran I) (CF.AsReduction.decode I S').
  Proof.
    intros I S' Hsub; rewrite decodeW_embedW.
    - rewrite decode_normalForm; reflexivity.
    - intros q Hq; unfold CF.AsLift.normalForm.
      rewrite (proj1 (Lifting.concurrent_feature_reduce_lift_reduce I)).
      exact (Hsub q Hq).
  Qed.

  (* Encode at the embedded normal form is the reduction's encode at the
     normal form.  It is not always the reduction's encode at I: see
     EncodeAtI below. *)
  Theorem codec_encode : forall I x,
      encodeW (embedW (CF.AsLift.normalForm I))
        (embedRes (CF.inst_gran I) x) =
      CF.AsReduction.encode (CF.AsLift.normalForm I) x.
  Proof. intros I x; exact (encodeW_embedW (CF.AsLift.normalForm I) x). Qed.

  Theorem res_embed : forall J x, CF.AsReduction.IsResolution J x ->
      W.AsReduction.IsResolution (embedW J) (embedRes (CF.inst_gran J) x).
  Proof.
    intros J x [Hsub Hroot [Hcf Hca] Hfun Hgran Hunif Hsupp Hps].
    constructor.
    - intros p fs Hp; apply mem_embedS in Hp.
      destruct Hp as ([n v] & fs0 & -> & -> & Hp).
      apply mem_embedReal; split; [reflexivity | exact (Hsub _ _ Hp)].
    - apply mem_embedS; exists (CF.inst_root J), CF.Feature.FSet.empty.
      split; [reflexivity |].
      split; [symmetry; exact embedFS_empty | exact Hroot].
    - split.
      + intros p' fs_p Hp a vs fs Hd; apply mem_embedS in Hp.
        destruct Hp as (p & fs0 & -> & -> & Hp).
        apply mem_embedDepsF in Hd.
        destruct Hd as (n & v & m & vs0 & fs1 & E & -> & -> & -> & Hd).
        apply (embedPkgW_inj _ p (n, v)) in E; subst p.
        destruct (Hcf _ _ Hp _ _ _ Hd) as (u & Hu & (fs' & Hs & HS) & Hpi).
        exists (inl (u, CF.inst_gran J u)).
        split; [apply mem_embedVSW_inl; auto |].
        split; [exists (embedFS fs'); split;
                [apply embedFS_subset; exact Hs
                | apply mem_embedS; exists (m, u), fs'; auto] |].
        apply mem_embedPi; exists (m, u), (n, v); auto.
      + intros p' fs_p Hp f Hf a vs fs Hd; apply mem_embedS in Hp.
        destruct Hp as (p & fs0 & -> & -> & Hp); apply mem_embedFS in Hf.
        apply mem_embedDepsA in Hd.
        destruct Hd as (n & v & m & vs0 & fs1 & E & -> & -> & -> & Hd).
        apply (embedPkgW_inj _ p (n, v)) in E; subst p.
        destruct (Hca _ _ Hp _ Hf _ _ _ Hd)
          as (u & Hu & (fs' & Hs & HS) & Hpi).
        exists (inl (u, CF.inst_gran J u)).
        split; [apply mem_embedVSW_inl; auto |].
        split; [exists (embedFS fs'); split;
                [apply embedFS_subset; exact Hs
                | apply mem_embedS; exists (m, u), fs'; auto] |].
        apply mem_embedPi; exists (m, u), (n, v); auto.
    - intros a x1 x2 p' H1 H2.
      apply mem_embedPi in H1; destruct H1 as ([m1 u1] & p1 & E1 & -> & H1).
      apply mem_embedPi in H2; destruct H2 as ([m2 u2] & p2 & E2 & E3 & H2).
      apply embedPkgW_inj in E3; subst p2.
      cbn in E1, E2; injection E1 as -> ->; injection E2 as -> ->.
      rewrite (Hfun _ _ _ _ H1 H2); reflexivity.
    - intros a x1 x2 fs1 fs2 H1 H2 Hne.
      apply mem_embedS in H1; destruct H1 as ([n1 v1] & f1 & E1 & -> & H1).
      apply mem_embedS in H2; destruct H2 as ([n2 v2] & f2 & E2 & -> & H2).
      cbn in E1, E2; injection E1 as -> ->; injection E2 as -> ->.
      cbn; intro E; injection E as E.
      apply (Hgran _ _ _ _ _ H1 H2); [| exact E].
      intros ->; apply Hne; reflexivity.
    - intros a x0 fs1 fs2 H1 H2.
      apply mem_embedS in H1; destruct H1 as (p1 & f1 & E1 & -> & H1).
      apply mem_embedS in H2; destruct H2 as (p2 & f2 & E2 & -> & H2).
      rewrite E1 in E2; apply embedPkgW_inj in E2; subst p2.
      destruct p1 as [n v]; rewrite (Hunif _ _ _ _ H1 H2); reflexivity.
    - intros p' fs f Hp Hf; apply mem_embedS in Hp.
      destruct Hp as ([n v] & fs0 & -> & -> & Hp); apply mem_embedFS in Hf.
      apply mem_embedSupport; split; [reflexivity | exact (Hsupp _ _ _ Hp Hf)].
    - intros q' p' H; apply mem_embedPi in H.
      destruct H as (q & p & -> & -> & H).
      destruct (Hps _ _ H) as [[fq Hq] [fp Hp]].
      split; [exists (embedFS fq) | exists (embedFS fp)];
        apply mem_embedS; eauto.
  Qed.

  Lemma res_embed_rev : forall J x,
      W.AsReduction.IsResolution (embedW J) (embedRes (CF.inst_gran J) x) ->
      CF.AsReduction.IsResolution J x.
  Proof.
    intros J x [Hsub Hroot [Hcf Hca] Hfun Hgran Hunif Hsupp Hps].
    assert (HS : forall n v fs,
               CF.Feature.FeaturedSet.In ((n, v), fs) (fst x) ->
               W.Feature.FeaturedSet.In
                 ((inl n, inl (v, CF.inst_gran J v)), embedFS fs)
                 (fst (embedRes (CF.inst_gran J) x)))
      by (intros n v fs H; apply mem_embedS; exists (n, v), fs; auto).
    assert (HP : forall m u n v, CF.ParentRel.In ((m, u), (n, v)) (snd x) ->
               W.ParentRel.In
                 ((inl m, inl (u, CF.inst_gran J u)),
                  (inl n, inl (v, CF.inst_gran J v)))
                 (snd (embedRes (CF.inst_gran J) x)))
      by (intros m u n v H; apply mem_embedPi; exists (m, u), (n, v); auto).
    constructor.
    - intros [n v] fs H; apply HS, Hsub, mem_embedReal in H; exact (proj2 H).
    - apply mem_embedS in Hroot; destruct Hroot as (p & fs & E1 & E2 & H).
      apply (embedPkgW_inj _ (CF.inst_root J) p) in E1; subst p.
      rewrite <- embedFS_empty in E2; apply embedFS_inj in E2; subst fs.
      exact H.
    - split.
      + intros [n v] fs_p Hp m vs fs Hd.
        assert (Hd' : W.Feature.ParameterisedDependencyRel.In
                  ((inl n, inl (v, CF.inst_gran J v)),
                   (inl m, (embedVSW (CF.inst_gran J) vs, embedFS fs)))
                  (W.inst_depsF (embedW J)))
          by (apply mem_embedDepsF; exists n, v, m, vs, fs; auto).
        destruct (Hcf _ _ (HS _ _ _ Hp) _ _ _ Hd')
          as (x' & Hx & (fs' & Hs & HS') & Hpi).
        apply mem_embedVSW in Hx; destruct Hx as (u & -> & Hu).
        apply mem_embedS in HS'; destruct HS' as (q & fs'' & E & -> & HS').
        apply (embedPkgW_inj _ (m, u) q) in E; subst q.
        apply mem_embedPi in Hpi; destruct Hpi as (q1 & p1 & E1 & E2 & Hpi).
        apply (embedPkgW_inj _ (m, u) q1) in E1.
        apply (embedPkgW_inj _ (n, v) p1) in E2; subst q1 p1.
        exists u; split; [exact Hu |].
        split; [exists fs''; split; [apply embedFS_subset; exact Hs | exact HS']
               | exact Hpi].
      + intros [n v] fs_p Hp f Hf m vs fs Hd.
        assert (Hd' : W.Feature.AdditionalDependencyRel.In
                  (((inl n, inl (v, CF.inst_gran J v)), f),
                   (inl m, (embedVSW (CF.inst_gran J) vs, embedFS fs)))
                  (W.inst_depsA (embedW J)))
          by (apply mem_embedDepsA; exists n, v, m, vs, fs; auto).
        destruct (Hca _ _ (HS _ _ _ Hp) f (proj2 (mem_embedFS _ _) Hf)
                    _ _ _ Hd')
          as (x' & Hx & (fs' & Hs & HS') & Hpi).
        apply mem_embedVSW in Hx; destruct Hx as (u & -> & Hu).
        apply mem_embedS in HS'; destruct HS' as (q & fs'' & E & -> & HS').
        apply (embedPkgW_inj _ (m, u) q) in E; subst q.
        apply mem_embedPi in Hpi; destruct Hpi as (q1 & p1 & E1 & E2 & Hpi).
        apply (embedPkgW_inj _ (m, u) q1) in E1.
        apply (embedPkgW_inj _ (n, v) p1) in E2; subst q1 p1.
        exists u; split; [exact Hu |].
        split; [exists fs''; split; [apply embedFS_subset; exact Hs | exact HS']
               | exact Hpi].
    - intros m u u' [n v] H1 H2.
      pose proof (Hfun _ _ _ _ (HP _ _ _ _ H1) (HP _ _ _ _ H2)) as E.
      injection E as E; exact E.
    - intros n v v' fs fs' H1 H2 Hne Hg.
      apply (Hgran _ _ _ _ _ (HS _ _ _ H1) (HS _ _ _ H2)).
      + intro E; injection E as E _; exact (Hne E).
      + cbn; rewrite Hg; reflexivity.
    - intros n v fs fs' H1 H2.
      exact (embedFS_inj _ _ (Hunif _ _ _ _ (HS _ _ _ H1) (HS _ _ _ H2))).
    - intros [n v] fs f H Hf.
      pose proof (Hsupp _ _ _ (HS _ _ _ H) (proj2 (mem_embedFS _ _) Hf)) as Hs.
      apply mem_embedSupport in Hs; exact (proj2 Hs).
    - intros [m u] [n v] H.
      destruct (Hps _ _ (HP _ _ _ _ H)) as [[fq Hq] [fp Hp]].
      apply mem_embedS in Hq; destruct Hq as (q & fq0 & E1 & _ & Hq).
      apply mem_embedS in Hp; destruct Hp as (p & fp0 & E2 & _ & Hp).
      apply (embedPkgW_inj _ (m, u) q) in E1.
      apply (embedPkgW_inj _ (n, v) p) in E2; subst q p.
      split; [exists fq0 | exists fp0]; assumption.
  Qed.

  (* Every resolution of an embedded instance is an embedded resolution. *)
  Module SOf' := SetOps F F W.Feature.FSet CF.Feature.FSet.
  Definition unFS (fs : W.Feature.FSet.t) : CF.Feature.FSet.t :=
    SOf'.map (fun f => f) fs.

  Lemma embedFS_unFS : forall fs, embedFS (unFS fs) = fs.
  Proof.
    intro fs; apply W.Feature.FSet.ext; intro f; rewrite mem_embedFS.
    unfold unFS; exact (SOf'.mem_map_inj (fun f => f) fs f (fun a b H => H)).
  Qed.

  Definition unPkg (p : W.Package.t) : option CF.Package.t :=
    match p with (inl n, inl (v, _)) => Some (n, v) | _ => None end.

  Module SOr' := SetOps W.Feature.Featured CF.Feature.Featured
    W.Feature.FeaturedSet CF.Feature.FeaturedSet.
  Module SOpi' := SetOps W.ParentElt CF.ParentElt W.ParentRel CF.ParentRel.

  Definition unembedRes (y : W.AsReduction.Resolution) :
      CF.AsReduction.Resolution :=
    (SOr'.filterMap (fun '(p, fs) =>
         match unPkg p with Some q => Some (q, unFS fs) | None => None end)
       (fst y),
     SOpi'.filterMap (fun '(q, p) =>
         match unPkg q, unPkg p with
         | Some q', Some p' => Some (q', p')
         | _, _ => None
         end) (snd y)).

  Lemma mem_embedReal_any : forall J p,
      W.PackageSet.In p (W.inst_real (embedW J)) ->
      exists n v, p = (inl n, inl (v, CF.inst_gran J v)) /\
        CF.PackageSet.In (n, v) (CF.inst_real J).
  Proof.
    intros J p H; rewrite embedW_real, SOp.mem_map in H.
    destruct H as [[n v] [H ->]]; exists n, v; auto.
  Qed.

  Lemma unembed_eq : forall J y, W.AsReduction.IsResolution (embedW J) y ->
      y = embedRes (CF.inst_gran J) (unembedRes y).
  Proof.
    intros J [S pi] [Hsub _ _ _ _ _ _ Hps]; cbn [fst snd] in Hsub, Hps.
    unfold embedRes, unembedRes; cbn [fst snd]; f_equal.
    - apply W.Feature.FeaturedSet.ext; intros [p fs]; rewrite SOr.mem_map.
      split.
      + intro H; destruct (mem_embedReal_any J p (Hsub _ _ H))
          as (n & v & -> & _).
        exists ((n, v), unFS fs); split.
        * apply SOr'.mem_filterMap.
          exists ((inl n, inl (v, CF.inst_gran J v)), fs).
          split; [exact H | reflexivity].
        * cbn; rewrite embedFS_unFS; reflexivity.
      + intros [[q fs0] [H E]]; apply SOr'.mem_filterMap in H.
        destruct H as [[p' fs'] [H E']].
        destruct (mem_embedReal_any J p' (Hsub _ _ H)) as (n & v & -> & _).
        cbn in E'; injection E' as <- <-.
        cbn in E; rewrite embedFS_unFS in E; injection E as -> ->; exact H.
    - apply W.ParentRel.ext; intros [q p]; rewrite SOpi.mem_map; split.
      + intro H; destruct (Hps _ _ H) as [[fq Hq] [fp Hp]].
        destruct (mem_embedReal_any J q (Hsub _ _ Hq)) as (m & u & -> & _).
        destruct (mem_embedReal_any J p (Hsub _ _ Hp)) as (n & v & -> & _).
        exists ((m, u), (n, v)); split; [| reflexivity].
        apply SOpi'.mem_filterMap; eexists; split; [exact H | reflexivity].
      + intros [[q0 p0] [H E]]; apply SOpi'.mem_filterMap in H.
        destruct H as [[q' p'] [H E']].
        destruct (Hps _ _ H) as [[fq Hq] [fp Hp]].
        destruct (mem_embedReal_any J q' (Hsub _ _ Hq)) as (m & u & -> & _).
        destruct (mem_embedReal_any J p' (Hsub _ _ Hp)) as (n & v & -> & _).
        cbn in E'; injection E' as <- <-.
        cbn in E; injection E as -> ->; exact H.
  Qed.

  Theorem res_unembed : forall J y,
      W.AsReduction.IsResolution (embedW J) y ->
      exists x, y = embedRes (CF.inst_gran J) x /\
        CF.AsReduction.IsResolution J x.
  Proof.
    intros J y H; exists (unembedRes y).
    pose proof (unembed_eq J y H) as E; split; [exact E |].
    apply res_embed_rev; rewrite <- E; exact H.
  Qed.

  Lemma reduce_normalForm : forall I,
      CF.AsReduction.reduce (CF.AsLift.normalForm I) =
      CF.AsReduction.reduce I.
  Proof.
    intro I; unfold CF.AsReduction.reduce, reduce, CF.AsLift.normalForm.
    destruct (Lifting.concurrent_feature_reduce_lift_reduce I) as [E1 E2].
    rewrite E1, E2; reflexivity.
  Qed.

  (* So the embedded normal form is sound and complete for the reduction's
     output, under the reduction's soundness hypothesis. *)
  Theorem embedW_correct : forall I, CF.AsReduction.SoundnessHyp I ->
      Sound (embedW (CF.AsLift.normalForm I)) (CF.AsReduction.reduce I) /\
      Complete (embedW (CF.AsLift.normalForm I)) (CF.AsReduction.reduce I).
  Proof.
    intros I Hs; split.
    - intros y Hy; destruct (res_unembed _ _ Hy) as [x [-> Hx]].
      change (CF.inst_gran (CF.AsLift.normalForm I)) with (CF.inst_gran I).
      rewrite codec_encode, <- reduce_normalForm.
      exact (CF.AsReduction.completeness _ x Logic.I Hx).
    - intros S' HS'; rewrite codec_decode by (destruct HS'; assumption).
      pose proof (CF.AsReduction.soundness I S' Hs HS') as Hx.
      exact (res_embed _ _ (proj2 (CF.AsLift.lift_resolutions I
        (CF.AsReduction.decode I S') Logic.I) Hx)).
  Qed.
End CarryConcurrentFeature.

Module NatCarry := CarryConcurrentFeature Nat_as_OT Nat_as_OT BoolOT
  Nat_as_OT.

(* Encode at the normal form is not encode at I, even on a resolution of
   I: (1,1) has feature true unchosen, with two additional dependencies on
   2 at 1, wanting true and false.  The normal form merges them, so its
   encode needs (2,1) to have both features before it adds the feature
   intermediate for true; I's needs only true. *)
Module EncodeAtI.
  Import ListNotations.
  Module CF := NatCarry.CF.
  Module Ft := NatCarry.CF.Feature.
  Module C := NatCarry.CF.Reduction.Reduced.

  Definition g0 (_ : nat) : nat := 0.
  Definition I0 : CF.Inst :=
    CF.MkInst (CF.PackageSet.ofList [(1, 1); (2, 1)])
      (Ft.SupportRel.ofList [((2, 1), true)])
      Ft.ParameterisedDependencyRel.empty
      (Ft.AdditionalDependencyRel.ofList
         [(((1, 1), true), (2, (CF.VSet.ofList [1], Ft.FSet.ofList [true])));
          (((1, 1), true), (2, (CF.VSet.ofList [1], Ft.FSet.ofList [false])))])
      g0 (1, 1).
  Definition x0 : CF.AsReduction.Resolution :=
    (Ft.FeaturedSet.ofList [((1, 1), Ft.FSet.empty);
                            ((2, 1), Ft.FSet.ofList [true])],
     CF.ParentRel.ofList [((2, 1), (1, 1))]).
  Definition q0 : C.Package.t :=
    (CF.Reduction.Name.IntermediateA 1 1 true 2 true, 1).

  Example differs :
    C.PackageSet.mem q0 (CF.AsReduction.encode I0 x0) = true /\
    C.PackageSet.mem q0
      (CF.AsReduction.encode (CF.AsLift.normalForm I0) x0) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  Theorem x0_resolution : CF.AsReduction.IsResolution I0 x0.
  Proof.
    unfold CF.AsReduction.IsResolution, I0, x0; cbn [fst snd].
    constructor; cbn [CF.inst_real CF.inst_support CF.inst_depsF
                      CF.inst_depsA CF.inst_gran CF.inst_root].
    - intros p fs H; apply Ft.FeaturedSet.mem_ofList in H.
      apply CF.PackageSet.mem_ofList.
      destruct H as [E | [E | []]]; injection E as <- _; cbn; auto.
    - apply Ft.FeaturedSet.mem_ofList; left; reflexivity.
    - split.
      + intros p fs_p _ n vs fs H.
        destruct (Ft.ParameterisedDependencyRel.empty_spec H).
      + intros p fs_p Hp f Hf n vs fs Ha.
        apply Ft.FeaturedSet.mem_ofList in Hp.
        destruct Hp as [E | [E | []]]; injection E as <- <-.
        * destruct (Ft.FSet.empty_spec Hf).
        * apply Ft.FSet.mem_ofList in Hf; destruct Hf as [<- | []].
          apply Ft.AdditionalDependencyRel.mem_ofList in Ha.
          destruct Ha as [E | [E | []]]; discriminate E.
    - intros n v v' p H1 H2; apply CF.ParentRel.mem_ofList in H1, H2.
      destruct H1 as [E1 | []], H2 as [E2 | []]; congruence.
    - intros n v v' fs fs' H1 H2 Hne.
      apply Ft.FeaturedSet.mem_ofList in H1, H2; exfalso.
      destruct H1 as [E1 | [E1 | []]], H2 as [E2 | [E2 | []]];
        apply Hne; congruence.
    - intros n v fs fs' H1 H2; apply Ft.FeaturedSet.mem_ofList in H1, H2.
      destruct H1 as [E1 | [E1 | []]], H2 as [E2 | [E2 | []]]; congruence.
    - intros p fs f Hp Hf; apply Ft.FeaturedSet.mem_ofList in Hp.
      destruct Hp as [E | [E | []]]; injection E as <- <-.
      + destruct (Ft.FSet.empty_spec Hf).
      + apply Ft.FSet.mem_ofList in Hf; destruct Hf as [<- | []].
        apply Ft.SupportRel.mem_ofList; left; reflexivity.
    - intros q p H; apply CF.ParentRel.mem_ofList in H.
      destruct H as [E | []]; injection E as <- <-.
      split; [exists (Ft.FSet.ofList [true]) | exists Ft.FSet.empty];
        apply Ft.FeaturedSet.mem_ofList; cbn; auto.
  Qed.

  Theorem encode_at_I_differs :
      CF.AsReduction.encode (CF.AsLift.normalForm I0) x0 <>
      CF.AsReduction.encode I0 x0.
  Proof.
    intro E; destruct differs as [H1 H2]; rewrite E in H2; congruence.
  Qed.
End EncodeAtI.
