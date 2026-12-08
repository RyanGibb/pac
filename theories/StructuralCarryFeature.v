From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Feature CarryFeature.
Import ListNotations.

Module StructuralCarryFeature (N V F : UsualOrderedType).
  Module S := CarryFeature N V F.
  Import S.
  Import Fe.Reduction.
  Module FEqb := UOTEqb F.

  Definition sameFP (m : N.t) (g : F.t) (h : Name.t) : bool :=
    match h with
    | Name.FeaturePackage m' g' => NEqb.eqb m' m && FEqb.eqb g' g
    | Name.Orig _ => false
    end.

  (* Feature name (m, g) has the reduction's shape: every real package of
     it has the edge to its own package at exactly its version, and the
     root is not of it.  Then a chosen feature package brings its own
     package, so it can be read as a feature. *)
  Definition recB (I' : C.Inst) (m : N.t) (g : F.t) : bool :=
    C.PackageSet.for_all (fun q =>
        negb (sameFP m g (fst q)) ||
        C.DependencyRel.mem (q, (Name.Orig m, C.VSet.singleton (snd q)))
          (C.inst_deps I'))
      (C.inst_real I') &&
    negb (sameFP m g (fst (C.inst_root I'))).

  Definition RecogP (I' : C.Inst) (m : N.t) (g : F.t) : Prop :=
    (forall w,
       C.PackageSet.In (Name.FeaturePackage m g, w) (C.inst_real I') ->
       C.DependencyRel.In ((Name.FeaturePackage m g, w),
         (Name.Orig m, C.VSet.singleton w)) (C.inst_deps I')) /\
    fst (C.inst_root I') <> Name.FeaturePackage m g.

  (* The lift, for any choice of recognised feature names.  Main's lift
     reads the original packages, the recognised feature packages and the
     edges between them; everything else is carried as it is. *)
  Definition Rec := N.t -> F.t -> bool.

  Definition isRec (rec : Rec) (h : Name.t) : bool :=
    match h with
    | Name.Orig _ => true
    | Name.FeaturePackage m g => rec m g
    end.

  Definition mainReal (rec : Rec) (I' : C.Inst) : C.PackageSet.t :=
    C.PackageSet.filter (fun q => isRec rec (fst q)) (C.inst_real I').
  Definition mainDeps (rec : Rec) (I' : C.Inst) : C.DependencyRel.t :=
    C.DependencyRel.filter (fun e => isRec rec (fst (fst e)) &&
                                     isRec rec (fst (snd e)))
      (C.inst_deps I').

  Module SOcw := SetOps C.Package W.Package C.PackageSet W.PackageSet.
  Definition carriedReal (rec : Rec) (R' : C.PackageSet.t) :
      W.PackageSet.t :=
    SOcw.filterMap (fun q =>
        if isRec rec (fst q) then None else Some (fromCore q)) R'.

  Module SOvw := SetOps V V C.VSet W.VSet.
  Definition vsW (ws : C.VSet.t) : W.VSet.t := SOvw.map (fun v => v) ws.

  Definition carriedHead (rec : Rec) (h : Name.t) (ws : C.VSet.t) :
      W.Dependee.t :=
    match h with
    | Name.FeaturePackage m g =>
        if rec m g then (Name.Orig m, (vsW ws, W.FSet.singleton g))
        else (h, (vsW ws, W.FSet.empty))
    | Name.Orig m => (h, (vsW ws, W.FSet.empty))
    end.

  Module SOdF := SetOps C.DependencyElt W.ParameterisedDependencyElt
    C.DependencyRel W.ParameterisedDependencyRel.
  Definition carriedF (rec : Rec) (D' : C.DependencyRel.t) :
      W.ParameterisedDependencyRel.t :=
    SOdF.filterMap (fun '(q, (h, ws)) =>
        match fst q with
        | Name.Orig _ =>
            if isRec rec h then None
            else Some (fromCore q, carriedHead rec h ws)
        | Name.FeaturePackage n f =>
            if rec n f then None
            else Some (fromCore q, carriedHead rec h ws)
        end) D'.

  Module SOdA := SetOps C.DependencyElt W.AdditionalDependencyElt
    C.DependencyRel W.AdditionalDependencyRel.
  Definition carriedA (rec : Rec) (D' : C.DependencyRel.t) :
      W.AdditionalDependencyRel.t :=
    SOdA.filterMap (fun '(q, (h, ws)) =>
        match q with
        | (Name.FeaturePackage n f, v) =>
            if rec n f && negb (isRec rec h)
            then Some (((Name.Orig n, v), f), (h, (vsW ws, W.FSet.empty)))
            else None
        | _ => None
        end) D'.

  Definition liftR (rec : Rec) (I' : C.Inst) : W.Inst :=
    W.MkInst
      (W.PackageSet.union
         (SOp.map embedPkgW (Lifting.liftReal (C.inst_real I')))
         (carriedReal rec (C.inst_real I')))
      (SOs.map (fun '(p, f) => (embedPkgW p, f))
         (Lifting.liftSupport (mainReal rec I')))
      (W.ParameterisedDependencyRel.union
         (SOdf.map (fun '(p, (n, (vs, fs))) =>
                      (embedPkgW p,
                       (Name.Orig n, (embedVSW vs, embedFSW fs))))
            (Lifting.liftDepsF (mainDeps rec I')))
         (carriedF rec (C.inst_deps I')))
      (W.AdditionalDependencyRel.union
         (SOda.map (fun '((p, f), (n, (vs, fs))) =>
                      ((embedPkgW p, f),
                       (Name.Orig n, (embedVSW vs, embedFSW fs))))
            (Lifting.liftDepsA (mainReal rec I') (mainDeps rec I')))
         (carriedA rec (C.inst_deps I')))
      (fromCore (C.inst_root I')).

  Definition lift (_ : Fe.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    liftR (recB I') I'.

  (* The reduction's soundness hypothesis, read on the core: no feature of
     the root's own package is both real and recognised. *)
  Definition StructuralHyp (_ : Fe.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    forall a b g, C.inst_root I' = (Name.Orig a, b) -> RecogP I' a g ->
      ~ C.PackageSet.In (Name.FeaturePackage a g, b) (C.inst_real I').

  (* What the proofs read off a name: whether it names a package of W, and
     what an edge into it becomes. *)
  Definition isW (rec : Rec) (h : Name.t) : bool :=
    match h with
    | Name.Orig _ => true
    | Name.FeaturePackage m g => negb (rec m g)
    end.

  Definition hW (rec : Rec) (h : Name.t) : Name.t :=
    match h with
    | Name.FeaturePackage m g => if rec m g then Name.Orig m else h
    | Name.Orig _ => h
    end.

  Definition VSub (vs : W.VSet.t) (ws : C.VSet.t) : Prop :=
    forall v, W.VSet.In v vs -> C.VSet.In v ws.
  Definition VSup (vs : W.VSet.t) (ws : C.VSet.t) : Prop :=
    forall v, C.VSet.In v ws -> W.VSet.In v vs.

  Lemma sameFP_iff : forall m g h,
      sameFP m g h = true <-> h = Name.FeaturePackage m g.
  Proof.
    intros m g [n | n f]; cbn [sameFP]; split; try discriminate.
    - intro H; apply andb_true_iff in H; destruct H as [H1 H2].
      apply NEqb.eqb_true_iff in H1; apply FEqb.eqb_true_iff in H2.
      subst; reflexivity.
    - intro E; injection E as -> ->.
      rewrite NEqb.eqb_refl, FEqb.eqb_refl; reflexivity.
  Qed.

  Lemma recB_spec : forall I' m g, recB I' m g = true <-> RecogP I' m g.
  Proof.
    intros I' m g; unfold recB, RecogP.
    rewrite andb_true_iff, C.PackageSet.for_all_spec', negb_true_iff; split.
    - intros [Hall Hroot]; split.
      + intros w Hw; specialize (Hall _ Hw); cbv beta in Hall.
        cbn [fst snd] in Hall.
        rewrite (proj2 (sameFP_iff m g _) eq_refl) in Hall.
        apply C.DependencyRel.mem_spec; exact Hall.
      + intro E; rewrite E, (proj2 (sameFP_iff m g _) eq_refl) in Hroot.
        discriminate Hroot.
    - intros [Hall Hroot]; split.
      + intros [h w] Hq; cbv beta; cbn [fst snd].
        destruct (sameFP m g h) eqn:E; [| reflexivity].
        apply sameFP_iff in E; subst h; cbn [negb orb].
        apply C.DependencyRel.mem_spec, Hall; exact Hq.
      + destruct (sameFP m g (fst (C.inst_root I'))) eqn:E; [| reflexivity].
        apply sameFP_iff in E; contradiction.
  Qed.

  Lemma mem_vsW : forall ws v, W.VSet.In v (vsW ws) <-> C.VSet.In v ws.
  Proof.
    intros ws v; unfold vsW.
    exact (SOvw.mem_map_inj (fun u => u) ws v (fun a b H => H)).
  Qed.

  Lemma mem_embedVSW : forall vs v,
      W.VSet.In v (embedVSW vs) <-> Fe.VSet.In v vs.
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
         C.DependencyRel.In ((Name.Orig n, v), (Name.Orig m, ws)) D' /\
         vs = Lifting.liftVS ws /\ fs = Fe.FSet.empty) \/
      (exists g ws,
         C.DependencyRel.In
           ((Name.Orig n, v), (Name.FeaturePackage m g, ws)) D' /\
         vs = Lifting.liftVS ws /\
         fs = Lifting.gatherFs D' (Name.Orig n, v) m ws).
  Proof.
    intros D' n v m vs fs; unfold Lifting.liftDepsF;
      rewrite Lifting.SOfl.mem_filterMap; split.
    - intros [[[[n' | n' f'] v'] [[m' | m' g] ws]] [He E]];
        cbn beta iota in E; try discriminate E.
      + injection E as <- <- <- <- <-; left; exists ws; auto.
      + injection E as <- <- <- <- <-; right; exists g, ws; auto.
    - intros [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]].
      + exists ((Name.Orig n, v), (Name.Orig m, ws)).
        split; [exact He | reflexivity].
      + exists ((Name.Orig n, v), (Name.FeaturePackage m g, ws)).
        split; [exact He | reflexivity].
  Qed.

  Lemma mem_liftDepsARaw : forall D' n v f m vs fs,
      Fe.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
        (Lifting.liftDepsARaw D') <->
      (exists ws,
         C.DependencyRel.In
           ((Name.FeaturePackage n f, v), (Name.Orig m, ws)) D' /\
         vs = Lifting.liftVS ws /\ fs = Fe.FSet.empty) \/
      (exists g ws,
         C.DependencyRel.In
           ((Name.FeaturePackage n f, v), (Name.FeaturePackage m g, ws)) D' /\
         vs = Lifting.liftVS ws /\
         fs = Lifting.gatherFs D' (Name.FeaturePackage n f, v) m ws).
  Proof.
    intros D' n v f m vs fs; unfold Lifting.liftDepsARaw;
      rewrite Lifting.SOal.mem_filterMap; split.
    - intros [[[[n' | n' f'] v'] [[m' | m' g] ws]] [He E]];
        cbn beta iota in E; try discriminate E.
      + injection E as <- <- <- <- <- <-; left; exists ws; auto.
      + injection E as <- <- <- <- <- <-; right; exists g, ws; auto.
    - intros [[ws [He [-> ->]]] | [g [ws [He [-> ->]]]]].
      + exists ((Name.FeaturePackage n f, v), (Name.Orig m, ws)).
        split; [exact He | reflexivity].
      + exists ((Name.FeaturePackage n f, v), (Name.FeaturePackage m g, ws)).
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
      W.PackageSet.In p (W.inst_real (liftR rec I')) <->
      C.PackageSet.In (toCore p) (C.inst_real I') /\ isW rec (fst p) = true.
  Proof.
    intros rec I' [[n | n f] v]; unfold liftR, carriedReal;
      cbn [W.inst_real];
      rewrite W.PackageSet.union_spec, SOp.mem_map, SOcw.mem_filterMap.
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
        right; exists (Name.FeaturePackage n f, v); split; [exact H |].
        cbn [fst isRec]; rewrite Hw; reflexivity.
  Qed.

  Lemma mem_supportR : forall rec I' p f,
      W.SupportRel.In (p, f) (W.inst_support (liftR rec I')) <->
      exists n v, p = (Name.Orig n, v) /\
        C.PackageSet.In (Name.FeaturePackage n f, v) (C.inst_real I') /\
        rec n f = true.
  Proof.
    intros rec I' p f; unfold liftR; cbn [W.inst_support].
    rewrite SOs.mem_map; split.
    - intros [[[n v] f'] [H E]]; cbn [embedPkgW] in E.
      injection E as -> ->.
      apply Lifting.mem_liftSupport, mem_mainReal in H.
      destruct H as [H Hr]; cbn [fst isRec] in Hr.
      exists n, v; auto.
    - intros [n [v [-> [H Hr]]]]; exists ((n, v), f); split; [| reflexivity].
      apply Lifting.mem_liftSupport, mem_mainReal; split; [exact H | exact Hr].
  Qed.

  Lemma recognised_liftR : forall rec I' n f v,
      recognised (liftR rec I') n f v = true <->
      C.PackageSet.In (Name.FeaturePackage n f, v) (C.inst_real I') /\
      rec n f = true.
  Proof.
    intros; unfold recognised; rewrite W.SupportRel.mem_spec, mem_supportR.
    split.
    - intros [n' [v' [E H]]]; injection E as <- <-; exact H.
    - intro H; exists n, v; split; [reflexivity | exact H].
  Qed.

  Lemma mem_encodeW : forall J T q,
      C.PackageSet.In q (encodeW J T) <->
      (exists fs, W.FeaturedSet.In (fromCore q, fs) T) \/
      (exists n v fs f, W.FeaturedSet.In ((Name.Orig n, v), fs) T /\
         W.FSet.In f fs /\ q = (Name.FeaturePackage n f, v)).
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
      + right; exists ((Name.Orig n, v), fs); split; [exact H |].
        apply SOfc.mem_map; exists f; split; [exact Hf | reflexivity].
  Qed.

  Lemma mem_decodeW : forall J S' h v fs,
      W.FeaturedSet.In ((h, v), fs) (decodeW J S') <->
      (exists n, h = Name.Orig n /\ C.PackageSet.In (Name.Orig n, v) S' /\
         fs = featsW J n v S') \/
      (exists n f, h = Name.FeaturePackage n f /\
         C.PackageSet.In (Name.FeaturePackage n f, v) S' /\
         recognised J n f v = false /\ fs = W.FSet.empty).
  Proof.
    intros J S' h v fs; unfold decodeW; rewrite SOdc.mem_filterMap; split.
    - intros [[[n | n f] v'] [H E]]; cbn beta iota in E.
      + unfold fromCore in E; injection E as <- <- <-.
        left; exists n; auto.
      + destruct (recognised J n f v') eqn:Er; [discriminate E |].
        unfold fromCore in E; injection E as <- <- <-.
        right; exists n, f; auto.
    - intros [[n [-> [H ->]]] | [n [f [-> [H [Er ->]]]]]].
      + exists (Name.Orig n, v); split; [exact H | reflexivity].
      + exists (Name.FeaturePackage n f, v); split; [exact H |].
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
        W.ParameterisedDependencyRel.In (fromCore q, (hW rec h, (vs, fs)))
          (W.inst_depsF (liftR rec I')) /\
        VSub vs ws /\
        (forall m g, h = Name.FeaturePackage m g -> rec m g = true ->
           W.FSet.In g fs).
  Proof.
    intros rec I' [[n | n f] v] h ws He Hq; unfold liftR;
      cbn [W.inst_depsF].
    - destruct h as [m | m g].
      + exists (embedVSW (Lifting.liftVS ws)), (embedFSW Fe.FSet.empty).
        split; [| split].
        * apply W.ParameterisedDependencyRel.union_spec; left.
          apply SOdf.mem_map.
          exists ((n, v), (m, (Lifting.liftVS ws, Fe.FSet.empty))).
          split; [| reflexivity].
          apply mem_liftDepsF; left; exists ws; split; [| auto].
          apply mem_mainDeps; split; [exact He | split; reflexivity].
        * intros u Hu; apply mem_embedVSW, mem_liftVS in Hu; exact Hu.
        * intros m' g' E; discriminate E.
      + destruct (rec m g) eqn:Er.
        * assert (Eh : hW rec (Name.FeaturePackage m g) = Name.Orig m)
            by (cbn [hW]; rewrite Er; reflexivity).
          rewrite Eh.
          exists (embedVSW (Lifting.liftVS ws)),
            (embedFSW (Lifting.gatherFs (mainDeps rec I')
                         (Name.Orig n, v) m ws)).
          split; [| split].
          -- apply W.ParameterisedDependencyRel.union_spec; left.
             apply SOdf.mem_map.
             exists ((n, v), (m, (Lifting.liftVS ws,
               Lifting.gatherFs (mainDeps rec I') (Name.Orig n, v) m ws))).
             split; [| reflexivity].
             apply mem_liftDepsF; right; exists g, ws; split; [| auto].
             apply mem_mainDeps; split; [exact He | split; [reflexivity |]].
             exact Er.
          -- intros u Hu; apply mem_embedVSW, mem_liftVS in Hu; exact Hu.
          -- intros m' g' E _; injection E as <- <-.
             apply mem_embedFSW, Lifting.mem_gatherFs, mem_mainDeps.
             split; [exact He | split; [reflexivity | exact Er]].
        * assert (Eh : hW rec (Name.FeaturePackage m g) =
                       Name.FeaturePackage m g)
            by (cbn [hW]; rewrite Er; reflexivity).
          rewrite Eh; exists (vsW ws), W.FSet.empty; split; [| split].
          -- apply W.ParameterisedDependencyRel.union_spec; right.
             apply SOdF.mem_filterMap.
             exists ((Name.Orig n, v), (Name.FeaturePackage m g, ws)).
             split; [exact He |].
             cbn [fst isRec carriedHead]; rewrite Er; reflexivity.
          -- intros u Hu; apply mem_vsW in Hu; exact Hu.
          -- intros m' g' E Er'; injection E as <- <-; congruence.
    - cbn [fst isW] in Hq; apply negb_true_iff in Hq.
      exists (vsW ws), (snd (snd (carriedHead rec h ws))); split; [| split].
      + apply W.ParameterisedDependencyRel.union_spec; right.
        apply SOdF.mem_filterMap.
        exists ((Name.FeaturePackage n f, v), (h, ws)); split; [exact He |].
        cbn [fst]; rewrite Hq, <- carriedHead_eq; reflexivity.
      + intros u Hu; apply mem_vsW in Hu; exact Hu.
      + intros m g -> Er; cbn [carriedHead]; rewrite Er; cbn [snd].
        apply SOf.singleton_in; reflexivity.
  Qed.

  (* A core edge from a recognised feature package, and the additional
     dependency it becomes, unless it only restates its own package. *)
  Lemma introA : forall rec I' n f v h ws,
      C.DependencyRel.In ((Name.FeaturePackage n f, v), (h, ws))
        (C.inst_deps I') ->
      rec n f = true ->
      (h = Name.Orig n /\ C.VSet.In v ws) \/
      exists vs fs,
        W.AdditionalDependencyRel.In
          (((Name.Orig n, v), f), (hW rec h, (vs, fs)))
          (W.inst_depsA (liftR rec I')) /\
        VSub vs ws /\
        (forall m g, h = Name.FeaturePackage m g -> rec m g = true ->
           W.FSet.In g fs).
  Proof.
    intros rec I' n f v h ws He Hr; unfold liftR; cbn [W.inst_depsA].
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
        * apply W.AdditionalDependencyRel.union_spec; left.
          apply SOda.mem_map.
          exists (((n, v), f), (m, (Lifting.liftVS ws, Fe.FSet.empty))).
          split; [| reflexivity].
          apply mem_liftDepsA; split; [exact Hraw |].
          intro H; apply Fe.AdditionalDependencyRel.mem_spec in H.
          rewrite H in Hb; discriminate Hb.
        * intros u Hu; apply mem_embedVSW, mem_liftVS in Hu; exact Hu.
        * intros m' g' E; discriminate E.
    - right; destruct (rec m g) eqn:Er.
      + assert (Eh : hW rec (Name.FeaturePackage m g) = Name.Orig m)
          by (cbn [hW]; rewrite Er; reflexivity).
        assert (Hg : Fe.FSet.In g (Lifting.gatherFs (mainDeps rec I')
                       (Name.FeaturePackage n f, v) m ws)).
        { apply Lifting.mem_gatherFs, mem_mainDeps.
          split; [exact He | split; [exact Hr | exact Er]]. }
        rewrite Eh; exists (embedVSW (Lifting.liftVS ws)),
          (embedFSW (Lifting.gatherFs (mainDeps rec I')
                       (Name.FeaturePackage n f, v) m ws))
        ; split; [| split].
        * apply W.AdditionalDependencyRel.union_spec; left.
          apply SOda.mem_map.
          exists (((n, v), f), (m, (Lifting.liftVS ws,
            Lifting.gatherFs (mainDeps rec I')
              (Name.FeaturePackage n f, v) m ws))).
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
      + assert (Eh : hW rec (Name.FeaturePackage m g) =
                     Name.FeaturePackage m g)
          by (cbn [hW]; rewrite Er; reflexivity).
        rewrite Eh; exists (vsW ws), W.FSet.empty; split; [| split].
        * apply W.AdditionalDependencyRel.union_spec; right.
          apply SOdA.mem_filterMap.
          exists ((Name.FeaturePackage n f, v), (Name.FeaturePackage m g, ws)).
          split; [exact He |].
          cbn [isRec]; rewrite Hr, Er; reflexivity.
        * intros u Hu; apply mem_vsW in Hu; exact Hu.
        * intros m' g' E Er'; injection E as <- <-; congruence.
  Qed.

  (* Where a dependency of the lift comes from: an edge to a package of W,
     or edges to recognised feature packages of one name. *)
  Definition HeadFrom (rec : Rec) (I' : C.Inst) (q : C.Package.t)
      (h : Name.t) (vs : W.VSet.t) (fs : W.FSet.t) : Prop :=
    (exists ws, VSup vs ws /\
       C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
       isW rec h = true /\ forall g, ~ W.FSet.In g fs) \/
    (exists m g0 ws, h = Name.Orig m /\ VSup vs ws /\ rec m g0 = true /\
       C.DependencyRel.In (q, (Name.FeaturePackage m g0, ws))
         (C.inst_deps I') /\
       forall g, W.FSet.In g fs -> rec m g = true /\
         exists ws', C.DependencyRel.In (q, (Name.FeaturePackage m g, ws'))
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
      intros g Hg; exact (W.FSet.empty_spec Hg).
    - destruct (rec m g) eqn:Er; injection E as <- <- <-.
      + right; exists m, g, ws; split; [reflexivity |].
        split; [intros u Hu; apply mem_vsW; exact Hu |].
        split; [exact Er | split; [exact He |]].
        intros g' Hg'; apply SOf.singleton_in in Hg'; subst g'.
        split; [exact Er | exists ws; exact He].
      + left; exists ws; split; [intros u Hu; apply mem_vsW; exact Hu |].
        split; [exact He | split; [cbn [isW]; rewrite Er; reflexivity |]].
        intros g' Hg'; exact (W.FSet.empty_spec Hg').
  Qed.

  Lemma elimF : forall rec I' p h vs fs,
      W.ParameterisedDependencyRel.In (p, (h, (vs, fs)))
        (W.inst_depsF (liftR rec I')) ->
      isW rec (fst p) = true /\ HeadFrom rec I' (toCore p) h vs fs.
  Proof.
    intros rec I' p h vs fs H; unfold liftR in H; cbn [W.inst_depsF] in H.
    apply W.ParameterisedDependencyRel.union_spec in H; destruct H as [H | H].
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
      W.AdditionalDependencyRel.In ((p, f), (h, (vs, fs)))
        (W.inst_depsA (liftR rec I')) ->
      exists n v, p = (Name.Orig n, v) /\ rec n f = true /\
        HeadFrom rec I' (Name.FeaturePackage n f, v) h vs fs.
  Proof.
    intros rec I' p f h vs fs H; unfold liftR in H; cbn [W.inst_depsA] in H.
    apply W.AdditionalDependencyRel.union_spec in H; destruct H as [H | H].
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
      + intros g Hg; exact (W.FSet.empty_spec Hg).
  Qed.

  Theorem liftR_sound : forall rec I' T,
      W.IsResolution (liftR rec I') T ->
      C.IsResolution I' (encodeW (liftR rec I') T).
  Proof.
    intros rec I' T [Hsub Hroot Hpc Hac _ Hvu Hsm].
    assert (HP : forall p fs, W.FeaturedSet.In (p, fs) T ->
              C.PackageSet.In (toCore p) (encodeW (liftR rec I') T))
      by (intros p fs H; apply mem_encodeW; left; exists fs; exact H).
    assert (HF : forall n v fs f,
              W.FeaturedSet.In ((Name.Orig n, v), fs) T -> W.FSet.In f fs ->
              C.PackageSet.In (Name.FeaturePackage n f, v)
                (encodeW (liftR rec I') T))
      by (intros n v fs f H Hf; apply mem_encodeW; right;
          exists n, v, fs, f; auto).
    assert (Hfin : forall h ws vs fs, VSub vs ws ->
              (forall m g, h = Name.FeaturePackage m g -> rec m g = true ->
                 W.FSet.In g fs) ->
              (exists v, W.VSet.In v vs /\ exists fs',
                 W.FSet.Subset fs fs' /\
                 W.FeaturedSet.In ((hW rec h, v), fs') T) ->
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
    forall a b g, C.inst_root I' = (Name.Orig a, b) -> rec a g = true ->
      ~ C.PackageSet.In (Name.FeaturePackage a g, b) (C.inst_real I').

  Theorem liftR_complete : forall rec I' S', RecOK rec I' -> RootOK rec I' ->
      C.IsResolution I' S' ->
      W.IsResolution (liftR rec I') (decodeW (liftR rec I') S').
  Proof.
    intros rec I' S' Hrec Hroot0 HS.
    pose proof HS as [Hsub Hroot Hdep Huniq].
    assert (Hrg : forall n f v,
              C.PackageSet.In (Name.FeaturePackage n f, v) S' ->
              recognised (liftR rec I') n f v = rec n f).
    { intros n f v H; destruct (rec n f) eqn:Er.
      - apply recognised_liftR; split; [exact (Hsub _ H) | exact Er].
      - destruct (recognised (liftR rec I') n f v) eqn:E; [| reflexivity].
        apply recognised_liftR in E; destruct E as [_ E]; congruence. }
    assert (Hbase : forall m g w, rec m g = true ->
              C.PackageSet.In (Name.FeaturePackage m g, w) S' ->
              C.PackageSet.In (Name.Orig m, w) S').
    { intros m g w Er H; destruct (Hrec _ _ Er) as [Hb _].
      destruct (Hdep _ H _ _ (Hb w (Hsub _ H))) as [u [Hu Hu']].
      apply SOvt.singleton_in in Hu; subst u; exact Hu'. }
    assert (HinS : forall h v fs,
              W.FeaturedSet.In ((h, v), fs) (decodeW (liftR rec I') S') ->
              C.PackageSet.In (h, v) S').
    { intros h v fs H; apply mem_decodeW in H.
      destruct H as [[n [-> [H _]]] | [n [f [-> [H _]]]]]; exact H. }
    assert (Hhead : forall q h vs fs, C.PackageSet.In q S' ->
              HeadFrom rec I' q h vs fs ->
              exists v, W.VSet.In v vs /\ exists fs', W.FSet.Subset fs fs' /\
                W.FeaturedSet.In ((h, v), fs') (decodeW (liftR rec I') S')).
    { intros q h vs fs Hq
        [[ws [Hvs [He [Hw Hfs]]]] | [m [g0 [ws [-> [Hvs [Hr0 [He Hfs]]]]]]]].
      - destruct (Hdep _ Hq _ _ He) as [w [Hw' HwS]].
        exists w; split; [exact (Hvs _ Hw') |].
        destruct h as [m | m g].
        + exists (featsW (liftR rec I') m w S').
          split; [intros g Hg; destruct (Hfs g Hg) |].
          apply mem_decodeW; left; exists m; auto.
        + exists W.FSet.empty; split; [intros g' Hg'; destruct (Hfs g' Hg') |].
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
    - change (W.FeaturedSet.In (fromCore (C.inst_root I'), W.FSet.empty)
                (decodeW (liftR rec I') S')).
      destruct (C.inst_root I') as [[a | a g] b] eqn:Er.
      + apply mem_decodeW; left; exists a.
        split; [reflexivity | split; [exact Hroot |]].
        apply W.FSet.ext; intro g; rewrite mem_featsW; split.
        * intro H; destruct (W.FSet.empty_spec H).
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
      apply (Hhead (Name.FeaturePackage n f, v)); [| exact Hh].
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
      + destruct (W.FSet.empty_spec Hf).
  Qed.

  (* Round-Trip: on a reduction's output every feature name is recognised,
     nothing is carried, and the lift is lift_0, embedded. *)
  Lemma recB_reduce : forall I m g, recB (reduce I) m g = true.
  Proof.
    intros I m g; apply recB_spec; split.
    - intros w H; unfold reduce in H |- *.
      cbn [C.inst_real C.inst_deps] in H |- *.
      apply mem_reduceReal_featurePackage in H; destruct H as [Hs HR].
      apply mem_reduceDeps, EdgeSupport; assumption.
    - unfold reduce; cbn [C.inst_root].
      destruct (Fe.inst_root I) as [n v]; cbn; discriminate.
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
      W.PackageSet.union X (carriedReal rec R') = X.
  Proof.
    intros rec R' X H; apply W.PackageSet.ext; intro p.
    rewrite W.PackageSet.union_spec; split; [| intro Hp; left; exact Hp].
    intros [Hp | Hp]; [exact Hp | exfalso].
    unfold carriedReal in Hp; apply SOcw.mem_filterMap in Hp.
    destruct Hp as [[[n | n f] v] [_ E]]; cbn [fst isRec] in E;
      rewrite ?H in E; discriminate E.
  Qed.

  Lemma carriedF_all : forall rec D' X, (forall m g, rec m g = true) ->
      W.ParameterisedDependencyRel.union X (carriedF rec D') = X.
  Proof.
    intros rec D' X H; apply W.ParameterisedDependencyRel.ext; intro e.
    rewrite W.ParameterisedDependencyRel.union_spec.
    split; [| intro He; left; exact He].
    intros [He | He]; [exact He | exfalso].
    unfold carriedF in He; apply SOdF.mem_filterMap in He.
    destruct He as [[[[n | n f] v] [[m | m g] ws]] [_ E]];
      cbn [fst isRec] in E; rewrite ?H in E; discriminate E.
  Qed.

  Lemma carriedA_all : forall rec D' X, (forall m g, rec m g = true) ->
      W.AdditionalDependencyRel.union X (carriedA rec D') = X.
  Proof.
    intros rec D' X H; apply W.AdditionalDependencyRel.ext; intro e.
    rewrite W.AdditionalDependencyRel.union_spec.
    split; [| intro He; left; exact He].
    intros [He | He]; [exact He | exfalso].
    unfold carriedA in He; apply SOdA.mem_filterMap in He.
    destruct He as [[[[n | n f] v] [[m | m g] ws]] [_ E]];
      cbn beta iota in E; try discriminate E;
      cbn [isRec] in E; rewrite ?H in E; discriminate E.
  Qed.

  Theorem lift_round_trip : forall I, Fe.AsLift.RoundTripHyp I ->
      lift (Fe.inst_root I) (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intros I [Hf Ha].
    rewrite <- (Lifting.feature_lift_round_trip I Hf Ha).
    unfold lift, liftR, embedW, Lifting.lift.
    rewrite (mainReal_all _ _ (recB_reduce I)),
      (mainDeps_all _ _ (recB_reduce I)),
      (carriedReal_all _ _ _ (recB_reduce I)),
      (carriedF_all _ _ _ (recB_reduce I)),
      (carriedA_all _ _ _ (recB_reduce I)).
    cbn [Fe.inst_real Fe.inst_support Fe.inst_depsF Fe.inst_depsA
         Fe.inst_root].
    f_equal.
  Qed.

  Theorem structural_hyp_reduce : forall I, Fe.AsReduction.SoundnessHyp I ->
      StructuralHyp (Fe.inst_root I) (reduce I).
  Proof.
    intros I Hs a b g Er _ H.
    unfold reduce in Er, H; cbn [C.inst_root C.inst_real] in Er, H.
    apply mem_reduceReal_featurePackage in H; destruct H as [Hsup _].
    assert (E : Fe.inst_root I = (a, b)).
    { revert Er; destruct (Fe.inst_root I) as [a' b']; intro Er.
      cbn in Er; injection Er as -> ->; reflexivity. }
    apply (Hs g); rewrite E; exact Hsup.
  Qed.

  Theorem lift_correct_hyp : forall x I', StructuralHyp x I' ->
      Sound (lift x I') I' /\ Complete (lift x I') I'.
  Proof.
    intros x I' Hh; split.
    - intros T HT; exact (liftR_sound _ _ _ HT).
    - intros S' HS'; apply liftR_complete; [| | exact HS'].
      + intros m g Hr; apply recB_spec; exact Hr.
      + intros a b g Er Hr; apply (Hh a b g Er); apply recB_spec; exact Hr.
  Qed.

  (* Carrying everything is correct on every core instance; only
     Round-Trip rules it out. *)
  Theorem carry_all_correct : forall I',
      Sound (liftR (fun _ _ => false) I') I' /\
      Complete (liftR (fun _ _ => false) I') I'.
  Proof.
    intro I'; split.
    - intros T HT; exact (liftR_sound _ _ _ HT).
    - intros S' HS'; apply liftR_complete; [| | exact HS'].
      + intros m g E; discriminate E.
      + intros a b g _ E; discriminate E.
  Qed.

  Theorem liftable_root : forall x I', C.inst_root I' = embedPkg x ->
      Liftable x I'.
  Proof.
    intros x I' E; exists (liftR (fun _ _ => false) I').
    split; [| exact (carry_all_correct I')].
    unfold liftR; cbn [W.inst_root]; rewrite E; destruct x; reflexivity.
  Qed.

  Theorem embedW_correct : forall I, Fe.AsReduction.SoundnessHyp I ->
      Fe.AsLift.RoundTripHyp I ->
      Sound (embedW (Lifting.normalForm I)) (reduce I) /\
      Complete (embedW (Lifting.normalForm I)) (reduce I).
  Proof.
    intros I Hs Hrt; rewrite <- (lift_round_trip I Hrt).
    exact (lift_correct_hyp _ _ (structural_hyp_reduce I Hs)).
  Qed.

  Module AsCarryingLift <: S.IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip := lift_round_trip.
    Definition StructuralHyp := StructuralHyp.
    Definition structural_hyp_reduce I (H : Fe.AsReduction.SoundnessHyp I)
        (_ : Fe.AsReduction.CompletenessHyp I)
        (_ : Fe.AsLift.RoundTripHyp I) :
        StructuralHyp (Fe.AsLift.liftInput I) (Fe.AsReduction.reduce I) :=
      structural_hyp_reduce I H.
    Theorem lift_correct : forall x I', Liftable x I' -> StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ H; exact (lift_correct_hyp x I' H). Qed.
  End AsCarryingLift.
End StructuralCarryFeature.

Module NatCarry := StructuralCarryFeature Nat_as_OT Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on one whose root has a supported feature. *)
Module Examples.
  Module SC := NatCarry.
  Module CF := SC.S.
  Module Fe := CF.Fe.
  Module W := CF.W.
  Module R := Fe.Reduction.
  Module C := R.Reduced.

  Definition o (n v : nat) : C.Package.t := (R.Name.Orig n, v).
  Definition fp (n f v : nat) : C.Package.t :=
    (R.Name.FeaturePackage n f, v).
  Definition cvs (l : list nat) : C.VSet.t := C.VSet.ofList l.
  Definition vs (l : list nat) : Fe.VSet.t := Fe.VSet.ofList l.
  Definition fs (l : list nat) : Fe.FSet.t := Fe.FSet.ofList l.
  Definition wvs (l : list nat) : W.VSet.t := W.VSet.ofList l.
  Definition wfs (l : list nat) : W.FSet.t := W.FSet.ofList l.

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.
  Definition pkgEq (p q : C.Package.t) : bool :=
    nameEq (fst p) (fst q) && Nat.eqb (snd p) (snd q).

  (* Core's resolution conditions as a boolean, by membership alone, as in
     StructuralExamples.v. *)
  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, ws))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) ws) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  (* W's, likewise: a package with the list of its features. *)
  Definition provides (Sl : list (C.Package.t * list nat)) (n : R.Name.t)
      (ws : W.VSet.t) (need : W.FSet.t) : bool :=
    existsb (fun '((m, w), l) =>
        nameEq n m && W.VSet.mem w ws && W.FSet.subset need (wfs l)) Sl.

  Definition wOK (I : W.Inst) (Sl : list (C.Package.t * list nat)) : bool :=
    forallb (fun '(p, _) => W.PackageSet.mem p (W.inst_real I)) Sl &&
    existsb (fun '(p, l) =>
        pkgEq p (W.inst_root I) && W.FSet.is_empty (wfs l)) Sl &&
    forallb (fun '(p, _) => forallb (fun '((q, (n, (ws, need)))) =>
        negb (pkgEq p q) || provides Sl n ws need)
      (W.ParameterisedDependencyRel.elements (W.inst_depsF I))) Sl &&
    forallb (fun '(p, l) => forallb (fun '(((q, f), (n, (ws, need)))) =>
        negb (pkgEq p q && W.FSet.mem f (wfs l)) || provides Sl n ws need)
      (W.AdditionalDependencyRel.elements (W.inst_depsA I))) Sl &&
    forallb (fun '((n, v), l) => forallb (fun '((n', v'), l') =>
        negb (nameEq n n') ||
        (Nat.eqb v v' && W.FSet.equal (wfs l) (wfs l'))) Sl) Sl &&
    forallb (fun '(p, l) => forallb (fun f =>
        W.SupportRel.mem (p, f) (W.inst_support I)) l) Sl.

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.SupportRel.equal (W.inst_support I) (W.inst_support J) &&
    W.ParameterisedDependencyRel.equal (W.inst_depsF I) (W.inst_depsF J) &&
    W.AdditionalDependencyRel.equal (W.inst_depsA I) (W.inst_depsA J) &&
    pkgEq (W.inst_root I) (W.inst_root J).

  Definition wres (Sl : list (C.Package.t * list nat)) : W.FeaturedSet.t :=
    W.FeaturedSet.ofList (map (fun '(p, l) => (p, wfs l)) Sl).

  (* decodeW of a core resolution, and encodeW of a W one. *)
  Definition decEq J (Sl : list C.Package.t) Tl : bool :=
    W.FeaturedSet.equal (CF.decodeW J (C.PackageSet.ofList Sl)) (wres Tl).
  Definition encEq J Tl (Sl : list C.Package.t) : bool :=
    C.PackageSet.equal (CF.encodeW J (wres Tl)) (C.PackageSet.ofList Sl).

  Definition mkFe Rl Sl Dfl Dal r : Fe.Inst :=
    Fe.MkInst (Fe.PackageSet.ofList Rl) (Fe.SupportRel.ofList Sl)
      (Fe.ParameterisedDependencyRel.ofList Dfl)
      (Fe.AdditionalDependencyRel.ofList Dal) r.
  Definition mkW Rl Sl Dfl Dal r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.SupportRel.ofList Sl)
      (W.ParameterisedDependencyRel.ofList Dfl)
      (W.AdditionalDependencyRel.ofList Dal) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  (* (a) A reduction: the root (1,1) needs 2 with feature 0, and feature 0
     of (2,1) needs 3.  Every feature name is recognised and the lift is
     featI embedded.  W's one resolution has (2,1) with {0}; the core's has
     the feature package instead. *)
  Definition featI := mkFe [(1, 1); (2, 1); (3, 1)] [((2, 1), 0)]
    [((1, 1), (2, (vs [1], fs [0])))]
    [(((2, 1), 0), (3, (vs [1], fs [])))] (1, 1).
  Definition featA := R.reduce featI.
  Definition featAres : list (C.Package.t * list nat) :=
    [(o 1 1, []); (o 2 1, [0]); (o 3 1, [])].
  Definition featAcore := [o 1 1; o 2 1; fp 2 0 1; o 3 1].
  Example featA_lift :
    sameW (SC.lift (1, 1) featA) (CF.embedW (R.Lifting.normalForm featI))
    = true.
  Proof. reflexivity. Qed.
  Example featA_w : wOK (SC.lift (1, 1) featA) featAres = true.
  Proof. reflexivity. Qed.
  Example featA_w_nofeat : wOK (SC.lift (1, 1) featA)
    [(o 1 1, []); (o 2 1, []); (o 3 1, [])] = false.
  Proof. reflexivity. Qed.
  Example featA_core : coreOK featA featAcore = true.
  Proof. reflexivity. Qed.
  Example featA_core_nofeat : coreOK featA [o 1 1; o 2 1; o 3 1] = false.
  Proof. reflexivity. Qed.
  Example featA_dec : decEq (SC.lift (1, 1) featA) featAcore featAres = true.
  Proof. reflexivity. Qed.
  Example featA_enc : encEq (SC.lift (1, 1) featA) featAres featAcore = true.
  Proof. reflexivity. Qed.

  (* (a') The normal form is not the identity: support over a package that
     is not real, and an additional dependency that restates the
     feature's own package, leave no trace in the reduction. *)
  Definition featI' := mkFe [(1, 1); (2, 1); (3, 1)]
    [((2, 1), 0); ((4, 1), 0)] [((1, 1), (2, (vs [1], fs [0])))]
    [(((2, 1), 0), (3, (vs [1], fs []))); (((2, 1), 0), (2, (vs [1], fs [])))]
    (1, 1).
  Example featA'_lift : sameW (SC.lift (1, 1) (R.reduce featI'))
    (CF.embedW featI) = true.
  Proof. reflexivity. Qed.
  Example featA'_nf : sameW (CF.embedW (R.Lifting.normalForm featI'))
    (CF.embedW featI) = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,1) needs 2 at 1.  Both sides have
     {(1,1), (2,1)}, with no features. *)
  Definition featB := mkCore [o 1 1; o 2 1]
    [(o 1 1, (R.Name.Orig 2, cvs [1]))] (o 1 1).
  Example featB_lift : sameW (SC.lift (1, 1) featB)
    (mkW [o 1 1; o 2 1] [] [(o 1 1, (R.Name.Orig 2, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featB_core : coreOK featB [o 1 1; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example featB_w :
    wOK (SC.lift (1, 1) featB) [(o 1 1, []); (o 2 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featB_dec : decEq (SC.lift (1, 1) featB) [o 1 1; o 2 1]
    [(o 1 1, []); (o 2 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (c) A feature package as the root, which the reduction never makes.
     Feature name (2, 0) is not recognised, so its package is carried as
     the root, with its edges.  Both sides have one resolution. *)
  Definition featC := mkCore [o 1 1; o 2 1; fp 2 0 1]
    [(fp 2 0 1, (R.Name.Orig 2, cvs [1]));
     (fp 2 0 1, (R.Name.Orig 1, cvs [1]))]
    (fp 2 0 1).
  Definition featCres : list (C.Package.t * list nat) :=
    [(fp 2 0 1, []); (o 1 1, []); (o 2 1, [])].
  Example featC_lift : sameW (SC.lift (1, 1) featC)
    (mkW [o 1 1; o 2 1; fp 2 0 1] []
       [(fp 2 0 1, (R.Name.Orig 2, (wvs [1], wfs [])));
        (fp 2 0 1, (R.Name.Orig 1, (wvs [1], wfs [])))] [] (fp 2 0 1))
    = true.
  Proof. reflexivity. Qed.
  Example featC_core : coreOK featC [o 1 1; o 2 1; fp 2 0 1] = true.
  Proof. reflexivity. Qed.
  Example featC_core_root : coreOK featC [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example featC_w : wOK (SC.lift (1, 1) featC) featCres = true.
  Proof. reflexivity. Qed.
  Example featC_dec : decEq (SC.lift (1, 1) featC)
    [o 1 1; o 2 1; fp 2 0 1] featCres = true.
  Proof. reflexivity. Qed.

  (* (d) A feature package with no edge to its own package: the root needs
     feature 0 of 2 at 1.  Not recognised, so carried: {(1,1), the feature
     package} is a resolution on both sides, with or without (2,1).  (The
     first design could not lift this.) *)
  Definition featD := mkCore [o 1 1; o 2 1; fp 2 0 1]
    [(o 1 1, (R.Name.FeaturePackage 2 0, cvs [1]))] (o 1 1).
  Example featD_lift : sameW (SC.lift (1, 1) featD)
    (mkW [o 1 1; o 2 1; fp 2 0 1] []
       [(o 1 1, (R.Name.FeaturePackage 2 0, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featD_core : coreOK featD [o 1 1; fp 2 0 1] = true.
  Proof. reflexivity. Qed.
  Example featD_core_root : coreOK featD [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example featD_w :
    wOK (SC.lift (1, 1) featD) [(o 1 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featD_w_full : wOK (SC.lift (1, 1) featD)
    [(o 1 1, []); (o 2 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featD_dec : decEq (SC.lift (1, 1) featD) [o 1 1; fp 2 0 1]
    [(o 1 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (e) A reduction whose input's root has a supported feature, against
     the reduction's soundness hypothesis.  Round-Trip makes the lift
     recognise (1, 0), so the core resolution with the feature package
     decodes to the root with feature 0: not a resolution of the lift.
     Carrying everything gives an instance that is correct here. *)
  Definition featRootI := mkFe [(1, 1)] [((1, 1), 0)] [] [] (1, 1).
  Definition featE := R.reduce featRootI.
  Example featE_lift : sameW (SC.lift (1, 1) featE)
    (CF.embedW (R.Lifting.normalForm featRootI)) = true.
  Proof. reflexivity. Qed.
  Example featE_core : coreOK featE [o 1 1; fp 1 0 1] = true.
  Proof. reflexivity. Qed.
  Example featE_dec : decEq (SC.lift (1, 1) featE) [o 1 1; fp 1 0 1]
    [(o 1 1, [0])] = true.
  Proof. reflexivity. Qed.
  Example featE_w : wOK (SC.lift (1, 1) featE) [(o 1 1, [0])] = false.
  Proof. reflexivity. Qed.
  Example featE_carry : sameW (SC.liftR (fun _ _ => false) featE)
    (mkW [o 1 1; fp 1 0 1] []
       [(fp 1 0 1, (R.Name.Orig 1, (wvs [1], wfs [])))] [] (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featE_carry_dec : decEq (SC.liftR (fun _ _ => false) featE)
    [o 1 1; fp 1 0 1] [(o 1 1, []); (fp 1 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featE_carry_w : wOK (SC.liftR (fun _ _ => false) featE)
    [(o 1 1, []); (fp 1 0 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (m) One feature name recognised, another carried, from one root:
     (2, 0) has its edge to its own package, (3, 0) does not. *)
  Definition featM := mkCore [o 1 1; o 2 1; o 3 1; fp 2 0 1; fp 3 0 1]
    [(o 1 1, (R.Name.FeaturePackage 2 0, cvs [1]));
     (o 1 1, (R.Name.FeaturePackage 3 0, cvs [1]));
     (fp 2 0 1, (R.Name.Orig 2, cvs [1]))] (o 1 1).
  Definition featMres : list (C.Package.t * list nat) :=
    [(o 1 1, []); (o 2 1, [0]); (fp 3 0 1, [])].
  Definition featMcore := [o 1 1; o 2 1; fp 2 0 1; fp 3 0 1].
  Example featM_lift : sameW (SC.lift (1, 1) featM)
    (mkW [o 1 1; o 2 1; o 3 1; fp 3 0 1] [(o 2 1, 0)]
       [(o 1 1, (R.Name.Orig 2, (wvs [1], wfs [0])));
        (o 1 1, (R.Name.FeaturePackage 3 0, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featM_core : coreOK featM featMcore = true.
  Proof. reflexivity. Qed.
  Example featM_core_no2 : coreOK featM [o 1 1; fp 2 0 1; fp 3 0 1] = false.
  Proof. reflexivity. Qed.
  Example featM_w : wOK (SC.lift (1, 1) featM) featMres = true.
  Proof. reflexivity. Qed.
  Example featM_dec : decEq (SC.lift (1, 1) featM) featMcore featMres
    = true.
  Proof. reflexivity. Qed.
  Example featM_enc : encEq (SC.lift (1, 1) featM) featMres featMcore
    = true.
  Proof. reflexivity. Qed.
End Examples.

(* Why StructuralHyp cannot be True, and an instance on each side of it. *)
Module Liftability.
  Import Examples.
  Module AsL := NatCarry.AsCarryingLift.

  Lemma nameEq_iff : forall n m, nameEq n m = true <-> n = m.
  Proof.
    intros n m; unfold nameEq; rewrite <- R.Name.compare_eq_iff.
    destruct (R.Name.compare n m); split; congruence.
  Qed.

  Lemma coreOK_spec : forall I' l,
      coreOK I' l = true <-> C.IsResolution I' (C.PackageSet.ofList l).
  Proof.
    intros [R' D' r] l; unfold coreOK; cbv zeta.
    cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite !andb_true_iff, !forallb_forall; split.
    - intros [[[Hs Hr] Hd] Hu]; constructor;
        cbn [C.inst_real C.inst_deps C.inst_root].
      + intros p Hp; apply C.PackageSet.mem_ofList in Hp.
        apply C.PackageSet.mem_spec; exact (Hs p Hp).
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros p Hp n ws He; apply R.Lifting.SOdf.elements_in in He.
        specialize (Hd _ He); cbv beta iota in Hd.
        apply orb_true_iff in Hd; destruct Hd as [Hd | Hd].
        * apply C.PackageSet.mem_spec in Hp; rewrite Hp in Hd.
          discriminate Hd.
        * apply existsb_exists in Hd; destruct Hd as [[m w] [Hq Hm]].
          apply andb_true_iff in Hm; destruct Hm as [Hn Hw];
            cbn [fst snd] in Hn, Hw.
          apply nameEq_iff in Hn; subst m; exists w; split;
            [apply C.VSet.mem_spec; exact Hw
            | apply C.PackageSet.mem_ofList; exact Hq].
      + intros n v v' Hv Hv'; apply C.PackageSet.mem_ofList in Hv, Hv'.
        specialize (Hu _ Hv); cbv beta in Hu; rewrite forallb_forall in Hu.
        specialize (Hu _ Hv'); cbn [fst snd] in Hu.
        apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
        * rewrite (proj2 (nameEq_iff n n) eq_refl) in Hu; discriminate Hu.
        * apply Nat.eqb_eq in Hu; exact Hu.
    - intros [Hs Hr Hd Hu]; cbn [C.inst_real C.inst_deps C.inst_root] in *.
      split; [split; [split |] |].
      + intros p Hp; apply C.PackageSet.mem_spec, Hs.
        apply C.PackageSet.mem_ofList; exact Hp.
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros [p [n ws]] He; apply R.Lifting.SOdf.elements_in in He.
        cbv beta iota; apply orb_true_iff.
        destruct (C.PackageSet.mem p (C.PackageSet.ofList l)) eqn:Hp;
          [right | left; reflexivity].
        apply C.PackageSet.mem_spec in Hp.
        destruct (Hd p Hp n ws He) as [w [Hw HwS]].
        apply existsb_exists; exists (n, w); split;
          [apply C.PackageSet.mem_ofList; exact HwS |].
        cbn [fst snd]; apply andb_true_iff; split;
          [apply nameEq_iff; reflexivity | apply C.VSet.mem_spec; exact Hw].
      + intros [n v] Hv; cbv beta; apply forallb_forall.
        intros [n' v'] Hv'; cbn [fst snd]; apply orb_true_iff.
        destruct (nameEq n n') eqn:E; [right | left; reflexivity].
        apply nameEq_iff in E; subst n'.
        apply Nat.eqb_eq; apply (Hu n v v');
          apply C.PackageSet.mem_ofList; assumption.
  Qed.

  (* (e): featRootI meets Round-Trip's hypothesis, so every lift with
     Round-Trip is the embedded normal form on featE, which is not complete
     there; yet featE is liftable, by carrying everything. *)
  Lemma featRootI_rt : Fe.AsLift.RoundTripHyp featRootI.
  Proof.
    split; intros p n vs0 fs0 vs1 fs1 H _; unfold featRootI, mkFe in H;
      cbn [Fe.inst_depsF Fe.inst_depsA] in H;
      [apply Fe.ParameterisedDependencyRel.mem_ofList in H
      | apply Fe.AdditionalDependencyRel.mem_ofList in H]; destruct H.
  Qed.

  Theorem featE_liftable : CF.Liftable (1, 1) featE.
  Proof. apply SC.liftable_root; reflexivity. Qed.

  Theorem featE_incomplete : forall J,
      J = CF.embedW (R.Lifting.normalForm featRootI) ->
      ~ CF.Complete J featE.
  Proof.
    intros J -> HC.
    assert (HS : C.IsResolution featE (C.PackageSet.ofList [o 1 1; fp 1 0 1]))
      by (apply coreOK_spec; vm_compute; reflexivity).
    pose proof (W.res_root_mem _ _ (HC _ HS)) as Hr.
    apply W.FeaturedSet.mem_spec in Hr; vm_compute in Hr; discriminate Hr.
  Qed.

  Theorem true_unreachable :
      forall lift' : Fe.AsLift.LiftInput -> C.Inst -> W.Inst,
      (forall I, Fe.AsLift.RoundTripHyp I ->
         lift' (Fe.AsLift.liftInput I) (Fe.AsReduction.reduce I) =
         CF.embedW (Fe.AsLift.normalForm I)) ->
      CF.Liftable (1, 1) featE /\ ~ CF.Complete (lift' (1, 1) featE) featE.
  Proof.
    intros lift' Hrt; split; [exact featE_liftable |].
    apply featE_incomplete; exact (Hrt featRootI featRootI_rt).
  Qed.

  (* Outside StructuralHyp: featE.  Inside: featD and featM, which the
     reduction never makes. *)
  Theorem featE_not_hyp : ~ SC.StructuralHyp (1, 1) featE.
  Proof.
    intro H; apply (H 1 1 0 eq_refl).
    - apply SC.recB_spec; vm_compute; reflexivity.
    - apply C.PackageSet.mem_spec; vm_compute; reflexivity.
  Qed.

  Theorem featD_hyp : SC.StructuralHyp (1, 1) featD.
  Proof.
    intros a b g Er _ Hin; unfold featD, mkCore, o, fp in Er, Hin.
    cbn [C.inst_root C.inst_real] in Er, Hin; injection Er as <- <-.
    apply C.PackageSet.mem_ofList in Hin.
    destruct Hin as [E | [E | [E | []]]]; congruence.
  Qed.

  Theorem featM_hyp : SC.StructuralHyp (1, 1) featM.
  Proof.
    intros a b g Er _ Hin; unfold featM, mkCore, o, fp in Er, Hin.
    cbn [C.inst_root C.inst_real] in Er, Hin; injection Er as <- <-.
    apply C.PackageSet.mem_ofList in Hin.
    destruct Hin as [E | [E | [E | [E | [E | []]]]]]; congruence.
  Qed.

  Theorem featD_lift_correct :
      CF.Sound (SC.lift (1, 1) featD) featD /\
      CF.Complete (SC.lift (1, 1) featD) featD.
  Proof.
    exact (AsL.lift_correct _ _ (SC.liftable_root (1, 1) featD eq_refl)
      featD_hyp).
  Qed.
End Liftability.
