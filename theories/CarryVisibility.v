From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Visibility.
From PackageCalculus Require Signatures.
Import ListNotations.

(* The carrying variant, for Visibility.  W is Visibility over the
   reduction's own names and versions, so W's packages are the core's and
   toCore is the identity.  An instance of Visibility is read in W with
   each package (n, v) as its Occurrence at the root's origin r,
   (Occurrence n r, v).  So J recognises as original exactly its packages
   named Occurrence _ r, r read off J's root: the reduction's encode and
   decode act on that part, and every other package is carried as
   itself. *)
Module CarryVisibility (N V : UsualOrderedType).
  Module Vis := Visibility N V.
  Import Vis Vis.Reduction.
  Module C := Vis.Reduction.Reduced.
  Module W := Visibility NameOT V.

  Definition toCore (p : W.Package.t) : C.Package.t := p.
  Definition fromCore (q : C.Package.t) : W.Package.t := q.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
  Proof. reflexivity. Qed.
  Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
  Proof. reflexivity. Qed.

  Definition embedPkg (r p : Package.t) : W.Package.t :=
    (Name.Occurrence (fst p) r, snd p).

  Module SOv := SetOps V V VSet W.VSet.
  Module SOvb := SetOps V V W.VSet VSet.
  Definition embedVSW (vs : VSet.t) : W.VSet.t := SOv.map (fun v => v) vs.
  Definition unembedVS (ws : W.VSet.t) : VSet.t := SOvb.map (fun v => v) ws.

  Module SOp := SetOps Package W.Package PackageSet W.PackageSet.
  Module SOd := SetOps Source.DependencyElt W.Source.DependencyElt
    Source.DependencyRel W.Source.DependencyRel.
  Module SOu := SetOps PublicDependencyElt W.PublicDependencyElt
    PublicDependencyRel W.PublicDependencyRel.
  Module SOr := SetOps ParentElt W.ParentElt ParentRel W.ParentRel.

  Definition embS (r : Package.t) (S : PackageSet.t) : W.PackageSet.t :=
    SOp.map (embedPkg r) S.
  Definition embPi (r : Package.t) (pi : ParentRel.t) : W.ParentRel.t :=
    SOr.map (fun '(c, p) => (embedPkg r c, embedPkg r p)) pi.

  (* An instance of Visibility, read in W at its root's origin. *)
  Definition embedW (I : Inst) : W.Inst :=
    W.MkInst (embS (inst_root I) (inst_real I))
      (SOd.map (fun '(p, (m, vs)) =>
                  (embedPkg (inst_root I) p,
                   (Name.Occurrence m (inst_root I), embedVSW vs)))
         (inst_deps I))
      (SOu.map (fun '(p, m) =>
                  (embedPkg (inst_root I) p, Name.Occurrence m (inst_root I)))
         (inst_pub I))
      (embedPkg (inst_root I) (inst_root I)).

  (* The origin J's root names: for embedW I, I's root. *)
  Definition nameOrigin (x : Name.t) : Package.t :=
    match x with
    | Name.Occurrence _ q | Name.Intermediate _ _ _ q => q
    | Name.Agreement n v _ => (n, v)
    end.
  Definition rootOf (J : W.Inst) : Package.t :=
    nameOrigin (fst (W.inst_root J)).

  Definition isOrig (r : Package.t) (x : Name.t) : bool :=
    match x with
    | Name.Occurrence _ q => PackageEqb.eqb q r
    | _ => false
    end.

  Definition unembedPkg (r : Package.t) (p : W.Package.t) :
      option Package.t :=
    match p with
    | (Name.Occurrence n q, v) =>
        if PackageEqb.eqb q r then Some (n, v) else None
    | _ => None
    end.

  Module SOwp := SetOps W.Package Package W.PackageSet PackageSet.
  Module SOwd := SetOps W.Source.DependencyElt Source.DependencyElt
    W.Source.DependencyRel Source.DependencyRel.
  Module SOwu := SetOps W.PublicDependencyElt PublicDependencyElt
    W.PublicDependencyRel PublicDependencyRel.
  Module SOwr := SetOps W.ParentElt ParentElt W.ParentRel ParentRel.

  (* The part of J it recognises: its original packages, and their
     dependencies and publicity on original names. *)
  Definition unembed (J : W.Inst) : Inst :=
    MkInst (SOwp.filterMap (unembedPkg (rootOf J)) (W.inst_real J))
      (SOwd.filterMap (fun '(p, (y, ws)) =>
          match unembedPkg (rootOf J) p, y with
          | Some p0, Name.Occurrence m q =>
              if PackageEqb.eqb q (rootOf J)
              then Some (p0, (m, unembedVS ws)) else None
          | _, _ => None
          end) (W.inst_deps J))
      (SOwu.filterMap (fun '(p, y) =>
          match unembedPkg (rootOf J) p, y with
          | Some p0, Name.Occurrence m q =>
              if PackageEqb.eqb q (rootOf J) then Some (p0, m) else None
          | _, _ => None
          end) (W.inst_pub J))
      (rootOf J).

  Definition origS (r : Package.t) (S : W.PackageSet.t) : PackageSet.t :=
    SOwp.filterMap (unembedPkg r) S.
  Definition origPi (r : Package.t) (pi : W.ParentRel.t) : ParentRel.t :=
    SOwr.filterMap (fun '(c, p) =>
        match unembedPkg r c, unembedPkg r p with
        | Some c0, Some p0 => Some (c0, p0)
        | _, _ => None
        end) pi.

  Module SOwc := SetOps W.Package C.Package W.PackageSet C.PackageSet.
  Module SOcw := SetOps C.Package W.Package C.PackageSet W.PackageSet.

  (* The reduction's encode on the original part, and each carried
     package as itself. *)
  Definition encodeW (J : W.Inst) (S : W.PackageSet.t) (pi : W.ParentRel.t) :
      C.PackageSet.t :=
    C.PackageSet.union
      (coreResolution (unembed J) (origS (rootOf J) S)
         (origPi (rootOf J) pi))
      (SOwc.filterMap (fun p =>
          if isOrig (rootOf J) (fst p) then None else Some (toCore p)) S).

  (* A core name in the reduction's image of J's original part: an
     Occurrence at one of its origins, or the Intermediate or Agreement
     of one of its dependencies. *)
  Definition recogName (J : W.Inst) (x : Name.t) : bool :=
    match x with
    | Name.Occurrence _ q => PackageSet.mem q (origins (unembed J))
    | Name.Intermediate n v m q =>
        PackageSet.mem q (origins (unembed J)) &&
        Lifting.carriesb (inst_deps (unembed J)) (n, v) m
    | Name.Agreement n v m =>
        Lifting.carriesb (inst_deps (unembed J)) (n, v) m
    end.

  Module SOdw := SetOps W.Source.DependencyElt W.ParentElt
    W.Source.DependencyRel W.ParentRel.
  Module SOvw := SetOps V W.ParentElt W.VSet W.ParentRel.

  (* A dependency that is not between original names is carried, so the
     core has no Agreement package for it: its parent edges are read off
     the chosen packages. *)
  Definition carriedParents (J : W.Inst) (S : W.PackageSet.t) :
      W.ParentRel.t :=
    SOdw.unionMap (fun '(p, (y, ws)) =>
        if (isOrig (rootOf J) (fst p) && isOrig (rootOf J) y) ||
           negb (W.PackageSet.mem p S)
        then W.ParentRel.empty
        else SOvw.filterMap (fun u =>
                 if W.PackageSet.mem (y, u) S then Some ((y, u), p)
                 else None) ws)
      (W.inst_deps J).

  Definition decodeS (J : W.Inst) (S' : C.PackageSet.t) : W.PackageSet.t :=
    W.PackageSet.union
      (embS (rootOf J) (visibilityResolution (unembed J) S'))
      (SOcw.filterMap (fun q =>
          if recogName J (fst q) then None else Some (fromCore q)) S').

  (* The reduction's decode on the image of the original part, and each
     other core package as itself. *)
  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) :
      W.PackageSet.t * W.ParentRel.t :=
    (decodeS J S',
     W.ParentRel.union (embPi (rootOf J) (parents (unembed J) S'))
       (carriedParents J (decodeS J S'))).

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S pi, W.IsResolution J S pi -> C.IsResolution I' (encodeW J S pi).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' ->
      W.IsResolution J (fst (decodeW J S')) (snd (decodeW J S')).

  Definition Liftable (x : AsLift.LiftInput) (I' : C.Inst) : Prop :=
    exists J, W.inst_root J = embedPkg x x /\ Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : AsLift.LiftInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, AsLift.RoundTripHyp I ->
        lift (AsLift.liftInput I) (AsReduction.reduce I) =
        embedW (AsLift.normalForm I).

    Parameter StructuralHyp : AsLift.LiftInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        AsReduction.SoundnessHyp I -> AsReduction.CompletenessHyp I ->
        AsLift.RoundTripHyp I ->
        StructuralHyp (AsLift.liftInput I) (AsReduction.reduce I).

    Parameter lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
  End IsCarryingLift.

  (* The codec on embedded instances. *)

  Lemma mem_embedVSW : forall vs v, W.VSet.In v (embedVSW vs) <-> VSet.In v vs.
  Proof.
    intros vs v; unfold embedVSW; rewrite SOv.mem_map.
    split; [intros [u [Hu ->]]; exact Hu | intro H; exists v; auto].
  Qed.

  Lemma mem_unembedVS : forall ws v,
      VSet.In v (unembedVS ws) <-> W.VSet.In v ws.
  Proof.
    intros ws v; unfold unembedVS; rewrite SOvb.mem_map.
    split; [intros [u [Hu ->]]; exact Hu | intro H; exists v; auto].
  Qed.

  Lemma unembedVS_embedVSW : forall vs, unembedVS (embedVSW vs) = vs.
  Proof.
    intro vs; apply VSet.ext; intro v.
    rewrite mem_unembedVS, mem_embedVSW; reflexivity.
  Qed.

  Lemma unembedPkg_embed : forall r p, unembedPkg r (embedPkg r p) = Some p.
  Proof.
    intros r [n v]; unfold unembedPkg, embedPkg; cbn [fst snd].
    rewrite PackageEqb.eqb_refl; reflexivity.
  Qed.

  Lemma unembedPkg_some : forall r p p0,
      unembedPkg r p = Some p0 -> p = embedPkg r p0.
  Proof.
    intros r [[n q | n v m q | n v m] u] p0 H; cbn in H;
      try discriminate H.
    destruct (PackageEqb.eqb q r) eqn:E; [| discriminate H].
    apply PackageEqb.eqb_true_iff in E; subst q.
    injection H as <-; reflexivity.
  Qed.

  Lemma rootOf_embedW : forall I, rootOf (embedW I) = inst_root I.
  Proof. reflexivity. Qed.

  Lemma mem_embS : forall r S p,
      W.PackageSet.In (embedPkg r p) (embS r S) <-> PackageSet.In p S.
  Proof.
    intros r S p; unfold embS; rewrite SOp.mem_map; split.
    - intros [p' [Hp E]].
      assert (Hu := unembedPkg_embed r p'); rewrite <- E,
        unembedPkg_embed in Hu.
      injection Hu as ->; exact Hp.
    - intro H; exists p; auto.
  Qed.

  Lemma origS_embS : forall r S, origS r (embS r S) = S.
  Proof.
    intros r S; apply PackageSet.ext; intro p; unfold origS.
    rewrite SOwp.mem_filterMap; split.
    - intros [y [Hy Hu]]; apply unembedPkg_some in Hu; subst y.
      apply mem_embS in Hy; exact Hy.
    - intro H; exists (embedPkg r p); split;
        [apply mem_embS; exact H | apply unembedPkg_embed].
  Qed.

  Lemma origPi_embPi : forall r pi, origPi r (embPi r pi) = pi.
  Proof.
    intros r pi; apply ParentRel.ext; intros [c p]; unfold origPi, embPi.
    rewrite SOwr.mem_filterMap; split.
    - intros [[c' p'] [Hy Hu]]; cbn beta iota in Hu.
      destruct (unembedPkg r c') as [c0 |] eqn:Ec; [| discriminate Hu].
      destruct (unembedPkg r p') as [p0 |] eqn:Ep; [| discriminate Hu].
      injection Hu as <- <-.
      apply unembedPkg_some in Ec, Ep; subst c' p'.
      apply SOr.mem_map in Hy; destruct Hy as [[c1 p1] [H1 E]].
      cbn beta iota in E.
      assert (Hc := f_equal (fun e => unembedPkg r (fst e)) E).
      assert (Hp := f_equal (fun e => unembedPkg r (snd e)) E).
      cbn beta in Hc, Hp; cbn [fst snd] in Hc, Hp.
      rewrite !unembedPkg_embed in Hc, Hp.
      injection Hc as ->; injection Hp as ->; exact H1.
    - intro H; exists (embedPkg r c, embedPkg r p); split.
      + apply SOr.mem_map; exists (c, p); auto.
      + cbn beta iota; rewrite !unembedPkg_embed; reflexivity.
  Qed.

  Lemma unembed_embedW : forall I, unembed (embedW I) = I.
  Proof.
    intros [R D P r]; unfold unembed; rewrite rootOf_embedW.
    cbn [inst_root W.inst_real W.inst_deps W.inst_pub embedW inst_real
      inst_deps inst_pub]; f_equal.
    - exact (origS_embS r R).
    - apply Source.DependencyRel.ext; intros [p [m vs]].
      rewrite SOwd.mem_filterMap; split.
      + intros [[p' [y ws]] [Hy Hf]]; cbn beta iota in Hf.
        apply SOd.mem_map in Hy; destruct Hy as [[p1 [m1 vs1]] [H1 E]].
        cbn beta iota in E; injection E as -> -> ->.
        rewrite unembedPkg_embed, PackageEqb.eqb_refl,
          unembedVS_embedVSW in Hf.
        injection Hf as -> -> ->; exact H1.
      + intro H; exists (embedPkg r p, (Name.Occurrence m r, embedVSW vs)).
        split.
        * apply SOd.mem_map; exists (p, (m, vs)); auto.
        * cbn beta iota; rewrite unembedPkg_embed, PackageEqb.eqb_refl,
            unembedVS_embedVSW; reflexivity.
    - apply PublicDependencyRel.ext; intros [p m].
      rewrite SOwu.mem_filterMap; split.
      + intros [[p' y] [Hy Hf]]; cbn beta iota in Hf.
        apply SOu.mem_map in Hy; destruct Hy as [[p1 m1] [H1 E]].
        cbn beta iota in E; injection E as -> ->.
        rewrite unembedPkg_embed, PackageEqb.eqb_refl in Hf.
        injection Hf as -> ->; exact H1.
      + intro H; exists (embedPkg r p, Name.Occurrence m r); split.
        * apply SOu.mem_map; exists (p, m); auto.
        * cbn beta iota; rewrite unembedPkg_embed, PackageEqb.eqb_refl;
            reflexivity.
  Qed.

  Lemma carried_embS : forall r S,
      SOwc.filterMap (fun p =>
          if isOrig r (fst p) then None else Some (toCore p)) (embS r S) =
      C.PackageSet.empty.
  Proof.
    intros r S; apply C.PackageSet.ext; intro x.
    rewrite SOwc.mem_filterMap; split; [| intro H;
      destruct (C.PackageSet.empty_spec H)].
    intros [y [Hy Hf]]; unfold embS in Hy; apply SOp.mem_map in Hy.
    destruct Hy as [p [_ ->]]; unfold embedPkg in Hf; cbn [fst isOrig] in Hf.
    rewrite PackageEqb.eqb_refl in Hf; discriminate Hf.
  Qed.

  (* encodeW at an embedded instance is the reduction's encode. *)
  Theorem encodeW_embedW : forall I S pi,
      encodeW (embedW I) (embS (inst_root I) S) (embPi (inst_root I) pi) =
      coreResolution I S pi.
  Proof.
    intros I S pi; unfold encodeW.
    rewrite unembed_embedW, rootOf_embedW, origS_embS, origPi_embPi,
      carried_embS.
    apply C.PackageSet.ext; intro x; rewrite C.PackageSet.union_spec.
    split; [intros [H | H]; [exact H | destruct (C.PackageSet.empty_spec H)]
           | intro H; left; exact H].
  Qed.

  (* The normal form against I, on what the reduction reads. *)

  Lemma origins_normal : forall I,
      origins (Lifting.normalForm I) = origins I.
  Proof.
    intro I; apply PackageSet.ext; intro q; rewrite !mem_origins.
    cbn [Lifting.normalForm inst_real inst_deps inst_pub inst_root].
    destruct (Package.eq_dec q (inst_root I)) as [-> | Hne];
      [split; intros _; left; reflexivity |].
    split; (intros [E | [HR Hp]]; [contradiction | right; split;
      [exact HR |]]); [apply (Lifting.priv_normal I q HR Hne) |
                       apply (Lifting.priv_normal I q HR Hne)]; exact Hp.
  Qed.

  Lemma sole_origin : forall I q,
      Lifting.soleOriginb I = true -> PackageSet.In q (origins I) ->
      q = inst_root I.
  Proof.
    intros I q Hs Hq; apply mem_origins in Hq.
    destruct Hq as [E | [HR Hp]]; [exact E |].
    exact (Lifting.soleOriginb_true I Hs q HR Hp).
  Qed.

  Lemma inSub_mem : forall I S pi q x,
      IsResolution I S pi -> PackageSet.In q S ->
      InSub (inst_pub I) pi q x -> PackageSet.In x S.
  Proof.
    intros I S pi q x Hres Hq H.
    assert (Hps := Vis.Concurrent.res_parent_subset _ _ _
                     (res_concurrent _ _ _ Hres)).
    induction H as [| n v He | q' n v _ IH He _];
      [exact Hq | exact (proj1 (Hps _ _ He)) | exact (proj1 (Hps _ _ He))].
  Qed.

  Lemma isOrigin_mem_S : forall I S pi q,
      IsResolution I S pi ->
      IsOrigin (inst_deps I) (inst_pub I) (inst_root I) S q ->
      PackageSet.In q S.
  Proof.
    intros I S pi q Hres Ho; apply (isOrigin_mem _ _ _ _ _ Ho).
    exact (Vis.Concurrent.res_root_mem _ _ _ (res_concurrent _ _ _ Hres)).
  Qed.

  Lemma isOrigin_normal : forall I S pi q,
      IsResolution I S pi ->
      IsOrigin (Lifting.normalDeps I) (Lifting.normalPub I) (inst_root I)
        S q <->
      IsOrigin (inst_deps I) (inst_pub I) (inst_root I) S q.
  Proof.
    intros I S pi q Hres; unfold IsOrigin.
    assert (Hsub := Vis.Concurrent.res_subset _ _ _
                      (res_concurrent _ _ _ Hres)).
    destruct (Package.eq_dec q (inst_root I)) as [-> | Hne];
      [split; intros _; left; reflexivity |].
    split; (intros [E | [HS Hp]]; [contradiction | right; split;
      [exact HS |]]);
      [apply (Lifting.priv_normal I q (Hsub _ HS) Hne) |
       apply (Lifting.priv_normal I q (Hsub _ HS) Hne)]; exact Hp.
  Qed.

  Lemma inSub_normal : forall I pi q x,
      Vis.Concurrent.ParentDependency
        (Vis.Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
           (inst_root I)) pi ->
      PackageSet.In q (origins I) ->
      InSub (Lifting.normalPub I) pi q x <-> InSub (inst_pub I) pi q x.
  Proof.
    intros I pi q x Hdep Hq; split; intro H.
    - induction H as [| n v He | q' n v H IH He Hm];
        [apply Self | apply Children; exact He |].
      apply Lifting.mem_normalPub in Hm; destruct Hm as [_ [Hm | [Hs E]]];
        [exact (PublicPropagation _ _ _ q' n v IH He Hm) |].
      rewrite E, <- (sole_origin I q Hs Hq) in He.
      apply Children; exact He.
    - apply (Lifting.inSub_mono (inst_pub I)); [| exact H].
      intros [m u] n v He Hm; destruct (Hdep _ _ _ _ He) as [vs [HD _]].
      apply Lifting.mem_normalPub; split;
        [exists vs; exact HD | left; exact Hm].
  Qed.

  Lemma carried_normal : forall I q p m vs,
      PackageSet.In q (origins I) ->
      Source.DependencyRel.In (p, (m, vs)) (inst_deps I) ->
      Carried (Lifting.normalPub I) q p m <-> Carried (inst_pub I) q p m.
  Proof.
    intros I q p m vs Hq HD; unfold Carried; rewrite Lifting.mem_normalPub.
    split.
    - intros [[_ [H | [Hs E]]] | E]; [left; exact H | | right; exact E].
      right; rewrite E; symmetry; exact (sole_origin I q Hs Hq).
    - intros [H | E]; [left; split; [exists vs; exact HD | left; exact H] |].
      right; exact E.
  Qed.

  (* On a resolution with Parent Dependency, the normal form encodes as I
     does.  Outside Parent Dependency a parent edge can read publicity
     that the normal form drops (Examples.enc_normal). *)
  Theorem coreResolution_normal : forall I S pi,
      IsResolution I S pi ->
      Vis.Concurrent.ParentDependency
        (Vis.Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
           (inst_root I)) pi ->
      coreResolution (Lifting.normalForm I) S pi = coreResolution I S pi.
  Proof.
    intros I S pi Hres Hdep.
    assert (Hsub := Vis.Concurrent.res_subset _ _ _
                      (res_concurrent _ _ _ Hres)).
    apply C.PackageSet.ext; intro x; rewrite !mem_coreResolution.
    split; intro H.
    - destruct H as [n v q HS Hq Ho Hins | n v m vs q u HD Hq Hu Ho Hins Hc
                    Hpi | n v m vs u HD Hu HS Hpi];
        try rewrite origins_normal in Hq;
        cbn [Lifting.normalForm inst_real inst_deps inst_pub inst_root]
          in *.
      + apply (isOrigin_normal I S pi q Hres) in Ho.
        apply (inSub_normal I pi q _ Hdep Hq) in Hins.
        apply CoreOccurrence; assumption.
      + apply (isOrigin_normal I S pi q Hres) in Ho.
        apply (inSub_normal I pi q _ Hdep Hq) in Hins.
        assert (HnS := inSub_mem I S pi q _ Hres
                         (isOrigin_mem_S I S pi q Hres Ho) Hins).
        apply (Lifting.normalDeps_real I _ _ _ (Hsub _ HnS)) in HD.
        apply (carried_normal I q _ _ _ Hq HD) in Hc.
        eapply CoreIntermediate; eassumption.
      + apply (Lifting.normalDeps_real I _ _ _ (Hsub _ HS)) in HD.
        eapply CoreAgreement; eassumption.
    - destruct H as [n v q HS Hq Ho Hins | n v m vs q u HD Hq Hu Ho Hins Hc
                    Hpi | n v m vs u HD Hu HS Hpi].
      + apply CoreOccurrence; [exact HS | rewrite origins_normal; exact Hq
          | |]; cbn [Lifting.normalForm inst_deps inst_pub inst_root].
        * apply (isOrigin_normal I S pi q Hres); exact Ho.
        * apply (inSub_normal I pi q _ Hdep Hq); exact Hins.
      + assert (HnS := inSub_mem I S pi q _ Hres
                         (isOrigin_mem_S I S pi q Hres Ho) Hins).
        apply (CoreIntermediate _ _ _ n v m vs q u);
          [| rewrite origins_normal; exact Hq | exact Hu | | | |
           exact Hpi]; cbn [Lifting.normalForm inst_deps inst_pub inst_root].
        * apply (Lifting.normalDeps_real I _ _ _ (Hsub _ HnS)); exact HD.
        * apply (isOrigin_normal I S pi q Hres); exact Ho.
        * apply (inSub_normal I pi q _ Hdep Hq); exact Hins.
        * apply (carried_normal I q _ _ _ Hq HD); exact Hc.
      + apply (CoreAgreement _ _ _ n v m vs u); [| exact Hu | exact HS
          | exact Hpi]; cbn [Lifting.normalForm inst_deps].
        apply (Lifting.normalDeps_real I _ _ _ (Hsub _ HS)); exact HD.
  Qed.

  (* Round-Trip's instance encodes, under Visibility's Resolutions
     hypothesis, as the reduction does at I. *)
  Theorem encodeW_normal : forall I Sp,
      AsReduction.IsResolution I Sp -> AsLift.ResolutionsHyp I Sp ->
      encodeW (embedW (AsLift.normalForm I))
        (embS (inst_root I) (fst Sp)) (embPi (inst_root I) (snd Sp)) =
      AsReduction.encode I Sp.
  Proof.
    intros I [S pi] Hres [_ Hdep]; cbn [fst snd] in *.
    change (inst_root I) with (inst_root (AsLift.normalForm I)).
    rewrite encodeW_embedW; exact (coreResolution_normal I S pi Hres Hdep).
  Qed.

  Lemma visibilityResolution_normal : forall I S',
      visibilityResolution (Lifting.normalForm I) S' =
      visibilityResolution I S'.
  Proof.
    intros I S'; apply PackageSet.ext; intros [n v].
    rewrite !mem_visibilityResolution, origins_normal; reflexivity.
  Qed.

  Lemma parents_normal : forall I S',
      parents (Lifting.normalForm I) S' = parents I S'.
  Proof.
    intros I S'; apply ParentRel.ext; intros [[m u] [n v]].
    rewrite !mem_parents, visibilityResolution_normal.
    cbn [Lifting.normalForm inst_deps].
    split; intros (vs & HD & Hu & Hnv & Ha); exists vs;
      (split; [| exact (conj Hu (conj Hnv Ha))]);
      apply mem_visibilityResolution in Hnv; destruct Hnv as [HR _];
      [apply (Lifting.normalDeps_real I _ _ _ HR) |
       apply (Lifting.normalDeps_real I _ _ _ HR)]; exact HD.
  Qed.

  Lemma carriesb_iff : forall D p m,
      Lifting.carriesb D p m = true <->
      exists vs, Source.DependencyRel.In (p, (m, vs)) D.
  Proof.
    intros D p m; unfold Lifting.carriesb.
    rewrite Source.DependencyRel.exists_spec'; split.
    - intros [[p' [m' vs]] [Hin Hb]]; cbn beta iota in Hb.
      rewrite Bool.andb_true_iff, PackageEqb.eqb_true_iff,
        Lifting.NEqb.eqb_true_iff in Hb.
      destruct Hb as [-> ->]; exists vs; exact Hin.
    - intros [vs H]; exists (p, (m, vs)); split; [exact H |].
      cbn beta iota; rewrite PackageEqb.eqb_refl, Lifting.NEqb.eqb_refl;
        reflexivity.
  Qed.

  Lemma normalDeps_has : forall I p m vs u,
      Source.DependencyRel.In (p, (m, vs)) (inst_deps I) -> VSet.In u vs ->
      exists vs', Source.DependencyRel.In (p, (m, vs'))
                    (Lifting.normalDeps I).
  Proof.
    intros I p m vs u HD Hu.
    destruct (Lifting.exactb I p m) eqn:He.
    - exists vs; apply Lifting.mem_normalDeps; left; auto.
    - exists (Locality.depRange (inst_deps I) p m).
      apply Lifting.mem_normalDeps; right.
      split; [exists vs; exact HD | split; [exact He | split; [|
        reflexivity]]].
      apply Bool.not_true_iff_false; rewrite VSet.is_empty_spec.
      intro Hemp; apply (Hemp u), Locality.mem_depRange; exists vs; auto.
  Qed.

  Lemma recogName_normal : forall I x u,
      C.PackageSet.In (x, u) (reduceReal I) ->
      recogName (embedW (Lifting.normalForm I)) x = true.
  Proof.
    intros I x u H; unfold recogName; rewrite unembed_embedW,
      origins_normal.
    apply mem_reduceReal in H.
    inversion H as [n v q HR Hq | n v m vs q u' HD Hq Hu | n v m vs u' HD Hu];
      subst.
    - apply PackageSet.mem_spec; exact Hq.
    - apply andb_true_iff; split; [apply PackageSet.mem_spec; exact Hq |].
      apply carriesb_iff; exact (normalDeps_has I _ _ _ _ HD Hu).
    - apply carriesb_iff; exact (normalDeps_has I _ _ _ _ HD Hu).
  Qed.

  Lemma carriedParents_embedW : forall I S,
      carriedParents (embedW I) S = W.ParentRel.empty.
  Proof.
    intros I S; apply W.ParentRel.ext; intro e; unfold carriedParents.
    rewrite SOdw.mem_unionMap; split; [| intro H;
      destruct (W.ParentRel.empty_spec H)].
    intros [[p [y ws]] [Hd He]]; rewrite rootOf_embedW in He.
    cbn [embedW W.inst_deps] in Hd; apply SOd.mem_map in Hd.
    destruct Hd as [[p1 [m1 vs1]] [_ E]]; cbn beta iota in E.
    injection E as -> -> ->; cbn beta iota in He.
    unfold embedPkg in He; cbn [fst isOrig] in He.
    rewrite PackageEqb.eqb_refl in He; cbn [andb orb] in He.
    destruct (W.ParentRel.empty_spec He).
  Qed.

  (* decodeW at Round-Trip's instance is the embedding of the reduction's
     decode at I, on any part of the reduction's output. *)
  Theorem decodeW_normal : forall I S',
      C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
      decodeW (embedW (AsLift.normalForm I)) S' =
      (embS (inst_root I) (fst (AsReduction.decode I S')),
       embPi (inst_root I) (snd (AsReduction.decode I S'))).
  Proof.
    intros I S' Hsub.
    assert (Hd : decodeS (embedW (Lifting.normalForm I)) S' =
                 embS (inst_root I) (visibilityResolution I S')).
    { unfold decodeS; rewrite unembed_embedW, rootOf_embedW,
        visibilityResolution_normal.
      apply W.PackageSet.ext; intro y; rewrite W.PackageSet.union_spec.
      split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
      apply SOcw.mem_filterMap in H; destruct H as [[x u] [Hx Hf]].
      cbn [fst] in Hf; rewrite (recogName_normal I x u (Hsub _ Hx)) in Hf.
      discriminate Hf. }
    unfold decodeW, AsLift.normalForm, AsReduction.decode; cbn [fst snd].
    rewrite Hd, carriedParents_embedW, unembed_embedW, rootOf_embedW,
      parents_normal; f_equal.
    apply W.ParentRel.ext; intro e; rewrite W.ParentRel.union_spec.
    split; [intros [H | H]; [exact H | destruct (W.ParentRel.empty_spec H)]
           | intro H; left; exact H].
  Qed.
End CarryVisibility.

Module NatCarryVis := CarryVisibility Nat_as_OT Nat_as_OT.

(* encodeW_normal needs Parent Dependency: (1,0) is public on 2 with no
   dependency on 2, and the normal form drops that publicity, so (2,0)
   is no longer seen from the root. *)
Module CodecExamples.
  Module S := NatCarryVis.
  Module Vis := S.Vis.
  Module R := Vis.Reduction.
  Module C := R.Reduced.

  Definition eI : Vis.Inst :=
    Vis.MkInst (Vis.PackageSet.ofList [(0, 0); (1, 0); (2, 0)])
      (Vis.Source.DependencyRel.ofList [((0, 0), (1, Vis.VSet.ofList [0]))])
      (Vis.PublicDependencyRel.ofList [((1, 0), 2)]) (0, 0).
  Definition eS := Vis.PackageSet.ofList [(0, 0); (1, 0); (2, 0)].
  Definition ePi := Vis.ParentRel.ofList [((1, 0), (0, 0)); ((2, 0), (1, 0))].
  Definition o20 : C.Package.t := (R.Name.Occurrence 2 (0, 0), 0).

  Example enc_I : C.PackageSet.mem o20 (R.coreResolution eI eS ePi) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example enc_normal :
    C.PackageSet.mem o20
      (R.coreResolution (R.Lifting.normalForm eI) eS ePi) = false.
  Proof. vm_compute; reflexivity. Qed.
End CodecExamples.
