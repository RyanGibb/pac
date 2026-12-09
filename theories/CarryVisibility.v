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

  Definition embDeps (r : Package.t) (D : Source.DependencyRel.t) :
      W.Source.DependencyRel.t :=
    SOd.map (fun '(p, (m, vs)) =>
               (embedPkg r p, (Name.Occurrence m r, embedVSW vs))) D.
  Definition embPub (r : Package.t) (P : PublicDependencyRel.t) :
      W.PublicDependencyRel.t :=
    SOu.map (fun '(p, m) => (embedPkg r p, Name.Occurrence m r)) P.

  (* An instance of Visibility, read in W at its root's origin. *)
  Definition embedW (I : Inst) : W.Inst :=
    W.MkInst (embS (inst_root I) (inst_real I))
      (embDeps (inst_root I) (inst_deps I))
      (embPub (inst_root I) (inst_pub I))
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

  (* W's visible subgraph, as Visibility.sub computes it but with
     equality decided by compare, so that it evaluates. *)
  Definition wpeqb (a b : W.Package.t) : bool :=
    match W.Package.compare a b with Eq => true | _ => false end.

  Definition childrenW (pi : W.ParentRel.t) (p : W.Package.t) :
      W.PackageSet.t :=
    W.SOpp.filterMap (fun '(q, p') => if wpeqb p' p then Some q else None) pi.

  Definition pubChildrenW (pub : W.PublicDependencyRel.t)
      (pi : W.ParentRel.t) (p : W.Package.t) : W.PackageSet.t :=
    W.SOpp.filterMap (fun '(q, p') =>
        if wpeqb p' p
        then if W.PublicDependencyRel.mem (p, fst q) pub then Some q else None
        else None) pi.

  Definition subStepW (pub : W.PublicDependencyRel.t) (pi : W.ParentRel.t)
      (acc : W.PackageSet.t) : W.PackageSet.t :=
    W.PackageSet.union acc (W.SOppp.unionMap (pubChildrenW pub pi) acc).

  Fixpoint subIterW (pub : W.PublicDependencyRel.t) (pi : W.ParentRel.t)
      (fuel : nat) (acc : W.PackageSet.t) : W.PackageSet.t :=
    match fuel with
    | O => acc
    | Datatypes.S k => subIterW pub pi k (subStepW pub pi acc)
    end.

  Definition subW (pub : W.PublicDependencyRel.t) (pi : W.ParentRel.t)
      (q : W.Package.t) : W.PackageSet.t :=
    subIterW pub pi (W.PackageSet.cardinal (W.subUniverse pi q))
      (W.PackageSet.add q (childrenW pi q)).

  (* p is visible from J's root, by J's own publicity. *)
  Definition visibleW (J : W.Inst) (pi : W.ParentRel.t) (p : W.Package.t) :
      bool :=
    W.PackageSet.mem p (subW (W.inst_pub J) pi (W.inst_root J)).

  (* Each chosen carried package visible from the root, as itself: the
     root's visible subgraph is where W, like the core, has one version
     per name. *)
  Definition carriedEnc (J : W.Inst) (S : W.PackageSet.t)
      (pi : W.ParentRel.t) : C.PackageSet.t :=
    SOwc.filterMap (fun p =>
        if isOrig (rootOf J) (fst p) then None
        else if visibleW J pi p then Some (toCore p) else None) S.

  (* The reduction's encode on the original part, and the carried part. *)
  Definition encodeW (J : W.Inst) (S : W.PackageSet.t) (pi : W.ParentRel.t) :
      C.PackageSet.t :=
    C.PackageSet.union
      (coreResolution (unembed J) (origS (rootOf J) S)
         (origPi (rootOf J) pi))
      (carriedEnc J S pi).

  (* A core name in the reduction's image of I0: an Occurrence at one of
     its origins, or the Intermediate or Agreement of one of its
     dependencies. *)
  Definition recogI (I0 : Inst) (x : Name.t) : bool :=
    match x with
    | Name.Occurrence _ q => PackageSet.mem q (origins I0)
    | Name.Intermediate n v m q =>
        PackageSet.mem q (origins I0) &&
        Lifting.carriesb (inst_deps I0) (n, v) m
    | Name.Agreement n v m => Lifting.carriesb (inst_deps I0) (n, v) m
    end.

  Definition recogName (J : W.Inst) (x : Name.t) : bool :=
    recogI (unembed J) x.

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
      inst_deps inst_pub]; unfold embDeps, embPub; f_equal.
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

  Lemma carried_embS : forall I S pi,
      carriedEnc (embedW I) (embS (inst_root I) S) pi = C.PackageSet.empty.
  Proof.
    intros I S pi; apply C.PackageSet.ext; intro x; unfold carriedEnc.
    rewrite rootOf_embedW; set (r := inst_root I).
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
    rewrite carried_embS, unembed_embedW, rootOf_embedW, origS_embS,
      origPi_embPi.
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
    intros I x u H; unfold recogName, recogI; rewrite unembed_embedW,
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
    cbn [embedW W.inst_deps] in Hd; unfold embDeps in Hd.
    apply SOd.mem_map in Hd.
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
  (* Phase B.  First, what the codec reads, as membership. *)

  Module WPF := UOTCompareFacts W.Package.

  Lemma wpeqb_iff : forall a b, wpeqb a b = true <-> a = b.
  Proof.
    intros a b; unfold wpeqb.
    destruct (W.Package.compare a b) eqn:E.
    - split; [intros _ | reflexivity]; apply WPF.compare_eq_iff; exact E.
    - split; [discriminate | intros <-].
      discriminate (eq_trans (eq_sym E) (proj2 (WPF.compare_eq_iff a a)
                                           eq_refl)).
    - split; [discriminate | intros <-].
      discriminate (eq_trans (eq_sym E) (proj2 (WPF.compare_eq_iff a a)
                                           eq_refl)).
  Qed.

  Lemma childrenW_eq : forall pi p, childrenW pi p = W.children pi p.
  Proof.
    intros pi p; apply W.PackageSet.ext; intro q.
    rewrite W.mem_children; unfold childrenW; rewrite W.SOpp.mem_filterMap.
    split.
    - intros [[q' p'] [He Hc]]; cbn beta iota in Hc.
      destruct (wpeqb p' p) eqn:E; [| discriminate Hc].
      apply wpeqb_iff in E; subst p'; injection Hc as <-; exact He.
    - intro H; exists (q, p); split; [exact H |]; cbn beta iota.
      rewrite (proj2 (wpeqb_iff p p) eq_refl); reflexivity.
  Qed.

  Lemma pubChildrenW_eq : forall pub pi p,
      pubChildrenW pub pi p = W.pubChildren pub pi p.
  Proof.
    intros pub pi p; apply W.PackageSet.ext; intros [n v].
    rewrite W.mem_pubChildren; unfold pubChildrenW.
    rewrite W.SOpp.mem_filterMap; split.
    - intros [[q' p'] [He Hc]]; cbn beta iota in Hc.
      destruct (wpeqb p' p) eqn:E; [| discriminate Hc].
      apply wpeqb_iff in E; subst p'.
      destruct (W.PublicDependencyRel.mem (p, fst q') pub) eqn:Hm;
        [| discriminate Hc].
      injection Hc as ->; cbn [fst] in Hm.
      split; [exact He | apply W.PublicDependencyRel.mem_spec; exact Hm].
    - intros [He Hm]; exists ((n, v), p); split; [exact He |].
      cbn beta iota; rewrite (proj2 (wpeqb_iff p p) eq_refl); cbn [fst].
      apply W.PublicDependencyRel.mem_spec in Hm; rewrite Hm; reflexivity.
  Qed.

  Lemma subStepW_eq : forall pub pi acc,
      subStepW pub pi acc = W.subStep pub pi acc.
  Proof.
    intros pub pi acc; unfold subStepW, W.subStep; f_equal.
    apply W.PackageSet.ext; intro y; rewrite !W.SOppp.mem_unionMap.
    split; intros [x [Hx Hy]]; exists x; split; try exact Hx;
      [rewrite <- pubChildrenW_eq | rewrite pubChildrenW_eq]; exact Hy.
  Qed.

  Lemma subIterW_eq : forall pub pi fuel acc,
      subIterW pub pi fuel acc = W.subIter pub pi fuel acc.
  Proof.
    intros pub pi fuel; induction fuel as [| k IH]; intro acc;
      [reflexivity |].
    cbn [subIterW W.subIter]; rewrite subStepW_eq; apply IH.
  Qed.

  Lemma visibleW_iff : forall J pi p,
      visibleW J pi p = true <->
      W.InSub (W.inst_pub J) pi (W.inst_root J) p.
  Proof.
    intros J pi p; unfold visibleW, subW.
    rewrite W.PackageSet.mem_spec, childrenW_eq, subIterW_eq, <- W.mem_sub.
    reflexivity.
  Qed.

  Lemma embedPkg_inj : forall r p p', embedPkg r p = embedPkg r p' -> p = p'.
  Proof.
    intros r p p' E.
    assert (H := f_equal (unembedPkg r) E).
    rewrite !unembedPkg_embed in H; injection H as ->; reflexivity.
  Qed.

  Lemma unembedPkg_orig : forall r p p0,
      unembedPkg r p = Some p0 -> isOrig r (fst p) = true.
  Proof.
    intros r p p0 H; apply unembedPkg_some in H; subst p.
    unfold embedPkg; cbn [fst isOrig]; apply PackageEqb.eqb_refl.
  Qed.

  Lemma isOrig_embed : forall r p, isOrig r (fst (embedPkg r p)) = true.
  Proof.
    intros r p; unfold embedPkg; cbn [fst isOrig]; apply PackageEqb.eqb_refl.
  Qed.

  Lemma isOrig_inv : forall r p,
      isOrig r (fst p) = true -> exists p0, p = embedPkg r p0.
  Proof.
    intros r [[n q | n v m q | n v m] u] H; cbn [fst isOrig] in H;
      try discriminate H.
    apply PackageEqb.eqb_true_iff in H; subst q.
    exists (n, u); reflexivity.
  Qed.

  Lemma mem_unembed_real : forall J p0,
      PackageSet.In p0 (inst_real (unembed J)) <->
      W.PackageSet.In (embedPkg (rootOf J) p0) (W.inst_real J).
  Proof.
    intros J p0; unfold unembed; cbn [inst_real].
    rewrite SOwp.mem_filterMap; split.
    - intros [y [Hy Hu]]; apply unembedPkg_some in Hu; subst y; exact Hy.
    - intro H; exists (embedPkg (rootOf J) p0); split;
        [exact H | apply unembedPkg_embed].
  Qed.

  Lemma mem_unembed_deps : forall J p0 m vs,
      Source.DependencyRel.In (p0, (m, vs)) (inst_deps (unembed J)) <->
      exists ws, W.Source.DependencyRel.In
        (embedPkg (rootOf J) p0, (Name.Occurrence m (rootOf J), ws))
        (W.inst_deps J) /\ vs = unembedVS ws.
  Proof.
    intros J p0 m vs; unfold unembed; cbn [inst_deps].
    rewrite SOwd.mem_filterMap; split.
    - intros [[p [y ws]] [Hd Hf]]; cbn beta iota in Hf.
      destruct (unembedPkg (rootOf J) p) as [p1 |] eqn:Ep;
        [| discriminate Hf].
      destruct y as [m' q | n' v' m'' q | n' v' m'']; try discriminate Hf.
      destruct (PackageEqb.eqb q (rootOf J)) eqn:Eq; [| discriminate Hf].
      apply PackageEqb.eqb_true_iff in Eq; subst q.
      injection Hf as -> -> <-; apply unembedPkg_some in Ep; subst p.
      exists ws; auto.
    - intros [ws [Hd ->]].
      exists (embedPkg (rootOf J) p0, (Name.Occurrence m (rootOf J), ws)).
      split; [exact Hd |]; cbn beta iota.
      rewrite unembedPkg_embed, PackageEqb.eqb_refl; reflexivity.
  Qed.

  Lemma mem_unembed_pub : forall J p0 m,
      PublicDependencyRel.In (p0, m) (inst_pub (unembed J)) <->
      W.PublicDependencyRel.In
        (embedPkg (rootOf J) p0, Name.Occurrence m (rootOf J))
        (W.inst_pub J).
  Proof.
    intros J p0 m; unfold unembed; cbn [inst_pub].
    rewrite SOwu.mem_filterMap; split.
    - intros [[p y] [Hd Hf]]; cbn beta iota in Hf.
      destruct (unembedPkg (rootOf J) p) as [p1 |] eqn:Ep;
        [| discriminate Hf].
      destruct y as [m' q | n' v' m'' q | n' v' m'']; try discriminate Hf.
      destruct (PackageEqb.eqb q (rootOf J)) eqn:Eq; [| discriminate Hf].
      apply PackageEqb.eqb_true_iff in Eq; subst q.
      injection Hf as -> ->; apply unembedPkg_some in Ep; subst p.
      exact Hd.
    - intro Hd; exists (embedPkg (rootOf J) p0, Name.Occurrence m (rootOf J)).
      split; [exact Hd |]; cbn beta iota.
      rewrite unembedPkg_embed, PackageEqb.eqb_refl; reflexivity.
  Qed.

  Lemma mem_origS : forall r S p0,
      PackageSet.In p0 (origS r S) <-> W.PackageSet.In (embedPkg r p0) S.
  Proof.
    intros r S p0; unfold origS; rewrite SOwp.mem_filterMap; split.
    - intros [y [Hy Hu]]; apply unembedPkg_some in Hu; subst y; exact Hy.
    - intro H; exists (embedPkg r p0); split;
        [exact H | apply unembedPkg_embed].
  Qed.

  Lemma mem_origPi : forall r pi c0 p0,
      ParentRel.In (c0, p0) (origPi r pi) <->
      W.ParentRel.In (embedPkg r c0, embedPkg r p0) pi.
  Proof.
    intros r pi c0 p0; unfold origPi; rewrite SOwr.mem_filterMap; split.
    - intros [[c p] [Hy Hu]]; cbn beta iota in Hu.
      destruct (unembedPkg r c) as [c1 |] eqn:Ec; [| discriminate Hu].
      destruct (unembedPkg r p) as [p1 |] eqn:Ep; [| discriminate Hu].
      injection Hu as -> ->; apply unembedPkg_some in Ec, Ep; subst c p.
      exact Hy.
    - intro H; exists (embedPkg r c0, embedPkg r p0); split; [exact H |].
      cbn beta iota; rewrite !unembedPkg_embed; reflexivity.
  Qed.

  Lemma mem_embS' : forall r S y,
      W.PackageSet.In y (embS r S) <->
      exists p0, PackageSet.In p0 S /\ y = embedPkg r p0.
  Proof. intros r S y; unfold embS; apply SOp.mem_map. Qed.

  Lemma mem_embPi : forall r pi e,
      W.ParentRel.In e (embPi r pi) <->
      exists c0 p0, ParentRel.In (c0, p0) pi /\
        e = (embedPkg r c0, embedPkg r p0).
  Proof.
    intros r pi e; unfold embPi; rewrite SOr.mem_map; split.
    - intros [[c0 p0] [H ->]]; exists c0, p0; auto.
    - intros (c0 & p0 & H & ->); exists (c0, p0); auto.
  Qed.

  Lemma carriesb_iff' : forall D p m,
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

  Lemma recogI_root : forall I0 n,
      recogI I0 (Name.Occurrence n (inst_root I0)) = true.
  Proof.
    intros I0 n; cbn [recogI]; apply PackageSet.mem_spec, mem_origins.
    left; reflexivity.
  Qed.

  Lemma recog_orig : forall J x,
      isOrig (rootOf J) x = true -> recogName J x = true.
  Proof.
    intros J [n q | n v m q | n v m] H; cbn [isOrig] in H;
      try discriminate H.
    apply PackageEqb.eqb_true_iff in H; subst q.
    exact (recogI_root (unembed J) n).
  Qed.

  Lemma recogI_orig : forall I0 x,
      isOrig (inst_root I0) x = true -> recogI I0 x = true.
  Proof.
    intros I0 [n q | n v m q | n v m] H; cbn [isOrig] in H;
      try discriminate H.
    apply PackageEqb.eqb_true_iff in H; subst q; apply recogI_root.
  Qed.

  Lemma coreRes_recog : forall I0 S pi o u,
      C.PackageSet.In (o, u) (coreResolution I0 S pi) -> recogI I0 o = true.
  Proof.
    intros I0 S pi o u H; apply mem_coreResolution in H.
    inversion H as [n v q _ Hq _ _ | n v m vs q u' HD Hq _ _ _ _ _
                   | n v m vs u' HD _ _ _]; subst; cbn [recogI].
    - apply PackageSet.mem_spec; exact Hq.
    - apply andb_true_iff; split; [apply PackageSet.mem_spec; exact Hq |].
      apply carriesb_iff'; exists vs; exact HD.
    - apply carriesb_iff'; exists vs; exact HD.
  Qed.

  Lemma reduceReal_recog : forall I0 o u,
      C.PackageSet.In (o, u) (reduceReal I0) -> recogI I0 o = true.
  Proof.
    intros I0 o u H; apply mem_reduceReal in H.
    inversion H as [n v q _ Hq | n v m vs q u' HD Hq _ | n v m vs u' HD _];
      subst; cbn [recogI].
    - apply PackageSet.mem_spec; exact Hq.
    - apply andb_true_iff; split; [apply PackageSet.mem_spec; exact Hq |].
      apply carriesb_iff'; exists vs; exact HD.
    - apply carriesb_iff'; exists vs; exact HD.
  Qed.

  Lemma reduceDeps_recog : forall I0 x o ws,
      C.DependencyRel.In (x, (o, ws)) (reduceDeps I0) ->
      recogI I0 (fst x) = true /\ recogI I0 o = true.
  Proof.
    intros I0 x o ws H; apply mem_reduceDeps in H.
    inversion H as [n v q HR Hq Hp _ | n v m vs q HD Hq _
                   | n v m vs q u HD Hq _ _ | n v m vs q u HD Hq _ _];
      subst; cbn [fst recogI];
      repeat rewrite andb_true_iff; repeat split;
      try (apply PackageSet.mem_spec; exact Hq);
      try (apply carriesb_iff'; exists vs; exact HD).
    apply PackageSet.mem_spec, mem_origins; right; split; assumption.
  Qed.

  (* J's resolution, cut to its original part, is one of unembed J. *)

  Lemma inSub_embed : forall J pi p0 x0,
      InSub (inst_pub (unembed J)) (origPi (rootOf J) pi) p0 x0 ->
      W.InSub (W.inst_pub J) pi (embedPkg (rootOf J) p0)
        (embedPkg (rootOf J) x0).
  Proof.
    intros J pi p0 x0 H.
    induction H as [| n v He | q n v _ IH He Hm]; [apply W.Self | |].
    - apply mem_origPi in He; apply (W.Children _ _ _ _ _ He).
    - apply mem_origPi in He; apply mem_unembed_pub in Hm.
      exact (W.PublicPropagation _ _ _ _ _ _ IH He Hm).
  Qed.

  Definition RootShape (J : W.Inst) : Prop :=
    W.inst_root J = embedPkg (rootOf J) (rootOf J).

  Lemma orig_res : forall J S pi, RootShape J ->
      W.IsResolution J S pi ->
      IsResolution (unembed J) (origS (rootOf J) S) (origPi (rootOf J) pi).
  Proof.
    intros J S pi Hr [Hconc Hvv].
    destruct Hconc as [Hsub Hroot Hpc Hpif Hvg Hps].
    cbn [W.Concurrent.inst_real W.Concurrent.inst_deps W.Concurrent.inst_gran
      W.Concurrent.inst_root] in *.
    constructor; [constructor |];
      cbn [Vis.Concurrent.inst_real Vis.Concurrent.inst_deps
        Vis.Concurrent.inst_gran Vis.Concurrent.inst_root].
    - intros p0 Hp; apply mem_origS in Hp; apply mem_unembed_real.
      exact (Hsub _ Hp).
    - apply mem_origS; change (inst_root (unembed J)) with (rootOf J).
      rewrite <- Hr; exact Hroot.
    - intros p0 Hp m vs Hd; apply mem_origS in Hp.
      apply mem_unembed_deps in Hd; destruct Hd as [ws [Hd ->]].
      destruct (Hpc _ Hp _ _ Hd) as [u [Hu [HuS Hpi]]].
      exists u; split; [apply mem_unembedVS; exact Hu |].
      split; [apply mem_origS; exact HuS | apply mem_origPi; exact Hpi].
    - intros n v v' p0 H1 H2; apply mem_origPi in H1, H2.
      exact (Hpif _ _ _ _ H1 H2).
    - intros n v v' _ _ E; exact E.
    - intros c0 p0 H; apply mem_origPi in H.
      destruct (Hps _ _ H) as [H1 H2].
      split; apply mem_origS; assumption.
    - intros p0 Hp n v v' H1 H2; apply mem_origS in Hp.
      apply inSub_embed in H1, H2.
      exact (Hvv _ Hp (Name.Occurrence n (rootOf J)) v v' H1 H2).
  Qed.

  (* The core instance a J of the right shape stands for: the reduction
     of its original part, and its carried packages and edges as
     themselves. *)

  Module SOwcd := SetOps W.Source.DependencyElt C.DependencyElt
    W.Source.DependencyRel C.DependencyRel.
  Module SOwcv := SetOps V V W.VSet C.VSet.
  Module SOcwv := SetOps V V C.VSet W.VSet.
  Definition toCVS (ws : W.VSet.t) : C.VSet.t := SOwcv.map (fun v => v) ws.
  Definition toWVS (ws : C.VSet.t) : W.VSet.t := SOcwv.map (fun v => v) ws.

  Lemma mem_toCVS : forall ws v, C.VSet.In v (toCVS ws) <-> W.VSet.In v ws.
  Proof.
    intros ws v; unfold toCVS; rewrite SOwcv.mem_map.
    split; [intros [u [Hu ->]]; exact Hu | intro H; exists v; auto].
  Qed.

  Lemma mem_toWVS : forall ws v, W.VSet.In v (toWVS ws) <-> C.VSet.In v ws.
  Proof.
    intros ws v; unfold toWVS; rewrite SOcwv.mem_map.
    split; [intros [u [Hu ->]]; exact Hu | intro H; exists v; auto].
  Qed.

  Lemma toCVS_toWVS : forall ws, toCVS (toWVS ws) = ws.
  Proof.
    intro ws; apply C.VSet.ext; intro v.
    rewrite mem_toCVS, mem_toWVS; reflexivity.
  Qed.

  Definition carriedRealC (J : W.Inst) : C.PackageSet.t :=
    SOwc.filterMap (fun p =>
        if isOrig (rootOf J) (fst p) then None else Some (toCore p))
      (W.inst_real J).

  Definition carriedDepsC (J : W.Inst) : C.DependencyRel.t :=
    SOwcd.filterMap (fun '(p, (y, ws)) =>
        if isOrig (rootOf J) (fst p) && isOrig (rootOf J) y then None
        else Some (toCore p, (y, toCVS ws)))
      (W.inst_deps J).

  Definition coreImage (J : W.Inst) : C.Inst :=
    C.MkInst
      (C.PackageSet.union (reduceReal (unembed J)) (carriedRealC J))
      (C.DependencyRel.union (reduceDeps (unembed J)) (carriedDepsC J))
      (toCore (W.inst_root J)).

  (* Carried packages have names the original part does not recognise;
     a carried edge goes to such a name, is public, and leaves either such
     a name or, when the original part has the root as sole origin, an
     original package. *)
  Record Shape (J : W.Inst) : Prop :=
    { shape_root : RootShape J
    ; shape_real : forall p, W.PackageSet.In p (W.inst_real J) ->
        isOrig (rootOf J) (fst p) = false -> recogName J (fst p) = false
    ; shape_deps : forall p y ws,
        W.Source.DependencyRel.In (p, (y, ws)) (W.inst_deps J) ->
        isOrig (rootOf J) (fst p) && isOrig (rootOf J) y = false ->
        recogName J y = false /\
        (if isOrig (rootOf J) (fst p)
         then Lifting.soleOriginb (unembed J) = true
         else recogName J (fst p) = false) /\
        W.PublicDependencyRel.In (p, y) (W.inst_pub J) }.

  Lemma mem_carriedRealC : forall J x,
      C.PackageSet.In x (carriedRealC J) <->
      W.PackageSet.In (fromCore x) (W.inst_real J) /\
      isOrig (rootOf J) (fst x) = false.
  Proof.
    intros J x; unfold carriedRealC; rewrite SOwc.mem_filterMap; split.
    - intros [p [Hp Hf]].
      destruct (isOrig (rootOf J) (fst p)) eqn:E; [discriminate Hf |].
      injection Hf as <-; auto.
    - intros [Hp E]; exists (fromCore x); split; [exact Hp |].
      change (fst (fromCore x)) with (fst x); rewrite E; reflexivity.
  Qed.

  Lemma mem_carriedDepsC : forall J x o ws,
      C.DependencyRel.In (x, (o, ws)) (carriedDepsC J) <->
      exists ws', W.Source.DependencyRel.In (fromCore x, (o, ws'))
                    (W.inst_deps J) /\
        isOrig (rootOf J) (fst x) && isOrig (rootOf J) o = false /\
        ws = toCVS ws'.
  Proof.
    intros J x o ws; unfold carriedDepsC; rewrite SOwcd.mem_filterMap; split.
    - intros [[p [y ws']] [Hd Hf]]; cbn beta iota in Hf.
      destruct (isOrig (rootOf J) (fst p) && isOrig (rootOf J) y) eqn:E;
        [discriminate Hf |].
      injection Hf as <- <- <-; exists ws'; auto.
    - intros [ws' [Hd [E ->]]]; exists (fromCore x, (o, ws')).
      split; [exact Hd |]; cbn beta iota.
      change (fst (fromCore x)) with (fst x); rewrite E; reflexivity.
  Qed.

  Lemma mem_carriedEnc : forall J S pi x,
      C.PackageSet.In x (carriedEnc J S pi) <->
      W.PackageSet.In (fromCore x) S /\ isOrig (rootOf J) (fst x) = false /\
      W.InSub (W.inst_pub J) pi (W.inst_root J) (fromCore x).
  Proof.
    intros J S pi x; unfold carriedEnc; rewrite SOwc.mem_filterMap; split.
    - intros [p [Hp Hf]].
      destruct (isOrig (rootOf J) (fst p)) eqn:E; [discriminate Hf |].
      destruct (visibleW J pi p) eqn:Hv; [| discriminate Hf].
      injection Hf as <-; apply visibleW_iff in Hv; auto.
    - intros [Hp [E Hv]]; exists (fromCore x); split; [exact Hp |].
      change (fst (fromCore x)) with (fst x); rewrite E.
      apply visibleW_iff in Hv; rewrite Hv; reflexivity.
  Qed.

  Lemma shape_real' : forall J o u, Shape J ->
      W.PackageSet.In (fromCore (o, u)) (W.inst_real J) ->
      isOrig (rootOf J) o = false -> recogI (unembed J) o = false.
  Proof. intros J o u Sh H E; exact (shape_real _ Sh _ H E). Qed.

  Lemma real_split : forall J x, Shape J ->
      C.PackageSet.In x (C.inst_real (coreImage J)) ->
      recogName J (fst x) = true ->
      C.PackageSet.In x (reduceReal (unembed J)).
  Proof.
    intros J x Sh H Hr; cbn [coreImage C.inst_real] in H.
    apply C.PackageSet.union_spec in H; destruct H as [H | H]; [exact H |].
    apply mem_carriedRealC in H; destruct H as [Hp E]; destruct x as [o u].
    unfold recogName in Hr; cbn [fst] in Hr.
    rewrite (shape_real' _ _ _ Sh Hp E) in Hr.
    discriminate Hr.
  Qed.

  Theorem carry_sound : forall J, Shape J -> Sound J (coreImage J).
  Proof.
    intros J Sh S pi Hres.
    pose proof (shape_root _ Sh) as Hr; unfold RootShape in Hr.
    assert (H0 := orig_res J S pi Hr Hres).
    destruct (visibility_completeness _ _ _ H0)
      as [Hsub0 Hroot0 Hdc0 Hvu0].
    cbn [C.inst_real C.inst_deps C.inst_root reduce] in *.
    destruct Hres as [Hconc Hvv].
    destruct Hconc as [Wsub Wroot Wpc Wpif Wvg Wps].
    cbn [W.Concurrent.inst_real W.Concurrent.inst_deps W.Concurrent.inst_gran
      W.Concurrent.inst_root] in *.
    constructor; cbn [coreImage C.inst_real C.inst_deps C.inst_root].
    - intros x Hx; apply C.PackageSet.union_spec in Hx.
      apply C.PackageSet.union_spec.
      destruct Hx as [Hx | Hx]; [left; exact (Hsub0 _ Hx) | right].
      apply mem_carriedEnc in Hx; destruct Hx as [Hp [E _]].
      apply mem_carriedRealC; split; [exact (Wsub _ Hp) | exact E].
    - apply C.PackageSet.union_spec; left.
      unfold toCore; rewrite Hr; exact Hroot0.
    - intros x Hx o ws Hd.
      apply C.DependencyRel.union_spec in Hd.
      apply C.PackageSet.union_spec in Hx; destruct Hx as [Hx | Hx].
      + destruct Hd as [Hd | Hd].
        * destruct (Hdc0 _ Hx _ _ Hd) as [u [Hu HuS]].
          exists u; split; [exact Hu |].
          apply C.PackageSet.union_spec; left; exact HuS.
        * apply mem_carriedDepsC in Hd; destruct Hd as [ws' [Hd [E ->]]].
          destruct (shape_deps _ Sh _ _ _ Hd E) as [Hy [Hsrc Hpub]].
          destruct x as [xn xu].
          assert (Hrx := coreRes_recog _ _ _ _ _ Hx).
          destruct (isOrig (rootOf J) (fst (fromCore (xn, xu)))) eqn:Ex;
            [| change (fst (fromCore (xn, xu))) with xn in Hsrc;
               unfold recogName in Hsrc; rewrite Hrx in Hsrc;
               discriminate Hsrc].
          destruct (isOrig_inv _ _ Ex) as [[n v] Ep].
          unfold fromCore, embedPkg in Ep; cbn [fst snd] in Ep.
          rewrite Ep in Hx.
          apply mem_coreResolution in Hx.
          inversion Hx as [n1 v1 q HS Hq Ho Hins E1 | |]; subst.
          apply mem_origS in HS.
          apply inSub_embed in Hins; rewrite <- Hr in Hins.
          unfold fromCore in Hd, Hpub; rewrite Ep in Hd, Hpub.
          change (Name.Occurrence n (rootOf J), v) with
            (embedPkg (rootOf J) (n, v)) in Hd, Hpub.
          destruct (Wpc _ HS _ _ Hd) as [u [Hu [HuS Hpi]]].
          exists u; split; [apply mem_toCVS; exact Hu |].
          apply C.PackageSet.union_spec; right; apply mem_carriedEnc.
          split; [exact HuS |].
          split; [cbn [fst]; destruct (isOrig (rootOf J) o) eqn:Ey;
                  [| reflexivity];
                  rewrite (recog_orig _ _ Ey) in Hy; discriminate Hy |].
          exact (W.PublicPropagation _ _ _ _ _ _ Hins Hpi Hpub).
      + apply mem_carriedEnc in Hx; destruct Hx as [Hp [E Hv]].
        destruct Hd as [Hd | Hd].
        * destruct (reduceDeps_recog _ _ _ _ Hd) as [Hrx _].
          destruct x as [xo xu]; cbn [fst] in Hrx.
          rewrite (shape_real' _ _ _ Sh (Wsub _ Hp) E) in Hrx.
          discriminate Hrx.
        * apply mem_carriedDepsC in Hd; destruct Hd as [ws' [Hd [E' ->]]].
          destruct (shape_deps _ Sh _ _ _ Hd E') as [Hy [_ Hpub]].
          destruct (Wpc _ Hp _ _ Hd) as [u [Hu [HuS Hpi]]].
          exists u; split; [apply mem_toCVS; exact Hu |].
          apply C.PackageSet.union_spec; right; apply mem_carriedEnc.
          split; [exact HuS |].
          split; [cbn [fst]; destruct (isOrig (rootOf J) o) eqn:Ey;
                  [| reflexivity];
                  rewrite (recog_orig _ _ Ey) in Hy; discriminate Hy |].
          exact (W.PublicPropagation _ _ _ _ _ _ Hv Hpi Hpub).
    - intros o u1 u2 H1 H2.
      apply C.PackageSet.union_spec in H1, H2.
      destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
      + exact (Hvu0 _ _ _ H1 H2).
      + exfalso; assert (Hrx := coreRes_recog _ _ _ _ _ H1).
        apply mem_carriedEnc in H2; destruct H2 as [Hp [E _]].
        rewrite (shape_real' _ _ _ Sh (Wsub _ Hp) E) in Hrx.
        discriminate Hrx.
      + exfalso; assert (Hrx := coreRes_recog _ _ _ _ _ H2).
        apply mem_carriedEnc in H1; destruct H1 as [Hp [E _]].
        rewrite (shape_real' _ _ _ Sh (Wsub _ Hp) E) in Hrx.
        discriminate Hrx.
      + apply mem_carriedEnc in H1, H2.
        destruct H1 as [_ [_ H1]]; destruct H2 as [_ [_ H2]].
        exact (Hvv _ Wroot o u1 u2 H1 H2).
  Qed.

  Lemma vis_inter : forall I0 S' X,
      C.PackageSet.Subset (reduceReal I0) X ->
      visibilityResolution I0 (C.PackageSet.inter S' X) =
      visibilityResolution I0 S'.
  Proof.
    intros I0 S' X Hx; apply PackageSet.ext; intros [n v].
    rewrite !mem_visibilityResolution; split;
      intros [HR [q [Hq Ho]]]; (split; [exact HR |]); exists q;
      (split; [exact Hq |]).
    - apply C.PackageSet.inter_spec in Ho; exact (proj1 Ho).
    - apply C.PackageSet.inter_spec; split; [exact Ho |].
      apply Hx, mem_reduceReal; constructor; assumption.
  Qed.

  Lemma parents_inter : forall I0 S' X,
      C.PackageSet.Subset (reduceReal I0) X ->
      parents I0 (C.PackageSet.inter S' X) = parents I0 S'.
  Proof.
    intros I0 S' X Hx; apply ParentRel.ext; intros [[m u] [n v]].
    rewrite !mem_parents, (vis_inter _ _ _ Hx); split;
      intros (vs & HD & Hu & Hnv & Ha); exists vs;
      (split; [exact HD | split; [exact Hu | split; [exact Hnv |]]]).
    - apply C.PackageSet.inter_spec in Ha; exact (proj1 Ha).
    - apply C.PackageSet.inter_spec; split; [exact Ha |].
      apply Hx, mem_reduceReal; econstructor; eassumption.
  Qed.

  Lemma isOrig_name : forall r x,
      isOrig r x = true -> exists m, x = Name.Occurrence m r.
  Proof.
    intros r [n q | n v m q | n v m] H; cbn [isOrig] in H;
      try discriminate H.
    apply PackageEqb.eqb_true_iff in H; subst q; exists n; reflexivity.
  Qed.

  Lemma mem_decodeS : forall J S' y,
      W.PackageSet.In y (decodeS J S') <->
      (exists p0, PackageSet.In p0 (visibilityResolution (unembed J) S') /\
                  y = embedPkg (rootOf J) p0) \/
      (C.PackageSet.In (toCore y) S' /\ recogName J (fst y) = false).
  Proof.
    intros J S' y; unfold decodeS; rewrite W.PackageSet.union_spec,
      mem_embS', SOcw.mem_filterMap.
    apply or_iff_compat_l; split.
    - intros [q [Hq Hf]].
      destruct (recogName J (fst q)) eqn:E; [discriminate Hf |].
      injection Hf as <-; auto.
    - intros [Hy E]; exists (toCore y); split; [exact Hy |].
      change (fst (toCore y)) with (fst y); rewrite E; reflexivity.
  Qed.

  Lemma mem_carriedParents : forall J S c p,
      W.ParentRel.In (c, p) (carriedParents J S) <->
      exists ws, W.Source.DependencyRel.In (p, (fst c, ws)) (W.inst_deps J) /\
        isOrig (rootOf J) (fst p) && isOrig (rootOf J) (fst c) = false /\
        W.PackageSet.In p S /\ W.VSet.In (snd c) ws /\ W.PackageSet.In c S.
  Proof.
    intros J S [y u] p; unfold carriedParents; rewrite SOdw.mem_unionMap.
    cbn [fst snd]; split.
    - intros [[p' [y' ws]] [Hd He]]; cbn beta iota in He.
      destruct (isOrig (rootOf J) (fst p') && isOrig (rootOf J) y')
        eqn:E1; [destruct (W.ParentRel.empty_spec He) |].
      destruct (W.PackageSet.mem p' S) eqn:E2;
        [| destruct (W.ParentRel.empty_spec He)].
      cbn [orb negb] in He; apply SOvw.mem_filterMap in He.
      destruct He as [u' [Hu Hf]].
      destruct (W.PackageSet.mem (y', u') S) eqn:E3; [| discriminate Hf].
      injection Hf as -> -> ->; exists ws.
      apply W.PackageSet.mem_spec in E2, E3; auto.
    - intros (ws & Hd & E & Hp & Hu & Hc); exists (p, (y, ws)).
      split; [exact Hd |]; cbn beta iota; rewrite E.
      apply W.PackageSet.mem_spec in Hp; rewrite Hp; cbn [orb negb].
      apply SOvw.mem_filterMap; exists u; split; [exact Hu |].
      apply W.PackageSet.mem_spec in Hc; rewrite Hc; reflexivity.
  Qed.

  Lemma embed_eq : forall r n v c0,
      (n, v) = embedPkg r c0 -> n = Name.Occurrence (fst c0) r /\ v = snd c0.
  Proof. intros r n v c0 E; unfold embedPkg in E; injection E; auto. Qed.

  Lemma recog_embed : forall J p0,
      recogName J (fst (embedPkg (rootOf J) p0)) = true.
  Proof. intros J p0; apply recog_orig, isOrig_embed. Qed.

  Lemma recog_occ_root : forall J m,
      recogName J (Name.Occurrence m (rootOf J)) = true.
  Proof. intros J m; exact (recogI_root (unembed J) m). Qed.

  Theorem carry_complete : forall J, Shape J -> Complete J (coreImage J).
  Proof.
    intros J Sh S' Hres'.
    pose proof (shape_root _ Sh) as Hr; unfold RootShape in Hr.
    destruct Hres' as [Hsub' Hroot' Hdc' Hvu'].
    cbn [coreImage C.inst_real C.inst_deps C.inst_root] in *.
    assert (HrS : C.PackageSet.In (embedPkg (rootOf J) (rootOf J)) S')
      by (unfold toCore in Hroot'; rewrite Hr in Hroot'; exact Hroot').
    set (S0 := C.PackageSet.inter S' (reduceReal (unembed J))).
    assert (H0 : C.IsResolution (reduce (unembed J)) S0).
    { constructor; cbn [reduce C.inst_real C.inst_deps C.inst_root].
      - intros x Hx; apply C.PackageSet.inter_spec in Hx; exact (proj2 Hx).
      - apply C.PackageSet.inter_spec; split; [exact HrS |].
        apply (real_split J _ Sh (Hsub' _ HrS)), recog_embed.
      - intros x Hx o ws Hd; apply C.PackageSet.inter_spec in Hx.
        destruct (Hdc' _ (proj1 Hx) _ _
                    (proj2 (C.DependencyRel.union_spec _ _ _) (or_introl Hd)))
          as [u [Hu HuS]].
        exists u; split; [exact Hu |]; apply C.PackageSet.inter_spec.
        split; [exact HuS |]; apply (real_split J _ Sh (Hsub' _ HuS)).
        exact (proj2 (reduceDeps_recog _ _ _ _ Hd)).
      - intros n v v' H1 H2; apply C.PackageSet.inter_spec in H1, H2.
        exact (Hvu' _ _ _ (proj1 H1) (proj1 H2)). }
    assert (Hs := visibility_soundness (unembed J) S0 H0).
    unfold S0 in Hs; rewrite (vis_inter _ _ _ (fun x H => H)),
      (parents_inter _ _ _ (fun x H => H)) in Hs.
    destruct Hs as [Hc0 Hvv0].
    destruct Hc0 as [Hsub0 Hroot0 Hpc0 Hpif0 _ Hps0].
    cbn [Vis.Concurrent.inst_real Vis.Concurrent.inst_deps
      Vis.Concurrent.inst_gran Vis.Concurrent.inst_root] in *.
    unfold decodeW; cbn [fst snd].
    set (SW := decodeS J S').
    set (piW := W.ParentRel.union
                  (embPi (rootOf J) (parents (unembed J) S'))
                  (carriedParents J SW)).
    (* A carried package of the decoded set has an unrecognised name. *)
    assert (Hcar : forall y, W.PackageSet.In y SW ->
              recogName J (fst y) = false ->
              C.PackageSet.In (toCore y) S').
    { intros y Hy E; apply mem_decodeS in Hy.
      destruct Hy as [[p0 [_ ->]] | [Hy _]]; [| exact Hy].
      rewrite recog_embed in E; discriminate E. }
    assert (Hcls : forall p z, W.PackageSet.In p SW ->
              W.InSub (W.inst_pub J) piW p z ->
              (exists p0 z0, p = embedPkg (rootOf J) p0 /\
                 z = embedPkg (rootOf J) z0 /\
                 InSub (inst_pub (unembed J)) (parents (unembed J) S') p0 z0)
              \/ (C.PackageSet.In (toCore z) S' /\
                  recogName J (fst z) = false)).
    { intros p z Hp H.
      induction H as [| a b He | q a b _ IH He Hm].
      - apply mem_decodeS in Hp.
        destruct Hp as [[p0 [_ ->]] | Hp]; [left | right; exact Hp].
        exists p0, p0; split; [reflexivity | split; [reflexivity |]].
        apply Self.
      - apply W.ParentRel.union_spec in He; destruct He as [He | He].
        + apply mem_embPi in He; destruct He as (c0 & p0 & He & E).
          assert (Ec := f_equal fst E); assert (Ep := f_equal snd E).
          cbn [fst snd] in Ec, Ep; left; exists p0, c0.
          split; [exact Ep | split; [exact Ec |]].
          destruct c0 as [m u]; apply Children; exact He.
        + apply mem_carriedParents in He.
          destruct He as (ws & Hd & E & _ & _ & Hc).
          destruct (shape_deps _ Sh _ _ _ Hd E) as [Hy _].
          right; split; [exact (Hcar _ Hc Hy) | exact Hy].
      - apply W.ParentRel.union_spec in He; destruct He as [He | He].
        + apply mem_embPi in He; destruct He as (c0 & q0 & He & E).
          assert (Ec := f_equal fst E); assert (Eq := f_equal snd E).
          cbn [fst snd] in Ec, Eq.
          destruct IH as [(p0 & q1 & Ep & Eq1 & Hin) | [_ Hq]].
          * rewrite Eq1 in Eq; apply embedPkg_inj in Eq; subst q1.
            left; exists p0, c0; split; [exact Ep | split; [exact Ec |]].
            destruct c0 as [m u]; unfold embedPkg in Ec; cbn [fst snd] in Ec.
            injection Ec as Ea Eb; subst a b.
            rewrite Eq1 in Hm; apply mem_unembed_pub in Hm.
            exact (PublicPropagation _ _ _ _ m u Hin He Hm).
          * rewrite Eq, recog_embed in Hq; discriminate Hq.
        + apply mem_carriedParents in He.
          destruct He as (ws & Hd & E & _ & _ & Hc).
          destruct (shape_deps _ Sh _ _ _ Hd E) as [Hy _].
          right; split; [exact (Hcar _ Hc Hy) | exact Hy]. }
    constructor; [constructor |];
      cbn [W.Concurrent.inst_real W.Concurrent.inst_deps
        W.Concurrent.inst_gran W.Concurrent.inst_root].
    - intros y Hy; apply mem_decodeS in Hy.
      destruct Hy as [[p0 [Hp0 ->]] | [Hy E]].
      + apply mem_unembed_real, Hsub0; exact Hp0.
      + apply Hsub' in Hy; apply C.PackageSet.union_spec in Hy.
        destruct Hy as [Hy | Hy].
        * destruct y as [o u]; apply reduceReal_recog in Hy.
          unfold recogName in E; cbn [fst] in E; rewrite Hy in E.
          discriminate E.
        * apply mem_carriedRealC in Hy; exact (proj1 Hy).
    - rewrite Hr; apply mem_decodeS; left; exists (rootOf J).
      split; [exact Hroot0 | reflexivity].
    - intros p Hp n ws Hd.
      assert (HpSW := Hp); apply mem_decodeS in Hp.
      destruct (isOrig (rootOf J) (fst p) && isOrig (rootOf J) n) eqn:Eo.
      + apply andb_true_iff in Eo; destruct Eo as [Ep En].
        destruct (isOrig_name _ _ En) as [m ->].
        destruct Hp as [[p0 [Hp0 ->]] | [_ Hp]];
          [| rewrite (recog_orig _ _ Ep) in Hp; discriminate Hp].
        assert (Hd0 : Source.DependencyRel.In (p0, (m, unembedVS ws))
                        (inst_deps (unembed J)))
          by (apply mem_unembed_deps; exists ws; auto).
        destruct (Hpc0 _ Hp0 _ _ Hd0) as [u [Hu [HuS Hpi]]].
        exists u; split; [apply mem_unembedVS; exact Hu |].
        split; [apply mem_decodeS; left; exists (m, u); auto |].
        apply W.ParentRel.union_spec; left; apply mem_embPi.
        exists (m, u), p0; auto.
      + destruct (shape_deps _ Sh _ _ _ Hd Eo) as [Hy [Hsrc _]].
        assert (HpS : C.PackageSet.In (toCore p) S').
        { destruct Hp as [[p0 [Hp0 ->]] | [Hp _]]; [| exact Hp].
          rewrite isOrig_embed in Hsrc.
          destruct p0 as [a b]; apply mem_visibilityResolution in Hp0.
          destruct Hp0 as [_ [q [Hq Ho]]].
          rewrite (sole_origin _ _ Hsrc Hq) in Ho; exact Ho. }
        assert (Hdc : C.DependencyRel.In (toCore p, (n, toCVS ws))
                        (C.DependencyRel.union (reduceDeps (unembed J))
                           (carriedDepsC J))).
        { apply C.DependencyRel.union_spec; right.
          apply mem_carriedDepsC; exists ws; auto. }
        destruct (Hdc' _ HpS _ _ Hdc) as [u [Hu HuS]].
        assert (HuW : W.PackageSet.In (n, u) SW)
          by (apply mem_decodeS; right; split; [exact HuS | exact Hy]).
        exists u; split; [apply mem_toCVS; exact Hu |].
        split; [exact HuW |].
        apply W.ParentRel.union_spec; right; apply mem_carriedParents.
        exists ws; cbn [fst snd].
        split; [exact Hd | split; [exact Eo | split; [exact HpSW |]]].
        split; [apply mem_toCVS; exact Hu | exact HuW].
    - intros n v v' p H1 H2.
      apply W.ParentRel.union_spec in H1, H2.
      destruct H1 as [H1 | H1]; destruct H2 as [H2 | H2].
      + apply mem_embPi in H1, H2.
        destruct H1 as (c0 & p0 & H1 & E1); destruct H2 as (c1 & p1 & H2 & E2).
        assert (Ec0 := f_equal fst E1); assert (Ep0 := f_equal snd E1).
        assert (Ec1 := f_equal fst E2); assert (Ep1 := f_equal snd E2).
        cbn [fst snd] in Ec0, Ep0, Ec1, Ep1.
        rewrite Ep0 in Ep1; apply embedPkg_inj in Ep1; subst p1.
        apply embed_eq in Ec0, Ec1.
        destruct Ec0 as [Ec0 ->]; destruct Ec1 as [Ec1 ->].
        rewrite Ec0 in Ec1; injection Ec1 as Em.
        destruct c0 as [m0 w0], c1 as [m1 w1]; cbn [fst snd] in *; subst.
        exact (Hpif0 _ _ _ _ H1 H2).
      + exfalso; apply mem_embPi in H1; destruct H1 as (c0 & p0 & _ & E1).
        assert (Ec0 := f_equal fst E1); cbn [fst] in Ec0.
        apply embed_eq in Ec0; destruct Ec0 as [Ec0 _].
        apply mem_carriedParents in H2.
        destruct H2 as (ws & Hd & E & _); cbn [fst] in Hd, E.
        destruct (shape_deps _ Sh _ _ _ Hd E) as [Hy _].
        rewrite Ec0, recog_occ_root in Hy; discriminate Hy.
      + exfalso; apply mem_embPi in H2; destruct H2 as (c0 & p0 & _ & E1).
        assert (Ec0 := f_equal fst E1); cbn [fst] in Ec0.
        apply embed_eq in Ec0; destruct Ec0 as [Ec0 _].
        apply mem_carriedParents in H1.
        destruct H1 as (ws & Hd & E & _); cbn [fst] in Hd, E.
        destruct (shape_deps _ Sh _ _ _ Hd E) as [Hy _].
        rewrite Ec0, recog_occ_root in Hy; discriminate Hy.
      + apply mem_carriedParents in H1, H2.
        destruct H1 as (ws1 & Hd1 & E1 & _ & _ & Hc1).
        destruct H2 as (ws2 & Hd2 & E2 & _ & _ & Hc2).
        cbn [fst] in Hd1, E1.
        destruct (shape_deps _ Sh _ _ _ Hd1 E1) as [Hy _].
        exact (Hvu' n v v' (Hcar _ Hc1 Hy) (Hcar _ Hc2 Hy)).
    - intros n v v' _ _ E; exact E.
    - intros c p H; apply W.ParentRel.union_spec in H.
      destruct H as [H | H].
      + apply mem_embPi in H; destruct H as (c0 & p0 & H & E).
        assert (Ec := f_equal fst E); assert (Ep := f_equal snd E).
        cbn [fst snd] in Ec, Ep; subst c p.
        destruct (Hps0 _ _ H) as [Hc Hp].
        split; apply mem_decodeS; left; eauto.
      + apply mem_carriedParents in H.
        destruct H as (_ & _ & _ & Hp & _ & Hc); auto.
    - intros p Hp n v v' H1 H2.
      destruct (isOrig (rootOf J) n) eqn:En.
      + destruct (Hcls _ _ Hp H1) as [(p0 & z0 & Ep & Ez & Hin) | [_ Hy]];
          [| cbn [fst] in Hy; rewrite (recog_orig _ _ En) in Hy;
             discriminate Hy].
        destruct (Hcls _ _ Hp H2) as [(p1 & z1 & Ep1 & Ez1 & Hin1) | [_ Hy]];
          [| cbn [fst] in Hy; rewrite (recog_orig _ _ En) in Hy;
             discriminate Hy].
        rewrite Ep in Ep1; apply embedPkg_inj in Ep1; subst p1.
        apply embed_eq in Ez, Ez1.
        destruct Ez as [Ez ->]; destruct Ez1 as [Ez1 ->].
        rewrite Ez in Ez1; injection Ez1 as Em.
        destruct z0 as [m0 w0], z1 as [m1 w1]; cbn [fst snd] in *; subst.
        assert (Hp0 : PackageSet.In p0 (visibilityResolution (unembed J) S')).
        { apply mem_decodeS in Hp.
          destruct Hp as [[p2 [Hp2 E]] | [_ Hp]].
          - apply embedPkg_inj in E; subst p2; exact Hp2.
          - rewrite recog_embed in Hp; discriminate Hp. }
        exact (Hvv0 _ Hp0 _ _ _ Hin Hin1).
      + destruct (Hcls _ _ Hp H1) as [(p0 & z0 & _ & Ez & _) | [Hs1 _]].
        { exfalso; assert (Ho := isOrig_embed (rootOf J) z0).
          rewrite <- Ez in Ho; cbn [fst] in Ho; congruence. }
        destruct (Hcls _ _ Hp H2) as [(p0 & z0 & _ & Ez & _) | [Hs2 _]].
        { exfalso; assert (Ho := isOrig_embed (rootOf J) z0).
          rewrite <- Ez in Ho; cbn [fst] in Ho; congruence. }
        exact (Hvu' n v v' Hs1 Hs2).
  Qed.

  (* From K to the core instance: they agree where K makes a package
     real. *)

  Definition DeadIn (A : C.Inst) (x : C.Package.t) : Prop :=
    exists o ws, C.DependencyRel.In (x, (o, ws)) (C.inst_deps A) /\
      forall u, C.VSet.In u ws -> ~ C.PackageSet.In (o, u) (C.inst_real A).

  (* Each of B's edges from x is implied by one of A's. *)
  Definition Meets (A B : C.Inst) (x : C.Package.t) : Prop :=
    forall o ws, C.DependencyRel.In (x, (o, ws)) (C.inst_deps B) ->
      exists ws', C.DependencyRel.In (x, (o, ws')) (C.inst_deps A) /\
        forall u, C.VSet.In u ws' -> C.PackageSet.In (o, u) (C.inst_real A) ->
          C.VSet.In u ws /\ C.PackageSet.In (o, u) (C.inst_real B).

  Definition CoherentS (K I' : C.Inst) : Prop :=
    C.inst_root I' = C.inst_root K /\
    forall x, C.PackageSet.In x (C.inst_real K) ->
      DeadIn K x \/ (C.PackageSet.In x (C.inst_real I') /\ Meets K I' x).

  Definition CoherentC (K I' : C.Inst) : Prop :=
    C.inst_root I' = C.inst_root K /\
    (C.PackageSet.In (C.inst_root K) (C.inst_real I') ->
     C.PackageSet.In (C.inst_root K) (C.inst_real K)) /\
    forall x, C.PackageSet.In x (C.inst_real K) ->
      C.PackageSet.In x (C.inst_real I') -> Meets I' K x \/ DeadIn I' x.

  Definition Coherent (K I' : C.Inst) : Prop :=
    CoherentS K I' /\ CoherentC K I'.

  Lemma transfer_sound : forall K I' E, CoherentS K I' ->
      C.IsResolution K E -> C.IsResolution I' E.
  Proof.
    intros K I' E [Hrt Hx] [Hsub Hr Hdc Hvu].
    assert (Hlive : forall x, C.PackageSet.In x E -> ~ DeadIn K x).
    { intros x HxE (o & ws & Hd & Hn).
      destruct (Hdc _ HxE _ _ Hd) as [u [Hu HuE]].
      exact (Hn u Hu (Hsub _ HuE)). }
    constructor.
    - intros x HxE; destruct (Hx _ (Hsub _ HxE)) as [Hd | [H _]];
        [destruct (Hlive _ HxE Hd) | exact H].
    - rewrite Hrt; exact Hr.
    - intros x HxE o ws Hd.
      destruct (Hx _ (Hsub _ HxE)) as [Hdd | [_ Hm]];
        [destruct (Hlive _ HxE Hdd) |].
      destruct (Hm _ _ Hd) as [ws' [Hd' Hw]].
      destruct (Hdc _ HxE _ _ Hd') as [u [Hu HuE]].
      exists u; split; [exact (proj1 (Hw _ Hu (Hsub _ HuE))) | exact HuE].
    - exact Hvu.
  Qed.

  Lemma transfer_complete : forall K I' S', CoherentC K I' ->
      C.IsResolution I' S' ->
      C.IsResolution K (C.PackageSet.inter S' (C.inst_real K)).
  Proof.
    intros K I' S' [Hrt [Hrr Hx]] [Hsub Hr Hdc Hvu].
    constructor.
    - intros x H; apply C.PackageSet.inter_spec in H; exact (proj2 H).
    - rewrite <- Hrt; apply C.PackageSet.inter_spec; split; [exact Hr |].
      rewrite Hrt in Hr |- *; apply Hrr, Hsub; exact Hr.
    - intros x H o ws Hd; apply C.PackageSet.inter_spec in H.
      destruct H as [HxS HxK].
      destruct (Hx _ HxK (Hsub _ HxS)) as [Hm | (o' & ws' & Hd' & Hn)].
      + destruct (Hm _ _ Hd) as [ws' [Hd' Hw]].
        destruct (Hdc _ HxS _ _ Hd') as [u [Hu HuS]].
        destruct (Hw _ Hu (Hsub _ HuS)) as [Hu' HuK].
        exists u; split; [exact Hu' |].
        apply C.PackageSet.inter_spec; auto.
      + destruct (Hdc _ HxS _ _ Hd') as [u [Hu HuS]].
        destruct (Hn _ Hu (Hsub _ HuS)).
    - intros n v v' H1 H2; apply C.PackageSet.inter_spec in H1, H2.
      exact (Hvu _ _ _ (proj1 H1) (proj1 H2)).
  Qed.

  Lemma decodeS_cut : forall J S' X,
      C.PackageSet.Subset (reduceReal (unembed J)) X ->
      (forall y, C.PackageSet.In y S' -> recogName J (fst y) = false ->
         C.PackageSet.In y X) ->
      decodeS J (C.PackageSet.inter S' X) = decodeS J S'.
  Proof.
    intros J S' X Hx Hc; unfold decodeS; rewrite (vis_inter _ _ _ Hx).
    f_equal; apply W.PackageSet.ext; intro y.
    rewrite !SOcw.mem_filterMap; split; intros [q [Hq Hf]]; exists q;
      (split; [| exact Hf]).
    - apply C.PackageSet.inter_spec in Hq; exact (proj1 Hq).
    - apply C.PackageSet.inter_spec; split; [exact Hq |].
      destruct (recogName J (fst q)) eqn:E; [discriminate Hf |].
      exact (Hc _ Hq E).
  Qed.

  Lemma decodeW_cut : forall J S' X,
      C.PackageSet.Subset (reduceReal (unembed J)) X ->
      (forall y, C.PackageSet.In y S' -> recogName J (fst y) = false ->
         C.PackageSet.In y X) ->
      decodeW J (C.PackageSet.inter S' X) = decodeW J S'.
  Proof.
    intros J S' X Hx Hc; unfold decodeW.
    rewrite (decodeS_cut _ _ _ Hx Hc), (parents_inter _ _ _ Hx).
    reflexivity.
  Qed.

  (* The lift: lift_0 is the original part; every core package it
     does not recognise is carried, with every edge from such a package,
     and every edge from an original package to such a name when the root
     is the sole origin.  Carried edges are public. *)

  Definition carriedEdge (I0 : Inst) (e : C.DependencyElt.t) : bool :=
    negb (recogI I0 (fst (snd e))) &&
    (negb (recogI I0 (fst (fst e))) ||
     (isOrig (inst_root I0) (fst (fst e)) && Lifting.soleOriginb I0)).

  Module SOcwd := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.
  Module SOcwu := SetOps C.DependencyElt W.PublicDependencyElt
    C.DependencyRel W.PublicDependencyRel.

  Definition liftW (I0 : Inst) (I' : C.Inst) : W.Inst :=
    W.MkInst
      (W.PackageSet.union (embS (inst_root I0) (inst_real I0))
         (SOcw.filterMap (fun q =>
             if recogI I0 (fst q) then None else Some (fromCore q))
            (C.inst_real I')))
      (W.Source.DependencyRel.union (embDeps (inst_root I0) (inst_deps I0))
         (SOcwd.filterMap (fun e =>
             if carriedEdge I0 e
             then Some (fromCore (fst e), (fst (snd e), toWVS (snd (snd e))))
             else None) (C.inst_deps I')))
      (W.PublicDependencyRel.union (embPub (inst_root I0) (inst_pub I0))
         (SOcwu.filterMap (fun e =>
             if carriedEdge I0 e then Some (fromCore (fst e), fst (snd e))
             else None) (C.inst_deps I')))
      (embedPkg (inst_root I0) (inst_root I0)).

  (* What lift_0 reads, cut to the reduction's local shape: an
     Occurrence at x or at a package real at x, an Agreement whose
     Intermediate at x is real, and an Occurrence-to-Intermediate edge
     whose names agree.  On a reduction output it cuts nothing. *)
  Module VEqb := UOTEqb V.
  Definition okPkg (x : Package.t) (R' : C.PackageSet.t)
      (D' : C.DependencyRel.t) (p : C.Package.t) : bool :=
    match p with
    | (Name.Occurrence n q, v) =>
        PackageEqb.eqb q x ||
        (C.PackageSet.mem (Name.Occurrence (fst q) x, snd q) R' &&
         C.DependencyRel.mem ((Name.Occurrence (fst q) x, snd q),
                              (Name.Occurrence (fst q) q,
                               C.VSet.singleton (snd q))) D')
    | (Name.Agreement n v m, u) =>
        C.PackageSet.mem (Name.Intermediate n v m x, u) R'
    | _ => true
    end.

  Definition okEdge (e : C.DependencyElt.t) : bool :=
    match e with
    | ((Name.Occurrence n q, v), (Name.Intermediate n' v' _ q', _)) =>
        Lifting.NEqb.eqb n n' && VEqb.eqb v v' && PackageEqb.eqb q q'
    | _ => true
    end.

  Definition filt (x : Package.t) (I' : C.Inst) : C.Inst :=
    C.MkInst (C.PackageSet.filter (okPkg x (C.inst_real I') (C.inst_deps I'))
                (C.inst_real I'))
      (C.DependencyRel.filter okEdge (C.inst_deps I')) (C.inst_root I').

  Definition recog0 (x : Package.t) (I' : C.Inst) : Inst :=
    Lifting.lift x (filt x I').

  Definition lift (x : Package.t) (I' : C.Inst) : W.Inst :=
    liftW (recog0 x I') I'.

  Lemma root_origin' : forall I, PackageSet.In (inst_root I) (origins I).
  Proof. intro I; apply mem_origins; left; reflexivity. Qed.

  Lemma filt_reduce : forall I, filt (inst_root I) (reduce I) = reduce I.
  Proof.
    intro I; unfold filt, reduce; cbn [C.inst_real C.inst_deps C.inst_root].
    f_equal.
    - apply C.PackageSet.ext; intro p; rewrite C.PackageSet.filter_spec'.
      split; [intros [H _]; exact H | intro H; split; [exact H |]].
      assert (H' := H); apply mem_reduceReal in H'.
      destruct H' as [n v q HR Hq | n v m vs q u HD Hq Hu
                     | n v m vs u HD Hu]; cbn [okPkg]; [| reflexivity |].
      + apply orb_true_iff.
        destruct (Package.eq_dec q (inst_root I)) as [-> | Hne];
          [left; apply PackageEqb.eqb_refl | right].
        apply mem_origins in Hq; destruct Hq as [E | [HqR Hpr]];
          [contradiction |].
        apply andb_true_iff; split.
        * apply C.PackageSet.mem_spec, mem_reduceReal.
          destruct q as [a b]; constructor; [exact HqR | apply root_origin'].
        * apply C.DependencyRel.mem_spec, mem_reduceDeps.
          destruct q as [a b]; cbn [fst snd].
          apply DepsSelf; [exact HqR | apply root_origin' | exact Hpr |].
          intro E; apply Hne; symmetry; exact E.
      + apply C.PackageSet.mem_spec, mem_reduceReal.
        econstructor; [exact HD | apply root_origin' | exact Hu].
    - apply C.DependencyRel.ext; intro e;
        rewrite C.DependencyRel.filter_spec'.
      split; [intros [H _]; exact H | intro H; split; [exact H |]].
      apply mem_reduceDeps in H.
      destruct H; cbn [okEdge]; try reflexivity.
      rewrite Lifting.NEqb.eqb_refl, VEqb.eqb_refl, PackageEqb.eqb_refl.
      reflexivity.
  Qed.

  Lemma rootOf_liftW : forall I0 I', rootOf (liftW I0 I') = inst_root I0.
  Proof. reflexivity. Qed.

  Lemma mem_liftW_real : forall I0 I' p,
      W.PackageSet.In p (W.inst_real (liftW I0 I')) <->
      (exists p0, PackageSet.In p0 (inst_real I0) /\
                  p = embedPkg (inst_root I0) p0) \/
      (C.PackageSet.In (toCore p) (C.inst_real I') /\
       recogI I0 (fst p) = false).
  Proof.
    intros I0 I' p; cbn [liftW W.inst_real].
    rewrite W.PackageSet.union_spec, mem_embS', SOcw.mem_filterMap.
    apply or_iff_compat_l; split.
    - intros [q [Hq Hf]]; destruct (recogI I0 (fst q)) eqn:E;
        [discriminate Hf |].
      injection Hf as <-; auto.
    - intros [Hq E]; exists (toCore p); split; [exact Hq |].
      change (fst (toCore p)) with (fst p); rewrite E; reflexivity.
  Qed.

  Lemma mem_liftW_deps : forall I0 I' p y ws,
      W.Source.DependencyRel.In (p, (y, ws)) (W.inst_deps (liftW I0 I')) <->
      (exists p0 m vs, Source.DependencyRel.In (p0, (m, vs)) (inst_deps I0) /\
         p = embedPkg (inst_root I0) p0 /\
         y = Name.Occurrence m (inst_root I0) /\ ws = embedVSW vs) \/
      (exists ws', C.DependencyRel.In (toCore p, (y, ws')) (C.inst_deps I') /\
         carriedEdge I0 (toCore p, (y, ws')) = true /\ ws = toWVS ws').
  Proof.
    intros I0 I' p y ws; cbn [liftW W.inst_deps].
    rewrite W.Source.DependencyRel.union_spec; unfold embDeps.
    rewrite SOd.mem_map, SOcwd.mem_filterMap; split.
    - intros [[[p0 [m vs]] [H E]] | [e [He Hf]]].
      + cbn beta iota in E; injection E as -> -> ->; left.
        exists p0, m, vs; auto.
      + destruct (carriedEdge I0 e) eqn:Ec; [| discriminate Hf].
        injection Hf as E1 E2 E3; right; exists (snd (snd e)).
        destruct e as [x [o ws']]; cbn [fst snd] in *; subst.
        auto.
    - intros [(p0 & m & vs & H & -> & -> & ->) | (ws' & H & Ec & ->)].
      + left; exists (p0, (m, vs)); auto.
      + right; exists (toCore p, (y, ws')); split; [exact H |].
        rewrite Ec; reflexivity.
  Qed.

  Lemma mem_liftW_pub : forall I0 I' p y,
      W.PublicDependencyRel.In (p, y) (W.inst_pub (liftW I0 I')) <->
      (exists p0 m, PublicDependencyRel.In (p0, m) (inst_pub I0) /\
         p = embedPkg (inst_root I0) p0 /\
         y = Name.Occurrence m (inst_root I0)) \/
      (exists ws', C.DependencyRel.In (toCore p, (y, ws')) (C.inst_deps I') /\
         carriedEdge I0 (toCore p, (y, ws')) = true).
  Proof.
    intros I0 I' p y; cbn [liftW W.inst_pub].
    rewrite W.PublicDependencyRel.union_spec; unfold embPub.
    rewrite SOu.mem_map, SOcwu.mem_filterMap; split.
    - intros [[[p0 m] [H E]] | [e [He Hf]]].
      + cbn beta iota in E; injection E as -> ->; left.
        exists p0, m; auto.
      + destruct (carriedEdge I0 e) eqn:Ec; [| discriminate Hf].
        injection Hf as E1 E2; right; exists (snd (snd e)).
        destruct e as [x [o ws']]; cbn [fst snd] in *; subst.
        auto.
    - intros [(p0 & m & H & -> & ->) | (ws' & H & Ec)].
      + left; exists (p0, m); auto.
      + right; exists (toCore p, (y, ws')); split; [exact H |].
        rewrite Ec; reflexivity.
  Qed.

  Lemma carriedEdge_target : forall I0 e,
      carriedEdge I0 e = true -> recogI I0 (fst (snd e)) = false.
  Proof.
    intros I0 e H; unfold carriedEdge in H.
    apply andb_true_iff in H; apply negb_true_iff; exact (proj1 H).
  Qed.

  Lemma unembed_liftW : forall I0 I', unembed (liftW I0 I') = I0.
  Proof.
    intros I0 I'.
    transitivity (MkInst (inst_real (unembed (liftW I0 I')))
                    (inst_deps (unembed (liftW I0 I')))
                    (inst_pub (unembed (liftW I0 I')))
                    (inst_root (unembed (liftW I0 I'))));
      [reflexivity |].
    destruct I0 as [R D P r]; f_equal.
    - apply PackageSet.ext; intro p0; rewrite mem_unembed_real.
      rewrite rootOf_liftW, mem_liftW_real; cbn [inst_real inst_root].
      split.
      + intros [(p1 & H & E) | [_ E]].
        * apply embedPkg_inj in E; subst; exact H.
        * exfalso; unfold embedPkg in E; cbn [fst] in E.
          rewrite (recogI_root (MkInst R D P r)) in E; discriminate E.
      + intro H; left; exists p0; auto.
    - apply Source.DependencyRel.ext; intros [p0 [m vs]].
      rewrite mem_unembed_deps, rootOf_liftW; cbn [inst_deps inst_root].
      split.
      + intros [ws [H ->]]; apply mem_liftW_deps in H.
        destruct H as [(p1 & m1 & vs1 & H & E1 & E2 & ->) | (ws' & _ & Ec & _)].
        * apply embedPkg_inj in E1; injection E2 as <-; subst.
          rewrite unembedVS_embedVSW; exact H.
        * exfalso; apply carriedEdge_target in Ec; cbn [fst snd] in Ec.
          rewrite (recogI_root (MkInst R D P r)) in Ec; discriminate Ec.
      + intro H; exists (embedVSW vs); split; [| symmetry;
          apply unembedVS_embedVSW].
        apply mem_liftW_deps; left; exists p0, m, vs; auto.
    - apply PublicDependencyRel.ext; intros [p0 m].
      rewrite mem_unembed_pub, rootOf_liftW; cbn [inst_pub inst_root].
      split.
      + intro H; apply mem_liftW_pub in H.
        destruct H as [(p1 & m1 & H & E1 & E2) | (ws' & _ & Ec)].
        * apply embedPkg_inj in E1; injection E2 as <-; subst; exact H.
        * exfalso; apply carriedEdge_target in Ec; cbn [fst snd] in Ec.
          rewrite (recogI_root (MkInst R D P r)) in Ec; discriminate Ec.
      + intro H; apply mem_liftW_pub; left; exists p0, m; auto.
  Qed.

  Lemma shape_liftW : forall I0 I', Shape (liftW I0 I').
  Proof.
    intros I0 I'; constructor; unfold recogName;
      rewrite ?unembed_liftW, ?rootOf_liftW.
    - reflexivity.
    - intros p Hp E; apply mem_liftW_real in Hp.
      destruct Hp as [(p0 & _ & ->) | [_ H]]; [| exact H].
      rewrite isOrig_embed in E; discriminate E.
    - intros p y ws Hd E; apply mem_liftW_deps in Hd.
      destruct Hd as [(p0 & m & vs & _ & -> & -> & _) | (ws' & Hd & Ec & ->)].
      + rewrite isOrig_embed in E; cbn [isOrig] in E.
        rewrite PackageEqb.eqb_refl in E; discriminate E.
      + assert (Ec' := Ec); unfold carriedEdge in Ec'.
        apply andb_true_iff in Ec'; destruct Ec' as [Ht Hs].
        cbn [fst snd] in Ht, Hs; apply negb_true_iff in Ht.
        split; [exact Ht |]; split.
        * change (fst (toCore p)) with (fst p) in Hs.
          destruct (isOrig (inst_root I0) (fst p)) eqn:Ep.
          -- rewrite (recogI_orig _ _ Ep) in Hs; cbn [negb orb andb] in Hs.
             exact Hs.
          -- rewrite orb_false_r in Hs; apply negb_true_iff in Hs; exact Hs.
        * apply mem_liftW_pub; right; exists ws'; auto.
  Qed.

  (* The normal form reduces to I's reduction. *)

  Lemma normalDeps_exact : forall I p m vs, Lifting.exactb I p m = true ->
      Source.DependencyRel.In (p, (m, vs)) (Lifting.normalDeps I) <->
      Source.DependencyRel.In (p, (m, vs)) (inst_deps I).
  Proof.
    intros I p m vs He; rewrite Lifting.mem_normalDeps, He; split.
    - intros [[H _] | [_ [E _]]]; [exact H | discriminate E].
    - intro H; left; auto.
  Qed.

  Lemma origin_exact : forall I q m, PackageSet.In q (origins I) ->
      Lifting.exactb I q m = true.
  Proof.
    intros I q m Hq; apply Lifting.exactb_iff; apply mem_origins in Hq.
    destruct Hq as [-> | [HR _]]; [right; left; reflexivity | left; exact HR].
  Qed.

  Lemma carried_exact : forall I q p m, PackageSet.In q (origins I) ->
      Carried (inst_pub I) q p m -> Lifting.exactb I p m = true.
  Proof.
    intros I q p m Hq [H | ->]; [| exact (origin_exact I q m Hq)].
    apply Lifting.exactb_iff; right; right; exact H.
  Qed.

  Lemma carried_exact_normal : forall I q p m,
      PackageSet.In q (origins I) ->
      Carried (Lifting.normalPub I) q p m -> Lifting.exactb I p m = true.
  Proof.
    intros I q p m Hq [H | ->]; [| exact (origin_exact I q m Hq)].
    apply Lifting.mem_normalPub in H; destruct H as [_ [H | [_ ->]]];
      apply Lifting.exactb_iff; [right; right; exact H | right; left;
                                 reflexivity].
  Qed.

  Lemma priv_normal_root : forall I,
      Lifting.soleOriginb I = false ->
      Priv (Lifting.normalDeps I) (Lifting.normalPub I) (inst_root I) <->
      Priv (inst_deps I) (inst_pub I) (inst_root I).
  Proof.
    intros I Hs; unfold Priv.
    assert (He : forall m, Lifting.exactb I (inst_root I) m = true)
      by (intro m; apply Lifting.exactb_iff; right; left; reflexivity).
    split; intros [m [vs [HD Hn]]]; exists m, vs.
    - apply (normalDeps_exact _ _ _ _ (He m)) in HD.
      split; [exact HD |]; intro Hp; apply Hn, Lifting.mem_normalPub.
      split; [exists vs; exact HD | left; exact Hp].
    - split; [apply (normalDeps_exact _ _ _ _ (He m)); exact HD |].
      intro Hp; apply Lifting.mem_normalPub in Hp.
      destruct Hp as [_ [Hp | [Hs' _]]]; [exact (Hn Hp) | congruence].
  Qed.

  Lemma priv_normal_any : forall I p q,
      PackageSet.In p (inst_real I) -> PackageSet.In q (origins I) ->
      q <> p ->
      Priv (Lifting.normalDeps I) (Lifting.normalPub I) p <->
      Priv (inst_deps I) (inst_pub I) p.
  Proof.
    intros I p q HR Hq Hne.
    destruct (Package.eq_dec p (inst_root I)) as [-> | Hpr];
      [| exact (Lifting.priv_normal I p HR Hpr)].
    apply priv_normal_root.
    destruct (Lifting.soleOriginb I) eqn:Hs; [| reflexivity].
    exfalso; exact (Hne (sole_origin I q Hs Hq)).
  Qed.

  Lemma normalDeps_has_u : forall I p m vs u,
      Source.DependencyRel.In (p, (m, vs)) (inst_deps I) -> VSet.In u vs ->
      exists vs', Source.DependencyRel.In (p, (m, vs'))
                    (Lifting.normalDeps I) /\ VSet.In u vs'.
  Proof.
    intros I p m vs u HD Hu.
    destruct (Lifting.exactb I p m) eqn:He.
    - exists vs; split; [apply (normalDeps_exact _ _ _ _ He); exact HD
                        | exact Hu].
    - exists (Locality.depRange (inst_deps I) p m); split;
        [| apply Locality.mem_depRange; exists vs; auto].
      apply Lifting.mem_normalDeps; right.
      split; [exists vs; exact HD | split; [exact He | split; [|
        reflexivity]]].
      apply Bool.not_true_iff_false; rewrite VSet.is_empty_spec.
      intro Hemp; apply (Hemp u), Locality.mem_depRange; exists vs; auto.
  Qed.

  Lemma normalDeps_back : forall I p m vs u,
      Source.DependencyRel.In (p, (m, vs)) (Lifting.normalDeps I) ->
      VSet.In u vs ->
      exists vs', Source.DependencyRel.In (p, (m, vs')) (inst_deps I) /\
        VSet.In u vs'.
  Proof.
    intros I p m vs u H Hu; apply Lifting.mem_normalDeps in H.
    destruct H as [[H _] | [_ [_ [_ ->]]]]; [exists vs; auto |].
    apply Locality.mem_depRange in Hu; exact Hu.
  Qed.

  Theorem reduceReal_normal : forall I,
      reduceReal (Lifting.normalForm I) = reduceReal I.
  Proof.
    intro I; apply C.PackageSet.ext; intro x; rewrite !mem_reduceReal.
    split; intro H.
    - destruct H as [n v q HR Hq | n v m vs q u HD Hq Hu
                    | n v m vs u HD Hu];
        cbn [Lifting.normalForm inst_real inst_deps] in *;
        try rewrite origins_normal in Hq.
      + constructor; assumption.
      + destruct (normalDeps_back _ _ _ _ _ HD Hu) as [vs' [HD' Hu']].
        econstructor; eassumption.
      + destruct (normalDeps_back _ _ _ _ _ HD Hu) as [vs' [HD' Hu']].
        econstructor; eassumption.
    - destruct H as [n v q HR Hq | n v m vs q u HD Hq Hu
                    | n v m vs u HD Hu].
      + constructor; [exact HR | rewrite origins_normal; exact Hq].
      + destruct (normalDeps_has_u _ _ _ _ _ HD Hu) as [vs' [HD' Hu']].
        apply (RealIntermediate (Lifting.normalForm I) n v m vs' q u);
          [exact HD' | rewrite origins_normal; exact Hq | exact Hu'].
      + destruct (normalDeps_has_u _ _ _ _ _ HD Hu) as [vs' [HD' Hu']].
        exact (RealAgreement (Lifting.normalForm I) n v m vs' u HD' Hu').
  Qed.

  Theorem reduceDeps_normal : forall I,
      reduceDeps (Lifting.normalForm I) = reduceDeps I.
  Proof.
    intro I; apply C.DependencyRel.ext; intro e; rewrite !mem_reduceDeps.
    split; intro H.
    - destruct H as [n v q HR Hq Hp Hne | n v m vs q HD Hq Hc
                    | n v m vs q u HD Hq Hc Hu | n v m vs q u HD Hq Hc Hu];
        cbn [Lifting.normalForm inst_real inst_deps inst_pub] in *;
        rewrite origins_normal in Hq.
      + apply (priv_normal_any I _ q HR Hq) in Hp; [| exact Hne].
        constructor; assumption.
      + assert (He := carried_exact_normal _ _ _ _ Hq Hc).
        apply (normalDeps_exact _ _ _ _ He) in HD.
        apply (carried_normal I q _ _ _ Hq HD) in Hc.
        constructor; assumption.
      + assert (He := carried_exact_normal _ _ _ _ Hq Hc).
        apply (normalDeps_exact _ _ _ _ He) in HD.
        apply (carried_normal I q _ _ _ Hq HD) in Hc.
        econstructor; eassumption.
      + assert (He := carried_exact_normal _ _ _ _ Hq Hc).
        apply (normalDeps_exact _ _ _ _ He) in HD.
        apply (carried_normal I q _ _ _ Hq HD) in Hc.
        econstructor; eassumption.
    - destruct H as [n v q HR Hq Hp Hne | n v m vs q HD Hq Hc
                    | n v m vs q u HD Hq Hc Hu | n v m vs q u HD Hq Hc Hu];
        [apply (DepsSelf _ n v q) | apply (DepsOccurrenceToIntermediate _ n v m
          vs q) | apply (DepsIntermediateToOccurrence _ n v m vs q u)
        | apply (DepsIntermediateToAgreement _ n v m vs q u)];
        cbn [Lifting.normalForm inst_real inst_deps inst_pub];
        try rewrite origins_normal; try assumption;
        try (apply (normalDeps_exact _ _ _ _ (carried_exact _ _ _ _ Hq Hc));
             exact HD);
        try (apply (carried_normal I q _ _ _ Hq HD); exact Hc).
      apply (priv_normal_any I _ q HR Hq Hne); exact Hp.
  Qed.

  (* Round-Trip: on a reduction output nothing is carried. *)

  Lemma recogI_normal_real : forall I x u,
      C.PackageSet.In (x, u) (reduceReal I) ->
      recogI (Lifting.normalForm I) x = true.
  Proof.
    intros I x u H; assert (Hr := recogName_normal I x u H).
    unfold recogName in Hr; rewrite unembed_embedW in Hr; exact Hr.
  Qed.

  Lemma recogI_normal_target : forall I x o ws,
      C.DependencyRel.In (x, (o, ws)) (reduceDeps I) ->
      recogI (Lifting.normalForm I) o = true.
  Proof.
    intros I x o ws H.
    rewrite <- reduceDeps_normal in H.
    exact (proj2 (reduceDeps_recog _ _ _ _ H)).
  Qed.

  Theorem lift_round_trip : forall I,
      lift (inst_root I) (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intro I; unfold lift, recog0; rewrite filt_reduce,
      Lifting.visibility_lift_round_trip.
    unfold liftW, embedW; cbn [reduce C.inst_real C.inst_deps].
    f_equal.
    - apply W.PackageSet.ext; intro y; rewrite W.PackageSet.union_spec.
      split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
      apply SOcw.mem_filterMap in H; destruct H as [[x u] [Hx Hf]].
      cbn [fst] in Hf; rewrite (recogI_normal_real _ _ _ Hx) in Hf.
      discriminate Hf.
    - apply W.Source.DependencyRel.ext; intro d.
      rewrite W.Source.DependencyRel.union_spec.
      split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
      apply SOcwd.mem_filterMap in H; destruct H as [[x [o ws]] [Hx Hf]].
      destruct (carriedEdge (Lifting.normalForm I) (x, (o, ws))) eqn:Ec;
        [| discriminate Hf].
      apply carriedEdge_target in Ec; cbn [fst snd] in Ec.
      rewrite (recogI_normal_target _ _ _ _ Hx) in Ec; discriminate Ec.
    - apply W.PublicDependencyRel.ext; intro d.
      rewrite W.PublicDependencyRel.union_spec.
      split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
      apply SOcwu.mem_filterMap in H; destruct H as [[x [o ws]] [Hx Hf]].
      destruct (carriedEdge (Lifting.normalForm I) (x, (o, ws))) eqn:Ec;
        [| discriminate Hf].
      apply carriedEdge_target in Ec; cbn [fst snd] in Ec.
      rewrite (recogI_normal_target _ _ _ _ Hx) in Ec; discriminate Ec.
  Qed.

  (* The restriction, and the lift correct under it. *)

  Definition StructuralHyp (x : Package.t) (I' : C.Inst) : Prop :=
    Coherent (coreImage (lift x I')) I'.

  Theorem lift_correct : forall x I', StructuralHyp x I' ->
      Sound (lift x I') I' /\ Complete (lift x I') I'.
  Proof.
    intros x I' [HS HC]; pose proof (shape_liftW (recog0 x I') I')
      as Sh.
    split.
    - intros S pi Hres.
      exact (transfer_sound _ _ _ HS (carry_sound _ Sh _ _ Hres)).
    - intros S' Hres.
      assert (H0 := transfer_complete _ _ _ HC Hres).
      assert (Hw := carry_complete _ Sh _ H0).
      unfold lift in *.
      rewrite (decodeW_cut _ _ (C.inst_real (coreImage
                 (liftW (recog0 x I') I')))) in Hw; [exact Hw | |].
      + intros y Hy; cbn [coreImage C.inst_real].
        apply C.PackageSet.union_spec; left; exact Hy.
      + intros y Hy E; cbn [coreImage C.inst_real].
        apply C.PackageSet.union_spec; right.
        unfold recogName in E; rewrite unembed_liftW in E.
        apply mem_carriedRealC; split.
        * apply mem_liftW_real; right; split;
            [destruct Hres as [Hsub _ _ _]; exact (Hsub _ Hy) | exact E].
        * rewrite rootOf_liftW.
          destruct (isOrig (inst_root (recog0 x I')) (fst y)) eqn:Eo;
            [| reflexivity].
          rewrite (recogI_orig _ _ Eo) in E; discriminate E.
  Qed.

  Lemma coreImage_embedW_real : forall X,
      C.inst_real (coreImage (embedW X)) = reduceReal X.
  Proof.
    intro X; apply C.PackageSet.ext; intro y; cbn [coreImage C.inst_real].
    rewrite C.PackageSet.union_spec, unembed_embedW.
    split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
    apply mem_carriedRealC in H; destruct H as [Hp E].
    cbn [embedW W.inst_real] in Hp; apply mem_embS' in Hp.
    destruct Hp as [p0 [_ Ep]]; unfold fromCore in Ep; rewrite Ep in E.
    rewrite isOrig_embed in E; discriminate E.
  Qed.

  Lemma coreImage_embedW_deps : forall X,
      C.inst_deps (coreImage (embedW X)) = reduceDeps X.
  Proof.
    intro X; apply C.DependencyRel.ext; intros [y [o ws]].
    cbn [coreImage C.inst_deps].
    rewrite C.DependencyRel.union_spec, unembed_embedW.
    split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
    apply mem_carriedDepsC in H; destruct H as [ws' [Hd [E _]]].
    cbn [embedW W.inst_deps] in Hd; unfold embDeps in Hd.
    apply SOd.mem_map in Hd; destruct Hd as [[p0 [m vs]] [_ Ed]].
    cbn beta iota in Ed; injection Ed as Ey Eo _.
    unfold fromCore in Ey; rewrite Ey, Eo, rootOf_embedW, isOrig_embed in E.
    cbn [isOrig andb] in E; rewrite PackageEqb.eqb_refl in E.
    discriminate E.
  Qed.

  Theorem structural_hyp_reduce : forall I,
      StructuralHyp (inst_root I) (reduce I).
  Proof.
    intro I; unfold StructuralHyp; rewrite lift_round_trip.
    assert (Er : C.inst_real (coreImage (embedW (Lifting.normalForm I))) =
                 C.inst_real (reduce I))
      by (rewrite coreImage_embedW_real, reduceReal_normal; reflexivity).
    assert (Ed : C.inst_deps (coreImage (embedW (Lifting.normalForm I))) =
                 C.inst_deps (reduce I))
      by (rewrite coreImage_embedW_deps, reduceDeps_normal; reflexivity).
    assert (Et : C.inst_root (reduce I) =
                 C.inst_root (coreImage (embedW (Lifting.normalForm I))))
      by reflexivity.
    assert (Hm : forall x, Meets (coreImage (embedW (Lifting.normalForm I)))
                             (reduce I) x /\
                           Meets (reduce I)
                             (coreImage (embedW (Lifting.normalForm I))) x).
    { intro x; unfold Meets; rewrite Er, Ed; split;
        intros o ws Hd; exists ws; split; auto. }
    split; [split; [exact Et |] | split; [exact Et | split]].
    - intros x Hx; right; split; [rewrite <- Er; exact Hx | apply Hm].
    - rewrite Er; auto.
    - intros x _ _; left; apply Hm.
  Qed.

  Module AsCarryingLift <: IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip I (_ : AsLift.RoundTripHyp I) :
        lift (AsLift.liftInput I) (AsReduction.reduce I) =
        embedW (AsLift.normalForm I) := lift_round_trip I.
    Definition StructuralHyp := StructuralHyp.
    Definition structural_hyp_reduce I (_ : AsReduction.SoundnessHyp I)
        (_ : AsReduction.CompletenessHyp I) (_ : AsLift.RoundTripHyp I) :
        StructuralHyp (AsLift.liftInput I) (AsReduction.reduce I) :=
      structural_hyp_reduce I.
    Definition lift_correct x I' (_ : Liftable x I') (H : StructuralHyp x I')
        : Sound (lift x I') I' /\ Complete (lift x I') I' :=
      lift_correct x I' H.
  End AsCarryingLift.

  (* StructuralHyp as a boolean, to decide it on examples. *)

  Definition ceqb (a b : C.Package.t) : bool :=
    match C.Package.compare a b with Eq => true | _ => false end.
  Definition neqb (a b : Name.t) : bool :=
    match Name.compare a b with Eq => true | _ => false end.
  Module CPF := UOTCompareFacts C.Package.

  Lemma ceqb_iff : forall a b, ceqb a b = true <-> a = b.
  Proof.
    intros a b; unfold ceqb.
    destruct (C.Package.compare a b) eqn:E.
    - split; [intros _ | reflexivity]; apply CPF.compare_eq_iff; exact E.
    - split; [discriminate | intros <-].
      discriminate (eq_trans (eq_sym E) (proj2 (CPF.compare_eq_iff a a)
                                           eq_refl)).
    - split; [discriminate | intros <-].
      discriminate (eq_trans (eq_sym E) (proj2 (CPF.compare_eq_iff a a)
                                           eq_refl)).
  Qed.

  Lemma neqb_iff : forall a b, neqb a b = true <-> a = b.
  Proof.
    intros a b; unfold neqb; rewrite <- Name.compare_eq_iff.
    destruct (Name.compare a b); split; intro H;
      solve [reflexivity | discriminate H].
  Qed.

  Definition deadb (A : C.Inst) (x : C.Package.t) : bool :=
    existsb (fun '(y, (o, ws)) =>
        ceqb y x &&
        forallb (fun u => negb (C.PackageSet.mem (o, u) (C.inst_real A)))
          (C.VSet.elements ws))
      (C.DependencyRel.elements (C.inst_deps A)).

  Definition meetsb (A B : C.Inst) (x : C.Package.t) : bool :=
    forallb (fun '(y, (o, ws)) =>
        negb (ceqb y x) ||
        existsb (fun '(y', (o', ws')) =>
            ceqb y' x && neqb o' o &&
            forallb (fun u =>
                negb (C.PackageSet.mem (o, u) (C.inst_real A)) ||
                (C.VSet.mem u ws && C.PackageSet.mem (o, u) (C.inst_real B)))
              (C.VSet.elements ws'))
          (C.DependencyRel.elements (C.inst_deps A)))
      (C.DependencyRel.elements (C.inst_deps B)).

  Definition coherentSb (K I' : C.Inst) : bool :=
    ceqb (C.inst_root I') (C.inst_root K) &&
    forallb (fun x => deadb K x ||
        (C.PackageSet.mem x (C.inst_real I') && meetsb K I' x))
      (C.PackageSet.elements (C.inst_real K)).

  Definition coherentCb (K I' : C.Inst) : bool :=
    ceqb (C.inst_root I') (C.inst_root K) &&
    (negb (C.PackageSet.mem (C.inst_root K) (C.inst_real I')) ||
     C.PackageSet.mem (C.inst_root K) (C.inst_real K)) &&
    forallb (fun x => negb (C.PackageSet.mem x (C.inst_real I')) ||
        meetsb I' K x || deadb I' x)
      (C.PackageSet.elements (C.inst_real K)).

  Definition hypb (x : Package.t) (I' : C.Inst) : bool :=
    coherentSb (coreImage (lift x I')) I' &&
    coherentCb (coreImage (lift x I')) I'.

  Lemma deadb_spec : forall A x, deadb A x = true -> DeadIn A x.
  Proof.
    intros A x H; unfold deadb in H; apply existsb_exists in H.
    destruct H as [[y [o ws]] [He Hb]]; cbn beta iota in Hb.
    apply SOcwd.elements_in in He.
    apply andb_true_iff in Hb; destruct Hb as [Hy Hu].
    apply ceqb_iff in Hy; subst y.
    exists o, ws; split; [exact He |].
    intros u Hu' Hr; rewrite forallb_forall in Hu.
    specialize (Hu u (proj2 (SOcwv.elements_in _ _) Hu')); cbn beta in Hu.
    apply negb_true_iff in Hu.
    exact (Bool.eq_true_false_abs _ (proj2 (C.PackageSet.mem_spec _ _) Hr) Hu).
  Qed.

  Lemma meetsb_spec : forall A B x, meetsb A B x = true -> Meets A B x.
  Proof.
    intros A B x H o ws Hd; unfold meetsb in H; rewrite forallb_forall in H.
    specialize (H _ (proj2 (SOcwd.elements_in _ _) Hd)); cbn beta iota in H.
    rewrite (proj2 (ceqb_iff x x) eq_refl) in H; cbn [negb orb] in H.
    apply existsb_exists in H; destruct H as [[y' [o' ws']] [He Hb]].
    cbn beta iota in Hb; apply andb_true_iff in Hb; destruct Hb as [Hb Hu].
    apply andb_true_iff in Hb; destruct Hb as [Hy Ho].
    apply ceqb_iff in Hy; apply neqb_iff in Ho; subst y' o'.
    apply SOcwd.elements_in in He; exists ws'; split; [exact He |].
    intros u Hu' Hr; rewrite forallb_forall in Hu.
    specialize (Hu u (proj2 (SOcwv.elements_in _ _) Hu')); cbn beta in Hu.
    apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
    { apply negb_true_iff in Hu; exfalso.
      exact (Bool.eq_true_false_abs _ (proj2 (C.PackageSet.mem_spec _ _) Hr)
               Hu). }
    apply andb_true_iff in Hu; destruct Hu as [H1 H2].
    split; [apply C.VSet.mem_spec | apply C.PackageSet.mem_spec]; assumption.
  Qed.

  Lemma coherentSb_spec : forall K I', coherentSb K I' = true ->
      CoherentS K I'.
  Proof.
    intros K I' H; unfold coherentSb in H; apply andb_true_iff in H.
    destruct H as [Hr H]; apply ceqb_iff in Hr; split; [exact Hr |].
    intros x Hx; rewrite forallb_forall in H.
    specialize (H x (proj2 (SOcw.elements_in _ _) Hx)).
    apply orb_true_iff in H; destruct H as [H | H];
      [left; apply deadb_spec; exact H | right].
    apply andb_true_iff in H; destruct H as [H1 H2].
    split; [apply C.PackageSet.mem_spec; exact H1 |].
    apply meetsb_spec; exact H2.
  Qed.

  Lemma coherentCb_spec : forall K I', coherentCb K I' = true ->
      CoherentC K I'.
  Proof.
    intros K I' H; unfold coherentCb in H.
    apply andb_true_iff in H; destruct H as [H H3].
    apply andb_true_iff in H; destruct H as [Hr H2].
    apply ceqb_iff in Hr; split; [exact Hr | split].
    - intro Hm; apply C.PackageSet.mem_spec in Hm.
      rewrite Hm in H2; cbn [negb orb] in H2.
      apply C.PackageSet.mem_spec; exact H2.
    - intros x Hx Hx'; rewrite forallb_forall in H3.
      specialize (H3 x (proj2 (SOcw.elements_in _ _) Hx)).
      apply C.PackageSet.mem_spec in Hx'; rewrite Hx' in H3.
      cbn [negb orb] in H3; apply orb_true_iff in H3.
      destruct H3 as [H | H]; [left; apply meetsb_spec | right;
        apply deadb_spec]; exact H.
  Qed.

  Lemma hypb_spec : forall x I', hypb x I' = true -> StructuralHyp x I'.
  Proof.
    intros x I' H; unfold hypb in H; apply andb_true_iff in H.
    split; [apply coherentSb_spec | apply coherentCb_spec]; apply H.
  Qed.

  (* Tools for the liftability of concrete core instances. *)

  Definition removePkg (z : C.Package.t) (K : C.Inst) : C.Inst :=
    C.MkInst (C.PackageSet.remove z (C.inst_real K))
      (C.DependencyRel.filter (fun e => negb (ceqb (fst e) z))
         (C.inst_deps K))
      (C.inst_root K).

  (* Each of B's edges from x is implied by one of A's, on B's real
     packages. *)
  Definition meetsInb (A B : C.Inst) (x : C.Package.t) : bool :=
    forallb (fun '(y, (o, ws)) =>
        negb (ceqb y x) ||
        existsb (fun '(y', (o', ws')) =>
            ceqb y' x && neqb o' o &&
            forallb (fun u =>
                negb (C.PackageSet.mem (o, u) (C.inst_real B)) ||
                C.VSet.mem u ws)
              (C.VSet.elements ws'))
          (C.DependencyRel.elements (C.inst_deps A)))
      (C.DependencyRel.elements (C.inst_deps B)).

  Definition transferb (A B : C.Inst) : bool :=
    forallb (fun x => negb (C.PackageSet.mem x (C.inst_real B)) ||
                      meetsInb A B x)
      (C.PackageSet.elements (C.inst_real A)).

  Lemma res_transfer : forall A B S, C.IsResolution A S ->
      C.PackageSet.Subset S (C.inst_real B) ->
      C.inst_root A = C.inst_root B -> transferb A B = true ->
      C.IsResolution B S.
  Proof.
    intros A B S [Hsub Hr Hdc Hvu] HB Hrt Ht; constructor.
    - exact HB.
    - rewrite <- Hrt; exact Hr.
    - intros x Hx o ws Hd; unfold transferb in Ht.
      rewrite forallb_forall in Ht.
      specialize (Ht x (proj2 (SOcw.elements_in _ _) (Hsub _ Hx))).
      apply orb_true_iff in Ht; destruct Ht as [Ht | Ht].
      { apply negb_true_iff in Ht; exfalso.
        exact (Bool.eq_true_false_abs _
                 (proj2 (C.PackageSet.mem_spec _ _) (HB _ Hx)) Ht). }
      unfold meetsInb in Ht; rewrite forallb_forall in Ht.
      specialize (Ht _ (proj2 (SOcwd.elements_in _ _) Hd)).
      cbn beta iota in Ht; rewrite (proj2 (ceqb_iff x x) eq_refl) in Ht.
      cbn [negb orb] in Ht; apply existsb_exists in Ht.
      destruct Ht as [[y' [o' ws']] [He Hb]]; cbn beta iota in Hb.
      apply andb_true_iff in Hb; destruct Hb as [Hb Hu].
      apply andb_true_iff in Hb; destruct Hb as [Hy Ho].
      apply ceqb_iff in Hy; apply neqb_iff in Ho; subst y' o'.
      apply SOcwd.elements_in in He.
      destruct (Hdc _ Hx _ _ He) as [u [Hu' HuS]].
      exists u; split; [| exact HuS].
      rewrite forallb_forall in Hu.
      specialize (Hu u (proj2 (SOcwv.elements_in _ _) Hu')); cbn beta in Hu.
      apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
      + apply negb_true_iff in Hu; exfalso.
        exact (Bool.eq_true_false_abs _
                 (proj2 (C.PackageSet.mem_spec _ _) (HB _ HuS)) Hu).
      + apply C.VSet.mem_spec; exact Hu.
    - exact Hvu.
  Qed.

  Lemma shape_embedW : forall X, Shape (embedW X).
  Proof.
    intro X; constructor.
    - reflexivity.
    - intros p Hp E; cbn [embedW W.inst_real] in Hp; apply mem_embS' in Hp.
      destruct Hp as [p0 [_ ->]]; rewrite rootOf_embedW, isOrig_embed in E.
      discriminate E.
    - intros p y ws Hd E; cbn [embedW W.inst_deps] in Hd; unfold embDeps in Hd.
      apply SOd.mem_map in Hd; destruct Hd as [[p0 [m vs]] [_ Ed]].
      cbn beta iota in Ed; injection Ed as -> -> ->.
      rewrite rootOf_embedW, isOrig_embed in E; cbn [isOrig andb] in E.
      rewrite PackageEqb.eqb_refl in E; discriminate E.
  Qed.

  (* The image test, with carrying as the fallback: lift_0 when its
     reduction is the core instance, set by set; otherwise only the root
     is original, and every core package and edge outside the root's
     origin is carried as itself.  The root's origin cannot be carried:
     its Occurrence names are original by name, and the reduction's
     encode shows an original to the root only along edges between
     originals.  So W meets an edge into such a name only by the root;
     the edge is dropped when the root meets it, and otherwise its source
     gets an edge no package meets. *)

  Definition imageb (x : Package.t) (I' : C.Inst) : bool :=
    C.PackageSet.equal (reduceReal (Lifting.lift x I')) (C.inst_real I') &&
    C.DependencyRel.equal (reduceDeps (Lifting.lift x I'))
      (C.inst_deps I') &&
    ceqb (embedRoot x) (C.inst_root I').

  Definition rootOnly (x : Package.t) : Inst :=
    MkInst (PackageSet.singleton x) Source.DependencyRel.empty
      PublicDependencyRel.empty x.

  Definition rootMeets (x : Package.t) (y : Name.t) (ws : C.VSet.t) : bool :=
    neqb y (Name.Occurrence (fst x) x) && C.VSet.mem (snd x) ws.

  Definition stopName (x : Package.t) : Name.t :=
    Name.Agreement (fst x) (snd x) (fst x).

  Module SOcc := SetOps C.DependencyElt C.DependencyElt C.DependencyRel
    C.DependencyRel.
  Definition stopEdges (x : Package.t) (D : C.DependencyRel.t) :
      C.DependencyRel.t :=
    SOcc.filterMap (fun '(p, (y, ws)) =>
        if isOrig x y && negb (rootMeets x y ws)
        then Some (p, (stopName x, C.VSet.empty)) else None) D.

  Definition guard (x : Package.t) (I' : C.Inst) : C.Inst :=
    C.MkInst (C.inst_real I')
      (C.DependencyRel.union (C.inst_deps I')
         (stopEdges x (C.inst_deps I')))
      (C.inst_root I').

  Definition carryAll (x : Package.t) (I' : C.Inst) : W.Inst :=
    liftW (rootOnly x) (guard x I').

  Definition liftImage (x : Package.t) (I' : C.Inst) : W.Inst :=
    if imageb x I' then embedW (Lifting.lift x I') else carryAll x I'.

  (* The core instance without the edges the root meets. *)
  Definition dropRoot (x : Package.t) (I' : C.Inst) : C.Inst :=
    C.MkInst (C.inst_real I')
      (C.DependencyRel.filter (fun '(_, (y, ws)) => negb (rootMeets x y ws))
         (C.inst_deps I'))
      (C.inst_root I').

  Definition carryHypb (x : Package.t) (I' : C.Inst) : bool :=
    coherentSb (coreImage (carryAll x I')) (dropRoot x I') &&
    coherentCb (coreImage (carryAll x I')) (dropRoot x I').
  (* On the test's branch the core instance is a reduction output, and
     lift_0 is its normal form. *)

  Lemma image_reduce : forall x I', imageb x I' = true ->
      reduce (Lifting.lift x I') = I'.
  Proof.
    intros x [R' D' r] H; unfold imageb in H.
    cbn [C.inst_real C.inst_deps C.inst_root] in H.
    apply andb_true_iff in H; destruct H as [H Ht].
    apply andb_true_iff in H; destruct H as [Hr Hd].
    apply C.PackageSet.equal_spec in Hr.
    apply C.DependencyRel.equal_spec in Hd.
    apply ceqb_iff in Ht.
    unfold reduce; f_equal;
      [apply C.PackageSet.ext; exact Hr | apply C.DependencyRel.ext; exact Hd
      | exact Ht].
  Qed.

  Lemma image_normal : forall x I', imageb x I' = true ->
      Lifting.normalForm (Lifting.lift x I') = Lifting.lift x I'.
  Proof.
    intros x I' H.
    pose proof (Lifting.visibility_lift_round_trip (Lifting.lift x I')) as E.
    change (inst_root (Lifting.lift x I')) with x in E.
    rewrite (image_reduce _ _ H) in E; symmetry; exact E.
  Qed.

  Theorem image_correct : forall x I', imageb x I' = true ->
      Sound (embedW (Lifting.lift x I')) I' /\
      Complete (embedW (Lifting.lift x I')) I'.
  Proof.
    intros x I' H.
    assert (HK := lift_correct _ _
                    (structural_hyp_reduce (Lifting.lift x I'))).
    rewrite lift_round_trip, (image_normal _ _ H), (image_reduce _ _ H)
      in HK.
    exact HK.
  Qed.

  Lemma imageb_reduce : forall I, imageb (inst_root I) (reduce I) = true.
  Proof.
    intro I; unfold imageb.
    rewrite Lifting.visibility_lift_round_trip, reduceReal_normal,
      reduceDeps_normal.
    cbn [reduce C.inst_real C.inst_deps C.inst_root].
    rewrite (proj2 (C.PackageSet.equal_spec _ _) (fun _ => iff_refl _)),
      (proj2 (C.DependencyRel.equal_spec _ _) (fun _ => iff_refl _)),
      (proj2 (ceqb_iff _ _) eq_refl).
    reflexivity.
  Qed.

  Theorem liftImage_round_trip : forall I,
      liftImage (inst_root I) (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intro I; unfold liftImage.
    rewrite imageb_reduce, Lifting.visibility_lift_round_trip; reflexivity.
  Qed.

  (* The carrying branch. *)

  Lemma res_dropRoot : forall x I' S,
      C.inst_root I' = embedPkg x x ->
      C.IsResolution (dropRoot x I') S -> C.IsResolution I' S.
  Proof.
    intros x I' S Hr [Hsub HrS Hdc Hvu]; constructor;
      cbn [dropRoot C.inst_real C.inst_root C.inst_deps] in *;
      [exact Hsub | exact HrS | | exact Hvu].
    intros p Hp o ws Hd.
    destruct (rootMeets x o ws) eqn:E.
    - unfold rootMeets in E; apply andb_true_iff in E.
      destruct E as [Eo Ew]; apply neqb_iff in Eo; subst o.
      exists (snd x); split; [apply C.VSet.mem_spec; exact Ew |].
      rewrite Hr in HrS; exact HrS.
    - apply (Hdc p Hp o ws); apply C.DependencyRel.filter_spec'.
      split; [exact Hd | cbn beta iota; rewrite E; reflexivity].
  Qed.

  Lemma res_to_dropRoot : forall x I' S,
      C.IsResolution I' S -> C.IsResolution (dropRoot x I') S.
  Proof.
    intros x I' S [Hsub HrS Hdc Hvu]; constructor;
      cbn [dropRoot C.inst_real C.inst_root C.inst_deps];
      [exact Hsub | exact HrS | | exact Hvu].
    intros p Hp o ws Hd; apply C.DependencyRel.filter_spec' in Hd.
    exact (Hdc p Hp o ws (proj1 Hd)).
  Qed.

  (* lift_correct's proof, for any original part. *)
  Theorem liftW_correct : forall I0 I'' I',
      C.inst_real I'' = C.inst_real I' ->
      Coherent (coreImage (liftW I0 I'')) I' ->
      Sound (liftW I0 I'') I' /\ Complete (liftW I0 I'') I'.
  Proof.
    intros I0 I'' I' Er [HS HC]; pose proof (shape_liftW I0 I'') as Sh.
    split.
    - intros S pi Hres.
      exact (transfer_sound _ _ _ HS (carry_sound _ Sh _ _ Hres)).
    - intros S' Hres.
      assert (H0 := transfer_complete _ _ _ HC Hres).
      assert (Hw := carry_complete _ Sh _ H0).
      rewrite (decodeW_cut _ _ (C.inst_real (coreImage (liftW I0 I''))))
        in Hw; [exact Hw | |].
      + intros y Hy; cbn [coreImage C.inst_real].
        apply C.PackageSet.union_spec; left; exact Hy.
      + intros y Hy E; cbn [coreImage C.inst_real].
        apply C.PackageSet.union_spec; right.
        unfold recogName in E; rewrite unembed_liftW in E.
        apply mem_carriedRealC; split.
        * apply mem_liftW_real; right; split; [| exact E].
          rewrite Er; destruct Hres as [Hsub _ _ _]; exact (Hsub _ Hy).
        * rewrite rootOf_liftW.
          destruct (isOrig (inst_root I0) (fst y)) eqn:Eo; [| reflexivity].
          rewrite (recogI_orig _ _ Eo) in E; discriminate E.
  Qed.

  Theorem carry_correct : forall x I',
      Coherent (coreImage (carryAll x I')) (dropRoot x I') ->
      Sound (carryAll x I') I' /\ Complete (carryAll x I') I'.
  Proof.
    intros x I' H.
    assert (Hr : C.inst_root I' = embedPkg x x)
      by (destruct H as [[E _] _]; exact E).
    destruct (liftW_correct (rootOnly x) (guard x I') (dropRoot x I')
                eq_refl H) as [Hs Hc].
    split.
    - intros S pi Hres; exact (res_dropRoot _ _ _ Hr (Hs _ _ Hres)).
    - intros S' Hres; exact (Hc _ (res_to_dropRoot x _ _ Hres)).
  Qed.

  (* The restriction: the core instance passes the image test, or agrees
     with the carried lift's core image, up to the edges the root
     meets. *)
  Definition StructuralHypImage (x : Package.t) (I' : C.Inst) : Prop :=
    imageb x I' = true \/
    Coherent (coreImage (carryAll x I')) (dropRoot x I').

  Theorem liftImage_correct : forall x I', StructuralHypImage x I' ->
      Sound (liftImage x I') I' /\ Complete (liftImage x I') I'.
  Proof.
    intros x I' H; unfold liftImage.
    destruct (imageb x I') eqn:E; [exact (image_correct _ _ E) |].
    destruct H as [H | H]; [congruence | exact (carry_correct _ _ H)].
  Qed.

  Theorem structural_hyp_image_reduce : forall I,
      StructuralHypImage (inst_root I) (reduce I).
  Proof. intro I; left; apply imageb_reduce. Qed.

  Lemma carryHypb_spec : forall x I', carryHypb x I' = true ->
      Coherent (coreImage (carryAll x I')) (dropRoot x I').
  Proof.
    intros x I' H; unfold carryHypb in H; apply andb_true_iff in H.
    split; [apply coherentSb_spec | apply coherentCb_spec]; apply H.
  Qed.

  Module AsCarryingLiftImage <: IsCarryingLift.
    Definition lift := liftImage.
    Definition lift_round_trip I (_ : AsLift.RoundTripHyp I) :
        lift (AsLift.liftInput I) (AsReduction.reduce I) =
        embedW (AsLift.normalForm I) := liftImage_round_trip I.
    Definition StructuralHyp := StructuralHypImage.
    Definition structural_hyp_reduce I (_ : AsReduction.SoundnessHyp I)
        (_ : AsReduction.CompletenessHyp I) (_ : AsLift.RoundTripHyp I) :
        StructuralHyp (AsLift.liftInput I) (AsReduction.reduce I) :=
      structural_hyp_image_reduce I.
    Definition lift_correct x I' (_ : Liftable x I') (H : StructuralHyp x I')
        : Sound (lift x I') I' /\ Complete (lift x I') I' :=
      liftImage_correct x I' H.
  End AsCarryingLiftImage.

  (* Why carrying cannot stand in for recognition: when the root is the
     only original package, no encoding has an Occurrence at the root's
     origin but the root. *)
  Lemma rootOnly_occurrence : forall J x S pi n v, rootOf J = x ->
      (forall c0, W.PackageSet.In (embedPkg x c0) (W.inst_real J) ->
         c0 = x) ->
      W.IsResolution J S pi ->
      C.PackageSet.In (Name.Occurrence n x, v) (encodeW J S pi) ->
      (n, v) = x.
  Proof.
    intros J x S pi n v <- Hx [[Hsub _ _ _ _ Hps] _] H.
    unfold encodeW in H; apply C.PackageSet.union_spec in H.
    destruct H as [H | H].
    - assert (He : forall c0 p0,
                 ParentRel.In (c0, p0) (origPi (rootOf J) pi) ->
                 c0 = rootOf J).
      { intros c0 p0 Hc; apply mem_origPi, Hps in Hc.
        exact (Hx _ (Hsub _ (proj1 Hc))). }
      apply mem_coreResolution in H.
      inversion H as [n' v' q HS Hq Ho Hins | |]; subst.
      clear - Hins He; revert Hins; generalize (n, v); intros y Hy.
      induction Hy as [| n' v' Hc | q n' v' _ _ Hc _];
        [reflexivity | exact (He _ _ Hc) | exact (He _ _ Hc)].
    - apply mem_carriedEnc in H; destruct H as [_ [E _]].
      cbn [fst isOrig] in E; rewrite PackageEqb.eqb_refl in E.
      discriminate E.
  Qed.

  Lemma carryAll_rootOnly : forall x I' c0,
      W.PackageSet.In (embedPkg x c0) (W.inst_real (carryAll x I')) ->
      c0 = x.
  Proof.
    intros x I' c0 Hc; apply mem_liftW_real in Hc.
    destruct Hc as [(p0 & Hp0 & E) | [_ E]].
    - apply embedPkg_inj in E; subst p0.
      apply PackageSet.singleton_spec in Hp0; exact Hp0.
    - rewrite (recogI_orig (rootOnly x) _ (isOrig_embed x c0)) in E.
      discriminate E.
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

(* Examples, decided by membership booleans. *)
Module Examples.
  Module S := NatCarryVis.
  Module Vis := S.Vis.
  Module R := Vis.Reduction.
  Module C := R.Reduced.
  Module W := S.W.

  Definition occ (n : nat) (q : nat * nat) (v : nat) : C.Package.t :=
    (R.Name.Occurrence n q, v).
  Definition itm (n v m : nat) (q : nat * nat) (u : nat) : C.Package.t :=
    (R.Name.Intermediate n v m q, u).
  Definition agr (n v m u : nat) : C.Package.t :=
    (R.Name.Agreement n v m, u).

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  (* W's resolution conditions; granularity is the identity. *)
  Definition wOK (J : W.Inst) (Sl : list W.Package.t)
      (Pl : list (W.Package.t * W.Package.t)) : bool :=
    let SS := W.PackageSet.ofList Sl in
    let P := W.ParentRel.ofList Pl in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    W.PackageSet.mem (W.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && W.VSet.mem (snd q) vs &&
                          W.ParentRel.mem (q, p) P) Sl)
      (W.Source.DependencyRel.elements (W.inst_deps J)) &&
    forallb (fun '((c, p)) => forallb (fun '((c', p')) =>
        negb (S.wpeqb p p' && nameEq (fst c) (fst c')) || S.wpeqb c c') Pl)
      Pl &&
    forallb (fun '((c, p)) =>
        W.PackageSet.mem c SS && W.PackageSet.mem p SS) Pl &&
    forallb (fun p =>
        let X := W.PackageSet.elements (S.subW (W.inst_pub J) P p) in
        forallb (fun a => forallb (fun b =>
            negb (nameEq (fst a) (fst b)) || Nat.eqb (snd a) (snd b)) X) X)
      Sl.

  Definition sameW (J K : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real J) (W.inst_real K) &&
    W.Source.DependencyRel.equal (W.inst_deps J) (W.inst_deps K) &&
    W.PublicDependencyRel.equal (W.inst_pub J) (W.inst_pub K) &&
    S.wpeqb (W.inst_root J) (W.inst_root K).

  Definition vsl (l : list nat) : Vis.VSet.t := Vis.VSet.ofList l.
  Definition cvs (l : list nat) : C.VSet.t := C.VSet.ofList l.
  Definition mkVis Rl Dl Pl r : Vis.Inst :=
    Vis.MkInst (Vis.PackageSet.ofList Rl) (Vis.Source.DependencyRel.ofList Dl)
      (Vis.PublicDependencyRel.ofList Pl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition encL (J : W.Inst) (Sl : list W.Package.t)
      (Pl : list (W.Package.t * W.Package.t)) : C.PackageSet.t :=
    S.encodeW J (W.PackageSet.ofList Sl) (W.ParentRel.ofList Pl).

  Definition r0 : nat * nat := (0, 0).
  Definition p0 : nat * nat := (1, 0).

  (* (a) The reduction of a small instance with a private dependency: the
     root (0,0) needs 1 at 0 and 2 at 1; (1,0) needs 2 at 0, privately.
     The lift recognises all of it and carries nothing. *)
  Definition aI : Vis.Inst :=
    mkVis [(0, 0); (1, 0); (2, 0); (2, 1)]
      [((0, 0), (1, vsl [0])); ((0, 0), (2, vsl [1]));
       ((1, 0), (2, vsl [0]))] [] r0.
  Definition aCore := R.reduce aI.
  Definition aEnc :=
    [occ 0 r0 0; occ 1 r0 0; occ 2 r0 1; occ 1 p0 0; occ 2 p0 0;
     itm 0 0 1 r0 0; itm 0 0 2 r0 1; itm 1 0 2 p0 0;
     agr 0 0 1 0; agr 0 0 2 1; agr 1 0 2 0].
  Definition aW := [occ 0 r0 0; occ 1 r0 0; occ 2 r0 0; occ 2 r0 1].
  Definition aWP := [(occ 1 r0 0, occ 0 r0 0); (occ 2 r0 1, occ 0 r0 0);
                     (occ 2 r0 0, occ 1 r0 0)].
  Example a_lift : sameW (S.lift r0 aCore) (S.embedW aI) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_hyp : S.hypb r0 aCore = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_w : wOK (S.lift r0 aCore) aW aWP = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_core : coreOK aCore aEnc = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_enc : C.PackageSet.equal (encL (S.lift r0 aCore) aW aWP)
    (C.PackageSet.ofList aEnc) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (i) The instance that motivated encoding only visible carried
     packages: the root needs a carried name X at 1 or 2.  The lift
     carries both versions and the root's edge.  W accepts both versions
     with only one a child of the root; the encoding keeps the visible
     one. *)
  Definition xN := R.Name.Intermediate 5 5 5 (5, 5).
  Definition i12 :=
    mkCore [occ 0 r0 0; (xN, 1); (xN, 2)]
      [(occ 0 r0 0, (xN, cvs [1; 2]))] (occ 0 r0 0).
  Example i12_core1 : coreOK i12 [occ 0 r0 0; (xN, 1)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_core2 : coreOK i12 [occ 0 r0 0; (xN, 2)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_core12 : coreOK i12 [occ 0 r0 0; (xN, 1); (xN, 2)] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_hypb : S.hypb r0 i12 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_w : wOK (S.lift r0 i12) [occ 0 r0 0; (xN, 1); (xN, 2)]
    [((xN, 1), occ 0 r0 0)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_enc :
    C.PackageSet.equal
      (encL (S.lift r0 i12) [occ 0 r0 0; (xN, 1); (xN, 2)]
         [((xN, 1), occ 0 r0 0)])
      (C.PackageSet.ofList [occ 0 r0 0; (xN, 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.

  Theorem i12_hyp : S.StructuralHyp r0 i12.
  Proof. apply S.hypb_spec; vm_compute; reflexivity. Qed.

  Theorem i12_correct :
    S.Sound (S.lift r0 i12) i12 /\ S.Complete (S.lift r0 i12) i12.
  Proof. exact (S.lift_correct _ _ i12_hyp). Qed.

  Theorem i12_liftable : S.Liftable r0 i12.
  Proof. exists (S.lift r0 i12); split; [reflexivity | exact i12_correct].
  Qed.

  (* (b) Only Occurrence names, and an edge the reduction never makes:
     (1,10) seen from itself needs 2 at 20 seen from (1,10), directly.
     Both packages are original, so the edge is between recognised
     packages and is not carried; outside StructuralHyp. *)
  Definition b1 : nat * nat := (1, 10).
  Definition bCore :=
    mkCore [occ 1 b1 10; occ 2 b1 20]
      [(occ 1 b1 10, (R.Name.Occurrence 2 b1, cvs [20]))] (occ 1 b1 10).
  Example b_hyp : S.hypb b1 bCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example b_core : coreOK bCore [occ 1 b1 10; occ 2 b1 20] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b_core_root : coreOK bCore [occ 1 b1 10] = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (c) A synthetic name used as the reduction never does: an edge from
     an Agreement package to a package that is not real.  The core has no
     resolution.  The Agreement package is recognised, so the edge is not
     carried; outside StructuralHyp. *)
  Definition cI : Vis.Inst :=
    mkVis [(0, 0); (1, 1)] [((0, 0), (1, vsl [1]))] [] r0.
  Definition cCore : C.Inst :=
    C.MkInst (C.inst_real (R.reduce cI))
      (C.DependencyRel.add
         (agr 0 0 1 1, (R.Name.Occurrence 9 r0, cvs [0]))
         (C.inst_deps (R.reduce cI)))
      (C.inst_root (R.reduce cI)).
  Example c_hyp : S.hypb r0 cCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example c_core : coreOK cCore [occ 0 r0 0; itm 0 0 1 r0 1; occ 1 r0 1;
                                 agr 0 0 1 1] = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (d) Carried structure reached from the root: i12 with X at 1 needing
     another carried name Y at 3.  Inside StructuralHyp. *)
  Definition yN := R.Name.Intermediate 6 6 6 (6, 6).
  Definition dCore :=
    mkCore [occ 0 r0 0; (xN, 1); (xN, 2); (yN, 3)]
      [(occ 0 r0 0, (xN, cvs [1; 2])); ((xN, 1), (yN, cvs [3]))]
      (occ 0 r0 0).
  Example d_hyp : S.hypb r0 dCore = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_core : coreOK dCore [occ 0 r0 0; (xN, 1); (yN, 3)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_core_no3 : coreOK dCore [occ 0 r0 0; (xN, 1)] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example d_w : wOK (S.lift r0 dCore) [occ 0 r0 0; (xN, 1); (yN, 3)]
    [((xN, 1), occ 0 r0 0); ((yN, 3), (xN, 1))] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_w_no3 : wOK (S.lift r0 dCore) [occ 0 r0 0; (xN, 1)]
    [((xN, 1), occ 0 r0 0)] = false.
  Proof. vm_compute; reflexivity. Qed.
  (* (e) Junk the old cut let through: an Occurrence at (2,1), which is
     real but no origin, with an edge to a carried name.  The cut now asks
     for the Self edge an origin has, so the package is carried. *)
  Definition eCore : C.Inst :=
    C.MkInst
      (C.PackageSet.add (occ 9 (2, 1) 0)
         (C.PackageSet.add (yN, 3) (C.inst_real aCore)))
      (C.DependencyRel.add (occ 9 (2, 1) 0, (yN, cvs [3]))
         (C.inst_deps aCore))
      (C.inst_root aCore).
  Example e_hyp : S.hypb r0 eCore = true.
  Proof. vm_compute; reflexivity. Qed.
  Example e_core : coreOK eCore (aEnc ++ [occ 9 (2, 1) 0; (yN, 3)]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example e_core_no3 : coreOK eCore (aEnc ++ [occ 9 (2, 1) 0]) = false.
  Proof. vm_compute; reflexivity. Qed.

  (* Still outside: an edge from an Agreement package to a carried name
     (the root needs 1 at 1 or 2; choosing (1,1) needs X), and an edge
     from a carried package into an original name. *)
  Definition fI : Vis.Inst :=
    mkVis [(0, 0); (1, 1); (1, 2)] [((0, 0), (1, vsl [1; 2]))] [] r0.
  Definition fCore : C.Inst :=
    C.MkInst (C.PackageSet.add (xN, 0) (C.inst_real (R.reduce fI)))
      (C.DependencyRel.add (agr 0 0 1 1, (xN, cvs [0]))
         (C.inst_deps (R.reduce fI)))
      (C.inst_root (R.reduce fI)).
  Example f_hyp : S.hypb r0 fCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Definition gCore :=
    mkCore [occ 0 r0 0; (xN, 1); occ 7 r0 0]
      [(occ 0 r0 0, (xN, cvs [1]));
       ((xN, 1), (R.Name.Occurrence 7 r0, cvs [0]))]
      (occ 0 r0 0).
  Example g_hyp : S.hypb r0 gCore = false.
  Proof. vm_compute; reflexivity. Qed.
End Examples.

(* The pair px and py, from the first design, under the carrying codec.
   The root (0,0) needs 1 at 0 or 1 and 2 at 0; (1,0) needs 2 at 0,
   privately, so it is an origin; (2,0) needs 3 at 1 or 2, publicly.  One
   branch of the root's choice of 1 is dead: (1,0) in px, (1,1) in py,
   each by a public dependency on 9, which is not real.  Both lack the
   package for (2,0) choosing (3,2) seen from (1,0).  Both are liftable;
   no instance of W is complete for px and sound for py. *)
Module Pair.
  Import Examples.

  Definition pxI (dead : nat * nat) (vs3 : list nat) : Vis.Inst :=
    mkVis [(0, 0); (1, 0); (1, 1); (2, 0); (3, 1); (3, 2)]
      [((0, 0), (1, vsl [0; 1])); ((0, 0), (2, vsl [0]));
       ((1, 0), (2, vsl [0])); (dead, (9, vsl [0]));
       ((2, 0), (3, vsl vs3))]
      [(dead, 9); ((2, 0), 3)] r0.
  Definition z := itm 2 0 3 p0 2.
  Definition jx := pxI (1, 0) [1; 2].
  Definition jy := pxI (1, 1) [1].
  Definition px := S.removePkg z (R.reduce jx).
  Definition py := S.removePkg z (R.reduce (pxI (1, 1) [1; 2])).

  Definition sxL :=
    C.PackageSet.elements
      (R.coreResolution jx (Vis.PackageSet.ofList [(0, 0); (1, 1); (2, 0);
                                                  (3, 2)])
         (Vis.ParentRel.ofList [((1, 1), (0, 0)); ((2, 0), (0, 0));
                                ((3, 2), (2, 0))])).
  Example px_core : coreOK px sxL = true.
  Proof. vm_compute; reflexivity. Qed.
  Example px_hyp : S.hypb r0 px = false.
  Proof. vm_compute; reflexivity. Qed.
  Example py_hyp : S.hypb r0 py = false.
  Proof. vm_compute; reflexivity. Qed.

  Lemma nameEq_iff : forall n m, nameEq n m = true <-> n = m.
  Proof.
    intros n m; unfold nameEq; rewrite <- R.Name.compare_eq_iff.
    destruct (R.Name.compare n m); split; intro H;
      solve [reflexivity | discriminate H].
  Qed.

  Lemma coreOK_spec : forall I' l,
      coreOK I' l = true -> C.IsResolution I' (C.PackageSet.ofList l).
  Proof.
    intros [R' D' r] l; unfold coreOK; cbv zeta.
    cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite !andb_true_iff, !forallb_forall.
    intros [[[Hs Hr] Hd] Hu]; constructor;
      cbn [C.inst_real C.inst_deps C.inst_root].
    - intros p Hp; apply C.PackageSet.mem_ofList in Hp.
      apply C.PackageSet.mem_spec; exact (Hs p Hp).
    - apply C.PackageSet.mem_spec; exact Hr.
    - intros p Hp n vs He; apply S.SOcwd.elements_in in He.
      specialize (Hd _ He); cbv beta iota in Hd.
      apply orb_true_iff in Hd; destruct Hd as [Hd | Hd].
      + apply C.PackageSet.mem_spec in Hp; rewrite Hp in Hd.
        discriminate Hd.
      + apply existsb_exists in Hd; destruct Hd as [[m w] [Hq Hm]].
        apply andb_true_iff in Hm; destruct Hm as [Hn Hw];
          cbn [fst snd] in Hn, Hw.
        apply nameEq_iff in Hn; subst m; exists w; split;
          [apply C.VSet.mem_spec; exact Hw
          | apply C.PackageSet.mem_ofList; exact Hq].
    - intros n v v' Hv Hv'; apply C.PackageSet.mem_ofList in Hv, Hv'.
      specialize (Hu _ Hv); cbv beta in Hu; rewrite forallb_forall in Hu.
      specialize (Hu _ Hv'); cbn [fst snd] in Hu.
      apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
      + rewrite (proj2 (nameEq_iff n n) eq_refl) in Hu; discriminate Hu.
      + apply Nat.eqb_eq in Hu; exact Hu.
  Qed.

  Lemma step : forall I' S' x o ws, C.IsResolution I' S' ->
      C.PackageSet.In x S' ->
      C.DependencyRel.mem (x, (o, ws)) (C.inst_deps I') = true ->
      exists u, C.VSet.In u ws /\ C.PackageSet.In (o, u) S'.
  Proof.
    intros I' S' x o ws [_ _ Hdc _] Hx Hm.
    apply C.DependencyRel.mem_spec in Hm; exact (Hdc _ Hx _ _ Hm).
  Qed.

  Lemma unreal : forall I' S' y, C.IsResolution I' S' ->
      C.PackageSet.In y S' ->
      C.PackageSet.mem y (C.inst_real I') = false -> False.
  Proof.
    intros I' S' y [Hsub _ _ _] Hy Hm.
    exact (Bool.eq_true_false_abs _
             (proj2 (C.PackageSet.mem_spec _ _) (Hsub _ Hy)) Hm).
  Qed.

  Lemma in_emb : forall u l,
      C.VSet.In u (R.embedVS (vsl l)) -> List.In u l.
  Proof.
    intros u l H; apply R.mem_embedVS in H; apply Vis.VSet.mem_ofList in H.
    exact H.
  Qed.

  Lemma in_single : forall u w, C.VSet.In u (C.VSet.singleton w) -> u = w.
  Proof. intros u w H; apply C.VSet.singleton_spec in H; exact H. Qed.

  (* Every resolution of py has (1,0), and so (2,0) seen from it, and so
     (2,0) choosing (3,1). *)
  Theorem py_forced : forall S', C.IsResolution py S' ->
      C.PackageSet.In (agr 2 0 3 1) S'.
  Proof.
    intros S' H.
    assert (H0 : C.PackageSet.In (occ 0 r0 0) S')
      by exact (C.res_root_mem _ _ H).
    destruct (step _ _ _ (R.Name.Intermediate 0 0 1 r0)
                (R.embedVS (vsl [0; 1])) H H0 ltac:(vm_compute; reflexivity))
      as [u [Hu H1]].
    apply in_emb in Hu; destruct Hu as [<- | [<- | []]].
    - destruct (step _ _ (itm 0 0 1 r0 0) (R.Name.Occurrence 1 r0)
                  (C.VSet.singleton 0) H H1 ltac:(vm_compute; reflexivity))
        as [w [Hw H2]]; apply in_single in Hw; subst w.
      destruct (step _ _ (occ 1 r0 0) (R.Name.Occurrence 1 p0)
                  (C.VSet.singleton 0) H H2 ltac:(vm_compute; reflexivity))
        as [w [Hw H3]]; apply in_single in Hw; subst w.
      destruct (step _ _ (occ 1 p0 0) (R.Name.Intermediate 1 0 2 p0)
                  (R.embedVS (vsl [0])) H H3 ltac:(vm_compute; reflexivity))
        as [w [Hw H4]]; apply in_emb in Hw; destruct Hw as [<- | []].
      destruct (step _ _ (itm 1 0 2 p0 0) (R.Name.Occurrence 2 p0)
                  (C.VSet.singleton 0) H H4 ltac:(vm_compute; reflexivity))
        as [w [Hw H5]]; apply in_single in Hw; subst w.
      destruct (step _ _ (occ 2 p0 0) (R.Name.Intermediate 2 0 3 p0)
                  (R.embedVS (vsl [1; 2])) H H5 ltac:(vm_compute; reflexivity))
        as [w [Hw H6]]; apply in_emb in Hw; destruct Hw as [<- | [<- | []]].
      + destruct (step _ _ (itm 2 0 3 p0 1) (R.Name.Agreement 2 0 3)
                    (C.VSet.singleton 1) H H6
                    ltac:(vm_compute; reflexivity))
          as [w [Hw H7]]; apply in_single in Hw; subst w; exact H7.
      + exfalso; exact (unreal _ _ _ H H6 ltac:(vm_compute; reflexivity)).
    - exfalso.
      destruct (step _ _ (itm 0 0 1 r0 1) (R.Name.Occurrence 1 r0)
                  (C.VSet.singleton 1) H H1 ltac:(vm_compute; reflexivity))
        as [w [Hw H2]]; apply in_single in Hw; subst w.
      destruct (step _ _ (occ 1 r0 1) (R.Name.Intermediate 1 1 9 r0)
                  (R.embedVS (vsl [0])) H H2 ltac:(vm_compute; reflexivity))
        as [w [Hw H3]]; apply in_emb in Hw; destruct Hw as [<- | []].
      destruct (step _ _ (itm 1 1 9 r0 0) (R.Name.Occurrence 9 r0)
                  (C.VSet.singleton 0) H H3 ltac:(vm_compute; reflexivity))
        as [w [Hw H4]]; apply in_single in Hw; subst w.
      exact (unreal _ _ _ H H4 ltac:(vm_compute; reflexivity)).
  Qed.

  Lemma Wroot_embed : forall X,
      W.inst_root (S.embedW X) = S.embedPkg (Vis.inst_root X)
                                   (Vis.inst_root X).
  Proof. reflexivity. Qed.

  Lemma not_z_enc : forall Sw pi,
      W.IsResolution (S.embedW jx) Sw pi ->
      ~ C.PackageSet.In z (S.encodeW (S.embedW jx) Sw pi).
  Proof.
    intros Sw pi Hres Hz; unfold S.encodeW in Hz.
    apply C.PackageSet.union_spec in Hz; destruct Hz as [Hz | Hz].
    - rewrite S.unembed_embedW, S.rootOf_embedW in Hz.
      apply R.mem_coreResolution in Hz.
      inversion Hz as [| n v m vs q u HD Hq Hu Ho Hins Hc Hpi E |]; subst.
      assert (H0 := S.orig_res _ _ _ (eq_refl : S.RootShape (S.embedW jx))
                      Hres).
      rewrite S.unembed_embedW, S.rootOf_embedW in H0.
      destruct H0 as [[Hsub _ Hpc _ _ _] _].
      cbn [Vis.Concurrent.inst_real Vis.Concurrent.inst_deps] in Hsub, Hpc.
      destruct Ho as [E | [HpS _]]; [discriminate E |].
      assert (Hd : Vis.Source.DependencyRel.In ((1, 0), (9, vsl [0]))
                     (Vis.inst_deps jx))
        by (apply Vis.Source.DependencyRel.mem_spec; vm_compute;
            reflexivity).
      destruct (Hpc _ HpS _ _ Hd) as [w [Hw [H9 _]]].
      apply Vis.VSet.mem_ofList in Hw; destruct Hw as [<- | []].
      apply Hsub, Vis.PackageSet.mem_spec in H9; vm_compute in H9.
      discriminate H9.
    - apply S.mem_carriedEnc in Hz; destruct Hz as [Hz _].
      destruct Hres as [[Wsub _ _ _ _ _] _].
      apply Wsub in Hz; cbn [S.embedW W.inst_real] in Hz.
      apply S.mem_embS' in Hz; destruct Hz as [p [_ E]].
      unfold S.embedPkg in E; discriminate E.
  Qed.

  Theorem px_liftable : S.Liftable r0 px.
  Proof.
    exists (S.embedW jx); split; [reflexivity | split].
    - intros Sw pi Hres.
      assert (HE := S.carry_sound _ (S.shape_embedW jx) _ _ Hres).
      apply (S.res_transfer (S.coreImage (S.embedW jx)) px);
        [exact HE | | reflexivity | vm_compute; reflexivity].
      intros x Hx; cbn [px S.removePkg C.inst_real].
      apply C.PackageSet.remove_spec; split.
      + destruct HE as [Hsub _ _ _]; apply Hsub in Hx.
        rewrite S.coreImage_embedW_real in Hx; exact Hx.
      + intros ->; exact (not_z_enc _ _ Hres Hx).
    - intros S' Hs; apply (S.carry_complete _ (S.shape_embedW jx)).
      apply (S.res_transfer px (S.coreImage (S.embedW jx)));
        [exact Hs | | reflexivity | vm_compute; reflexivity].
      intros x Hx; rewrite S.coreImage_embedW_real.
      destruct Hs as [Hsub _ _ _]; apply Hsub in Hx.
      cbn [px S.removePkg C.inst_real] in Hx.
      apply C.PackageSet.remove_spec in Hx; exact (proj1 Hx).
  Qed.

  Theorem py_liftable : S.Liftable r0 py.
  Proof.
    exists (S.embedW jy); split; [reflexivity | split].
    - intros Sw pi Hres.
      assert (HE := S.carry_sound _ (S.shape_embedW jy) _ _ Hres).
      apply (S.res_transfer (S.coreImage (S.embedW jy)) py);
        [exact HE | | reflexivity | vm_compute; reflexivity].
      destruct HE as [Hsub _ _ _]; intros x Hx; apply Hsub in Hx.
      assert (Hs : C.PackageSet.subset
                     (C.inst_real (S.coreImage (S.embedW jy)))
                     (C.inst_real py) = true)
        by (vm_compute; reflexivity).
      apply C.PackageSet.subset_spec in Hs; exact (Hs _ Hx).
    - intros S' Hs; apply (S.carry_complete _ (S.shape_embedW jy)).
      apply (S.res_transfer py (S.coreImage (S.embedW jy)));
        [exact Hs | | reflexivity | vm_compute; reflexivity].
      assert (H1 := py_forced _ Hs).
      assert (Hdiff : forallb (fun x =>
                 C.PackageSet.mem x (C.inst_real (S.coreImage (S.embedW jy)))
                 || S.ceqb x (itm 2 0 3 r0 2) || S.ceqb x (agr 2 0 3 2))
                 (C.PackageSet.elements (C.inst_real py)) = true)
        by (vm_compute; reflexivity).
      intros x Hx; destruct Hs as [Hsub Hr Hdc Hvu].
      rewrite forallb_forall in Hdiff.
      specialize (Hdiff x (proj2 (S.SOcw.elements_in _ _) (Hsub _ Hx))).
      apply orb_true_iff in Hdiff; destruct Hdiff as [Hd | Hd].
      + apply orb_true_iff in Hd; destruct Hd as [Hd | Hd];
          [apply C.PackageSet.mem_spec; exact Hd |].
        apply S.ceqb_iff in Hd; subst x; exfalso.
        assert (Hm : C.DependencyRel.In
                       (itm 2 0 3 r0 2, (R.Name.Agreement 2 0 3,
                                         C.VSet.singleton 2))
                       (C.inst_deps py))
          by (apply C.DependencyRel.mem_spec; vm_compute; reflexivity).
        destruct (Hdc _ Hx _ _ Hm) as [w [Hw H2]]; apply in_single in Hw.
        subst w; discriminate (Hvu _ _ _ H1 H2).
      + apply S.ceqb_iff in Hd; subst x; exfalso.
        discriminate (Hvu _ _ _ H1 Hx).
  Qed.

  (* A complete J for px has a resolution whose encoding lacks (2,0)
     choosing (3,1), whatever J is. *)
  Theorem px_forces : forall J, S.Complete J px ->
      exists Sw pi, W.IsResolution J Sw pi /\
        ~ C.PackageSet.In (agr 2 0 3 1) (S.encodeW J Sw pi).
  Proof.
    intros J HJ.
    assert (Hx : C.IsResolution px (C.PackageSet.ofList sxL))
      by (apply coreOK_spec; vm_compute; reflexivity).
    set (Sx := C.PackageSet.ofList sxL) in *.
    assert (Hn : C.PackageSet.mem (agr 2 0 3 1) Sx = false)
      by (vm_compute; reflexivity).
    exists (fst (S.decodeW J Sx)), (snd (S.decodeW J Sx)).
    split; [exact (HJ _ Hx) |]; intro H.
    unfold S.encodeW in H; apply C.PackageSet.union_spec in H.
    destruct H as [H | H].
    - apply R.mem_coreResolution in H.
      inversion H as [| | n v m vs u HD Hu HS Hpi E]; subst.
      apply S.mem_origPi in Hpi; unfold S.decodeW in Hpi; cbn [snd] in Hpi.
      apply W.ParentRel.union_spec in Hpi; destruct Hpi as [Hpi | Hpi].
      + apply S.mem_embPi in Hpi; destruct Hpi as (c0 & q0 & Hpi & E2).
        assert (Ec := f_equal fst E2); assert (Eq := f_equal snd E2).
        cbn [fst snd] in Ec, Eq.
        apply S.embedPkg_inj in Ec, Eq; subst c0 q0.
        apply R.mem_parents in Hpi.
        destruct Hpi as (vs' & _ & _ & _ & Ha).
        apply C.PackageSet.mem_spec in Ha; change (agr 2 0 3 1) with
          (R.Name.Agreement 2 0 3, 1) in Hn; congruence.
      + apply S.mem_carriedParents in Hpi.
        destruct Hpi as (_ & _ & E2 & _); cbn [fst] in E2.
        rewrite !S.isOrig_embed in E2; discriminate E2.
    - apply S.mem_carriedEnc in H; destruct H as [H _].
      unfold S.decodeW in H; cbn [fst] in H; apply S.mem_decodeS in H.
      destruct H as [[p [_ E]] | [H _]].
      + unfold S.embedPkg in E; discriminate E.
      + apply C.PackageSet.mem_spec in H; change (S.toCore (S.fromCore
          (agr 2 0 3 1))) with (agr 2 0 3 1) in H; congruence.
  Qed.

  Theorem py_forbids : forall J, S.Sound J py -> forall Sw pi,
      W.IsResolution J Sw pi ->
      C.PackageSet.In (agr 2 0 3 1) (S.encodeW J Sw pi).
  Proof. intros J HJ Sw pi H; exact (py_forced _ (HJ _ _ H)). Qed.

  Theorem no_lift_for_both : forall J, ~ (S.Complete J px /\ S.Sound J py).
  Proof.
    intros J [Hc Hs]; destruct (px_forces J Hc) as (Sw & pi & H & Hn).
    exact (Hn (py_forbids J Hs _ _ H)).
  Qed.
  (* gCore: the root needs carried X at 1, and (X,1) needs the original
     (7,0).  No instance of W is sound and complete for it: the original
     part shows (7,0) to the root only through an Agreement package, and
     the core instance has none, while a carried package's edge into an
     original name is not seen by the reduction's encode. *)
  Definition s1 := [occ 0 r0 0; (xN, 1); occ 7 r0 0].

  Lemma g_noAgr : forall n v m u,
      ~ C.PackageSet.In (R.Name.Agreement n v m, u) (C.PackageSet.ofList s1).
  Proof.
    intros n v m u H; apply C.PackageSet.mem_ofList in H.
    destruct H as [H | [H | [H | []]]]; discriminate H.
  Qed.

  Theorem g_not_liftable : ~ S.Liftable r0 gCore.
  Proof.
    intros [J [Hr [Hs Hc]]].
    assert (H1 : C.IsResolution gCore (C.PackageSet.ofList s1))
      by (apply coreOK_spec; vm_compute; reflexivity).
    assert (HE := Hs _ _ (Hc _ H1)).
    assert (Hro : S.rootOf J = r0) by (unfold S.rootOf; rewrite Hr;
                                        reflexivity).
    assert (H0 : C.PackageSet.In (occ 0 r0 0)
                   (S.encodeW J (fst (S.decodeW J (C.PackageSet.ofList s1)))
                      (snd (S.decodeW J (C.PackageSet.ofList s1)))))
      by exact (C.res_root_mem _ _ HE).
    destruct (step _ _ _ xN (cvs [1]) HE H0 ltac:(vm_compute; reflexivity))
      as [u [Hu Hx]].
    apply C.VSet.mem_ofList in Hu; destruct Hu as [<- | []].
    destruct (step _ _ (xN, 1) (R.Name.Occurrence 7 r0) (cvs [0]) HE Hx
                ltac:(vm_compute; reflexivity)) as [w [Hw H7]].
    apply C.VSet.mem_ofList in Hw; destruct Hw as [<- | []].
    unfold S.encodeW in H7; apply C.PackageSet.union_spec in H7.
    destruct H7 as [H7 | H7].
    - rewrite Hro in H7; apply R.mem_coreResolution in H7.
      inversion H7 as [n v q HS Hq Ho Hins E | |]; subst.
      assert (Hno : forall c p, ~ Vis.ParentRel.In (c, p)
                (S.origPi r0 (snd (S.decodeW J (C.PackageSet.ofList s1))))).
      { intros [c1 c2] [p1 p2] He; apply S.mem_origPi in He.
        unfold S.decodeW in He; cbn [snd] in He; rewrite Hro in He.
        apply W.ParentRel.union_spec in He; destruct He as [He | He].
        - apply S.mem_embPi in He; destruct He as (c0 & q0 & He & E2).
          assert (Ec := f_equal fst E2); assert (Eq := f_equal snd E2).
          cbn [fst snd] in Ec, Eq.
          apply S.embedPkg_inj in Ec, Eq; subst c0 q0.
          apply R.mem_parents in He; destruct He as (_ & _ & _ & _ & Ha).
          exact (g_noAgr _ _ _ _ Ha).
        - apply S.mem_carriedParents in He.
          destruct He as (_ & _ & E2 & _); cbn [fst] in E2.
          rewrite Hro, !S.isOrig_embed in E2; discriminate E2. }
      inversion Hins; subst;
        solve [exact (Hno _ _ ltac:(eassumption)) | unfold r0 in *;
                                                    congruence].
    - apply S.mem_carriedEnc in H7; destruct H7 as [_ [E _]].
      rewrite Hro in E; cbn [fst S.isOrig] in E.
      rewrite R.PackageEqb.eqb_refl in E; discriminate E.
  Qed.

End Pair.

(* The image test, and carrying as its fallback, on the examples.  The
   test holds on a reduction output, and fails on px, py, i12, gCore and
   kCore: the reduction of "the root needs 1 at 0", plus one unrelated
   package.  Carrying all is wrong on px, py, gCore and kCore, each of
   which has a package with an edge into an Occurrence at the root's
   origin other than the root: W cannot meet that edge.  It is right on
   i12, and on nCore and oCore, whose carried packages need the root's
   name. *)
Module ImageExamples.
  Import Examples Pair.

  Example a_image : S.imageb r0 aCore = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_lift_image : sameW (S.liftImage r0 aCore) (S.embedW aI) = true.
  Proof. vm_compute; reflexivity. Qed.

  Definition kI : Vis.Inst :=
    mkVis [(0, 0); (1, 0)] [((0, 0), (1, vsl [0]))] [] r0.
  Definition kCore : C.Inst :=
    C.MkInst (C.PackageSet.add (xN, 0) (C.inst_real (R.reduce kI)))
      (C.inst_deps (R.reduce kI)) (C.inst_root (R.reduce kI)).
  Definition kL := [occ 0 r0 0; itm 0 0 1 r0 0; occ 1 r0 0; agr 0 0 1 0].
  Example k_core : coreOK kCore kL = true.
  Proof. vm_compute; reflexivity. Qed.
  Example k_image : S.imageb r0 kCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example k_hypb : S.hypb r0 kCore = true.
  Proof. vm_compute; reflexivity. Qed.
  Example k_carry : S.carryHypb r0 kCore = false.
  Proof. vm_compute; reflexivity. Qed.

  Definition hasW (J : W.Inst) (p : W.Package.t) y (l : list nat) : bool :=
    W.Source.DependencyRel.mem (p, (y, W.VSet.ofList l)) (W.inst_deps J).

  (* The root needs (1,0) only through the Intermediate, which W cannot
     meet, so the carried lift has no resolution. *)
  Example k_root : hasW (S.carryAll r0 kCore) (occ 0 r0 0)
    (R.Name.Intermediate 0 0 1 r0) [0] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example k_stop : hasW (S.carryAll r0 kCore) (itm 0 0 1 r0 0)
    (S.stopName r0) [] = true.
  Proof. vm_compute; reflexivity. Qed.

  Definition syL :=
    C.PackageSet.elements
      (R.coreResolution (pxI (1, 1) [1; 2])
         (Vis.PackageSet.ofList [(0, 0); (1, 0); (2, 0); (3, 1)])
         (Vis.ParentRel.ofList [((1, 0), (0, 0)); ((2, 0), (0, 0));
                                ((2, 0), (1, 0)); ((3, 1), (2, 0))])).
  Example py_core : coreOK py syL = true.
  Proof. vm_compute; reflexivity. Qed.
  Example px_image : S.imageb r0 px = false.
  Proof. vm_compute; reflexivity. Qed.
  Example py_image : S.imageb r0 py = false.
  Proof. vm_compute; reflexivity. Qed.
  Example px_carry : S.carryHypb r0 px = false.
  Proof. vm_compute; reflexivity. Qed.
  Example py_carry : S.carryHypb r0 py = false.
  Proof. vm_compute; reflexivity. Qed.
  Example px_root : hasW (S.carryAll r0 px) (occ 0 r0 0)
    (R.Name.Intermediate 0 0 1 r0) [0; 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example px_stop0 : hasW (S.carryAll r0 px) (itm 0 0 1 r0 0)
    (S.stopName r0) [] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example px_stop1 : hasW (S.carryAll r0 px) (itm 0 0 1 r0 1)
    (S.stopName r0) [] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example py_root : hasW (S.carryAll r0 py) (occ 0 r0 0)
    (R.Name.Intermediate 0 0 1 r0) [0; 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example py_stop0 : hasW (S.carryAll r0 py) (itm 0 0 1 r0 0)
    (S.stopName r0) [] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example py_stop1 : hasW (S.carryAll r0 py) (itm 0 0 1 r0 1)
    (S.stopName r0) [] = true.
  Proof. vm_compute; reflexivity. Qed.

  Example i12_image : S.imageb r0 i12 = false.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_carry : S.carryHypb r0 i12 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_carry_w : wOK (S.carryAll r0 i12)
    [occ 0 r0 0; (xN, 1); (xN, 2)] [((xN, 1), occ 0 r0 0)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_carry_enc :
    C.PackageSet.equal
      (encL (S.carryAll r0 i12) [occ 0 r0 0; (xN, 1); (xN, 2)]
         [((xN, 1), occ 0 r0 0)])
      (C.PackageSet.ofList [occ 0 r0 0; (xN, 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.

  Example g_core : coreOK gCore s1 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example g_image : S.imageb r0 gCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example g_carry : S.carryHypb r0 gCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example g_root : hasW (S.carryAll r0 gCore) (occ 0 r0 0) xN [1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example g_stop : hasW (S.carryAll r0 gCore) (xN, 1) (S.stopName r0) []
    = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (n) (X,1) needs the root's name at 5, and (o) at 0, the root's own
     version.  In (n) W gives (X,1) an edge no package meets; in (o) the
     root meets it, and the edge is dropped. *)
  Definition nCore (v : nat) :=
    mkCore [occ 0 r0 0; (xN, 1)]
      [(occ 0 r0 0, (xN, cvs [1]));
       ((xN, 1), (R.Name.Occurrence 0 r0, cvs [v]))] (occ 0 r0 0).
  Example n_core : coreOK (nCore 5) [occ 0 r0 0; (xN, 1)] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example n_image : S.imageb r0 (nCore 5) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example n_hypb : S.hypb r0 (nCore 5) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example n_carry : S.carryHypb r0 (nCore 5) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example n_stop : hasW (S.carryAll r0 (nCore 5)) (xN, 1) (S.stopName r0) []
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_core : coreOK (nCore 0) [occ 0 r0 0; (xN, 1)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_hypb : S.hypb r0 (nCore 0) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example o_carry : S.carryHypb r0 (nCore 0) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_w : wOK (S.carryAll r0 (nCore 0)) [occ 0 r0 0; (xN, 1)]
    [((xN, 1), occ 0 r0 0)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_enc :
    C.PackageSet.equal
      (encL (S.carryAll r0 (nCore 0)) [occ 0 r0 0; (xN, 1)]
         [((xN, 1), occ 0 r0 0)])
      (C.PackageSet.ofList [occ 0 r0 0; (xN, 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.
End ImageExamples.

(* The image test with carrying as its fallback is not correct on every
   liftable core instance: kCore, px and py are liftable, fail the test,
   and the carried lift has no resolution on them, though each has a core
   resolution. *)
Module ImageRefuted.
  Import Examples Pair ImageExamples.

  Lemma w_step : forall J Sw pi p y l, W.IsResolution J Sw pi ->
      W.PackageSet.In p Sw -> hasW J p y l = true ->
      exists u, List.In u l /\ W.PackageSet.In (y, u) Sw.
  Proof.
    intros J Sw pi p y l [[_ _ Hpc _ _ _] _] Hp Hm.
    apply W.Source.DependencyRel.mem_spec in Hm.
    destruct (Hpc _ Hp _ _ Hm) as [u [Hu [HuS _]]].
    exists u; split; [apply W.VSet.mem_ofList; exact Hu | exact HuS].
  Qed.

  Lemma w_root : forall J Sw pi, W.IsResolution J Sw pi ->
      W.PackageSet.In (W.inst_root J) Sw.
  Proof. intros J Sw pi [[_ Hr _ _ _ _] _]; exact Hr. Qed.

  Lemma k_no_w : forall Sw pi, ~ W.IsResolution (S.carryAll r0 kCore) Sw pi.
  Proof.
    intros Sw pi H.
    assert (H0 : W.PackageSet.In (occ 0 r0 0) Sw) by exact (w_root _ _ _ H).
    destruct (w_step _ _ _ _ _ _ H H0 k_root) as [u [Hu Hx]].
    destruct Hu as [<- | []].
    destruct (w_step _ _ _ _ _ _ H Hx k_stop) as [w [[] _]].
  Qed.

  Lemma p_no_w : forall I', hasW (S.carryAll r0 I') (occ 0 r0 0)
      (R.Name.Intermediate 0 0 1 r0) [0; 1] = true ->
      hasW (S.carryAll r0 I') (itm 0 0 1 r0 0) (S.stopName r0) [] = true ->
      hasW (S.carryAll r0 I') (itm 0 0 1 r0 1) (S.stopName r0) [] = true ->
      forall Sw pi, ~ W.IsResolution (S.carryAll r0 I') Sw pi.
  Proof.
    intros I' Hr H0 H1 Sw pi H.
    assert (Hs : W.PackageSet.In (occ 0 r0 0) Sw) by exact (w_root _ _ _ H).
    destruct (w_step _ _ _ _ _ _ H Hs Hr) as [u [Hu Hx]].
    destruct Hu as [<- | [<- | []]];
      [destruct (w_step _ _ _ _ _ _ H Hx H0) as [w [[] _]]
      | destruct (w_step _ _ _ _ _ _ H Hx H1) as [w [[] _]]].
  Qed.

  Theorem k_liftable : S.Liftable r0 kCore.
  Proof.
    exists (S.lift r0 kCore); split; [reflexivity |].
    exact (S.lift_correct _ _ (S.hypb_spec _ _ k_hypb)).
  Qed.

  Theorem k_incomplete : ~ S.Complete (S.liftImage r0 kCore) kCore.
  Proof.
    unfold S.liftImage; rewrite k_image; intro Hc.
    exact (k_no_w _ _ (Hc _ (coreOK_spec _ _ k_core))).
  Qed.

  Theorem px_incomplete : ~ S.Complete (S.liftImage r0 px) px.
  Proof.
    unfold S.liftImage; rewrite px_image; intro Hc.
    exact (p_no_w _ px_root px_stop0 px_stop1 _ _
             (Hc _ (coreOK_spec _ _ px_core))).
  Qed.

  Theorem py_incomplete : ~ S.Complete (S.liftImage r0 py) py.
  Proof.
    unfold S.liftImage; rewrite py_image; intro Hc.
    exact (p_no_w _ py_root py_stop0 py_stop1 _ _
             (Hc _ (coreOK_spec _ _ py_core))).
  Qed.

  (* So StructuralHyp cannot be True for this lift. *)
  Theorem image_not_true : ~ (forall x I', S.Liftable x I' ->
      S.Sound (S.liftImage x I') I' /\ S.Complete (S.liftImage x I') I').
  Proof. intro H; exact (k_incomplete (proj2 (H _ _ k_liftable))). Qed.

  (* gCore is not liftable, and the carried lift is not complete for it
     either: the two agree. *)
  Lemma g_no_w : forall Sw pi, ~ W.IsResolution (S.carryAll r0 gCore) Sw pi.
  Proof.
    intros Sw pi H.
    assert (H0 : W.PackageSet.In (occ 0 r0 0) Sw) by exact (w_root _ _ _ H).
    destruct (w_step _ _ _ _ _ _ H H0 g_root) as [u [Hu Hx]].
    destruct Hu as [<- | []].
    destruct (w_step _ _ _ _ _ _ H Hx g_stop) as [w [[] _]].
  Qed.

  Theorem g_incomplete : ~ S.Complete (S.liftImage r0 gCore) gCore.
  Proof.
    unfold S.liftImage; rewrite g_image; intro Hc.
    exact (g_no_w _ _ (Hc _ (coreOK_spec _ _ g_core))).
  Qed.

  Lemma root_only_bad : forall J I' l, S.rootOf J = r0 ->
      (forall c0, W.PackageSet.In (S.embedPkg r0 c0) (W.inst_real J) ->
         c0 = r0) ->
      C.inst_root I' = occ 0 r0 0 ->
      C.DependencyRel.mem (occ 0 r0 0, (R.Name.Intermediate 0 0 1 r0,
                                        R.embedVS (vsl l)))
        (C.inst_deps I') = true ->
      (forall u, List.In u l ->
         C.DependencyRel.mem (itm 0 0 1 r0 u, (R.Name.Occurrence 1 r0,
                                               C.VSet.singleton u))
           (C.inst_deps I') = true) ->
      forall Sl, C.IsResolution I' Sl -> ~ (S.Sound J I' /\ S.Complete J I').
  Proof.
    intros J I' l Hr Ho Hroot Hd0 Hd1 Sl Hx [Hs Hc].
    assert (HE := Hs _ _ (Hc _ Hx)).
    assert (H0 := C.res_root_mem _ _ HE); rewrite Hroot in H0.
    destruct (step _ _ _ _ _ HE H0 Hd0) as [u [Hu H1]].
    apply in_emb in Hu.
    destruct (step _ _ _ _ _ HE H1 (Hd1 u Hu)) as [w [Hw H2]].
    apply in_single in Hw; subst w.
    assert (E := S.rootOnly_occurrence _ _ _ _ 1 u Hr Ho (Hc _ Hx) H2).
    cbv [r0] in E; injection E as E _; discriminate E.
  Qed.

  (* Whatever it does with edges, an instance of W whose only original
     package is the root is wrong on kCore, px and py: each has a
     resolution, and every resolution has an Occurrence of 1 at the
     root's origin. *)
  Theorem k_root_only : forall J, S.rootOf J = r0 ->
      (forall c0, W.PackageSet.In (S.embedPkg r0 c0) (W.inst_real J) ->
         c0 = r0) ->
      ~ (S.Sound J kCore /\ S.Complete J kCore).
  Proof.
    intros J Hr Ho.
    refine (root_only_bad J kCore [0] Hr Ho eq_refl
              ltac:(vm_compute; reflexivity) _ _ (coreOK_spec _ _ k_core)).
    intros u [<- | []]; vm_compute; reflexivity.
  Qed.

  Theorem px_root_only : forall J, S.rootOf J = r0 ->
      (forall c0, W.PackageSet.In (S.embedPkg r0 c0) (W.inst_real J) ->
         c0 = r0) ->
      ~ (S.Sound J px /\ S.Complete J px).
  Proof.
    intros J Hr Ho.
    refine (root_only_bad J px [0; 1] Hr Ho eq_refl
              ltac:(vm_compute; reflexivity) _ _ (coreOK_spec _ _ px_core)).
    intros u [<- | [<- | []]]; vm_compute; reflexivity.
  Qed.

  Theorem py_root_only : forall J, S.rootOf J = r0 ->
      (forall c0, W.PackageSet.In (S.embedPkg r0 c0) (W.inst_real J) ->
         c0 = r0) ->
      ~ (S.Sound J py /\ S.Complete J py).
  Proof.
    intros J Hr Ho.
    refine (root_only_bad J py [0; 1] Hr Ho eq_refl
              ltac:(vm_compute; reflexivity) _ _ (coreOK_spec _ _ py_core)).
    intros u [<- | [<- | []]]; vm_compute; reflexivity.
  Qed.

  Theorem i12_image_correct :
    S.Sound (S.liftImage r0 i12) i12 /\ S.Complete (S.liftImage r0 i12) i12.
  Proof.
    apply S.liftImage_correct; right; apply S.carryHypb_spec; exact i12_carry.
  Qed.

  Theorem o_image_correct :
    S.Sound (S.liftImage r0 (nCore 0)) (nCore 0) /\
    S.Complete (S.liftImage r0 (nCore 0)) (nCore 0).
  Proof.
    apply S.liftImage_correct; right; apply S.carryHypb_spec; exact o_carry.
  Qed.
End ImageRefuted.
