From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Visibility.
From PackageCalculus Require Signatures.
Import ListNotations.

(* The carrying variant, for Visibility.  W is Visibility over tagged
   names: inl n is the name n of an instance of Visibility, and inr h is
   the reduction's name h, kept as it is.  An instance of Visibility is
   read in W under inl.  J recognises a core name by what its inl part
   has: an Occurrence at one of its origins of a name it mentions, and
   the Intermediate or Agreement of one of its dependencies.  The
   reduction's encode and decode act on the inl part, and every core
   package of a name J does not recognise is carried, under inr. *)
Module CarryVisibility (N V : UsualOrderedType).
  Module Vis := Visibility N V.
  Import Vis Vis.Reduction.
  Module C := Vis.Reduction.Reduced.
  Module TagOT := SumUOT N NameOT.
  Module W := Visibility TagOT V.

  (* Carried packages and core packages correspond one to one. *)
  Definition fromCore (q : C.Package.t) : W.Package.t := (inr (fst q), snd q).
  Definition toCore (p : W.Package.t) : option C.Package.t :=
    match p with
    | (inr h, v) => Some (h, v)
    | _ => None
    end.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = Some q.
  Proof. intros [h v]; reflexivity. Qed.
  Lemma fromCore_toCore : forall p q, toCore p = Some q -> fromCore q = p.
  Proof.
    intros [[n | h] v] q H; cbn in H; [discriminate H |].
    injection H as <-; reflexivity.
  Qed.

  Definition embedPkg (p : Package.t) : W.Package.t := (inl (fst p), snd p).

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

  Definition embS (S : PackageSet.t) : W.PackageSet.t := SOp.map embedPkg S.
  Definition embPi (pi : ParentRel.t) : W.ParentRel.t :=
    SOr.map (fun '(c, p) => (embedPkg c, embedPkg p)) pi.

  Definition embDeps (D : Source.DependencyRel.t) :
      W.Source.DependencyRel.t :=
    SOd.map (fun '(p, (m, vs)) => (embedPkg p, (inl m, embedVSW vs))) D.
  Definition embPub (P : PublicDependencyRel.t) : W.PublicDependencyRel.t :=
    SOu.map (fun '(p, m) => (embedPkg p, inl m)) P.

  (* An instance of Visibility, read in W. *)
  Definition embedW (I : Inst) : W.Inst :=
    W.MkInst (embS (inst_real I)) (embDeps (inst_deps I))
      (embPub (inst_pub I)) (embedPkg (inst_root I)).

  (* The origin J's root names: for embedW I, I's root. *)
  Definition nameOrigin (x : Name.t) : Package.t :=
    match x with
    | Name.Occurrence _ q | Name.Intermediate _ _ _ q => q
    | Name.Agreement n v _ => (n, v)
    end.
  Definition rootOf (J : W.Inst) : Package.t :=
    match W.inst_root J with
    | (inl n, v) => (n, v)
    | (inr h, _) => nameOrigin h
    end.

  Definition isInl (y : TagOT.t) : bool :=
    match y with inl _ => true | inr _ => false end.

  Definition unembedPkg (p : W.Package.t) : option Package.t :=
    match p with
    | (inl n, v) => Some (n, v)
    | _ => None
    end.

  Module SOwp := SetOps W.Package Package W.PackageSet PackageSet.
  Module SOwd := SetOps W.Source.DependencyElt Source.DependencyElt
    W.Source.DependencyRel Source.DependencyRel.
  Module SOwu := SetOps W.PublicDependencyElt PublicDependencyElt
    W.PublicDependencyRel PublicDependencyRel.
  Module SOwr := SetOps W.ParentElt ParentElt W.ParentRel ParentRel.

  (* The part of J it recognises: its inl packages, and their
     dependencies and publicity on inl names. *)
  Definition unembed (J : W.Inst) : Inst :=
    MkInst (SOwp.filterMap unembedPkg (W.inst_real J))
      (SOwd.filterMap (fun '(p, (y, ws)) =>
          match unembedPkg p, y with
          | Some p0, inl m => Some (p0, (m, unembedVS ws))
          | _, _ => None
          end) (W.inst_deps J))
      (SOwu.filterMap (fun '(p, y) =>
          match unembedPkg p, y with
          | Some p0, inl m => Some (p0, m)
          | _, _ => None
          end) (W.inst_pub J))
      (rootOf J).

  Definition origS (S : W.PackageSet.t) : PackageSet.t :=
    SOwp.filterMap unembedPkg S.
  Definition origPi (pi : W.ParentRel.t) : ParentRel.t :=
    SOwr.filterMap (fun '(c, p) =>
        match unembedPkg c, unembedPkg p with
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
        match toCore p with
        | Some q => if visibleW J pi p then Some q else None
        | None => None
        end) S.

  (* The reduction's encode on the inl part, and the carried part. *)
  Definition encodeW (J : W.Inst) (S : W.PackageSet.t) (pi : W.ParentRel.t) :
      C.PackageSet.t :=
    C.PackageSet.union (coreResolution (unembed J) (origS S) (origPi pi))
      (carriedEnc J S pi).

  (* I0 has a package of name n, or a dependency on n. *)
  Definition mentions (I0 : Inst) (n : N.t) : bool :=
    PackageSet.exists_ (fun p => Lifting.NEqb.eqb (fst p) n) (inst_real I0) ||
    Source.DependencyRel.exists_ (fun '(_, (m, _)) => Lifting.NEqb.eqb m n)
      (inst_deps I0).

  (* A core name in the reduction's image of I0: an Occurrence at one of
     its origins of a name it mentions, or the Intermediate or Agreement
     of one of its dependencies. *)
  Definition recogI (I0 : Inst) (x : Name.t) : bool :=
    match x with
    | Name.Occurrence n q => PackageSet.mem q (origins I0) && mentions I0 n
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

  (* A dependency that is not between inl names is carried, so the core
     has no Agreement package for it: its parent edges are read off the
     chosen packages. *)
  Definition carriedParents (J : W.Inst) (S : W.PackageSet.t) :
      W.ParentRel.t :=
    SOdw.unionMap (fun '(p, (y, ws)) =>
        if (isInl (fst p) && isInl y) || negb (W.PackageSet.mem p S)
        then W.ParentRel.empty
        else SOvw.filterMap (fun u =>
                 if W.PackageSet.mem (y, u) S then Some ((y, u), p)
                 else None) ws)
      (W.inst_deps J).

  Definition decodeS (J : W.Inst) (S' : C.PackageSet.t) : W.PackageSet.t :=
    W.PackageSet.union
      (embS (visibilityResolution (unembed J) S'))
      (SOcw.filterMap (fun q =>
          if recogName J (fst q) then None else Some (fromCore q)) S').

  (* The reduction's decode on the image of the inl part, and each other
     core package as itself. *)
  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) :
      W.PackageSet.t * W.ParentRel.t :=
    (decodeS J S',
     W.ParentRel.union (embPi (parents (unembed J) S'))
       (carriedParents J (decodeS J S'))).

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S pi, W.IsResolution J S pi -> C.IsResolution I' (encodeW J S pi).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' ->
      W.IsResolution J (fst (decodeW J S')) (snd (decodeW J S')).

  Definition Liftable (x : AsLift.LiftInput) (I' : C.Inst) : Prop :=
    exists J, W.inst_root J = embedPkg x /\ Sound J I' /\ Complete J I'.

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

  Lemma unembedPkg_embed : forall p, unembedPkg (embedPkg p) = Some p.
  Proof. intros [n v]; reflexivity. Qed.

  Lemma unembedPkg_some : forall p p0,
      unembedPkg p = Some p0 -> p = embedPkg p0.
  Proof.
    intros [[n | h] v] p0 H; cbn in H; [| discriminate H].
    injection H as <-; reflexivity.
  Qed.

  Lemma embedPkg_inj : forall p p', embedPkg p = embedPkg p' -> p = p'.
  Proof.
    intros p p' E; assert (H := f_equal unembedPkg E).
    rewrite !unembedPkg_embed in H; injection H as ->; reflexivity.
  Qed.

  Lemma rootOf_embedW : forall I, rootOf (embedW I) = inst_root I.
  Proof. intros [R D P [n v]]; reflexivity. Qed.

  Lemma mem_embS' : forall S y,
      W.PackageSet.In y (embS S) <->
      exists p0, PackageSet.In p0 S /\ y = embedPkg p0.
  Proof. intros S y; unfold embS; apply SOp.mem_map. Qed.

  Lemma mem_embS : forall S p,
      W.PackageSet.In (embedPkg p) (embS S) <-> PackageSet.In p S.
  Proof.
    intros S p; rewrite mem_embS'; split.
    - intros [p' [Hp E]]; apply embedPkg_inj in E; subst p'; exact Hp.
    - intro H; exists p; auto.
  Qed.

  Lemma embS_inl : forall S p,
      W.PackageSet.In p (embS S) -> isInl (fst p) = true.
  Proof.
    intros S p H; apply mem_embS' in H; destruct H as [p0 [_ ->]].
    reflexivity.
  Qed.

  Lemma mem_embPi : forall pi e,
      W.ParentRel.In e (embPi pi) <->
      exists c0 p0, ParentRel.In (c0, p0) pi /\
        e = (embedPkg c0, embedPkg p0).
  Proof.
    intros pi e; unfold embPi; rewrite SOr.mem_map; split.
    - intros [[c0 p0] [H ->]]; exists c0, p0; auto.
    - intros (c0 & p0 & H & ->); exists (c0, p0); auto.
  Qed.

  Lemma mem_origS : forall S p0,
      PackageSet.In p0 (origS S) <-> W.PackageSet.In (embedPkg p0) S.
  Proof.
    intros S p0; unfold origS; rewrite SOwp.mem_filterMap; split.
    - intros [y [Hy Hu]]; apply unembedPkg_some in Hu; subst y; exact Hy.
    - intro H; exists (embedPkg p0); split;
        [exact H | apply unembedPkg_embed].
  Qed.

  Lemma mem_origPi : forall pi c0 p0,
      ParentRel.In (c0, p0) (origPi pi) <->
      W.ParentRel.In (embedPkg c0, embedPkg p0) pi.
  Proof.
    intros pi c0 p0; unfold origPi; rewrite SOwr.mem_filterMap; split.
    - intros [[c p] [Hy Hu]]; cbn beta iota in Hu.
      destruct (unembedPkg c) as [c1 |] eqn:Ec; [| discriminate Hu].
      destruct (unembedPkg p) as [p1 |] eqn:Ep; [| discriminate Hu].
      injection Hu as -> ->; apply unembedPkg_some in Ec, Ep; subst c p.
      exact Hy.
    - intro H; exists (embedPkg c0, embedPkg p0); split; [exact H |].
      cbn beta iota; rewrite !unembedPkg_embed; reflexivity.
  Qed.

  Lemma origS_embS : forall S, origS (embS S) = S.
  Proof.
    intro S; apply PackageSet.ext; intro p.
    rewrite mem_origS, mem_embS; reflexivity.
  Qed.

  Lemma origPi_embPi : forall pi, origPi (embPi pi) = pi.
  Proof.
    intro pi; apply ParentRel.ext; intros [c p].
    rewrite mem_origPi, mem_embPi; split.
    - intros (c0 & p0 & H & E).
      assert (Ec := f_equal fst E); assert (Ep := f_equal snd E).
      cbn [fst snd] in Ec, Ep; apply embedPkg_inj in Ec, Ep.
      subst; exact H.
    - intro H; exists c, p; auto.
  Qed.

  Lemma mem_unembed_real : forall J p0,
      PackageSet.In p0 (inst_real (unembed J)) <->
      W.PackageSet.In (embedPkg p0) (W.inst_real J).
  Proof. intros J p0; exact (mem_origS (W.inst_real J) p0). Qed.

  Lemma mem_unembed_deps : forall J p0 m vs,
      Source.DependencyRel.In (p0, (m, vs)) (inst_deps (unembed J)) <->
      exists ws, W.Source.DependencyRel.In (embedPkg p0, (inl m, ws))
        (W.inst_deps J) /\ vs = unembedVS ws.
  Proof.
    intros J p0 m vs; unfold unembed; cbn [inst_deps].
    rewrite SOwd.mem_filterMap; split.
    - intros [[p [y ws]] [Hd Hf]]; cbn beta iota in Hf.
      destruct (unembedPkg p) as [p1 |] eqn:Ep; [| discriminate Hf].
      destruct y as [m' | h]; [| discriminate Hf].
      injection Hf as -> -> <-; apply unembedPkg_some in Ep; subst p.
      exists ws; auto.
    - intros [ws [Hd ->]]; exists (embedPkg p0, (inl m, ws)).
      split; [exact Hd |]; cbn beta iota.
      rewrite unembedPkg_embed; reflexivity.
  Qed.

  Lemma mem_unembed_pub : forall J p0 m,
      PublicDependencyRel.In (p0, m) (inst_pub (unembed J)) <->
      W.PublicDependencyRel.In (embedPkg p0, inl m) (W.inst_pub J).
  Proof.
    intros J p0 m; unfold unembed; cbn [inst_pub].
    rewrite SOwu.mem_filterMap; split.
    - intros [[p y] [Hd Hf]]; cbn beta iota in Hf.
      destruct (unembedPkg p) as [p1 |] eqn:Ep; [| discriminate Hf].
      destruct y as [m' | h]; [| discriminate Hf].
      injection Hf as -> ->; apply unembedPkg_some in Ep; subst p.
      exact Hd.
    - intro Hd; exists (embedPkg p0, inl m); split; [exact Hd |].
      cbn beta iota; rewrite unembedPkg_embed; reflexivity.
  Qed.

  Lemma unembed_embedW : forall I, unembed (embedW I) = I.
  Proof.
    intros [R D P r]; unfold unembed at 1; f_equal.
    - apply PackageSet.ext; intro p.
      etransitivity; [apply (mem_unembed_real (embedW (MkInst R D P r))) |].
      cbn [embedW W.inst_real inst_real]; apply mem_embS.
    - apply Source.DependencyRel.ext; intros [p [m vs]].
      etransitivity; [apply (mem_unembed_deps (embedW (MkInst R D P r))) |].
      cbn [embedW W.inst_deps inst_deps]; unfold embDeps; split.
      + intros [ws [Hd ->]]; apply SOd.mem_map in Hd.
        destruct Hd as [[p1 [m1 vs1]] [H1 E]]; cbn beta iota in E.
        assert (E1 := f_equal fst E).
        assert (E2 := f_equal (fun e => fst (snd e)) E).
        assert (E3 := f_equal (fun e => snd (snd e)) E).
        cbn beta in E1, E2, E3; cbn [fst snd] in E1, E2, E3.
        apply embedPkg_inj in E1; injection E2 as E2; subst.
        rewrite unembedVS_embedVSW; exact H1.
      + intro H; exists (embedVSW vs); split;
          [| symmetry; apply unembedVS_embedVSW].
        apply SOd.mem_map; exists (p, (m, vs)); auto.
    - apply PublicDependencyRel.ext; intros [p m].
      etransitivity; [apply (mem_unembed_pub (embedW (MkInst R D P r))) |].
      cbn [embedW W.inst_pub inst_pub]; unfold embPub; split.
      + intro Hd; apply SOu.mem_map in Hd.
        destruct Hd as [[p1 m1] [H1 E]]; cbn beta iota in E.
        assert (E1 := f_equal fst E); assert (E2 := f_equal snd E).
        cbn [fst snd] in E1, E2.
        apply embedPkg_inj in E1; injection E2 as E2; subst; exact H1.
      + intro H; apply SOu.mem_map; exists (p, m); auto.
    - exact (rootOf_embedW (MkInst R D P r)).
  Qed.

  Lemma carried_inl : forall J S pi,
      (forall p, W.PackageSet.In p S -> isInl (fst p) = true) ->
      carriedEnc J S pi = C.PackageSet.empty.
  Proof.
    intros J S pi H; apply C.PackageSet.ext; intro x; unfold carriedEnc.
    rewrite SOwc.mem_filterMap; split;
      [| intro Hx; destruct (C.PackageSet.empty_spec Hx)].
    intros [[[n | h] v] [Hy Hf]]; [cbn in Hf; discriminate Hf |].
    specialize (H _ Hy); discriminate H.
  Qed.

  (* encodeW at an embedded instance is the reduction's encode. *)
  Lemma encodeW_embedW' : forall X S pi,
      W.PackageSet.Subset S (W.inst_real (embedW X)) ->
      encodeW (embedW X) S pi = coreResolution X (origS S) (origPi pi).
  Proof.
    intros X S pi Hs; unfold encodeW.
    rewrite (carried_inl _ _ _ (fun p Hp => embS_inl _ _ (Hs _ Hp))),
      unembed_embedW.
    apply C.PackageSet.ext; intro x; rewrite C.PackageSet.union_spec.
    split; [intros [H | H]; [exact H | destruct (C.PackageSet.empty_spec H)]
           | intro H; left; exact H].
  Qed.

  Theorem encodeW_embedW : forall I S pi,
      encodeW (embedW I) (embS S) (embPi pi) = coreResolution I S pi.
  Proof.
    intros I S pi; unfold encodeW.
    rewrite (carried_inl _ _ _ (embS_inl S)), unembed_embedW, origS_embS,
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
      encodeW (embedW (AsLift.normalForm I)) (embS (fst Sp))
        (embPi (snd Sp)) =
      AsReduction.encode I Sp.
  Proof.
    intros I [S pi] Hres [_ Hdep]; cbn [fst snd] in *.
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

  Lemma mentions_real : forall I0 n v,
      PackageSet.In (n, v) (inst_real I0) -> mentions I0 n = true.
  Proof.
    intros I0 n v H; unfold mentions; apply orb_true_iff; left.
    apply PackageSet.exists_spec'; exists (n, v); split; [exact H |].
    cbn [fst]; apply Lifting.NEqb.eqb_refl.
  Qed.

  Lemma reduceReal_recog : forall X o u,
      C.PackageSet.In (o, u) (reduceReal X) -> recogI X o = true.
  Proof.
    intros X o u H; apply mem_reduceReal in H.
    inversion H as [n v q HR Hq | n v m vs q u' HD Hq _ | n v m vs u' HD _];
      subst; cbn [recogI]; repeat rewrite andb_true_iff.
    - split; [apply PackageSet.mem_spec; exact Hq |].
      exact (mentions_real _ _ _ HR).
    - split; [apply PackageSet.mem_spec; exact Hq |].
      apply carriesb_iff; exists vs; exact HD.
    - apply carriesb_iff; exists vs; exact HD.
  Qed.

  Lemma carriedParents_embedW : forall I S,
      carriedParents (embedW I) S = W.ParentRel.empty.
  Proof.
    intros I S; apply W.ParentRel.ext; intro e; unfold carriedParents.
    rewrite SOdw.mem_unionMap; split;
      [| intro H; destruct (W.ParentRel.empty_spec H)].
    intros [[p [y ws]] [Hd He]].
    cbn [embedW W.inst_deps] in Hd; unfold embDeps in Hd.
    apply SOd.mem_map in Hd.
    destruct Hd as [[p1 [m1 vs1]] [_ E]]; cbn beta iota in E.
    injection E as -> -> ->; cbn [embedPkg fst isInl andb orb] in He.
    destruct (W.ParentRel.empty_spec He).
  Qed.

  (* decodeW at an embedded instance is the embedding of the reduction's
     decode, on any part of the reduction's output. *)
  Theorem decodeW_embedW : forall X S',
      C.PackageSet.Subset S' (reduceReal X) ->
      decodeW (embedW X) S' =
      (embS (visibilityResolution X S'), embPi (parents X S')).
  Proof.
    intros X S' Hsub.
    assert (Hd : decodeS (embedW X) S' = embS (visibilityResolution X S')).
    { unfold decodeS; rewrite unembed_embedW.
      apply W.PackageSet.ext; intro y; rewrite W.PackageSet.union_spec.
      split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
      apply SOcw.mem_filterMap in H; destruct H as [[x u] [Hx Hf]].
      unfold recogName in Hf; rewrite unembed_embedW in Hf.
      cbn [fst] in Hf; rewrite (reduceReal_recog X x u (Hsub _ Hx)) in Hf.
      discriminate Hf. }
    unfold decodeW; rewrite Hd, carriedParents_embedW, unembed_embedW.
    f_equal; apply W.ParentRel.ext; intro e; rewrite W.ParentRel.union_spec.
    split; [intros [H | H]; [exact H | destruct (W.ParentRel.empty_spec H)]
           | intro H; left; exact H].
  Qed.

  (* decodeW at Round-Trip's instance is the embedding of the reduction's
     decode at I, on any part of the reduction's output. *)
  Theorem decodeW_normal : forall I S',
      C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
      decodeW (embedW (AsLift.normalForm I)) S' =
      (embS (fst (AsReduction.decode I S')),
       embPi (snd (AsReduction.decode I S'))).
  Proof.
    intros I S' Hsub.
    unfold AsLift.normalForm, AsReduction.decode; cbn [fst snd].
    rewrite decodeW_embedW, visibilityResolution_normal, parents_normal;
      [reflexivity |].
    rewrite reduceReal_normal; exact Hsub.
  Qed.

  (* Visibility in W, as membership. *)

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

  (* An embedded instance is sound and complete for its reduction. *)

  Lemma inSub_embed : forall J pi p0 x0,
      InSub (inst_pub (unembed J)) (origPi pi) p0 x0 ->
      W.InSub (W.inst_pub J) pi (embedPkg p0) (embedPkg x0).
  Proof.
    intros J pi p0 x0 H.
    induction H as [| n v He | q n v _ IH He Hm]; [apply W.Self | |].
    - apply mem_origPi in He; apply (W.Children _ _ _ _ _ He).
    - apply mem_origPi in He; apply mem_unembed_pub in Hm.
      exact (W.PublicPropagation _ _ _ _ _ _ IH He Hm).
  Qed.

  Lemma orig_res : forall J S pi, W.inst_root J = embedPkg (rootOf J) ->
      W.IsResolution J S pi ->
      IsResolution (unembed J) (origS S) (origPi pi).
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
      split; [apply (mem_origS _ (m, u)); exact HuS |].
      apply (mem_origPi _ (m, u)); exact Hpi.
    - intros n v v' p0 H1 H2; apply mem_origPi in H1, H2.
      exact (Hpif _ _ _ _ H1 H2).
    - intros n v v' _ _ E; exact E.
    - intros c0 p0 H; apply mem_origPi in H.
      destruct (Hps _ _ H) as [H1 H2].
      split; apply mem_origS; assumption.
    - intros p0 Hp n v v' H1 H2; apply mem_origS in Hp.
      apply (inSub_embed J pi p0 (n, v)) in H1.
      apply (inSub_embed J pi p0 (n, v')) in H2.
      exact (Hvv _ Hp (inl n) v v' H1 H2).
  Qed.

  Lemma inSub_unembed : forall X pi0 p0 y,
      W.InSub (W.inst_pub (embedW X)) (embPi pi0) (embedPkg p0) y ->
      exists y0, y = embedPkg y0 /\ InSub (inst_pub X) pi0 p0 y0.
  Proof.
    intros X pi0 p0 y H.
    induction H as [| n v He | q n v _ IH He Hm].
    - exists p0; split; [reflexivity | apply Self].
    - apply mem_embPi in He; destruct He as ([cn cv] & p1 & Hc & E).
      assert (E1 := f_equal fst E); assert (E2 := f_equal snd E).
      cbn [fst snd] in E1, E2; apply embedPkg_inj in E2; subst p1.
      exists (cn, cv); split; [exact E1 | apply Children; exact Hc].
    - destruct IH as [y0 [-> Hy0]].
      apply mem_embPi in He; destruct He as ([cn cv] & p1 & Hc & E).
      assert (E1 := f_equal fst E); assert (E2 := f_equal snd E).
      cbn [fst snd] in E1, E2; apply embedPkg_inj in E2; subst p1.
      cbn [embedW W.inst_pub] in Hm; unfold embPub in Hm.
      apply SOu.mem_map in Hm; destruct Hm as [[p2 m2] [Hp2 E3]].
      cbn beta iota in E3.
      assert (E4 := f_equal fst E3); assert (E5 := f_equal snd E3).
      cbn [fst snd] in E4, E5; apply embedPkg_inj in E4; subst p2.
      unfold embedPkg in E1; cbn [fst snd] in E1.
      injection E1 as En Ev; subst n v.
      injection E5 as E5; subst m2.
      exists (cn, cv); split; [reflexivity |].
      exact (PublicPropagation _ _ _ y0 cn cv Hy0 Hc Hp2).
  Qed.

  Lemma res_embW : forall X S0 pi0, IsResolution X S0 pi0 ->
      W.IsResolution (embedW X) (embS S0) (embPi pi0).
  Proof.
    intros X S0 pi0 [[Hsub Hroot Hpc Hpif Hvg Hps] Hvv].
    cbn [Vis.Concurrent.inst_real Vis.Concurrent.inst_deps
      Vis.Concurrent.inst_root] in *.
    constructor; [constructor |];
      cbn [W.Concurrent.inst_real W.Concurrent.inst_deps
        W.Concurrent.inst_gran W.Concurrent.inst_root embedW W.inst_real
        W.inst_deps W.inst_root W.inst_pub].
    - intros y Hy; apply mem_embS' in Hy; destruct Hy as [p0 [Hp ->]].
      apply mem_embS; exact (Hsub _ Hp).
    - apply mem_embS; exact Hroot.
    - intros y Hy n ws Hd; apply mem_embS' in Hy; destruct Hy as [p0 [Hp ->]].
      unfold embDeps in Hd; apply SOd.mem_map in Hd.
      destruct Hd as [[p1 [m vs]] [H1 E]]; cbn beta iota in E.
      assert (E1 := f_equal fst E).
      assert (E2 := f_equal (fun e => fst (snd e)) E).
      assert (E3 := f_equal (fun e => snd (snd e)) E).
      cbn beta in E1, E2, E3; cbn [fst snd] in E1, E2, E3.
      apply embedPkg_inj in E1; subst p1 n ws.
      destruct (Hpc _ Hp _ _ H1) as [u [Hu [HuS Hpi]]].
      exists u; split; [apply mem_embedVSW; exact Hu |].
      split; [apply (mem_embS _ (m, u)); exact HuS |].
      apply mem_embPi; exists (m, u), p0; auto.
    - intros n v v' p H1 H2; apply mem_embPi in H1, H2.
      destruct H1 as ([m1 u1] & [a1 b1] & H1 & E1).
      destruct H2 as ([m2 u2] & [a2 b2] & H2 & E2).
      unfold embedPkg in E1, E2; cbn [fst snd] in E1, E2.
      injection E1 as En Ev Ep; injection E2 as En' Ev' Ep'.
      subst n v v' p; injection En' as <-; injection Ep' as <- <-.
      exact (Hpif _ _ _ _ H1 H2).
    - intros n v v' _ _ E; exact E.
    - intros c p H; apply mem_embPi in H.
      destruct H as (c0 & p0 & H & E); injection E as -> ->.
      destruct (Hps _ _ H) as [H1 H2]; split; apply mem_embS; assumption.
    - intros p Hp n v v' H1 H2; apply mem_embS' in Hp.
      destruct Hp as [p0 [Hp ->]].
      destruct (inSub_unembed X _ _ _ H1) as ([m1 u1] & E1 & H1').
      destruct (inSub_unembed X _ _ _ H2) as ([m2 u2] & E2 & H2').
      unfold embedPkg in E1, E2; cbn [fst snd] in E1, E2.
      injection E1 as -> ->; injection E2 as <- ->.
      exact (Hvv _ Hp _ _ _ H1' H2').
  Qed.

  Theorem embedW_sound : forall X, Sound (embedW X) (reduce X).
  Proof.
    intros X S pi Hres.
    assert (Hs : W.PackageSet.Subset S (W.inst_real (embedW X)))
      by (destruct Hres as [[Hsub _ _ _ _ _] _]; exact Hsub).
    rewrite (encodeW_embedW' X S pi Hs).
    assert (H := orig_res (embedW X) _ _ (f_equal embedPkg
                   (eq_sym (rootOf_embedW X))) Hres).
    rewrite unembed_embedW in H; exact (visibility_completeness X _ _ H).
  Qed.

  Theorem embedW_complete : forall X, Complete (embedW X) (reduce X).
  Proof.
    intros X S' Hres.
    rewrite decodeW_embedW by exact (C.res_subset _ _ Hres).
    exact (res_embW _ _ _ (visibility_soundness X S' Hres)).
  Qed.

  (* Version sets between W and the core, and package equality. *)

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

  (* The lift.  When the reduction of lift_0 is the core instance,
     set by set, it is lift_0.  Otherwise the root is the only inl
     package, and every other core package and edge is carried as itself,
     with every edge public.  Only the root has the root's name in W, so
     an edge into that name is dropped when it accepts the root's
     version, and otherwise its source gets an edge no package meets. *)

  Definition imageb (x : Package.t) (I' : C.Inst) : bool :=
    C.PackageSet.equal (reduceReal (Lifting.lift x I')) (C.inst_real I') &&
    C.DependencyRel.equal (reduceDeps (Lifting.lift x I'))
      (C.inst_deps I') &&
    ceqb (embedRoot x) (C.inst_root I').

  Definition rootName (x : Package.t) : Name.t := Name.Occurrence (fst x) x.
  Definition stopName (x : Package.t) : Name.t :=
    Name.Agreement (fst x) (snd x) (fst x).

  Definition wPkg (x : Package.t) (q : C.Package.t) : W.Package.t :=
    if ceqb q (embedRoot x) then embedPkg x else fromCore q.

  Module SOcwd := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.
  Module SOwdu := SetOps W.Source.DependencyElt W.PublicDependencyElt
    W.Source.DependencyRel W.PublicDependencyRel.

  Definition carryDeps (x : Package.t) (I' : C.Inst) :
      W.Source.DependencyRel.t :=
    W.Source.DependencyRel.union
      (SOcwd.filterMap (fun '(p, (y, ws)) =>
          if neqb y (rootName x)
          then if C.VSet.mem (snd x) ws then None
               else Some (wPkg x p, (inr (stopName x), W.VSet.empty))
          else Some (wPkg x p, (inr y, toWVS ws)))
        (C.inst_deps I'))
      (if C.PackageSet.mem (embedRoot x) (C.inst_real I')
       then W.Source.DependencyRel.empty
       else W.Source.DependencyRel.singleton
              (embedPkg x, (inr (stopName x), W.VSet.empty))).

  Definition carryAll (x : Package.t) (I' : C.Inst) : W.Inst :=
    W.MkInst
      (W.PackageSet.add (embedPkg x)
         (SOcw.filterMap (fun q =>
             if neqb (fst q) (rootName x) then None else Some (fromCore q))
            (C.inst_real I')))
      (carryDeps x I')
      (SOwdu.map (fun '(p, (y, _)) => (p, y)) (carryDeps x I'))
      (embedPkg x).

  Definition liftImage (x : Package.t) (I' : C.Inst) : W.Inst :=
    if imageb x I' then embedW (Lifting.lift x I') else carryAll x I'.

  (* The image branch. *)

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

  Theorem image_correct : forall x I', imageb x I' = true ->
      Sound (embedW (Lifting.lift x I')) I' /\
      Complete (embedW (Lifting.lift x I')) I'.
  Proof.
    intros x I' H.
    assert (Hs := embedW_sound (Lifting.lift x I')).
    assert (Hc := embedW_complete (Lifting.lift x I')).
    rewrite (image_reduce _ _ H) in Hs, Hc; exact (conj Hs Hc).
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

  (* What the carried lift is, as membership. *)

  Lemma fromCore_inj : forall q q', fromCore q = fromCore q' -> q = q'.
  Proof.
    intros q q' E; assert (H := f_equal toCore E).
    rewrite !toCore_fromCore in H; injection H as ->; reflexivity.
  Qed.

  Lemma wPkg_cases : forall x q,
      (q = embedRoot x /\ wPkg x q = embedPkg x) \/
      (q <> embedRoot x /\ wPkg x q = fromCore q).
  Proof.
    intros x q; unfold wPkg; destruct (ceqb q (embedRoot x)) eqn:E.
    - left; split; [apply ceqb_iff; exact E | reflexivity].
    - right; split; [intro H; apply ceqb_iff in H; congruence
                    | reflexivity].
  Qed.

  Lemma neqb_refl : forall a, neqb a a = true.
  Proof. intro a; apply neqb_iff; reflexivity. Qed.

  Lemma wPkg_root : forall x, wPkg x (embedRoot x) = embedPkg x.
  Proof.
    intro x; unfold wPkg.
    rewrite (proj2 (ceqb_iff (embedRoot x) (embedRoot x)) eq_refl).
    reflexivity.
  Qed.

  Lemma name_embedRoot : forall x n v,
      (n, v) = embedRoot x -> n = rootName x.
  Proof.
    intros x n v E; unfold embedRoot in E; injection E as -> _; reflexivity.
  Qed.

  Lemma wPkg_inj : forall x q q', wPkg x q = wPkg x q' -> q = q'.
  Proof.
    intros x q q' E.
    destruct (wPkg_cases x q) as [[-> E1] | [_ E1]];
      destruct (wPkg_cases x q') as [[-> E2] | [_ E2]]; try reflexivity;
      rewrite E1, E2 in E;
      try (unfold embedPkg, fromCore in E; discriminate E).
    exact (fromCore_inj _ _ E).
  Qed.

  Lemma mem_carryAll_real : forall x I' p,
      W.PackageSet.In p (W.inst_real (carryAll x I')) <->
      p = embedPkg x \/
      (exists q, C.PackageSet.In q (C.inst_real I') /\
         neqb (fst q) (rootName x) = false /\ p = fromCore q).
  Proof.
    intros x I' p; cbn [carryAll W.inst_real].
    rewrite W.PackageSet.add_spec, SOcw.mem_filterMap.
    apply or_iff_compat_l; split.
    - intros [q [Hq Hf]]; destruct (neqb (fst q) (rootName x)) eqn:E;
        [discriminate Hf |].
      injection Hf as <-; exists q; auto.
    - intros (q & Hq & E & ->); exists q; split; [exact Hq |].
      rewrite E; reflexivity.
  Qed.

  Lemma mem_carryDeps : forall x I' p y ws,
      W.Source.DependencyRel.In (p, (y, ws)) (carryDeps x I') <->
      (exists q ws0,
         C.DependencyRel.In (q, (rootName x, ws0)) (C.inst_deps I') /\
         C.VSet.mem (snd x) ws0 = false /\ p = wPkg x q /\
         y = inr (stopName x) /\ ws = W.VSet.empty) \/
      (exists q y0 ws0, C.DependencyRel.In (q, (y0, ws0)) (C.inst_deps I') /\
         neqb y0 (rootName x) = false /\ p = wPkg x q /\ y = inr y0 /\
         ws = toWVS ws0) \/
      (C.PackageSet.mem (embedRoot x) (C.inst_real I') = false /\
       p = embedPkg x /\ y = inr (stopName x) /\ ws = W.VSet.empty).
  Proof.
    intros x I' p y ws; unfold carryDeps.
    rewrite W.Source.DependencyRel.union_spec, SOcwd.mem_filterMap.
    split.
    - intros [[[q [y0 ws0]] [Hd Hf]] | H].
      + cbn beta iota in Hf.
        destruct (neqb y0 (rootName x)) eqn:Ey.
        * apply neqb_iff in Ey; subst y0.
          destruct (C.VSet.mem (snd x) ws0) eqn:Ew; [discriminate Hf |].
          injection Hf as <- <- <-; left; exists q, ws0; auto.
        * injection Hf as <- <- <-; right; left; exists q, y0, ws0; auto.
      + right; right.
        destruct (C.PackageSet.mem (embedRoot x) (C.inst_real I')) eqn:Er;
          [destruct (W.Source.DependencyRel.empty_spec H) |].
        apply W.Source.DependencyRel.singleton_spec in H.
        injection H as -> -> ->; auto.
    - intros [(q & ws0 & Hd & Ew & -> & -> & ->)
             | [(q & y0 & ws0 & Hd & Ey & -> & -> & ->)
               | (Er & -> & -> & ->)]].
      + left; exists (q, (rootName x, ws0)); split; [exact Hd |].
        cbn beta iota.
        rewrite (proj2 (neqb_iff (rootName x) (rootName x)) eq_refl), Ew.
        reflexivity.
      + left; exists (q, (y0, ws0)); split; [exact Hd |].
        cbn beta iota; rewrite Ey; reflexivity.
      + right; rewrite Er; apply W.Source.DependencyRel.singleton_spec.
        reflexivity.
  Qed.

  Lemma mem_carryAll_pub : forall x I' p y,
      W.PublicDependencyRel.In (p, y) (W.inst_pub (carryAll x I')) <->
      exists ws, W.Source.DependencyRel.In (p, (y, ws)) (carryDeps x I').
  Proof.
    intros x I' p y; cbn [carryAll W.inst_pub]; rewrite SOwdu.mem_map.
    split.
    - intros [[p' [y' ws]] [H E]]; cbn beta iota in E.
      injection E as -> ->; exists ws; exact H.
    - intros [ws H]; exists (p, (y, ws)); auto.
  Qed.

  Lemma carryDeps_inr : forall x I' p y ws,
      W.Source.DependencyRel.In (p, (y, ws)) (carryDeps x I') ->
      isInl y = false.
  Proof.
    intros x I' p y ws H; apply mem_carryDeps in H.
    destruct H as [(q & ws0 & _ & _ & _ & -> & _)
                  | [(q & y0 & ws0 & _ & _ & _ & -> & _)
                    | (_ & _ & -> & _)]];
      reflexivity.
  Qed.

  Definition rootOnly (x : Package.t) : Inst :=
    MkInst (PackageSet.singleton x) Source.DependencyRel.empty
      PublicDependencyRel.empty x.

  Lemma unembed_carryAll : forall x I', unembed (carryAll x I') = rootOnly x.
  Proof.
    intros [xn xv] I'; unfold unembed at 1, rootOnly; f_equal.
    - apply PackageSet.ext; intro p.
      etransitivity; [apply (mem_unembed_real (carryAll (xn, xv) I')) |].
      rewrite mem_carryAll_real, PackageSet.singleton_spec; split.
      + intros [E | (q & _ & _ & E)]; [exact (embedPkg_inj _ _ E) |].
        unfold embedPkg, fromCore in E; discriminate E.
      + intros ->; left; reflexivity.
    - apply Source.DependencyRel.ext; intros [p [m vs]].
      etransitivity; [apply (mem_unembed_deps (carryAll (xn, xv) I')) |].
      split; [intros [ws [H _]]; exfalso
             | intro H; destruct (Source.DependencyRel.empty_spec H)].
      cbn [carryAll W.inst_deps] in H.
      assert (E := carryDeps_inr _ _ _ _ _ H); discriminate E.
    - apply PublicDependencyRel.ext; intros [p m].
      etransitivity; [apply (mem_unembed_pub (carryAll (xn, xv) I')) |].
      split; [intro H; exfalso
             | intro H; destruct (PublicDependencyRel.empty_spec H)].
      apply mem_carryAll_pub in H; destruct H as [ws H].
      assert (E := carryDeps_inr _ _ _ _ _ H); discriminate E.
  Qed.

  Lemma origins_rootOnly : forall x q,
      PackageSet.In q (origins (rootOnly x)) <-> q = x.
  Proof.
    intros x q; rewrite mem_origins; cbn [rootOnly inst_real inst_root].
    split.
    - intros [-> | [H _]]; [reflexivity |].
      apply PackageSet.singleton_spec in H; exact H.
    - intros ->; left; reflexivity.
  Qed.

  Lemma recog_rootOnly : forall x y,
      recogI (rootOnly x) y = true <-> y = rootName x.
  Proof.
    intros x [n q | n v m q | n v m]; unfold rootName; cbn [recogI];
      split; intro H.
    - apply andb_true_iff in H; destruct H as [Hq Hm].
      apply PackageSet.mem_spec, origins_rootOnly in Hq; subst q.
      unfold mentions in Hm; apply orb_true_iff in Hm.
      destruct Hm as [Hm | Hm].
      + apply PackageSet.exists_spec' in Hm; destruct Hm as [p [Hp Hb]].
        cbn [rootOnly inst_real] in Hp.
        apply PackageSet.singleton_spec in Hp; subst p.
        cbn beta in Hb; apply Lifting.NEqb.eqb_true_iff in Hb.
        subst n; reflexivity.
      + apply Source.DependencyRel.exists_spec' in Hm.
        destruct Hm as [e [He _]].
        destruct (Source.DependencyRel.empty_spec He).
    - injection H as -> ->; apply andb_true_iff; split.
      + apply PackageSet.mem_spec, origins_rootOnly; reflexivity.
      + apply (mentions_real _ _ (snd x)); cbn [rootOnly inst_real].
        apply PackageSet.singleton_spec; destruct x; reflexivity.
    - exfalso; apply andb_true_iff in H; destruct H as [_ H].
      apply carriesb_iff in H; destruct H as [vs H].
      destruct (Source.DependencyRel.empty_spec H).
    - discriminate H.
    - exfalso; apply carriesb_iff in H; destruct H as [vs H].
      destruct (Source.DependencyRel.empty_spec H).
    - discriminate H.
  Qed.

  Lemma vis_rootOnly : forall x S' p,
      PackageSet.In p (visibilityResolution (rootOnly x) S') <->
      p = x /\ C.PackageSet.In (embedRoot x) S'.
  Proof.
    intros [xn xv] S' [n v]; rewrite mem_visibilityResolution.
    cbn [rootOnly inst_real]; rewrite PackageSet.singleton_spec; split.
    - intros [E [q [Hq H]]]; apply origins_rootOnly in Hq; subst q.
      injection E as -> ->; split; [reflexivity | exact H].
    - intros [E H]; injection E as -> ->; split; [reflexivity |].
      exists (xn, xv); split; [apply origins_rootOnly; reflexivity |].
      exact H.
  Qed.

  Lemma coreRes_rootOnly : forall x S pi q,
      (forall p, PackageSet.In p S -> p = x) ->
      C.PackageSet.In q (coreResolution (rootOnly x) S pi) ->
      q = embedRoot x.
  Proof.
    intros x S pi q Hs H; apply mem_coreResolution in H.
    destruct H as [n v q0 HS Hq _ _ | n v m vs q0 u HD _ _ _ _ _ _
                  | n v m vs u HD _ _ _].
    - apply origins_rootOnly in Hq; apply Hs in HS; subst; reflexivity.
    - destruct (Source.DependencyRel.empty_spec HD).
    - destruct (Source.DependencyRel.empty_spec HD).
  Qed.

  Lemma coreRes_rootOnly_root : forall x S pi, PackageSet.In x S ->
      C.PackageSet.In (embedRoot x) (coreResolution (rootOnly x) S pi).
  Proof.
    intros [xn xv] S pi H; apply mem_coreResolution.
    apply (CoreOccurrence (rootOnly (xn, xv)) S pi xn xv (xn, xv));
      [exact H | apply origins_rootOnly; reflexivity | left; reflexivity
      | apply Self].
  Qed.

  Lemma mem_carriedEnc : forall J S pi q,
      C.PackageSet.In q (carriedEnc J S pi) <->
      W.PackageSet.In (fromCore q) S /\
      W.InSub (W.inst_pub J) pi (W.inst_root J) (fromCore q).
  Proof.
    intros J S pi q; unfold carriedEnc; rewrite SOwc.mem_filterMap; split.
    - intros [p [Hp Hf]].
      destruct (toCore p) as [q' |] eqn:Et; [| discriminate Hf].
      destruct (visibleW J pi p) eqn:Hv; [| discriminate Hf].
      injection Hf as <-; apply fromCore_toCore in Et; subst p.
      apply visibleW_iff in Hv; split; assumption.
    - intros [Hp Hv]; exists (fromCore q); split; [exact Hp |].
      rewrite toCore_fromCore; cbn beta iota.
      rewrite (proj2 (visibleW_iff _ _ _) Hv); reflexivity.
  Qed.

  Lemma mem_carriedParents : forall J S c p,
      W.ParentRel.In (c, p) (carriedParents J S) <->
      exists ws, W.Source.DependencyRel.In (p, (fst c, ws)) (W.inst_deps J) /\
        isInl (fst p) && isInl (fst c) = false /\
        W.PackageSet.In p S /\ W.VSet.In (snd c) ws /\ W.PackageSet.In c S.
  Proof.
    intros J S [y u] p; unfold carriedParents; rewrite SOdw.mem_unionMap.
    cbn [fst snd]; split.
    - intros [[p' [y' ws]] [Hd He]]; cbn beta iota in He.
      destruct (isInl (fst p') && isInl y') eqn:E1;
        [destruct (W.ParentRel.empty_spec He) |].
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

  Lemma parents_rootOnly : forall x S' c p,
      ~ ParentRel.In (c, p) (parents (rootOnly x) S').
  Proof.
    intros x S' [m u] [n v] H; apply mem_parents in H.
    destruct H as (vs & HD & _).
    destruct (Source.DependencyRel.empty_spec HD).
  Qed.

  Lemma inSubW_mem : forall pub pi S p y,
      (forall c p', W.ParentRel.In (c, p') pi -> W.PackageSet.In c S) ->
      W.PackageSet.In p S -> W.InSub pub pi p y -> W.PackageSet.In y S.
  Proof.
    intros pub pi S p y Hps Hp H.
    induction H as [| n v He | q n v _ IH He _];
      [exact Hp | exact (Hps _ _ He) | exact (Hps _ _ He)].
  Qed.

  (* The carried lift is sound and complete whenever the core root is the
     embedding of the root. *)

  Lemma enc_carryAll : forall x I' S pi,
      W.PackageSet.Subset S (W.inst_real (carryAll x I')) ->
      forall q, C.PackageSet.In q (encodeW (carryAll x I') S pi) ->
      q = embedRoot x \/
      (W.PackageSet.In (fromCore q) S /\
       W.InSub (W.inst_pub (carryAll x I')) pi (embedPkg x) (fromCore q)).
  Proof.
    intros x I' S pi Hs q H; unfold encodeW in H.
    rewrite unembed_carryAll in H.
    apply C.PackageSet.union_spec in H; destruct H as [H | H].
    - left; apply (coreRes_rootOnly x (origS S) (origPi pi)); [| exact H].
      intros p0 Hp; apply mem_origS, Hs, mem_carryAll_real in Hp.
      destruct Hp as [E | (q' & _ & _ & E)]; [exact (embedPkg_inj _ _ E) |].
      unfold embedPkg, fromCore in E; discriminate E.
    - right; exact (proj1 (mem_carriedEnc _ _ _ _) H).
  Qed.

  Lemma carried_real : forall x I' q,
      W.PackageSet.In (fromCore q) (W.inst_real (carryAll x I')) ->
      C.PackageSet.In q (C.inst_real I') /\
      neqb (fst q) (rootName x) = false.
  Proof.
    intros x I' q H; apply mem_carryAll_real in H.
    destruct H as [E | (q' & Hq & E & E')];
      [unfold embedPkg, fromCore in E; discriminate E |].
    apply fromCore_inj in E'; subst q'; auto.
  Qed.

  Theorem carry_sound : forall x I', C.inst_root I' = embedRoot x ->
      Sound (carryAll x I') I'.
  Proof.
    intros x I' Hrt S pi Hres.
    pose proof Hres as [[Hsub Hroot Hpc _ _ _] Hvv].
    cbn [W.Concurrent.inst_real W.Concurrent.inst_deps
      W.Concurrent.inst_root] in Hsub, Hroot, Hpc.
    assert (Hstep : forall p y ws, W.PackageSet.In p S ->
              W.Source.DependencyRel.In (p, (y, ws)) (carryDeps x I') ->
              exists u, W.VSet.In u ws /\ W.PackageSet.In (y, u) S /\
                W.ParentRel.In ((y, u), p) pi)
      by (intros p y ws Hp Hd; exact (Hpc _ Hp _ _ Hd)).
    assert (Hreal : C.PackageSet.In (embedRoot x) (C.inst_real I')).
    { destruct (C.PackageSet.mem (embedRoot x) (C.inst_real I')) eqn:Er;
        [apply C.PackageSet.mem_spec; exact Er | exfalso].
      assert (Hd : W.Source.DependencyRel.In
                     (embedPkg x, (inr (stopName x), W.VSet.empty))
                     (carryDeps x I'))
        by (apply mem_carryDeps; right; right; auto).
      destruct (Hstep _ _ _ Hroot Hd) as [u [Hu _]].
      destruct (W.VSet.empty_spec Hu). }
    assert (Henc := enc_carryAll x I' S pi Hsub).
    assert (Hwp : forall q,
               C.PackageSet.In q (encodeW (carryAll x I') S pi) ->
               W.PackageSet.In (wPkg x q) S /\
               W.InSub (W.inst_pub (carryAll x I')) pi (embedPkg x)
                 (wPkg x q)).
    { intros q Hq; destruct (Henc q Hq) as [-> | [HqS Hv]].
      - rewrite wPkg_root; split; [exact Hroot | apply W.Self].
      - destruct (carried_real x I' q (Hsub _ HqS)) as [_ En].
        destruct (wPkg_cases x q) as [[-> _] | [_ ->]]; [| auto].
        unfold embedRoot, rootName in En; cbn [fst] in En.
        rewrite neqb_refl in En; discriminate En. }
    assert (HrE : C.PackageSet.In (embedRoot x)
                    (encodeW (carryAll x I') S pi)).
    { unfold encodeW; apply C.PackageSet.union_spec; left.
      rewrite unembed_carryAll; apply coreRes_rootOnly_root.
      apply mem_origS; exact Hroot. }
    constructor.
    - intros q Hq; destruct (Henc q Hq) as [-> | [HqS _]]; [exact Hreal |].
      exact (proj1 (carried_real x I' q (Hsub _ HqS))).
    - rewrite Hrt; exact HrE.
    - intros q Hq y ws Hd; destruct (Hwp q Hq) as [HpS Hv].
      destruct (neqb y (rootName x)) eqn:Ey.
      + apply neqb_iff in Ey; subst y.
        destruct (C.VSet.mem (snd x) ws) eqn:Ew.
        * exists (snd x); split; [apply C.VSet.mem_spec; exact Ew |].
          exact HrE.
        * exfalso.
          assert (Hd' : W.Source.DependencyRel.In
                          (wPkg x q, (inr (stopName x), W.VSet.empty))
                          (carryDeps x I'))
            by (apply mem_carryDeps; left; exists q, ws; auto).
          destruct (Hstep _ _ _ HpS Hd') as [u [Hu _]].
          destruct (W.VSet.empty_spec Hu).
      + assert (Hd' : W.Source.DependencyRel.In
                        (wPkg x q, (inr y, toWVS ws)) (carryDeps x I'))
          by (apply mem_carryDeps; right; left; exists q, y, ws; auto).
        destruct (Hstep _ _ _ HpS Hd') as [u [Hu [HuS Hpi]]].
        exists u; split; [apply mem_toWVS; exact Hu |].
        unfold encodeW; apply C.PackageSet.union_spec; right.
        apply mem_carriedEnc; split; [exact HuS |].
        apply (W.PublicPropagation _ _ _ (wPkg x q) (inr y) u Hv Hpi).
        apply mem_carryAll_pub; exists (toWVS ws); exact Hd'.
    - intros n v v' H1 H2.
      destruct (Henc _ H1) as [E1 | [HS1 Hv1]];
        destruct (Henc _ H2) as [E2 | [HS2 Hv2]].
      + congruence.
      + exfalso; destruct (carried_real x I' _ (Hsub _ HS2)) as [_ En].
        apply name_embedRoot in E1; cbn [fst] in En; subst n.
        rewrite neqb_refl in En; discriminate En.
      + exfalso; destruct (carried_real x I' _ (Hsub _ HS1)) as [_ En].
        apply name_embedRoot in E2; cbn [fst] in En; subst n.
        rewrite neqb_refl in En; discriminate En.
      + exact (Hvv _ Hroot (inr n) v v' Hv1 Hv2).
  Qed.

  Section CarryComplete.
    Variables (x : Package.t) (I' : C.Inst) (S' : C.PackageSet.t).
    Hypothesis Hrt : C.inst_root I' = embedRoot x.
    Hypothesis Hres : C.IsResolution I' S'.

    Let HrS : C.PackageSet.In (embedRoot x) S'.
    Proof. rewrite <- Hrt; exact (C.res_root_mem _ _ Hres). Qed.

    Let Hname : forall q, C.PackageSet.In q S' -> q <> embedRoot x ->
        neqb (fst q) (rootName x) = false.
    Proof.
      intros [h v] Hq Hne; cbn [fst]; destruct (neqb h (rootName x)) eqn:E;
        [exfalso | reflexivity].
      apply neqb_iff in E; subst h; apply Hne.
      rewrite (C.res_version_unique _ _ Hres _ _ _ Hq HrS); reflexivity.
    Qed.

    Lemma mem_decodeS_carry : forall y,
        W.PackageSet.In y (decodeS (carryAll x I') S') <->
        exists q, C.PackageSet.In q S' /\ y = wPkg x q.
    Proof.
      intro y; unfold decodeS; rewrite unembed_carryAll.
      rewrite W.PackageSet.union_spec, mem_embS', SOcw.mem_filterMap.
      split.
      - intros [[p0 [Hp ->]] | [q [Hq Hf]]].
        + apply vis_rootOnly in Hp; destruct Hp as [-> _].
          exists (embedRoot x); split; [exact HrS | symmetry; apply wPkg_root].
        + destruct (recogName (carryAll x I') (fst q)) eqn:Er;
            cbn beta iota in Hf; [discriminate Hf |].
          injection Hf as <-; exists q; split; [exact Hq |].
          destruct (wPkg_cases x q) as [[-> _] | [_ ->]]; [| reflexivity].
          unfold recogName in Er; rewrite unembed_carryAll in Er.
          assert (E := proj2 (recog_rootOnly x (fst (embedRoot x))) eq_refl).
          rewrite E in Er; discriminate Er.
      - intros [q [Hq ->]].
        destruct (wPkg_cases x q) as [[-> ->] | [Hne ->]].
        + left; exists x; split; [apply vis_rootOnly; auto | reflexivity].
        + right; exists q; split; [exact Hq |].
          unfold recogName; rewrite unembed_carryAll.
          destruct (recogI (rootOnly x) (fst q)) eqn:Er; [| reflexivity].
          apply recog_rootOnly in Er.
          assert (E := proj2 (neqb_iff _ _) Er).
          rewrite (Hname q Hq Hne) in E; discriminate E.
    Qed.

    Lemma decodeS_unique : forall n v v',
        W.PackageSet.In (n, v) (decodeS (carryAll x I') S') ->
        W.PackageSet.In (n, v') (decodeS (carryAll x I') S') -> v = v'.
    Proof.
      intros n v v' H1 H2; apply mem_decodeS_carry in H1, H2.
      destruct H1 as [[h1 u1] [Hq1 E1]]; destruct H2 as [[h2 u2] [Hq2 E2]].
      destruct (wPkg_cases x (h1, u1)) as [[_ W1] | [_ W1]];
        destruct (wPkg_cases x (h2, u2)) as [[_ W2] | [_ W2]];
        rewrite W1 in E1; rewrite W2 in E2;
        assert (A1 := f_equal fst E1); assert (B1 := f_equal snd E1);
        assert (A2 := f_equal fst E2); assert (B2 := f_equal snd E2);
        cbn [fst snd embedPkg fromCore] in A1, B1, A2, B2; subst v v'.
      - reflexivity.
      - rewrite A1 in A2; discriminate A2.
      - rewrite A1 in A2; discriminate A2.
      - rewrite A1 in A2; injection A2 as <-.
        exact (C.res_version_unique _ _ Hres _ _ _ Hq1 Hq2).
    Qed.

    Lemma pi_carry : forall c p,
        W.ParentRel.In (c, p) (snd (decodeW (carryAll x I') S')) ->
        exists ws, W.Source.DependencyRel.In (p, (fst c, ws))
            (carryDeps x I') /\
          W.PackageSet.In p (decodeS (carryAll x I') S') /\
          W.VSet.In (snd c) ws /\
          W.PackageSet.In c (decodeS (carryAll x I') S').
    Proof.
      intros c p H; cbn [decodeW snd] in H.
      apply W.ParentRel.union_spec in H; destruct H as [H | H].
      - apply mem_embPi in H; destruct H as (c0 & p0 & H & _).
        rewrite unembed_carryAll in H.
        destruct (parents_rootOnly _ _ _ _ H).
      - apply mem_carriedParents in H.
        destruct H as (ws & Hd & _ & Hp & Hu & Hc).
        exists ws; auto.
    Qed.

    Theorem carry_complete_at :
        W.IsResolution (carryAll x I') (fst (decodeW (carryAll x I') S'))
          (snd (decodeW (carryAll x I') S')).
    Proof.
      assert (Hps : forall c p,
                 W.ParentRel.In (c, p) (snd (decodeW (carryAll x I') S')) ->
                 W.PackageSet.In c (decodeS (carryAll x I') S'))
        by (intros c p H; destruct (pi_carry c p H) as (? & _ & _ & _ & ?);
            assumption).
      constructor; [constructor |];
        cbn [W.Concurrent.inst_real W.Concurrent.inst_deps
          W.Concurrent.inst_gran W.Concurrent.inst_root];
        cbn [decodeW fst snd].
      - intros y Hy; apply mem_decodeS_carry in Hy.
        destruct Hy as [q [Hq ->]]; apply mem_carryAll_real.
        destruct (wPkg_cases x q) as [[-> ->] | [Hne ->]]; [left; reflexivity
          | right].
        exists q; split; [exact (C.res_subset _ _ Hres _ Hq) |].
        split; [exact (Hname q Hq Hne) | reflexivity].
      - apply mem_decodeS_carry; exists (embedRoot x); split; [exact HrS |].
        rewrite wPkg_root; reflexivity.
      - intros p Hp y ws Hd.
        destruct (proj1 (mem_decodeS_carry p) Hp) as [q [Hq Ep]].
        apply mem_carryDeps in Hd.
        destruct Hd as [(q0 & ws0 & Hd & Ew & E & _)
                       | [(q0 & y0 & ws0 & Hd & Ey & E & -> & ->)
                         | (Er & _)]].
        + exfalso; rewrite Ep in E; apply wPkg_inj in E; subst q0.
          destruct (C.res_dep_closure _ _ Hres _ Hq _ _ Hd)
            as [u [Hu HuS]].
          assert (Eu := C.res_version_unique _ _ Hres _ _ _ HuS HrS).
          subst u; rewrite (proj2 (C.VSet.mem_spec _ _) Hu) in Ew.
          discriminate Ew.
        + rewrite Ep in E; apply wPkg_inj in E; subst q0.
          destruct (C.res_dep_closure _ _ Hres _ Hq _ _ Hd)
            as [u [Hu HuS]].
          assert (Hne : (y0, u) <> embedRoot x)
            by (intro E; apply name_embedRoot in E; subst y0;
                rewrite neqb_refl in Ey; discriminate Ey).
          assert (Hw : wPkg x (y0, u) = (inr y0, u))
            by (destruct (wPkg_cases x (y0, u)) as [[E _] | [_ ->]];
                [contradiction | reflexivity]).
          assert (HuD : W.PackageSet.In (inr y0, u)
                          (decodeS (carryAll x I') S'))
            by (apply mem_decodeS_carry; exists (y0, u);
                split; [exact HuS | rewrite Hw; reflexivity]).
          exists u; split; [apply mem_toWVS; exact Hu |].
          split; [exact HuD |].
          cbn [decodeW snd]; apply W.ParentRel.union_spec; right.
          apply mem_carriedParents; exists (toWVS ws0); cbn [fst snd].
          split; [| split; [| split; [exact Hp |
                                      split; [apply mem_toWVS; exact Hu
                                             | exact HuD]]]].
          * rewrite Ep; apply mem_carryDeps; right; left.
            exists q, y0, ws0; auto.
          * apply andb_false_iff; right; reflexivity.
        + exfalso; rewrite (proj2 (C.PackageSet.mem_spec _ _)
                              (C.res_subset _ _ Hres _ HrS)) in Er.
          discriminate Er.
      - intros n v v' p H1 H2.
        exact (decodeS_unique _ _ _ (Hps _ _ H1) (Hps _ _ H2)).
      - intros n v v' _ _ E; exact E.
      - intros c p H; destruct (pi_carry c p H) as (? & _ & Hp & _ & Hc).
        auto.
      - intros p Hp n v v' H1 H2.
        exact (decodeS_unique _ _ _
                 (inSubW_mem _ _ _ _ _ Hps Hp H1)
                 (inSubW_mem _ _ _ _ _ Hps Hp H2)).
    Qed.
  End CarryComplete.

  Theorem carry_complete : forall x I', C.inst_root I' = embedRoot x ->
      Complete (carryAll x I') I'.
  Proof. intros x I' Hrt S' Hres; exact (carry_complete_at x I' S' Hrt Hres).
  Qed.

  (* The restriction is the root tie alone. *)
  Definition StructuralHyp (x : Package.t) (I' : C.Inst) : Prop :=
    C.inst_root I' = embedRoot x.

  Theorem liftImage_correct : forall x I', StructuralHyp x I' ->
      Sound (liftImage x I') I' /\ Complete (liftImage x I') I'.
  Proof.
    intros x I' H; unfold liftImage.
    destruct (imageb x I') eqn:E; [exact (image_correct _ _ E) |].
    exact (conj (carry_sound _ _ H) (carry_complete _ _ H)).
  Qed.

  Lemma liftImage_root : forall x I',
      W.inst_root (liftImage x I') = embedPkg x.
  Proof. intros x I'; unfold liftImage; destruct (imageb x I'); reflexivity.
  Qed.

  (* So every core instance with the root tie is liftable. *)
  Theorem liftable : forall x I', StructuralHyp x I' -> Liftable x I'.
  Proof.
    intros x I' H; exists (liftImage x I').
    exact (conj (liftImage_root x I') (liftImage_correct x I' H)).
  Qed.

  Module AsCarryingLift <: IsCarryingLift.
    Definition lift := liftImage.
    Definition lift_round_trip I (_ : AsLift.RoundTripHyp I) :
        lift (AsLift.liftInput I) (AsReduction.reduce I) =
        embedW (AsLift.normalForm I) := liftImage_round_trip I.
    Definition StructuralHyp := StructuralHyp.
    Definition structural_hyp_reduce I (_ : AsReduction.SoundnessHyp I)
        (_ : AsReduction.CompletenessHyp I) (_ : AsLift.RoundTripHyp I) :
        StructuralHyp (AsLift.liftInput I) (AsReduction.reduce I) :=
      eq_refl.
    Definition lift_correct x I' (_ : Liftable x I') (H : StructuralHyp x I')
        : Sound (lift x I') I' /\ Complete (lift x I') I' :=
      liftImage_correct x I' H.
  End AsCarryingLift.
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


(* Examples, decided by membership booleans.  For each core instance and
   one of its resolutions S', decOK checks that the lift's decode of S' is
   a resolution of W and encodes back to S'. *)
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
  Definition tagEq (n m : S.TagOT.t) : bool :=
    match S.TagOT.compare n m with Eq => true | _ => false end.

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
        existsb (fun q => tagEq n (fst q) && W.VSet.mem (snd q) vs &&
                          W.ParentRel.mem (q, p) P) Sl)
      (W.Source.DependencyRel.elements (W.inst_deps J)) &&
    forallb (fun '((c, p)) => forallb (fun '((c', p')) =>
        negb (S.wpeqb p p' && tagEq (fst c) (fst c')) || S.wpeqb c c') Pl)
      Pl &&
    forallb (fun '((c, p)) =>
        W.PackageSet.mem c SS && W.PackageSet.mem p SS) Pl &&
    forallb (fun p =>
        let X := W.PackageSet.elements (S.subW (W.inst_pub J) P p) in
        forallb (fun a => forallb (fun b =>
            negb (tagEq (fst a) (fst b)) || Nat.eqb (snd a) (snd b)) X) X)
      Sl.

  Definition decOK (J : W.Inst) (I' : C.Inst) (Sl : list C.Package.t) :
      bool :=
    let d := S.decodeW J (C.PackageSet.ofList Sl) in
    coreOK I' Sl &&
    wOK J (W.PackageSet.elements (fst d)) (W.ParentRel.elements (snd d)) &&
    C.PackageSet.equal (S.encodeW J (fst d) (snd d)) (C.PackageSet.ofList Sl).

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

  Definition r0 : nat * nat := (0, 0).
  Definition p0 : nat * nat := (1, 0).
  Definition lift := S.liftImage r0.

  (* (a) The reduction of a small instance with a private dependency: the
     root (0,0) needs 1 at 0 and 2 at 1; (1,0) needs 2 at 0, privately.
     It passes the image test, and the lift is the instance. *)
  Definition aI : Vis.Inst :=
    mkVis [(0, 0); (1, 0); (2, 0); (2, 1)]
      [((0, 0), (1, vsl [0])); ((0, 0), (2, vsl [1]));
       ((1, 0), (2, vsl [0]))] [] r0.
  Definition aCore := R.reduce aI.
  Definition aEnc :=
    [occ 0 r0 0; occ 1 r0 0; occ 2 r0 1; occ 1 p0 0; occ 2 p0 0;
     itm 0 0 1 r0 0; itm 0 0 2 r0 1; itm 1 0 2 p0 0;
     agr 0 0 1 0; agr 0 0 2 1; agr 1 0 2 0].
  Example a_image : S.imageb r0 aCore = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_lift : sameW (lift aCore) (S.embedW aI) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_dec : decOK (lift aCore) aCore aEnc = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (k) aCore's smaller sibling, plus one unrelated package: the
     reduction of "the root needs 1 at 0", and (X,0) with no edges.  It
     fails the image test and is carried. *)
  Definition xN := R.Name.Intermediate 5 5 5 (5, 5).
  Definition kI : Vis.Inst :=
    mkVis [(0, 0); (1, 0)] [((0, 0), (1, vsl [0]))] [] r0.
  Definition kCore : C.Inst :=
    C.MkInst (C.PackageSet.add (xN, 0) (C.inst_real (R.reduce kI)))
      (C.inst_deps (R.reduce kI)) (C.inst_root (R.reduce kI)).
  Definition kL := [occ 0 r0 0; itm 0 0 1 r0 0; occ 1 r0 0; agr 0 0 1 0].
  Example k_image : S.imageb r0 kCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example k_dec : decOK (lift kCore) kCore kL = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (i) The root needs a carried name X at 1 or 2.  W accepts both
     versions with only one a child of the root, and encodes the visible
     one. *)
  Definition i12 :=
    mkCore [occ 0 r0 0; (xN, 1); (xN, 2)]
      [(occ 0 r0 0, (xN, cvs [1; 2]))] (occ 0 r0 0).
  Definition rootW := S.embedPkg r0.
  Example i12_image : S.imageb r0 i12 = false.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_dec : decOK (lift i12) i12 [occ 0 r0 0; (xN, 2)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_w : wOK (lift i12) [rootW; S.fromCore (xN, 1);
                                  S.fromCore (xN, 2)]
    [(S.fromCore (xN, 1), rootW)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_enc :
    C.PackageSet.equal
      (S.encodeW (lift i12)
         (W.PackageSet.ofList [rootW; S.fromCore (xN, 1);
                               S.fromCore (xN, 2)])
         (W.ParentRel.ofList [(S.fromCore (xN, 1), rootW)]))
      (C.PackageSet.ofList [occ 0 r0 0; (xN, 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (g) The root needs X at 1, and (X,1) needs the Occurrence of 7 at the
     root's origin.  The lift mentions no 7, so that Occurrence is
     carried. *)
  Definition gCore :=
    mkCore [occ 0 r0 0; (xN, 1); occ 7 r0 0]
      [(occ 0 r0 0, (xN, cvs [1]));
       ((xN, 1), (R.Name.Occurrence 7 r0, cvs [0]))]
      (occ 0 r0 0).
  Example g_image : S.imageb r0 gCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example g_dec : decOK (lift gCore) gCore
    [occ 0 r0 0; (xN, 1); occ 7 r0 0] = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (n) (X,1) needs the root's name at 5, and (o) at 0, the root's own
     version.  In (n) (X,1) gets an edge no package meets, and the core
     has no resolution; in (o) the root meets the edge, and it is
     dropped. *)
  Definition nCore (v : nat) :=
    mkCore [occ 0 r0 0; (xN, 1)]
      [(occ 0 r0 0, (xN, cvs [1]));
       ((xN, 1), (R.Name.Occurrence 0 r0, cvs [v]))] (occ 0 r0 0).
  Example n_core : coreOK (nCore 5) [occ 0 r0 0; (xN, 1)] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example n_stop :
    W.Source.DependencyRel.mem
      (S.fromCore (xN, 1), (inr (S.stopName r0), W.VSet.empty))
      (W.inst_deps (lift (nCore 5))) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_dec : decOK (lift (nCore 0)) (nCore 0) [occ 0 r0 0; (xN, 1)]
    = true.
  Proof. vm_compute; reflexivity. Qed.
End Examples.

(* The pair px and py from the first design: the root (0,0) needs 1 at 0
   or 1 and 2 at 0; (1,0) needs 2 at 0, privately; (2,0) needs 3 at 1 or
   2, publicly.  One branch of the root's choice of 1 is dead: (1,0) in
   px, (1,1) in py.  Both lack the package for (2,0) choosing (3,2) seen
   from (1,0).  Both fail the image test and are carried. *)
Module Pair.
  Import Examples.

  Definition pxI (dead : nat * nat) (vs3 : list nat) : Vis.Inst :=
    mkVis [(0, 0); (1, 0); (1, 1); (2, 0); (3, 1); (3, 2)]
      [((0, 0), (1, vsl [0; 1])); ((0, 0), (2, vsl [0]));
       ((1, 0), (2, vsl [0])); (dead, (9, vsl [0]));
       ((2, 0), (3, vsl vs3))]
      [(dead, 9); ((2, 0), 3)] r0.
  Definition removePkg (z : C.Package.t) (K : C.Inst) : C.Inst :=
    C.MkInst (C.PackageSet.remove z (C.inst_real K))
      (C.DependencyRel.filter (fun e => negb (S.ceqb (fst e) z))
         (C.inst_deps K))
      (C.inst_root K).
  Definition z := itm 2 0 3 p0 2.
  Definition jx := pxI (1, 0) [1; 2].
  Definition px := removePkg z (R.reduce jx).
  Definition py := removePkg z (R.reduce (pxI (1, 1) [1; 2])).

  Definition sxL :=
    C.PackageSet.elements
      (R.coreResolution jx (Vis.PackageSet.ofList [(0, 0); (1, 1); (2, 0);
                                                  (3, 2)])
         (Vis.ParentRel.ofList [((1, 1), (0, 0)); ((2, 0), (0, 0));
                                ((3, 2), (2, 0))])).
  Definition syL :=
    C.PackageSet.elements
      (R.coreResolution (pxI (1, 1) [1; 2])
         (Vis.PackageSet.ofList [(0, 0); (1, 0); (2, 0); (3, 1)])
         (Vis.ParentRel.ofList [((1, 0), (0, 0)); ((2, 0), (0, 0));
                                ((2, 0), (1, 0)); ((3, 1), (2, 0))])).

  Example px_image : S.imageb r0 px = false.
  Proof. vm_compute; reflexivity. Qed.
  Example py_image : S.imageb r0 py = false.
  Proof. vm_compute; reflexivity. Qed.
  Example px_dec : decOK (lift px) px sxL = true.
  Proof. vm_compute; reflexivity. Qed.
  Example py_dec : decOK (lift py) py syL = true.
  Proof. vm_compute; reflexivity. Qed.
End Pair.

(* Every core instance with the root tie is liftable, by the lift. *)
Module Liftability.
  Import Examples Pair.

  Theorem k_liftable : S.Liftable r0 kCore.
  Proof. exact (S.liftable r0 kCore eq_refl). Qed.
  Theorem px_liftable : S.Liftable r0 px.
  Proof. exact (S.liftable r0 px eq_refl). Qed.
  Theorem py_liftable : S.Liftable r0 py.
  Proof. exact (S.liftable r0 py eq_refl). Qed.
  Theorem g_liftable : S.Liftable r0 gCore.
  Proof. exact (S.liftable r0 gCore eq_refl). Qed.
End Liftability.
