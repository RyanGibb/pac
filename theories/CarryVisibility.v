From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Visibility.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Visibility's lift.  W is Visibility over tagged names: Orig n is the
   name n of an instance of Visibility, and Carried h is the reduction's
   name h, kept as it is.  An instance of Visibility is read in W under
   Orig.  J recognises a core name by what its Orig part has: an Occurrence
   at one of its origins of a name it mentions, and the Intermediate or
   Agreement of one of its dependencies.  The reduction's encode and decode
   act on the Orig part, and every core package (h, v) of a name J does not
   recognise is carried, as (Carried h, v). *)
Module CarryVisibility (N V : UsualOrderedType).
  Module Vis := Visibility N V.
  Import Vis Vis.Reduction.
  Module C := Vis.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus AsReduction.
    Module NW := LiftedUOT N ReducedN_OT.
    Module Wide := Visibility NW V.
    Module W := Wide.AsReduction.

    (* The lift is given only what the reduction erases: here, nothing.
       The root is read off the core. *)
    Definition CarryInput := unit.
    Definition carryInput (_ : Inst) : CarryInput := tt.

    (* Carried packages and core packages correspond one to one. *)
    Definition fromCore (q : C.Package.t) : Wide.Package.t :=
      (NW.Carried (fst q), snd q).
    Definition toCore (p : Wide.Package.t) : option C.Package.t :=
      match p with
      | (NW.Carried h, v) => Some (h, v)
      | _ => None
      end.

    Lemma toCore_fromCore : forall q, toCore (fromCore q) = Some q.
    Proof. intros [h v]; reflexivity. Qed.
    Lemma fromCore_toCore : forall p q, toCore p = Some q -> fromCore q = p.
    Proof.
      intros [[n | h] v] q H; cbn in H; [discriminate H |].
      injection H as <-; reflexivity.
    Qed.

    Definition embedPkg (p : Package.t) : Wide.Package.t :=
      (NW.Orig (fst p), snd p).

    Module SOv := SetOps V V VSet Wide.VSet.
    Module SOvb := SetOps V V Wide.VSet VSet.
    Definition embedVSW (vs : VSet.t) : Wide.VSet.t :=
      SOv.map (fun v => v) vs.
    Definition unembedVS (ws : Wide.VSet.t) : VSet.t :=
      SOvb.map (fun v => v) ws.

    Module SOp := SetOps Package Wide.Package PackageSet Wide.PackageSet.
    Module SOd := SetOps Source.DependencyElt Wide.Source.DependencyElt
      Source.DependencyRel Wide.Source.DependencyRel.
    Module SOu := SetOps PublicDependencyElt Wide.PublicDependencyElt
      PublicDependencyRel Wide.PublicDependencyRel.
    Module SOr := SetOps ParentElt Wide.ParentElt ParentRel Wide.ParentRel.

    Definition embS (S : PackageSet.t) : Wide.PackageSet.t :=
      SOp.map embedPkg S.
    Definition embPi (pi : ParentRel.t) : Wide.ParentRel.t :=
      SOr.map (fun '(c, p) => (embedPkg c, embedPkg p)) pi.

    Definition embDeps (D : Source.DependencyRel.t) :
        Wide.Source.DependencyRel.t :=
      SOd.map (fun '(p, (m, vs)) =>
        (embedPkg p, (NW.Orig m, embedVSW vs))) D.
    Definition embPub (P : PublicDependencyRel.t) :
        Wide.PublicDependencyRel.t :=
      SOu.map (fun '(p, m) => (embedPkg p, NW.Orig m)) P.

    (* An instance of Visibility, read in W. *)
    Definition embedW (I : Inst) : Wide.Inst :=
      Wide.MkInst (embS (inst_real I)) (embDeps (inst_deps I))
        (embPub (inst_pub I)) (embedPkg (inst_root I)).

    (* The origin J's root names: for embedW I, I's root. *)
    Definition nameOrigin (x : ReducedN.t) (v : V.t) : Package.t :=
      match x with
      | ReducedN.Orig n => (n, v)
      | ReducedN.Occurrence _ q | ReducedN.Intermediate _ _ _ q => q
      | ReducedN.Agreement n v _ => (n, v)
      end.
    Definition rootOf (J : Wide.Inst) : Package.t :=
      match Wide.inst_root J with
      | (NW.Orig n, v) => (n, v)
      | (NW.Carried h, v) => nameOrigin h v
      end.

    Definition isOrig (y : NW.t) : bool :=
      match y with NW.Orig _ => true | NW.Carried _ => false end.

    Definition unembedPkg (p : Wide.Package.t) : option Package.t :=
      match p with
      | (NW.Orig n, v) => Some (n, v)
      | _ => None
      end.

    Module SOwp := SetOps Wide.Package Package Wide.PackageSet PackageSet.
    Module SOwd := SetOps Wide.Source.DependencyElt Source.DependencyElt
      Wide.Source.DependencyRel Source.DependencyRel.
    Module SOwu := SetOps Wide.PublicDependencyElt PublicDependencyElt
      Wide.PublicDependencyRel PublicDependencyRel.
    Module SOwr := SetOps Wide.ParentElt ParentElt Wide.ParentRel ParentRel.

    (* The part of J it recognises: its Orig packages, and their
       dependencies and publicity on Orig names. *)
    Definition unembed (J : Wide.Inst) : Inst :=
      MkInst (SOwp.filterMap unembedPkg (Wide.inst_real J))
        (SOwd.filterMap (fun '(p, (y, ws)) =>
            match unembedPkg p, y with
            | Some p0, NW.Orig m => Some (p0, (m, unembedVS ws))
            | _, _ => None
            end) (Wide.inst_deps J))
        (SOwu.filterMap (fun '(p, y) =>
            match unembedPkg p, y with
            | Some p0, NW.Orig m => Some (p0, m)
            | _, _ => None
            end) (Wide.inst_pub J))
        (rootOf J).

    Definition origS (S : Wide.PackageSet.t) : PackageSet.t :=
      SOwp.filterMap unembedPkg S.
    Definition origPi (pi : Wide.ParentRel.t) : ParentRel.t :=
      SOwr.filterMap (fun '(c, p) =>
          match unembedPkg c, unembedPkg p with
          | Some c0, Some p0 => Some (c0, p0)
          | _, _ => None
          end) pi.

    Module SOwc := SetOps Wide.Package C.Package Wide.PackageSet C.PackageSet.
    Module SOcw := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.

    (* W's visible subgraph, as Visibility.sub computes it but with
       equality decided by compare, so that it evaluates. *)
    Definition wpeqb (a b : Wide.Package.t) : bool :=
      match Wide.Package.compare a b with Eq => true | _ => false end.

    Definition childrenW (pi : Wide.ParentRel.t) (p : Wide.Package.t) :
        Wide.PackageSet.t :=
      Wide.SOpp.filterMap (fun '(q, p') =>
          if wpeqb p' p then Some q else None) pi.

    Definition pubChildrenW (pub : Wide.PublicDependencyRel.t)
        (pi : Wide.ParentRel.t) (p : Wide.Package.t) : Wide.PackageSet.t :=
      Wide.SOpp.filterMap (fun '(q, p') =>
          if wpeqb p' p
          then if Wide.PublicDependencyRel.mem (p, fst q) pub then Some q
               else None
          else None) pi.

    Definition subStepW (pub : Wide.PublicDependencyRel.t)
        (pi : Wide.ParentRel.t) (acc : Wide.PackageSet.t) :
        Wide.PackageSet.t :=
      Wide.PackageSet.union acc (Wide.SOppp.unionMap (pubChildrenW pub pi) acc).

    Fixpoint subIterW (pub : Wide.PublicDependencyRel.t) (pi : Wide.ParentRel.t)
        (fuel : nat) (acc : Wide.PackageSet.t) : Wide.PackageSet.t :=
      match fuel with
      | O => acc
      | Datatypes.S k => subIterW pub pi k (subStepW pub pi acc)
      end.

    Definition subW (pub : Wide.PublicDependencyRel.t) (pi : Wide.ParentRel.t)
        (q : Wide.Package.t) : Wide.PackageSet.t :=
      subIterW pub pi (Wide.PackageSet.cardinal (Wide.subUniverse pi q))
        (Wide.PackageSet.add q (childrenW pi q)).

    (* p is visible from J's root, by J's own publicity. *)
    Definition visibleW (J : Wide.Inst) (pi : Wide.ParentRel.t)
        (p : Wide.Package.t) : bool :=
      Wide.PackageSet.mem p (subW (Wide.inst_pub J) pi (Wide.inst_root J)).

    (* Each chosen carried package visible from the root, as itself: the
       root's visible subgraph is where W, like the core, has one version
       per name. *)
    Definition carriedEnc (J : Wide.Inst) (S : Wide.PackageSet.t)
        (pi : Wide.ParentRel.t) : C.PackageSet.t :=
      SOwc.filterMap (fun p =>
          match toCore p with
          | Some q => if visibleW J pi p then Some q else None
          | None => None
          end) S.

    (* The reduction's encode on the Orig part, and the carried part. *)
    Definition encodeSP (J : Wide.Inst) (S : Wide.PackageSet.t)
        (pi : Wide.ParentRel.t) : C.PackageSet.t :=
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
    Definition recogI (I0 : Inst) (x : ReducedN.t) : bool :=
      match x with
      | ReducedN.Orig _ => false
      | ReducedN.Occurrence n q =>
        PackageSet.mem q (origins I0) && mentions I0 n
      | ReducedN.Intermediate n v m q =>
          PackageSet.mem q (origins I0) &&
          Lifting.carriesb (inst_deps I0) (n, v) m
      | ReducedN.Agreement n v m => Lifting.carriesb (inst_deps I0) (n, v) m
      end.

    Definition recogName (J : Wide.Inst) (x : ReducedN.t) : bool :=
      recogI (unembed J) x.

    Module SOdw := SetOps Wide.Source.DependencyElt Wide.ParentElt
      Wide.Source.DependencyRel Wide.ParentRel.
    Module SOvw := SetOps V Wide.ParentElt Wide.VSet Wide.ParentRel.

    (* A dependency that is not between Orig names is carried, so the core
       has no Agreement package for it: its parent edges are read off the
       chosen packages. *)
    Definition carriedParents (J : Wide.Inst) (S : Wide.PackageSet.t) :
        Wide.ParentRel.t :=
      SOdw.unionMap (fun '(p, (y, ws)) =>
          if (isOrig (fst p) && isOrig y) || negb (Wide.PackageSet.mem p S)
          then Wide.ParentRel.empty
          else SOvw.filterMap (fun u =>
                   if Wide.PackageSet.mem (y, u) S then Some ((y, u), p)
                   else None) ws)
        (Wide.inst_deps J).

    Definition decodeS (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.PackageSet.t :=
      Wide.PackageSet.union
        (embS (visibilityResolution (unembed J) S'))
        (SOcw.filterMap (fun q =>
            if recogName J (fst q) then None else Some (fromCore q)) S').

    (* The reduction's decode on the image of the Orig part, and each other
       core package as itself. *)
    Definition decodeW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.PackageSet.t * Wide.ParentRel.t :=
      (decodeS J S',
       Wide.ParentRel.union (embPi (parents (unembed J) S'))
         (carriedParents J (decodeS J S'))).

    Definition encodeW (J : W.Inst) (Sp : W.Resolution) : C.PackageSet.t :=
      encodeSP J (fst Sp) (snd Sp).

    (* The codec on embedded instances. *)

    Lemma mem_embedVSW : forall vs v,
        Wide.VSet.In v (embedVSW vs) <-> VSet.In v vs.
    Proof.
      intros vs v; unfold embedVSW; rewrite SOv.mem_map.
      split; [intros [u [Hu ->]]; exact Hu | intro H; exists v; auto].
    Qed.

    Lemma mem_unembedVS : forall ws v,
        VSet.In v (unembedVS ws) <-> Wide.VSet.In v ws.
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
        Wide.PackageSet.In y (embS S) <->
        exists p0, PackageSet.In p0 S /\ y = embedPkg p0.
    Proof. intros S y; unfold embS; apply SOp.mem_map. Qed.

    Lemma mem_embS : forall S p,
        Wide.PackageSet.In (embedPkg p) (embS S) <-> PackageSet.In p S.
    Proof.
      intros S p; rewrite mem_embS'; split.
      - intros [p' [Hp E]]; apply embedPkg_inj in E; subst p'; exact Hp.
      - intro H; exists p; auto.
    Qed.

    Lemma embS_orig : forall S p,
        Wide.PackageSet.In p (embS S) -> isOrig (fst p) = true.
    Proof.
      intros S p H; apply mem_embS' in H; destruct H as [p0 [_ ->]].
      reflexivity.
    Qed.

    Lemma mem_embPi : forall pi e,
        Wide.ParentRel.In e (embPi pi) <->
        exists c0 p0, ParentRel.In (c0, p0) pi /\
          e = (embedPkg c0, embedPkg p0).
    Proof.
      intros pi e; unfold embPi; rewrite SOr.mem_map; split.
      - intros [[c0 p0] [H ->]]; exists c0, p0; auto.
      - intros (c0 & p0 & H & ->); exists (c0, p0); auto.
    Qed.

    Lemma mem_origS : forall S p0,
        PackageSet.In p0 (origS S) <-> Wide.PackageSet.In (embedPkg p0) S.
    Proof.
      intros S p0; unfold origS; rewrite SOwp.mem_filterMap; split.
      - intros [y [Hy Hu]]; apply unembedPkg_some in Hu; subst y; exact Hy.
      - intro H; exists (embedPkg p0); split;
          [exact H | apply unembedPkg_embed].
    Qed.

    Lemma mem_origPi : forall pi c0 p0,
        ParentRel.In (c0, p0) (origPi pi) <->
        Wide.ParentRel.In (embedPkg c0, embedPkg p0) pi.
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
        Wide.PackageSet.In (embedPkg p0) (Wide.inst_real J).
    Proof. intros J p0; exact (mem_origS (Wide.inst_real J) p0). Qed.

    Lemma mem_unembed_deps : forall J p0 m vs,
        Source.DependencyRel.In (p0, (m, vs)) (inst_deps (unembed J)) <->
        exists ws,
          Wide.Source.DependencyRel.In (embedPkg p0, (NW.Orig m, ws))
            (Wide.inst_deps J) /\ vs = unembedVS ws.
    Proof.
      intros J p0 m vs; unfold unembed; cbn [inst_deps].
      rewrite SOwd.mem_filterMap; split.
      - intros [[p [y ws]] [Hd Hf]]; cbn beta iota in Hf.
        destruct (unembedPkg p) as [p1 |] eqn:Ep; [| discriminate Hf].
        destruct y as [m' | h]; [| discriminate Hf].
        injection Hf as -> -> <-; apply unembedPkg_some in Ep; subst p.
        exists ws; auto.
      - intros [ws [Hd ->]]; exists (embedPkg p0, (NW.Orig m, ws)).
        split; [exact Hd |]; cbn beta iota.
        rewrite unembedPkg_embed; reflexivity.
    Qed.

    Lemma mem_unembed_pub : forall J p0 m,
        PublicDependencyRel.In (p0, m) (inst_pub (unembed J)) <->
        Wide.PublicDependencyRel.In (embedPkg p0, NW.Orig m)
          (Wide.inst_pub J).
    Proof.
      intros J p0 m; unfold unembed; cbn [inst_pub].
      rewrite SOwu.mem_filterMap; split.
      - intros [[p y] [Hd Hf]]; cbn beta iota in Hf.
        destruct (unembedPkg p) as [p1 |] eqn:Ep; [| discriminate Hf].
        destruct y as [m' | h]; [| discriminate Hf].
        injection Hf as -> ->; apply unembedPkg_some in Ep; subst p.
        exact Hd.
      - intro Hd; exists (embedPkg p0, NW.Orig m); split; [exact Hd |].
        cbn beta iota; rewrite unembedPkg_embed; reflexivity.
    Qed.

    Lemma unembed_embedW : forall I, unembed (embedW I) = I.
    Proof.
      intros [R D P r]; unfold unembed at 1; f_equal.
      - apply PackageSet.ext; intro p.
        etransitivity; [apply (mem_unembed_real (embedW (MkInst R D P r))) |].
        cbn [embedW Wide.inst_real inst_real]; apply mem_embS.
      - apply Source.DependencyRel.ext; intros [p [m vs]].
        etransitivity; [apply (mem_unembed_deps (embedW (MkInst R D P r))) |].
        cbn [embedW Wide.inst_deps inst_deps]; unfold embDeps; split.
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
        cbn [embedW Wide.inst_pub inst_pub]; unfold embPub; split.
        + intro Hd; apply SOu.mem_map in Hd.
          destruct Hd as [[p1 m1] [H1 E]]; cbn beta iota in E.
          assert (E1 := f_equal fst E); assert (E2 := f_equal snd E).
          cbn [fst snd] in E1, E2.
          apply embedPkg_inj in E1; injection E2 as E2; subst; exact H1.
        + intro H; apply SOu.mem_map; exists (p, m); auto.
      - exact (rootOf_embedW (MkInst R D P r)).
    Qed.

    Lemma carried_orig : forall J S pi,
        (forall p, Wide.PackageSet.In p S -> isOrig (fst p) = true) ->
        carriedEnc J S pi = C.PackageSet.empty.
    Proof.
      intros J S pi H; apply C.PackageSet.ext; intro x; unfold carriedEnc.
      rewrite SOwc.mem_filterMap; split;
        [| intro Hx; destruct (C.PackageSet.empty_spec Hx)].
      intros [[[n | h] v] [Hy Hf]]; [cbn in Hf; discriminate Hf |].
      specialize (H _ Hy); discriminate H.
    Qed.

    (* encodeSP at an embedded instance is the reduction's encode. *)
    Lemma encodeW_embedW' : forall X S pi,
        Wide.PackageSet.Subset S (Wide.inst_real (embedW X)) ->
        encodeSP (embedW X) S pi = coreResolution X (origS S) (origPi pi).
    Proof.
      intros X S pi Hs; unfold encodeSP.
      rewrite (carried_orig _ _ _ (fun p Hp => embS_orig _ _ (Hs _ Hp))),
        unembed_embedW.
      apply C.PackageSet.ext; intro x; rewrite C.PackageSet.union_spec.
      split; [intros [H | H]; [exact H | destruct (C.PackageSet.empty_spec H)]
             | intro H; left; exact H].
    Qed.

    Theorem encodeW_embedW : forall I S pi,
        encodeSP (embedW I) (embS S) (embPi pi) = coreResolution I S pi.
    Proof.
      intros I S pi; unfold encodeSP.
      rewrite (carried_orig _ _ _ (embS_orig S)), unembed_embedW, origS_embS,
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
        AsReduction.IsResolution I Sp ->
        OriginVisibility I (fst Sp) (snd Sp) /\
        Concurrent.ParentDependency
          (Concurrent.MkInst (inst_real I) (inst_deps I) (fun v => v)
             (inst_root I)) (snd Sp) ->
        encodeSP (embedW (Lifting.normalForm I)) (embS (fst Sp))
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
          [apply (DepsSelf _ n v q)
          | apply (DepsOccurrenceToIntermediate _ n v m vs q)
          | apply (DepsIntermediateToOccurrence _ n v m vs q u)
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
        carriedParents (embedW I) S = Wide.ParentRel.empty.
    Proof.
      intros I S; apply Wide.ParentRel.ext; intro e; unfold carriedParents.
      rewrite SOdw.mem_unionMap; split;
        [| intro H; destruct (Wide.ParentRel.empty_spec H)].
      intros [[p [y ws]] [Hd He]].
      cbn [embedW Wide.inst_deps] in Hd; unfold embDeps in Hd.
      apply SOd.mem_map in Hd.
      destruct Hd as [[p1 [m1 vs1]] [_ E]]; cbn beta iota in E.
      injection E as -> -> ->; cbn [embedPkg fst isOrig andb orb] in He.
      destruct (Wide.ParentRel.empty_spec He).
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
        apply Wide.PackageSet.ext; intro y; rewrite Wide.PackageSet.union_spec.
        split; [intros [H | H]; [exact H | exfalso] | intro H; left; exact H].
        apply SOcw.mem_filterMap in H; destruct H as [[x u] [Hx Hf]].
        unfold recogName in Hf; rewrite unembed_embedW in Hf.
        cbn [fst] in Hf; rewrite (reduceReal_recog X x u (Hsub _ Hx)) in Hf.
        discriminate Hf. }
      unfold decodeW; rewrite Hd, carriedParents_embedW, unembed_embedW.
      f_equal; apply Wide.ParentRel.ext; intro e.
      rewrite Wide.ParentRel.union_spec.
      split; [intros [H | H]; [exact H | destruct (Wide.ParentRel.empty_spec H)]
             | intro H; left; exact H].
    Qed.

    (* decodeW at Round-Trip's instance is the embedding of the reduction's
       decode at I, on any part of the reduction's output. *)
    Theorem decodeW_normal : forall I S',
        C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
        decodeW (embedW (Lifting.normalForm I)) S' =
        (embS (fst (AsReduction.decode I S')),
         embPi (snd (AsReduction.decode I S'))).
    Proof.
      intros I S' Hsub.
      unfold AsReduction.decode; cbn [fst snd].
      rewrite decodeW_embedW, visibilityResolution_normal, parents_normal;
        [reflexivity |].
      rewrite reduceReal_normal; exact Hsub.
    Qed.

  End Codec.

  Module K := Signatures.Carrying C.AsCalculus AsReduction Codec.

  Module Lift <: K.IsLift.
    Import Codec.

    Definition RoundTripHyp (_ : AsReduction.Inst) := True.
    Definition ResolutionsHyp (I : AsReduction.Inst)
        (Sp : AsReduction.Resolution) :=
      Vis.OriginVisibility I (fst Sp) (snd Sp) /\
      Vis.Concurrent.ParentDependency
        (Vis.Concurrent.MkInst (Vis.inst_real I) (Vis.inst_deps I)
           (fun v => v) (Vis.inst_root I)) (snd Sp).
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I Sp (H : ResolutionsHyp I Sp) :=
      Lifting.visibility_lift_resolutions I (fst Sp) (snd Sp)
        (proj1 H) (proj2 H).
    Definition lift_idempotent := Lifting.visibility_lift_idempotent.

    (* Visibility in W, as membership. *)

    Module WPF := UOTCompareFacts Wide.Package.

    Lemma wpeqb_iff : forall a b, wpeqb a b = true <-> a = b.
    Proof.
      intros a b; unfold wpeqb.
      destruct (Wide.Package.compare a b) eqn:E.
      - split; [intros _ | reflexivity]; apply WPF.compare_eq_iff; exact E.
      - split; [discriminate | intros <-].
        discriminate (eq_trans (eq_sym E) (proj2 (WPF.compare_eq_iff a a)
                                             eq_refl)).
      - split; [discriminate | intros <-].
        discriminate (eq_trans (eq_sym E) (proj2 (WPF.compare_eq_iff a a)
                                             eq_refl)).
    Qed.

    Lemma childrenW_eq : forall pi p, childrenW pi p = Wide.children pi p.
    Proof.
      intros pi p; apply Wide.PackageSet.ext; intro q.
      rewrite Wide.mem_children; unfold childrenW.
      rewrite Wide.SOpp.mem_filterMap.
      split.
      - intros [[q' p'] [He Hc]]; cbn beta iota in Hc.
        destruct (wpeqb p' p) eqn:E; [| discriminate Hc].
        apply wpeqb_iff in E; subst p'; injection Hc as <-; exact He.
      - intro H; exists (q, p); split; [exact H |]; cbn beta iota.
        rewrite (proj2 (wpeqb_iff p p) eq_refl); reflexivity.
    Qed.

    Lemma pubChildrenW_eq : forall pub pi p,
        pubChildrenW pub pi p = Wide.pubChildren pub pi p.
    Proof.
      intros pub pi p; apply Wide.PackageSet.ext; intros [n v].
      rewrite Wide.mem_pubChildren; unfold pubChildrenW.
      rewrite Wide.SOpp.mem_filterMap; split.
      - intros [[q' p'] [He Hc]]; cbn beta iota in Hc.
        destruct (wpeqb p' p) eqn:E; [| discriminate Hc].
        apply wpeqb_iff in E; subst p'.
        destruct (Wide.PublicDependencyRel.mem (p, fst q') pub) eqn:Hm;
          [| discriminate Hc].
        injection Hc as ->; cbn [fst] in Hm.
        split; [exact He | apply Wide.PublicDependencyRel.mem_spec; exact Hm].
      - intros [He Hm]; exists ((n, v), p); split; [exact He |].
        cbn beta iota; rewrite (proj2 (wpeqb_iff p p) eq_refl); cbn [fst].
        apply Wide.PublicDependencyRel.mem_spec in Hm; rewrite Hm; reflexivity.
    Qed.

    Lemma subStepW_eq : forall pub pi acc,
        subStepW pub pi acc = Wide.subStep pub pi acc.
    Proof.
      intros pub pi acc; unfold subStepW, Wide.subStep; f_equal.
      apply Wide.PackageSet.ext; intro y; rewrite !Wide.SOppp.mem_unionMap.
      split; intros [x [Hx Hy]]; exists x; split; try exact Hx;
        [rewrite <- pubChildrenW_eq | rewrite pubChildrenW_eq]; exact Hy.
    Qed.

    Lemma subIterW_eq : forall pub pi fuel acc,
        subIterW pub pi fuel acc = Wide.subIter pub pi fuel acc.
    Proof.
      intros pub pi fuel; induction fuel as [| k IH]; intro acc;
        [reflexivity |].
      cbn [subIterW Wide.subIter]; rewrite subStepW_eq; apply IH.
    Qed.

    Lemma visibleW_iff : forall J pi p,
        visibleW J pi p = true <->
        Wide.InSub (Wide.inst_pub J) pi (Wide.inst_root J) p.
    Proof.
      intros J pi p; unfold visibleW, subW.
      rewrite Wide.PackageSet.mem_spec, childrenW_eq, subIterW_eq,
        <- Wide.mem_sub.
      reflexivity.
    Qed.

    (* An embedded instance is sound and complete for its reduction. *)

    Lemma inSub_embed : forall J pi p0 x0,
        InSub (inst_pub (unembed J)) (origPi pi) p0 x0 ->
        Wide.InSub (Wide.inst_pub J) pi (embedPkg p0) (embedPkg x0).
    Proof.
      intros J pi p0 x0 H.
      induction H as [| n v He | q n v _ IH He Hm]; [apply Wide.Self | |].
      - apply mem_origPi in He; apply (Wide.Children _ _ _ _ _ He).
      - apply mem_origPi in He; apply mem_unembed_pub in Hm.
        exact (Wide.PublicPropagation _ _ _ _ _ _ IH He Hm).
    Qed.

    Lemma orig_res : forall J S pi, Wide.inst_root J = embedPkg (rootOf J) ->
        Wide.IsResolution J S pi ->
        IsResolution (unembed J) (origS S) (origPi pi).
    Proof.
      intros J S pi Hr [Hconc Hvv].
      destruct Hconc as [Hsub Hroot Hpc Hpif Hvg Hps].
      cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
        Wide.Concurrent.inst_gran Wide.Concurrent.inst_root] in *.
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
        exact (Hvv _ Hp (NW.Orig n) v v' H1 H2).
    Qed.

    Lemma inSub_unembed : forall X pi0 p0 y,
        Wide.InSub (Wide.inst_pub (embedW X)) (embPi pi0) (embedPkg p0) y ->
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
        cbn [embedW Wide.inst_pub] in Hm; unfold embPub in Hm.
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
        Wide.IsResolution (embedW X) (embS S0) (embPi pi0).
    Proof.
      intros X S0 pi0 [[Hsub Hroot Hpc Hpif Hvg Hps] Hvv].
      cbn [Vis.Concurrent.inst_real Vis.Concurrent.inst_deps
        Vis.Concurrent.inst_root] in *.
      constructor; [constructor |];
        cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
          Wide.Concurrent.inst_gran Wide.Concurrent.inst_root embedW
          Wide.inst_real Wide.inst_deps Wide.inst_root Wide.inst_pub].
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

    Theorem embedW_sound : forall X, K.Sound (embedW X) (reduce X).
    Proof.
      intros X [S pi] Hres.
      change (Wide.IsResolution (embedW X) S pi) in Hres.
      change (C.IsResolution (reduce X) (encodeSP (embedW X) S pi)).
      assert (Hs : Wide.PackageSet.Subset S (Wide.inst_real (embedW X)))
        by (destruct Hres as [[Hsub _ _ _ _ _] _]; exact Hsub).
      rewrite (encodeW_embedW' X S pi Hs).
      assert (H := orig_res (embedW X) _ _ (f_equal embedPkg
                     (eq_sym (rootOf_embedW X))) Hres).
      rewrite unembed_embedW in H; exact (visibility_completeness X _ _ H).
    Qed.

    Theorem embedW_complete : forall X, K.Complete (embedW X) (reduce X).
    Proof.
      intros X S' Hres.
      rewrite decodeW_embedW by exact (C.res_subset _ _ Hres).
      exact (res_embW _ _ _ (visibility_soundness X S' Hres)).
    Qed.

    (* Version sets from the core into W, and package equality. *)

    Module SOcwv := SetOps V V C.VSet Wide.VSet.
    Definition toWVS (ws : C.VSet.t) : Wide.VSet.t := SOcwv.map (fun v => v) ws.

    Lemma mem_toWVS : forall ws v, Wide.VSet.In v (toWVS ws) <-> C.VSet.In v ws.
    Proof.
      intros ws v; unfold toWVS; rewrite SOcwv.mem_map.
      split; [intros [u [Hu ->]]; exact Hu | intro H; exists v; auto].
    Qed.

    Definition ceqb (a b : C.Package.t) : bool :=
      match C.Package.compare a b with Eq => true | _ => false end.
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

    (* The lift.  When the reduction of lift_0 is the core instance, set by
       set, it is lift_0.  Otherwise W is the core instance as it stands,
       rooted at its own root: every package and edge is carried and
       public, nothing is Orig, so J recognises nothing. *)

    Definition imageb (x : Package.t) (I' : C.Inst) : bool :=
      C.PackageSet.equal (reduceReal (Lifting.lift x I')) (C.inst_real I') &&
      C.DependencyRel.equal (reduceDeps (Lifting.lift x I'))
        (C.inst_deps I') &&
      ceqb (embedRoot x) (C.inst_root I').

    Module SOcwd := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel Wide.Source.DependencyRel.
    Module SOcwu := SetOps C.DependencyElt Wide.PublicDependencyElt
      C.DependencyRel Wide.PublicDependencyRel.

    Definition carryCore (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst (SOcw.map fromCore (C.inst_real I'))
        (SOcwd.map
           (fun '(p, (y, ws)) => (fromCore p, (NW.Carried y, toWVS ws)))
           (C.inst_deps I'))
        (SOcwu.map (fun '(p, (y, _)) => (fromCore p, NW.Carried y))
           (C.inst_deps I'))
        (fromCore (C.inst_root I')).

    Definition liftImage (x : Package.t) (I' : C.Inst) : Wide.Inst :=
      if imageb x I' then embedW (Lifting.lift x I') else carryCore I'.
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
        K.Sound (embedW (Lifting.lift x I')) I' /\
        K.Complete (embedW (Lifting.lift x I')) I'.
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

    Lemma mem_cc_real : forall I' p,
        Wide.PackageSet.In p (Wide.inst_real (carryCore I')) <->
        exists q, C.PackageSet.In q (C.inst_real I') /\ p = fromCore q.
    Proof. intros I' p; cbn [carryCore Wide.inst_real]; apply SOcw.mem_map. Qed.

    Lemma mem_cc_deps : forall I' p y ws,
        Wide.Source.DependencyRel.In (p, (y, ws))
          (Wide.inst_deps (carryCore I')) <->
        exists q y0 ws0,
          C.DependencyRel.In (q, (y0, ws0)) (C.inst_deps I') /\
          p = fromCore q /\ y = NW.Carried y0 /\ ws = toWVS ws0.
    Proof.
      intros I' p y ws; cbn [carryCore Wide.inst_deps]; rewrite SOcwd.mem_map.
      split.
      - intros [[q [y0 ws0]] [H E]]; cbn beta iota in E.
        injection E as -> -> ->; exists q, y0, ws0; auto.
      - intros (q & y0 & ws0 & H & -> & -> & ->); exists (q, (y0, ws0)).
        auto.
    Qed.

    Lemma mem_cc_pub : forall I' p y,
        Wide.PublicDependencyRel.In (p, y) (Wide.inst_pub (carryCore I')) <->
        exists q y0 ws0,
          C.DependencyRel.In (q, (y0, ws0)) (C.inst_deps I') /\
          p = fromCore q /\ y = NW.Carried y0.
    Proof.
      intros I' p y; cbn [carryCore Wide.inst_pub]; rewrite SOcwu.mem_map.
      split.
      - intros [[q [y0 ws0]] [H E]]; cbn beta iota in E.
        injection E as -> ->; exists q, y0, ws0; auto.
      - intros (q & y0 & ws0 & H & -> & ->); exists (q, (y0, ws0)); auto.
    Qed.

    Definition bare (r : Package.t) : Inst :=
      MkInst PackageSet.empty Source.DependencyRel.empty
        PublicDependencyRel.empty r.

    Lemma unembed_carryCore : forall I',
        unembed (carryCore I') = bare (rootOf (carryCore I')).
    Proof.
      intro I'; unfold unembed at 1, bare; f_equal.
      - apply PackageSet.ext; intro p.
        etransitivity; [apply (mem_unembed_real (carryCore I')) |].
        rewrite mem_cc_real; split;
          [intros (q & _ & E); unfold embedPkg, fromCore in E; discriminate E
          | intro H; destruct (PackageSet.empty_spec H)].
      - apply Source.DependencyRel.ext; intros [p [m vs]].
        etransitivity; [apply (mem_unembed_deps (carryCore I')) |].
        split; [| intro H; destruct (Source.DependencyRel.empty_spec H)].
        intros [ws [H _]]; apply mem_cc_deps in H.
        destruct H as (q & y0 & ws0 & _ & _ & E & _); discriminate E.
      - apply PublicDependencyRel.ext; intros [p m].
        etransitivity; [apply (mem_unembed_pub (carryCore I')) |].
        split; [| intro H; destruct (PublicDependencyRel.empty_spec H)].
        intro H; apply mem_cc_pub in H.
        destruct H as (q & y0 & ws0 & _ & _ & E); discriminate E.
    Qed.

    Lemma recog_bare : forall r y, recogI (bare r) y = false.
    Proof.
      assert (Hm : forall r n, mentions (bare r) n = false)
        by reflexivity.
      assert (Hc : forall r p m,
                 Lifting.carriesb (inst_deps (bare r)) p m = false)
        by reflexivity.
      intros r [n0 | n q | n v m q | n v m]; cbn [recogI];
        rewrite ?Hm, ?Hc, ?andb_false_r; reflexivity.
    Qed.

    Lemma mem_carriedEnc : forall J S pi q,
        C.PackageSet.In q (carriedEnc J S pi) <->
        Wide.PackageSet.In (fromCore q) S /\
        Wide.InSub (Wide.inst_pub J) pi (Wide.inst_root J) (fromCore q).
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
        Wide.ParentRel.In (c, p) (carriedParents J S) <->
        exists ws,
          Wide.Source.DependencyRel.In (p, (fst c, ws)) (Wide.inst_deps J) /\
          isOrig (fst p) && isOrig (fst c) = false /\
          Wide.PackageSet.In p S /\ Wide.VSet.In (snd c) ws /\
          Wide.PackageSet.In c S.
    Proof.
      intros J S [y u] p; unfold carriedParents; rewrite SOdw.mem_unionMap.
      cbn [fst snd]; split.
      - intros [[p' [y' ws]] [Hd He]]; cbn beta iota in He.
        destruct (isOrig (fst p') && isOrig y') eqn:E1;
          [destruct (Wide.ParentRel.empty_spec He) |].
        destruct (Wide.PackageSet.mem p' S) eqn:E2;
          [| destruct (Wide.ParentRel.empty_spec He)].
        cbn [orb negb] in He; apply SOvw.mem_filterMap in He.
        destruct He as [u' [Hu Hf]].
        destruct (Wide.PackageSet.mem (y', u') S) eqn:E3; [| discriminate Hf].
        injection Hf as -> -> ->; exists ws.
        apply Wide.PackageSet.mem_spec in E2, E3; auto.
      - intros (ws & Hd & E & Hp & Hu & Hc); exists (p, (y, ws)).
        split; [exact Hd |]; cbn beta iota; rewrite E.
        apply Wide.PackageSet.mem_spec in Hp; rewrite Hp; cbn [orb negb].
        apply SOvw.mem_filterMap; exists u; split; [exact Hu |].
        apply Wide.PackageSet.mem_spec in Hc; rewrite Hc; reflexivity.
    Qed.

    Lemma inSubW_mem : forall pub pi S p y,
        (forall c p', Wide.ParentRel.In (c, p') pi -> Wide.PackageSet.In c S) ->
        Wide.PackageSet.In p S -> Wide.InSub pub pi p y ->
        Wide.PackageSet.In y S.
    Proof.
      intros pub pi S p y Hps Hp H.
      induction H as [| n v He | q n v _ IH He _];
        [exact Hp | exact (Hps _ _ He) | exact (Hps _ _ He)].
    Qed.

    (* The carried lift encodes the chosen packages visible from the root,
       and decodes a core resolution as itself. *)

    Lemma enc_cc : forall I' S pi,
        Wide.PackageSet.Subset S (Wide.inst_real (carryCore I')) ->
        forall q, C.PackageSet.In q (encodeSP (carryCore I') S pi) <->
        Wide.PackageSet.In (fromCore q) S /\
        Wide.InSub (Wide.inst_pub (carryCore I')) pi
          (fromCore (C.inst_root I')) (fromCore q).
    Proof.
      intros I' S pi Hs q; unfold encodeSP; rewrite unembed_carryCore.
      rewrite C.PackageSet.union_spec, mem_carriedEnc; split;
        [intros [H | H]; [exfalso | exact H] | intro H; right; exact H].
      apply mem_coreResolution in H.
      destruct H as [n v q0 HS _ _ _ | n v m vs q0 u HD _ _ _ _ _ _
                    | n v m vs u HD _ _ _].
      - apply mem_origS, Hs, mem_cc_real in HS.
        destruct HS as (q' & _ & E); unfold embedPkg, fromCore in E.
        discriminate E.
      - destruct (Source.DependencyRel.empty_spec HD).
      - destruct (Source.DependencyRel.empty_spec HD).
    Qed.

    Theorem carry_sound : forall I', K.Sound (carryCore I') I'.
    Proof.
      intros I' [S pi] Hres.
      change (Wide.IsResolution (carryCore I') S pi) in Hres.
      change (C.IsResolution I' (encodeSP (carryCore I') S pi)).
      pose proof Hres as [[Hsub Hroot Hpc _ _ _] Hvv].
      cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
        Wide.Concurrent.inst_root] in Hsub, Hroot, Hpc.
      assert (Henc := enc_cc I' S pi Hsub).
      constructor.
      - intros q Hq; apply Henc in Hq; destruct Hq as [HqS _].
        apply Hsub, mem_cc_real in HqS; destruct HqS as (q' & Hq' & E).
        apply fromCore_inj in E; subst q'; exact Hq'.
      - apply Henc; split; [exact Hroot | apply Wide.Self].
      - intros q Hq y ws Hd; apply Henc in Hq; destruct Hq as [HqS Hv].
        assert (Hd' : Wide.Source.DependencyRel.In
                        (fromCore q, (NW.Carried y, toWVS ws))
                        (Wide.inst_deps (carryCore I')))
          by (apply mem_cc_deps; exists q, y, ws; auto).
        destruct (Hpc _ HqS _ _ Hd') as [u [Hu [HuS Hpi]]].
        exists u; split; [apply mem_toWVS; exact Hu |].
        apply Henc; split; [exact HuS |].
        apply (Wide.PublicPropagation _ _ _ (fromCore q) (NW.Carried y) u
                 Hv Hpi).
        apply mem_cc_pub; exists q, y, ws; auto.
      - intros n v v' H1 H2; apply Henc in H1, H2.
        exact (Hvv _ Hroot (NW.Carried n) v v' (proj2 H1) (proj2 H2)).
    Qed.

    Section CarryComplete.
      Variables (I' : C.Inst) (S' : C.PackageSet.t).
      Hypothesis Hres : C.IsResolution I' S'.

      Lemma mem_decodeS_cc : forall y,
          Wide.PackageSet.In y (decodeS (carryCore I') S') <->
          exists q, C.PackageSet.In q S' /\ y = fromCore q.
      Proof.
        intro y; unfold decodeS; rewrite unembed_carryCore.
        rewrite Wide.PackageSet.union_spec, mem_embS', SOcw.mem_filterMap.
        split.
        - intros [[p0 [Hp _]] | [q [Hq Hf]]].
          + destruct p0 as [n v]; apply mem_visibilityResolution in Hp.
            destruct Hp as [Hp _]; destruct (PackageSet.empty_spec Hp).
          + unfold recogName in Hf; rewrite unembed_carryCore, recog_bare in Hf.
            injection Hf as <-; exists q; auto.
        - intros [q [Hq ->]]; right; exists q; split; [exact Hq |].
          unfold recogName; rewrite unembed_carryCore, recog_bare.
          reflexivity.
      Qed.

      Lemma decodeS_unique : forall n v v',
          Wide.PackageSet.In (n, v) (decodeS (carryCore I') S') ->
          Wide.PackageSet.In (n, v') (decodeS (carryCore I') S') -> v = v'.
      Proof.
        intros n v v' H1 H2; apply mem_decodeS_cc in H1, H2.
        destruct H1 as [[h1 u1] [Hq1 E1]]; destruct H2 as [[h2 u2] [Hq2 E2]].
        unfold fromCore in E1, E2; cbn [fst snd] in E1, E2.
        injection E1 as -> ->; injection E2 as <- ->.
        exact (C.res_version_unique _ _ Hres _ _ _ Hq1 Hq2).
      Qed.

      Lemma pi_cc : forall c p,
          Wide.ParentRel.In (c, p) (snd (decodeW (carryCore I') S')) ->
          exists ws, Wide.Source.DependencyRel.In (p, (fst c, ws))
              (Wide.inst_deps (carryCore I')) /\
            Wide.PackageSet.In p (decodeS (carryCore I') S') /\
            Wide.VSet.In (snd c) ws /\
            Wide.PackageSet.In c (decodeS (carryCore I') S').
      Proof.
        intros c p H; cbn [decodeW snd] in H.
        apply Wide.ParentRel.union_spec in H; destruct H as [H | H].
        - apply mem_embPi in H; destruct H as ([m u] & [n v] & H & _).
          apply mem_parents in H; destruct H as (vs & HD & _).
          rewrite unembed_carryCore in HD.
          destruct (Source.DependencyRel.empty_spec HD).
        - apply mem_carriedParents in H.
          destruct H as (ws & Hd & _ & Hp & Hu & Hc).
          exists ws; auto.
      Qed.

      Theorem carry_complete_at :
          Wide.IsResolution (carryCore I') (fst (decodeW (carryCore I') S'))
            (snd (decodeW (carryCore I') S')).
      Proof.
        assert (Hps : forall c p,
                   Wide.ParentRel.In (c, p) (snd (decodeW (carryCore I') S')) ->
                   Wide.PackageSet.In c (decodeS (carryCore I') S'))
          by (intros c p H; destruct (pi_cc c p H) as (? & _ & _ & _ & ?);
              assumption).
        constructor; [constructor |];
          cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
            Wide.Concurrent.inst_gran Wide.Concurrent.inst_root];
          cbn [decodeW fst snd].
        - intros y Hy; apply mem_decodeS_cc in Hy.
          destruct Hy as [q [Hq ->]]; apply mem_cc_real.
          exists q; split; [exact (C.res_subset _ _ Hres _ Hq) | reflexivity].
        - apply mem_decodeS_cc; exists (C.inst_root I').
          split; [exact (C.res_root_mem _ _ Hres) | reflexivity].
        - intros p Hp y ws Hd.
          destruct (proj1 (mem_decodeS_cc p) Hp) as [q [Hq Ep]].
          apply mem_cc_deps in Hd.
          destruct Hd as (q0 & y0 & ws0 & Hd & E & -> & ->).
          rewrite Ep in E; apply fromCore_inj in E; subst q0.
          destruct (C.res_dep_closure _ _ Hres _ Hq _ _ Hd) as [u [Hu HuS]].
          assert (HuD : Wide.PackageSet.In (NW.Carried y0, u)
                          (decodeS (carryCore I') S'))
            by (apply mem_decodeS_cc; exists (y0, u); auto).
          exists u; split; [apply mem_toWVS; exact Hu |].
          split; [exact HuD |].
          apply Wide.ParentRel.union_spec; right.
          apply mem_carriedParents; exists (toWVS ws0); cbn [fst snd].
          split; [| split; [| split; [exact Hp |
                                      split; [apply mem_toWVS; exact Hu
                                             | exact HuD]]]].
          + rewrite Ep; apply mem_cc_deps; exists q, y0, ws0; auto.
          + apply andb_false_iff; right; reflexivity.
        - intros n v v' p H1 H2.
          exact (decodeS_unique _ _ _ (Hps _ _ H1) (Hps _ _ H2)).
        - intros n v v' _ _ E; exact E.
        - intros c p H; destruct (pi_cc c p H) as (? & _ & Hp & _ & Hc).
          auto.
        - intros p Hp n v v' H1 H2.
          exact (decodeS_unique _ _ _
                   (inSubW_mem _ _ _ _ _ Hps Hp H1)
                   (inSubW_mem _ _ _ _ _ Hps Hp H2)).
      Qed.
    End CarryComplete.

    Theorem carry_complete : forall I', K.Complete (carryCore I') I'.
    Proof. intros I' S' Hres; exact (carry_complete_at I' S' Hres). Qed.

    Theorem liftImage_correct : forall x I',
        K.Sound (liftImage x I') I' /\ K.Complete (liftImage x I') I'.
    Proof.
      intros x I'; unfold liftImage.
      destruct (imageb x I') eqn:E; [exact (image_correct _ _ E) |].
      exact (conj (carry_sound I') (carry_complete I')).
    Qed.

    (* The root, read off the core's root: the inverse of embedRoot. *)
    Definition rootOfCore (r' : C.Package.t) : option Package.t :=
      match r' with
      | (ReducedN.Occurrence n q, v) =>
          if PackageEqb.eqb q (n, v) then Some q else None
      | _ => None
      end.

    Lemma rootOfCore_embedRoot : forall r, rootOfCore (embedRoot r) = Some r.
    Proof.
      intros [n v]; unfold rootOfCore, embedRoot; cbn [fst snd].
      rewrite PackageEqb.eqb_refl; reflexivity.
    Qed.

    (* The image test at the root the core's root names; a root of another
       shape is no reduction output, and is carried. *)
    Definition lift (_ : CarryInput) (I' : C.Inst) : W.Inst :=
      match rootOfCore (C.inst_root I') with
      | Some x => liftImage x I'
      | None => carryCore I'
      end.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros I _; unfold lift.
      change (C.inst_root (AsReduction.reduce I))
        with (embedRoot (inst_root I)).
      rewrite rootOfCore_embedRoot; apply liftImage_round_trip.
    Qed.

    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c I' _; unfold lift.
      destruct (rootOfCore (C.inst_root I')) as [x |];
        [exact (liftImage_correct x I')
        | exact (conj (carry_sound I') (carry_complete I'))].
    Qed.

    (* The recogniser, as conditions on I': the root is the Occurrence of
       some x at x, and I' is the reduction of the image lift at x. *)
    Lemma rootOfCore_spec : forall r' x,
        rootOfCore r' = Some x <-> r' = embedRoot x.
    Proof.
      intros r' x; split.
      - destruct r' as [[n0 | n q | n v m q | n v m] v']; cbn [rootOfCore];
          try discriminate.
        destruct (PackageEqb.eqb q (n, v')) eqn:E; [| discriminate].
        intro H; injection H as <-.
        apply PackageEqb.eqb_true_iff in E; subst q; reflexivity.
      - intros ->; apply rootOfCore_embedRoot.
    Qed.

    Lemma imageb_spec : forall x I',
        imageb x I' = true <-> reduce (Lifting.lift x I') = I'.
    Proof.
      intros x I'; split; [apply image_reduce |].
      intro H; unfold imageb.
      assert (Hx : inst_root (Lifting.lift x I') = x) by reflexivity.
      set (L := Lifting.lift x I') in *; clearbody L; subst I'.
      cbn [reduce C.inst_real C.inst_deps C.inst_root]; rewrite Hx.
      rewrite (proj2 (C.PackageSet.equal_spec _ _) (fun _ => iff_refl _)),
        (proj2 (C.DependencyRel.equal_spec _ _) (fun _ => iff_refl _)),
        (proj2 (ceqb_iff _ _) eq_refl).
      reflexivity.
    Qed.

    (* The lift's two branches: the image lift where I' is recognised, and
       the carried core instance otherwise. *)
    Theorem lift_spec : forall c I',
        (exists x, C.inst_root I' = embedRoot x /\
           reduce (Lifting.lift x I') = I' /\
           lift c I' = embedW (Lifting.lift x I')) \/
        ((forall x, C.inst_root I' = embedRoot x ->
            reduce (Lifting.lift x I') <> I') /\
         lift c I' = carryCore I').
    Proof.
      intros c I'; unfold lift.
      destruct (rootOfCore (C.inst_root I')) as [x |] eqn:Er.
      - apply rootOfCore_spec in Er; unfold liftImage.
        destruct (imageb x I') eqn:Ei.
        + left; exists x; split; [exact Er |].
          split; [apply imageb_spec; exact Ei | reflexivity].
        + right; split; [| reflexivity].
          intros x' Ex' Hr; rewrite Er in Ex'.
          assert (E : x = x').
          { pose proof (f_equal rootOfCore Ex') as E.
            rewrite !rootOfCore_embedRoot in E; injection E; auto. }
          subst x'; apply imageb_spec in Hr; congruence.
      - right; split; [| reflexivity].
        intros x Ex; rewrite Ex, rootOfCore_embedRoot in Er; discriminate Er.
    Qed.

    (* The image lift's components by membership. *)
    Lemma mem_liftReal : forall R' n v,
        PackageSet.In (n, v) (Lifting.liftReal R') <->
        exists q, C.PackageSet.In (ReducedN.Occurrence n q, v) R'.
    Proof.
      intros R' n v; unfold Lifting.liftReal.
      rewrite Lifting.SOtp.mem_filterMap; split.
      - intros [[x w] [Hx Hf]]; cbn beta iota in Hf.
        destruct x as [| n' q | | ]; try discriminate Hf.
        injection Hf as E1 E2; subst; exists q; exact Hx.
      - intros [q Hq]; exists (ReducedN.Occurrence n q, v).
        split; [exact Hq | reflexivity].
    Qed.

    Lemma mem_carriedDeps : forall D' n v m vs,
        Source.DependencyRel.In ((n, v), (m, vs)) (Lifting.carriedDeps D')
        <-> exists q n' v' q' ws,
          C.DependencyRel.In ((ReducedN.Occurrence n q, v),
            (ReducedN.Intermediate n' v' m q', ws)) D' /\
          vs = Lifting.decodeVS ws.
    Proof.
      intros D' n v m vs; unfold Lifting.carriedDeps.
      rewrite Lifting.SOtdd.mem_filterMap; split.
      - intros [[[x w] [y ws]] [He Hf]]; unfold Lifting.tryInvDep in Hf.
        destruct x as [| n1 q | | ]; destruct y as [| | n2 v2 m2 q2 | ];
          cbn beta iota in Hf; try discriminate Hf.
        injection Hf as E1 E2 E3 E4; subst.
        exists q, n2, v2, q2, ws; split; [exact He | reflexivity].
      - intros (q & n' & v' & q' & ws & He & ->).
        exists ((ReducedN.Occurrence n q, v),
                (ReducedN.Intermediate n' v' m q', ws)).
        split; [exact He | reflexivity].
    Qed.

    Lemma soleb_spec : forall r R',
        Lifting.soleb r R' = true <->
        forall n q v, C.PackageSet.In (ReducedN.Occurrence n q, v) R' -> q = r.
    Proof.
      intros r R'; unfold Lifting.soleb.
      rewrite Bool.negb_true_iff, <- Bool.not_true_iff_false,
        C.PackageSet.exists_spec'; split.
      - intros H n q v Hq; destruct (PackageEqb.eqb q r) eqn:E;
          [apply PackageEqb.eqb_true_iff; exact E |].
        exfalso; apply H; exists (ReducedN.Occurrence n q, v); split;
          [exact Hq |].
        cbn beta iota; rewrite E; reflexivity.
      - intros H [[x v] [Hq Hb]]; destruct x as [| n q | | ];
          cbn beta iota in Hb; try discriminate Hb.
        rewrite (H n q v Hq), PackageEqb.eqb_refl in Hb; discriminate Hb.
    Qed.

    Lemma mem_liftPub : forall r R' D' n v m,
        PublicDependencyRel.In ((n, v), m) (Lifting.liftPub r R' D') <->
        exists q n' v' q' ws,
          C.DependencyRel.In ((ReducedN.Occurrence n q, v),
            (ReducedN.Intermediate n' v' m q', ws)) D' /\
          (q <> (n, v) \/ (Lifting.soleb r R' = true /\ q = r)).
    Proof.
      intros r R' D' n v m; unfold Lifting.liftPub.
      rewrite Lifting.SOtdu.mem_filterMap; split.
      - intros [[[x w] [y ws]] [He Hf]]; unfold Lifting.tryInvPub in Hf.
        destruct x as [| n1 q | | ]; destruct y as [| | n2 v2 m2 q2 | ];
          cbn beta iota in Hf; try discriminate Hf.
        destruct (orb (negb (PackageEqb.eqb q (n1, w)))
                    (andb (Lifting.soleb r R') (PackageEqb.eqb q r))) eqn:Hb;
          [| discriminate Hf].
        injection Hf as E1 E2 E3; subst.
        exists q, n2, v2, q2, ws; split; [exact He |].
        rewrite Bool.orb_true_iff, Bool.negb_true_iff,
          PackageEqb.eqb_false_iff, Bool.andb_true_iff,
          PackageEqb.eqb_true_iff in Hb.
        exact Hb.
      - intros (q & n' & v' & q' & ws & He & Hb).
        exists ((ReducedN.Occurrence n q, v),
                (ReducedN.Intermediate n' v' m q', ws)).
        split; [exact He |]; unfold Lifting.tryInvPub; cbn beta iota.
        replace (orb (negb (PackageEqb.eqb q (n, v)))
                   (andb (Lifting.soleb r R') (PackageEqb.eqb q r)))
          with true; [reflexivity |].
        symmetry; rewrite Bool.orb_true_iff, Bool.negb_true_iff,
          PackageEqb.eqb_false_iff, Bool.andb_true_iff,
          PackageEqb.eqb_true_iff.
        exact Hb.
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.

End CarryVisibility.

Module NatCarry := CarryVisibility Nat_as_OT Nat_as_OT.

(* The root the lift reads off the core: the reduction's root, and none
   for a root of another shape.  More in CarryVisibilityExamples.v. *)
Module Examples.
  Import NatCarry Vis.Reduction Codec.

  Definition occ (n : nat) (q : nat * nat) (v : nat) : C.Package.t :=
    (ReducedN.Occurrence n q, v).
  Definition itm (n v m : nat) (q : nat * nat) (u : nat) : C.Package.t :=
    (ReducedN.Intermediate n v m q, u).
  Definition agr (n v m u : nat) : C.Package.t :=
    (ReducedN.Agreement n v m, u).

  Definition vsl (l : list nat) : Vis.VSet.t := Vis.VSet.ofList l.
  Definition cvs (l : list nat) : C.VSet.t := C.VSet.ofList l.
  Definition mkVis Rl Dl Pl r : Vis.Inst :=
    Vis.MkInst (Vis.PackageSet.ofList Rl) (Vis.Source.DependencyRel.ofList Dl)
      (Vis.PublicDependencyRel.ofList Pl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition r0 : nat * nat := (0, 0).
  Definition p0 : nat * nat := (1, 0).
  Definition xN := ReducedN.Intermediate 5 5 5 (5, 5).

  (* (a) The reduction of a small instance with a private dependency: the
     root (0,0) needs 1 at 0 and 2 at 1; (1,0) needs 2 at 0, privately. *)
  Definition aI : Vis.Inst :=
    mkVis [(0, 0); (1, 0); (2, 0); (2, 1)]
      [((0, 0), (1, vsl [0])); ((0, 0), (2, vsl [1]));
       ((1, 0), (2, vsl [0]))] [] r0.
  Definition aCore := reduce aI.
  Example a_root : Lift.rootOfCore (C.inst_root aCore) = Some r0.
  Proof. reflexivity. Qed.

  (* Roots of other shapes: an Occurrence at another origin, and the
     root's name at another version. *)
  Definition tO :=
    mkCore [occ 1 (3, 3) 2; (xN, 1); (xN, 2)]
      [(occ 1 (3, 3) 2, (xN, cvs [1; 2]))] (occ 1 (3, 3) 2).
  Example tO_root : Lift.rootOfCore (C.inst_root tO) = None.
  Proof. reflexivity. Qed.
  Definition tR :=
    mkCore [occ 0 r0 5; occ 1 r0 0]
      [(occ 0 r0 5, (ReducedN.Occurrence 1 r0, cvs [0]))] (occ 0 r0 5).
  Example tR_root : Lift.rootOfCore (C.inst_root tR) = None.
  Proof. reflexivity. Qed.

  (* (k) of test/theories/CarryVisibilityExamples.v: the reduction of "the
     root needs 1 at 0", with one more package at an Intermediate name no
     dependency has.  Its image lift at the root makes that dependency
     public, as the root is the only origin, and reduces without the extra
     package; so all of kCore is carried, every dependency public. *)
  Definition kI : Vis.Inst :=
    mkVis [(0, 0); (1, 0)] [((0, 0), (1, vsl [0]))] [] r0.
  Definition kCore : C.Inst :=
    C.MkInst (C.PackageSet.add (xN, 0) (C.inst_real (reduce kI)))
      (C.inst_deps (reduce kI)) (C.inst_root (reduce kI)).
  Example k_image_pub :
    Vis.PublicDependencyRel.mem ((0, 0), 1)
      (Vis.inst_pub (Lifting.lift r0 kCore)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example k_lift :
    Wide.PackageSet.equal (Wide.inst_real (Lift.lift tt kCore))
      (Wide.PackageSet.ofList (map fromCore
         [occ 0 r0 0; occ 1 r0 0; itm 0 0 1 r0 0; agr 0 0 1 0; (xN, 0)])) &&
    Wide.PublicDependencyRel.equal (Wide.inst_pub (Lift.lift tt kCore))
      (Wide.PublicDependencyRel.ofList
         [(fromCore (occ 0 r0 0),
           NW.Carried (ReducedN.Intermediate 0 0 1 r0));
          (fromCore (itm 0 0 1 r0 0), NW.Carried (ReducedN.Occurrence 1 r0));
          (fromCore (itm 0 0 1 r0 0),
           NW.Carried (ReducedN.Agreement 0 0 1))]) &&
    wpeqb (Wide.inst_root (Lift.lift tt kCore)) (fromCore (occ 0 r0 0))
    = true.
  Proof. vm_compute; reflexivity. Qed.
End Examples.
