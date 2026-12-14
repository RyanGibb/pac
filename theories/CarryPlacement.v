From Stdlib Require Import Orders OrdersEx List Bool PeanoNat Lia.
From PackageCalculus Require Import Prelude Core Placement.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Placement's lift.  It goes into Placement over the reduction's own
   names and versions, so every core package is a package of the lift as
   it stands.  An original package (a, v) is read
   as the top-level occupant (Location nil a, Occupant v), a location as
   the list of those names, and the root as (Root a, Occupant v).  Decode
   and encode are the reduction's own on the names the lift recognises,
   and the identity on everything it carries, which sits at the top. *)
Module CarryPlacement (N V : UsualOrderedType).
  Module P := Placement N V.
  Import P.Reduction.
  Module C := P.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus P.AsReduction.
    Module Wide := Placement ReducedN_OT ReducedV_OT.
    Module W := Wide.AsReduction.
    Module NEqb := UOTEqb N.
    Module PEqb := UOTEqb P.Package.

    (* What the reduction erases: the depth.  The root, name and version,
       is the core's root. *)
    Definition CarryInput : Type := nat.
    Definition carryInput (I : P.AsReduction.Inst) : CarryInput := snd I.

    Definition toCore (p : Wide.Package.t) : C.Package.t := p.
    Definition fromCore (q : C.Package.t) : Wide.Package.t := q.

    Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
    Proof. reflexivity. Qed.
    Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
    Proof. reflexivity. Qed.

    (* An instance of Placement, read in the wider names. *)
    Definition embedName (a : N.t) : ReducedN.t := ReducedN.Location [] a.
    Definition embedLoc (l : P.Path.t) : Wide.Path.t :=
      List.map embedName l.
    Definition embedPkgW (p : P.Package.t) : Wide.Package.t :=
      (embedName (fst p), ReducedV.Occupant (snd p)).
    Definition rootW (p : P.Package.t) : Wide.Package.t :=
      (ReducedN.Root (fst p), ReducedV.Occupant (snd p)).

    Module SOv := SetOps V ReducedV_OT P.VSet Wide.VSet.
    Definition embedVS (vs : P.VSet.t) : Wide.VSet.t :=
      SOv.map ReducedV.Occupant vs.

    Module SOp := SetOps P.Package Wide.Package P.PackageSet Wide.PackageSet.
    Module SOd := SetOps P.Source.DependencyElt Wide.Source.DependencyElt
      P.Source.DependencyRel Wide.Source.DependencyRel.

    (* The root's edges are read under Root, as the reduction reads them; a
       real package equal to the root keeps them too. *)
    Definition embedRel (r : P.Package.t) (E : P.Source.DependencyRel.t) :
        Wide.Source.DependencyRel.t :=
      Wide.Source.DependencyRel.union
        (SOd.map (fun '(p, (n, vs)) => (embedPkgW p, (embedName n, embedVS vs)))
           E)
        (SOd.filterMap (fun '(p, (n, vs)) =>
            if PEqb.eqb p r then Some (rootW p, (embedName n, embedVS vs))
            else None) E).

    Definition embedInstW (I : P.Inst) : Wide.Inst :=
      let r := P.inst_root I in
      Wide.MkInst (SOp.map embedPkgW (P.inst_real I))
        (embedRel r (P.inst_deps I)) (embedRel r (P.inst_peers I))
        (embedRel r (P.inst_optDeps I)) (embedRel r (P.inst_optPeers I))
        (rootW r).

    Definition embedW (I : P.AsReduction.Inst) : W.Inst :=
      (embedInstW (fst I), snd I).

    Module SOl := SetOps P.LayoutElt Wide.LayoutElt P.LayoutRel Wide.LayoutRel.
    Definition embedLayout (L : P.LayoutRel.t) : Wide.LayoutRel.t :=
      SOl.map (fun '(l, p) => (embedLoc l, embedPkgW p)) L.

    (* The names J recognises: a name a is recognised when J mentions
       (Location nil a) and has no top-level package at a that is not an
       occupant; such a package marks a as carried. *)
    Definition locName (n : ReducedN.t) : option N.t :=
      match n with ReducedN.Location [] a => Some a | _ => None end.

    Definition isRoot (n : ReducedN.t) : bool :=
      match n with ReducedN.Root _ => true | _ => false end.

    Definition nameOf (n : ReducedN.t) : N.t :=
      match n with
      | ReducedN.Orig a | ReducedN.Root a | ReducedN.Location _ a
        | ReducedN.Walk _ a => a
      end.

    Definition markb (a : N.t) (q : Wide.Package.t) : bool :=
      match q with
      | (ReducedN.Location [] _, ReducedV.Occupant _) => false
      | (ReducedN.Location [] b, _) => NEqb.eqb a b
      | _ => false
      end.

    Definition carriedb (J : Wide.Inst) (a : N.t) : bool :=
      Wide.PackageSet.exists_ (markb a) (Wide.inst_real J).

    Module SOwn := SetOps Wide.Package N Wide.PackageSet NSet.
    Module SOwd := SetOps Wide.Source.DependencyElt N
      Wide.Source.DependencyRel NSet.
    Definition namesW (J : Wide.Inst) : NSet.t :=
      NSet.filter (fun a => negb (carriedb J a))
        (NSet.union
           (SOwn.filterMap (fun q => locName (fst q)) (Wide.inst_real J))
           (SOwd.filterMap (fun e => locName (fst (snd e))) (Wide.allRel J))).

    (* The reduction's names over the recognised ones, as rangeNames and
       InRange give them.  A Root name is among them when it is J's root's
       name; otherwise J's root is carried, and Root is a name like any
       other. *)
    Definition gridb (J : Wide.Inst) (d : nat) (n : ReducedN.t) : bool :=
      match n with
      | ReducedN.Orig _ => false
      | ReducedN.Root a =>
          match fst (Wide.inst_root J) with
          | ReducedN.Root b => NEqb.eqb a b
          | _ => false
          end
      | ReducedN.Location l a | ReducedN.Walk l a =>
          Nat.leb (length l) d &&
          forallb (fun b => NSet.mem b (namesW J)) (a :: l)
      end.

    Definition gridNames (J : Wide.Inst) (d : nat) : list ReducedN.t :=
      let ns := NSet.elements (namesW J) in
      List.flat_map (fun l =>
          List.flat_map
            (fun a => ReducedN.Location l a :: ReducedN.Walk l a :: nil) ns)
        (within ns d).

    Fixpoint unembedLoc (wl : Wide.Path.t) : option P.Path.t :=
      match wl with
      | [] => Some []
      | n :: wl' =>
          match locName n, unembedLoc wl' with
          | Some b, Some l => Some (b :: l)
          | _, _ => None
          end
      end.

    Module SOu := SetOps Wide.LayoutElt P.LayoutElt Wide.LayoutRel P.LayoutRel.
    Definition unembedLayout (L : Wide.LayoutRel.t) : P.LayoutRel.t :=
      SOu.filterMap (fun '(wl, (n, w)) =>
          match unembedLoc wl, locName n, w with
          | Some l, Some a, ReducedV.Occupant v => Some (l, (a, v))
          | _, _, _ => None
          end) L.

    (* The reduction's value on the grid's location names. *)
    Definition valueW (J : Wide.Inst) (L0 : P.LayoutRel.t) (n : ReducedN.t) :
        ReducedV.t :=
      match n with
      | ReducedN.Orig _ => ReducedV.Bot
      | ReducedN.Root _ => snd (Wide.inst_root J)
      | ReducedN.Location l a =>
          match P.VSet.choose (P.occupants L0 l a) with
          | Some v => ReducedV.Occupant v
          | None => ReducedV.Bot
          end
      | ReducedN.Walk l a =>
          match P.walk L0 l a with
          | Some (l', u) => ReducedV.Found l' u
          | None => ReducedV.Bot
          end
      end.

    Module SOc := SetOps Wide.LayoutElt C.Package Wide.LayoutRel C.PackageSet.

    (* The reduction's encode on the recognised names, with J's root as it
       stands; a carried package chosen at the top is itself. *)
    Definition encodeW (J : W.Inst) (L : Wide.LayoutRel.t) :
        C.PackageSet.t :=
      C.PackageSet.add (toCore (Wide.inst_root (fst J)))
        (C.PackageSet.union
           (C.PackageSet.ofList
              (List.map (fun n => (n, valueW (fst J) (unembedLayout L) n))
                 (gridNames (fst J) (snd J))))
           (SOc.filterMap (fun '(wl, q) =>
               match wl with
               | [] => if gridb (fst J) (snd J) (fst q) then None
                       else Some (toCore q)
               | _ => None
               end) L)).

    Module SOg := SetOps C.Package P.LayoutElt C.PackageSet P.LayoutRel.
    Definition gridOccupants (J : Wide.Inst) (d : nat) (S' : C.PackageSet.t) :
        P.LayoutRel.t :=
      SOg.filterMap (fun q =>
          match q with
          | (ReducedN.Location l a, ReducedV.Occupant v) =>
              if gridb J d (ReducedN.Location l a) then Some (l, (a, v))
                else None
          | _ => None
          end) S'.

    Module SOk := SetOps C.Package Wide.LayoutElt C.PackageSet Wide.LayoutRel.

    (* The reduction's decode on the recognised names: the occupants the
       root's edges reach.  A carried core package of J is itself, at the
       top. *)
    Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) :
        Wide.LayoutRel.t :=
      Wide.LayoutRel.union
        (Wide.reachable (fst J)
           (embedLayout (gridOccupants (fst J) (snd J) S')))
        (SOk.filterMap (fun q =>
            if gridb (fst J) (snd J) (fst q) then None
            else if Wide.PackageSet.mem (fromCore q) (Wide.inst_real (fst J))
            then Some ([], fromCore q) else None) S').

    (* The reduction's own: a walk reads only its suffixes, and the normal
       form keeps what the reduction encodes. *)
    Lemma walk_agree : forall L L' l a,
        (forall l' v, P.Suffix l' l ->
           P.LayoutRel.In (l', (a, v)) L <-> P.LayoutRel.In (l', (a, v)) L') ->
        P.walk L l a = P.walk L' l a.
    Proof.
      intros L L' l a; induction l as [| b l IH]; intro H; cbn [P.walk].
      - assert (E : P.occupants L [] a = P.occupants L' [] a).
        { apply P.VSet.ext; intro v; rewrite !P.mem_occupants.
          apply H; apply P.SuffixRefl. }
        rewrite E; reflexivity.
      - assert (E : P.occupants L (b :: l) a = P.occupants L' (b :: l) a).
        { apply P.VSet.ext; intro v; rewrite !P.mem_occupants.
          apply H; apply P.SuffixRefl. }
        rewrite E, IH; [reflexivity |].
        intros l' v Hs; apply H; apply P.SuffixCons; exact Hs.
    Qed.

    Lemma reaches_agree : forall I L L' (G : P.Path.t -> Prop),
        G [] ->
        (forall l a v, P.LayoutRel.In (l, (a, v)) L' -> G (a :: l)) ->
        (forall l n, G l -> (exists p, P.Edge I p n) ->
           forall l' v, P.Suffix l' l ->
           P.LayoutRel.In (l', (n, v)) L <-> P.LayoutRel.In (l', (n, v)) L') ->
        forall o, P.Reaches I L o <-> P.Reaches I L' o.
    Proof.
      intros I L L' G Hnil HG Hag o; split; intro H.
      - induction H as [n l' u He Hw | l a v n l' u Hr IH He Hw].
        + apply (P.ReachesRoot I L' n l' u He).
          rewrite <- (walk_agree L L'); [exact Hw |].
          apply (Hag [] n Hnil); exists (P.inst_root I); exact He.
        + apply (P.ReachesStep I L' l a v n l' u IH He).
          rewrite <- (walk_agree L L'); [exact Hw |].
          apply (Hag (a :: l) n (HG _ _ _ (P.reaches_in _ _ _ IH))).
          exists (a, v); exact He.
      - induction H as [n l' u He Hw | l a v n l' u Hr IH He Hw].
        + apply (P.ReachesRoot I L n l' u He).
          rewrite (walk_agree L L'); [exact Hw |].
          apply (Hag [] n Hnil); exists (P.inst_root I); exact He.
        + apply (P.ReachesStep I L l a v n l' u IH He).
          rewrite (walk_agree L L'); [exact Hw |].
          apply (Hag (a :: l) n (HG _ _ _ (P.reaches_in _ _ _ Hr))).
          exists (a, v); exact He.
    Qed.

    Lemma reachable_agree : forall I L L' (G : P.Path.t -> Prop),
        G [] ->
        (forall l a v, P.LayoutRel.In (l, (a, v)) L' -> G (a :: l)) ->
        (forall l n, G l -> (exists p, P.Edge I p n) ->
           forall l' v, P.Suffix l' l ->
           P.LayoutRel.In (l', (n, v)) L <-> P.LayoutRel.In (l', (n, v)) L') ->
        (forall o, P.LayoutRel.In o L' -> P.LayoutRel.In o L) ->
        P.reachable I L = P.reachable I L'.
    Proof.
      intros I L L' G Hnil HG Hag Hsub; apply P.LayoutRel.ext; intro o.
      rewrite !P.mem_reachable, (reaches_agree I L L' G Hnil HG Hag o).
      split; intros [H1 H2]; split; try exact H2.
      - exact (P.reaches_in _ _ _ H2).
      - exact (Hsub _ H1).
    Qed.

    Lemma forall_suffix : forall (Q : N.t -> Prop) l' l,
        P.Suffix l' l -> List.Forall Q l -> List.Forall Q l'.
    Proof.
      intros Q l' l Hs; induction Hs as [| b l Hs IH]; intro H; [exact H |].
      exact (IH (List.Forall_inv_tail H)).
    Qed.

    Lemma root_reduceReal : forall I d,
        C.PackageSet.In (rootPkg I) (reduceReal I d).
    Proof.
      intros I d; apply mem_reduceReal; split; [reflexivity |].
      apply C.VSet.singleton_spec; reflexivity.
    Qed.

    Lemma mem_locationNames : forall I b,
        NSet.In b (locationNames I) ->
        (exists v, P.PackageSet.In (b, v) (P.inst_real I)) \/
        exists peer optional p vs,
          P.Source.DependencyRel.In (p, (b, vs)) (P.rel I peer optional).
    Proof.
      intros I b H; unfold locationNames in H; rewrite !NSet.union_spec in H.
      destruct H as [H | [[H | H] | [H | H]]];
        [left; apply SOpn.mem_map in H; destruct H as [[a v] [Hin E]];
         cbn [fst] in E; subst a; exists v; exact Hin
        | right; unfold relNames in H; apply SOdn.mem_map in H;
          destruct H as [[p [n vs]] [Hin E]]; cbn [fst snd] in E; subst n ..].
      - exists false, false, p, vs; exact Hin.
      - exists true, false, p, vs; exact Hin.
      - exists false, true, p, vs; exact Hin.
      - exists true, true, p, vs; exact Hin.
    Qed.

    Lemma dependerb_true : forall I p,
        P.PackageSet.In p (P.inst_real I) \/ p = P.inst_root I ->
        Lifting.dependerb I p = true.
    Proof.
      intros I p Hp; unfold Lifting.dependerb; apply orb_true_iff.
      destruct Hp as [Hp | ->];
        [left; apply P.PackageSet.mem_spec; exact Hp
        | right; apply Lifting.PackageEqb.eqb_refl].
    Qed.

    Lemma locationNames_normalForm : forall I b,
        NSet.In b (locationNames (Lifting.normalForm I)) ->
        NSet.In b (locationNames I).
    Proof.
      intros I b H; apply mem_locationNames in H.
      destruct H as [[v Hv] | [peer [optional [p [vs He]]]]].
      - exact (locationNames_repo I b v Hv).
      - rewrite Lifting.rel_normalForm, Lifting.mem_normalRel in He.
        destruct He as [_ [peer0 [He _]]].
        exact (locationNames_deps I peer0 optional p b vs He).
    Qed.

    Lemma inRange_normalForm : forall I d n,
        InRange (Lifting.normalForm I) d n -> InRange I d n.
    Proof.
      intros I d [n0 | a | l a | l a] H; cbn [InRange] in H |- *;
        [destruct H | exact H | |];
        destruct H as [Hl Hk]; split; try exact Hl;
        exact (List.Forall_impl _ (locationNames_normalForm I) Hk).
    Qed.

    Lemma reduceReal_normalForm : forall I d q,
        C.PackageSet.In q (reduceReal (Lifting.normalForm I) d) ->
        C.PackageSet.In q (reduceReal I d).
    Proof.
      intros I d [n w] H; apply mem_reduceReal in H; apply mem_reduceReal.
      destruct H as [Hn Hw]; split; [exact (inRange_normalForm I d n Hn) |].
      exact Hw.
    Qed.

    Lemma accept_empty : forall la,
        accept la P.VSet.empty = C.VSet.empty.
    Proof.
      intro la; apply C.VSet.ext; intro w; unfold accept; rewrite mem_along.
      split; [| intro H; destruct (C.VSet.empty_spec H)].
      intros [l' [u [_ [_ [Hu _]]]]]; destruct (P.VSet.empty_spec Hu).
    Qed.

    Lemma optAccept_land : forall I p l optional peer0 vs,
        P.PackageSet.In p (P.inst_real I) \/ (p = P.inst_root I /\ l = []) ->
        optAccept optional (P.land (andb peer0 (Lifting.peerKeptb I p vs)) l)
          vs =
        optAccept optional (P.land peer0 l) vs.
    Proof.
      intros I p l optional peer0 vs Hp.
      destruct (Lifting.peerKeptb I p vs) eqn:Hk;
        [rewrite andb_true_r; reflexivity |].
      rewrite andb_false_r; destruct peer0; [cbn [P.land] | reflexivity].
      unfold Lifting.peerKeptb in Hk; apply andb_false_iff in Hk.
      destruct Hk as [Hk | Hk].
      - destruct Hp as [Hp | [_ ->]]; [| reflexivity].
        apply P.PackageSet.mem_spec in Hp; congruence.
      - apply negb_false_iff, P.VSet.is_empty_iff in Hk; subst vs.
        unfold optAccept; rewrite !accept_empty; reflexivity.
    Qed.

    Lemma edgeAtoms_normalForm : forall I p l,
        P.PackageSet.In p (P.inst_real I) \/ (p = P.inst_root I /\ l = []) ->
        edgeAtoms (Lifting.normalForm I) p l = edgeAtoms I p l.
    Proof.
      intros I p l Hp; apply C.DependeeSet.ext; intro h.
      rewrite !mem_edgeAtoms; split.
      - intros [peer [optional [n [vs [He ->]]]]].
        rewrite Lifting.rel_normalForm, Lifting.mem_normalRel in He.
        destruct He as [_ [peer0 [He ->]]].
        exists peer0, optional, n, vs; split; [exact He |].
        rewrite (optAccept_land I p l optional peer0 vs Hp); reflexivity.
      - intros [peer0 [optional [n [vs [He ->]]]]].
        exists (andb peer0 (Lifting.peerKeptb I p vs)), optional, n, vs.
        split.
        + rewrite Lifting.rel_normalForm, Lifting.mem_normalRel; split.
          * apply dependerb_true; destruct Hp as [Hp | [Hp _]];
              [left | right]; exact Hp.
          * exists peer0; split; [exact He | reflexivity].
        + rewrite (optAccept_land I p l optional peer0 vs Hp); reflexivity.
    Qed.

    Lemma dependees_normalForm : forall I d q,
        C.PackageSet.In q (reduceReal I d) ->
        dependees (Lifting.normalForm I) q = dependees I q.
    Proof.
      intros I d [m w] Hq; destruct m as [| | l a | l a].
      - reflexivity.
      - destruct w as [v | l' u |]; cbn [dependees]; [| reflexivity..].
        change (P.inst_root (Lifting.normalForm I)) with (P.inst_root I).
        apply edgeAtoms_normalForm; right; split; reflexivity.
      - destruct w as [v | l' u |]; cbn [dependees]; [| reflexivity..].
        apply edgeAtoms_normalForm; left.
        apply mem_reduceReal, proj2, mem_versions_location in Hq.
        destruct Hq as [E | [v' [_ [Hv E]]]]; [discriminate E |].
        injection E as ->; exact Hv.
      - reflexivity.
    Qed.

    Lemma edge_normalForm : forall I p n,
        P.PackageSet.In p (P.inst_real I) \/ p = P.inst_root I ->
        P.Edge (Lifting.normalForm I) p n <-> P.Edge I p n.
    Proof.
      intros I p n Hp; split.
      - intros [peer [optional [vs He]]].
        rewrite Lifting.rel_normalForm, Lifting.mem_normalRel in He.
        destruct He as [_ [peer0 [He _]]]; exists peer0, optional, vs; exact He.
      - intros [peer0 [optional [vs He]]].
        exists (andb peer0 (Lifting.peerKeptb I p vs)), optional, vs.
        rewrite Lifting.rel_normalForm, Lifting.mem_normalRel; split;
          [exact (dependerb_true I p Hp) |].
        exists peer0; split; [exact He | reflexivity].
    Qed.

    Lemma reaches_normalForm : forall I L,
        (forall l a v, P.LayoutRel.In (l, (a, v)) L ->
           P.PackageSet.In (a, v) (P.inst_real I)) ->
        forall o, P.Reaches (Lifting.normalForm I) L o <-> P.Reaches I L o.
    Proof.
      intros I L HL o; split; intro H.
      - induction H as [n l' u He Hw | l a v n l' u Hr IH He Hw].
        + apply (P.ReachesRoot I L n l' u); [| exact Hw].
          apply (edge_normalForm I _ n); [right; reflexivity | exact He].
        + apply (P.ReachesStep I L l a v n l' u IH); [| exact Hw].
          apply (edge_normalForm I _ n); [| exact He].
          left; exact (HL _ _ _ (P.reaches_in _ _ _ Hr)).
      - induction H as [n l' u He Hw | l a v n l' u Hr IH He Hw].
        + apply (P.ReachesRoot (Lifting.normalForm I) L n l' u); [| exact Hw].
          apply (edge_normalForm I _ n); [right; reflexivity | exact He].
        + apply (P.ReachesStep (Lifting.normalForm I) L l a v n l' u IH);
            [| exact Hw].
          apply (edge_normalForm I _ n); [| exact He].
          left; exact (HL _ _ _ (P.reaches_in _ _ _ Hr)).
    Qed.

    (* The embedding into W is a renaming, which Placement's semantics
       respects. *)
    Lemma embedPkgW_inj : forall p p', embedPkgW p = embedPkgW p' -> p = p'.
    Proof.
      intros [a v] [a' v'] E; unfold embedPkgW, embedName in E.
      cbn [fst snd] in E; injection E as -> ->; reflexivity.
    Qed.

    Lemma embedLoc_inj : forall l l', embedLoc l = embedLoc l' -> l = l'.
    Proof.
      induction l as [| b l IH]; intros [| b' l'] E; try discriminate E;
        [reflexivity |].
      unfold embedLoc, embedName in E; cbn [List.map] in E.
      injection E as -> El; f_equal; apply IH; exact El.
    Qed.

    Lemma mem_embedRel : forall r E q n ws,
        Wide.Source.DependencyRel.In (q, (n, ws)) (embedRel r E) <->
        exists p m vs, P.Source.DependencyRel.In (p, (m, vs)) E /\
          n = embedName m /\ ws = embedVS vs /\
          (q = embedPkgW p \/ (q = rootW p /\ p = r)).
    Proof.
      intros r E q n ws; unfold embedRel.
      rewrite Wide.Source.DependencyRel.union_spec, SOd.mem_map,
        SOd.mem_filterMap; split.
      - intros [[[p [m vs]] [He E']] | [[p [m vs]] [He E']]];
          cbn beta iota in E'.
        + injection E' as -> -> ->; exists p, m, vs; auto.
        + destruct (PEqb.eqb p r) eqn:Hp; [| discriminate E'].
          apply PEqb.eqb_true_iff in Hp.
          injection E' as <- <- <-; exists p, m, vs; auto 7.
      - intros [p [m [vs [He [-> [-> [-> | [-> ->]]]]]]]].
        + left; exists (p, (m, vs)); split; [exact He | reflexivity].
        + right; exists (r, (m, vs)); split; [exact He |].
          cbn beta iota; rewrite PEqb.eqb_refl; reflexivity.
    Qed.

    Lemma rel_embed : forall I peer optional,
        Wide.rel (embedInstW I) peer optional =
        embedRel (P.inst_root I) (P.rel I peer optional).
    Proof. intros I [|] [|]; reflexivity. Qed.

    Lemma edges_embedPkgW : forall I p peer optional n ws,
        Wide.Source.DependencyRel.In (embedPkgW p, (n, ws))
          (Wide.rel (embedInstW I) peer optional) <->
        exists m vs,
          P.Source.DependencyRel.In (p, (m, vs)) (P.rel I peer optional) /\
          n = embedName m /\ ws = embedVS vs.
    Proof.
      intros I p peer optional n ws; rewrite rel_embed, mem_embedRel; split.
      - intros [p' [m [vs [He [-> [-> [E | [E _]]]]]]]].
        + apply embedPkgW_inj in E; subst p'; exists m, vs; auto.
        + unfold embedPkgW, rootW, embedName in E; discriminate E.
      - intros [m [vs [He [-> ->]]]]; exists p, m, vs; auto.
    Qed.

    Lemma edges_rootW : forall I peer optional n ws,
        Wide.Source.DependencyRel.In (rootW (P.inst_root I), (n, ws))
          (Wide.rel (embedInstW I) peer optional) <->
        exists m vs,
          P.Source.DependencyRel.In (P.inst_root I, (m, vs))
            (P.rel I peer optional) /\
          n = embedName m /\ ws = embedVS vs.
    Proof.
      intros I peer optional n ws; rewrite rel_embed, mem_embedRel; split.
      - intros [p' [m [vs [He [-> [-> [E | [_ E]]]]]]]].
        + unfold embedPkgW, rootW, embedName in E; discriminate E.
        + subst p'; exists m, vs; auto.
      - intros [m [vs [He [-> ->]]]]; exists (P.inst_root I), m, vs; auto 7.
    Qed.

    Lemma edge_embed : forall I p n,
        Wide.Edge (embedInstW I) (embedPkgW p) n <->
        exists m, n = embedName m /\ P.Edge I p m.
    Proof.
      intros I p n; split.
      - intros [peer [optional [ws He]]]; apply edges_embedPkgW in He.
        destruct He as [m [vs [He [-> _]]]].
        exists m; split; [reflexivity | exists peer, optional, vs; exact He].
      - intros [m [-> [peer [optional [vs He]]]]].
        exists peer, optional, (embedVS vs); apply edges_embedPkgW.
        exists m, vs; auto.
    Qed.

    Lemma edge_embed_root : forall I n,
        Wide.Edge (embedInstW I) (Wide.inst_root (embedInstW I)) n <->
        exists m, n = embedName m /\ P.Edge I (P.inst_root I) m.
    Proof.
      intros I n; change (Wide.inst_root (embedInstW I)) with
        (rootW (P.inst_root I)); split.
      - intros [peer [optional [ws He]]]; apply edges_rootW in He.
        destruct He as [m [vs [He [-> _]]]].
        exists m; split; [reflexivity | exists peer, optional, vs; exact He].
      - intros [m [-> [peer [optional [vs He]]]]].
        exists peer, optional, (embedVS vs); apply edges_rootW.
        exists m, vs; auto.
    Qed.

    Lemma mem_embedLayout : forall X o,
        Wide.LayoutRel.In o (embedLayout X) <->
        exists l p, o = (embedLoc l, embedPkgW p) /\ P.LayoutRel.In (l, p) X.
    Proof.
      intros X o; unfold embedLayout; rewrite SOl.mem_map; split.
      - intros [[l p] [Hin ->]]; exists l, p; split; [reflexivity | exact Hin].
      - intros [l [p [-> Hin]]]; exists (l, p); split;
          [exact Hin | reflexivity].
    Qed.

    Lemma mem_embedVS : forall vs u,
        Wide.VSet.In (ReducedV.Occupant u) (embedVS vs) <-> P.VSet.In u vs.
    Proof.
      intros vs u; unfold embedVS; rewrite SOv.mem_map; split.
      - intros [u' [Hu E]]; injection E as ->; exact Hu.
      - intro Hu; exists u; split; [exact Hu | reflexivity].
    Qed.

    Definition Unique (X : P.LayoutRel.t) : Prop :=
      forall l a v v', P.LayoutRel.In (l, (a, v)) X ->
        P.LayoutRel.In (l, (a, v')) X -> v = v'.

    Lemma occupants_embed : forall X l a w,
        Wide.VSet.In w
          (Wide.occupants (embedLayout X) (embedLoc l) (embedName a)) <->
        exists v, w = ReducedV.Occupant v /\ P.LayoutRel.In (l, (a, v)) X.
    Proof.
      intros X l a w; rewrite Wide.mem_occupants, mem_embedLayout; split.
      - intros [l' [[a' v'] [E H]]]; unfold embedPkgW in E.
        cbn [fst snd] in E; injection E as El Ea ->.
        apply embedLoc_inj in El;
          try (unfold embedName in Ea; injection Ea as Ea).
        subst; exists v'; split; [reflexivity | exact H].
      - intros [v [-> H]]; exists l, (a, v); split; [reflexivity | exact H].
    Qed.

    Lemma walk_embed : forall X l a, Unique X ->
        Wide.walk (embedLayout X) (embedLoc l) (embedName a) =
        match P.walk X l a with
        | Some (l', u) => Some (embedLoc l', ReducedV.Occupant u)
        | None => None
        end.
    Proof.
      intros X l a Hu.
      assert (Hc : forall l0,
                 Wide.VSet.choose (Wide.occupants (embedLayout X)
                                  (List.map embedName l0) (embedName a)) =
                 match P.VSet.choose (P.occupants X l0 a) with
                 | Some v => Some (ReducedV.Occupant v)
                 | None => None
                 end).
      { intro l0; destruct (P.VSet.choose (P.occupants X l0 a)) as [v |] eqn:Hp.
        - apply P.VSet.choose_spec1, P.mem_occupants in Hp.
          destruct (Wide.VSet.choose _) as [w |] eqn:Hw.
          + apply Wide.VSet.choose_spec1 in Hw.
            apply (occupants_embed X l0 a w) in Hw.
            destruct Hw as [v' [-> Hv']]; rewrite (Hu _ _ _ _ Hv' Hp).
            reflexivity.
          + apply Wide.VSet.choose_spec2 in Hw; exfalso.
            apply (Hw (ReducedV.Occupant v)), (occupants_embed X l0 a).
            exists v; split; [reflexivity | exact Hp].
        - apply P.VSet.choose_spec2 in Hp.
          destruct (Wide.VSet.choose _) as [w |] eqn:Hw; [| reflexivity].
          apply Wide.VSet.choose_spec1 in Hw.
          apply (occupants_embed X l0 a w) in Hw.
          destruct Hw as [v' [_ Hv']]; exfalso.
          apply (Hp v'), P.mem_occupants; exact Hv'. }
      unfold embedLoc; induction l as [| b l IH].
      - pose proof (Hc []) as H1; cbn [List.map] in H1 |- *.
        cbn [Wide.walk P.walk]; rewrite H1.
        destruct (P.VSet.choose _); reflexivity.
      - pose proof (Hc (b :: l)) as H1; cbn [List.map] in H1 |- *.
        cbn [Wide.walk P.walk]; rewrite H1, IH.
        destruct (P.VSet.choose _); reflexivity.
    Qed.

    Lemma suffix_embed : forall l' l,
        Wide.Suffix (embedLoc l') (embedLoc l) <-> P.Suffix l' l.
    Proof.
      intros l' l; split.
      - revert l'; induction l as [| b l IH]; intros l' H.
        + remember (embedLoc []) as wl eqn:Ewl in H.
          destruct H as [| b' wl' H]; [| discriminate Ewl].
          apply embedLoc_inj in Ewl; subst; apply P.SuffixRefl.
        + remember (embedLoc (b :: l)) as wl eqn:Ewl in H.
          destruct H as [| b' wl' H].
          * apply embedLoc_inj in Ewl; subst; apply P.SuffixRefl.
          * unfold embedLoc in Ewl; cbn [List.map] in Ewl.
            injection Ewl as _ Ewl; subst wl'.
            apply P.SuffixCons, IH; exact H.
      - intro H; induction H as [| b l H IH];
          [apply Wide.SuffixRefl | exact (Wide.SuffixCons _ _ _ IH)].
    Qed.

    Lemma land_embed : forall peer l,
        Wide.land peer (embedLoc l) = embedLoc (P.land peer l).
    Proof. intros [|] [| b l]; reflexivity. Qed.

    Lemma meets_embed : forall X l la m vs optional, Unique X ->
        Wide.Meets (embedLayout X) (embedLoc l) (embedLoc la) (embedName m)
          (embedVS vs) optional <->
        P.Meets X l la m vs optional.
    Proof.
      intros X l la m vs optional Hu.
      unfold Wide.Meets, P.Meets, Wide.Resolves, P.Resolves.
      rewrite (walk_embed X l m Hu).
      destruct (P.walk X l m) as [[l0 u0] |]; split.
      - intros [[l' [u [E [Hs Hv]]]] | [_ E]]; [| discriminate E].
        injection E as <- <-; left; exists l0, u0.
        split; [reflexivity | split];
          [apply suffix_embed; exact Hs | apply mem_embedVS; exact Hv].
      - intros [[l' [u [E [Hs Hv]]]] | [_ E]]; [| discriminate E].
        injection E as <- <-; left; exists (embedLoc l0),
          (ReducedV.Occupant u0).
        split; [reflexivity | split];
          [apply suffix_embed; exact Hs | apply mem_embedVS; exact Hv].
      - intros [[l' [u [E _]]] | [Ho _]]; [discriminate E |].
        right; split; [exact Ho | reflexivity].
      - intros [[l' [u [E _]]] | [Ho _]]; [discriminate E |].
        right; split; [exact Ho | reflexivity].
    Qed.

    Lemma holds_embed : forall I X q p l, Unique X ->
        (forall peer optional n ws,
           Wide.Source.DependencyRel.In (q, (n, ws))
             (Wide.rel (embedInstW I) peer optional) <->
           exists m vs,
             P.Source.DependencyRel.In (p, (m, vs)) (P.rel I peer optional) /\
             n = embedName m /\ ws = embedVS vs) ->
        Wide.Holds (embedInstW I) (embedLayout X) (embedLoc l) q <->
        P.Holds I X l p.
    Proof.
      intros I X q p l Hu Hq; unfold Wide.Holds, P.Holds; split.
      - intros H peer optional m vs He.
        assert (He' : Wide.Source.DependencyRel.In
                        (q, (embedName m, embedVS vs))
                        (Wide.rel (embedInstW I) peer optional))
          by (apply Hq; exists m, vs; auto).
        specialize (H _ _ _ _ He'); rewrite land_embed in H.
        exact (proj1 (meets_embed X l (P.land peer l) m vs optional Hu) H).
      - intros H peer optional n ws He; apply Hq in He.
        destruct He as [m [vs [He [-> ->]]]]; rewrite land_embed.
        apply meets_embed; [exact Hu | exact (H _ _ _ _ He)].
    Qed.

    Lemma depth_embed : forall d X,
        P.Depth d X <-> Wide.Depth d (embedLayout X).
    Proof.
      intros d X; split.
      - intros H wl q Hin; apply mem_embedLayout in Hin.
        destruct Hin as [l [p [E Hin]]]; injection E as -> ->.
        unfold embedLoc; rewrite List.length_map; exact (H _ _ Hin).
      - intros H l p Hin.
        assert (Hw : Wide.LayoutRel.In (embedLoc l, embedPkgW p)
                       (embedLayout X))
          by (apply mem_embedLayout; exists l, p; auto).
        specialize (H _ _ Hw); unfold embedLoc in H.
        rewrite List.length_map in H; exact H.
    Qed.

    Lemma res_embed : forall I X,
        P.IsResolution I X <->
        Wide.IsResolution (embedInstW I) (embedLayout X).
    Proof.
      intros I X; split.
      - intros [Hsub Hu Htree Hroot Hdep]; constructor.
        + intros wl q H; apply mem_embedLayout in H.
          destruct H as [l [p [E Hin]]]; injection E as -> ->.
          change (Wide.PackageSet.In (embedPkgW p)
                    (SOp.map embedPkgW (P.inst_real I))).
          apply SOp.mem_map; exists p; split;
            [exact (Hsub _ _ Hin) | reflexivity].
        + intros wl an v v' H H'; apply mem_embedLayout in H, H'.
          destruct H as [l [[a u] [E Hin]]], H' as [l' [[a' u'] [E' Hin']]].
          unfold embedPkgW, embedName in E, E'; cbn [fst snd] in E, E'.
          injection E as E1 E2 ->; injection E' as E1' E2' ->.
          rewrite E1 in E1'; apply embedLoc_inj in E1'.
          rewrite E2 in E2'; try (injection E2' as E2'); subst.
          rewrite (Hu _ _ _ _ Hin Hin'); reflexivity.
        + intros b' wl q H; apply mem_embedLayout in H.
          destruct H as [[| b l] [p [E Hin]]];
            [change (embedLoc []) with (@nil ReducedN.t) in E;
             discriminate E |].
          change (embedLoc (b :: l)) with (embedName b :: embedLoc l) in E.
          injection E as -> -> ->.
          destruct (Htree _ _ _ Hin) as [u Hu'].
          exists (ReducedV.Occupant u); apply mem_embedLayout.
          exists l, (b, u); auto.
        + change (Wide.Holds (embedInstW I) (embedLayout X) (embedLoc [])
                    (rootW (P.inst_root I))).
          apply (holds_embed I X _ (P.inst_root I) []);
            [exact Hu | apply edges_rootW | exact Hroot].
        + intros wl an v H; apply mem_embedLayout in H.
          destruct H as [l [[a u] [E Hin]]].
          unfold embedPkgW in E; cbn [fst snd] in E; injection E as -> -> ->.
          change (Wide.Holds (embedInstW I) (embedLayout X) (embedLoc (a :: l))
                    (embedPkgW (a, u))).
          apply (holds_embed I X _ (a, u) (a :: l));
            [exact Hu | apply edges_embedPkgW | exact (Hdep _ _ _ Hin)].
      - intros [Hsub Hu Htree Hroot Hdep].
        assert (HX : forall l p, P.LayoutRel.In (l, p) X ->
                       Wide.LayoutRel.In (embedLoc l, embedPkgW p)
                         (embedLayout X))
          by (intros l p H; apply mem_embedLayout; exists l, p; auto).
        assert (HuX : Unique X).
        { intros l a v v' H H'.
          pose proof (Hu _ _ _ _ (HX _ _ H) (HX _ _ H')) as E.
          injection E as E; exact E. }
        constructor.
        + intros l p H; specialize (Hsub _ _ (HX _ _ H)).
          change (Wide.PackageSet.In (embedPkgW p)
                    (SOp.map embedPkgW (P.inst_real I))) in Hsub.
          apply SOp.mem_map in Hsub; destruct Hsub as [p' [Hp' E]].
          apply embedPkgW_inj in E; subst p'; exact Hp'.
        + exact HuX.
        + intros b l p H; specialize (Htree _ _ _ (HX _ _ H)).
          destruct Htree as [w Hw]; apply mem_embedLayout in Hw.
          destruct Hw as [l' [[b' u] [E Hin]]].
          unfold embedPkgW in E; cbn [fst snd] in E.
          injection E as El Eb _; apply embedLoc_inj in El.
          try (unfold embedName in Eb; injection Eb as Eb); subst.
          exists u; exact Hin.
        + apply (holds_embed I X (rootW (P.inst_root I)) (P.inst_root I) []);
            [exact HuX | apply edges_rootW | exact Hroot].
        + intros l a v H.
          apply (holds_embed I X (embedPkgW (a, v)) (a, v) (a :: l));
            [exact HuX | apply edges_embedPkgW |].
          exact (Hdep _ _ _ (HX _ _ H)).
    Qed.

    Lemma unembedLoc_embed : forall l, unembedLoc (embedLoc l) = Some l.
    Proof.
      unfold embedLoc; induction l as [| b l IH]; [reflexivity |].
      cbn [List.map unembedLoc]; rewrite IH; reflexivity.
    Qed.

    (* Every resolution of an embedded instance is an embedded layout. *)
    Lemma res_embedded : forall I L,
        Wide.IsResolution (embedInstW I) L -> L = embedLayout (unembedLayout L).
    Proof.
      intros I L [Hsub _ Htree _ _].
      assert (Hshape : forall wl q, Wide.LayoutRel.In (wl, q) L ->
                 exists l p, wl = embedLoc l /\ q = embedPkgW p).
      { intro wl; induction wl as [| b' wl IH]; intros q H;
          pose proof (Hsub _ _ H) as Hq;
          change (Wide.PackageSet.In q (SOp.map embedPkgW (P.inst_real I)))
            in Hq;
          apply SOp.mem_map in Hq; destruct Hq as [p [_ ->]].
        - exists [], p; auto.
        - destruct (Htree _ _ _ H) as [u Hu].
          destruct (IH _ Hu) as [l [p' [-> E]]].
          unfold embedPkgW in E; injection E as -> _.
          exists (fst p' :: l), p; auto. }
      apply Wide.LayoutRel.ext; intro o; rewrite mem_embedLayout; split.
      - intro H; destruct o as [wl q].
        destruct (Hshape _ _ H) as [l [p [-> ->]]]; exists l, p.
        split; [reflexivity |].
        unfold unembedLayout; apply SOu.mem_filterMap.
        exists (embedLoc l, embedPkgW p); split; [exact H |].
        destruct p as [a v]; unfold embedPkgW; cbn beta iota.
        rewrite unembedLoc_embed; reflexivity.
      - intros [l [p [-> H]]]; unfold unembedLayout in H.
        apply SOu.mem_filterMap in H; destruct H as [[wl [n w]] [Hin E]].
        destruct (Hshape _ _ Hin) as [l' [[a' v'] [-> E']]].
        unfold embedPkgW in E'; cbn [fst snd] in E'; injection E' as -> ->.
        cbn beta iota in E; rewrite unembedLoc_embed in E.
        cbn in E; injection E as <- <-; exact Hin.
    Qed.

    (* On an embedded instance every name is recognised, and the grid is
       the reduction's range. *)
    Lemma carriedb_embed : forall I a, carriedb (embedInstW I) a = false.
    Proof.
      intros I a; unfold carriedb.
      destruct (Wide.PackageSet.exists_ _ _) eqn:E; [| reflexivity].
      apply Wide.PackageSet.exists_spec' in E; destruct E as [q [Hq Hm]].
      change (Wide.PackageSet.In q (SOp.map embedPkgW (P.inst_real I))) in Hq.
      apply SOp.mem_map in Hq; destruct Hq as [p [_ ->]].
      unfold markb, embedPkgW, embedName in Hm; discriminate Hm.
    Qed.

    Lemma namesW_embed : forall I, namesW (embedInstW I) = locationNames I.
    Proof.
      intro I; apply NSet.ext; intro b; unfold namesW.
      rewrite NSet.filter_spec'; cbv beta; rewrite carriedb_embed.
      rewrite NSet.union_spec, SOwn.mem_filterMap, SOwd.mem_filterMap.
      split.
      - intros [[[q [Hq E]] | [[q [n ws]] [He E]]] _].
        + change (Wide.PackageSet.In q (SOp.map embedPkgW (P.inst_real I)))
            in Hq.
          apply SOp.mem_map in Hq; destruct Hq as [[a v] [Hav ->]].
          cbn in E; injection E as <-; exact (locationNames_repo I a v Hav).
        + apply Wide.mem_allRel in He; destruct He as [peer [optional He]].
          rewrite rel_embed, mem_embedRel in He.
          destruct He as [p [m [vs [He [-> _]]]]].
          cbn in E; injection E as <-.
          exact (locationNames_deps I peer optional p m vs He).
      - intro H; split; [| reflexivity].
        apply mem_locationNames in H.
        destruct H as [[v Hv] | [peer [optional [p [vs He]]]]].
        + left; exists (embedPkgW (b, v)); split; [| reflexivity].
          change (Wide.PackageSet.In (embedPkgW (b, v))
                    (SOp.map embedPkgW (P.inst_real I))).
          apply SOp.mem_map; exists (b, v); split; [exact Hv | reflexivity].
        + right; exists (embedPkgW p, (embedName b, embedVS vs)).
          split; [| reflexivity].
          apply Wide.mem_allRel; exists peer, optional.
          rewrite rel_embed, mem_embedRel; exists p, b, vs; auto.
    Qed.

    Lemma gridb_embed : forall I d n,
        gridb (embedInstW I) d n = true <-> InRange I d n.
    Proof.
      intros I d [n0 | a | l a | l a]; cbn [gridb InRange];
        [split; [discriminate | intros []]
        | change (NEqb.eqb a (fst (P.inst_root I)) = true <->
                 a = fst (P.inst_root I)); apply NEqb.eqb_true_iff | |];
        rewrite namesW_embed, andb_true_iff, Nat.leb_le, forallb_forall;
        unfold LocationPath; rewrite List.Forall_forall;
        setoid_rewrite NSet.mem_spec; reflexivity.
    Qed.

    Lemma gridb_top : forall I d a v,
        P.PackageSet.In (a, v) (P.inst_real I) ->
        gridb (embedInstW I) d (ReducedN.Location [] a) = true.
    Proof.
      intros I d a v H; apply gridb_embed; cbn [InRange]; split;
        [cbn [length]; lia |].
      constructor; [exact (locationNames_repo I a v H) | constructor].
    Qed.

    Lemma gridNames_embed : forall I d,
        rangeNames I d =
        ReducedN.Root (fst (P.inst_root I)) :: gridNames (embedInstW I) d.
    Proof.
      intros I d; unfold gridNames, rangeNames; rewrite namesW_embed.
      reflexivity.
    Qed.

    Lemma unembedLayout_embed : forall L,
        unembedLayout (embedLayout L) = L.
    Proof.
      intro L; apply P.LayoutRel.ext; intros [l [a v]].
      unfold unembedLayout; rewrite SOu.mem_filterMap; split.
      - intros [[wl [n w]] [Hin E]]; apply mem_embedLayout in Hin.
        destruct Hin as [l' [[a' v'] [E' Hin]]].
        unfold embedPkgW in E'; cbn [fst snd] in E'.
        injection E' as -> -> ->; cbn beta iota in E.
        rewrite unembedLoc_embed in E; cbn in E.
        injection E as <- <- <-; exact Hin.
      - intro H; exists (embedLoc l, embedPkgW (a, v)); split;
          [apply mem_embedLayout; exists l, (a, v); auto |].
        unfold embedPkgW; cbn beta iota; rewrite unembedLoc_embed.
        reflexivity.
    Qed.

    (* The codec: encodeW at an embedded instance is the reduction's
       encode there; decodeW at the embedded normal form is the embedding
       of the reduction's decode at I, on every core resolution of
       reduce I. *)
    Lemma encodeW_embedInst : forall I0 d L,
        (forall l p, P.LayoutRel.In (l, p) L ->
           P.PackageSet.In p (P.inst_real I0)) ->
        encodeW (embedInstW I0, d) (embedLayout L) = coreResolution I0 d L.
    Proof.
      intros I0 d L HL; apply C.PackageSet.ext; intro q.
      unfold encodeW, coreResolution; cbn [fst snd].
      rewrite unembedLayout_embed, gridNames_embed.
      replace (List.map (fun n => (n, valueW (embedInstW I0) L n))
                 (gridNames (embedInstW I0) d))
        with (List.map (fun n => (n, value I0 L n))
                (gridNames (embedInstW I0) d))
        by (apply List.map_ext; intros [n0 | a | l a | l a]; reflexivity).
      rewrite C.PackageSet.add_spec, C.PackageSet.union_spec,
        !C.PackageSet.mem_ofList, SOc.mem_filterMap.
      cbn [List.map List.In]; split.
      - intros [-> | [H | [[wl q'] [Hin E]]]];
          [left; reflexivity | right; exact H | exfalso].
        apply mem_embedLayout in Hin; destruct Hin as [l [[a v] [E' Hin]]].
        injection E' as -> ->; destruct l as [| b l];
          [| cbn beta iota in E; discriminate E].
        cbn beta iota in E; unfold embedPkgW, embedName in E; cbn [fst] in E.
        rewrite (gridb_top I0 d a v (HL _ _ Hin)) in E; discriminate E.
      - intros [<- | H]; [left; reflexivity | right; left; exact H].
    Qed.

    Theorem encodeW_embedW : forall I L,
        (forall l p, P.LayoutRel.In (l, p) L ->
           P.PackageSet.In p (P.inst_real (fst I))) ->
        encodeW (embedW (Lifting.normalForm (fst I), snd I))
          (embedLayout L) =
        P.AsReduction.encode (Lifting.normalForm (fst I), snd I) L.
    Proof.
      intros [I d] L HL.
      exact (encodeW_embedInst (Lifting.normalForm I) d L HL).
    Qed.

    Lemma mem_gridOccupants : forall J d S' l a v,
        P.LayoutRel.In (l, (a, v)) (gridOccupants J d S') <->
        C.PackageSet.In (ReducedN.Location l a, ReducedV.Occupant v) S' /\
        gridb J d (ReducedN.Location l a) = true.
    Proof.
      intros J d S' l a v; unfold gridOccupants; rewrite SOg.mem_filterMap.
      split.
      - intros [[[| | l' a' | l' a'] [v' | l'' u |]] [Hq E]];
          cbn beta iota in E; try discriminate E.
        destruct (gridb J d (ReducedN.Location l' a')) eqn:Hg;
          [| discriminate E].
        injection E as -> -> ->; split; [exact Hq | exact Hg].
      - intros [Hq Hg]; exists (ReducedN.Location l a, ReducedV.Occupant v).
        split; [exact Hq |]; cbn beta iota; rewrite Hg; reflexivity.
    Qed.

    Lemma reaches_embed : forall I X, Unique X -> forall o,
        Wide.Reaches (embedInstW I) (embedLayout X) o <->
        exists l p, o = (embedLoc l, embedPkgW p) /\ P.Reaches I X (l, p).
    Proof.
      intros I X Hu o; split.
      - intro H; induction H as [n l' u He Hw | wl an av n l' u Hr IH He Hw].
        + apply edge_embed_root in He; destruct He as [m [-> He]].
          pose proof (eq_trans (eq_sym Hw) (walk_embed X [] m Hu)) as H0.
          destruct (P.walk X [] m) as [[l0 u0] |] eqn:Hw0;
            [| discriminate H0].
          injection H0 as -> ->; exists l0, (m, u0); split; [reflexivity |].
          exact (P.ReachesRoot I X m l0 u0 He Hw0).
        + destruct IH as [l0 [[a0 v0] [E Hr0]]].
          unfold embedPkgW in E; cbn [fst snd] in E.
          injection E as -> -> ->.
          change (Wide.Edge (embedInstW I) (embedPkgW (a0, v0)) n) in He.
          apply edge_embed in He; destruct He as [m [-> He]].
          pose proof (eq_trans (eq_sym Hw) (walk_embed X (a0 :: l0) m Hu))
            as H0.
          destruct (P.walk X (a0 :: l0) m) as [[l1 u1] |] eqn:Hw1;
            [| discriminate H0].
          injection H0 as -> ->; exists l1, (m, u1); split; [reflexivity |].
          exact (P.ReachesStep I X l0 a0 v0 m l1 u1 Hr0 He Hw1).
      - intros [l [p [-> H]]].
        enough (Hg : forall o0, P.Reaches I X o0 ->
                   Wide.Reaches (embedInstW I) (embedLayout X)
                     (embedLoc (fst o0), embedPkgW (snd o0)))
          by exact (Hg _ H).
        clear l p H; intros o0 H.
        induction H as [n l' u He Hw | l a v n l' u Hr IH He Hw].
        + apply (Wide.ReachesRoot (embedInstW I) (embedLayout X) (embedName n)
                   (embedLoc l') (ReducedV.Occupant u)).
          * apply edge_embed_root; exists n; split; [reflexivity | exact He].
          * pose proof (walk_embed X [] n Hu) as H0; rewrite Hw in H0.
            exact H0.
        + apply (Wide.ReachesStep (embedInstW I) (embedLayout X) (embedLoc l)
                   (embedName a) (ReducedV.Occupant v) (embedName n)
                   (embedLoc l') (ReducedV.Occupant u) IH).
          * change (Wide.Edge (embedInstW I) (embedPkgW (a, v)) (embedName n)).
            apply edge_embed; exists n; split; [reflexivity | exact He].
          * pose proof (walk_embed X (a :: l) n Hu) as H0; rewrite Hw in H0.
            exact H0.
    Qed.

    Lemma reachable_embed : forall I X, Unique X ->
        Wide.reachable (embedInstW I) (embedLayout X) =
        embedLayout (P.reachable I X).
    Proof.
      intros I X Hu; apply Wide.LayoutRel.ext; intro o.
      rewrite Wide.mem_reachable, (reaches_embed I X Hu o), !mem_embedLayout.
      split.
      - intros [[l [[a v] [-> Hin]]] [l' [[a' v'] [E Hr]]]].
        unfold embedPkgW, embedName in E; cbn [fst snd] in E.
        injection E as El -> ->; apply embedLoc_inj in El; subst.
        exists l', (a', v'); split; [reflexivity |].
        apply P.mem_reachable; split; [exact Hin | exact Hr].
      - intros [l [p [-> Hin]]]; apply P.mem_reachable in Hin.
        destruct Hin as [Hin Hr]; split; exists l, p; auto.
    Qed.

    Theorem decodeW_embedW : forall I S',
        C.IsResolution (P.AsReduction.reduce I) S' ->
        decodeW (embedW (Lifting.normalForm (fst I), snd I)) S' =
        embedLayout (P.AsReduction.decode I S').
    Proof.
      intros [I d] S' HS.
      set (I0 := Lifting.normalForm I).
      change (decodeW (embedInstW I0, d) S' =
              embedLayout (P.reachable I (placementResolution S'))).
      destruct HS as [Hsub _ _ Hvu].
      change (C.PackageSet.Subset S' (reduceReal I d)) in Hsub.
      assert (Hocc : forall l a v,
                 C.PackageSet.In (ReducedN.Location l a, ReducedV.Occupant v)
                   S' ->
                 P.PackageSet.In (a, v) (P.inst_real I) /\ length l < d).
      { intros l a v H; apply Hsub, mem_reduceReal, proj2 in H.
        apply mem_versions_location in H.
        destruct H as [E | [v' [Hl [Hv E]]]]; [discriminate E |].
        injection E as ->; split; [exact Hv | exact Hl]. }
      set (X := gridOccupants (embedInstW I0) d S').
      assert (HuX : Unique X).
      { intros l a v v' H H'; apply mem_gridOccupants in H, H'.
        pose proof (Hvu _ _ _ (proj1 H) (proj1 H')) as E.
        injection E as E; exact E. }
      assert (E1 : P.reachable I (placementResolution S') =
                   P.reachable I0 (placementResolution S')).
      { apply P.LayoutRel.ext; intro o; rewrite !P.mem_reachable.
        unfold I0; rewrite reaches_normalForm; [reflexivity |].
        intros l a v H; apply mem_placementResolution in H.
        exact (proj1 (Hocc _ _ _ H)). }
      assert (E2 : P.reachable I0 (placementResolution S') =
                   P.reachable I0 X).
      { apply (reachable_agree I0 (placementResolution S') X
                 (fun l => length l <= d /\ LocationPath I0 l)).
        - split; [cbn [length]; lia | constructor].
        - intros l a v H; apply mem_gridOccupants in H.
          destruct H as [Hq Hg]; apply gridb_embed in Hg.
          destruct Hg as [_ Hk]; split; [| exact Hk].
          pose proof (proj2 (Hocc _ _ _ Hq)); cbn [length]; lia.
        - intros l n [Hl Hk] [p [peer [optional [vs He]]]] l' v Hs.
          unfold X; rewrite mem_placementResolution, mem_gridOccupants.
          split; [| intros [H _]; exact H].
          intro H; split; [exact H |]; apply gridb_embed; split.
          + pose proof (P.suffix_length _ _ Hs); lia.
          + constructor;
              [exact (locationNames_deps I0 peer optional p n vs He) |].
            exact (forall_suffix _ _ _ Hs Hk).
        - intros [l [a v]] H; apply mem_gridOccupants in H.
          apply mem_placementResolution; exact (proj1 H). }
      rewrite E1, E2, <- (reachable_embed I0 X HuX).
      unfold decodeW; cbn [fst snd]; fold X.
      apply Wide.LayoutRel.ext; intro o; rewrite Wide.LayoutRel.union_spec.
      split; [| intro H; left; exact H].
      intros [H | H]; [exact H | exfalso].
      apply SOk.mem_filterMap in H; destruct H as [q [Hq E]].
      destruct (gridb (embedInstW I0) d (fst q)) eqn:Hg; [discriminate E |].
      destruct (Wide.PackageSet.mem (fromCore q)
                  (Wide.inst_real (embedInstW I0))) eqn:Hm;
        [| discriminate E].
      apply Wide.PackageSet.mem_spec in Hm.
      change (Wide.PackageSet.In q (SOp.map embedPkgW (P.inst_real I0))) in Hm.
      apply SOp.mem_map in Hm; destruct Hm as [[a v] [Hav ->]].
      unfold embedPkgW, embedName in Hg; cbn [fst] in Hg.
      rewrite (gridb_top I0 d a v Hav) in Hg; discriminate Hg.
    Qed.

  End Codec.

  Module K := Signatures.Carrying C.AsCalculus P.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import Codec.

    Definition RoundTripHyp (I : P.AsReduction.Inst) := 0 < snd I.
    Definition ResolutionsHyp (_ : P.AsReduction.Inst)
        (_ : P.AsReduction.Resolution) := True.
    Definition normalForm (I : P.AsReduction.Inst) : P.AsReduction.Inst :=
      (Lifting.normalForm (fst I), snd I).
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :
        P.AsReduction.IsResolution (normalForm I) S <->
        P.AsReduction.IsResolution I S :=
      and_iff_compat_r (P.Depth (snd I) S)
        (Lifting.placement_lift_resolutions (fst I) S).
    Definition lift_idempotent I :
        normalForm (normalForm I) = normalForm I :=
      f_equal (fun J => (J, snd I))
        (Lifting.placement_lift_idempotent (fst I)).

    Lemma reduce_normalForm_res : forall I d S,
        C.IsResolution (reduce (Lifting.normalForm I) d) S ->
        C.IsResolution (reduce I d) S.
    Proof.
      intros I d S [Hsub Hroot Hdc Hvu]; constructor;
        cbn [reduce C.inst_real C.inst_deps C.inst_root] in *.
      - intros q Hq; exact (reduceReal_normalForm I d q (Hsub _ Hq)).
      - exact Hroot.
      - intros q Hq n vs He; apply (Hdc q Hq).
        apply mem_reduceDeps in He; apply mem_reduceDeps.
        split; [exact (Hsub _ Hq) |].
        rewrite (dependees_normalForm I d q (proj1 He)); exact (proj2 He).
      - exact Hvu.
    Qed.

    (* The embedded normal form is sound and complete for the reduction's
       output, read through encodeW and decodeW. *)
    Theorem embedW_correct : forall I,
        K.Sound (embedW (normalForm I)) (P.AsReduction.reduce I) /\
        K.Complete (embedW (normalForm I)) (P.AsReduction.reduce I).
    Proof.
      intros [I d]; unfold normalForm; set (I0 := Lifting.normalForm I); split.
      - intros L [HL Hd].
        change (Wide.IsResolution (embedInstW I0) L) in HL.
        pose proof (res_embedded I0 L HL) as EL.
        set (X := unembedLayout L) in EL; clearbody X.
        rewrite EL in HL, Hd |- *.
        apply res_embed in HL; apply depth_embed in Hd.
        rewrite encodeW_embedW by exact (P.res_subset _ _ HL).
        change (C.IsResolution (reduce I d) (coreResolution I0 d X)).
        apply reduce_normalForm_res.
        exact (placement_completeness I0 d X HL Hd).
      - intros S' HS; rewrite (decodeW_embedW (I, d) S' HS).
        destruct (placement_soundness I d S' HS) as [Hr Hd].
        split.
        + change (Wide.IsResolution (embedInstW I0)
                    (embedLayout (P.reachable I (placementResolution S')))).
          apply res_embed, Lifting.placement_lift_resolutions; exact Hr.
        + apply depth_embed; exact Hd.
    Qed.

    (* Recognition is all or nothing: a location is a path over every
       name, so one name's grid depends on all the others.  The lift
       recognises when the core instance is, on every name the reduction
       of lift_0 uses, that reduction (Recog); it then returns the
       embedding of lift_0.  Otherwise it carries everything at the top. *)
    Definition SameOn (R' : C.PackageSet.t) (n : ReducedN.t) (ws ws' : C.VSet.t)
        : Prop :=
      forall w, C.PackageSet.In (n, w) R' ->
        C.VSet.In w ws <-> C.VSet.In w ws'.

    Definition rho (x : P.Package.t * nat) : C.Package.t :=
      (ReducedN.Root (fst (fst x)), ReducedV.Occupant (snd (fst x))).

    Definition Recog (x : P.Package.t * nat) (I' : C.Inst) : Prop :=
      let K := Lifting.lift (fst x) I' in
      let R := reduce K (snd x) in
      C.inst_root I' = rho x /\
      (forall n w, InRange K (snd x) n ->
         C.PackageSet.In (n, w) (C.inst_real I') <->
         C.PackageSet.In (n, w) (C.inst_real R)) /\
      (forall q n ws, C.PackageSet.In q (C.inst_real R) ->
         C.DependencyRel.In (q, (n, ws)) (C.inst_deps I') ->
         exists ws', C.DependencyRel.In (q, (n, ws')) (C.inst_deps R) /\
           SameOn (C.inst_real R) n ws ws') /\
      (forall q n ws', C.PackageSet.In q (C.inst_real R) ->
         C.DependencyRel.In (q, (n, ws')) (C.inst_deps R) ->
         exists ws, C.DependencyRel.In (q, (n, ws)) (C.inst_deps I') /\
           SameOn (C.inst_real R) n ws ws').

    (* By compare: the eq_dec of a pair of these does not reduce. *)
    Definition nameEqb (n m : ReducedN.t) : bool :=
      match ReducedN.compare n m with Eq => true | _ => false end.
    Definition versionEqb (v w : ReducedV.t) : bool :=
      match ReducedV.compare v w with Eq => true | _ => false end.
    Definition pkgEqb (p q : C.Package.t) : bool :=
      nameEqb (fst p) (fst q) && versionEqb (snd p) (snd q).

    Definition sameOnb (R' : C.PackageSet.t) (n : ReducedN.t)
      (ws ws' : C.VSet.t)
        : bool :=
      forallb (fun q => negb (nameEqb (fst q) n) ||
          Bool.eqb (C.VSet.mem (snd q) ws) (C.VSet.mem (snd q) ws'))
        (C.PackageSet.elements R').

    Definition matchb (R' : C.PackageSet.t) (D : C.DependencyRel.t)
        (e : C.DependencyElt.t) : bool :=
      negb (C.PackageSet.mem (fst e) R') ||
      existsb (fun e' => pkgEqb (fst e) (fst e') &&
          nameEqb (fst (snd e)) (fst (snd e')) &&
          sameOnb R' (fst (snd e)) (snd (snd e)) (snd (snd e')))
        (C.DependencyRel.elements D).

    Definition recogb (x : P.Package.t * nat) (I' : C.Inst) : bool :=
      let K := Lifting.lift (fst x) I' in
      let R := reduce K (snd x) in
      let E := embedInstW K in
      pkgEqb (C.inst_root I') (rho x) &&
      forallb (fun q => negb (gridb E (snd x) (fst q)) ||
          C.PackageSet.mem q (C.inst_real R))
        (C.PackageSet.elements (C.inst_real I')) &&
      forallb (fun q => C.PackageSet.mem q (C.inst_real I'))
        (C.PackageSet.elements (C.inst_real R)) &&
      forallb (matchb (C.inst_real R) (C.inst_deps R))
        (C.DependencyRel.elements (C.inst_deps I')) &&
      forallb (matchb (C.inst_real R) (C.inst_deps I'))
        (C.DependencyRel.elements (C.inst_deps R)).

    (* Carrying everything.  The lift is rooted at the core's root r, as it
       stands, with r's edges.  Every core package not named as r is itself,
       at the top; every edge from it is a peer edge, so it is met at the
       top, where encodeW reads.  A core resolution holds r, so no other
       package under r's name: an edge into that name is met by r alone, so
       it is dropped when it accepts r's version and is otherwise one no
       layout meets, an edge to a Root name with no version. *)
    Module SOvw := SetOps ReducedV_OT ReducedV_OT C.VSet Wide.VSet.
    Definition vsW (ws : C.VSet.t) : Wide.VSet.t := SOvw.map (fun w => w) ws.

    Definition unsatW (q : Wide.Package.t) : Wide.Source.DependencyElt.t :=
      (q, (ReducedN.Root (nameOf (fst q)), Wide.VSet.empty)).

    Definition atRoot (r : C.Package.t) (n : ReducedN.t) : bool :=
      nameEqb n (fst r).

    Definition carryEdge (r : C.Package.t) (e : C.DependencyElt.t) :
        option Wide.Source.DependencyElt.t :=
      let '(q, (n, ws)) := e in
      if atRoot r n then
        if C.VSet.mem (snd r) ws then None else Some (unsatW (fromCore q))
      else Some (fromCore q, (n, vsW ws)).

    Module SOdw := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel Wide.Source.DependencyRel.
    Module SOpw := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.

    Definition carryPeers (r : C.Package.t) (D' : C.DependencyRel.t) :
        Wide.Source.DependencyRel.t :=
      SOdw.filterMap (fun e =>
          if atRoot r (fst (fst e)) then None else carryEdge r e) D'.

    Definition carryRoot (r : C.Package.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) : Wide.Source.DependencyRel.t :=
      Wide.Source.DependencyRel.union
        (SOdw.filterMap (fun e =>
            if pkgEqb (fst e) r then carryEdge r e else None) D')
        (if C.PackageSet.mem r R' then Wide.Source.DependencyRel.empty
         else Wide.Source.DependencyRel.singleton (unsatW (fromCore r))).

    (* The carry marker: (Location nil a, Bot) for every name a that the
       core mentions at the top, so that no name is recognised.  When the
       core does not have it, it gets an edge no layout meets. *)
    Module SOcn := SetOps C.Package N C.PackageSet NSet.
    Module SOdn' := SetOps C.DependencyElt N C.DependencyRel NSet.
    Module SOnw := SetOps N Wide.Package NSet Wide.PackageSet.
    Module SOnd := SetOps N Wide.Source.DependencyElt NSet
      Wide.Source.DependencyRel.

    Definition marker (a : N.t) : Wide.Package.t :=
      (ReducedN.Location [] a, ReducedV.Bot).

    Definition markNames (I' : C.Inst) : NSet.t :=
      NSet.union (SOcn.filterMap (fun q => locName (fst q)) (C.inst_real I'))
        (SOdn'.filterMap (fun e => locName (fst (snd e))) (C.inst_deps I')).

    Definition markerDeps (I' : C.Inst) : Wide.Source.DependencyRel.t :=
      SOnd.filterMap (fun a =>
          if C.PackageSet.mem (marker a) (C.inst_real I') then None
          else Some (unsatW (marker a))) (markNames I').

    Definition carryAll (d : nat) (I' : C.Inst) :
        W.Inst :=
      let r := C.inst_root I' in
      let R' := C.inst_real I' in
      let D' := C.inst_deps I' in
      (Wide.MkInst
         (Wide.PackageSet.union
            (SOpw.filterMap (fun q =>
                if atRoot r (fst q) then None else Some (fromCore q)) R')
            (SOnw.filterMap (fun a =>
                if atRoot r (fst (marker a)) then None else Some (marker a))
               (markNames I')))
         (carryRoot r R' D')
         (Wide.Source.DependencyRel.union (carryPeers r D') (markerDeps I'))
         Wide.Source.DependencyRel.empty Wide.Source.DependencyRel.empty
         (fromCore r),
       Nat.max 1 d).

    (* The root, name and version, is read off the core root by inverting
       rho. *)
    Definition unrho (q : C.Package.t) : option P.Package.t :=
      match q with
      | (ReducedN.Root a, ReducedV.Occupant v) => Some (a, v)
      | _ => None
      end.

    Definition lift (d : CarryInput) (I' : C.Inst) : W.Inst :=
      match unrho (C.inst_root I') with
      | Some r =>
          if recogb (r, d) I' then (embedInstW (Lifting.lift r I'), d)
          else carryAll d I'
      | None => carryAll d I'
      end.

    (* Proofs.  The recogniser decides Recog. *)
    Lemma nameEqb_iff : forall n m, nameEqb n m = true <-> n = m.
    Proof.
      intros n m; unfold nameEqb; rewrite <- ReducedN.compare_eq_iff.
      destruct (ReducedN.compare n m); split; congruence.
    Qed.

    Lemma versionEqb_iff : forall v w, versionEqb v w = true <-> v = w.
    Proof.
      intros v w; unfold versionEqb; rewrite <- ReducedV.compare_eq_iff.
      destruct (ReducedV.compare v w); split; congruence.
    Qed.

    Lemma pkgEqb_iff : forall p q, pkgEqb p q = true <-> p = q.
    Proof.
      intros [n v] [m w]; unfold pkgEqb; cbn [fst snd].
      rewrite andb_true_iff, nameEqb_iff, versionEqb_iff; split;
        [intros [-> ->]; reflexivity | intro E; injection E; auto].
    Qed.

    Lemma sameOnb_spec : forall R' n ws ws',
        sameOnb R' n ws ws' = true <-> SameOn R' n ws ws'.
    Proof.
      intros R' n ws ws'; unfold sameOnb; rewrite forallb_forall; split.
      - intros H w Hw.
        specialize (H (n, w) (proj2 (SOpw.elements_in _ _) Hw)).
        cbn [fst snd] in H; rewrite (proj2 (nameEqb_iff n n) eq_refl) in H.
        cbn [negb orb] in H; apply Bool.eqb_prop in H.
        rewrite <- !C.VSet.mem_spec, H; reflexivity.
      - intros H [m w] Hq; apply SOpw.elements_in in Hq; cbn [fst snd].
        destruct (nameEqb m n) eqn:E; [| reflexivity].
        apply nameEqb_iff in E; subst m; cbn [negb orb].
        specialize (H w Hq); rewrite <- !C.VSet.mem_spec in H.
        destruct (C.VSet.mem w ws), (C.VSet.mem w ws'); try reflexivity;
          exfalso; destruct H as [H1 H2];
          first [discriminate (H1 eq_refl) | discriminate (H2 eq_refl)].
    Qed.

    Lemma matchb_spec : forall R' D q n ws,
        matchb R' D (q, (n, ws)) = true <->
        (C.PackageSet.In q R' ->
         exists ws', C.DependencyRel.In (q, (n, ws')) D /\
           sameOnb R' n ws ws' = true).
    Proof.
      intros R' D q n ws; unfold matchb; cbn [fst snd].
      rewrite orb_true_iff, negb_true_iff, existsb_exists; split.
      - intros [H | [[q' [n' ws']] [He H]]] Hq.
        + apply C.PackageSet.mem_spec in Hq; congruence.
        + rewrite !andb_true_iff, pkgEqb_iff, nameEqb_iff in H.
          cbn [fst snd] in H; destruct H as [[<- <-] Hs].
          exists ws'; split; [apply SOdw.elements_in; exact He | exact Hs].
      - intro H; destruct (C.PackageSet.mem q R') eqn:Hq; [right | left; auto].
        apply C.PackageSet.mem_spec, H in Hq; destruct Hq as [ws' [He Hs]].
        exists (q, (n, ws')); split; [apply SOdw.elements_in; exact He |].
        cbn [fst snd]; rewrite Hs, (proj2 (pkgEqb_iff q q) eq_refl),
          (proj2 (nameEqb_iff n n) eq_refl); reflexivity.
    Qed.

    Lemma sameOn_sym : forall R' n ws ws',
        SameOn R' n ws ws' -> SameOn R' n ws' ws.
    Proof. intros R' n ws ws' H w Hw; symmetry; exact (H w Hw). Qed.

    Theorem recogb_spec : forall x I', recogb x I' = true <-> Recog x I'.
    Proof.
      intros [r d] I'; unfold recogb, Recog; cbv zeta; cbn [fst snd].
      set (K := Lifting.lift r I'); set (R := reduce K d).
      rewrite !andb_true_iff, !forallb_forall, pkgEqb_iff.
      split.
      - intros [[[[Hr H1] H2] H3] H4]; split; [exact Hr | split; [| split]].
        + intros n w Hn; split; intro Hw.
          * specialize (H1 _ (proj2 (SOpw.elements_in _ _) Hw)).
            apply orb_true_iff in H1; cbn [fst] in H1.
            destruct H1 as [H1 | H1]; [| apply C.PackageSet.mem_spec; exact H1].
            apply (gridb_embed K d n) in Hn; rewrite Hn in H1.
            discriminate H1.
          * apply C.PackageSet.mem_spec, H2, SOpw.elements_in; exact Hw.
        + intros q n ws Hq He.
          specialize (H3 _ (proj2 (SOdw.elements_in _ _) He)).
          destruct (proj1 (matchb_spec _ _ _ _ _) H3 Hq) as [ws' [He' Hs]].
          exists ws'; split; [exact He' | apply sameOnb_spec; exact Hs].
        + intros q n ws' Hq He'.
          specialize (H4 _ (proj2 (SOdw.elements_in _ _) He')).
          destruct (proj1 (matchb_spec _ _ _ _ _) H4 Hq) as [ws [He Hs]].
          exists ws; split; [exact He |].
          apply sameOn_sym, sameOnb_spec; exact Hs.
      - intros [Hr [Hreal [HD1 HD2]]].
        split; [split; [split; [split; [exact Hr |] |] |] |].
        + intros [n w] Hq; apply SOpw.elements_in in Hq; cbn [fst].
          destruct (gridb (embedInstW K) d n) eqn:Hg; [| reflexivity].
          apply gridb_embed in Hg; apply C.PackageSet.mem_spec.
          apply (Hreal n w Hg); exact Hq.
        + intros [n w] Hq; apply SOpw.elements_in in Hq.
          apply C.PackageSet.mem_spec, (Hreal n w); [| exact Hq].
          apply mem_reduceReal in Hq; exact (proj1 Hq).
        + intros [q [n ws]] He; apply SOdw.elements_in in He.
          apply matchb_spec; intro Hq.
          destruct (HD1 q n ws Hq He) as [ws' [He' Hs]].
          exists ws'; split; [exact He' | apply sameOnb_spec; exact Hs].
        + intros [q [n ws']] He'; apply SOdw.elements_in in He'.
          apply matchb_spec; intro Hq.
          destruct (HD2 q n ws' Hq He') as [ws [He Hs]].
          exists ws; split; [exact He |].
          apply sameOnb_spec, sameOn_sym; exact Hs.
    Qed.

    (* On the reduction's output, Recog holds. *)
    Theorem recog_reduce : forall I, RoundTripHyp I ->
        Recog (P.inst_root (fst I), snd I) (P.AsReduction.reduce I).
    Proof.
      intros [I d] Hd; unfold Recog; cbv zeta.
      change (P.inst_root (fst (I, d)), snd (I, d)) with (P.inst_root I, d).
      change (P.AsReduction.reduce (I, d)) with (reduce I d).
      cbn [fst snd]; rewrite (Lifting.placement_lift_round_trip I d Hd).
      cbn [reduce C.inst_real C.inst_deps C.inst_root].
      split; [reflexivity | split; [| split]].
      - intros n w Hn; rewrite !mem_reduceReal.
        split; intros [_ Hw]; split; try exact Hw;
          [exact Hn | exact (inRange_normalForm I d n Hn)].
      - intros q n ws Hq He; exists ws; split; [| intros w _; reflexivity].
        apply mem_reduceDeps in He; apply mem_reduceDeps.
        split; [exact Hq |].
        rewrite (dependees_normalForm I d q (proj1 He)); exact (proj2 He).
      - intros q n ws Hq He; exists ws; split; [| intros w _; reflexivity].
        apply mem_reduceDeps in He; apply mem_reduceDeps.
        pose proof (reduceReal_normalForm I d q Hq) as HqI.
        split; [exact HqI |].
        rewrite <- (dependees_normalForm I d q HqI); exact (proj2 He).
    Qed.

    Lemma unrho_rho : forall x, unrho (rho x) = Some (fst x).
    Proof. intros [[a v] d]; reflexivity. Qed.

    Lemma unrho_some : forall q r, unrho q = Some r -> q = rho (r, 0).
    Proof.
      intros [n w] r E; destruct n, w; cbn [unrho] in E;
        try discriminate E.
      injection E as <-; reflexivity.
    Qed.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (P.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros [I d] Hd.
      assert (Hu : unrho (C.inst_root (reduce I d)) = Some (P.inst_root I))
        by exact (unrho_rho (P.inst_root I, d)).
      assert (Hr : recogb (P.inst_root I, d) (reduce I d) = true)
        by exact (proj2 (recogb_spec _ _) (recog_reduce (I, d) Hd)).
      change (lift d (reduce I d) = (embedInstW (Lifting.normalForm I), d)).
      unfold lift; rewrite Hu; cbv beta iota.
      match goal with
      | |- context [recogb ?x ?y] =>
          replace (recogb x y) with true by (symmetry; exact Hr)
      end.
      change ((embedInstW (Lifting.lift (P.inst_root I) (reduce I d)), d) =
              (embedInstW (Lifting.normalForm I), d)).
      rewrite (Lifting.placement_lift_round_trip I d Hd); reflexivity.
    Qed.

    (* The recognised lift, through the embedding. *)
    Lemma decodeW_embedInst : forall I0 d S',
        C.VersionUnique S' ->
        decodeW (embedInstW I0, d) S' =
        embedLayout (P.reachable I0 (gridOccupants (embedInstW I0) d S')).
    Proof.
      intros I0 d S' Hvu.
      set (X := gridOccupants (embedInstW I0) d S').
      assert (HuX : Unique X).
      { intros l a v v' H H'; apply mem_gridOccupants in H, H'.
        pose proof (Hvu _ _ _ (proj1 H) (proj1 H')) as E.
        injection E as E; exact E. }
      rewrite <- (reachable_embed I0 X HuX).
      unfold decodeW; cbn [fst snd]; fold X.
      apply Wide.LayoutRel.ext; intro o; rewrite Wide.LayoutRel.union_spec.
      split; [| intro H; left; exact H].
      intros [H | H]; [exact H | exfalso].
      apply SOk.mem_filterMap in H; destruct H as [q [Hq E]].
      destruct (gridb (embedInstW I0) d (fst q)) eqn:Hg; [discriminate E |].
      destruct (Wide.PackageSet.mem (fromCore q)
                  (Wide.inst_real (embedInstW I0))) eqn:Hm;
        [| discriminate E].
      apply Wide.PackageSet.mem_spec in Hm.
      change (Wide.PackageSet.In q (SOp.map embedPkgW (P.inst_real I0))) in Hm.
      apply SOp.mem_map in Hm; destruct Hm as [[a v] [Hav ->]].
      unfold embedPkgW, embedName in Hg; cbn [fst] in Hg.
      rewrite (gridb_top I0 d a v Hav) in Hg; discriminate Hg.
    Qed.

    Theorem recog_sound : forall r d I', Recog (r, d) I' ->
        K.Sound (embedInstW (Lifting.lift r I'), d) I'.
    Proof.
      intros r d I' Hh L [HL Hd]; unfold Recog in Hh; cbv zeta in Hh.
      cbn [fst snd] in Hh, HL, Hd.
      destruct Hh as [Hroot [Hreal [HD1 _]]].
      set (K := Lifting.lift r I') in *.
      pose proof (res_embedded K L HL) as EL.
      set (X := unembedLayout L) in EL; clearbody X.
      rewrite EL in HL, Hd |- *.
      apply res_embed in HL; apply depth_embed in Hd.
      rewrite (encodeW_embedInst K d X (P.res_subset _ _ HL)).
      destruct (placement_completeness K d X HL Hd)
        as [Esub Eroot Edc Evu].
      cbn [reduce C.inst_real C.inst_deps C.inst_root] in Esub, Eroot, Edc.
      constructor.
      - intros [n w] Hq; apply (Hreal n w); [| exact (Esub _ Hq)].
        exact (proj1 (proj1 (mem_reduceReal K d n w) (Esub _ Hq))).
      - rewrite Hroot; exact Eroot.
      - intros q Hq n ws He.
        destruct (HD1 q n ws (Esub _ Hq) He) as [ws' [He' Hsame]].
        destruct (Edc q Hq n ws' He') as [w [Hw HwE]].
        exists w; split; [| exact HwE].
        apply (Hsame w (Esub _ HwE)); exact Hw.
      - exact Evu.
    Qed.

    Theorem recog_complete : forall r d I', Recog (r, d) I' ->
        K.Complete (embedInstW (Lifting.lift r I'), d) I'.
    Proof.
      intros r d I' Hh S HS; unfold Recog in Hh; cbv zeta in Hh.
      cbn [fst snd] in Hh.
      destruct Hh as [Hroot [Hreal [_ HD2]]].
      set (K := Lifting.lift r I') in *.
      pose proof HS as [Hsub Hrm Hdc Hvu].
      rewrite (decodeW_embedInst K d S Hvu).
      set (RR := reduceReal K d).
      set (S' := C.PackageSet.filter (fun q => C.PackageSet.mem q RR) S).
      assert (HS' : forall q, C.PackageSet.In q S' <->
                      C.PackageSet.In q S /\ C.PackageSet.In q RR).
      { intro q; unfold S'; rewrite C.PackageSet.filter_spec'.
        rewrite C.PackageSet.mem_spec; reflexivity. }
      assert (Hin : forall n w, InRange K d n -> C.PackageSet.In (n, w) S ->
                      C.PackageSet.In (n, w) S').
      { intros n w Hn Hw; apply HS'; split; [exact Hw |].
        apply (Hreal n w Hn); exact (Hsub _ Hw). }
      assert (Hres : C.IsResolution (reduce K d) S').
      { constructor; cbn [reduce C.inst_real C.inst_deps C.inst_root].
        - intros q Hq; exact (proj2 (proj1 (HS' q) Hq)).
        - apply HS'; split; [| apply root_reduceReal].
          change (rootPkg K) with (rho (r, d)).
          rewrite <- Hroot; exact Hrm.
        - intros q Hq n ws' He'; apply HS' in Hq; destruct Hq as [HqS HqR].
          destruct (HD2 q n ws' HqR He') as [ws [He Hsame]].
          destruct (Hdc q HqS n ws He) as [w [Hw HwS]].
          apply mem_reduceDeps in He'.
          pose proof (dependees_inRange K d q n ws' HqR (proj2 He')) as Hn.
          assert (HwS' := Hin n w Hn HwS).
          exists w; split; [| exact HwS'].
          apply (Hsame w (proj2 (proj1 (HS' _) HwS'))); exact Hw.
        - intros n v v' Hv Hv'; apply HS' in Hv, Hv'.
          exact (Hvu n v v' (proj1 Hv) (proj1 Hv')). }
      assert (EX : gridOccupants (embedInstW K) d S = placementResolution S').
      { apply P.LayoutRel.ext; intros [l [a v]].
        rewrite mem_gridOccupants, mem_placementResolution, HS', gridb_embed.
        split; intros [H1 H2]; split; try exact H1.
        - apply (Hreal _ _ H2), (Hsub _ H1).
        - apply mem_reduceReal in H2; exact (proj1 H2). }
      rewrite EX.
      destruct (placement_soundness K d S' Hres) as [Hr Hdp].
      split; [apply res_embed; exact Hr | apply depth_embed; exact Hdp].
    Qed.
    (* The carried lift.  Nothing is recognised, so the grid is empty,
       and a layout's top level is a set of core packages. *)
    Lemma atRoot_true : forall r n, atRoot r n = true <-> n = fst r.
    Proof. intros r n; apply nameEqb_iff. Qed.

    Lemma atRoot_self : forall r, atRoot r (fst r) = true.
    Proof. intro r; apply atRoot_true; reflexivity. Qed.

    Lemma locName_some : forall n a,
        locName n = Some a -> n = ReducedN.Location [] a.
    Proof.
      intros [n0 | r | [| b l] a' | l a'] a E; cbn [locName] in E;
        try discriminate E.
      injection E as ->; reflexivity.
    Qed.

    Lemma mem_vsW : forall ws w, Wide.VSet.In w (vsW ws) <-> C.VSet.In w ws.
    Proof.
      intros ws w; unfold vsW; rewrite SOvw.mem_map; split;
        [intros [w' [H ->]]; exact H | intro H; exists w; split; auto].
    Qed.

    Lemma mem_carryPeers : forall r D' q h,
        Wide.Source.DependencyRel.In (q, h) (carryPeers r D') <->
        exists n ws, C.DependencyRel.In (q, (n, ws)) D' /\
          atRoot r (fst q) = false /\
          ((atRoot r n = true /\ C.VSet.mem (snd r) ws = false /\
            h = (ReducedN.Root (nameOf (fst q)), Wide.VSet.empty)) \/
           (atRoot r n = false /\ h = (n, vsW ws))).
    Proof.
      intros r D' q h; unfold carryPeers; rewrite SOdw.mem_filterMap; split.
      - intros [[q' [n ws]] [He E]]; cbn [fst] in E.
        destruct (atRoot r (fst q')) eqn:Hq; [discriminate E |].
        unfold carryEdge, unsatW, fromCore in E.
        destruct (atRoot r n) eqn:Hn;
          [destruct (C.VSet.mem (snd r) ws) eqn:Hm; [discriminate E |] |];
          injection E as <- <-; exists n, ws;
          (split; [exact He | split; [exact Hq |]]).
        + left; split; [exact Hn | split; [exact Hm | reflexivity]].
        + right; split; [exact Hn | reflexivity].
      - intros [n [ws [He [Hq Hc]]]]; exists (q, (n, ws)).
        split; [exact He |]; cbn [fst]; rewrite Hq.
        unfold carryEdge, unsatW, fromCore.
        destruct Hc as [[Hn [Hm ->]] | [Hn ->]]; rewrite Hn;
          [rewrite Hm |]; reflexivity.
    Qed.

    Lemma mem_carryRoot : forall r R' D' q h,
        Wide.Source.DependencyRel.In (q, h) (carryRoot r R' D') ->
        q = r /\
        ((exists n ws, C.DependencyRel.In (r, (n, ws)) D' /\
            ((atRoot r n = true /\ C.VSet.mem (snd r) ws = false /\
              h = (ReducedN.Root (nameOf (fst r)), Wide.VSet.empty)) \/
             (atRoot r n = false /\ h = (n, vsW ws)))) \/
         (C.PackageSet.mem r R' = false /\
          h = (ReducedN.Root (nameOf (fst r)), Wide.VSet.empty))).
    Proof.
      intros r R' D' q h H; unfold carryRoot in H.
      apply Wide.Source.DependencyRel.union_spec in H; destruct H as [H | H].
      - apply SOdw.mem_filterMap in H; destruct H as [[q' [n ws]] [He E]].
        cbn [fst] in E; destruct (pkgEqb q' r) eqn:Hq; [| discriminate E].
        apply pkgEqb_iff in Hq; subst q'.
        unfold carryEdge, unsatW, fromCore in E.
        destruct (atRoot r n) eqn:Hn;
          [destruct (C.VSet.mem (snd r) ws) eqn:Hm; [discriminate E |] |];
          injection E as <- <-; (split; [reflexivity | left]);
          exists n, ws; (split; [exact He |]).
        + left; split; [exact Hn | split; [exact Hm | reflexivity]].
        + right; split; [exact Hn | reflexivity].
      - destruct (C.PackageSet.mem r R') eqn:Hm;
          [destruct (Wide.Source.DependencyRel.empty_spec H) |].
        apply Wide.Source.DependencyRel.singleton_spec in H.
        unfold unsatW, fromCore in H; injection H as -> ->.
        split; [reflexivity | right; split; reflexivity].
    Qed.

    Lemma carryRoot_edge : forall r R' D' n ws,
        C.DependencyRel.In (r, (n, ws)) D' -> atRoot r n = false ->
        Wide.Source.DependencyRel.In (r, (n, vsW ws)) (carryRoot r R' D').
    Proof.
      intros r R' D' n ws He Hn; unfold carryRoot.
      apply Wide.Source.DependencyRel.union_spec; left.
      apply SOdw.mem_filterMap; exists (r, (n, ws)); split; [exact He |].
      cbn [fst]; rewrite (proj2 (pkgEqb_iff r r) eq_refl).
      unfold carryEdge; rewrite Hn; reflexivity.
    Qed.

    Lemma carryRoot_unsat : forall r R' D' n ws,
        C.DependencyRel.In (r, (n, ws)) D' -> atRoot r n = true ->
        C.VSet.mem (snd r) ws = false ->
        Wide.Source.DependencyRel.In (unsatW r) (carryRoot r R' D').
    Proof.
      intros r R' D' n ws He Hn Hm; unfold carryRoot.
      apply Wide.Source.DependencyRel.union_spec; left.
      apply SOdw.mem_filterMap; exists (r, (n, ws)); split; [exact He |].
      cbn [fst]; rewrite (proj2 (pkgEqb_iff r r) eq_refl).
      unfold carryEdge; rewrite Hn, Hm; reflexivity.
    Qed.

    Lemma carryRoot_guard : forall r R' D',
        C.PackageSet.mem r R' = false ->
        Wide.Source.DependencyRel.In (unsatW r) (carryRoot r R' D').
    Proof.
      intros r R' D' Hm; unfold carryRoot.
      apply Wide.Source.DependencyRel.union_spec; right; rewrite Hm.
      apply Wide.Source.DependencyRel.singleton_spec; reflexivity.
    Qed.

    Lemma mem_markerDeps : forall I' e,
        Wide.Source.DependencyRel.In e (markerDeps I') <->
        exists a, NSet.In a (markNames I') /\
          C.PackageSet.mem (marker a) (C.inst_real I') = false /\
          e = unsatW (marker a).
    Proof.
      intros I' e; unfold markerDeps; rewrite SOnd.mem_filterMap; split.
      - intros [a [Ha E]].
        destruct (C.PackageSet.mem (marker a) (C.inst_real I')) eqn:Hm;
          [discriminate E |].
        injection E as <-; exists a; auto.
      - intros [a [Ha [Hm ->]]]; exists a; split; [exact Ha |].
        rewrite Hm; reflexivity.
    Qed.

    Lemma rel_carry : forall x I' peer optional,
        Wide.rel (fst (carryAll x I')) peer optional =
        if optional then Wide.Source.DependencyRel.empty
        else if peer then
          Wide.Source.DependencyRel.union
            (carryPeers (C.inst_root I') (C.inst_deps I')) (markerDeps I')
        else carryRoot (C.inst_root I') (C.inst_real I') (C.inst_deps I').
    Proof. intros x I' [|] [|]; reflexivity. Qed.

    Lemma mem_carryReal : forall x I' q,
        Wide.PackageSet.In q (Wide.inst_real (fst (carryAll x I'))) <->
        (C.PackageSet.In q (C.inst_real I') \/
         exists a, NSet.In a (markNames I') /\ q = marker a) /\
        atRoot (C.inst_root I') (fst q) = false.
    Proof.
      intros x I' q.
      unfold carryAll; cbv zeta; cbn [fst Wide.inst_real].
      rewrite Wide.PackageSet.union_spec, SOpw.mem_filterMap,
        SOnw.mem_filterMap.
      split.
      - intros [[q' [Hq E]] | [a [Ha E]]].
        + destruct (atRoot (C.inst_root I') (fst q')) eqn:Hn;
            [discriminate E |].
          injection E as <-; split; [left; exact Hq | exact Hn].
        + destruct (atRoot (C.inst_root I') (fst (marker a))) eqn:Hn;
            [discriminate E |].
          injection E as <-; split; [right; exists a; auto | exact Hn].
      - intros [[Hq | [a [Ha ->]]] Hn].
        + left; exists q; split; [exact Hq | rewrite Hn; reflexivity].
        + right; exists a; split; [exact Ha | rewrite Hn; reflexivity].
    Qed.

    Lemma marker_carried : forall x I' a, NSet.In a (markNames I') ->
        atRoot (C.inst_root I') (ReducedN.Location [] a) = false ->
        carriedb (fst (carryAll x I')) a = true.
    Proof.
      intros x I' a Ha Hn; unfold carriedb; apply Wide.PackageSet.exists_spec'.
      exists (marker a); split;
        [apply mem_carryReal; split; [right; exists a; auto | exact Hn] |].
      unfold markb, marker; apply NEqb.eqb_refl.
    Qed.

    Lemma markNames_real : forall I' q a, C.PackageSet.In q (C.inst_real I') ->
        locName (fst q) = Some a -> NSet.In a (markNames I').
    Proof.
      intros I' q a Hq E; unfold markNames; apply NSet.union_spec; left.
      apply SOcn.mem_filterMap; exists q; auto.
    Qed.

    Lemma markNames_dep : forall I' q n ws a,
        C.DependencyRel.In (q, (n, ws)) (C.inst_deps I') ->
        locName n = Some a -> NSet.In a (markNames I').
    Proof.
      intros I' q n ws a He E; unfold markNames; apply NSet.union_spec; right.
      apply SOdn'.mem_filterMap; exists (q, (n, ws)); auto.
    Qed.

    Lemma namesW_carry : forall x I' a,
        ~ NSet.In a (namesW (fst (carryAll x I'))).
    Proof.
      intros x I' a H; unfold namesW in H.
      rewrite NSet.filter_spec' in H; destruct H as [H Hc].
      apply negb_true_iff in Hc.
      enough (Ha : NSet.In a (markNames I') /\
                   atRoot (C.inst_root I') (ReducedN.Location [] a) = false)
        by (rewrite (marker_carried x I' a (proj1 Ha) (proj2 Ha)) in Hc;
            discriminate Hc).
      rewrite NSet.union_spec, SOwn.mem_filterMap, SOwd.mem_filterMap in H.
      destruct H as [[q [Hq E]] | [[q [n ws]] [He E]]].
      - apply mem_carryReal in Hq; destruct Hq as [Hq Hn].
        pose proof (locName_some _ _ E) as En; rewrite En in Hn.
        split; [| exact Hn].
        destruct Hq as [Hq | [b [Hb ->]]];
          [exact (markNames_real I' q a Hq E) |].
        cbn in E; injection E as <-; exact Hb.
      - cbn [fst snd] in E; pose proof (locName_some _ _ E) as En.
        apply Wide.mem_allRel in He.
        destruct He as [peer [optional He]]; rewrite rel_carry in He.
        destruct peer, optional; cbn beta iota in He;
          try (destruct (Wide.Source.DependencyRel.empty_spec He)).
        + apply Wide.Source.DependencyRel.union_spec in He.
          destruct He as [He | He].
          * apply mem_carryPeers in He.
            destruct He as [n0 [ws0 [He [_ [[_ [_ E']] | [Hn E']]]]]];
              injection E' as -> _; [discriminate En |].
            rewrite En in Hn; split; [| exact Hn].
            exact (markNames_dep I' q n0 ws0 a He E).
          * apply mem_markerDeps in He; destruct He as [b [_ [_ E']]].
            unfold unsatW in E'; injection E' as _ -> _; discriminate En.
        + apply mem_carryRoot in He.
          destruct He as [-> [[n0 [ws0 [He [[_ [_ E']] | [Hn E']]]]] |
                              [_ E']]];
            injection E' as -> _; try discriminate En.
          rewrite En in Hn; split; [| exact Hn].
          exact (markNames_dep I' _ n0 ws0 a He E).
    Qed.

    Lemma gridb_carry_named : forall x I' d n, isRoot n = false ->
        gridb (fst (carryAll x I')) d n = false.
    Proof.
      intros x I' d [n0 | b | l a | l a] Hn;
        [reflexivity | discriminate Hn | |];
        cbn [gridb forallb];
        destruct (NSet.mem a (namesW (fst (carryAll x I')))) eqn:Hm;
        first [apply andb_false_iff; right; reflexivity
              | apply NSet.mem_spec, namesW_carry in Hm; destruct Hm].
    Qed.

    (* No carried package is under the root's name, so none is in the
       grid. *)
    Lemma gridb_carry_real : forall x I' d q,
        Wide.PackageSet.In q (Wide.inst_real (fst (carryAll x I'))) ->
        gridb (fst (carryAll x I')) d (fst q) = false.
    Proof.
      intros x I' d q Hq; apply mem_carryReal, proj2 in Hq.
      destruct (isRoot (fst q)) eqn:Hn;
        [| exact (gridb_carry_named _ _ _ _ Hn)].
      destruct q as [[n0 | b | l a | l a] w]; try discriminate Hn.
      cbn [fst] in Hq |- *.
      destruct (gridb (fst (carryAll x I')) d (ReducedN.Root b)) eqn:Hg;
        [exfalso | reflexivity].
      assert (Hr : fst (C.inst_root I') = ReducedN.Root b).
      { revert Hg; cbn [gridb].
        change (fst (Wide.inst_root (fst (carryAll x I'))))
          with (fst (C.inst_root I')).
        destruct (fst (C.inst_root I')) as [n0 | c | l a | l a]; intro Hg;
          try discriminate Hg.
        apply NEqb.eqb_true_iff in Hg; subst; reflexivity. }
      unfold atRoot in Hq; rewrite Hr, (proj2 (nameEqb_iff _ _) eq_refl) in Hq.
      discriminate Hq.
    Qed.

    Lemma gridNames_carry : forall x I' d,
        gridNames (fst (carryAll x I')) d = [].
    Proof.
      intros x I' d.
      assert (E : namesW (fst (carryAll x I')) = NSet.empty).
      { apply NSet.ext; intro a; split; intro H;
          [destruct (namesW_carry x I' a H) | destruct (NSet.empty_spec H)]. }
      unfold gridNames; rewrite E.
      change (NSet.elements NSet.empty) with (@nil N.t).
      induction (within [] d) as [| l ls IH]; [reflexivity |].
      cbn [List.flat_map List.app]; exact IH.
    Qed.

    (* encodeW reads the carried root as itself, and every package at the
       top as itself. *)
    Lemma mem_encode_carry : forall x I' L q,
        (forall l p, Wide.LayoutRel.In (l, p) L ->
           Wide.PackageSet.In p (Wide.inst_real (fst (carryAll x I')))) ->
        C.PackageSet.In q (encodeW (carryAll x I') L) <->
        q = C.inst_root I' \/ Wide.LayoutRel.In ([], q) L.
    Proof.
      intros x I' L q HL; unfold encodeW.
      rewrite C.PackageSet.add_spec, C.PackageSet.union_spec,
        C.PackageSet.mem_ofList, gridNames_carry, SOc.mem_filterMap.
      cbn [List.map List.In]; split.
      - intros [-> | [[] | [[wl q'] [Hin E]]]]; [left; reflexivity |].
        right; destruct wl as [| b wl]; [| discriminate E].
        cbn beta iota in E.
        rewrite (gridb_carry_real x I' _ q' (HL _ _ Hin)) in E.
        injection E as <-; exact Hin.
      - intros [-> | Hin]; [left; reflexivity |].
        right; right; exists ([], q); split; [exact Hin |].
        cbn beta iota; rewrite (gridb_carry_real x I' _ q (HL _ _ Hin)).
        reflexivity.
    Qed.

    Lemma mem_decode_carry : forall x I' S o,
        Wide.LayoutRel.In o (decodeW (carryAll x I') S) <->
        exists q, o = ([], q) /\ C.PackageSet.In q S /\
          Wide.PackageSet.In q (Wide.inst_real (fst (carryAll x I'))).
    Proof.
      intros x I' S o; unfold decodeW.
      rewrite Wide.LayoutRel.union_spec, Wide.mem_reachable, SOk.mem_filterMap.
      split.
      - intros [[H _] | [q [Hq E]]].
        + apply mem_embedLayout in H; destruct H as [l [[a v] [_ H]]].
          apply mem_gridOccupants in H; destruct H as [_ H].
          rewrite gridb_carry_named in H by reflexivity; discriminate H.
        + cbv beta in E.
          destruct (gridb (fst (carryAll x I')) (snd (carryAll x I'))
                      (fst q)); [discriminate E |].
          destruct (Wide.PackageSet.mem (fromCore q) _) eqn:Hm;
            [| discriminate E].
          injection E as <-; exists q; split; [reflexivity |].
          split; [exact Hq |]; apply Wide.PackageSet.mem_spec; exact Hm.
      - intros [q [-> [Hq Hr]]]; right; exists q; split; [exact Hq |].
        rewrite (gridb_carry_real x I' _ q Hr).
        apply Wide.PackageSet.mem_spec in Hr; change (fromCore q) with q.
        rewrite Hr; reflexivity.
    Qed.

    Lemma holds_unsat : forall J L l q peer,
        Wide.Source.DependencyRel.In (unsatW q) (Wide.rel J peer false) ->
        ~ Wide.Holds J L l q.
    Proof.
      intros J L l q peer He H.
      destruct (H _ _ _ _ He) as [[l' [u [_ [_ Hu]]]] | [E _]];
        [destruct (Wide.VSet.empty_spec Hu) | discriminate E].
    Qed.

    Lemma suffix_nil_inv : forall l, Wide.Suffix l [] -> l = [].
    Proof.
      intros l H; inversion H; reflexivity.
    Qed.

    Lemma walk_top : forall (D : Wide.LayoutRel.t) n w l,
        (forall l' p, Wide.LayoutRel.In (l', p) D -> l' = []) ->
        (forall v, Wide.LayoutRel.In ([], (n, v)) D -> v = w) ->
        Wide.LayoutRel.In ([], (n, w)) D ->
        Wide.walk D l n = Some ([], w).
    Proof.
      intros D n w l Htop Hu Hin; induction l as [| b l IH]; cbn [Wide.walk].
      - destruct (Wide.VSet.choose (Wide.occupants D [] n)) as [v |] eqn:Hc.
        + apply Wide.VSet.choose_spec1, Wide.mem_occupants, Hu in Hc.
          subst; reflexivity.
        + apply Wide.VSet.choose_spec2 in Hc; exfalso.
          apply (Hc w), Wide.mem_occupants; exact Hin.
      - destruct (Wide.VSet.choose (Wide.occupants D (b :: l) n))
          as [v |] eqn:Hc; [| exact IH].
        apply Wide.VSet.choose_spec1, Wide.mem_occupants, Htop in Hc.
        discriminate Hc.
    Qed.

    (* Meets at the top: a walk whose result must lie at the top. *)
    Lemma meets_top : forall L l n ws,
        Wide.Meets L l [] n (vsW ws) false ->
        exists u, Wide.LayoutRel.In ([], (n, u)) L /\ C.VSet.In u ws.
    Proof.
      intros L l n ws [[l' [u [Hw [Hs Hu]]]] | [E _]]; [| discriminate E].
      apply suffix_nil_inv in Hs; subst l'.
      apply Wide.walk_found in Hw; exists u; split; [exact (proj1 Hw) |].
      apply mem_vsW; exact Hu.
    Qed.

    Theorem carry_sound : forall x I', K.Sound (carryAll x I') I'.
    Proof.
      intros x I' L [HL _].
      destruct HL as [Hsub Hu Htree Hrt Hdep].
      assert (Hrn : forall l q, Wide.LayoutRel.In (l, q) L ->
                 atRoot (C.inst_root I') (fst q) = false)
        by (intros l q Hq; exact (proj2 (proj1 (mem_carryReal _ _ _)
                                           (Hsub _ _ Hq)))).
      assert (Hocc : forall q, Wide.LayoutRel.In ([], q) L ->
                 C.PackageSet.In q (C.inst_real I')).
      { intros q Hq; pose proof (Hsub _ _ Hq) as Hr.
        apply mem_carryReal in Hr.
        destruct Hr as [[Hr | [a [Ha ->]]] _]; [exact Hr |].
        destruct (C.PackageSet.mem (marker a) (C.inst_real I')) eqn:Hm;
          [apply C.PackageSet.mem_spec; exact Hm |].
        exfalso; refine (holds_unsat _ L _ (marker a) true _ (Hdep _ _ _ Hq)).
        rewrite rel_carry; apply Wide.Source.DependencyRel.union_spec; right.
        apply mem_markerDeps; exists a; auto. }
      assert (Hrho : C.PackageSet.In (C.inst_root I') (C.inst_real I')).
      { destruct (C.PackageSet.mem (C.inst_root I') (C.inst_real I')) eqn:Hm;
          [apply C.PackageSet.mem_spec; exact Hm |].
        exfalso; refine (holds_unsat _ L [] (C.inst_root I') false _ Hrt).
        rewrite rel_carry; apply carryRoot_guard; exact Hm. }
      constructor.
      - intros q Hq; apply (mem_encode_carry x I' L q Hsub) in Hq.
        destruct Hq as [-> | Hq]; [exact Hrho | exact (Hocc q Hq)].
      - apply (mem_encode_carry x I' L _ Hsub); left; reflexivity.
      - intros q Hq n ws He; apply (mem_encode_carry x I' L q Hsub) in Hq.
        destruct (atRoot (C.inst_root I') n) eqn:Hn.
        + destruct (C.VSet.mem (snd (C.inst_root I')) ws) eqn:Hm.
          * exists (snd (C.inst_root I')).
            split; [apply C.VSet.mem_spec; exact Hm |].
            apply (mem_encode_carry x I' L _ Hsub); left.
            apply atRoot_true in Hn; rewrite Hn.
            symmetry; apply surjective_pairing.
          * exfalso; destruct Hq as [-> | Hq].
            -- refine (holds_unsat _ L [] (C.inst_root I') false _ Hrt).
               rewrite rel_carry.
               exact (carryRoot_unsat _ _ _ n ws He Hn Hm).
            -- destruct q as [qa qv].
               refine (holds_unsat _ L _ (qa, qv) true _ (Hdep _ _ _ Hq)).
               rewrite rel_carry; apply Wide.Source.DependencyRel.union_spec.
               left; apply mem_carryPeers; exists n, ws.
               split; [exact He | split; [exact (Hrn _ _ Hq) |]].
               left; split; [exact Hn | split; [exact Hm | reflexivity]].
        + assert (Hm : exists u, Wide.LayoutRel.In ([], (n, u)) L /\
                         C.VSet.In u ws).
          { destruct Hq as [-> | Hq].
            - apply (meets_top L [] n ws).
              refine (Hrt false false n (vsW ws) _).
              rewrite rel_carry; exact (carryRoot_edge _ _ _ n ws He Hn).
            - destruct q as [qa qv]; apply (meets_top L [qa] n ws).
              refine (Hdep _ _ _ Hq true false n (vsW ws) _).
              rewrite rel_carry; apply Wide.Source.DependencyRel.union_spec.
              left; apply mem_carryPeers; exists n, ws.
              split; [exact He | split; [exact (Hrn _ _ Hq) | right; auto]]. }
          destruct Hm as [u [Hin Hu']]; exists u; split; [exact Hu' |].
          apply (mem_encode_carry x I' L _ Hsub); right; exact Hin.
      - intros n v v' Hv Hv'.
        apply (mem_encode_carry x I' L _ Hsub) in Hv, Hv'.
        destruct Hv as [E | Hv], Hv' as [E' | Hv'].
        + rewrite <- E' in E; injection E as E; exact E.
        + pose proof (Hrn _ _ Hv') as Hn; rewrite <- E in Hn.
          unfold atRoot in Hn; cbn [fst] in Hn.
          rewrite (proj2 (nameEqb_iff n n) eq_refl) in Hn; discriminate Hn.
        + pose proof (Hrn _ _ Hv) as Hn; rewrite <- E' in Hn.
          unfold atRoot in Hn; cbn [fst] in Hn.
          rewrite (proj2 (nameEqb_iff n n) eq_refl) in Hn; discriminate Hn.
        + exact (Hu _ _ _ _ Hv Hv').
    Qed.

    Theorem carry_complete : forall x I', K.Complete (carryAll x I') I'.
    Proof.
      intros x I' S HS; pose proof HS as [Hsub Hrm Hdc Hvu].
      set (D := decodeW (carryAll x I') S).
      assert (HD : forall o, Wide.LayoutRel.In o D <->
                 exists q, o = ([], q) /\ C.PackageSet.In q S /\
                   atRoot (C.inst_root I') (fst q) = false).
      { intro o; unfold D; rewrite mem_decode_carry; split.
        - intros [q [-> [Hq Hr]]]; exists q.
          split; [reflexivity | split; [exact Hq |]].
          exact (proj2 (proj1 (mem_carryReal _ _ _) Hr)).
        - intros [q [-> [Hq Hn]]]; exists q; split; [reflexivity |].
          split; [exact Hq |].
          apply mem_carryReal; split; [left; exact (Hsub _ Hq) | exact Hn]. }
      assert (HR : forall w, C.PackageSet.In (fst (C.inst_root I'), w) S ->
                 w = snd (C.inst_root I')).
      { intros w Hw; apply (Hvu _ _ _ Hw).
        rewrite <- surjective_pairing; exact Hrm. }
      assert (Hwalk : forall n w l, atRoot (C.inst_root I') n = false ->
                 C.PackageSet.In (n, w) S -> Wide.walk D l n = Some ([], w)).
      { intros n w l Hn Hw; apply walk_top.
        - intros l' p Hp; apply HD in Hp; destruct Hp as [q [E _]].
          injection E as -> _; reflexivity.
        - intros v Hv; apply HD in Hv; destruct Hv as [q [E [Hq _]]].
          injection E as <-; exact (Hvu _ _ _ Hq Hw).
        - apply HD; exists (n, w); auto. }
      assert (Hmeet : forall l q n ws, C.PackageSet.In q S ->
                 C.DependencyRel.In (q, (n, ws)) (C.inst_deps I') ->
                 atRoot (C.inst_root I') n = false ->
                 Wide.Meets D l [] n (vsW ws) false).
      { intros l q n ws Hq He Hn.
        destruct (Hdc q Hq n ws He) as [w [Hw HwS]].
        left; exists [], w; split; [exact (Hwalk n w l Hn HwS) |].
        split; [apply Wide.SuffixRefl | apply mem_vsW; exact Hw]. }
      assert (Hroot_edge : forall q n ws, C.PackageSet.In q S ->
                 C.DependencyRel.In (q, (n, ws)) (C.inst_deps I') ->
                 atRoot (C.inst_root I') n = true ->
                 C.VSet.mem (snd (C.inst_root I')) ws = true).
      { intros q n ws Hq He Hn; apply atRoot_true in Hn; subst n.
        destruct (Hdc q Hq _ ws He) as [w [Hw HwS]].
        rewrite <- (HR w HwS); apply C.VSet.mem_spec; exact Hw. }
      assert (HrR : C.PackageSet.mem (C.inst_root I') (C.inst_real I') = true)
        by (apply C.PackageSet.mem_spec, Hsub; exact Hrm).
      split; [constructor |].
      - intros l q H; apply HD in H; destruct H as [q' [E [Hq Hn]]].
        injection E as -> <-; apply mem_carryReal.
        split; [left; exact (Hsub _ Hq) | exact Hn].
      - intros l a v v' H H'; apply HD in H, H'.
        destruct H as [q [E [Hq _]]], H' as [q' [E' [Hq' _]]].
        injection E as -> <-; injection E' as <-.
        exact (Hvu _ _ _ Hq Hq').
      - intros b l p H; apply HD in H; destruct H as [q [E _]].
        discriminate E.
      - intros peer optional n ws He; rewrite rel_carry in He.
        destruct peer, optional; cbn beta iota in He;
          try (destruct (Wide.Source.DependencyRel.empty_spec He)).
        + apply Wide.Source.DependencyRel.union_spec in He.
          destruct He as [He | He].
          * apply mem_carryPeers in He; destruct He as [_ [_ [_ [Hn _]]]].
            change (fst (Wide.inst_root (fst (carryAll x I'))))
              with (fst (C.inst_root I')) in Hn.
            rewrite atRoot_self in Hn; discriminate Hn.
          * apply mem_markerDeps in He; destruct He as [a [_ [Hm E]]].
            unfold unsatW in E; injection E as E _ _.
            change (C.inst_root I' = marker a) in E.
            rewrite <- E in Hm; congruence.
        + apply mem_carryRoot in He.
          destruct He as [_ [[n0 [ws0 [He [[Hn [Hm E]] | [Hn E]]]]] |
                             [Hm _]]].
          * rewrite (Hroot_edge _ _ ws0 Hrm He Hn) in Hm; discriminate Hm.
          * injection E as -> ->.
            exact (Hmeet [] (C.inst_root I') n0 ws0 Hrm He Hn).
          * congruence.
      - intros l a v H; apply HD in H; destruct H as [q [E [Hq Hn]]].
        injection E as -> <-.
        intros peer optional n ws He; rewrite rel_carry in He.
        destruct peer, optional; cbn beta iota in He;
          try (destruct (Wide.Source.DependencyRel.empty_spec He)).
        + apply Wide.Source.DependencyRel.union_spec in He.
          destruct He as [He | He].
          * apply mem_carryPeers in He.
            destruct He as [n0 [ws0 [He [_ [[Hn0 [Hm E]] | [Hn0 E]]]]]].
            -- rewrite (Hroot_edge _ _ ws0 Hq He Hn0) in Hm; discriminate Hm.
            -- injection E as -> ->; exact (Hmeet _ _ n0 ws0 Hq He Hn0).
          * apply mem_markerDeps in He; destruct He as [b [_ [Hm E]]].
            unfold unsatW, marker in E; injection E as Ea Ev _ _.
            subst a v; apply Hsub, C.PackageSet.mem_spec in Hq.
            assert (H' : C.PackageSet.mem (marker b) (C.inst_real I') = true)
              by exact Hq.
            congruence.
        + apply mem_carryRoot in He; destruct He as [E _].
          rewrite E, atRoot_self in Hn; discriminate Hn.
      - intros l p H; apply HD in H; destruct H as [q [E _]].
        injection E as -> _; change (0 < Nat.max 1 x); lia.
    Qed.

    (* The lift by membership.  Recognised, it is lift_0 of the core
       instance, read in W by embedInstW; carried, it is carryAll. *)
    Lemma mem_liftReal_any : forall R' a v,
        P.PackageSet.In (a, v) (Lifting.liftReal R') <->
        C.PackageSet.In (ReducedN.Location [] a, ReducedV.Occupant v) R'.
    Proof.
      intros R' a v; unfold Lifting.liftReal.
      rewrite Lifting.SOtp.mem_filterMap.
      split.
      - intros [[[n0 | b | [| c l] a' | l a'] [v' | l' u |]] [Hq E]];
          try discriminate E.
        injection E as -> ->; exact Hq.
      - intro H; exists (ReducedN.Location [] a, ReducedV.Occupant v).
        split; [exact H | reflexivity].
    Qed.

    Lemma mem_liftRel_any : forall x R' D' peer optional p n vs,
        P.Source.DependencyRel.In (p, (n, vs))
          (Lifting.liftRel x R' D' peer optional) <->
        exists q l ws, C.DependencyRel.In (q, (ReducedN.Walk l n, ws)) D' /\
          (q = (ReducedN.Location [] (fst p), ReducedV.Occupant (snd p)) \/
           (fst p = x /\
            (exists b, q = (ReducedN.Root b, ReducedV.Occupant (snd p)))
            /\ ~ P.PackageSet.In p (Lifting.liftReal R'))) /\
          Lifting.decodePeer l ws = peer /\
          C.VSet.mem ReducedV.Bot ws = optional /\
          vs = Lifting.decodeFound ws.
    Proof.
      intros x R' D' peer optional p n vs; unfold Lifting.liftRel.
      rewrite Lifting.SOtdd.mem_filterMap; split.
      - intros [[[qn qv] [hn ws]] [Hd E]].
        destruct qn as [n0 | b | [| c l0] a | l0 a], qv as [v | l1 u |],
          hn as [n1 | b' | l2 a' | l2 n']; cbn [Lifting.tryInvAtom] in E;
          try discriminate E.
        + destruct (P.PackageSet.mem (x, v) (Lifting.liftReal R')) eqn:Hm;
            [discriminate E |].
          apply Lifting.decodeAtom_some in E; destruct E as [E1 [E2 E3]].
          injection E3 as -> -> ->.
          exists (ReducedN.Root b, ReducedV.Occupant v), l2, ws.
          split; [exact Hd |].
          split; [right; split; [reflexivity | split; [exists b; reflexivity |]]
                 | auto].
          intro H; apply P.PackageSet.mem_spec in H; congruence.
        + apply Lifting.decodeAtom_some in E; destruct E as [E1 [E2 E3]].
          injection E3 as -> -> ->.
          exists (ReducedN.Location [] a, ReducedV.Occupant v), l2, ws.
          split; [exact Hd | split; [left; reflexivity | auto]].
      - intros [q [l [ws [Hd [Hq [E1 [E2 ->]]]]]]].
        exists (q, (ReducedN.Walk l n, ws)); split; [exact Hd |].
        destruct p as [a v]; cbn [fst snd] in Hq.
        destruct Hq as [-> | [Ex [[b ->] Hn]]].
        + cbn [Lifting.tryInvAtom]; apply Lifting.decodeAtom_some; auto.
        + subst a; cbn [Lifting.tryInvAtom].
          destruct (P.PackageSet.mem (x, v) (Lifting.liftReal R')) eqn:Hm.
          * apply P.PackageSet.mem_spec in Hm; contradiction.
          * apply Lifting.decodeAtom_some; auto.
    Qed.

    Lemma mem_carryRoot_iff : forall r R' D' q h,
        Wide.Source.DependencyRel.In (q, h) (carryRoot r R' D') <->
        q = r /\
        ((exists n ws, C.DependencyRel.In (r, (n, ws)) D' /\
            ((atRoot r n = true /\ C.VSet.mem (snd r) ws = false /\
              h = (ReducedN.Root (nameOf (fst r)), Wide.VSet.empty)) \/
             (atRoot r n = false /\ h = (n, vsW ws)))) \/
         (C.PackageSet.mem r R' = false /\
          h = (ReducedN.Root (nameOf (fst r)), Wide.VSet.empty))).
    Proof.
      intros r R' D' q h; split; [apply mem_carryRoot |].
      intros [-> [[n [ws [Hd [[Hn [Hm ->]] | [Hn ->]]]]] | [Hm ->]]].
      - exact (carryRoot_unsat r R' D' n ws Hd Hn Hm).
      - exact (carryRoot_edge r R' D' n ws Hd Hn).
      - exact (carryRoot_guard r R' D' Hm).
    Qed.

    Lemma mem_markNames : forall I' a,
        NSet.In a (markNames I') <->
        (exists w, C.PackageSet.In (ReducedN.Location [] a, w)
         (C.inst_real I')) \/
        (exists q ws, C.DependencyRel.In (q, (ReducedN.Location [] a, ws))
                        (C.inst_deps I')).
    Proof.
      intros I' a; unfold markNames.
      rewrite NSet.union_spec, SOcn.mem_filterMap, SOdn'.mem_filterMap.
      split.
      - intros [[[n w] [Hq E]] | [[q [n ws]] [Hd E]]];
          cbv beta in E; cbn [fst snd] in E; apply locName_some in E;
          rewrite E in *;
          [left; exists w; exact Hq | right; exists q, ws; exact Hd].
      - intros [[w Hq] | [q [ws Hd]]];
          [left; exists (ReducedN.Location [] a, w)
          | right; exists (q, (ReducedN.Location [] a, ws))];
          split; solve [assumption | reflexivity].
    Qed.

    Theorem lift_sound : forall d I', K.Sound (lift d I') I'.
    Proof.
      intros d I'; unfold lift.
      destruct (unrho (C.inst_root I')) as [r |]; [| apply carry_sound].
      destruct (recogb (r, d) I') eqn:Hr; [| apply carry_sound].
      apply recogb_spec in Hr; exact (recog_sound r d I' Hr).
    Qed.

    Theorem lift_complete : forall d I', K.Complete (lift d I') I'.
    Proof.
      intros d I'; unfold lift.
      destruct (unrho (C.inst_root I')) as [r |]; [| apply carry_complete].
      destruct (recogb (r, d) I') eqn:Hr; [| apply carry_complete].
      apply recogb_spec in Hr; exact (recog_complete r d I' Hr).
    Qed.
    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof. intros c I' _; exact (conj (lift_sound c I') (lift_complete c I')).
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryPlacement.

Module NatCarry := CarryPlacement Nat_as_OT Nat_as_OT.

(* The lift on the reduction's output, and on a core instance it never
   produces.  More in CarryPlacementExamples.v. *)
Module Examples.
  Import NatCarry P.Reduction Codec.

  Definition root0 : C.Package.t := (ReducedN.Root 0, ReducedV.Occupant 0).
  Definition occ (l : list nat) (a v : nat) : C.Package.t :=
    (ReducedN.Location l a, ReducedV.Occupant v).

  (* Membership booleans, as in CarryConflictClassExamples.v. *)
  Definition nameEq (n m : ReducedN.t) : bool :=
    match ReducedN.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : ReducedV.t) : bool :=
    match ReducedV.compare v w with Eq => true | _ => false end.
  Definition pkgEq (p q : C.Package.t) : bool :=
    nameEq (fst p) (fst q) && verEq (snd p) (snd q).

  Definition sameW (J K : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real J) (Wide.inst_real K) &&
    forallb (fun '(peer, optional) =>
        Wide.Source.DependencyRel.equal (Wide.rel J peer optional)
          (Wide.rel K peer optional))
      [(false, false); (true, false); (false, true); (true, true)] &&
    pkgEq (Wide.inst_root J) (Wide.inst_root K).

  Definition vs (l : list nat) := P.VSet.ofList l.
  Definition cvs (l : list ReducedV.t) := C.VSet.ofList l.
  Definition dep (p : nat * nat) (n : nat) (l : list nat) := (p, (n, vs l)).

  Definition mkPlc Rl D Pe OD OP r : P.Inst :=
    P.MkInst (P.PackageSet.ofList Rl) (P.Source.DependencyRel.ofList D)
      (P.Source.DependencyRel.ofList Pe) (P.Source.DependencyRel.ofList OD)
      (P.Source.DependencyRel.ofList OP) r.
  Definition mkCore Rl D r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList D) r.

  (* (a) Root (0,0) needs 1 at 10 and 2 at 20, and (1,10) has a peer edge
     to 2 at 20; depth 2.  Recognised: the lift is the embedding. *)
  Definition iA := mkPlc [(1, 10); (2, 20)]
    [dep (0, 0) 1 [10]; dep (0, 0) 2 [20]] [dep (1, 10) 2 [20]] [] []
    (0, 0).
  Definition coreA := reduce iA 2.
  Definition liftA := Lift.lift 2 coreA.
  Example a_recog : Lift.recogb ((0, 0), 2) coreA = true.
  Proof. reflexivity. Qed.
  Example a_lift : sameW (fst liftA) (embedInstW iA) = true.
  Proof. reflexivity. Qed.

  (* (g) The root and a top-level occupant with no edges, depth 1, rooted
     at the occupant (1,10).  Carried at its own root. *)
  Definition coreG := mkCore [root0; occ [] 1 10] [] (occ [] 1 10).
  Definition liftG := Lift.lift 1 coreG.
  Example g_recog : Lift.recogb ((0, 0), 1) coreG = false.
  Proof. reflexivity. Qed.
  Example g_root : pkgEq (Wide.inst_root (fst liftG)) (occ [] 1 10) = true.
  Proof. reflexivity. Qed.
End Examples.
