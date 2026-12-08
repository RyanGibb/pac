From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core Concurrent PeerDependency.

Module UnitComp <: ComparableType.
  Definition t := unit.
  Definition compare (_ _ : t) : comparison := Eq.
  Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
  Proof. intros [] []; split; reflexivity. Qed.
  Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
  Proof. reflexivity. Qed.
  Lemma compare_lt_trans : forall x y z,
      compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
  Proof. discriminate. Qed.
End UnitComp.
Module UnitOT := UOTFromCompare UnitComp.

(* The carrying variant, for Peer Dependency.  The lift goes into Peer
   Dependency over wider names and versions.  A name is an original name
   (inl) or a core name (inr); a version is an original version with its
   granularity (inl), or a core version (inr).  A granular core package
   (Granular n w, Orig v) has two readings: the original package
   (inl n, inl (v, w)), or itself; every other core package has one,
   itself.  So two granularity classes of one name, carried, are two
   names in W.  Decode reads a granular package as original where the
   lift's instance has that original package, and drops the intermediates
   of the dependencies it recognises: the reduction's decode there, and
   the identity on everything it carries.  Encode is the reduction's
   encode on recognised dependencies, and the identity elsewhere. *)
Module CarryPeerDependency (N V G : UsualOrderedType).
  Module PD := PeerDependency N V G.
  Import PD.Reduction.
  Module C := PD.Reduction.Reduced.
  Module VG := PairUOT V G.
  Module NW := SumUOT N PD.Concurrent.Reduction.NameOT.
  Module VW := SumUOT VG PD.Concurrent.Reduction.VersionOT.
  Module GW := SumUOT G UnitOT.
  Module W := PeerDependency NW VW GW.
  Module NEqb := UOTEqb N.
  Module VEqb := UOTEqb V.

  (* A carried name has one granularity, so it has at most one version in
     a resolution, as a core name does. *)
  Definition granW (y : VW.t) : GW.t :=
    match y with inl (_, w) => inl w | inr _ => inr tt end.

  Definition fromCore (q : C.Package.t) : W.Package.t :=
    (inr (fst q), inr (snd q)).

  Definition origW (n : N.t) (v : V.t) (w : G.t) : W.Package.t :=
    (inl n, inl (v, w)).

  (* Mixed packages, an original name with a core version or the reverse,
     have no core package. *)
  Definition toCore (p : W.Package.t) : option C.Package.t :=
    match p with
    | (inl n, inl (v, w)) => Some (Name.Granular n w, Version.Orig v)
    | (inr k, inr y) => Some (k, y)
    | _ => None
    end.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = Some q.
  Proof. intros [k y]; reflexivity. Qed.

  Lemma toCore_origW : forall n v w,
      toCore (origW n v w) = Some (Name.Granular n w, Version.Orig v).
  Proof. reflexivity. Qed.

  Lemma fromCore_injective : forall q q', fromCore q = fromCore q' -> q = q'.
  Proof.
    intros [k y] [k' y'] E; unfold fromCore in E; cbn [fst snd] in E.
    injection E as -> ->; reflexivity.
  Qed.

  Lemma origW_injective : forall n v w n' v' w',
      origW n v w = origW n' v' w' -> n = n' /\ v = v' /\ w = w'.
  Proof. intros; unfold origW in *; injection H; auto. Qed.

  Lemma origW_fromCore : forall n v w q, origW n v w <> fromCore q.
  Proof. intros n v w q E; discriminate E. Qed.

  (* toCore's preimages: the carried reading, and for a granular package
     with an original version, the original one. *)
  Lemma toCore_some : forall p q, toCore p = Some q ->
      p = fromCore q \/
      exists n v w, p = origW n v w /\
        q = (Name.Granular n w, Version.Orig v).
  Proof.
    intros [[n | k] [[v w] | y]] q E; cbn [toCore] in E; try discriminate E;
      injection E as <-; [right; exists n, v, w; auto | left; reflexivity].
  Qed.

  (* An instance of Peer Dependency, read in the wider names. *)
  Definition embedPkgW (g : V.t -> G.t) (p : PD.Package.t) : W.Package.t :=
    origW (fst p) (snd p) (g (snd p)).

  Module SOp := SetOps PD.Package W.Package PD.PackageSet W.PackageSet.
  Module SOv := SetOps V VW PD.VSet W.VSet.
  Module SOd := SetOps PD.Source.DependencyElt W.Source.DependencyElt
    PD.Source.DependencyRel W.Source.DependencyRel.
  Module SOt := SetOps PD.PeerDependencyElt W.PeerDependencyElt
    PD.PeerDependencyRel W.PeerDependencyRel.
  Module SOr := SetOps PD.ParentElt W.ParentElt PD.ParentRel W.ParentRel.

  Definition embedVSW (g : V.t -> G.t) (vs : PD.VSet.t) : W.VSet.t :=
    SOv.map (fun u => inl (u, g u)) vs.

  Definition embedDepW (g : V.t -> G.t) (e : PD.Source.DependencyElt.t) :
      W.Source.DependencyElt.t :=
    (embedPkgW g (fst e), (inl (fst (snd e)), embedVSW g (snd (snd e)))).

  Definition embedPeerW (g : V.t -> G.t) (e : PD.PeerDependencyElt.t) :
      W.PeerDependencyElt.t :=
    (embedPkgW g (fst e), (inl (fst (snd e)), embedVSW g (snd (snd e)))).

  Definition embedW (I : PD.Inst) : W.Inst :=
    W.MkInst (SOp.map (embedPkgW (PD.inst_gran I)) (PD.inst_real I))
      (SOd.map (embedDepW (PD.inst_gran I)) (PD.inst_deps I))
      (SOt.map (embedPeerW (PD.inst_gran I)) (PD.inst_peers I))
      granW (embedPkgW (PD.inst_gran I) (PD.inst_root I)).

  Definition embedSetW (g : V.t -> G.t) (S : PD.PackageSet.t) :
      W.PackageSet.t :=
    SOp.map (embedPkgW g) S.

  Definition embedParW (g : V.t -> G.t) (pi : PD.ParentRel.t) :
      W.ParentRel.t :=
    SOr.map (fun c => (embedPkgW g (fst c), embedPkgW g (snd c))) pi.

  (* A dependency J recognises: from an original package on an original
     name, with no core version in its set.  The reduction gives it
     intermediates.  A core version, which no original name has, marks a
     dependency J carries. *)
  Definition unmarked (vs : W.VSet.t) : bool :=
    W.VSet.for_all (fun y => match y with inl _ => true | inr _ => false end)
      vs.

  Definition recSrc (e : W.Source.DependencyElt.t) :
      option (N.t * V.t * N.t) :=
    match e with
    | ((inl n, inl (v, _)), (inl m, vs)) =>
        if unmarked vs then Some (n, v, m) else None
    | _ => None
    end.

  Definition recognisedInt (J : W.Inst) (n : N.t) (v : V.t) (m : N.t) :
      bool :=
    W.Source.DependencyRel.exists_ (fun e =>
        match recSrc e with
        | Some (n', v', m') =>
            NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
        | None => false
        end) (W.inst_deps J).

  Module SOe := SetOps W.Package C.Package W.PackageSet C.PackageSet.
  Module SOdc := SetOps W.Source.DependencyElt C.Package
    W.Source.DependencyRel C.PackageSet.
  Module SOvc := SetOps VW C.Package W.VSet C.PackageSet.

  (* The reduction's encode on recognised dependencies: a chosen child
     brings its intermediate.  Every package maps by toCore. *)
  Definition intermediatesW (S : W.PackageSet.t) (pi : W.ParentRel.t)
      (e : W.Source.DependencyElt.t) : C.PackageSet.t :=
    match recSrc e with
    | Some (n, v, m) =>
        if W.PackageSet.mem (fst e) S then
          SOvc.filterMap (fun y =>
              match y with
              | inl (u, _) =>
                  if W.PackageSet.mem (inl m, y) S &&
                     W.ParentRel.mem ((inl m, y), fst e) pi
                  then Some (Name.Intermediate n v m, Version.Orig u)
                  else None
              | inr _ => None
              end) (snd (snd e))
        else C.PackageSet.empty
    | None => C.PackageSet.empty
    end.

  Definition encodeW (J : W.Inst) (S : W.PackageSet.t) (pi : W.ParentRel.t) :
      C.PackageSet.t :=
    C.PackageSet.union (SOe.filterMap toCore S)
      (SOdc.unionMap (intermediatesW S pi) (W.inst_deps J)).

  (* The reduction's decode where J recognises: a granular package is read
     as original when J has that original package, and the intermediates
     of J's recognised dependencies are dropped.  Anything else is
     carried. *)
  Definition decodePkg (J : W.Inst) (q : C.Package.t) : option W.Package.t :=
    match q with
    | (Name.Granular n w, Version.Orig v) =>
        if W.PackageSet.mem (origW n v w) (W.inst_real J)
        then Some (origW n v w) else Some (fromCore q)
    | (Name.Intermediate n v m, _) =>
        if recognisedInt J n v m then None else Some (fromCore q)
    | _ => Some (fromCore q)
    end.

  Module SOcw := SetOps C.Package W.Package C.PackageSet W.PackageSet.
  Definition decodeSetW (J : W.Inst) (S' : C.PackageSet.t) : W.PackageSet.t :=
    SOcw.filterMap (decodePkg J) S'.

  (* The parents: for a recognised dependency, read off its intermediate,
     as the reduction's parents does; for a carried one, off the chosen
     child. *)
  Definition parentOK (S' : C.PackageSet.t) (S : W.PackageSet.t)
      (e : W.Source.DependencyElt.t) (y : VW.t) : bool :=
    W.PackageSet.mem (fst e) S &&
    match recSrc e with
    | Some (n, v, m) =>
        match y with
        | inl (u, _) =>
            C.PackageSet.mem (Name.Intermediate n v m, Version.Orig u) S'
        | inr _ => false
        end
    | None => W.PackageSet.mem (fst (snd e), y) S
    end.

  Module SOvq := SetOps VW W.ParentElt W.VSet W.ParentRel.
  Module SOdq := SetOps W.Source.DependencyElt W.ParentElt
    W.Source.DependencyRel W.ParentRel.

  Definition parentsOf (S' : C.PackageSet.t) (S : W.PackageSet.t)
      (e : W.Source.DependencyElt.t) : W.ParentRel.t :=
    SOvq.filterMap (fun y =>
        if parentOK S' S e y then Some ((fst (snd e), y), fst e) else None)
      (snd (snd e)).

  Definition decodeParW (J : W.Inst) (S' : C.PackageSet.t) : W.ParentRel.t :=
    SOdq.unionMap (parentsOf S' (decodeSetW J S')) (W.inst_deps J).

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S pi, W.IsResolution J S pi -> C.IsResolution I' (encodeW J S pi).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' ->
      W.IsResolution J (decodeSetW J S') (decodeParW J S').

  (* The lift input is a granularity and a root; in the wider names the
     granularity is in the versions, so only the root's reading uses it. *)
  Definition Liftable (x : PD.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    exists J, W.inst_gran J = granW /\
      W.inst_root J = embedPkgW (fst x) (snd x) /\
      Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : PD.AsLift.LiftInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, PD.AsLift.RoundTripHyp I ->
        lift (PD.AsLift.liftInput I) (PD.AsReduction.reduce I) =
        embedW (PD.AsLift.normalForm I).

    Parameter StructuralHyp : PD.AsLift.LiftInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        PD.AsReduction.SoundnessHyp I -> PD.AsReduction.CompletenessHyp I ->
        PD.AsLift.RoundTripHyp I ->
        StructuralHyp (PD.AsLift.liftInput I) (PD.AsReduction.reduce I).

    Parameter lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
  End IsCarryingLift.

  (* The codec on the reduction's output, at the embedded normal form. *)
  Lemma embedPkgW_injective : forall g p q,
      embedPkgW g p = embedPkgW g q -> p = q.
  Proof.
    intros g [n v] [n' v'] E; unfold embedPkgW, origW in E;
      cbn [fst snd] in E; injection E as -> ->; reflexivity.
  Qed.

  Lemma mem_embedSetW : forall g S p,
      W.PackageSet.In p (embedSetW g S) <->
      exists q, PD.PackageSet.In q S /\ p = embedPkgW g q.
  Proof. intros; apply SOp.mem_map. Qed.

  Lemma embedPkgW_in : forall g S q,
      W.PackageSet.In (embedPkgW g q) (embedSetW g S) <->
      PD.PackageSet.In q S.
  Proof.
    intros g S q; apply SOp.mem_map_inj; apply embedPkgW_injective.
  Qed.

  Lemma embedParW_in : forall g pi a b,
      W.ParentRel.In (embedPkgW g a, embedPkgW g b) (embedParW g pi) <->
      PD.ParentRel.In (a, b) pi.
  Proof.
    intros g pi a b; unfold embedParW; rewrite SOr.mem_map; split.
    - intros [[a' b'] [H E]]; cbn [fst snd] in E.
      pose proof (embedPkgW_injective _ _ _ (f_equal fst E)) as Ea.
      pose proof (embedPkgW_injective _ _ _ (f_equal snd E)) as Eb.
      cbn [fst snd] in Ea, Eb; subst; exact H.
    - intro H; exists (a, b); split; [exact H | reflexivity].
  Qed.

  Lemma mem_embedParW : forall g pi c,
      W.ParentRel.In c (embedParW g pi) <->
      exists a b, PD.ParentRel.In (a, b) pi /\
        c = (embedPkgW g a, embedPkgW g b).
  Proof.
    intros g pi c; unfold embedParW; rewrite SOr.mem_map; split.
    - intros [[a b] [H ->]]; exists a, b; auto.
    - intros [a [b [H ->]]]; exists (a, b); auto.
  Qed.

  Lemma mem_embedVSW : forall g vs y,
      W.VSet.In y (embedVSW g vs) <->
      exists u, PD.VSet.In u vs /\ y = inl (u, g u).
  Proof. intros; apply SOv.mem_map. Qed.

  Lemma unmarked_embedVSW : forall g vs, unmarked (embedVSW g vs) = true.
  Proof.
    intros g vs; apply W.VSet.for_all_spec'; intros y Hy.
    apply mem_embedVSW in Hy; destruct Hy as [u [_ ->]]; reflexivity.
  Qed.

  Lemma recSrc_embedDepW : forall g n v m vs,
      recSrc (embedDepW g ((n, v), (m, vs))) = Some (n, v, m).
  Proof.
    intros g n v m vs; unfold recSrc, embedDepW, embedPkgW, origW.
    cbn [fst snd]; rewrite unmarked_embedVSW; reflexivity.
  Qed.

  Lemma mem_embedW_deps : forall I e,
      W.Source.DependencyRel.In e (W.inst_deps (embedW I)) <->
      exists d, PD.Source.DependencyRel.In d (PD.inst_deps I) /\
        e = embedDepW (PD.inst_gran I) d.
  Proof. intros; apply SOd.mem_map. Qed.

  Lemma mem_real_embedW : forall I n v w,
      W.PackageSet.In (origW n v w) (W.inst_real (embedW I)) <->
      PD.PackageSet.In (n, v) (PD.inst_real I) /\ w = PD.inst_gran I v.
  Proof.
    intros I n v w; cbn [embedW W.inst_real]; rewrite SOp.mem_map; split.
    - intros [[n' v'] [H E]]; unfold embedPkgW, origW in E;
        cbn [fst snd] in E; injection E as -> -> ->; auto.
    - intros [H ->]; exists (n, v); auto.
  Qed.

  Lemma recognisedInt_embedW : forall I n v m,
      recognisedInt (embedW I) n v m = true <->
      exists vs, PD.Source.DependencyRel.In ((n, v), (m, vs))
                   (PD.inst_deps I).
  Proof.
    intros I n v m; unfold recognisedInt;
      rewrite W.Source.DependencyRel.exists_spec'; split.
    - intros [e [He Hb]]; apply mem_embedW_deps in He.
      destruct He as [[[n' v'] [m' vs]] [Hd ->]].
      rewrite recSrc_embedDepW in Hb.
      rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Hb.
      destruct Hb as [[-> ->] ->]; exists vs; exact Hd.
    - intros [vs Hd].
      exists (embedDepW (PD.inst_gran I) ((n, v), (m, vs))); split;
        [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
      rewrite recSrc_embedDepW, !NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
  Qed.

  (* The normal form keeps the dependencies and the granularity, which are
     all that encode and decode read. *)
  Theorem encodeW_embedW : forall I S pi,
      encodeW (embedW (PD.AsLift.normalForm I))
        (embedSetW (PD.inst_gran I) S) (embedParW (PD.inst_gran I) pi) =
      coreResolution I S pi.
  Proof.
    intros I S pi; set (I0 := PD.AsLift.normalForm I).
    change (PD.inst_gran I) with (PD.inst_gran I0).
    change (coreResolution I S pi) with (coreResolution I0 S pi).
    clearbody I0; clear I; rename I0 into I.
    set (g := PD.inst_gran I).
    apply C.PackageSet.ext; intro q; unfold encodeW.
    rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap,
      mem_coreResolution; split.
    - intros [[p [Hp Ht]] | [e [He Hq]]].
      + apply mem_embedSetW in Hp; destruct Hp as [[n v] [Hp ->]].
        unfold embedPkgW, origW in Ht; cbn [fst snd toCore] in Ht.
        injection Ht as <-; apply CoreGranular; exact Hp.
      + apply mem_embedW_deps in He.
        destruct He as [[[n v] [m vs]] [Hd ->]].
        unfold intermediatesW in Hq; rewrite recSrc_embedDepW in Hq.
        cbn [embedDepW fst snd] in Hq; fold g in Hq.
        destruct (W.PackageSet.mem (embedPkgW g (n, v))
                    (embedSetW g S)) eqn:Hm;
          [| destruct (SOvc.empty_in _ Hq)].
        apply SOvc.mem_filterMap in Hq.
        destruct Hq as [y [Hy Hf]]; apply mem_embedVSW in Hy.
        destruct Hy as [u [Hu ->]]; cbv beta iota in Hf.
        match type of Hf with
        | (if ?b then _ else _) = _ => destruct b eqn:Hb; [| discriminate Hf]
        end.
        injection Hf as <-.
        rewrite andb_true_iff, W.PackageSet.mem_spec, W.ParentRel.mem_spec
          in Hb.
        destruct Hb as [Hmu Hpi].
        change (inl m, inl (u, g u)) with (embedPkgW g (m, u)) in Hmu, Hpi.
        apply W.PackageSet.mem_spec, embedPkgW_in in Hm.
        apply embedPkgW_in in Hmu; apply embedParW_in in Hpi.
        exact (CoreIntermediate S pi (PD.inst_deps I) g n v m vs u
                 Hd Hm Hmu Hu Hpi).
    - intros [n v Hp | n v m vs u Hd Hnv Hmu Hu Hpi].
      + left; exists (embedPkgW g (n, v)); split;
          [apply embedPkgW_in; exact Hp | reflexivity].
      + right; exists (embedDepW g ((n, v), (m, vs))); split;
          [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
        unfold intermediatesW; rewrite recSrc_embedDepW.
        cbn [embedDepW fst snd]; fold g.
        rewrite (proj2 (W.PackageSet.mem_spec _ _)
                   (proj2 (embedPkgW_in _ _ _) Hnv)).
        apply SOvc.mem_filterMap; exists (inl (u, g u)); split;
          [apply mem_embedVSW; exists u; auto |].
        cbv beta iota.
        change (inl m, inl (u, g u)) with (embedPkgW g (m, u)).
        rewrite (proj2 (W.PackageSet.mem_spec _ _)
                   (proj2 (embedPkgW_in _ _ _) Hmu)),
          (proj2 (W.ParentRel.mem_spec _ _)
             (proj2 (embedParW_in _ _ _ _) Hpi)).
        reflexivity.
  Qed.

  Lemma decodeSetW_embedW : forall I S',
      C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
      decodeSetW (embedW (PD.AsLift.normalForm I)) S' =
      embedSetW (PD.inst_gran I)
        (PD.Concurrent.Reduction.concurrentResolution (PD.inst_gran I) S').
  Proof.
    intros I S' Hsub.
    apply W.PackageSet.ext; intro p; unfold decodeSetW.
    rewrite SOcw.mem_filterMap, mem_embedSetW; split.
    - intros [q [Hq Hd]]; pose proof (Hsub _ Hq) as Hr.
      unfold reduce in Hr; cbn [C.inst_real] in Hr.
      apply mem_reduceReal in Hr.
      destruct Hr as [n v Hnv | n v m vs u Hd' Hu
                     | n v m vs o us u ws w Hd' Hdo Hu Hth Hw].
      + cbn [decodePkg] in Hd.
        match type of Hd with
        | context [W.PackageSet.mem ?a ?b] =>
            replace (W.PackageSet.mem a b) with true in Hd
        end;
          [| symmetry; apply W.PackageSet.mem_spec, mem_real_embedW;
             split; [exact Hnv | reflexivity]].
        injection Hd as <-; exists (n, v); split; [| reflexivity].
        apply PD.Concurrent.Reduction.mem_concurrentResolution; exact Hq.
      + cbn [decodePkg] in Hd.
        rewrite (proj2 (recognisedInt_embedW (PD.AsLift.normalForm I) n v m)
                   (ex_intro _ vs Hd')) in Hd.
        discriminate Hd.
      + cbn [decodePkg] in Hd.
        rewrite (proj2 (recognisedInt_embedW (PD.AsLift.normalForm I) n v m)
                   (ex_intro _ vs Hd')) in Hd.
        discriminate Hd.
    - intros [[n v] [Hc ->]].
      apply PD.Concurrent.Reduction.mem_concurrentResolution in Hc.
      exists (PD.Concurrent.Reduction.embedPkg (PD.inst_gran I) (n, v));
        split; [exact Hc |].
      pose proof (embedPkg_mem_reduceReal I (n, v) (Hsub _ Hc)) as Hr.
      unfold PD.Concurrent.Reduction.embedPkg; cbn [fst snd decodePkg].
      match goal with
      | |- context [W.PackageSet.mem ?a ?b] =>
          replace (W.PackageSet.mem a b) with true
      end;
        [reflexivity | symmetry; apply W.PackageSet.mem_spec, mem_real_embedW;
                       split; [exact Hr | reflexivity]].
  Qed.

  Theorem decodeW_embedW : forall I S',
      C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
      decodeSetW (embedW (PD.AsLift.normalForm I)) S' =
        embedSetW (PD.inst_gran I)
          (PD.Concurrent.Reduction.concurrentResolution (PD.inst_gran I) S')
      /\
      decodeParW (embedW (PD.AsLift.normalForm I)) S' =
        embedParW (PD.inst_gran I) (parents I S').
  Proof.
    intros I S' Hsub.
    pose proof (decodeSetW_embedW I S' Hsub) as ES; split; [exact ES |].
    unfold decodeParW; rewrite ES.
    set (g := PD.inst_gran I).
    apply W.ParentRel.ext; intros [c p].
    rewrite SOdq.mem_unionMap, mem_embedParW; split.
    - intros [e [He Hc]]; apply mem_embedW_deps in He.
      destruct He as [[[n v] [m vs]] [Hd ->]].
      unfold parentsOf in Hc; apply SOvq.mem_filterMap_if in Hc.
      destruct Hc as [y [Hy [Hb Ec]]]; cbn [embedDepW fst snd] in Hy, Ec.
      apply mem_embedVSW in Hy; destruct Hy as [u [Hu ->]].
      injection Ec as -> ->.
      unfold parentOK in Hb; rewrite recSrc_embedDepW in Hb.
      cbn [embedDepW fst snd] in Hb.
      rewrite andb_true_iff in Hb; destruct Hb as [Hnv Hi].
      apply W.PackageSet.mem_spec, embedPkgW_in,
        PD.Concurrent.Reduction.mem_concurrentResolution in Hnv.
      apply C.PackageSet.mem_spec in Hi.
      exists (m, u), (n, v); split; [| reflexivity].
      apply mem_parents; exists vs; repeat split; assumption.
    - intros [[m u] [[n v] [Hp E]]]; injection E as -> ->.
      apply mem_parents in Hp.
      destruct Hp as (vs & Hd & Hu & Hnv & Hmu).
      exists (embedDepW g ((n, v), (m, vs))); split;
        [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
      unfold parentsOf; apply SOvq.mem_filterMap_if.
      exists (inl (u, g u)); cbn [embedDepW fst snd].
      split; [apply mem_embedVSW; exists u; auto |].
      split; [| reflexivity].
      unfold parentOK; rewrite recSrc_embedDepW; cbn [embedDepW fst snd].
      rewrite andb_true_iff, W.PackageSet.mem_spec, embedPkgW_in,
        PD.Concurrent.Reduction.mem_concurrentResolution,
        C.PackageSet.mem_spec.
      split; assumption.
  Qed.
End CarryPeerDependency.

Module NatCarryPD := CarryPeerDependency Nat_as_OT Nat_as_OT Nat_as_OT.
