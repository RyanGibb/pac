From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core Concurrent PeerDependency.

Module UnitComp <: ComparableType.
  Definition t := unit.
  Definition compare (_ _ : unit) : comparison := Eq.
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
   Dependency over wider names and versions, which name every core
   package.  A granular package (Granular n w, y) is (inl n, inl (w, y)):
   one name for every granularity class of n, as an original name is, with
   the class carried in the version, where W's granularity reads it.  An
   intermediate (Intermediate n v m, y) is (inr (n, v, m), inr y), and all
   its versions share one granularity class, so at most one is chosen, as
   in the core.  Decode and encode are the reduction's own on the
   dependencies the lift recognises, and the identity on everything it
   carries. *)
Module CarryPeerDependency (N V : UsualOrderedType) (G : UsualOrderedType).
  Module PD := PeerDependency N V G.
  Import PD.Reduction.
  Module C := PD.Reduction.Reduced.
  Module NW := SumUOT N PD.Concurrent.Reduction.IntermediateName.
  Module GV := PairUOT G PD.Concurrent.Reduction.VersionOT.
  Module VW := SumUOT GV PD.Concurrent.Reduction.VersionOT.
  Module GW := SumUOT G UnitOT.
  Module W := PeerDependency NW VW GW.
  Module NEq := UOTEqb N.
  Module VEq := UOTEqb V.

  Definition gW (x : VW.t) : GW.t :=
    match x with inl (w, _) => inl w | inr _ => inr tt end.

  (* A partial bijection: toCore is defined exactly on the W packages
     whose version has the kind of their name. *)
  Definition toCore (p : W.Package.t) : option C.Package.t :=
    match p with
    | (inl n, inl (w, y)) => Some (Name.Granular n w, y)
    | (inr (n, (v, m)), inr y) => Some (Name.Intermediate n v m, y)
    | _ => None
    end.

  Definition fromCore (q : C.Package.t) : W.Package.t :=
    match q with
    | (Name.Granular n w, y) => (inl n, inl (w, y))
    | (Name.Intermediate n v m, y) => (inr (n, (v, m)), inr y)
    end.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = Some q.
  Proof. intros [[n w | n v m] y]; reflexivity. Qed.

  Lemma fromCore_toCore : forall p q, toCore p = Some q -> fromCore q = p.
  Proof.
    intros [[n | [n [v m]]] [[w y] | y]] q H; cbn [toCore] in H;
      try discriminate H; injection H as <-; reflexivity.
  Qed.

  (* An instance of Peer Dependency, read in the wider names: a version
     carries its granularity class, and W's granularity is gW. *)
  Definition embedPkgW (g : V.t -> G.t) (p : PD.Package.t) : W.Package.t :=
    (inl (fst p), inl (g (snd p), Version.Orig (snd p))).

  Module SOp := SetOps PD.Package W.Package PD.PackageSet W.PackageSet.
  Module SOv := SetOps V VW PD.VSet W.VSet.
  Module SOd := SetOps PD.Source.DependencyElt W.Source.DependencyElt
    PD.Source.DependencyRel W.Source.DependencyRel.
  Module SOt := SetOps PD.PeerDependencyElt W.PeerDependencyElt
    PD.PeerDependencyRel W.PeerDependencyRel.
  Module SOr := SetOps PD.ParentElt W.ParentElt PD.ParentRel W.ParentRel.

  Definition embedVSW (g : V.t -> G.t) (vs : PD.VSet.t) : W.VSet.t :=
    SOv.map (fun u => inl (g u, Version.Orig u)) vs.

  Definition embedW (I : PD.Inst) : W.Inst :=
    let g := PD.inst_gran I in
    W.MkInst (SOp.map (embedPkgW g) (PD.inst_real I))
      (SOd.map (fun '(p, (m, vs)) => (embedPkgW g p, (inl m, embedVSW g vs)))
         (PD.inst_deps I))
      (SOt.map (fun '(p, (m, ws)) => (embedPkgW g p, (inl m, embedVSW g ws)))
         (PD.inst_peers I))
      gW (embedPkgW g (PD.inst_root I)).

  Definition embedResW (g : V.t -> G.t) (Sp : PD.AsReduction.Resolution) :
      W.AsReduction.Resolution :=
    (SOp.map (embedPkgW g) (fst Sp),
     SOr.map (fun '(q, p) => (embedPkgW g q, embedPkgW g p)) (snd Sp)).

  (* The dependencies the lift recognises: from a granular package at an
     original version to a granular name.  The reduction makes each of
     them an intermediate, named by the source and the target name. *)
  Definition recognisedInt (J : W.Inst) (a : N.t) (b : V.t) (c : N.t) :
      bool :=
    W.Source.DependencyRel.exists_ (fun '(p, (nm, _)) =>
        match p, nm with
        | (inl n, inl (_, Version.Orig v)), inl m =>
            NEq.eqb n a && VEq.eqb v b && NEq.eqb m c
        | _, _ => false
        end) (W.inst_deps J).

  Module SOwc := SetOps W.Package C.Package W.PackageSet C.PackageSet.
  Module SOdc := SetOps W.Source.DependencyElt C.Package
    W.Source.DependencyRel C.PackageSet.
  Module SOvc := SetOps VW C.Package W.VSet C.PackageSet.

  (* The reduction's encode on recognised dependencies: a chosen child
     brings the intermediate.  Every chosen package maps to itself. *)
  Definition encodeW (J : W.Inst) (Sp : W.AsReduction.Resolution) :
      C.PackageSet.t :=
    let S := fst Sp in
    let pi := snd Sp in
    C.PackageSet.union (SOwc.filterMap toCore S)
      (SOdc.unionMap (fun '(p, (nm, vs)) =>
          match p, nm with
          | (inl n, inl (_, Version.Orig v)), inl m =>
              if W.PackageSet.mem p S then
                SOvc.filterMap (fun x =>
                    match x with
                    | inl (_, Version.Orig u) =>
                        if W.PackageSet.mem (inl m, x) S &&
                           W.ParentRel.mem ((inl m, x), p) pi
                        then Some (Name.Intermediate n v m, Version.Orig u)
                        else None
                    | _ => None
                    end) vs
              else C.PackageSet.empty
          | _, _ => C.PackageSet.empty
          end) (W.inst_deps J)).

  Module SOcw := SetOps C.Package W.Package C.PackageSet W.PackageSet.
  Module SOdr := SetOps W.Source.DependencyElt W.ParentElt
    W.Source.DependencyRel W.ParentRel.
  Module SOvr := SetOps VW W.ParentElt W.VSet W.ParentRel.

  (* The reduction's decode drops the intermediates of recognised
     dependencies; every other core package maps to itself. *)
  Definition decodePkgs (J : W.Inst) (S' : C.PackageSet.t) :
      W.PackageSet.t :=
    SOcw.filterMap (fun q =>
        match q with
        | (Name.Intermediate a b c, _) =>
            if recognisedInt J a b c then None else Some (fromCore q)
        | _ => Some (fromCore q)
        end) S'.

  (* A recognised dependency's parent is read off its intermediate, as the
     reduction's parents does; a carried one's, off the chosen packages. *)
  Definition decodeParents (J : W.Inst) (S' : C.PackageSet.t) :
      W.ParentRel.t :=
    let S := decodePkgs J S' in
    SOdr.unionMap (fun '(p, (nm, vs)) =>
        match p, nm with
        | (inl n, inl (w, Version.Orig v)), inl m =>
            SOvr.filterMap (fun x =>
                match x with
                | inl (_, Version.Orig u) =>
                    if C.PackageSet.mem (Name.Granular n w, Version.Orig v)
                         S' &&
                       C.PackageSet.mem
                         (Name.Intermediate n v m, Version.Orig u) S'
                    then Some ((inl m, x), p) else None
                | _ => None
                end) vs
        | _, _ =>
            SOvr.filterMap (fun x =>
                if W.PackageSet.mem (nm, x) S && W.PackageSet.mem p S
                then Some ((nm, x), p) else None) vs
        end) (W.inst_deps J).

  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) :
      W.AsReduction.Resolution :=
    (decodePkgs J S', decodeParents J S').

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall Sp, W.AsReduction.IsResolution J Sp ->
      C.IsResolution I' (encodeW J Sp).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' ->
      W.AsReduction.IsResolution J (decodeW J S').

  (* The lift input, read in the wider names. *)
  Definition liftInputW (x : PD.AsLift.LiftInput) : W.AsLift.LiftInput :=
    (gW, embedPkgW (fst x) (snd x)).

  Definition Liftable (x : PD.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    exists J, W.AsLift.liftInput J = liftInputW x /\ Sound J I' /\
      Complete J I'.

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

  (* The codec on the reduction's output: at the embedded normal form,
     encodeW and decodeW are the reduction's encode and decode at I. *)
  Lemma embedPkgW_inj : forall g a b, embedPkgW g a = embedPkgW g b -> a = b.
  Proof.
    intros g [n v] [n' v'] H; unfold embedPkgW in H; cbn [fst snd] in H.
    injection H as -> _ ->; reflexivity.
  Qed.

  Lemma mem_embedPkgW : forall g S a,
      W.PackageSet.In (embedPkgW g a) (SOp.map (embedPkgW g) S) <->
      PD.PackageSet.In a S.
  Proof. intros g S a; apply SOp.mem_map_inj, embedPkgW_inj. Qed.

  Lemma mem_embedVSW : forall g vs x,
      W.VSet.In x (embedVSW g vs) <->
      exists u, PD.VSet.In u vs /\ x = inl (g u, Version.Orig u).
  Proof. intros g vs x; unfold embedVSW; apply SOv.mem_map. Qed.

  Lemma mem_embedParents : forall g pi a b,
      W.ParentRel.In (embedPkgW g a, embedPkgW g b)
        (SOr.map (fun '(q, p) => (embedPkgW g q, embedPkgW g p)) pi) <->
      PD.ParentRel.In (a, b) pi.
  Proof.
    intros g pi a b; rewrite SOr.mem_map; split.
    - intros [[q p] [H E]]; cbn beta iota in E.
      pose proof (embedPkgW_inj _ _ _ (f_equal fst E)) as Eq.
      pose proof (embedPkgW_inj _ _ _ (f_equal snd E)) as Ep.
      subst; exact H.
    - intro H; exists (a, b); split; [exact H | reflexivity].
  Qed.

  Definition embedDep (g : V.t -> G.t) (d : PD.Source.DependencyElt.t) :
      W.Source.DependencyElt.t :=
    let '(p, (m, vs)) := d in (embedPkgW g p, (inl m, embedVSW g vs)).

  Lemma deps_embedW_nf : forall I,
      W.inst_deps (embedW (PD.AsLift.normalForm I)) =
      SOd.map (embedDep (PD.inst_gran I)) (PD.inst_deps I).
  Proof. intro I; reflexivity. Qed.

  Theorem encodeW_embedW : forall I Sp,
      encodeW (embedW (PD.AsLift.normalForm I))
        (embedResW (PD.inst_gran I) Sp) = PD.AsReduction.encode I Sp.
  Proof.
    intros I [S pi]; set (g := PD.inst_gran I).
    apply C.PackageSet.ext; intro q.
    unfold PD.AsReduction.encode; cbn [fst snd].
    rewrite mem_coreResolution; fold g.
    unfold encodeW; rewrite deps_embedW_nf; fold g.
    unfold embedResW; cbn [fst snd].
    rewrite C.PackageSet.union_spec, SOwc.mem_filterMap, SOdc.mem_unionMap.
    split.
    - intros [[p [Hp Ht]] | [e [He Hq]]].
      + apply SOp.mem_map in Hp; destruct Hp as [[n v] [Ha ->]].
        cbn [toCore embedPkgW fst snd] in Ht; injection Ht as <-.
        apply CoreGranular; exact Ha.
      + apply SOd.mem_map in He; destruct He as [[[n v] [m vs]] [Hd ->]].
        cbn [embedDep embedPkgW fst snd] in Hq.
        match type of Hq with
        | context [if W.PackageSet.mem ?a ?b then _ else _] =>
            destruct (W.PackageSet.mem a b) eqn:Hn
        end; [| destruct (C.PackageSet.empty_spec Hq)].
        apply SOvc.mem_filterMap in Hq; destruct Hq as [x [Hx Hf]].
        apply mem_embedVSW in Hx; destruct Hx as [u [Hu ->]].
        cbn iota in Hf.
        match type of Hf with
        | context [if ?c then _ else _] => destruct c eqn:Hb
        end; [| discriminate Hf].
        injection Hf as <-.
        apply andb_true_iff in Hb; destruct Hb as [Hm Hpi].
        rewrite W.PackageSet.mem_spec in Hn, Hm.
        rewrite W.ParentRel.mem_spec in Hpi.
        change (inl n, inl (g v, Version.Orig v)) with (embedPkgW g (n, v))
          in Hn, Hpi.
        change (inl m, inl (g u, Version.Orig u)) with (embedPkgW g (m, u))
          in Hm, Hpi.
        rewrite mem_embedPkgW in Hn, Hm; rewrite mem_embedParents in Hpi.
        exact (CoreIntermediate _ _ _ _ n v m vs u Hd Hn Hm Hu Hpi).
    - destruct 1 as [n v Hn | n v m vs u Hd Hn Hm Hu Hpi].
      + left; exists (embedPkgW g (n, v)); split; [| reflexivity].
        apply mem_embedPkgW; exact Hn.
      + right; exists (embedDep g ((n, v), (m, vs))); split;
          [apply SOd.mem_map; exists ((n, v), (m, vs)); auto |].
        cbn [embedDep embedPkgW fst snd].
        change (inl n, inl (g v, Version.Orig v)) with (embedPkgW g (n, v)).
        rewrite (proj2 (W.PackageSet.mem_spec _ _)
                   (proj2 (mem_embedPkgW g S (n, v)) Hn)).
        apply SOvc.mem_filterMap; exists (inl (g u, Version.Orig u)).
        split; [apply mem_embedVSW; exists u; auto |].
        cbn beta iota.
        change (inl m, inl (g u, Version.Orig u)) with (embedPkgW g (m, u)).
        rewrite (proj2 (W.PackageSet.mem_spec _ _)
                   (proj2 (mem_embedPkgW g S (m, u)) Hm)).
        match goal with
        | |- context [W.ParentRel.mem ?a ?b] =>
            replace (W.ParentRel.mem a b) with true
        end; [reflexivity |].
        symmetry; apply W.ParentRel.mem_spec.
        exact (proj2 (mem_embedParents g pi (m, u) (n, v)) Hpi).
  Qed.

  Lemma recognisedInt_embedW_nf : forall I n v m vs,
      PD.Source.DependencyRel.In ((n, v), (m, vs)) (PD.inst_deps I) ->
      recognisedInt (embedW (PD.AsLift.normalForm I)) n v m = true.
  Proof.
    intros I n v m vs Hd; unfold recognisedInt; rewrite deps_embedW_nf.
    apply W.Source.DependencyRel.exists_spec'.
    exists (embedDep (PD.inst_gran I) ((n, v), (m, vs))); split;
      [apply SOd.mem_map; exists ((n, v), (m, vs)); auto |].
    cbn [embedDep embedPkgW fst snd].
    rewrite !NEq.eqb_refl, VEq.eqb_refl; reflexivity.
  Qed.

  Theorem decodeW_embedW : forall I S',
      C.PackageSet.Subset S' (C.inst_real (PD.AsReduction.reduce I)) ->
      decodeW (embedW (PD.AsLift.normalForm I)) S' =
      embedResW (PD.inst_gran I) (PD.AsReduction.decode I S').
  Proof.
    intros I S' Hsub; set (g := PD.inst_gran I).
    unfold decodeW, embedResW, PD.AsReduction.decode; cbn [fst snd]; fold g.
    f_equal.
    - apply W.PackageSet.ext; intro p.
      unfold decodePkgs; rewrite SOcw.mem_filterMap, SOp.mem_map.
      split.
      + intros [q [Hq Hf]].
        pose proof (Hsub q Hq) as Hr; apply mem_reduceReal in Hr.
        destruct Hr as [n v Hp | n v m vs u Hd Hu
                       | n v m vs o us u ws w Hd Hdo Hu Hth Hw].
        * cbn [fromCore] in Hf; injection Hf as <-.
          exists (n, v); split; [| reflexivity].
          apply PD.Concurrent.Reduction.mem_concurrentResolution; exact Hq.
        * rewrite (recognisedInt_embedW_nf I n v m vs Hd) in Hf.
          discriminate Hf.
        * rewrite (recognisedInt_embedW_nf I n v m vs Hd) in Hf.
          discriminate Hf.
      + intros [[n v] [Ha ->]].
        apply PD.Concurrent.Reduction.mem_concurrentResolution in Ha.
        exists (PD.Concurrent.Reduction.embedPkg g (n, v)); split;
          [exact Ha | reflexivity].
    - apply W.ParentRel.ext; intros [c p].
      unfold decodeParents; rewrite deps_embedW_nf; fold g.
      rewrite SOdr.mem_unionMap, SOr.mem_map.
      split.
      + intros [e [He Hcp]].
        apply SOd.mem_map in He; destruct He as [[[n v] [m vs]] [Hd ->]].
        cbn [embedDep embedPkgW fst snd] in Hcp.
        apply SOvr.mem_filterMap in Hcp; destruct Hcp as [x [Hx Hf]].
        apply mem_embedVSW in Hx; destruct Hx as [u [Hu ->]].
        cbn iota in Hf.
        match type of Hf with
        | context [if ?c then _ else _] => destruct c eqn:Hb
        end; [| discriminate Hf].
        injection Hf as <- <-.
        apply andb_true_iff in Hb; destruct Hb as [Hn Hi].
        rewrite C.PackageSet.mem_spec in Hn, Hi.
        exists ((m, u), (n, v)); split; [| reflexivity].
        apply mem_parents; exists vs; auto.
      + intros [[[m u] [n v]] [Hpi E]]; injection E as -> ->.
        apply mem_parents in Hpi; destruct Hpi as (vs & Hd & Hu & Hn & Hi).
        exists (embedDep g ((n, v), (m, vs))); split;
          [apply SOd.mem_map; exists ((n, v), (m, vs)); auto |].
        cbn [embedDep embedPkgW fst snd].
        apply SOvr.mem_filterMap; exists (inl (g u, Version.Orig u)).
        split; [apply mem_embedVSW; exists u; auto |].
        cbn beta iota.
        match goal with
        | |- context [if ?c then _ else _] => replace c with true
        end; [reflexivity |].
        symmetry; apply andb_true_iff; split;
          apply C.PackageSet.mem_spec; assumption.
  Qed.
End CarryPeerDependency.

Module NatCarryPD := CarryPeerDependency Nat_as_OT Nat_as_OT Nat_as_OT.
