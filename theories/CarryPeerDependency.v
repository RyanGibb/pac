From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From Stdlib Require Import MSetProperties Lia.
From PackageCalculus Require Import Prelude Core Concurrent PeerDependency.
From PackageCalculus Require Signatures.
Import ListNotations.

From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core Concurrent PeerDependency.

(* Peer Dependency's lift.  W is Peer Dependency over wider names
   and versions.  A name is an original name (Orig) or a core name
   (Carried); a version is an original version (Orig) or a core version
   (Carried).  An original version v has granularity g v, and every carried
   version one shared granularity, so a carried name has at most one
   version in a resolution, as a core name does.  A granular core package
   (Granular n (g v), Orig v) has two readings: the original package
   (Orig n, Orig v), or itself; every other core package has one, itself.
   So two granularity classes of one name, carried, are two names in W. *)
Module CarryPeerDependency (N V G : UsualOrderedType).
  Module PD := PeerDependency N V G.
  Module C := PD.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus PD.AsReduction.
    Import PD.Reduction.
    Module NW := LiftedUOT N PD.Concurrent.Reduction.ReducedN_OT.
    Module VW := LiftedUOT V PD.Concurrent.Reduction.ReducedV_OT.
    Module GW := SumUOT G UnitOT.
    Module Wide := PeerDependency NW VW GW.
    Module W := Wide.AsReduction.
    Module NEqb := UOTEqb N.
    Module VEqb := UOTEqb V.
    Module GEqb := UOTEqb G.

    (* The lift takes only what the reduction erases, the granularity. *)
    Definition CarryInput := (V.t -> G.t)%type.
    Definition carryInput (I : PD.Inst) : CarryInput := PD.inst_gran I.

    Definition granW (g : V.t -> G.t) (y : VW.t) : GW.t :=
      match y with VW.Orig v => inl (g v) | VW.Carried _ => inr tt end.

    Definition fromCore (q : C.Package.t) : Wide.Package.t :=
      (NW.Carried (fst q), VW.Carried (snd q)).

    Definition origW (n : N.t) (v : V.t) : Wide.Package.t :=
      (NW.Orig n, VW.Orig v).

    (* An original package's core package takes its granularity from gw,
       the instance's.  Mixed packages, an original name with a core version
       or the reverse, have no core package. *)
    Definition toCore (gw : VW.t -> GW.t) (p : Wide.Package.t) :
        option C.Package.t :=
      match p with
      | (NW.Orig n, VW.Orig v) =>
          match gw (VW.Orig v) with
          | inl w => Some (ReducedN.Granular n w, ReducedV.Orig v)
          | inr _ => None
          end
      | (NW.Carried k, VW.Carried y) => Some (k, y)
      | _ => None
      end.

    Lemma toCore_fromCore : forall gw q, toCore gw (fromCore q) = Some q.
    Proof. intros gw [k y]; reflexivity. Qed.

    Lemma origW_fromCore : forall n v q, origW n v <> fromCore q.
    Proof. intros n v q E; discriminate E. Qed.

    (* toCore's preimages: the carried reading, and for a granular package
       with an original version, the original one. *)
    Lemma toCore_some : forall g p q, toCore (granW g) p = Some q ->
        p = fromCore q \/
        exists n v, p = origW n v /\
          q = (ReducedN.Granular n (g v), ReducedV.Orig v).
    Proof.
      intros g [[n | k] [v | y]] q E; cbn [toCore granW] in E;
        try discriminate E; injection E as <-;
        [right; exists n, v; auto | left; reflexivity].
    Qed.

    (* An instance of Peer Dependency, read in the wider names. *)
    Definition embedPkgW (p : PD.Package.t) : Wide.Package.t :=
      origW (fst p) (snd p).

    Module SOp := SetOps PD.Package Wide.Package PD.PackageSet Wide.PackageSet.
    Module SOv := SetOps V VW PD.VSet Wide.VSet.
    Module SOd := SetOps PD.Source.DependencyElt Wide.Source.DependencyElt
      PD.Source.DependencyRel Wide.Source.DependencyRel.
    Module SOt := SetOps PD.PeerDependencyElt Wide.PeerDependencyElt
      PD.PeerDependencyRel Wide.PeerDependencyRel.
    Module SOr := SetOps PD.ParentElt Wide.ParentElt PD.ParentRel
        Wide.ParentRel.

    Definition embedVSW (vs : PD.VSet.t) : Wide.VSet.t := SOv.map VW.Orig vs.

    Definition embedDepW (e : PD.Source.DependencyElt.t) :
        Wide.Source.DependencyElt.t :=
      (embedPkgW (fst e), (NW.Orig (fst (snd e)), embedVSW (snd (snd e)))).

    Definition embedPeerW (e : PD.PeerDependencyElt.t) :
        Wide.PeerDependencyElt.t :=
      (embedPkgW (fst e), (NW.Orig (fst (snd e)), embedVSW (snd (snd e)))).

    Definition embedW (I : PD.Inst) : Wide.Inst :=
      Wide.MkInst (SOp.map embedPkgW (PD.inst_real I))
        (SOd.map embedDepW (PD.inst_deps I))
        (SOt.map embedPeerW (PD.inst_peers I))
        (granW (PD.inst_gran I)) (embedPkgW (PD.inst_root I)).

    Definition embedSetW (S : PD.PackageSet.t) : Wide.PackageSet.t :=
      SOp.map embedPkgW S.

    Definition embedParW (pi : PD.ParentRel.t) : Wide.ParentRel.t :=
      SOr.map (fun c => (embedPkgW (fst c), embedPkgW (snd c))) pi.

    (* A dependency J recognises: from an original package on an original
       name, with no core version in its set.  The reduction gives it
       intermediates.  A core version, which no original name has, marks a
       dependency J carries. *)
    Definition unmarked (vs : Wide.VSet.t) : bool :=
      Wide.VSet.for_all
        (fun y => match y with VW.Orig _ => true | VW.Carried _ => false end)
        vs.

    Definition recSrc (e : Wide.Source.DependencyElt.t) :
        option (N.t * V.t * N.t) :=
      match e with
      | ((NW.Orig n, VW.Orig v), (NW.Orig m, vs)) =>
          if unmarked vs then Some (n, v, m) else None
      | _ => None
      end.

    Definition recognisedInt (J : Wide.Inst) (n : N.t) (v : V.t) (m : N.t) :
        bool :=
      Wide.Source.DependencyRel.exists_ (fun e =>
          match recSrc e with
          | Some (n', v', m') =>
              NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
          | None => false
          end) (Wide.inst_deps J).

    Module SOe := SetOps Wide.Package C.Package Wide.PackageSet C.PackageSet.
    Module SOdc := SetOps Wide.Source.DependencyElt C.Package
      Wide.Source.DependencyRel C.PackageSet.
    Module SOvc := SetOps VW C.Package Wide.VSet C.PackageSet.

    (* The reduction's encode on recognised dependencies: a chosen child
       brings its intermediate.  Every package maps by toCore. *)
    Definition intermediatesW (S : Wide.PackageSet.t) (pi : Wide.ParentRel.t)
        (e : Wide.Source.DependencyElt.t) : C.PackageSet.t :=
      match recSrc e with
      | Some (n, v, m) =>
          if Wide.PackageSet.mem (fst e) S then
            SOvc.filterMap (fun y =>
                match y with
                | VW.Orig u =>
                    if Wide.PackageSet.mem (NW.Orig m, y) S &&
                       Wide.ParentRel.mem ((NW.Orig m, y), fst e) pi
                    then Some (ReducedN.Intermediate n v m, ReducedV.Orig u)
                    else None
                | VW.Carried _ => None
                end) (snd (snd e))
          else C.PackageSet.empty
      | None => C.PackageSet.empty
      end.

    Definition encodeW' (J : Wide.Inst) (S : Wide.PackageSet.t)
        (pi : Wide.ParentRel.t) :
        C.PackageSet.t :=
      C.PackageSet.union (SOe.filterMap (toCore (Wide.inst_gran J)) S)
        (SOdc.unionMap (intermediatesW S pi) (Wide.inst_deps J)).

    Definition granAt (J : Wide.Inst) (v : V.t) (w : G.t) : bool :=
      match Wide.inst_gran J (VW.Orig v) with
      | inl w' => GEqb.eqb w' w
      | inr _ => false
      end.

    (* The reduction's decode where J recognises: a granular package is read
       as original when J has that original package at its granularity, and
       the intermediates of J's recognised dependencies are dropped.
       Anything else is carried. *)
    Definition decodePkg (J : Wide.Inst) (q : C.Package.t) :
        option Wide.Package.t :=
      match q with
      | (ReducedN.Granular n w, ReducedV.Orig v) =>
          if Wide.PackageSet.mem (origW n v) (Wide.inst_real J) &&
             granAt J v w
          then Some (origW n v) else Some (fromCore q)
      | (ReducedN.Intermediate n v m, _) =>
          if recognisedInt J n v m then None else Some (fromCore q)
      | _ => Some (fromCore q)
      end.

    Module SOcw := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.
    Definition decodeSetW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.PackageSet.t :=
      SOcw.filterMap (decodePkg J) S'.

    (* The parents: for a recognised dependency, read off its intermediate,
       as the reduction's parents does; for a carried one, off the chosen
       child. *)
    Definition parentOK (S' : C.PackageSet.t) (S : Wide.PackageSet.t)
        (e : Wide.Source.DependencyElt.t) (y : VW.t) : bool :=
      Wide.PackageSet.mem (fst e) S &&
      match recSrc e with
      | Some (n, v, m) =>
          match y with
          | VW.Orig u =>
              C.PackageSet.mem (ReducedN.Intermediate n v m, ReducedV.Orig u) S'
          | VW.Carried _ => false
          end
      | None => Wide.PackageSet.mem (fst (snd e), y) S
      end.

    Module SOvq := SetOps VW Wide.ParentElt Wide.VSet Wide.ParentRel.
    Module SOdq := SetOps Wide.Source.DependencyElt Wide.ParentElt
      Wide.Source.DependencyRel Wide.ParentRel.

    Definition parentsOf (S' : C.PackageSet.t) (S : Wide.PackageSet.t)
        (e : Wide.Source.DependencyElt.t) : Wide.ParentRel.t :=
      SOvq.filterMap (fun y =>
          if parentOK S' S e y then Some ((fst (snd e), y), fst e) else None)
        (snd (snd e)).

    Definition decodeParW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.ParentRel.t :=
      SOdq.unionMap (parentsOf S' (decodeSetW J S')) (Wide.inst_deps J).

    Definition encodeW (J : W.Inst) (x : W.Resolution) : C.PackageSet.t :=
      encodeW' J (fst x) (snd x).
    Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) : W.Resolution :=
      (decodeSetW J S', decodeParW J S').

    (* The codec on the reduction's output, at the embedded normal form. *)
    Lemma embedPkgW_injective : forall p q, embedPkgW p = embedPkgW q -> p = q.
    Proof.
      intros [n v] [n' v'] E; unfold embedPkgW, origW in E;
        cbn [fst snd] in E; injection E as -> ->; reflexivity.
    Qed.

    Lemma mem_embedSetW : forall S p,
        Wide.PackageSet.In p (embedSetW S) <->
        exists q, PD.PackageSet.In q S /\ p = embedPkgW q.
    Proof. intros; apply SOp.mem_map. Qed.

    Lemma embedPkgW_in : forall S q,
        Wide.PackageSet.In (embedPkgW q) (embedSetW S) <->
        PD.PackageSet.In q S.
    Proof.
      intros S q; apply SOp.mem_map_inj; apply embedPkgW_injective.
    Qed.

    Lemma embedParW_in : forall pi a b,
        Wide.ParentRel.In (embedPkgW a, embedPkgW b) (embedParW pi) <->
        PD.ParentRel.In (a, b) pi.
    Proof.
      intros pi a b; unfold embedParW; rewrite SOr.mem_map; split.
      - intros [[a' b'] [H E]]; cbn [fst snd] in E.
        pose proof (embedPkgW_injective _ _ (f_equal fst E)) as Ea.
        pose proof (embedPkgW_injective _ _ (f_equal snd E)) as Eb.
        cbn [fst snd] in Ea, Eb; subst; exact H.
      - intro H; exists (a, b); split; [exact H | reflexivity].
    Qed.

    Lemma mem_embedParW : forall pi c,
        Wide.ParentRel.In c (embedParW pi) <->
        exists a b, PD.ParentRel.In (a, b) pi /\
          c = (embedPkgW a, embedPkgW b).
    Proof.
      intros pi c; unfold embedParW; rewrite SOr.mem_map; split.
      - intros [[a b] [H ->]]; exists a, b; auto.
      - intros [a [b [H ->]]]; exists (a, b); auto.
    Qed.

    Lemma mem_embedVSW : forall vs y,
        Wide.VSet.In y (embedVSW vs) <->
        exists u, PD.VSet.In u vs /\ y = VW.Orig u.
    Proof. intros; apply SOv.mem_map. Qed.

    Lemma unmarked_embedVSW : forall vs, unmarked (embedVSW vs) = true.
    Proof.
      intros vs; apply Wide.VSet.for_all_spec'; intros y Hy.
      apply mem_embedVSW in Hy; destruct Hy as [u [_ ->]]; reflexivity.
    Qed.

    Lemma recSrc_embedDepW : forall n v m vs,
        recSrc (embedDepW ((n, v), (m, vs))) = Some (n, v, m).
    Proof.
      intros n v m vs; unfold recSrc, embedDepW, embedPkgW, origW.
      cbn [fst snd]; rewrite unmarked_embedVSW; reflexivity.
    Qed.

    Lemma mem_embedW_deps : forall I e,
        Wide.Source.DependencyRel.In e (Wide.inst_deps (embedW I)) <->
        exists d, PD.Source.DependencyRel.In d (PD.inst_deps I) /\
          e = embedDepW d.
    Proof. intros; apply SOd.mem_map. Qed.

    Lemma mem_real_embedW : forall I n v,
        Wide.PackageSet.In (origW n v) (Wide.inst_real (embedW I)) <->
        PD.PackageSet.In (n, v) (PD.inst_real I).
    Proof.
      intros I n v; cbn [embedW Wide.inst_real]; rewrite SOp.mem_map; split.
      - intros [[n' v'] [H E]]; unfold embedPkgW, origW in E;
          cbn [fst snd] in E; injection E as -> ->; auto.
      - intros H; exists (n, v); auto.
    Qed.

    Lemma recognisedInt_embedW : forall I n v m,
        recognisedInt (embedW I) n v m = true <->
        exists vs, PD.Source.DependencyRel.In ((n, v), (m, vs))
                     (PD.inst_deps I).
    Proof.
      intros I n v m; unfold recognisedInt;
        rewrite Wide.Source.DependencyRel.exists_spec'; split.
      - intros [e [He Hb]]; apply mem_embedW_deps in He.
        destruct He as [[[n' v'] [m' vs]] [Hd ->]].
        rewrite recSrc_embedDepW in Hb.
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Hb.
        destruct Hb as [[-> ->] ->]; exists vs; exact Hd.
      - intros [vs Hd].
        exists (embedDepW ((n, v), (m, vs))); split;
          [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
        rewrite recSrc_embedDepW, !NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
    Qed.

    (* The normal form keeps the dependencies and the granularity, which are
       all that encode and decode read. *)
    Theorem encodeW_embedW : forall I S pi,
        encodeW' (embedW (Lifting.normalForm I)) (embedSetW S)
          (embedParW pi) =
        coreResolution I S pi.
    Proof.
      intros I S pi; set (I0 := Lifting.normalForm I).
      change (coreResolution I S pi) with (coreResolution I0 S pi).
      clearbody I0; clear I; rename I0 into I.
      set (g := PD.inst_gran I).
      apply C.PackageSet.ext; intro q; unfold encodeW'.
      rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap,
        mem_coreResolution; split.
      - intros [[p [Hp Ht]] | [e [He Hq]]].
        + apply mem_embedSetW in Hp; destruct Hp as [[n v] [Hp ->]].
          unfold embedPkgW, origW in Ht; cbn [fst snd toCore embedW
            Wide.inst_gran granW] in Ht.
          injection Ht as <-; apply CoreGranular; exact Hp.
        + apply mem_embedW_deps in He.
          destruct He as [[[n v] [m vs]] [Hd ->]].
          unfold intermediatesW in Hq; rewrite recSrc_embedDepW in Hq.
          cbn [embedDepW fst snd] in Hq.
          destruct (Wide.PackageSet.mem (embedPkgW (n, v))
                      (embedSetW S)) eqn:Hm;
            [| destruct (SOvc.empty_in _ Hq)].
          apply SOvc.mem_filterMap in Hq.
          destruct Hq as [y [Hy Hf]]; apply mem_embedVSW in Hy.
          destruct Hy as [u [Hu ->]]; cbv beta iota in Hf.
          match type of Hf with
          | (if ?b then _ else _) = _ => destruct b eqn:Hb; [| discriminate Hf]
          end.
          injection Hf as <-.
          rewrite andb_true_iff, Wide.PackageSet.mem_spec,
            Wide.ParentRel.mem_spec
            in Hb.
          destruct Hb as [Hmu Hpi].
          change (NW.Orig m, VW.Orig u) with (embedPkgW (m, u)) in Hmu, Hpi.
          apply Wide.PackageSet.mem_spec, embedPkgW_in in Hm.
          apply embedPkgW_in in Hmu; apply embedParW_in in Hpi.
          exact (CoreIntermediate S pi (PD.inst_deps I) g n v m vs u
                   Hd Hm Hmu Hu Hpi).
      - intros [n v Hp | n v m vs u Hd Hnv Hmu Hu Hpi].
        + left; exists (embedPkgW (n, v)); split;
            [apply embedPkgW_in; exact Hp | reflexivity].
        + right; exists (embedDepW ((n, v), (m, vs))); split;
            [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
          unfold intermediatesW; rewrite recSrc_embedDepW.
          cbn [embedDepW fst snd].
          rewrite (proj2 (Wide.PackageSet.mem_spec _ _)
                     (proj2 (embedPkgW_in _ _) Hnv)).
          apply SOvc.mem_filterMap; exists (VW.Orig u); split;
            [apply mem_embedVSW; exists u; auto |].
          cbv beta iota.
          match goal with
          | |- context [Wide.PackageSet.mem ?a ?b] =>
              replace (Wide.PackageSet.mem a b) with true
                by (symmetry; apply Wide.PackageSet.mem_spec;
                    exact (proj2 (embedPkgW_in _ (m, u)) Hmu))
          end.
          match goal with
          | |- context [Wide.ParentRel.mem ?a ?b] =>
              replace (Wide.ParentRel.mem a b) with true
                by (symmetry; apply Wide.ParentRel.mem_spec;
                    exact (proj2 (embedParW_in _ (m, u) (n, v)) Hpi))
          end.
          reflexivity.
    Qed.

    Lemma decodeSetW_embedW : forall I S',
        C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
        decodeSetW (embedW (Lifting.normalForm I)) S' =
        embedSetW
          (PD.Concurrent.Reduction.concurrentResolution (PD.inst_gran I) S').
    Proof.
      intros I S' Hsub.
      assert (Hg : forall v, granAt (embedW (Lifting.normalForm I)) v
                               (PD.inst_gran I v) = true)
        by (intro v; unfold granAt; cbn; apply GEqb.eqb_refl).
      apply Wide.PackageSet.ext; intro p; unfold decodeSetW.
      rewrite SOcw.mem_filterMap, mem_embedSetW; split.
      - intros [q [Hq Hd]]; pose proof (Hsub _ Hq) as Hr.
        unfold reduce in Hr; cbn [C.inst_real] in Hr.
        apply mem_reduceReal in Hr.
        destruct Hr as [n v Hnv | n v m vs u Hd' Hu
                       | n v m vs o us u ws w Hd' Hdo Hu Hth Hw].
        + cbn [decodePkg] in Hd.
          rewrite Hg in Hd.
          match type of Hd with
          | context [Wide.PackageSet.mem ?a ?b] =>
              replace (Wide.PackageSet.mem a b) with true in Hd
          end;
            [| symmetry; apply Wide.PackageSet.mem_spec, mem_real_embedW;
               exact Hnv].
          injection Hd as <-; exists (n, v); split; [| reflexivity].
          apply PD.Concurrent.Reduction.mem_concurrentResolution; exact Hq.
        + cbn [decodePkg] in Hd.
          rewrite (proj2 (recognisedInt_embedW (Lifting.normalForm I) n v m)
                     (ex_intro _ vs Hd')) in Hd.
          discriminate Hd.
        + cbn [decodePkg] in Hd.
          rewrite (proj2 (recognisedInt_embedW (Lifting.normalForm I) n v m)
                     (ex_intro _ vs Hd')) in Hd.
          discriminate Hd.
      - intros [[n v] [Hc ->]].
        apply PD.Concurrent.Reduction.mem_concurrentResolution in Hc.
        exists (PD.Concurrent.Reduction.embedPkg (PD.inst_gran I) (n, v));
          split; [exact Hc |].
        pose proof (embedPkg_mem_reduceReal I (n, v) (Hsub _ Hc)) as Hr.
        unfold PD.Concurrent.Reduction.embedPkg; cbn [fst snd decodePkg].
        rewrite Hg.
        match goal with
        | |- context [Wide.PackageSet.mem ?a ?b] =>
            replace (Wide.PackageSet.mem a b) with true
        end;
          [reflexivity | symmetry;
            apply Wide.PackageSet.mem_spec, mem_real_embedW; exact Hr].
    Qed.

    Theorem decodeW_embedW : forall I S',
        C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
        decodeSetW (embedW (Lifting.normalForm I)) S' =
          embedSetW
            (PD.Concurrent.Reduction.concurrentResolution (PD.inst_gran I) S')
        /\
        decodeParW (embedW (Lifting.normalForm I)) S' =
          embedParW (parents I S').
    Proof.
      intros I S' Hsub.
      pose proof (decodeSetW_embedW I S' Hsub) as ES; split; [exact ES |].
      unfold decodeParW; rewrite ES.
      apply Wide.ParentRel.ext; intros [c p].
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
        apply Wide.PackageSet.mem_spec, embedPkgW_in,
          PD.Concurrent.Reduction.mem_concurrentResolution in Hnv.
        apply C.PackageSet.mem_spec in Hi.
        exists (m, u), (n, v); split; [| reflexivity].
        apply mem_parents; exists vs; repeat split; assumption.
      - intros [[m u] [[n v] [Hp E]]]; injection E as -> ->.
        apply mem_parents in Hp.
        destruct Hp as (vs & Hd & Hu & Hnv & Hmu).
        exists (embedDepW ((n, v), (m, vs))); split;
          [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
        unfold parentsOf; apply SOvq.mem_filterMap_if.
        exists (VW.Orig u); cbn [embedDepW fst snd].
        split; [apply mem_embedVSW; exists u; auto |].
        split; [| reflexivity].
        unfold parentOK; rewrite recSrc_embedDepW; cbn [embedDepW fst snd].
        rewrite andb_true_iff, Wide.PackageSet.mem_spec, embedPkgW_in,
          PD.Concurrent.Reduction.mem_concurrentResolution,
          C.PackageSet.mem_spec.
        split; assumption.
    Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus PD.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import PD.Reduction Codec.

    Definition RoundTripHyp (_ : PD.AsReduction.Inst) := True.
    Definition ResolutionsHyp (I : PD.AsReduction.Inst)
        (Sp : PD.AsReduction.Resolution) :=
      PD.Concurrent.ParentDependency
        (PD.Concurrent.MkInst (PD.inst_real I) (PD.inst_deps I)
           (PD.inst_gran I) (PD.inst_root I)) (snd Sp).
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I Sp (H : ResolutionsHyp I Sp) :=
      Lifting.peer_lift_resolutions I (fst Sp) (snd Sp) H.
    Definition lift_idempotent := Lifting.peer_lift_idempotent.

    (* Carrying: a core package read by rd, an edge as itself.  Every edge
       goes to a core name, so none is recognised. *)
    Module SOvw :=
      SetOps PD.Concurrent.Reduction.ReducedV_OT VW C.VSet Wide.VSet.
    Definition carryVS (ws : C.VSet.t) : Wide.VSet.t :=
      SOvw.map VW.Carried ws.

    Definition carryDep (rd : C.Package.t -> Wide.Package.t)
        (e : C.DependencyElt.t) : Wide.Source.DependencyElt.t :=
      (rd (fst e), (NW.Carried (fst (snd e)), carryVS (snd (snd e)))).

    Module SOcd := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel Wide.Source.DependencyRel.

    Definition carryWith (g : V.t -> G.t) (rd : C.Package.t -> Wide.Package.t)
        (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst (SOcw.map rd (C.inst_real I'))
        (SOcd.map (carryDep rd) (C.inst_deps I')) Wide.PeerDependencyRel.empty
        (granW g) (rd (C.inst_root I')).

    Definition carryAll (g : V.t -> G.t) (I' : C.Inst) : Wide.Inst :=
      carryWith g fromCore I'.

    Definition pkgEqb (p q : C.Package.t) : bool :=
      match C.Package.compare p q with Eq => true | _ => false end.

    (* Equality tests. *)
    Module PFacts := UOTCompareFacts C.Package.

    Lemma pkgEqb_true : forall p q, pkgEqb p q = true -> p = q.
    Proof.
      intros p q; unfold pkgEqb.
      destruct (C.Package.compare p q) eqn:E; try discriminate.
      intros _; apply PFacts.compare_eq_iff; exact E.
    Qed.

    Lemma pkgEqb_refl : forall p, pkgEqb p p = true.
    Proof.
      intro p; unfold pkgEqb.
      assert (E : C.Package.compare p p = Eq)
        by (apply PFacts.compare_eq_iff; reflexivity).
      rewrite E; reflexivity.
    Qed.

    (* Carrying is correct wherever its reading of packages is faithful. *)
    Lemma mem_carryVS : forall ws y,
        Wide.VSet.In y (carryVS ws) <->
        exists y', C.VSet.In y' ws /\ y = VW.Carried y'.
    Proof. intros; apply SOvw.mem_map. Qed.

    Lemma recSrc_carryDep : forall rd d, recSrc (carryDep rd d) = None.
    Proof.
      intros rd [p [k ws]]; unfold recSrc, carryDep; cbn [fst snd].
      destruct (rd p) as [[n | k'] [v | y]]; reflexivity.
    Qed.

    Lemma mem_carry_real : forall g rd I' x,
        Wide.PackageSet.In x (Wide.inst_real (carryWith g rd I')) <->
        exists q, C.PackageSet.In q (C.inst_real I') /\ x = rd q.
    Proof. intros; apply SOcw.mem_map. Qed.

    Lemma mem_carry_deps : forall g rd I' p nm vs,
        Wide.Source.DependencyRel.In (p, (nm, vs))
          (Wide.inst_deps (carryWith g rd I'))
        <-> exists q k ws, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
          p = rd q /\ nm = NW.Carried k /\ vs = carryVS ws.
    Proof.
      intros g rd I' p nm vs; cbn [carryWith Wide.inst_deps];
        rewrite SOcd.mem_map.
      split.
      - intros [[q [k ws]] [H E]]; unfold carryDep in E; cbn [fst snd] in E.
        injection E as -> -> ->; exists q, k, ws; auto.
      - intros (q & k & ws & H & -> & -> & ->); exists (q, (k, ws)); auto.
    Qed.

    Lemma recognisedInt_carry : forall g rd I' n v m,
        recognisedInt (carryWith g rd I') n v m = false.
    Proof.
      intros g rd I' n v m; destruct (recognisedInt _ n v m) eqn:E;
        [exfalso | reflexivity].
      unfold recognisedInt in E;
        apply Wide.Source.DependencyRel.exists_spec' in E.
      destruct E as [[p [nm vs]] [He Hb]].
      apply mem_carry_deps in He;
        destruct He as (q & k & ws & _ & -> & -> & ->).
      change (rd q, (NW.Carried k, carryVS ws))
        with (carryDep rd (q, (k, ws))) in Hb.
      rewrite recSrc_carryDep in Hb; discriminate Hb.
    Qed.

    Record CarryOK (g : V.t -> G.t) (rd : C.Package.t -> Wide.Package.t)
        (I' : C.Inst) : Prop :=
      { co_toCore : forall q, toCore (granW g) (rd q) = Some q
      ; co_target : forall p k ws y,
          C.DependencyRel.In (p, (k, ws)) (C.inst_deps I') ->
          rd (k, y) = fromCore (k, y)
      ; co_name : forall q1 q2, C.PackageSet.In q1 (C.inst_real I') ->
          C.PackageSet.In q2 (C.inst_real I') -> fst q1 = fst q2 ->
          fst (rd q1) = fst (rd q2)
      ; co_decode : forall q, C.PackageSet.In q (C.inst_real I') ->
          decodePkg (carryWith g rd I') q = Some (rd q) }.

    Lemma rd_injective : forall gw rd, (forall q, toCore gw (rd q) = Some q) ->
        forall q q', rd q = rd q' -> q = q'.
    Proof.
      intros gw rd H q q' E; assert (Some q = Some q') as E'
        by (rewrite <- (H q), <- (H q'), E; reflexivity).
      injection E' as ->; reflexivity.
    Qed.

    (* Two packages that toCore reads, with one name and one granularity,
       are two versions of one core name. *)
    Lemma toCore_name : forall g nm z1 z2 q1 q2,
        toCore (granW g) (nm, z1) = Some q1 ->
        toCore (granW g) (nm, z2) = Some q2 ->
        granW g z1 = granW g z2 -> fst q1 = fst q2.
    Proof.
      intros g [n | k] [v1 | y1] [v2 | y2] q1 q2 E1 E2 Eg;
        cbn [toCore granW] in *; try discriminate E1; try discriminate E2.
      - injection E1 as <-; injection E2 as <-; injection Eg as Eg.
        cbn [fst]; rewrite Eg; reflexivity.
      - injection E1 as <-; injection E2 as <-; reflexivity.
    Qed.

    (* And the converse: two packages of one name that toCore reads to one
       core name have one granularity. *)
    Lemma toCore_gran : forall g nm z1 z2 k y1 y2,
        toCore (granW g) (nm, z1) = Some (k, y1) ->
        toCore (granW g) (nm, z2) = Some (k, y2) ->
        granW g z1 = granW g z2.
    Proof.
      intros g [n | k'] [v1 | y1'] [v2 | y2'] k y1 y2 T1 T2;
        cbn [toCore granW] in *; try discriminate T1; try discriminate T2;
        [| reflexivity].
      injection T1 as Tk1 _; injection T2 as Tk2 _.
      rewrite <- Tk2 in Tk1; injection Tk1 as ->; reflexivity.
    Qed.

    Lemma encode_carry : forall g rd I' Sw pi q,
        C.PackageSet.In q (encodeW' (carryWith g rd I') Sw pi) <->
        exists p, Wide.PackageSet.In p Sw /\ toCore (granW g) p = Some q.
    Proof.
      intros g rd I' Sw pi q; unfold encodeW'.
      rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap.
      split;
        [intros [H | [e [He Hq]]]; [exact H | exfalso]
        | intro H; left; exact H].
      destruct e as [p [nm vs]]; apply mem_carry_deps in He.
      destruct He as (q' & k & ws & _ & -> & -> & ->).
      change (rd q', (NW.Carried k, carryVS ws))
        with (carryDep rd (q', (k, ws))) in Hq.
      unfold intermediatesW in Hq; rewrite recSrc_carryDep in Hq.
      exact (C.PackageSet.empty_spec Hq).
    Qed.

    Theorem carryWith_sound : forall g rd I', CarryOK g rd I' ->
        K.Sound (carryWith g rd I') I'.
    Proof.
      intros g rd I' Hc [Sw pi] H.
      change (Wide.IsResolution (carryWith g rd I') Sw pi) in H.
      change (C.IsResolution I' (encodeW' (carryWith g rd I') Sw pi)).
      destruct H as [[Hsub Hroot Hpc Hpf Hvg Hps] _].
      cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
           Wide.Concurrent.inst_gran Wide.Concurrent.inst_root]
        in Hsub, Hroot, Hpc, Hvg.
      pose proof (co_toCore _ _ _ Hc) as Ht.
      assert (Henc : forall q,
                C.PackageSet.In q (encodeW' (carryWith g rd I') Sw pi) <->
                Wide.PackageSet.In (rd q) Sw).
      { intro q; rewrite encode_carry; split.
        - intros [p [Hp Hpq]].
          destruct (proj1 (mem_carry_real _ _ _ _) (Hsub _ Hp))
            as [q0 [_ ->]].
          rewrite Ht in Hpq; injection Hpq as ->; exact Hp.
        - intro H; exists (rd q); auto. }
      assert (Hreal : forall q, Wide.PackageSet.In (rd q) Sw ->
                C.PackageSet.In q (C.inst_real I')).
      { intros q H.
        destruct (proj1 (mem_carry_real _ _ _ _) (Hsub _ H)) as [q0 [Hq0 E]].
        rewrite (rd_injective _ _ Ht _ _ E); exact Hq0. }
      constructor.
      - intros q Hq; apply Henc in Hq; exact (Hreal _ Hq).
      - apply Henc; exact Hroot.
      - intros q Hq k ws Hd; apply Henc in Hq.
        destruct (Hpc _ Hq (NW.Carried k) (carryVS ws)) as [y [Hy [HyS _]]];
          [apply mem_carry_deps; exists q, k, ws; auto |].
        apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
        exists y'; split; [exact Hy' |].
        pose proof (co_target _ _ _ Hc _ _ _ y' Hd) as Et.
        apply (proj2 (Henc (k, y'))).
        exact (eq_ind_r (fun z => Wide.PackageSet.In z Sw) HyS Et).
      - intros k y1 y2 H1 H2; apply Henc in H1, H2.
        pose proof (Hreal _ H1) as R1; pose proof (Hreal _ H2) as R2.
        pose proof (co_name _ _ _ Hc _ _ R1 R2 eq_refl) as En.
        destruct (PD.Concurrent.Reduction.ReducedV_OT.eq_dec y1 y2) as [E | Ne];
          [exact E | exfalso].
        destruct (rd (k, y1)) as [nm z1] eqn:E1;
          destruct (rd (k, y2)) as [nm' z2] eqn:E2.
        cbn [fst] in En; subst nm'.
        apply (Hvg nm z1 z2 H1 H2).
        + intros ->; apply Ne.
          assert (E : rd (k, y1) = rd (k, y2)) by congruence.
          apply (rd_injective _ _ Ht) in E; congruence.
        + pose proof (Ht (k, y1)) as T1; pose proof (Ht (k, y2)) as T2.
          rewrite E1 in T1; rewrite E2 in T2.
          exact (toCore_gran _ _ _ _ _ _ _ T1 T2).
    Qed.

    Theorem carryWith_complete : forall g rd I', CarryOK g rd I' ->
        K.Complete (carryWith g rd I') I'.
    Proof.
      intros g rd I' Hc S' HS'; pose proof HS' as [Hsub Hroot Hdep Huniq].
      change (Wide.IsResolution (carryWith g rd I')
                (decodeSetW (carryWith g rd I') S')
                (decodeParW (carryWith g rd I') S')).
      pose proof (co_toCore _ _ _ Hc) as Ht.
      assert (Hdec : forall x,
                Wide.PackageSet.In x (decodeSetW (carryWith g rd I') S') <->
                exists q, C.PackageSet.In q S' /\ x = rd q).
      { intro x; unfold decodeSetW; rewrite SOcw.mem_filterMap; split.
        - intros [q [Hq Hd]]; rewrite (co_decode _ _ _ Hc _ (Hsub _ Hq)) in Hd.
          injection Hd as <-; exists q; auto.
        - intros [q [Hq ->]]; exists q; split; [exact Hq |].
          exact (co_decode _ _ _ Hc _ (Hsub _ Hq)). }
      assert (Hin : forall q, C.PackageSet.In q S' ->
                Wide.PackageSet.In (rd q) (decodeSetW (carryWith g rd I') S'))
        by (intros q Hq; apply Hdec; exists q; auto).
      assert (Hback : forall x q,
                Wide.PackageSet.In x (decodeSetW (carryWith g rd I') S') ->
                toCore (granW g) x = Some q -> C.PackageSet.In q S').
      { intros x q Hx Hq; apply Hdec in Hx; destruct Hx as [q0 [Hq0 ->]].
        rewrite Ht in Hq; injection Hq as <-; exact Hq0. }
      assert (Hpar : forall c,
                Wide.ParentRel.In c (decodeParW (carryWith g rd I') S') <->
                exists q k ws y, C.DependencyRel.In (q, (k, ws))
                  (C.inst_deps I')
                  /\ C.VSet.In y ws /\
                  Wide.PackageSet.In (rd q)
                    (decodeSetW (carryWith g rd I') S') /\
                  Wide.PackageSet.In (NW.Carried k, VW.Carried y)
                    (decodeSetW (carryWith g rd I') S') /\
                  c = ((NW.Carried k, VW.Carried y), rd q)).
      { intro c; unfold decodeParW; rewrite SOdq.mem_unionMap; split.
        - intros [[p [nm vs]] [He Hc']].
          apply mem_carry_deps in He.
          destruct He as (q & k & ws & Hd & -> & -> & ->).
          unfold parentsOf in Hc'; apply SOvq.mem_filterMap_if in Hc'.
          destruct Hc' as [y [Hy [Hb ->]]]; cbn [fst snd] in Hy, Hb |- *.
          apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
          unfold parentOK in Hb; cbn [fst snd] in Hb.
          change (rd q, (NW.Carried k, carryVS ws))
            with (carryDep rd (q, (k, ws))) in Hb.
          rewrite recSrc_carryDep in Hb; cbn [fst snd] in Hb.
          rewrite andb_true_iff, !Wide.PackageSet.mem_spec in Hb.
          exists q, k, ws, y'; tauto.
        - intros (q & k & ws & y & Hd & Hy & Hq & Hk & ->).
          exists (carryDep rd (q, (k, ws))); split;
            [apply mem_carry_deps; exists q, k, ws; auto |].
          unfold parentsOf; apply SOvq.mem_filterMap_if.
          exists (VW.Carried y); unfold carryDep; cbn [fst snd].
          split; [apply mem_carryVS; exists y; auto |].
          split; [| reflexivity].
          unfold parentOK; cbn [fst snd].
          change (rd q, (NW.Carried k, carryVS ws))
            with (carryDep rd (q, (k, ws))).
          rewrite recSrc_carryDep; cbn [fst snd].
          rewrite andb_true_iff, !Wide.PackageSet.mem_spec; auto. }
      constructor; [constructor |];
        cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
             Wide.Concurrent.inst_gran Wide.Concurrent.inst_root].
      - intros x Hx; apply Hdec in Hx; destruct Hx as [q [Hq ->]].
        apply mem_carry_real; exists q; auto.
      - exact (Hin _ Hroot).
      - intros x Hx nm vs Hd; apply Hdec in Hx; destruct Hx as [q [Hq ->]].
        apply mem_carry_deps in Hd.
        destruct Hd as (q' & k & ws & Hd & E & -> & ->).
        apply (rd_injective _ _ Ht) in E; subst q'.
        destruct (Hdep _ Hq _ _ Hd) as [y [Hy HyS]].
        assert (Hk : Wide.PackageSet.In (NW.Carried k, VW.Carried y)
                       (decodeSetW (carryWith g rd I') S')).
        { pose proof (co_target _ _ _ Hc _ _ _ y Hd) as Et.
          exact (eq_ind (rd (k, y))
                   (fun z =>
                      Wide.PackageSet.In z (decodeSetW (carryWith g rd I') S'))
                   (Hin _ HyS) _ Et). }
        exists (VW.Carried y); split; [apply mem_carryVS; exists y; auto |].
        split; [exact Hk |].
        apply Hpar; exists q, k, ws, y; repeat split; auto.
      - intros nm z1 z2 P H1 H2; apply Hpar in H1, H2.
        destruct H1 as (q1 & k1 & ws1 & y1 & _ & _ & _ & Hk1 & E1).
        destruct H2 as (q2 & k2 & ws2 & y2 & _ & _ & _ & Hk2 & E2).
        injection E1 as -> -> ->; injection E2; intros; subst.
        rewrite (Huniq _ _ _ (Hback _ _ Hk1 eq_refl) (Hback _ _ Hk2 eq_refl)).
        reflexivity.
      - intros nm z1 z2 H1 H2 Hne Eg.
        destruct (toCore (granW g) (nm, z1)) as [q1 |] eqn:T1;
          [| apply Hdec in H1; destruct H1 as [q [_ E]];
             rewrite E, Ht in T1; discriminate T1].
        destruct (toCore (granW g) (nm, z2)) as [q2 |] eqn:T2;
          [| apply Hdec in H2; destruct H2 as [q [_ E]];
             rewrite E, Ht in T2; discriminate T2].
        pose proof (toCore_name _ _ _ _ _ _ T1 T2 Eg) as En.
        pose proof (Hback _ _ H1 T1) as S1; pose proof (Hback _ _ H2 T2) as S2.
        destruct q1 as [a b1], q2 as [a' b2]; cbn [fst] in En; subst a'.
        pose proof (Huniq _ _ _ S1 S2) as ->.
        apply Hne.
        apply Hdec in H1, H2.
        destruct H1 as [q [_ E1]], H2 as [q' [_ E2]].
        rewrite E1, Ht in T1; rewrite E2, Ht in T2.
        injection T1 as ->; injection T2 as ->.
        congruence.
      - intros c p H; apply Hpar in H.
        destruct H as (q & k & ws & y & _ & _ & Hq & Hk & E).
        injection E as -> ->.
        auto.
      - intros p _ n vs Hth; cbn [carryWith Wide.inst_peers] in Hth.
        destruct (Wide.PeerDependencyRel.empty_spec Hth).
    Qed.

    Lemma carryAll_ok : forall g I', CarryOK g fromCore I'.
    Proof.
      intros g I'; constructor.
      - exact (toCore_fromCore (granW g)).
      - reflexivity.
      - intros q1 q2 _ _ E; unfold fromCore; cbn [fst]; rewrite E; reflexivity.
      - intros [[n0 | n w | n v m] [v' | w']] _; cbn [decodePkg];
          try reflexivity.
        + destruct (Wide.PackageSet.mem _ _) eqn:E; [exfalso | reflexivity].
          apply Wide.PackageSet.mem_spec, mem_carry_real in E.
          destruct E as [q [_ E]]; exact (origW_fromCore _ _ _ E).
        + rewrite recognisedInt_carry; reflexivity.
        + rewrite recognisedInt_carry; reflexivity.
    Qed.

    (* The piecewise recogniser.  It starts from every name and every
       dependency and drops, round by round, whatever breaks the reduction's
       shape given what is still recognised; what is dropped is carried. *)
    Module NS := FSetUOT N.
    Module TS := FSetUOT PD.Concurrent.Reduction.IntermediateName.
    Module SOcp := SetOps C.DependencyElt Wide.PeerDependencyElt C.DependencyRel
      Wide.PeerDependencyRel.
    Module SOpn := SetOps C.Package N C.PackageSet NS.
    Module SOdn := SetOps C.DependencyElt N C.DependencyRel NS.
    Module SOdt := SetOps C.DependencyElt
        PD.Concurrent.Reduction.IntermediateName
      C.DependencyRel TS.

    Definition nameEqb (a b : ReducedN.t) : bool :=
      match ReducedN.compare a b with Eq => true | _ => false end.

    Lemma nameEqb_iff : forall a b, nameEqb a b = true <-> a = b.
    Proof.
      intros a b; unfold nameEqb; rewrite <- ReducedN.compare_eq_iff.
      destruct (ReducedN.compare a b); split; congruence.
    Qed.

    Lemma pkgEqb_iff : forall p q, pkgEqb p q = true <-> p = q.
    Proof.
      intros p q; split; [apply pkgEqb_true | intros ->; apply pkgEqb_refl].
    Qed.

    Definition grP (g : V.t -> G.t) (a : N.t) (b : V.t) : C.Package.t :=
      (ReducedN.Granular a (g b), ReducedV.Orig b).
    Definition itmP (a : N.t) (b : V.t) (m : N.t) (u : V.t) : C.Package.t :=
      (ReducedN.Intermediate a b m, ReducedV.Orig u).
    Definition single (u : V.t) : C.VSet.t :=
      C.VSet.singleton (ReducedV.Orig u).

    Section Piece.
    Variables (g : V.t -> G.t) (I' : C.Inst) (Xn : NS.t) (Xd : TS.t).

    Definition hasS1b (a : N.t) (b : V.t) (m : N.t) : bool :=
      C.DependencyRel.exists_ (fun '(p, (k, _)) =>
          pkgEqb p (grP g a b) && nameEqb k (ReducedN.Intermediate a b m))
        (C.inst_deps I').
    Definition recDb (a : N.t) (b : V.t) (m : N.t) : bool :=
      hasS1b a b m && negb (TS.mem (a, (b, m)) Xd).
    Definition recNb (n : N.t) : bool := negb (NS.mem n Xn).
    Definition recNamedb (q : C.Package.t) : bool :=
      match q with (ReducedN.Intermediate a b m, _) => recDb a b m | _ => false
        end.

    Definition rdP (q : C.Package.t) : Wide.Package.t :=
      match q with
      | (ReducedN.Granular n w, ReducedV.Orig v) =>
          if recNb n && GEqb.eqb w (g v) then origW n v else fromCore q
      | _ => fromCore q
      end.

    Definition isRecS1b (e : C.DependencyElt.t) : bool :=
      match e with
      | ((ReducedN.Granular a w, ReducedV.Orig b),
         (ReducedN.Intermediate a' b' m, _)) =>
          GEqb.eqb w (g b) && NEqb.eqb a' a && VEqb.eqb b' b && recDb a b m
      | _ => false
      end.
    Definition carriedb (e : C.DependencyElt.t) : bool :=
      negb (recNamedb (fst e)) && negb (isRecS1b e).

    Definition recVS (ws : C.VSet.t) : Wide.VSet.t :=
      SOvw.filterMap (fun y => match y with
          | ReducedV.Orig u => Some (VW.Orig u)
          | ReducedV.Gran _ => None
          end) ws.

    Definition recDep (e : C.DependencyElt.t) :
        option Wide.Source.DependencyElt.t :=
      match e with
      | ((ReducedN.Granular a _, ReducedV.Orig b),
         (ReducedN.Intermediate _ _ m, ws)) =>
          if isRecS1b e then Some (origW a b, (NW.Orig m, recVS ws)) else None
      | _ => None
      end.
    Definition carDep (e : C.DependencyElt.t) :
        option Wide.Source.DependencyElt.t :=
      if carriedb e then Some (carryDep rdP e) else None.

    Definition recPeer (e : C.DependencyElt.t) :
        option Wide.PeerDependencyElt.t :=
      match e with
      | ((ReducedN.Intermediate a b o, ReducedV.Orig u),
         (ReducedN.Intermediate a' b' m, ws)) =>
          if NEqb.eqb a' a && VEqb.eqb b' b &&
             C.PackageSet.mem (itmP a b o u) (C.inst_real I') &&
             recDb a b o && recDb a b m
          then Some (origW o u, (NW.Orig m, recVS ws)) else None
      | _ => None
      end.

    Definition mixed : Wide.Inst :=
      Wide.MkInst
        (SOcw.filterMap (fun q => if recNamedb q then None else Some (rdP q))
           (C.inst_real I'))
        (Wide.Source.DependencyRel.union
           (SOcd.filterMap carDep (C.inst_deps I'))
           (SOcd.filterMap recDep (C.inst_deps I')))
        (SOcp.filterMap recPeer (C.inst_deps I'))
        (granW g) (rdP (C.inst_root I')).

    (* The reduction's shape, given what is recognised. *)
    Definition okN1 (n : N.t) : bool :=
      C.PackageSet.for_all (fun q => match q with
          | (ReducedN.Granular n' w, y) =>
              negb (NEqb.eqb n' n) ||
              match y with
              | ReducedV.Orig v => GEqb.eqb w (g v)
              | ReducedV.Gran _ => false
              end
          | _ => true
          end) (C.inst_real I').
    Definition isS2b (p : C.Package.t) (n : N.t) (w : G.t) (ws : C.VSet.t) :
        bool :=
      match p with
      | (ReducedN.Intermediate a b m, ReducedV.Orig u) =>
          NEqb.eqb m n && recDb a b m && GEqb.eqb w (g u) &&
          C.VSet.equal ws (single u)
      | _ => false
      end.
    Definition okN2 (n : N.t) : bool :=
      C.DependencyRel.for_all (fun '(p, (k, ws)) => match k with
          | ReducedN.Granular n' w => negb (NEqb.eqb n' n) || isS2b p n' w ws
          | _ => true
          end) (C.inst_deps I').
    Definition okN (n : N.t) : bool := okN1 n && okN2 n.

    Definition intEdgeOKb (a : N.t) (b : V.t) (m : N.t) (u : V.t)
        (k : ReducedN.t) (ws : C.VSet.t) : bool :=
      match k with
      | ReducedN.Granular m' w =>
          NEqb.eqb m' m && GEqb.eqb w (g u) && C.VSet.equal ws (single u)
      | ReducedN.Intermediate a' b' m' =>
          NEqb.eqb a' a && VEqb.eqb b' b && recDb a b m'
      | ReducedN.Orig _ => false
      end.
    Definition okD2 (a : N.t) (b : V.t) (m : N.t) : bool :=
      C.PackageSet.for_all (fun q => match q with
          | (ReducedN.Intermediate a' b' m', y) =>
              negb (NEqb.eqb a' a && VEqb.eqb b' b && NEqb.eqb m' m) ||
              match y with
              | ReducedV.Orig u => C.DependencyRel.for_all (fun '(p, (k, ws)) =>
                    negb (pkgEqb p (itmP a b m u)) || intEdgeOKb a b m u k ws)
                  (C.inst_deps I')
              | ReducedV.Gran _ => false
              end
          | _ => true
          end) (C.inst_real I').
    Definition hasS2b (a : N.t) (b : V.t) (m : N.t) (u : V.t) : bool :=
      C.DependencyRel.exists_ (fun '(p, (k, ws)) =>
          pkgEqb p (itmP a b m u) && nameEqb k (ReducedN.Granular m (g u)) &&
          C.VSet.equal ws (single u)) (C.inst_deps I').
    Definition okD2' (a : N.t) (b : V.t) (m : N.t) : bool :=
      C.DependencyRel.for_all (fun '(p, (k, ws)) =>
          negb (pkgEqb p (grP g a b)
                && nameEqb k (ReducedN.Intermediate a b m)) ||
          C.VSet.for_all (fun x => match x with
              | ReducedV.Orig u =>
                  C.PackageSet.mem (itmP a b m u) (C.inst_real I') &&
                  hasS2b a b m u
              | ReducedV.Gran _ => false
              end) ws) (C.inst_deps I').
    Definition okD3 (a : N.t) (b : V.t) (m : N.t) : bool :=
      C.DependencyRel.for_all (fun '(p, (k, _)) =>
          negb (nameEqb k (ReducedN.Intermediate a b m))
            || pkgEqb p (grP g a b) ||
          match p with
          | (ReducedN.Intermediate a' b' o, ReducedV.Orig _) =>
              NEqb.eqb a' a && VEqb.eqb b' b && recDb a b o
          | _ => false
          end) (C.inst_deps I').
    Definition okD7 (a : N.t) (b : V.t) (m : N.t) : bool :=
      match C.inst_root I' with
      | (ReducedN.Intermediate a' b' m', _) =>
          negb (NEqb.eqb a' a && VEqb.eqb b' b && NEqb.eqb m' m)
      | _ => true
      end.
    (* A peer edge of (a, b)'s intermediate for o at u is had by every
       recognised parent that may take o at u. *)
    Definition okD6 (a : N.t) (b : V.t) (o : N.t) : bool :=
      C.DependencyRel.for_all (fun '(p, (k, ws)) =>
          match p, k with
          | (ReducedN.Intermediate a0 b0 o0, ReducedV.Orig u),
            ReducedN.Intermediate a1 b1 m =>
              negb (NEqb.eqb a0 a && VEqb.eqb b0 b && NEqb.eqb o0 o &&
                    NEqb.eqb a1 a && VEqb.eqb b1 b &&
                    C.PackageSet.mem (itmP a b o u) (C.inst_real I') &&
                    recDb a b m) ||
              C.DependencyRel.for_all (fun '(p2, (k2, ws1)) =>
                  match p2, k2 with
                  | (ReducedN.Granular a2 w2, ReducedV.Orig b2),
                    ReducedN.Intermediate a3 b3 o3 =>
                      negb (GEqb.eqb w2 (g b2) && NEqb.eqb a3 a2 &&
                            VEqb.eqb b3 b2 && NEqb.eqb o3 o &&
                            C.VSet.mem (ReducedV.Orig u) ws1 &&
                            recDb a2 b2 o && recDb a2 b2 m) ||
                      C.DependencyRel.exists_ (fun '(p3, (k3, ws3)) =>
                          pkgEqb p3 (itmP a2 b2 o u) &&
                          nameEqb k3 (ReducedN.Intermediate a2 b2 m) &&
                          C.VSet.equal ws3 ws) (C.inst_deps I')
                  | _, _ => true
                  end) (C.inst_deps I')
          | _, _ => true
          end) (C.inst_deps I').
    Definition okD (a : N.t) (b : V.t) (m : N.t) : bool :=
      recNb a && recNb m && okD2 a b m && okD2' a b m && okD3 a b m &&
      okD7 a b m && okD6 a b m.

    Definition candN : NS.t :=
      NS.union
        (SOpn.filterMap (fun q => match q with
             | (ReducedN.Granular n _, _) => Some n | _ => None end)
           (C.inst_real I'))
        (SOdn.filterMap (fun e => match e with
             | (_, (ReducedN.Granular n _, _)) => Some n | _ => None end)
           (C.inst_deps I')).
    Definition candD : TS.t :=
      SOdt.filterMap (fun e => match e with
          | ((ReducedN.Granular a w, ReducedV.Orig b),
             (ReducedN.Intermediate a' b' m, _)) =>
              if GEqb.eqb w (g b) && NEqb.eqb a' a && VEqb.eqb b' b
              then Some (a, (b, m)) else None
          | _ => None
          end) (C.inst_deps I').
    Definition violN : NS.t :=
      NS.filter (fun n => recNb n && negb (okN n)) candN.
    Definition violD : TS.t :=
      TS.filter (fun t => negb (TS.mem t Xd) &&
                          negb (okD (fst t) (fst (snd t)) (snd (snd t)))) candD.
    Definition fixedb : bool := NS.is_empty violN && TS.is_empty violD.

    Definition RecD (a : N.t) (b : V.t) (m : N.t) : Prop := recDb a b m = true.
    Definition RecN (n : N.t) : Prop := recNb n = true.

    Lemma vsEq_iff : forall ws ws', C.VSet.equal ws ws' = true <-> ws = ws'.
    Proof.
      intros ws ws'; rewrite C.VSet.equal_spec; split;
        [apply C.VSet.ext | intros ->; intro; reflexivity].
    Qed.

    Lemma hasS1b_iff : forall a b m, hasS1b a b m = true <->
        exists ws, C.DependencyRel.In
          (grP g a b, (ReducedN.Intermediate a b m, ws))
                     (C.inst_deps I').
    Proof.
      intros a b m; unfold hasS1b; rewrite C.DependencyRel.exists_spec'; split.
      - intros [[p [k ws]] [H Hb]]; cbn beta iota in Hb.
        rewrite andb_true_iff, pkgEqb_iff, nameEqb_iff in Hb.
        destruct Hb as [-> ->]; exists ws; exact H.
      - intros [ws H]; exists (grP g a b, (ReducedN.Intermediate a b m, ws)).
        split; [exact H |]; cbn beta iota.
        rewrite andb_true_iff, pkgEqb_iff, nameEqb_iff; auto.
    Qed.

    Lemma RecD_S1 : forall a b m, RecD a b m ->
        exists ws, C.DependencyRel.In
          (grP g a b, (ReducedN.Intermediate a b m, ws))
                     (C.inst_deps I').
    Proof.
      intros a b m H; unfold RecD, recDb in H; apply andb_true_iff in H.
      apply hasS1b_iff; exact (proj1 H).
    Qed.

    Lemma toCore_rdP : forall q, toCore (granW g) (rdP q) = Some q.
    Proof.
      intros [[n0 | n w | a b m] [v | z]]; cbn [rdP]; try reflexivity.
      destruct (recNb n && GEqb.eqb w (g v)) eqn:E; [| reflexivity].
      apply andb_true_iff in E; destruct E as [_ E].
      apply GEqb.eqb_true_iff in E; subst w; reflexivity.
    Qed.

    Lemma rdP_inj : forall q q', rdP q = rdP q' -> q = q'.
    Proof. exact (rd_injective (granW g) rdP toCore_rdP). Qed.

    Lemma rdP_gr : forall n v, RecN n ->
        rdP (ReducedN.Granular n (g v), ReducedV.Orig v) = origW n v.
    Proof.
      intros n v H; cbn [rdP]; unfold RecN in H; rewrite H, GEqb.eqb_refl.
      reflexivity.
    Qed.

    Lemma rdP_other : forall q,
        (forall n w v, q = (ReducedN.Granular n w, ReducedV.Orig v) ->
         ~ RecN n) ->
        rdP q = fromCore q.
    Proof.
      intros [[n0 | n w | a b m] [v | z]] H; cbn [rdP]; try reflexivity.
      destruct (recNb n) eqn:E; [exfalso; exact (H n w v eq_refl E) |].
      reflexivity.
    Qed.

    Lemma recNamedb_true : forall q, recNamedb q = true ->
        exists a b m y, q = (ReducedN.Intermediate a b m, y) /\ RecD a b m.
    Proof.
      intros [[n0 | n w | a b m] y] H; cbn [recNamedb] in H;
        [discriminate H | discriminate H |].
      exists a, b, m, y; auto.
    Qed.

    Lemma mem_recVS : forall ws x, Wide.VSet.In x (recVS ws) <->
        exists u, C.VSet.In (ReducedV.Orig u) ws /\ x = VW.Orig u.
    Proof.
      intros ws x; unfold recVS; rewrite SOvw.mem_filterMap; split.
      - intros [[u | z] [H E]]; [| discriminate E].
        injection E as <-; exists u; auto.
      - intros [u [H ->]]; exists (ReducedV.Orig u); auto.
    Qed.

    Lemma unmarked_recVS : forall ws, unmarked (recVS ws) = true.
    Proof.
      intro ws; apply Wide.VSet.for_all_spec'; intros y Hy.
      apply mem_recVS in Hy; destruct Hy as [u [_ ->]]; reflexivity.
    Qed.

    Lemma isRecS1b_true : forall e, isRecS1b e = true ->
        exists a b m ws, e = (grP g a b, (ReducedN.Intermediate a b m, ws)) /\
          RecD a b m.
    Proof.
      intros [[[? | a w | x1 x2 x3] [b | z1]] [[? | y1 y2 | a' b' m] ws]] H;
        cbn [isRecS1b] in H; try discriminate H.
      rewrite !andb_true_iff, GEqb.eqb_true_iff, NEqb.eqb_true_iff,
        VEqb.eqb_true_iff in H.
      destruct H as [[[-> ->] ->] H]; exists a, b, m, ws; split;
        [reflexivity | exact H].
    Qed.

    Lemma isRecS1b_grP : forall a b m ws, RecD a b m ->
        isRecS1b (grP g a b, (ReducedN.Intermediate a b m, ws)) = true.
    Proof.
      intros a b m ws H; unfold isRecS1b, grP.
      rewrite GEqb.eqb_refl, NEqb.eqb_refl, VEqb.eqb_refl; exact H.
    Qed.

    Lemma mem_mixed_real : forall x,
        Wide.PackageSet.In x (Wide.inst_real mixed) <->
        exists q, C.PackageSet.In q (C.inst_real I') /\ recNamedb q = false /\
          x = rdP q.
    Proof.
      intro x; cbn [mixed Wide.inst_real]; rewrite SOcw.mem_filterMap; split.
      - intros [q [Hq Hf]]; destruct (recNamedb q) eqn:E; [discriminate Hf |].
        injection Hf as <-; exists q; auto.
      - intros [q [Hq [E ->]]]; exists q; rewrite E; auto.
    Qed.

    Lemma mem_mixed_deps : forall p nm vs,
        Wide.Source.DependencyRel.In (p, (nm, vs)) (Wide.inst_deps mixed) <->
        (exists q k ws, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
           carriedb (q, (k, ws)) = true /\ p = rdP q /\ nm = NW.Carried k /\
           vs = carryVS ws) \/
        (exists a b m ws, C.DependencyRel.In
           (grP g a b, (ReducedN.Intermediate a b m, ws)) (C.inst_deps I') /\
           RecD a b m /\ p = origW a b /\ nm = NW.Orig m /\ vs = recVS ws).
    Proof.
      intros p nm vs; cbn [mixed Wide.inst_deps].
      rewrite Wide.Source.DependencyRel.union_spec, !SOcd.mem_filterMap.
      split.
      - intros [[[q [k ws]] [H E]] | [e [H E]]].
        + left; unfold carDep, carryDep in E; cbn [fst snd] in E.
          destruct (carriedb (q, (k, ws))) eqn:Ec; [| discriminate E].
          injection E; clear E; intros; subst; exists q, k, ws; auto.
        + right.
          assert (Hr : isRecS1b e = true).
          { destruct e as [[[? | a w | x1 x2 x3] [b | z1]]
                             [[? | y1 y2 | a' b' m] ws]];
              cbn [recDep] in E; try discriminate E.
            destruct (isRecS1b _); [reflexivity | discriminate E]. }
          destruct (isRecS1b_true e Hr) as (a & b & m & ws & -> & Hd).
          cbn [recDep grP] in E.
          match type of E with
          | context [isRecS1b ?x] =>
              replace (isRecS1b x) with true in E
                by (symmetry; exact (isRecS1b_grP a b m ws Hd))
          end.
          injection E; clear E; intros; subst.
          exists a, b, m, ws; repeat split; auto.
      - intros [(q & k & ws & H & Hc & -> & -> & ->) |
                (a & b & m & ws & H & Hr & -> & -> & ->)].
        + left; exists (q, (k, ws)); split; [exact H |].
          unfold carDep; rewrite Hc; reflexivity.
        + right; exists (grP g a b, (ReducedN.Intermediate a b m, ws)).
          split; [exact H |]; cbn [recDep grP].
          match goal with
          | |- context [isRecS1b ?x] =>
              replace (isRecS1b x) with true
                by (symmetry; exact (isRecS1b_grP a b m ws Hr))
          end.
          reflexivity.
    Qed.

    Lemma mem_mixed_peers : forall p nm vs,
        Wide.PeerDependencyRel.In (p, (nm, vs)) (Wide.inst_peers mixed) <->
        exists a b o u m ws, C.DependencyRel.In
          (itmP a b o u, (ReducedN.Intermediate a b m, ws)) (C.inst_deps I') /\
          C.PackageSet.In (itmP a b o u) (C.inst_real I') /\
          RecD a b o /\ RecD a b m /\ p = origW o u /\ nm = NW.Orig m /\
          vs = recVS ws.
    Proof.
      intros p nm vs; cbn [mixed Wide.inst_peers]; rewrite SOcp.mem_filterMap.
      split.
      - intros [e [H E]].
        destruct e as [[[? | x1 x2 | a b o] [u | z1]]
                         [[? | y1 y2 | a' b' m] ws]];
          cbn [recPeer] in E; try discriminate E.
        match type of E with
        | (if ?c then _ else _) = _ => destruct c eqn:Hb; [| discriminate E]
        end.
        injection E; clear E; intros; subst.
        rewrite !andb_true_iff, NEqb.eqb_true_iff, VEqb.eqb_true_iff,
          C.PackageSet.mem_spec in Hb.
        destruct Hb as [[[[-> ->] Hr] Ho] Hm].
        exists a, b, o, u, m, ws; repeat split; assumption.
      - intros (a & b & o & u & m & ws & H & Hr & Ho & Hm & -> & -> & ->).
        exists (itmP a b o u, (ReducedN.Intermediate a b m, ws)); split;
          [exact H |].
        unfold recPeer, itmP.
        match goal with
        | |- context [if ?c then _ else _] => replace c with true;
            [reflexivity |]
        end.
        symmetry; rewrite !andb_true_iff, NEqb.eqb_true_iff, VEqb.eqb_true_iff,
          C.PackageSet.mem_spec.
        repeat split; first [reflexivity | exact Hr | exact Ho | exact Hm].
    Qed.

    Lemma recSrc_rec : forall a b m ws,
        recSrc (origW a b, (NW.Orig m, recVS ws)) = Some (a, b, m).
    Proof.
      intros a b m ws; unfold recSrc, origW; rewrite unmarked_recVS.
      reflexivity.
    Qed.

    Lemma recognisedInt_mixed : forall a b m,
        recognisedInt mixed a b m = true <-> RecD a b m.
    Proof.
      intros a b m; unfold recognisedInt;
        rewrite Wide.Source.DependencyRel.exists_spec'; split.
      - intros [[p [nm vs]] [He Hb]]; apply mem_mixed_deps in He.
        destruct He as [(q & k & ws & _ & _ & -> & -> & ->) |
                        (a2 & b2 & m2 & ws & _ & Hr & -> & -> & ->)].
        + change (rdP q, (NW.Carried k, carryVS ws))
            with (carryDep rdP (q, (k, ws))) in Hb.
          rewrite recSrc_carryDep in Hb; discriminate Hb.
        + rewrite recSrc_rec in Hb.
          rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Hb.
          destruct Hb as [[-> ->] ->]; exact Hr.
      - intro Hr; destruct (RecD_S1 a b m Hr) as [ws H].
        exists (origW a b, (NW.Orig m, recVS ws)); split.
        + apply mem_mixed_deps; right; exists a, b, m, ws; auto.
        + rewrite recSrc_rec, !NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
    Qed.

    Lemma decodePkg_mixed : forall q,
        C.PackageSet.In q (C.inst_real I') ->
        decodePkg mixed q = if recNamedb q then None else Some (rdP q).
    Proof.
      intros [[? | n w | a b m] [v | z]] Hq; cbn [decodePkg recNamedb];
        [reflexivity | reflexivity | | | |].
      - change (granAt mixed v w) with (GEqb.eqb (g v) w); cbn [rdP].
        destruct (recNb n && GEqb.eqb w (g v)) eqn:En.
        + apply andb_true_iff in En; destruct En as [En Ew].
          apply GEqb.eqb_true_iff in Ew; subst w.
          rewrite GEqb.eqb_refl, andb_true_r.
          replace (Wide.PackageSet.mem (origW n v) (Wide.inst_real mixed))
            with true; [reflexivity |].
          symmetry; apply Wide.PackageSet.mem_spec, mem_mixed_real.
          exists (ReducedN.Granular n (g v), ReducedV.Orig v); split;
            [exact Hq |].
          split; [reflexivity | symmetry; apply rdP_gr; exact En].
        + destruct (Wide.PackageSet.mem (origW n v) (Wide.inst_real mixed) &&
                    GEqb.eqb (g v) w) eqn:E; [exfalso | reflexivity].
          apply andb_true_iff in E; destruct E as [E Ew].
          apply GEqb.eqb_true_iff in Ew; subst w.
          rewrite GEqb.eqb_refl, andb_true_r in En.
          apply Wide.PackageSet.mem_spec, mem_mixed_real in E.
          destruct E as [q [_ [_ E]]].
          pose proof (toCore_rdP q) as T; rewrite <- E in T.
          cbn [toCore origW granW] in T; injection T as <-.
          cbn [rdP] in E; rewrite GEqb.eqb_refl, andb_true_r, En in E.
          discriminate E.
      - reflexivity.
      - destruct (recDb a b m) eqn:E.
        + rewrite (proj2 (recognisedInt_mixed a b m) E); reflexivity.
        + destruct (recognisedInt mixed a b m) eqn:E';
            [apply recognisedInt_mixed in E'; unfold RecD in E'; congruence |].
          reflexivity.
      - destruct (recDb a b m) eqn:E.
        + rewrite (proj2 (recognisedInt_mixed a b m) E); reflexivity.
        + destruct (recognisedInt mixed a b m) eqn:E';
            [apply recognisedInt_mixed in E'; unfold RecD in E'; congruence |].
          reflexivity.
    Qed.

    (* At a fixed point, what is recognised has the reduction's shape. *)
    Lemma okN_noncand : forall n, ~ NS.In n candN -> okN n = true.
    Proof.
      intros n Hn; unfold okN; apply andb_true_iff; split.
      - apply C.PackageSet.for_all_spec'; intros [[? | n' w | a b m] y] Hq;
          cbn beta iota; [reflexivity | | reflexivity].
        destruct (NEqb.eqb n' n) eqn:E; [exfalso | reflexivity].
        apply NEqb.eqb_true_iff in E; subst n'; apply Hn.
        unfold candN; apply NS.union_spec; left; apply SOpn.mem_filterMap.
        exists (ReducedN.Granular n w, y); auto.
      - apply C.DependencyRel.for_all_spec';
          intros [p [[? | n' w | a b m] ws]] Hd;
          cbn beta iota; [reflexivity | | reflexivity].
        destruct (NEqb.eqb n' n) eqn:E; [exfalso | reflexivity].
        apply NEqb.eqb_true_iff in E; subst n'; apply Hn.
        unfold candN; apply NS.union_spec; right; apply SOdn.mem_filterMap.
        exists (p, (ReducedN.Granular n w, ws)); auto.
    Qed.

    Lemma fixed_okN : fixedb = true -> forall n, RecN n -> okN n = true.
    Proof.
      intros Hf n Hn; unfold fixedb in Hf; apply andb_true_iff in Hf.
      destruct Hf as [H1 _]; apply NS.is_empty_iff in H1.
      destruct (okN n) eqn:E; [reflexivity | exfalso].
      destruct (NS.mem n candN) eqn:Hc.
      - apply NS.mem_spec in Hc.
        assert (Hv : NS.In n violN).
        { unfold violN; apply NS.filter_spec'; split; [exact Hc |].
          unfold RecN in Hn; rewrite Hn, E; reflexivity. }
        rewrite H1 in Hv; exact (NS.empty_spec Hv).
      - rewrite okN_noncand in E; [discriminate E |].
        intro Hc'; apply NS.mem_spec in Hc'; congruence.
    Qed.

    Lemma fixed_okD : fixedb = true -> forall a b m, RecD a b m ->
        okD a b m = true.
    Proof.
      intros Hf a b m Hr; unfold fixedb in Hf; apply andb_true_iff in Hf.
      destruct Hf as [_ H2]; apply TS.is_empty_iff in H2.
      destruct (okD a b m) eqn:E; [reflexivity | exfalso].
      assert (Hin : TS.In (a, (b, m)) violD).
      { unfold violD; apply TS.filter_spec'; split.
        - destruct (RecD_S1 a b m Hr) as [ws H].
          unfold candD; apply SOdt.mem_filterMap.
          exists (grP g a b, (ReducedN.Intermediate a b m, ws)); split;
            [exact H |].
          unfold grP; cbn beta iota.
          rewrite GEqb.eqb_refl, NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
        - cbn [fst snd]; unfold RecD, recDb in Hr; apply andb_true_iff in Hr.
          destruct Hr as [_ Hx]; rewrite Hx, E; reflexivity. }
      rewrite H2 in Hin; exact (TS.empty_spec Hin).
    Qed.

    Lemma nameEqb_refl : forall a, nameEqb a a = true.
    Proof. intro a; apply nameEqb_iff; reflexivity. Qed.

    Lemma N1P : forall n, okN n = true -> forall w y,
        C.PackageSet.In (ReducedN.Granular n w, y) (C.inst_real I') ->
        exists v, y = ReducedV.Orig v /\ w = g v.
    Proof.
      intros n H w y Hq; unfold okN in H; apply andb_true_iff in H.
      destruct H as [H _]; unfold okN1 in H.
      rewrite C.PackageSet.for_all_spec' in H; specialize (H _ Hq).
      cbn beta iota in H; rewrite NEqb.eqb_refl in H; cbn [negb orb] in H.
      destruct y as [v | z]; [| discriminate H].
      apply GEqb.eqb_true_iff in H; exists v; auto.
    Qed.

    Lemma N2P : forall n, okN n = true -> forall p w ws,
        C.DependencyRel.In (p, (ReducedN.Granular n w, ws)) (C.inst_deps I') ->
        exists a b u, p = itmP a b n u /\ RecD a b n /\ w = g u /\
          ws = single u.
    Proof.
      intros n H p w ws Hd; unfold okN in H; apply andb_true_iff in H.
      destruct H as [_ H]; unfold okN2 in H.
      rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd).
      cbn beta iota in H; rewrite NEqb.eqb_refl in H; cbn [negb orb] in H.
      destruct p as [[? | x1 x2 | a b m] [u | z]]; cbn [isS2b] in H;
        try discriminate H.
      rewrite !andb_true_iff, NEqb.eqb_true_iff, GEqb.eqb_true_iff,
        vsEq_iff in H.
      destruct H as [[[-> Hr] ->] ->]; exists a, b, u; auto.
    Qed.

    Lemma okD_split : forall a b m, okD a b m = true ->
        RecN a /\ RecN m /\ okD2 a b m = true /\ okD2' a b m = true /\
        okD3 a b m = true /\ okD7 a b m = true /\ okD6 a b m = true.
    Proof. intros a b m H; unfold okD in H; rewrite !andb_true_iff in H; tauto.
    Qed.

    Lemma D1P : forall a b m, okD a b m = true -> RecN a /\ RecN m.
    Proof. intros a b m H; apply okD_split in H; tauto. Qed.

    Lemma D2P : forall a b m, okD a b m = true -> forall y,
        C.PackageSet.In (ReducedN.Intermediate a b m, y) (C.inst_real I') ->
        exists u, y = ReducedV.Orig u /\ forall k ws,
          C.DependencyRel.In (itmP a b m u, (k, ws)) (C.inst_deps I') ->
          (k = ReducedN.Granular m (g u) /\ ws = single u) \/
          (exists m', k = ReducedN.Intermediate a b m' /\ RecD a b m').
    Proof.
      intros a b m H y Hq; apply okD_split in H.
      destruct H as (_ & _ & H & _); unfold okD2 in H.
      rewrite C.PackageSet.for_all_spec' in H; specialize (H _ Hq).
      cbn beta iota in H; rewrite !NEqb.eqb_refl, VEqb.eqb_refl in H.
      cbn [negb andb orb] in H.
      destruct y as [u | z]; [| discriminate H].
      exists u; split; [reflexivity |]; intros k ws Hd.
      rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd).
      cbn beta iota in H; rewrite pkgEqb_refl in H; cbn [negb orb] in H.
      destruct k as [? | m' w | a' b' m']; cbn [intEdgeOKb] in H;
        [discriminate H | |]; rewrite !andb_true_iff in H.
      - rewrite NEqb.eqb_true_iff, GEqb.eqb_true_iff, vsEq_iff in H.
        destruct H as [[-> ->] ->]; left; auto.
      - rewrite NEqb.eqb_true_iff, VEqb.eqb_true_iff in H.
        destruct H as [[-> ->] Hr]; right; exists m'; auto.
    Qed.

    Lemma D2'P : forall a b m, okD a b m = true -> forall ws,
        C.DependencyRel.In (grP g a b, (ReducedN.Intermediate a b m, ws))
          (C.inst_deps I') ->
        forall x, C.VSet.In x ws -> exists u, x = ReducedV.Orig u /\
          C.PackageSet.In (itmP a b m u) (C.inst_real I') /\
          C.DependencyRel.In
            (itmP a b m u, (ReducedN.Granular m (g u), single u))
            (C.inst_deps I').
    Proof.
      intros a b m H ws Hd x Hx; apply okD_split in H.
      destruct H as (_ & _ & _ & H & _); unfold okD2' in H.
      rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd).
      cbn beta iota in H; rewrite pkgEqb_refl, nameEqb_refl in H.
      cbn [negb andb orb] in H.
      rewrite C.VSet.for_all_spec' in H; specialize (H _ Hx).
      destruct x as [u | z]; [| discriminate H].
      rewrite andb_true_iff, C.PackageSet.mem_spec in H.
      destruct H as [Hr Hs]; exists u; split;
        [reflexivity | split; [exact Hr |]].
      unfold hasS2b in Hs; apply C.DependencyRel.exists_spec' in Hs.
      destruct Hs as [[p [k ws']] [Hs Hb]]; cbn beta iota in Hb.
      rewrite !andb_true_iff, pkgEqb_iff, nameEqb_iff, vsEq_iff in Hb.
      destruct Hb as [[-> ->] ->]; exact Hs.
    Qed.

    Lemma D3P : forall a b m, okD a b m = true -> forall p ws,
        C.DependencyRel.In (p, (ReducedN.Intermediate a b m, ws))
          (C.inst_deps I') ->
        p = grP g a b \/ exists o u, p = itmP a b o u /\ RecD a b o.
    Proof.
      intros a b m H p ws Hd; apply okD_split in H.
      destruct H as (_ & _ & _ & _ & H & _); unfold okD3 in H.
      rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd).
      cbn beta iota in H; rewrite nameEqb_refl in H; cbn [negb orb] in H.
      apply orb_true_iff in H; destruct H as [H | H];
        [left; apply pkgEqb_iff; exact H | right].
      destruct p as [[? | x1 x2 | a' b' o] [u | z]]; try discriminate H.
      rewrite !andb_true_iff, NEqb.eqb_true_iff, VEqb.eqb_true_iff in H.
      destruct H as [[-> ->] Ho]; exists o, u; auto.
    Qed.

    Lemma D7P : forall a b m, okD a b m = true -> forall y,
        C.inst_root I' <> (ReducedN.Intermediate a b m, y).
    Proof.
      intros a b m H y E; apply okD_split in H.
      destruct H as (_ & _ & _ & _ & _ & H & _); unfold okD7 in H.
      rewrite E, !NEqb.eqb_refl, VEqb.eqb_refl in H; discriminate H.
    Qed.

    Lemma D6P : forall a b o, okD a b o = true -> forall u m ws,
        C.PackageSet.In (itmP a b o u) (C.inst_real I') ->
        C.DependencyRel.In (itmP a b o u, (ReducedN.Intermediate a b m, ws))
          (C.inst_deps I') ->
        RecD a b m -> forall a2 b2 ws1,
        C.DependencyRel.In (grP g a2 b2, (ReducedN.Intermediate a2 b2 o, ws1))
          (C.inst_deps I') ->
        C.VSet.In (ReducedV.Orig u) ws1 -> RecD a2 b2 o -> RecD a2 b2 m ->
        C.DependencyRel.In (itmP a2 b2 o u, (ReducedN.Intermediate a2 b2 m, ws))
          (C.inst_deps I').
    Proof.
      intros a b o H u m ws Hr Hd Hm a2 b2 ws1 Hd1 Hu Ho2 Hm2.
      apply okD_split in H; destruct H as (_ & _ & _ & _ & _ & _ & H).
      unfold okD6 in H; rewrite C.DependencyRel.for_all_spec' in H.
      specialize (H _ Hd); unfold itmP in H, Hr; cbn beta iota in H.
      unfold RecD in Hm, Ho2, Hm2.
      rewrite !NEqb.eqb_refl, !VEqb.eqb_refl, Hm,
        (proj2 (C.PackageSet.mem_spec _ _) Hr) in H.
      cbn [negb andb orb] in H.
      rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd1).
      unfold grP in H; cbn beta iota in H.
      rewrite GEqb.eqb_refl, !NEqb.eqb_refl, VEqb.eqb_refl, Ho2, Hm2,
        (proj2 (C.VSet.mem_spec _ _) Hu) in H.
      cbn [negb andb orb] in H.
      apply C.DependencyRel.exists_spec' in H.
      destruct H as [[p [k ws3]] [H Hb]]; cbn beta iota in Hb.
      rewrite !andb_true_iff, pkgEqb_iff, nameEqb_iff, vsEq_iff in Hb.
      destruct Hb as [[-> ->] ->]; exact H.
    Qed.

    Lemma rdP_name : fixedb = true -> forall k y1 y2,
        C.PackageSet.In (k, y1) (C.inst_real I') ->
        C.PackageSet.In (k, y2) (C.inst_real I') ->
        fst (rdP (k, y1)) = fst (rdP (k, y2)).
    Proof.
      intros Hf [? | n w | a b m] y1 y2 H1 H2;
        [reflexivity | | reflexivity].
      destruct (recNb n) eqn:En.
      - destruct (N1P n (fixed_okN Hf n En) w y1 H1) as [v1 [-> E1]].
        destruct (N1P n (fixed_okN Hf n En) w y2 H2) as [v2 [-> E2]].
        cbn [rdP]; rewrite En, (proj2 (GEqb.eqb_true_iff _ _) E1),
          (proj2 (GEqb.eqb_true_iff _ _) E2); reflexivity.
      - destruct y1, y2; cbn [rdP]; rewrite ?En; reflexivity.
    Qed.

    Theorem mixed_sound : fixedb = true -> K.Sound mixed I'.
    Proof.
      intros Hfix [Sw pi] H.
      change (Wide.IsResolution mixed Sw pi) in H.
      change (C.IsResolution I' (encodeW' mixed Sw pi)).
      destruct H as [[Hsub Hroot Hpc Hpf Hvg Hps] Hpeer].
      cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
           Wide.Concurrent.inst_gran Wide.Concurrent.inst_root]
        in Hsub, Hroot, Hpc, Hvg.
      pose proof (fixed_okN Hfix) as HN; pose proof (fixed_okD Hfix) as HD.
      assert (HS : forall x, Wide.PackageSet.In x Sw -> exists q,
                C.PackageSet.In q (C.inst_real I') /\ recNamedb q = false /\
                x = rdP q) by (intros x Hx; apply mem_mixed_real, Hsub, Hx).
      assert (Henc : forall q', C.PackageSet.In q' (encodeW' mixed Sw pi) <->
        (exists p, Wide.PackageSet.In p Sw /\ toCore (granW g) p = Some q') \/
        (exists a b m u ws, q' = itmP a b m u /\ RecD a b m /\
           C.DependencyRel.In (grP g a b, (ReducedN.Intermediate a b m, ws))
             (C.inst_deps I') /\
           C.VSet.In (ReducedV.Orig u) ws /\
           Wide.PackageSet.In (origW a b) Sw /\
           Wide.PackageSet.In (NW.Orig m, VW.Orig u) Sw /\
           Wide.ParentRel.In ((NW.Orig m, VW.Orig u), origW a b) pi)).
      { intro q'; unfold encodeW'.
        rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap.
        split.
        - intros [H | [[p [nm vs]] [He Hq]]]; [left; exact H | right].
          apply mem_mixed_deps in He.
          destruct He as [(q & k & ws & _ & _ & -> & -> & ->) |
                          (a & b & m & ws & Hd & Hr & -> & -> & ->)].
          + change (rdP q, (NW.Carried k, carryVS ws)) with
              (carryDep rdP (q, (k, ws))) in Hq.
            unfold intermediatesW in Hq; rewrite recSrc_carryDep in Hq.
            destruct (C.PackageSet.empty_spec Hq).
          + unfold intermediatesW in Hq; rewrite recSrc_rec in Hq.
            cbn [fst snd] in Hq.
            destruct (Wide.PackageSet.mem (origW a b) Sw) eqn:Ho;
              [| destruct (C.PackageSet.empty_spec Hq)].
            apply SOvc.mem_filterMap in Hq; destruct Hq as [y [Hy Hf]].
            apply mem_recVS in Hy; destruct Hy as [u [Hu ->]].
            cbv beta iota in Hf.
            match type of Hf with
            | (if ?c then _ else _) = _ => destruct c eqn:Hb;
                [| discriminate Hf]
            end.
            injection Hf as <-.
            rewrite andb_true_iff, Wide.PackageSet.mem_spec,
              Wide.ParentRel.mem_spec
              in Hb.
            destruct Hb as [Hm Hpi]; apply Wide.PackageSet.mem_spec in Ho.
            exists a, b, m, u, ws; repeat split; assumption.
        - intros [H | (a & b & m & u & ws & -> & Hr & Hd & Hu & Ho & Hm & Hpi)];
            [left; exact H | right].
          exists (origW a b, (NW.Orig m, recVS ws)); split;
            [apply mem_mixed_deps; right; exists a, b, m, ws; auto |].
          unfold intermediatesW; rewrite recSrc_rec; cbn [fst snd].
          rewrite (proj2 (Wide.PackageSet.mem_spec _ _) Ho).
          apply SOvc.mem_filterMap; exists (VW.Orig u); split;
            [apply mem_recVS; exists u; auto |].
          cbv beta iota.
          match goal with
          | |- context [if ?c then _ else _] => replace c with true;
              [reflexivity |]
          end.
          symmetry; apply andb_true_iff; split;
            [apply Wide.PackageSet.mem_spec; exact Hm
            | apply Wide.ParentRel.mem_spec; exact Hpi]. }
      assert (Hback : forall p q, Wide.PackageSet.In p Sw ->
                toCore (granW g) p = Some q ->
                C.PackageSet.In q (C.inst_real I') /\ recNamedb q = false /\
                p = rdP q).
      { intros p q Hp Ht; destruct (HS p Hp) as [q0 [H0 [E0 ->]]].
        rewrite toCore_rdP in Ht; injection Ht as <-; auto. }
      constructor.
      - intros q' Hq'; apply Henc in Hq'.
        destruct Hq' as [[p [Hp Ht]] |
                         (a & b & m & u & ws & -> & Hr & Hd & Hu & _)].
        + exact (proj1 (Hback _ _ Hp Ht)).
        + destruct (D2'P a b m (HD a b m Hr) ws Hd _ Hu) as [u' [Eu [Hreal _]]].
          injection Eu as <-; exact Hreal.
      - apply Henc; left; exists (rdP (C.inst_root I')); split;
          [exact Hroot | apply toCore_rdP].
      - intros q' Hq' k ws Hd; apply Henc in Hq'.
        destruct Hq' as [[p [Hp Ht]] |
                         (a & b & m & u & ws0 & -> & Hr & Hd0 & Hu & Ho & Hm
                          & Hpi)].
        + destruct (Hback _ _ Hp Ht) as [Hq [Hn ->]].
          destruct (carriedb (q', (k, ws))) eqn:Hc.
          * destruct (Hpc (rdP q') Hp (NW.Carried k) (carryVS ws))
              as [y [Hy [HyS _]]];
              [apply mem_mixed_deps; left; exists q', k, ws; auto |].
            apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
            exists y'; split; [exact Hy' |].
            apply Henc; left; exists (NW.Carried k, VW.Carried y'); split;
              [exact HyS | reflexivity].
          * unfold carriedb in Hc; cbn [fst] in Hc; rewrite Hn in Hc.
            cbn [negb andb] in Hc; apply negb_false_iff in Hc.
            destruct (isRecS1b_true _ Hc) as (a & b & m & ws' & E & Hr).
            injection E as -> -> ->.
            destruct (D1P _ _ _ (HD a b m Hr)) as [Ha _].
            unfold grP in Hp; rewrite (rdP_gr _ _ Ha) in Hp.
            destruct (Hpc (origW a b) Hp (NW.Orig m) (recVS ws'))
              as [x [Hx [HxS Hpx]]];
              [apply mem_mixed_deps; right; exists a, b, m, ws'; auto |].
            apply mem_recVS in Hx; destruct Hx as [u [Hu ->]].
            exists (ReducedV.Orig u); split; [exact Hu |].
            apply Henc; right; exists a, b, m, u, ws'; repeat split; assumption.
        + destruct (D2'P a b m (HD a b m Hr) ws0 Hd0 _ Hu)
            as [u' [Eu [Hreal _]]]; injection Eu as <-.
          destruct (D2P a b m (HD a b m Hr) (ReducedV.Orig u) Hreal)
            as [u' [Eu Hedges]]; injection Eu as <-.
          destruct (Hedges k ws Hd) as [[-> ->] | [m' [-> Hr']]].
          * exists (ReducedV.Orig u); split;
              [apply C.VSet.singleton_spec; reflexivity |].
            apply Henc; left; exists (NW.Orig m, VW.Orig u); split;
              [exact Hm | reflexivity].
          * destruct (RecD_S1 a b m' Hr') as [ws' Hd'].
            destruct (Hpc (origW a b) Ho (NW.Orig m') (recVS ws'))
              as [x [Hx [HxS Hpx]]];
              [apply mem_mixed_deps; right; exists a, b, m', ws'; auto |].
            apply mem_recVS in Hx; destruct Hx as [w [Hw ->]].
            assert (Hpe : Wide.VSet.In (VW.Orig w) (recVS ws)).
            { refine (Hpeer (NW.Orig m, VW.Orig u) Hm (NW.Orig m') (recVS ws) _
                        (origW a b) Hpi (recVS ws') _ (VW.Orig w) _
                        Hpx).
              - apply mem_mixed_peers; exists a, b, m, u, m', ws.
                repeat split; assumption.
              - apply mem_mixed_deps; right; exists a, b, m', ws'; auto.
              - apply mem_recVS; exists w; auto. }
            apply mem_recVS in Hpe; destruct Hpe as [w' [Hw' E]].
            injection E as <-.
            exists (ReducedV.Orig w); split; [exact Hw' |].
            apply Henc; right; exists a, b, m', w, ws'; repeat split;
              assumption.
      - intros k y1 y2 H1 H2; apply Henc in H1, H2.
        destruct H1 as [[p1 [Hp1 Ht1]] |
                        (a & b & m & u & ws & E1 & Hr & _ & _ & Ho & _ & Hpi1)];
          destruct H2 as [[p2 [Hp2 Ht2]] |
                          (a' & b' & m' & u' & ws' & E2 & Hr' & _ & _ & Ho' & _
                           & Hpi2)].
        + destruct (Hback _ _ Hp1 Ht1) as [R1 [_ E1]].
          destruct (Hback _ _ Hp2 Ht2) as [R2 [_ E2]].
          destruct (PD.Concurrent.Reduction.ReducedV_OT.eq_dec y1 y2)
            as [E | Ne]; [exact E | exfalso].
          pose proof (rdP_name Hfix k y1 y2 R1 R2) as En.
          destruct p1 as [nm z1], p2 as [nm' z2].
          rewrite <- E1, <- E2 in En; cbn [fst] in En; subst nm'.
          apply (Hvg nm z1 z2 Hp1 Hp2).
          * intros ->; apply Ne; rewrite E1 in E2; apply rdP_inj in E2.
            injection E2 as ->; reflexivity.
          * exact (toCore_gran _ _ _ _ _ _ _ Ht1 Ht2).
        + exfalso; destruct (Hback _ _ Hp1 Ht1) as [_ [Hn _]].
          unfold itmP in E2; injection E2 as -> ->.
          cbn [recNamedb] in Hn; unfold RecD in Hr'; congruence.
        + exfalso; destruct (Hback _ _ Hp2 Ht2) as [_ [Hn _]].
          unfold itmP in E1; injection E1 as -> ->.
          cbn [recNamedb] in Hn; unfold RecD in Hr; congruence.
        + unfold itmP in E1, E2; injection E1 as -> ->.
          injection E2; clear E2; intros; subst.
          pose proof (Hpf _ _ _ _ Hpi1 Hpi2) as E.
          injection E; clear E; intros; subst; reflexivity.
    Qed.

    Theorem mixed_complete : fixedb = true -> K.Complete mixed I'.
    Proof.
      intros Hfix S' HS'; pose proof HS' as [Hsub Hroot Hdep Huniq].
      change (Wide.IsResolution mixed (decodeSetW mixed S')
                (decodeParW mixed S')).
      pose proof (fixed_okN Hfix) as HN; pose proof (fixed_okD Hfix) as HD.
      assert (Hdec : forall x, Wide.PackageSet.In x (decodeSetW mixed S') <->
                exists q, C.PackageSet.In q S' /\ recNamedb q = false /\
                  x = rdP q).
      { intro x; unfold decodeSetW; rewrite SOcw.mem_filterMap; split.
        - intros [q [Hq Hd]]; rewrite (decodePkg_mixed q (Hsub _ Hq)) in Hd.
          destruct (recNamedb q) eqn:E; [discriminate Hd |].
          injection Hd as <-; exists q; auto.
        - intros [q [Hq [E ->]]]; exists q; split; [exact Hq |].
          rewrite (decodePkg_mixed q (Hsub _ Hq)), E; reflexivity. }
      assert (Hback : forall x q, Wide.PackageSet.In x (decodeSetW mixed S') ->
                toCore (granW g) x = Some q ->
                C.PackageSet.In q S' /\ recNamedb q = false /\ x = rdP q).
      { intros x q Hx Ht; apply Hdec in Hx; destruct Hx as [q0 [H0 [E0 ->]]].
        rewrite toCore_rdP in Ht; injection Ht as <-; auto. }
      assert (Hchild : forall a b m u ws, RecD a b m ->
                C.DependencyRel.In
                  (grP g a b, (ReducedN.Intermediate a b m, ws))
                  (C.inst_deps I') ->
                C.VSet.In (ReducedV.Orig u) ws ->
                C.PackageSet.In (itmP a b m u) S' ->
                Wide.PackageSet.In (NW.Orig m, VW.Orig u)
                  (decodeSetW mixed S')).
      { intros a b m u ws Hr Hd Hu Hi.
        destruct (D2'P a b m (HD a b m Hr) ws Hd _ Hu) as [u' [Eu [_ Hs2]]].
        injection Eu as <-.
        destruct (Hdep _ Hi _ _ Hs2) as [y [Hy HyS]].
        unfold single in Hy; apply C.VSet.singleton_spec in Hy; subst y.
        destruct (D1P _ _ _ (HD a b m Hr)) as [_ Hm].
        apply Hdec; exists (ReducedN.Granular m (g u), ReducedV.Orig u).
        split; [exact HyS |]; split; [reflexivity |].
        symmetry; apply rdP_gr; exact Hm. }
      assert (Hpar : forall c, Wide.ParentRel.In c (decodeParW mixed S') <->
        (exists q k ws y, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
           carriedb (q, (k, ws)) = true /\ C.VSet.In y ws /\
           Wide.PackageSet.In (rdP q) (decodeSetW mixed S') /\
           Wide.PackageSet.In (NW.Carried k, VW.Carried y)
             (decodeSetW mixed S') /\
           c = ((NW.Carried k, VW.Carried y), rdP q)) \/
        (exists a b m ws u, C.DependencyRel.In
           (grP g a b, (ReducedN.Intermediate a b m, ws)) (C.inst_deps I') /\
           RecD a b m /\ C.VSet.In (ReducedV.Orig u) ws /\
           Wide.PackageSet.In (origW a b) (decodeSetW mixed S') /\
           C.PackageSet.In (itmP a b m u) S' /\
           c = ((NW.Orig m, VW.Orig u), origW a b))).
      { intro c; unfold decodeParW; rewrite SOdq.mem_unionMap; split.
        - intros [[p [nm vs]] [He Hc]]; apply mem_mixed_deps in He.
          destruct He as [(q & k & ws & Hd & Hcar & -> & -> & ->) |
                          (a & b & m & ws & Hd & Hr & -> & -> & ->)].
          + left; unfold parentsOf in Hc; apply SOvq.mem_filterMap_if in Hc.
            destruct Hc as [y [Hy [Hb ->]]]; cbn [fst snd] in Hy, Hb |- *.
            apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
            unfold parentOK in Hb; cbn [fst snd] in Hb.
            change (rdP q, (NW.Carried k, carryVS ws)) with
              (carryDep rdP (q, (k, ws))) in Hb.
            rewrite recSrc_carryDep in Hb; cbn [fst snd] in Hb.
            rewrite andb_true_iff, !Wide.PackageSet.mem_spec in Hb.
            destruct Hb as [Hq Hk]; exists q, k, ws, y'; repeat split;
              assumption.
          + right; unfold parentsOf in Hc; apply SOvq.mem_filterMap_if in Hc.
            destruct Hc as [y [Hy [Hb ->]]]; cbn [fst snd] in Hy, Hb |- *.
            apply mem_recVS in Hy; destruct Hy as [u [Hu ->]].
            unfold parentOK in Hb; cbn [fst snd] in Hb.
            rewrite recSrc_rec in Hb; cbn [fst snd] in Hb.
            rewrite andb_true_iff, Wide.PackageSet.mem_spec,
              C.PackageSet.mem_spec
              in Hb.
            destruct Hb as [Ho Hi]; exists a, b, m, ws, u; repeat split;
              assumption.
        - intros [(q & k & ws & y & Hd & Hcar & Hy & Hq & Hk & ->) |
                  (a & b & m & ws & u & Hd & Hr & Hu & Ho & Hi & ->)].
          + exists (rdP q, (NW.Carried k, carryVS ws)); split;
              [apply mem_mixed_deps; left; exists q, k, ws; auto |].
            unfold parentsOf; apply SOvq.mem_filterMap_if.
            exists (VW.Carried y); cbn [fst snd]; split;
              [apply mem_carryVS; exists y; auto |].
            split; [| reflexivity].
            unfold parentOK; cbn [fst snd].
            change (rdP q, (NW.Carried k, carryVS ws)) with
              (carryDep rdP (q, (k, ws))).
            rewrite recSrc_carryDep; cbn [fst snd].
            rewrite andb_true_iff, !Wide.PackageSet.mem_spec; auto.
          + exists (origW a b, (NW.Orig m, recVS ws)); split;
              [apply mem_mixed_deps; right; exists a, b, m, ws; auto |].
            unfold parentsOf; apply SOvq.mem_filterMap_if.
            exists (VW.Orig u); cbn [fst snd]; split;
              [apply mem_recVS; exists u; auto |].
            split; [| reflexivity].
            unfold parentOK; cbn [fst snd]; rewrite recSrc_rec; cbn [fst snd].
            rewrite andb_true_iff, Wide.PackageSet.mem_spec,
              C.PackageSet.mem_spec.
            auto. }
      assert (Htgt : forall q k ws y,
                C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') ->
                carriedb (q, (k, ws)) = true -> C.PackageSet.In (k, y) S' ->
                Wide.PackageSet.In (NW.Carried k, VW.Carried y)
                  (decodeSetW mixed S')).
      { intros q k ws y Hd Hc Hy; unfold carriedb in Hc; cbn [fst] in Hc.
        apply andb_true_iff in Hc; destruct Hc as [Hn Hs].
        apply negb_true_iff in Hn, Hs.
        apply Hdec; exists (k, y); split; [exact Hy |].
        destruct k as [? | n w | a b m].
        - split; [reflexivity | destruct y; reflexivity].
        - destruct (recNb n) eqn:En.
          + exfalso.
            destruct (N2P n (HN n En) q w ws Hd) as (a & b & u & -> & Hr & _).
            cbn [recNamedb itmP] in Hn; unfold RecD in Hr; congruence.
          + split; [reflexivity |].
            destruct y as [v | z]; cbn [rdP]; rewrite ?En; reflexivity.
        - destruct (recDb a b m) eqn:Er.
          + exfalso.
            destruct (D3P a b m (HD a b m Er) q ws Hd)
              as [-> | (o & u & -> & Ho)].
            * exact (diff_false_true
                       (eq_trans (eq_sym Hs) (isRecS1b_grP a b m ws Er))).
            * cbn [recNamedb itmP] in Hn; unfold RecD in Ho; congruence.
          + split; [cbn [recNamedb]; exact Er | reflexivity]. }
      constructor; [constructor |];
        cbn [Wide.Concurrent.inst_real Wide.Concurrent.inst_deps
             Wide.Concurrent.inst_gran Wide.Concurrent.inst_root].
      - intros x Hx; apply Hdec in Hx; destruct Hx as [q [Hq [E ->]]].
        apply mem_mixed_real; exists q; auto.
      - apply Hdec; exists (C.inst_root I'); split; [exact Hroot |].
        split; [| reflexivity].
        destruct (recNamedb (C.inst_root I')) eqn:E; [exfalso | reflexivity].
        apply recNamedb_true in E; destruct E as (a & b & m & y & E & Hr).
        exact (D7P a b m (HD a b m Hr) y E).
      - intros x Hx nm vs Hd; apply Hdec in Hx; destruct Hx as [q [Hq [Hn ->]]].
        apply mem_mixed_deps in Hd.
        destruct Hd as [(q' & k & ws & Hd & Hc & E & -> & ->) |
                        (a & b & m & ws & Hd & Hr & E & -> & ->)].
        + apply rdP_inj in E; subst q'.
          destruct (Hdep _ Hq _ _ Hd) as [y [Hy HyS]].
          pose proof (Htgt q k ws y Hd Hc HyS) as Hk.
          exists (VW.Carried y); split; [apply mem_carryVS; exists y; auto |].
          split; [exact Hk |].
          apply Hpar; left; exists q, k, ws, y; repeat split; try assumption;
            try reflexivity.
          apply Hdec; exists q; auto.
        + pose proof (toCore_rdP q) as T; rewrite E in T.
          cbn [toCore origW] in T; injection T as <-.
          destruct (Hdep _ Hq _ _ Hd) as [x [Hx HxS]].
          destruct (D2'P a b m (HD a b m Hr) ws Hd x Hx) as [u [-> _]].
          exists (VW.Orig u); split; [apply mem_recVS; exists u; auto |].
          split; [exact (Hchild a b m u ws Hr Hd Hx HxS) |].
          apply Hpar; right; exists a, b, m, ws, u.
          split; [exact Hd |]; split; [exact Hr |]; split; [exact Hx |].
          split; [| split; [exact HxS | rewrite E; reflexivity]].
          apply Hdec; exists (ReducedN.Granular a (g b), ReducedV.Orig b).
          split; [exact Hq | split; [exact Hn | symmetry; exact E]].
      - intros nm z1 z2 P H1 H2; apply Hpar in H1, H2.
        destruct H1 as [(q1 & k1 & ws1 & y1 & _ & _ & _ & _ & Hk1 & E1) |
                        (a1 & b1 & m1 & ws1 & u1 & _ & _ & _ & _ & Hi1 & E1)];
          destruct H2 as [(q2 & k2 & ws2 & y2 & _ & _ & _ & _ & Hk2 & E2) |
                          (a2 & b2 & m2 & ws2 & u2 & _ & _ & _ & _ & Hi2 & E2)];
          injection E1; clear E1; intros; subst;
          first [discriminate E2 | injection E2; clear E2; intros; subst].
        + apply f_equal; eapply Huniq;
            [exact (proj1 (Hback _ _ Hk1 eq_refl))
            | exact (proj1 (Hback _ _ Hk2 eq_refl))].
        + pose proof (Huniq _ _ _ Hi1 Hi2) as Eu; injection Eu as Eu.
          subst; reflexivity.
      - intros nm z1 z2 H1 H2 Hne Eg.
        destruct (toCore (granW g) (nm, z1)) as [q1 |] eqn:T1;
          [| apply Hdec in H1; destruct H1 as [q [_ [_ E]]];
             rewrite E, toCore_rdP in T1; discriminate T1].
        destruct (toCore (granW g) (nm, z2)) as [q2 |] eqn:T2;
          [| apply Hdec in H2; destruct H2 as [q [_ [_ E]]];
             rewrite E, toCore_rdP in T2; discriminate T2].
        pose proof (toCore_name _ _ _ _ _ _ T1 T2 Eg) as En.
        destruct (Hback _ _ H1 T1) as [S1 [_ E1]].
        destruct (Hback _ _ H2 T2) as [S2 [_ E2]].
        destruct q1 as [k b1], q2 as [k' b2]; cbn [fst] in En; subst k'.
        pose proof (Huniq _ _ _ S1 S2) as ->.
        apply Hne; assert (E : (nm, z1) = (nm, z2)) by congruence.
        injection E as ->; reflexivity.
      - intros c p H; apply Hpar in H.
        destruct H as [(q & k & ws & y & _ & _ & _ & Hq & Hk & E) |
                       (a & b & m & ws & u & Hd & Hr & Hu & Ho & Hi & E)];
          injection E as -> ->; split; auto.
        exact (Hchild a b m u ws Hr Hd Hu Hi).
      - intros p Hp nm vs Hth q Hq us Hd v Hv Hpv.
        apply mem_mixed_peers in Hth.
        destruct Hth as (a0 & b0 & o & u & m & ws & Hd0 & Hr0 & Ho0 & Hm0 & ->
                         & -> & ->).
        apply Hpar in Hq.
        destruct Hq as [(q1 & k & ws1 & y & _ & _ & _ & _ & _ & E) |
                        (a & b & o' & ws1 & u' & Hd1 & Ho & Hu & Hq & Hi & E)];
          [unfold origW in E; discriminate E |].
        pose proof (f_equal snd E) as F2; cbn [fst snd] in F2; subst q.
        pose proof (f_equal fst E) as F1; cbn [fst snd] in F1; clear E.
        unfold origW in F1; injection F1; clear F1; intros; subst o' u'.
        apply mem_mixed_deps in Hd.
        destruct Hd as [(q2 & k & ws2 & _ & _ & E2 & Em & _) |
                        (a2 & b2 & m2 & ws2 & Hd2 & Hr2 & E2 & Em & ->)];
          [discriminate Em |].
        unfold origW in E2; injection E2; clear E2; intros; subst a2 b2.
        injection Em; clear Em; intros; subst m2.
        apply mem_recVS in Hv; destruct Hv as [w [Hw ->]].
        apply Hpar in Hpv.
        destruct Hpv as [(q3 & k & ws3 & y & _ & _ & _ & _ & _ & E3) |
                         (a3 & b3 & m3 & ws3 & w' & _ & _ & _ & _ & Hi3 & E3)];
          [discriminate E3 |].
        unfold origW in E3; injection E3; clear E3; intros; subst m3 w' a3 b3.
        pose proof (D6P a0 b0 o (HD a0 b0 o Ho0) u m ws Hr0 Hd0 Hm0 a b ws1
                      Hd1 Hu Ho Hr2) as H6.
        destruct (Hdep _ Hi _ _ H6) as [x [Hx HxS]].
        pose proof (Huniq _ _ _ HxS Hi3) as Ex; subst x.
        apply mem_recVS; exists w; auto.
    Qed.

    (* The recogniser's conditions as conditions on I', each way. *)
    Lemma okN1_spec : forall n, okN1 n = true <->
        forall w y, C.PackageSet.In (ReducedN.Granular n w, y)
          (C.inst_real I') ->
          exists v, y = ReducedV.Orig v /\ w = g v.
    Proof.
      intro n; unfold okN1; rewrite C.PackageSet.for_all_spec'; split.
      - intros H w y Hq; specialize (H _ Hq).
        cbn beta iota in H; rewrite NEqb.eqb_refl in H; cbn [negb orb] in H.
        destruct y as [v | z]; [| discriminate H].
        apply GEqb.eqb_true_iff in H; exists v; auto.
      - intros H [[? | n' w | a b m] y] Hq; cbn beta iota;
          [reflexivity | | reflexivity].
        destruct (NEqb.eqb n' n) eqn:E; [| reflexivity].
        apply NEqb.eqb_true_iff in E; subst n'; cbn [negb orb].
        destruct (H w y Hq) as [v [-> ->]]; apply GEqb.eqb_refl.
    Qed.

    Lemma okN2_spec : forall n, okN2 n = true <->
        forall p w ws,
          C.DependencyRel.In (p, (ReducedN.Granular n w, ws))
            (C.inst_deps I') ->
          exists a b u, p = itmP a b n u /\ RecD a b n /\ w = g u /\
            ws = single u.
    Proof.
      intro n; unfold okN2; rewrite C.DependencyRel.for_all_spec'; split.
      - intros H p w ws Hd; specialize (H _ Hd).
        cbn beta iota in H; rewrite NEqb.eqb_refl in H; cbn [negb orb] in H.
        destruct p as [[? | x1 x2 | a b m] [u | z]]; cbn [isS2b] in H;
          try discriminate H.
        rewrite !andb_true_iff, NEqb.eqb_true_iff, GEqb.eqb_true_iff,
          vsEq_iff in H.
        destruct H as [[[-> Hr] ->] ->]; exists a, b, u; auto.
      - intros H [p [[? | n' w | a b m] ws]] Hd; cbn beta iota;
          [reflexivity | | reflexivity].
        destruct (NEqb.eqb n' n) eqn:E; [| reflexivity].
        apply NEqb.eqb_true_iff in E; subst n'; cbn [negb orb].
        destruct (H p w ws Hd) as (a & b & u & -> & Hr & -> & ->).
        unfold itmP; cbn [isS2b].
        rewrite NEqb.eqb_refl, GEqb.eqb_refl; unfold RecD in Hr; rewrite Hr.
        apply vsEq_iff; reflexivity.
    Qed.

    Lemma okD2_spec : forall a b m, okD2 a b m = true <->
        forall y,
          C.PackageSet.In (ReducedN.Intermediate a b m, y) (C.inst_real I') ->
          exists u, y = ReducedV.Orig u /\ forall k ws,
            C.DependencyRel.In (itmP a b m u, (k, ws)) (C.inst_deps I') ->
            (k = ReducedN.Granular m (g u) /\ ws = single u) \/
            (exists m', k = ReducedN.Intermediate a b m' /\ RecD a b m').
    Proof.
      intros a b m; split.
      - intros H y Hq; unfold okD2 in H.
        rewrite C.PackageSet.for_all_spec' in H; specialize (H _ Hq).
        cbn beta iota in H; rewrite !NEqb.eqb_refl, VEqb.eqb_refl in H.
        cbn [negb andb orb] in H.
        destruct y as [u | z]; [| discriminate H].
        exists u; split; [reflexivity |]; intros k ws Hd.
        rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd).
        cbn beta iota in H; rewrite pkgEqb_refl in H; cbn [negb orb] in H.
        destruct k as [? | m' w | a' b' m']; cbn [intEdgeOKb] in H;
          [discriminate H | |]; rewrite !andb_true_iff in H.
        + rewrite NEqb.eqb_true_iff, GEqb.eqb_true_iff, vsEq_iff in H.
          destruct H as [[-> ->] ->]; left; auto.
        + rewrite NEqb.eqb_true_iff, VEqb.eqb_true_iff in H.
          destruct H as [[-> ->] Hr]; right; exists m'; auto.
      - intro H; unfold okD2; apply C.PackageSet.for_all_spec'.
        intros [[? | n w | a' b' m'] y] Hq; cbn beta iota;
          [reflexivity | reflexivity |].
        destruct (NEqb.eqb a' a && VEqb.eqb b' b && NEqb.eqb m' m) eqn:E;
          [| reflexivity].
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in E.
        destruct E as [[-> ->] ->]; cbn [negb orb].
        destruct (H y Hq) as [u [-> Hk]].
        apply C.DependencyRel.for_all_spec'; intros [p [k ws]] Hd.
        cbn beta iota.
        destruct (pkgEqb p (itmP a b m u)) eqn:Ep; [| reflexivity].
        apply pkgEqb_iff in Ep; subst p; cbn [negb orb].
        destruct (Hk k ws Hd) as [[-> ->] | [m'' [-> Hr]]]; cbn [intEdgeOKb].
        + rewrite NEqb.eqb_refl, GEqb.eqb_refl; cbn [andb].
          apply vsEq_iff; reflexivity.
        + rewrite NEqb.eqb_refl, VEqb.eqb_refl; exact Hr.
    Qed.

    Lemma okD2'_spec : forall a b m, okD2' a b m = true <->
        forall ws,
          C.DependencyRel.In (grP g a b, (ReducedN.Intermediate a b m, ws))
            (C.inst_deps I') ->
          forall x, C.VSet.In x ws -> exists u, x = ReducedV.Orig u /\
            C.PackageSet.In (itmP a b m u) (C.inst_real I') /\
            C.DependencyRel.In
              (itmP a b m u, (ReducedN.Granular m (g u), single u))
              (C.inst_deps I').
    Proof.
      intros a b m; unfold okD2'; rewrite C.DependencyRel.for_all_spec'.
      split.
      - intros H ws Hd x Hx; specialize (H _ Hd).
        cbn beta iota in H; rewrite pkgEqb_refl, nameEqb_refl in H.
        cbn [negb andb orb] in H.
        rewrite C.VSet.for_all_spec' in H; specialize (H _ Hx).
        destruct x as [u | z]; [| discriminate H].
        rewrite andb_true_iff, C.PackageSet.mem_spec in H.
        destruct H as [Hr Hs]; exists u; split;
          [reflexivity | split; [exact Hr |]].
        unfold hasS2b in Hs; apply C.DependencyRel.exists_spec' in Hs.
        destruct Hs as [[p [k ws']] [Hs Hb]]; cbn beta iota in Hb.
        rewrite !andb_true_iff, pkgEqb_iff, nameEqb_iff, vsEq_iff in Hb.
        destruct Hb as [[-> ->] ->]; exact Hs.
      - intros H [p [k ws]] Hd; cbn beta iota.
        destruct (pkgEqb p (grP g a b)
                  && nameEqb k (ReducedN.Intermediate a b m))
          eqn:E; [| reflexivity].
        rewrite andb_true_iff, pkgEqb_iff, nameEqb_iff in E.
        destruct E as [-> ->]; cbn [negb orb].
        apply C.VSet.for_all_spec'; intros x Hx.
        destruct (H ws Hd x Hx) as (u & -> & Hr & Hs).
        rewrite andb_true_iff, C.PackageSet.mem_spec; split; [exact Hr |].
        unfold hasS2b; apply C.DependencyRel.exists_spec'.
        exists (itmP a b m u, (ReducedN.Granular m (g u), single u)); split;
          [exact Hs |]; cbn beta iota.
        rewrite pkgEqb_refl, nameEqb_refl; cbn [andb].
        apply vsEq_iff; reflexivity.
    Qed.

    Lemma okD3_spec : forall a b m, okD3 a b m = true <->
        forall p ws,
          C.DependencyRel.In (p, (ReducedN.Intermediate a b m, ws))
            (C.inst_deps I') ->
          p = grP g a b \/ exists o u, p = itmP a b o u /\ RecD a b o.
    Proof.
      intros a b m; unfold okD3; rewrite C.DependencyRel.for_all_spec'.
      split.
      - intros H p ws Hd; specialize (H _ Hd).
        cbn beta iota in H; rewrite nameEqb_refl in H; cbn [negb orb] in H.
        apply orb_true_iff in H; destruct H as [H | H];
          [left; apply pkgEqb_iff; exact H | right].
        destruct p as [[? | x1 x2 | a' b' o] [u | z]]; try discriminate H.
        rewrite !andb_true_iff, NEqb.eqb_true_iff, VEqb.eqb_true_iff in H.
        destruct H as [[-> ->] Ho]; exists o, u; auto.
      - intros H [p [k ws]] Hd; cbn beta iota.
        destruct (nameEqb k (ReducedN.Intermediate a b m)) eqn:E;
          [| reflexivity].
        apply nameEqb_iff in E; subst k; cbn [negb orb].
        destruct (H p ws Hd) as [-> | (o & u & -> & Ho)].
        + rewrite pkgEqb_refl; reflexivity.
        + apply orb_true_iff; right; unfold itmP; cbn beta iota.
          rewrite NEqb.eqb_refl, VEqb.eqb_refl; exact Ho.
    Qed.

    Lemma okD7_spec : forall a b m, okD7 a b m = true <->
        forall y, C.inst_root I' <> (ReducedN.Intermediate a b m, y).
    Proof.
      intros a b m; unfold okD7; split.
      - intros H y E; rewrite E, !NEqb.eqb_refl, VEqb.eqb_refl in H;
          discriminate H.
      - intro H; destruct (C.inst_root I') as [[? | n w | a' b' m'] y] eqn:Er;
          [reflexivity | reflexivity |].
        destruct (NEqb.eqb a' a && VEqb.eqb b' b && NEqb.eqb m' m) eqn:E;
          [| reflexivity].
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in E.
        destruct E as [[-> ->] ->]; exfalso; exact (H y eq_refl).
    Qed.

    Lemma okD6_spec : forall a b o, okD6 a b o = true <->
        forall u m ws,
          C.PackageSet.In (itmP a b o u) (C.inst_real I') ->
          C.DependencyRel.In (itmP a b o u, (ReducedN.Intermediate a b m, ws))
            (C.inst_deps I') ->
          RecD a b m -> forall a2 b2 ws1,
          C.DependencyRel.In (grP g a2 b2, (ReducedN.Intermediate a2 b2 o, ws1))
            (C.inst_deps I') ->
          C.VSet.In (ReducedV.Orig u) ws1 -> RecD a2 b2 o -> RecD a2 b2 m ->
          C.DependencyRel.In
            (itmP a2 b2 o u, (ReducedN.Intermediate a2 b2 m, ws))
            (C.inst_deps I').
    Proof.
      intros a b o; split.
      - intros H u m ws Hr Hd Hm a2 b2 ws1 Hd1 Hu Ho2 Hm2.
        unfold okD6 in H; rewrite C.DependencyRel.for_all_spec' in H.
        specialize (H _ Hd); unfold itmP in H, Hr; cbn beta iota in H.
        unfold RecD in Hm, Ho2, Hm2.
        rewrite !NEqb.eqb_refl, !VEqb.eqb_refl, Hm,
          (proj2 (C.PackageSet.mem_spec _ _) Hr) in H.
        cbn [negb andb orb] in H.
        rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd1).
        unfold grP in H; cbn beta iota in H.
        rewrite GEqb.eqb_refl, !NEqb.eqb_refl, VEqb.eqb_refl, Ho2, Hm2,
          (proj2 (C.VSet.mem_spec _ _) Hu) in H.
        cbn [negb andb orb] in H.
        apply C.DependencyRel.exists_spec' in H.
        destruct H as [[p [k ws3]] [H Hb]]; cbn beta iota in Hb.
        rewrite !andb_true_iff, pkgEqb_iff, nameEqb_iff, vsEq_iff in Hb.
        destruct Hb as [[-> ->] ->]; exact H.
      - intro H; unfold okD6; apply C.DependencyRel.for_all_spec'.
        intros [p [k ws]] Hd.
        destruct p as [[? | x1 x2 | a0 b0 o0] [u | z]];
          destruct k as [? | y1 y2 | a1 b1 m]; cbn beta iota; try reflexivity.
        destruct (NEqb.eqb a0 a && VEqb.eqb b0 b && NEqb.eqb o0 o &&
                  NEqb.eqb a1 a && VEqb.eqb b1 b &&
                  C.PackageSet.mem (itmP a b o u) (C.inst_real I') &&
                  recDb a b m) eqn:E; [| reflexivity].
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, !VEqb.eqb_true_iff,
          C.PackageSet.mem_spec in E.
        destruct E as [[[[[[-> ->] ->] ->] ->] Hr] Hm]; cbn [negb orb].
        apply C.DependencyRel.for_all_spec'; intros [p2 [k2 ws1]] Hd1.
        destruct p2 as [[? | a2 w2 | x1 x2 x3] [b2 | z]];
          destruct k2 as [? | y1 y2 | a3 b3 o3]; cbn beta iota; try reflexivity.
        destruct (GEqb.eqb w2 (g b2) && NEqb.eqb a3 a2 && VEqb.eqb b3 b2 &&
                  NEqb.eqb o3 o && C.VSet.mem (ReducedV.Orig u) ws1 &&
                  recDb a2 b2 o && recDb a2 b2 m) eqn:E; [| reflexivity].
        rewrite !andb_true_iff, GEqb.eqb_true_iff, !NEqb.eqb_true_iff,
          VEqb.eqb_true_iff, C.VSet.mem_spec in E.
        destruct E as [[[[[[-> ->] ->] ->] Hu] Ho2] Hm2]; cbn [negb orb].
        apply C.DependencyRel.exists_spec'.
        exists (itmP a2 b2 o u, (ReducedN.Intermediate a2 b2 m, ws)); split.
        + exact (H u m ws Hr Hd Hm a2 b2 ws1 Hd1 Hu Ho2 Hm2).
        + cbn beta iota; rewrite pkgEqb_refl, nameEqb_refl; cbn [andb].
          apply vsEq_iff; reflexivity.
    Qed.

    Lemma okN_spec : forall n,
        okN n = true <-> okN1 n = true /\ okN2 n = true.
    Proof. intro n; unfold okN; apply andb_true_iff. Qed.

    Lemma okD_spec : forall a b m, okD a b m = true <->
        RecN a /\ RecN m /\ okD2 a b m = true /\ okD2' a b m = true /\
        okD3 a b m = true /\ okD7 a b m = true /\ okD6 a b m = true.
    Proof.
      intros a b m; split; [apply okD_split |].
      intros (H1 & H2 & H3 & H4 & H5 & H6 & H7); unfold okD.
      unfold RecN in H1, H2; rewrite H1, H2, H3, H4, H5, H6, H7.
      reflexivity.
    Qed.

    (* At a fixed point, the lift by membership: a recognised granular
       package is original, and every package that is no recognised
       intermediate is carried. *)
    Lemma mem_fixed_real : fixedb = true -> forall x,
        Wide.PackageSet.In x (Wide.inst_real mixed) <->
        (exists n v,
           C.PackageSet.In (ReducedN.Granular n (g v), ReducedV.Orig v)
             (C.inst_real I') /\ RecN n /\ x = origW n v) \/
        (exists q, C.PackageSet.In q (C.inst_real I') /\
           (forall n w y, q = (ReducedN.Granular n w, y) -> ~ RecN n) /\
           (forall a b m y, q = (ReducedN.Intermediate a b m, y) ->
              ~ RecD a b m) /\
           x = fromCore q).
    Proof.
      intros Hf x; rewrite mem_mixed_real; split.
      - intros [q [Hq [Hn ->]]].
        destruct q as [[k0 | n w | a b m] y].
        + right; exists (ReducedN.Orig k0, y); split; [exact Hq |].
          split; [intros n w y' E; discriminate E |].
          split; [intros a b m y' E; discriminate E | destruct y; reflexivity].
        + destruct (recNb n) eqn:En.
          * destruct (N1P n (fixed_okN Hf n En) w y Hq) as [v [-> ->]].
            left; exists n, v; split; [exact Hq | split; [exact En |]].
            apply rdP_gr; exact En.
          * right; exists (ReducedN.Granular n w, y); split; [exact Hq |].
            split; [intros n' w' y' E H'; injection E as -> _ _;
                    unfold RecN in H'; congruence |].
            split; [intros a b m y' E; discriminate E |].
            destruct y; cbn [rdP]; rewrite ?En; reflexivity.
        + right; exists (ReducedN.Intermediate a b m, y); split; [exact Hq |].
          split; [intros n w y' E; discriminate E |].
          split; [| destruct y; reflexivity].
          intros a' b' m' y' E H'; injection E as -> -> -> _.
          cbn [recNamedb] in Hn; unfold RecD in H'; congruence.
      - intros [(n & v & Hq & Hn & ->) | (q & Hq & Hn & Hd & ->)].
        + exists (ReducedN.Granular n (g v), ReducedV.Orig v).
          split; [exact Hq | split; [reflexivity |]].
          symmetry; apply rdP_gr; exact Hn.
        + exists q; split; [exact Hq |]; split.
          * destruct q as [[? | n w | a b m] y]; [reflexivity | reflexivity |].
            cbn [recNamedb]; destruct (recDb a b m) eqn:E; [| reflexivity].
            exfalso; exact (Hd a b m y eq_refl E).
          * symmetry; apply rdP_other; intros n w v E.
            exact (Hn n w (ReducedV.Orig v) E).
    Qed.

    Lemma mem_fixed_deps : fixedb = true -> forall p nm vs,
        Wide.Source.DependencyRel.In (p, (nm, vs)) (Wide.inst_deps mixed) <->
        (exists a b m ws, C.DependencyRel.In
           (grP g a b, (ReducedN.Intermediate a b m, ws)) (C.inst_deps I') /\
           RecD a b m /\ p = origW a b /\ nm = NW.Orig m /\
           vs = recVS ws) \/
        (exists q k ws, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
           (forall a b m y, q = (ReducedN.Intermediate a b m, y) ->
              ~ RecD a b m) /\
           (forall a b m, k = ReducedN.Intermediate a b m -> ~ RecD a b m) /\
           p = rdP q /\ nm = NW.Carried k /\ vs = carryVS ws).
    Proof.
      intros Hf p nm vs; rewrite mem_mixed_deps; split.
      - intros [(q & k & ws & Hd & Hc & -> & -> & ->) | Hr];
          [right | left; exact Hr].
        unfold carriedb in Hc; cbn [fst] in Hc.
        rewrite andb_true_iff, !negb_true_iff in Hc.
        destruct Hc as [Hq Hs].
        exists q, k, ws; split; [exact Hd |]; split.
        + intros a b m y -> Hr; cbn [recNamedb] in Hq; unfold RecD in Hr.
          congruence.
        + split; [| auto].
          intros a b m -> Hr.
          destruct (D3P a b m (fixed_okD Hf a b m Hr) q ws Hd)
            as [-> | (o & u & -> & Ho)].
          * change (isRecS1b (grP g a b, (ReducedN.Intermediate a b m, ws))
              = false) in Hs.
            rewrite (isRecS1b_grP a b m ws Hr) in Hs; discriminate Hs.
          * cbn [itmP recNamedb] in Hq; unfold RecD in Ho; congruence.
      - intros [Hr | (q & k & ws & Hd & Hq & Hk & -> & -> & ->)];
          [right; exact Hr | left].
        exists q, k, ws; split; [exact Hd |]; split; [| auto].
        unfold carriedb; cbn [fst].
        rewrite andb_true_iff, !negb_true_iff; split.
        + destruct q as [[? | n w | a b m] y]; [reflexivity | reflexivity |].
          cbn [recNamedb]; destruct (recDb a b m) eqn:E; [| reflexivity].
          exfalso; exact (Hq a b m y eq_refl E).
        + destruct (isRecS1b (q, (k, ws))) eqn:E; [| reflexivity].
          destruct (isRecS1b_true _ E) as (a & b & m & ws' & Ee & Hr).
          injection Ee as _ -> _; exfalso; exact (Hk a b m eq_refl Hr).
    Qed.

    End Piece.

    Fixpoint iterP (g : V.t -> G.t) (I' : C.Inst) (fuel : nat) (Xn : NS.t)
        (Xd : TS.t) : NS.t * TS.t :=
      match fuel with
      | O => (Xn, Xd)
      | Datatypes.S k =>
          iterP g I' k (NS.union Xn (violN g I' Xn Xd))
            (TS.union Xd (violD g I' Xn Xd))
      end.

    (* The piecewise lift: drop, round by round, what breaks the shape; at
       most one round per candidate is needed.  If the result is not a fixed
       point, carry everything. *)
    Definition lift (g : CarryInput) (I' : C.Inst) : Wide.Inst :=
      let X := iterP g I'
                 (NS.cardinal (candN I') + TS.cardinal (candD g I') + 1)
                 NS.empty TS.empty in
      if fixedb g I' (fst X) (snd X) then mixed g I' (fst X) (snd X)
      else carryAll g I'.

    Theorem lift_correct : forall g I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift g I') I' /\ K.Complete (lift g I') I'.
    Proof.
      intros g I' _; unfold lift.
      destruct (fixedb _ _ _ _) eqn:E.
      - split; [apply mixed_sound | apply mixed_complete]; exact E.
      - split; [apply carryWith_sound | apply carryWith_complete];
          apply carryAll_ok.
    Qed.

    (* The round-by-round removal reaches a fixed point within the fuel, so
       the lift is always the mixed one. *)
    Module NSP := MSetProperties.WPropertiesOn N NS.
    Module TSP := MSetProperties.WPropertiesOn
      PD.Concurrent.Reduction.IntermediateName TS.

    Lemma iterP_fixedb : forall g I' k Xn Xd, fixedb g I' Xn Xd = true ->
        iterP g I' k Xn Xd = (Xn, Xd).
    Proof.
      intros g I' k; induction k as [| k IH]; intros Xn Xd Hf; cbn [iterP];
        [reflexivity |].
      pose proof Hf as Hf0.
      unfold fixedb in Hf; apply andb_true_iff in Hf; destruct Hf as [H1 H2].
      apply NS.is_empty_iff in H1; apply TS.is_empty_iff in H2.
      rewrite H1, H2.
      replace (NS.union Xn NS.empty) with Xn
        by (apply NS.ext; intro n; rewrite NS.union_spec; split;
            [auto | intros [H | H]; [exact H | destruct (NS.empty_spec H)]]).
      replace (TS.union Xd TS.empty) with Xd
        by (apply TS.ext; intro n; rewrite TS.union_spec; split;
            [auto | intros [H | H]; [exact H | destruct (TS.empty_spec H)]]).
      apply IH; exact Hf0.
    Qed.

    Lemma iterP_fixed : forall g I' k Xn Xd,
        NS.Subset Xn (candN I') -> TS.Subset Xd (candD g I') ->
        NS.cardinal (candN I') + TS.cardinal (candD g I') <
          k + NS.cardinal Xn + TS.cardinal Xd ->
        fixedb g I' (fst (iterP g I' k Xn Xd)) (snd (iterP g I' k Xn Xd))
          = true.
    Proof.
      intros g I' k; induction k as [| k IH]; intros Xn Xd Hn Hd Hc.
      - exfalso; pose proof (NSP.subset_cardinal Hn).
        pose proof (TSP.subset_cardinal Hd); lia.
      - destruct (fixedb g I' Xn Xd) eqn:Hf.
        + rewrite (iterP_fixedb g I' (Datatypes.S k) Xn Xd Hf); exact Hf.
        + cbn [iterP]; apply IH.
          * intros n Hx; apply NS.union_spec in Hx; destruct Hx as [Hx | Hx];
              [exact (Hn _ Hx) |].
            unfold violN in Hx; apply NS.filter_spec' in Hx; exact (proj1 Hx).
          * intros t Hx; apply TS.union_spec in Hx; destruct Hx as [Hx | Hx];
              [exact (Hd _ Hx) |].
            unfold violD in Hx; apply TS.filter_spec' in Hx; exact (proj1 Hx).
          * assert (Hs1 : NS.Subset Xn (NS.union Xn (violN g I' Xn Xd)))
              by apply NSP.union_subset_1.
            assert (Hs2 : TS.Subset Xd (TS.union Xd (violD g I' Xn Xd)))
              by apply TSP.union_subset_1.
            pose proof (NSP.subset_cardinal Hs1).
            pose proof (TSP.subset_cardinal Hs2).
            unfold fixedb in Hf; apply andb_false_iff in Hf.
            destruct Hf as [Hf | Hf].
            -- destruct (NS.choose_nonempty _ Hf) as [n Hv].
               assert (NS.cardinal Xn <
                       NS.cardinal (NS.union Xn (violN g I' Xn Xd))); [| lia].
               apply NSP.subset_cardinal_lt with (x := n);
                 [exact Hs1 | apply NS.union_spec; auto |].
               intro Hx; unfold violN in Hv; apply NS.filter_spec' in Hv.
               destruct Hv as [_ Hb]; apply andb_true_iff in Hb.
               destruct Hb as [Hb _]; unfold recNb in Hb.
               apply NS.mem_spec in Hx; rewrite Hx in Hb; discriminate Hb.
            -- destruct (TS.choose_nonempty _ Hf) as [t Hv].
               assert (TS.cardinal Xd <
                       TS.cardinal (TS.union Xd (violD g I' Xn Xd))); [| lia].
               apply TSP.subset_cardinal_lt with (x := t);
                 [exact Hs2 | apply TS.union_spec; auto |].
               intro Hx; unfold violD in Hv; apply TS.filter_spec' in Hv.
               destruct Hv as [_ Hb]; apply andb_true_iff in Hb.
               destruct Hb as [Hb _].
               apply TS.mem_spec in Hx; rewrite Hx in Hb; discriminate Hb.
    Qed.

    (* The names and dependencies that the removal leaves: the lift
       recognises these. *)
    Definition recX (g : V.t -> G.t) (I' : C.Inst) : NS.t * TS.t :=
      iterP g I' (NS.cardinal (candN I') + TS.cardinal (candD g I') + 1)
        NS.empty TS.empty.

    Lemma recX_fixed : forall g I',
        fixedb g I' (fst (recX g I')) (snd (recX g I')) = true.
    Proof.
      intros g I'; apply iterP_fixed;
        [apply NS.empty_subset | apply TS.empty_subset |].
      rewrite NSP.empty_cardinal, TSP.empty_cardinal; lia.
    Qed.

    Lemma lift_mixed : forall g I',
        lift g I' = mixed g I' (fst (recX g I')) (snd (recX g I')).
    Proof.
      intros g I'; pose proof (recX_fixed g I') as H; unfold recX in H.
      unfold lift, recX; cbv zeta; rewrite H; reflexivity.
    Qed.

    Theorem mem_lift_real : forall g I' x,
        Wide.PackageSet.In x (Wide.inst_real (lift g I')) <->
        (exists n v,
           C.PackageSet.In (ReducedN.Granular n (g v), ReducedV.Orig v)
             (C.inst_real I') /\ RecN (fst (recX g I')) n /\
           x = origW n v) \/
        (exists q, C.PackageSet.In q (C.inst_real I') /\
           (forall n w y, q = (ReducedN.Granular n w, y) ->
              ~ RecN (fst (recX g I')) n) /\
           (forall a b m y, q = (ReducedN.Intermediate a b m, y) ->
              ~ RecD g I' (snd (recX g I')) a b m) /\
           x = fromCore q).
    Proof.
      intros g I' x; rewrite lift_mixed; apply mem_fixed_real, recX_fixed.
    Qed.

    Theorem mem_lift_deps : forall g I' p nm vs,
        Wide.Source.DependencyRel.In (p, (nm, vs))
          (Wide.inst_deps (lift g I')) <->
        (exists a b m ws, C.DependencyRel.In
           (grP g a b, (ReducedN.Intermediate a b m, ws)) (C.inst_deps I') /\
           RecD g I' (snd (recX g I')) a b m /\ p = origW a b /\
           nm = NW.Orig m /\ vs = recVS ws) \/
        (exists q k ws, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
           (forall a b m y, q = (ReducedN.Intermediate a b m, y) ->
              ~ RecD g I' (snd (recX g I')) a b m) /\
           (forall a b m, k = ReducedN.Intermediate a b m ->
              ~ RecD g I' (snd (recX g I')) a b m) /\
           p = rdP g (fst (recX g I')) q /\ nm = NW.Carried k /\
           vs = carryVS ws).
    Proof.
      intros g I' p nm vs; rewrite lift_mixed.
      apply mem_fixed_deps, recX_fixed.
    Qed.

    Theorem mem_lift_peers : forall g I' p nm vs,
        Wide.PeerDependencyRel.In (p, (nm, vs)) (Wide.inst_peers (lift g I'))
        <-> exists a b o u m ws, C.DependencyRel.In
          (itmP a b o u, (ReducedN.Intermediate a b m, ws)) (C.inst_deps I') /\
          C.PackageSet.In (itmP a b o u) (C.inst_real I') /\
          RecD g I' (snd (recX g I')) a b o /\
          RecD g I' (snd (recX g I')) a b m /\ p = origW o u /\
          nm = NW.Orig m /\ vs = recVS ws.
    Proof. intros g I' p nm vs; rewrite lift_mixed; apply mem_mixed_peers. Qed.

    Lemma lift_root : forall g I',
        Wide.inst_root (lift g I') = rdP g (fst (recX g I')) (C.inst_root I') /\
        Wide.inst_gran (lift g I') = granW g.
    Proof. intros g I'; rewrite lift_mixed; split; reflexivity. Qed.

    (* On the reduction's output nothing is dropped. *)
    Lemma NS_mem_empty : forall n, NS.mem n NS.empty = false.
    Proof.
      intro n; destruct (NS.mem n NS.empty) eqn:E; [| reflexivity].
      apply NS.mem_spec in E; destruct (NS.empty_spec E).
    Qed.

    Lemma TS_mem_empty : forall t, TS.mem t TS.empty = false.
    Proof.
      intro t; destruct (TS.mem t TS.empty) eqn:E; [| reflexivity].
      apply TS.mem_spec in E; destruct (TS.empty_spec E).
    Qed.

    Lemma recNb_empty : forall n, recNb NS.empty n = true.
    Proof. intro n; unfold recNb; rewrite NS_mem_empty; reflexivity. Qed.

    Lemma recDb_empty : forall g I' a b m,
        recDb g I' TS.empty a b m = hasS1b g I' a b m.
    Proof.
      intros; unfold recDb; rewrite TS_mem_empty, andb_true_r; reflexivity.
    Qed.

    Lemma candD_hasS1 : forall g I' a b m,
        TS.In (a, (b, m)) (candD g I') -> hasS1b g I' a b m = true.
    Proof.
      intros g I' a b m H; unfold candD in H; apply SOdt.mem_filterMap in H.
      destruct H as [e [He Hf]].
      destruct e as [[[? | a0 w | x1 x2 x3] [b0 | z1]]
                       [[? | y1 y2 | a' b' m'] ws]];
        cbn beta iota in Hf; try discriminate Hf.
      match type of Hf with
      | (if ?c then _ else _) = _ => destruct c eqn:Hb; [| discriminate Hf]
      end.
      injection Hf; clear Hf; intros; subst.
      rewrite !andb_true_iff, GEqb.eqb_true_iff, NEqb.eqb_true_iff,
        VEqb.eqb_true_iff in Hb.
      destruct Hb as [[-> ->] ->].
      apply hasS1b_iff; exists ws; exact He.
    Qed.

    Section RoundTrip.
    Variable I0 : PD.Inst.

    Lemma edge_cases : forall p k ws,
        C.DependencyRel.In (p, (k, ws)) (C.inst_deps (reduce I0)) ->
        (exists a b m vs, p = grP (PD.inst_gran I0) a b /\
           k = ReducedN.Intermediate a b m /\
           ws = PD.Concurrent.Reduction.embedVS vs /\
           PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0)) \/
        (exists a b m vs u, p = itmP a b m u /\
           k = ReducedN.Granular m (PD.inst_gran I0 u) /\ ws = single u /\
           PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0) /\
           PD.VSet.In u vs) \/
        (exists a b m vs o us u ws0, p = itmP a b o u /\
           k = ReducedN.Intermediate a b m /\
           ws = PD.Concurrent.Reduction.embedVS ws0 /\
           PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0) /\
           PD.Source.DependencyRel.In ((a, b), (o, us)) (PD.inst_deps I0) /\
           PD.VSet.In u us /\
           PD.PeerDependencyRel.In ((o, u), (m, ws0)) (PD.inst_peers I0)).
    Proof.
      intros p k ws H; unfold reduce in H; cbn [C.inst_deps] in H.
      apply mem_reduceDeps in H; inversion H; subst.
      - left; do 4 eexists; repeat split; eassumption.
      - right; left; do 5 eexists; repeat split; eassumption.
      - right; right; do 8 eexists; repeat split; eassumption.
    Qed.

    Lemma pkg_cases : forall q,
        C.PackageSet.In q (C.inst_real (reduce I0)) ->
        (exists n v, q =
         (ReducedN.Granular n (PD.inst_gran I0 v), ReducedV.Orig v)
           /\ PD.PackageSet.In (n, v) (PD.inst_real I0)) \/
        (exists a b m vs u, q = itmP a b m u /\
           PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0)).
    Proof.
      intros q H; unfold reduce in H; cbn [C.inst_real] in H.
      apply mem_reduceReal in H; inversion H; subst.
      - left; do 2 eexists; split; [reflexivity | eassumption].
      - right; do 5 eexists; split; [reflexivity | eassumption].
      - right; do 5 eexists; split; [reflexivity | eassumption].
    Qed.

    Lemma hasS1_reduce : forall a b m,
        hasS1b (PD.inst_gran I0) (reduce I0) a b m = true <->
        exists vs, PD.Source.DependencyRel.In ((a, b), (m, vs))
                     (PD.inst_deps I0).
    Proof.
      intros a b m; rewrite hasS1b_iff; split.
      - intros [ws H]; apply edge_cases in H.
        destruct H as [(a' & b' & m' & vs & E & Ek & _ & Hd) |
                       [(a' & b' & m' & vs & u & E & _) |
                        (a' & b' & m' & vs & o & us & u & ws0 & E & _)]];
          unfold grP, itmP in E; try discriminate E.
        injection E; clear E; intros; subst.
        injection Ek; clear Ek; intros; subst.
        exists vs; exact Hd.
      - intros [vs H]; exists (PD.Concurrent.Reduction.embedVS vs).
        unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
        exact (EdgeDepToIntermediate _ _ _ a b m vs H).
    Qed.

    Lemma recD_reduce : forall a b m vs,
        PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0) ->
        recDb (PD.inst_gran I0) (reduce I0) TS.empty a b m = true.
    Proof.
      intros a b m vs H; rewrite recDb_empty; apply hasS1_reduce.
      exists vs; exact H.
    Qed.

    Lemma embedVS_in : forall vs u,
        C.VSet.In (ReducedV.Orig u) (PD.Concurrent.Reduction.embedVS vs) <->
        PD.VSet.In u vs.
    Proof.
      intros vs u; unfold PD.Concurrent.Reduction.embedVS.
      rewrite PD.Concurrent.Reduction.SOvcv.mem_map; split.
      - intros [u' [H E]]; injection E as ->; exact H.
      - intro H; exists u; auto.
    Qed.

    Lemma okN_reduce : forall n,
        okN (PD.inst_gran I0) (reduce I0) TS.empty n = true.
    Proof.
      intro n; unfold okN; apply andb_true_iff; split.
      - unfold okN1; apply C.PackageSet.for_all_spec'; intros q Hq.
        destruct (pkg_cases q Hq) as [(n' & v & -> & _) |
                                      (a & b & m & vs & u & -> & _)].
        + cbn beta iota; rewrite GEqb.eqb_refl, orb_true_r; reflexivity.
        + unfold itmP; reflexivity.
      - unfold okN2; apply C.DependencyRel.for_all_spec'.
        intros [p [k ws]] Hd; cbn beta iota.
        destruct (edge_cases p k ws Hd) as
          [(a & b & m & vs & -> & -> & -> & _) |
           [(a & b & m & vs & u & -> & -> & -> & Hd' & Hu) |
            (a & b & m & vs & o & us & u & ws0 & -> & -> & -> & _)]];
          [reflexivity | | reflexivity].
        apply orb_true_iff; right; unfold isS2b, itmP.
        rewrite NEqb.eqb_refl, GEqb.eqb_refl, (recD_reduce a b m vs Hd').
        rewrite (proj2 (vsEq_iff _ _) eq_refl); reflexivity.
    Qed.

    Lemma okD_reduce : forall a b m vs,
        PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0) ->
        okD (PD.inst_gran I0) (reduce I0) NS.empty TS.empty a b m = true.
    Proof.
      intros a b m vs Hdab; unfold okD; rewrite !recNb_empty; cbn [andb].
      rewrite !andb_true_iff; split; [split; [split; [split |] |] |].
      - unfold okD2; apply C.PackageSet.for_all_spec'; intros q Hq.
        destruct (pkg_cases q Hq) as [(n' & v & -> & _) |
                                      (a' & b' & m' & vs' & u & -> & Hd')];
          [reflexivity |].
        unfold itmP; cbn beta iota.
        match goal with
        | |- (negb ?c || _) = true => destruct c eqn:Et; [| reflexivity]
        end.
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Et.
        destruct Et as [[Ea Eb] Em]; subst a' b' m'; cbn [negb orb].
        apply C.DependencyRel.for_all_spec'; intros [p [k ws]] Hd2;
          cbn beta iota.
        match goal with
        | |- (negb ?c || _) = true => destruct c eqn:Ep; [| reflexivity]
        end.
        apply pkgEqb_iff in Ep; subst p; cbn [negb orb].
        destruct (edge_cases _ _ _ Hd2) as
          [(a2 & b2 & m2 & vs2 & E & _) |
           [(a2 & b2 & m2 & vs2 & u2 & E & -> & -> & Hd3 & _) |
            (a2 & b2 & m2 & vs2 & o & us & u2 & ws0 & E & -> & -> & Hd3 & _)]];
          unfold grP, itmP in E; [discriminate E | |].
        + injection E; clear E; intros; subst; cbn [intEdgeOKb].
          rewrite NEqb.eqb_refl, GEqb.eqb_refl,
            (proj2 (vsEq_iff _ _) eq_refl); reflexivity.
        + injection E; clear E; intros; subst; cbn [intEdgeOKb].
          rewrite NEqb.eqb_refl, VEqb.eqb_refl, (recD_reduce _ _ _ _ Hd3).
          reflexivity.
      - unfold okD2'; apply C.DependencyRel.for_all_spec'.
        intros [p [k ws]] Hd2; cbn beta iota.
        match goal with
        | |- (negb ?c || _) = true => destruct c eqn:Et; [| reflexivity]
        end.
        rewrite andb_true_iff, pkgEqb_iff, nameEqb_iff in Et.
        destruct Et as [-> ->]; cbn [negb orb].
        destruct (edge_cases _ _ _ Hd2) as
          [(a2 & b2 & m2 & vs2 & E & Ek & -> & Hd3) |
           [(a2 & b2 & m2 & vs2 & u2 & E & _) |
            (a2 & b2 & m2 & vs2 & o & us & u2 & ws0 & E & _)]];
          unfold grP, itmP in E; try discriminate E.
        injection E; clear E; intros; subst a2 b2.
        injection Ek; clear Ek; intros; subst m2.
        apply C.VSet.for_all_spec'; intros x Hx.
        unfold PD.Concurrent.Reduction.embedVS in Hx.
        apply PD.Concurrent.Reduction.SOvcv.mem_map in Hx.
        destruct Hx as [u [Hu ->]].
        rewrite andb_true_iff, C.PackageSet.mem_spec; split.
        + unfold reduce, itmP; cbn [C.inst_real]; apply mem_reduceReal.
          eapply PkgIntermediate; eassumption.
        + unfold hasS2b; apply C.DependencyRel.exists_spec'.
          exists (itmP a b m u,
                  (ReducedN.Granular m (PD.inst_gran I0 u), single u)).
          split.
          * unfold reduce, itmP, single; cbn [C.inst_deps].
            apply mem_reduceDeps; eapply EdgeIntermediateToDep; eassumption.
          * cbn beta iota; rewrite pkgEqb_refl, nameEqb_refl,
              (proj2 (vsEq_iff _ _) eq_refl); reflexivity.
      - unfold okD3; apply C.DependencyRel.for_all_spec'.
        intros [p [k ws]] Hd2; cbn beta iota.
        destruct (nameEqb k (ReducedN.Intermediate a b m)) eqn:Ek;
          [| reflexivity].
        apply nameEqb_iff in Ek; subst k; cbn [negb orb].
        destruct (edge_cases _ _ _ Hd2) as
          [(a2 & b2 & m2 & vs2 & -> & Ek & _) |
           [(a2 & b2 & m2 & vs2 & u2 & -> & Ek & _) |
            (a2 & b2 & m2 & vs2 & o & us & u2 & ws0 & -> & Ek & _ & _ & Hdo
             & _)]].
        + injection Ek; clear Ek; intros; subst a2 b2 m2.
          rewrite pkgEqb_refl; reflexivity.
        + discriminate Ek.
        + injection Ek; clear Ek; intros; subst a2 b2 m2.
          apply orb_true_iff; right; unfold itmP.
          rewrite NEqb.eqb_refl, VEqb.eqb_refl, (recD_reduce _ _ _ _ Hdo).
          reflexivity.
      - unfold okD7, reduce; cbn [C.inst_root].
        unfold PD.Concurrent.Reduction.embedPkg; reflexivity.
      - unfold okD6; apply C.DependencyRel.for_all_spec'.
        intros [p [k ws]] Hd2.
        destruct (edge_cases _ _ _ Hd2) as
          [(a2 & b2 & m2 & vs2 & -> & -> & -> & _) |
           [(a2 & b2 & m2 & vs2 & u2 & -> & -> & -> & _) |
            (a0 & b0 & m1 & vs1 & o0 & us0 & u & ws0 & -> & -> & -> & Hdm & Hdo
             & Hu & Hth)]];
          [unfold grP; reflexivity | unfold itmP; reflexivity |].
        unfold itmP; cbn beta iota.
        match goal with
        | |- (negb ?c || _) = true => destruct c eqn:Ec; [| reflexivity]
        end.
        rewrite !andb_true_iff in Ec.
        destruct Ec as [[[[[[E1 E2] E3] _] _] _] _].
        apply NEqb.eqb_true_iff in E1, E3; apply VEqb.eqb_true_iff in E2.
        subst a0 b0 o0; cbn [negb orb].
        apply C.DependencyRel.for_all_spec'; intros [p2 [k2 ws1]] Hd3.
        destruct (edge_cases _ _ _ Hd3) as
          [(a2 & b2 & o2 & us2 & -> & -> & -> & Hdo2) |
           [(a2 & b2 & m2 & vs2 & u2 & -> & -> & -> & _) |
            (a2 & b2 & m2 & vs2 & o & us & u2 & ws2 & -> & -> & -> & _)]];
          [| unfold itmP; reflexivity | unfold itmP; reflexivity].
        unfold grP; cbn beta iota.
        match goal with
        | |- (negb ?c || _) = true => destruct c eqn:Ec2; [| reflexivity]
        end.
        rewrite !andb_true_iff in Ec2.
        destruct Ec2 as [[[[[[_ _] _] E4] Hu2] _] Hrm].
        apply NEqb.eqb_true_iff in E4; subst o2.
        apply C.VSet.mem_spec, embedVS_in in Hu2.
        rewrite recDb_empty, hasS1_reduce in Hrm; destruct Hrm as [vs3 Hd4].
        cbn [negb orb]; apply C.DependencyRel.exists_spec'.
        exists (itmP a2 b2 m u,
                (ReducedN.Intermediate a2 b2 m1,
                 PD.Concurrent.Reduction.embedVS ws0)).
        split.
        + unfold reduce, itmP; cbn [C.inst_deps]; apply mem_reduceDeps.
          exact (EdgePeer _ _ _ a2 b2 m1 vs3 m us2 u ws0 Hd4 Hdo2 Hu2 Hth).
        + cbn beta iota; rewrite pkgEqb_refl, nameEqb_refl,
            (proj2 (vsEq_iff _ _) eq_refl); reflexivity.
    Qed.

    Lemma violN_reduce :
        violN (PD.inst_gran I0) (reduce I0) NS.empty TS.empty = NS.empty.
    Proof.
      apply NS.ext; intro n; split; [| intro H; destruct (NS.empty_spec H)].
      intro H; unfold violN in H; apply NS.filter_spec' in H.
      destruct H as [_ H]; rewrite recNb_empty, okN_reduce in H.
      discriminate H.
    Qed.

    Lemma violD_reduce :
        violD (PD.inst_gran I0) (reduce I0) NS.empty TS.empty = TS.empty.
    Proof.
      apply TS.ext; intros [a [b m]]; split;
        [| intro H; destruct (TS.empty_spec H)].
      intro H; unfold violD in H; apply TS.filter_spec' in H.
      destruct H as [Hc H]; cbn [fst snd] in H.
      apply candD_hasS1, hasS1_reduce in Hc; destruct Hc as [vs Hd].
      rewrite TS_mem_empty, (okD_reduce a b m vs Hd) in H; discriminate H.
    Qed.

    Lemma iter_reduce : forall k,
        iterP (PD.inst_gran I0) (reduce I0) k NS.empty TS.empty =
        (NS.empty, TS.empty).
    Proof.
      induction k as [| k IH]; [reflexivity |]; cbn [iterP].
      rewrite violN_reduce, violD_reduce.
      replace (NS.union NS.empty NS.empty) with NS.empty
        by (apply NS.ext; intro; rewrite NS.union_spec; tauto).
      replace (TS.union TS.empty TS.empty) with TS.empty
        by (apply TS.ext; intro; rewrite TS.union_spec; tauto).
      exact IH.
    Qed.

    Lemma fixed_reduce :
        fixedb (PD.inst_gran I0) (reduce I0) NS.empty TS.empty = true.
    Proof.
      unfold fixedb; rewrite violN_reduce, violD_reduce.
      rewrite (proj2 (NS.is_empty_iff _) eq_refl),
        (proj2 (TS.is_empty_iff _) eq_refl); reflexivity.
    Qed.

    Lemma W_inst_ext : forall J K, Wide.inst_real J = Wide.inst_real K ->
        Wide.inst_deps J = Wide.inst_deps K ->
        Wide.inst_peers J = Wide.inst_peers K ->
        Wide.inst_gran J = Wide.inst_gran K ->
        Wide.inst_root J = Wide.inst_root K ->
        J = K.
    Proof.
      intros [? ? ? ? ?] [? ? ? ? ?]; cbn; intros; subst; reflexivity.
    Qed.

    Lemma recVS_embedVS : forall vs,
        recVS (PD.Concurrent.Reduction.embedVS vs) =
        embedVSW vs.
    Proof.
      intro vs; apply Wide.VSet.ext; intro x; rewrite mem_recVS, mem_embedVSW.
      split; intros [u [Hu ->]]; exists u; split; auto; apply embedVS_in;
        exact Hu.
    Qed.

    Lemma mixed_reduce :
        mixed (PD.inst_gran I0) (reduce I0) NS.empty TS.empty =
        embedW (normalForm I0).
    Proof.
      apply W_inst_ext.
      - apply Wide.PackageSet.ext; intro x; rewrite mem_mixed_real.
        cbn [embedW Wide.inst_real]; rewrite SOp.mem_map; split.
        + intros [q [Hq [Hn ->]]].
          destruct (pkg_cases q Hq) as [(n & v & -> & Hr) |
                                        (a & b & m & vs & u & -> & Hd)].
          * exists (n, v); split; [exact Hr |].
            rewrite rdP_gr by apply recNb_empty; reflexivity.
          * exfalso; cbn [recNamedb itmP] in Hn.
            rewrite (recD_reduce a b m vs Hd) in Hn; discriminate Hn.
        + intros [[n v] [Hr ->]].
          exists (ReducedN.Granular n (PD.inst_gran I0 v), ReducedV.Orig v).
          split; [unfold reduce; cbn [C.inst_real]; apply mem_reduceReal;
                  apply PkgEmbed; exact Hr |].
          split; [reflexivity |].
          rewrite rdP_gr by apply recNb_empty; reflexivity.
      - apply Wide.Source.DependencyRel.ext; intros [p [nm vs]].
        rewrite mem_mixed_deps; cbn [embedW Wide.inst_deps];
          rewrite SOd.mem_map.
        split.
        + intros [(q & k & ws & Hd & Hc & -> & -> & ->) |
                  (a & b & m & ws & Hd & Hr & -> & -> & ->)].
          * exfalso; unfold carriedb in Hc; apply andb_true_iff in Hc.
            destruct Hc as [Hn Hs]; apply negb_true_iff in Hn, Hs.
            destruct (edge_cases _ _ _ Hd) as
              [(a & b & m & vs0 & -> & -> & -> & Hd') |
               [(a & b & m & vs0 & u & -> & _ & _ & Hd' & _) |
                (a & b & m & vs0 & o & us & u & ws0 & -> & _ & _ & _ & Hdo
                 & _)]].
            -- exact (diff_false_true (eq_trans (eq_sym Hs)
                        (isRecS1b_grP _ _ _ _ _ _ _
                           (recD_reduce a b m vs0 Hd')))).
            -- cbn [fst recNamedb itmP] in Hn.
               rewrite (recD_reduce a b m vs0 Hd') in Hn; discriminate Hn.
            -- cbn [fst recNamedb itmP] in Hn.
               rewrite (recD_reduce a b o us Hdo) in Hn; discriminate Hn.
          * destruct (edge_cases _ _ _ Hd) as
              [(a2 & b2 & m2 & vs0 & E & Ek & Ew & Hd') |
               [(a2 & b2 & m2 & vs0 & u & E & _) |
                (a2 & b2 & m2 & vs0 & o & us & u & ws0 & E & _)]];
              unfold grP, itmP in E; try discriminate E.
            injection E; clear E; intros; subst a2 b2.
            injection Ek; clear Ek; intros; subst m2 ws.
            exists ((a, b), (m, vs0)); split; [exact Hd' |].
            unfold embedDepW, embedPkgW, origW; cbn [fst snd].
            rewrite recVS_embedVS; reflexivity.
        + intros [[[a b] [m vs0]] [Hd E]].
          unfold embedDepW, embedPkgW, origW in E; cbn [fst snd] in E.
          injection E as -> -> ->; right.
          exists a, b, m, (PD.Concurrent.Reduction.embedVS vs0).
          refine (conj _ (conj _ (conj _ (conj _ _)))).
          * unfold reduce, grP; cbn [C.inst_deps]; apply mem_reduceDeps.
            exact (EdgeDepToIntermediate _ _ _ a b m vs0 Hd).
          * exact (recD_reduce a b m vs0 Hd).
          * reflexivity.
          * reflexivity.
          * rewrite recVS_embedVS; reflexivity.
      - apply Wide.PeerDependencyRel.ext; intros [p [nm vs]].
        rewrite mem_mixed_peers; cbn [embedW Wide.inst_peers];
          rewrite SOt.mem_map.
        split.
        + intros (a & b & o & u & m & ws & Hd & Hr & Ho & Hm & -> & -> & ->).
          destruct (edge_cases _ _ _ Hd) as
            [(a2 & b2 & m2 & vs2 & E & _) |
             [(a2 & b2 & m2 & vs2 & u2 & E & Ek & _) |
              (a2 & b2 & m2 & vs2 & o2 & us & u2 & ws0 & E & Ek & Ew & Hdm
               & Hdo & Hu & Hth)]];
            unfold grP, itmP in E; [discriminate E | discriminate Ek |].
          injection E; clear E; intros; subst a2 b2 o2 u2.
          injection Ek; clear Ek; intros; subst m2 ws.
          exists ((o, u), (m, ws0)); split.
          * cbn [normalForm Lifting.normalForm PD.inst_peers].
            exact (Lifting.restrictGrounded_entry _ _ a b m vs2 o us u ws0
                     Hdm Hdo Hu Hth).
          * unfold embedPeerW, embedPkgW, origW; cbn [fst snd].
            rewrite recVS_embedVS; reflexivity.
        + intros [[[o u] [m ws0]] [Hp E]].
          unfold embedPeerW, embedPkgW, origW in E; cbn [fst snd] in E.
          injection E as -> -> ->.
          cbn [normalForm Lifting.normalForm PD.inst_peers] in Hp.
          apply Lifting.mem_restrictGrounded in Hp.
          destruct Hp as [Hth (a & b & us & Hdo & Hu & ws' & Hdm)].
          exists a, b, o, u, m, (PD.Concurrent.Reduction.embedVS ws0).
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
          * unfold reduce, itmP; cbn [C.inst_deps]; apply mem_reduceDeps.
            exact (EdgePeer _ _ _ a b m ws' o us u ws0 Hdm Hdo Hu Hth).
          * unfold reduce, itmP; cbn [C.inst_real]; apply mem_reduceReal.
            exact (PkgIntermediate _ _ _ _ a b o us u Hdo Hu).
          * exact (recD_reduce a b o us Hdo).
          * exact (recD_reduce a b m ws' Hdm).
          * reflexivity.
          * reflexivity.
          * rewrite recVS_embedVS; reflexivity.
      - reflexivity.
      - cbn [mixed embedW Wide.inst_root]; unfold reduce; cbn [C.inst_root].
        unfold PD.Concurrent.Reduction.embedPkg.
        rewrite rdP_gr by apply recNb_empty.
        reflexivity.
    Qed.

    End RoundTrip.

    Theorem lift_round_trip : forall I0, RoundTripHyp I0 ->
        lift (carryInput I0) (reduce I0) = embedW (normalForm I0).
    Proof.
      intros I0 _; unfold lift, carryInput; cbv zeta.
      rewrite iter_reduce; cbn [fst snd]; rewrite fixed_reduce.
      apply mixed_reduce.
    Qed.

    (* From a core functional in name, the lifted dependencies are too: two
       parents' intermediates of one child can still give it two peer
       dependencies on one name. *)
    Theorem lift_deps_functionalInName : forall g I',
        C.AsCalculus.FunctionalInName I' ->
        Wide.Source.FunctionalInName (Wide.inst_deps (lift g I')).
    Proof.
      intros g I' Hfn p nm vs vs' H H'.
      apply mem_lift_deps in H, H'.
      destruct H as [(a & b & m & ws & Hd & _ & -> & -> & ->) |
                     (q & k & ws & Hd & _ & _ & -> & -> & ->)];
        destruct H' as [(a' & b' & m' & ws' & Hd' & _ & E & E' & ->) |
                        (q' & k' & ws' & Hd' & _ & _ & E & E' & ->)];
        try discriminate E'.
      - unfold origW in E; injection E; injection E'; intros; subst.
        rewrite (Hfn _ _ _ _ Hd Hd'); reflexivity.
      - apply rdP_inj in E; injection E' as ->; subst q'.
        rewrite (Hfn _ _ _ _ Hd Hd'); reflexivity.
    Qed.

    Lemma codec_real_deps : forall J J',
        Wide.inst_real J = Wide.inst_real J' ->
        Wide.inst_deps J = Wide.inst_deps J' ->
        Wide.inst_gran J = Wide.inst_gran J' ->
        Wide.inst_root J = Wide.inst_root J' ->
        (forall x, encodeW J x = encodeW J' x) /\
        (forall S', decodeW J S' = decodeW J' S').
    Proof.
      intros [R D T gr r] [R' D' T' gr' r'] HR HD HG Hr;
        cbn in HR, HD, HG, Hr.
      subst R' D' gr' r'; split; reflexivity.
    Qed.

    Theorem merge_lift_functionalInName : forall g I',
        Wide.Merge.FunctionalInName (Wide.Merge.merge (lift g I')).
    Proof. intros g I'; apply Wide.Merge.merge_functionalInName. Qed.

    (* Merged, the lift is correct with the same codec: the codec reads only
       real packages, dependencies, granularity and root, and merging
       changes none of them. *)
    Theorem merge_lift_correct : forall g I',
        C.AsCalculus.FunctionalInName I' ->
        K.Sound (Wide.Merge.merge (lift g I')) I' /\
        K.Complete (Wide.Merge.merge (lift g I')) I'.
    Proof.
      intros g I' Hfn.
      assert (Hd : Wide.Source.Merge.merge (Wide.inst_deps (lift g I')) =
                   Wide.inst_deps (lift g I'))
        by exact (Wide.Source.Merge.merge_fin _
                    (lift_deps_functionalInName g I' Hfn)).
      destruct (codec_real_deps (Wide.Merge.merge (lift g I')) (lift g I')
                  eq_refl Hd eq_refl eq_refl) as [He Hdc].
      destruct (lift_correct g I' Hfn) as [Hs Hc]; split.
      - intros [S pi] Hx; rewrite He; apply Hs.
        exact (proj1 (Wide.Merge.merge_resolution_iff (lift g I') S pi) Hx).
      - intros S' HS'; rewrite Hdc.
        pose proof (Hc S' HS') as H.
        destruct (decodeW (lift g I') S') as [S pi].
        exact (proj2 (Wide.Merge.merge_resolution_iff (lift g I') S pi) H).
    Qed.

    Corollary embedW_correct : forall I0,
        K.Sound (embedW (normalForm I0)) (reduce I0) /\
        K.Complete (embedW (normalForm I0)) (reduce I0).
    Proof.
      intro I0; rewrite <- (lift_round_trip I0 Logic.I); unfold lift.
      destruct (fixedb _ _ _ _) eqn:E.
      - split; [apply mixed_sound | apply mixed_complete]; exact E.
      - split; [apply carryWith_sound | apply carryWith_complete];
          apply carryAll_ok.
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryPeerDependency.

Module NatCarry := CarryPeerDependency Nat_as_OT Nat_as_OT Nat_as_OT.

(* The lift on the reduction's output and on a core instance it never
   produces.  These and the resolutions on both sides are checked in
   test/theories/CarryPeerDependencyExamples.v. *)
Module Examples.
  Import NatCarry PD.Reduction Codec Lift.

  Definition g (v : nat) : nat := v.
  Definition gr (n v : nat) : C.Package.t :=
    (ReducedN.Granular n (g v), ReducedV.Orig v).
  Definition wpEq (p q : Wide.Package.t) : bool :=
    match Wide.Package.compare p q with Eq => true | _ => false end.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  (* (b) No intermediate, no edge: the reduction of the instance with the
     two packages and no dependency, so both are recognised. *)
  Definition coreB := mkCore [gr 1 1; gr 2 1] [] (gr 1 1).
  Example b_lift :
    Wide.PackageSet.equal (Wide.inst_real (lift g coreB))
      (Wide.PackageSet.ofList [embedPkgW (1, 1); embedPkgW (2, 1)]) &&
    wpEq (Wide.inst_root (lift g coreB)) (embedPkgW (1, 1)) = true.
  Proof. reflexivity. Qed.

  (* (K) An edge the reduction never makes: (1,1) needs 2 at 1 directly.
     Name 1 stays recognised, and name 2 is carried. *)
  Definition coreK := mkCore [gr 1 1; gr 2 1]
    [(gr 1 1, (ReducedN.Granular 2 1, C.VSet.ofList [ReducedV.Orig 1]))]
    (gr 1 1).
  Example K_lift :
    Wide.PackageSet.equal (Wide.inst_real (lift g coreK))
      (Wide.PackageSet.ofList [embedPkgW (1, 1); fromCore (gr 2 1)])
    = true.
  Proof. reflexivity. Qed.

  (* (c) of test/theories/CarryPeerDependencyExamples.v: the intermediate
     of (1,1)'s dependency on 2 needs (9,9) at version 2.  The first round
     drops that dependency and name 9; the second drops name 2, whose
     packages need the dropped intermediate; name 1 stays.  So 1 is
     recognised and the rest is carried. *)
  Definition it (n v m u : nat) : C.Package.t :=
    (ReducedN.Intermediate n v m, ReducedV.Orig u).
  Definition cvs (l : list nat) : C.VSet.t :=
    C.VSet.ofList (map ReducedV.Orig l).
  Definition coreC := mkCore [gr 1 1; it 1 1 2 1; it 1 1 2 2; gr 2 1; gr 2 2]
    [(gr 1 1, (ReducedN.Intermediate 1 1 2, cvs [1; 2]));
     (it 1 1 2 1, (ReducedN.Granular 2 1, cvs [1]));
     (it 1 1 2 2, (ReducedN.Granular 9 9, cvs [9]))] (gr 1 1).
  Example c_rounds :
    recNb (fst (iterP g coreC 1 NS.empty TS.empty)) 2 &&
    negb (recNb (fst (iterP g coreC 2 NS.empty TS.empty)) 2) &&
    recNb (fst (recX g coreC)) 1 &&
    negb (recNb (fst (recX g coreC)) 9) &&
    negb (recDb g coreC (snd (recX g coreC)) 1 1 2) = true.
  Proof. reflexivity. Qed.
  Definition liftC : Wide.Inst :=
    Wide.MkInst
      (Wide.PackageSet.ofList [embedPkgW (1, 1); fromCore (it 1 1 2 1);
         fromCore (it 1 1 2 2); fromCore (gr 2 1); fromCore (gr 2 2)])
      (Wide.Source.DependencyRel.ofList
         [(embedPkgW (1, 1),
           (NW.Carried (ReducedN.Intermediate 1 1 2), carryVS (cvs [1; 2])));
          (fromCore (it 1 1 2 1),
           (NW.Carried (ReducedN.Granular 2 1), carryVS (cvs [1])));
          (fromCore (it 1 1 2 2),
           (NW.Carried (ReducedN.Granular 9 9), carryVS (cvs [9])))])
      Wide.PeerDependencyRel.empty (granW g) (embedPkgW (1, 1)).
  Example c_lift :
    Wide.PackageSet.equal (Wide.inst_real (lift g coreC))
      (Wide.inst_real liftC) &&
    Wide.Source.DependencyRel.equal (Wide.inst_deps (lift g coreC))
      (Wide.inst_deps liftC) &&
    Wide.PeerDependencyRel.equal (Wide.inst_peers (lift g coreC))
      (Wide.inst_peers liftC) &&
    wpEq (Wide.inst_root (lift g coreC)) (Wide.inst_root liftC) = true.
  Proof. reflexivity. Qed.

  (* (O) Another ecosystem's name, entering through Orig: (1,1) needs
     Orig 5 at 3.  It is carried, as a core name; 1 stays recognised. *)
  Definition coreO := mkCore [gr 1 1; (ReducedN.Orig 5, ReducedV.Orig 3)]
    [(gr 1 1, (ReducedN.Orig 5, cvs [3]))] (gr 1 1).
  Example O_lift :
    Wide.PackageSet.equal (Wide.inst_real (lift g coreO))
      (Wide.PackageSet.ofList
         [embedPkgW (1, 1); fromCore (ReducedN.Orig 5, ReducedV.Orig 3)]) &&
    Wide.Source.DependencyRel.equal (Wide.inst_deps (lift g coreO))
      (Wide.Source.DependencyRel.ofList
         [(embedPkgW (1, 1),
           (NW.Carried (ReducedN.Orig 5), carryVS (cvs [3])))]) &&
    Wide.PeerDependencyRel.is_empty (Wide.inst_peers (lift g coreO)) &&
    wpEq (Wide.inst_root (lift g coreO)) (embedPkgW (1, 1)) = true.
  Proof. reflexivity. Qed.
End Examples.
