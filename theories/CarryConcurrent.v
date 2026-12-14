From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Concurrent.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Concurrent's lift.  W is Concurrent over wider names and
   versions.  A name is an original name (Orig) or a core name (Carried);
   a version is an original version (Orig) or a core version (Carried).  The
   lift is given g: an original version v has granularity g v, and every
   carried version one granularity of its own, ε.  A granular core package
   (Granular n (g v), Orig v) has two readings: the original package
   (Orig n, Orig v), or itself; every other core package has one, itself.
   Decode reads a granular package as original where the lift's instance
   has that original package, and drops the intermediates of the split
   dependencies it has: the reduction's decode on what the instance
   recognises, and the identity on everything it carries.  Encode is the
   reduction's encode on those split dependencies, and the identity
   elsewhere. *)
Module CarryConcurrent (N V G : UsualOrderedType).
  Module CN := Concurrent N V G.
  Module C := CN.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus CN.AsReduction.
    Import CN.Reduction.
    Module NW := LiftedUOT N ReducedN_OT.
    Module VW := LiftedUOT V ReducedV_OT.
    Module GW := SumUOT G UnitOT.
    Module Wide := Concurrent NW VW GW.
    Module W := Wide.AsReduction.
    Module NEqb := UOTEqb N.
    Module VEqb := UOTEqb V.
    Module GWEqb := UOTEqb GW.

    (* The lift takes only what the reduction erases, the granularity; the
       root it reads off the core. *)
    Definition CarryInput := (V.t -> G.t)%type.
    Definition carryInput (I : CN.Inst) : CarryInput := CN.inst_gran I.

    (* ε is inr tt: one granularity for every carried version, so a carried
       name has at most one version in a resolution, as a core name does. *)
    Definition granW (g : V.t -> G.t) (y : VW.t) : GW.t :=
      match y with VW.Orig v => inl (g v) | VW.Carried _ => inr tt end.

    Definition fromCore (q : C.Package.t) : Wide.Package.t :=
      (NW.Carried (fst q), VW.Carried (snd q)).

    Definition origW (n : N.t) (v : V.t) : Wide.Package.t :=
      (NW.Orig n, VW.Orig v).

    (* The codec is given only J, so it reads g off J's granularity.  Mixed
       packages, an original name with a core version or the reverse, have
       no core package. *)
    Definition toCore (J : Wide.Inst) (p : Wide.Package.t) :
        option C.Package.t :=
      match p with
      | (NW.Orig n, VW.Orig v) =>
          match Wide.inst_gran J (VW.Orig v) with
          | inl w => Some (ReducedN.Granular n w, ReducedV.Orig v)
          | inr _ => None
          end
      | (NW.Carried k, VW.Carried y) => Some (k, y)
      | _ => None
      end.

    Lemma toCore_fromCore : forall J q, toCore J (fromCore q) = Some q.
    Proof. intros J [k y]; reflexivity. Qed.

    Lemma gwEqb_inl : forall w w', GWEqb.eqb (inl w) (inl w') = granEqb w w'.
    Proof.
      intros w w'; apply Bool.eq_iff_eq_true.
      rewrite GWEqb.eqb_true_iff, granEqb_iff.
      split; [intro E; injection E; auto | intros ->; reflexivity].
    Qed.

    (* An instance of Concurrent, read in the wider names. *)
    Definition embedPkgW (p : CN.Package.t) : Wide.Package.t :=
      origW (fst p) (snd p).

    Module SOp := SetOps CN.Package Wide.Package CN.PackageSet Wide.PackageSet.
    Module SOv := SetOps V VW CN.VSet Wide.VSet.
    Module SOd := SetOps CN.Source.DependencyElt Wide.Source.DependencyElt
      CN.Source.DependencyRel Wide.Source.DependencyRel.
    Module SOr := SetOps CN.ParentElt Wide.ParentElt CN.ParentRel
      Wide.ParentRel.

    Definition embedVSW (vs : CN.VSet.t) : Wide.VSet.t := SOv.map VW.Orig vs.

    Definition embedDepW (e : CN.Source.DependencyElt.t) :
        Wide.Source.DependencyElt.t :=
      (embedPkgW (fst e), (NW.Orig (fst (snd e)), embedVSW (snd (snd e)))).

    Definition embedW (I : CN.Inst) : Wide.Inst :=
      Wide.MkInst (SOp.map embedPkgW (CN.inst_real I))
        (SOd.map embedDepW (CN.inst_deps I))
        (granW (CN.inst_gran I)) (embedPkgW (CN.inst_root I)).

    Definition embedSetW (S : CN.PackageSet.t) : Wide.PackageSet.t :=
      SOp.map embedPkgW S.

    Definition embedParW (pi : CN.ParentRel.t) : Wide.ParentRel.t :=
      SOr.map (fun c => (embedPkgW (fst c), embedPkgW (snd c))) pi.

    (* A split dependency of J from an original package on an original name:
       the reduction gives it intermediates. *)
    Definition splitSrc (J : Wide.Inst) (e : Wide.Source.DependencyElt.t) :
        option (N.t * V.t * N.t) :=
      match e with
      | ((NW.Orig n, VW.Orig v), (NW.Orig m, vs)) =>
          if Wide.Reduction.isSplitb (Wide.inst_gran J) vs then Some (n, v, m)
          else None
      | _ => None
      end.

    Definition recognisedInt (J : Wide.Inst) (n : N.t) (v : V.t) (m : N.t) :
        bool :=
      Wide.Source.DependencyRel.exists_ (fun e =>
          match splitSrc J e with
          | Some (n', v', m') =>
              NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
          | None => false
          end) (Wide.inst_deps J).

    Module SOe := SetOps Wide.Package C.Package Wide.PackageSet C.PackageSet.
    Module SOdc := SetOps Wide.Source.DependencyElt C.Package
      Wide.Source.DependencyRel C.PackageSet.
    Module SOvc := SetOps VW C.Package Wide.VSet C.PackageSet.

    (* The reduction's encode on J's split dependencies: a chosen parent
       version brings its intermediate.  Every package maps by toCore. *)
    Definition intermediatesW (J : Wide.Inst) (S : Wide.PackageSet.t)
        (pi : Wide.ParentRel.t) (e : Wide.Source.DependencyElt.t) :
        C.PackageSet.t :=
      match splitSrc J e with
      | Some (n, v, m) =>
          if Wide.PackageSet.mem (fst e) S then
            SOvc.filterMap (fun y =>
                match Wide.inst_gran J y with
                | inl w =>
                    if Wide.PackageSet.mem (NW.Orig m, y) S &&
                       Wide.ParentRel.mem ((NW.Orig m, y), fst e) pi
                    then Some (ReducedN.Intermediate n v m, ReducedV.Gran w)
                    else None
                | inr _ => None
                end) (snd (snd e))
          else C.PackageSet.empty
      | None => C.PackageSet.empty
      end.

    Definition encodeW' (J : Wide.Inst) (S : Wide.PackageSet.t)
        (pi : Wide.ParentRel.t) :
        C.PackageSet.t :=
      C.PackageSet.union (SOe.filterMap (toCore J) S)
        (SOdc.unionMap (intermediatesW J S pi) (Wide.inst_deps J)).

    (* The reduction's decode where J recognises: a granular package is read
       as original when J has that original package at that granularity,
       and the intermediates of J's split dependencies are dropped.
       Anything else is carried. *)
    Definition decodePkg (J : Wide.Inst) (q : C.Package.t) :
        option Wide.Package.t :=
      match q with
      | (ReducedN.Granular n w, ReducedV.Orig v) =>
          if Wide.PackageSet.mem (origW n v) (Wide.inst_real J) &&
             GWEqb.eqb (inl w) (Wide.inst_gran J (VW.Orig v))
          then Some (origW n v) else Some (fromCore q)
      | (ReducedN.Intermediate n v m, _) =>
          if recognisedInt J n v m then None else Some (fromCore q)
      | _ => Some (fromCore q)
      end.

    Module SOcw := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.
    Definition decodeSetW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.PackageSet.t :=
      SOcw.filterMap (decodePkg J) S'.

    (* The parents: as the reduction's, for every dependency of J, asking
       for the intermediate only where J's dependency is split. *)
    Definition intOK (J : Wide.Inst) (S' : C.PackageSet.t)
        (e : Wide.Source.DependencyElt.t) (y : VW.t) : bool :=
      match splitSrc J e, Wide.inst_gran J y with
      | Some (n, v, m), inl w =>
          C.PackageSet.mem (ReducedN.Intermediate n v m, ReducedV.Gran w) S'
      | _, _ => true
      end.

    Module SOvq := SetOps VW Wide.ParentElt Wide.VSet Wide.ParentRel.
    Module SOdq := SetOps Wide.Source.DependencyElt Wide.ParentElt
      Wide.Source.DependencyRel Wide.ParentRel.

    Definition parentsOf (J : Wide.Inst) (S' : C.PackageSet.t)
        (S : Wide.PackageSet.t) (e : Wide.Source.DependencyElt.t) :
        Wide.ParentRel.t :=
      SOvq.filterMap (fun y =>
          if Wide.PackageSet.mem (fst e) S &&
             Wide.PackageSet.mem (fst (snd e), y) S && intOK J S' e y
          then Some ((fst (snd e), y), fst e) else None) (snd (snd e)).

    Definition decodeParW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.ParentRel.t :=
      SOdq.unionMap (parentsOf J S' (decodeSetW J S')) (Wide.inst_deps J).

    (* W's resolution is the pair of a package set and its parents. *)
    Definition encodeW (J : Wide.Inst) (x : W.Resolution) :
        C.PackageSet.t :=
      encodeW' J (fst x) (snd x).
    Definition decodeW (J : Wide.Inst) (S' : C.PackageSet.t) :
        W.Resolution :=
      (decodeSetW J S', decodeParW J S').

    (* The codec on the reduction's output. *)
    Lemma embedPkgW_injective : forall p q, embedPkgW p = embedPkgW q -> p = q.
    Proof.
      intros [n v] [n' v'] E; unfold embedPkgW, origW in E;
        cbn [fst snd] in E; injection E as -> ->; reflexivity.
    Qed.

    Lemma mem_embedSetW : forall S p,
        Wide.PackageSet.In p (embedSetW S) <->
        exists q, CN.PackageSet.In q S /\ p = embedPkgW q.
    Proof. intros; apply SOp.mem_map. Qed.

    Lemma embedPkgW_in : forall S q,
        Wide.PackageSet.In (embedPkgW q) (embedSetW S) <->
        CN.PackageSet.In q S.
    Proof.
      intros S q; apply SOp.mem_map_inj; apply embedPkgW_injective.
    Qed.

    Lemma embedParW_in : forall pi a b,
        Wide.ParentRel.In (embedPkgW a, embedPkgW b) (embedParW pi) <->
        CN.ParentRel.In (a, b) pi.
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
        exists a b, CN.ParentRel.In (a, b) pi /\
          c = (embedPkgW a, embedPkgW b).
    Proof.
      intros pi c; unfold embedParW; rewrite SOr.mem_map; split.
      - intros [[a b] [H ->]]; exists a, b; auto.
      - intros [a [b [H ->]]]; exists (a, b); auto.
    Qed.

    Lemma mem_embedVSW : forall vs y,
        Wide.VSet.In y (embedVSW vs) <->
        exists u, CN.VSet.In u vs /\ y = VW.Orig u.
    Proof. intros; apply SOv.mem_map. Qed.

    Lemma isSplit_embedVSW : forall g vs,
        Wide.Reduction.IsSplit (granW g) (embedVSW vs) <-> IsSplit g vs.
    Proof.
      intros g vs; split.
      - intros [y [y' [Hy [Hy' Hn]]]].
        apply mem_embedVSW in Hy, Hy'.
        destruct Hy as [u [Hu ->]], Hy' as [u' [Hu' ->]].
        exists u, u'; repeat split; try assumption.
        intro E; apply Hn; cbn [granW]; rewrite E; reflexivity.
      - intros [u [u' [Hu [Hu' Hn]]]].
        exists (VW.Orig u), (VW.Orig u').
        split; [apply mem_embedVSW; exists u; auto |].
        split; [apply mem_embedVSW; exists u'; auto |].
        cbn [granW]; intro E; injection E as E; exact (Hn E).
    Qed.

    Lemma isSplitb_embedVSW : forall g vs,
        Wide.Reduction.isSplitb (granW g) (embedVSW vs) = isSplitb g vs.
    Proof.
      intros g vs; apply Bool.eq_iff_eq_true.
      rewrite Wide.Reduction.isSplitb_iff, isSplitb_iff; apply isSplit_embedVSW.
    Qed.

    Lemma splitSrc_embedW : forall I n v m vs,
        splitSrc (embedW I) (embedDepW ((n, v), (m, vs))) =
        if isSplitb (CN.inst_gran I) vs then Some (n, v, m) else None.
    Proof.
      intros I n v m vs; unfold splitSrc, embedDepW, embedPkgW, origW.
      cbn [fst snd embedW Wide.inst_gran]; rewrite isSplitb_embedVSW.
      reflexivity.
    Qed.

    Lemma mem_embedW_deps : forall I e,
        Wide.Source.DependencyRel.In e (Wide.inst_deps (embedW I)) <->
        exists d, CN.Source.DependencyRel.In d (CN.inst_deps I) /\
          e = embedDepW d.
    Proof. intros; apply SOd.mem_map. Qed.

    Lemma mem_real_embedW : forall I n v,
        Wide.PackageSet.In (origW n v) (Wide.inst_real (embedW I)) <->
        CN.PackageSet.In (n, v) (CN.inst_real I).
    Proof.
      intros I n v; cbn [embedW Wide.inst_real]; rewrite SOp.mem_map; split.
      - intros [[n' v'] [H E]]; unfold embedPkgW, origW in E;
          cbn [fst snd] in E; injection E as -> ->; exact H.
      - intro H; exists (n, v); auto.
    Qed.

    Lemma recognisedInt_embedW : forall I n v m,
        recognisedInt (embedW I) n v m = true <->
        exists vs, CN.Source.DependencyRel.In ((n, v), (m, vs))
                     (CN.inst_deps I) /\ IsSplit (CN.inst_gran I) vs.
    Proof.
      intros I n v m; unfold recognisedInt;
        rewrite Wide.Source.DependencyRel.exists_spec'; split.
      - intros [e [He Hb]]; apply mem_embedW_deps in He.
        destruct He as [[[n' v'] [m' vs]] [Hd ->]].
        rewrite splitSrc_embedW in Hb.
        destruct (isSplitb (CN.inst_gran I) vs) eqn:Hs; [| discriminate Hb].
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Hb.
        destruct Hb as [[-> ->] ->]; exists vs; split;
          [exact Hd | apply isSplitb_iff; exact Hs].
      - intros [vs [Hd Hs]].
        exists (embedDepW ((n, v), (m, vs))); split;
          [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
        rewrite splitSrc_embedW, (proj2 (isSplitb_iff _ _) Hs).
        rewrite !NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
    Qed.

    Theorem encodeW_embedW : forall I S pi,
        encodeW' (embedW I) (embedSetW S) (embedParW pi) =
        coreResolution I S pi.
    Proof.
      intros I S pi; set (g := CN.inst_gran I).
      apply C.PackageSet.ext; intro q; unfold encodeW'.
      rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap,
        mem_coreResolution; split.
      - intros [[p [Hp Ht]] | [e [He Hq]]].
        + apply mem_embedSetW in Hp; destruct Hp as [[n v] [Hp ->]].
          unfold embedPkgW, origW, toCore in Ht;
            cbn [fst snd embedW Wide.inst_gran granW] in Ht.
          injection Ht as <-; apply CoreGranular; exact Hp.
        + apply mem_embedW_deps in He.
          destruct He as [[[n v] [m vs]] [Hd ->]].
          unfold intermediatesW in Hq.
          rewrite splitSrc_embedW in Hq; fold g in Hq.
          destruct (isSplitb g vs) eqn:Hs;
            [| destruct (SOvc.empty_in _ Hq)].
          cbn [embedDepW fst snd] in Hq.
          destruct (Wide.PackageSet.mem (embedPkgW (n, v)) (embedSetW S))
            eqn:Hm; [| destruct (SOvc.empty_in _ Hq)].
          apply SOvc.mem_filterMap in Hq.
          destruct Hq as [y [Hy Hf]]; apply mem_embedVSW in Hy.
          destruct Hy as [u [Hu ->]].
          cbn [embedW Wide.inst_gran granW] in Hf.
          match type of Hf with
          | (if ?b then _ else _) = _ => destruct b eqn:Hb; [| discriminate Hf]
          end.
          injection Hf as <-.
          rewrite andb_true_iff, Wide.PackageSet.mem_spec,
            Wide.ParentRel.mem_spec in Hb.
          destruct Hb as [Hmu Hpi].
          change (NW.Orig m, VW.Orig u) with (embedPkgW (m, u)) in Hmu, Hpi.
          apply Wide.PackageSet.mem_spec, embedPkgW_in in Hm.
          apply embedPkgW_in in Hmu; apply embedParW_in in Hpi.
          apply isSplitb_iff in Hs.
          exact (CoreIntermediate S pi (CN.inst_deps I) g n v m vs u
                   Hd Hm Hs Hmu Hu Hpi).
      - intros [n v Hp | n v m vs u Hd Hnv Hs Hmu Hu Hpi].
        + left; exists (embedPkgW (n, v)); split;
            [apply embedPkgW_in; exact Hp | reflexivity].
        + right; exists (embedDepW ((n, v), (m, vs))); split;
            [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
          unfold intermediatesW; rewrite splitSrc_embedW; fold g.
          rewrite (proj2 (isSplitb_iff g vs) Hs).
          cbn [embedDepW fst snd].
          rewrite (proj2 (Wide.PackageSet.mem_spec _ _)
                     (proj2 (embedPkgW_in _ _) Hnv)).
          apply SOvc.mem_filterMap; exists (VW.Orig u); split;
            [apply mem_embedVSW; exists u; auto |].
          cbn [embedW Wide.inst_gran granW].
          match goal with
          | |- (if ?b then _ else _) = _ =>
              replace b with true; [reflexivity |]
          end.
          symmetry; apply andb_true_iff; split.
          * apply Wide.PackageSet.mem_spec.
            exact (proj2 (embedPkgW_in _ (m, u)) Hmu).
          * apply Wide.ParentRel.mem_spec.
            exact (proj2 (embedParW_in _ (m, u) (n, v)) Hpi).
    Qed.

    Lemma decodeSetW_embedW : forall I S',
        C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
        decodeSetW (embedW I) S' =
        embedSetW (concurrentResolution (CN.inst_gran I) S').
    Proof.
      intros I S' Hsub.
      apply Wide.PackageSet.ext; intro p; unfold decodeSetW.
      rewrite SOcw.mem_filterMap, mem_embedSetW; split.
      - intros [q [Hq Hd]]; pose proof (Hsub _ Hq) as Hr.
        unfold reduce in Hr; cbn [C.inst_real] in Hr.
        apply mem_reduceReal in Hr.
        destruct Hr as [n v Hnv | n v m vs u Hd' Hs Hu].
        + cbn [decodePkg] in Hd.
          rewrite (proj2 (Wide.PackageSet.mem_spec _ _)
                     (proj2 (mem_real_embedW I n v) Hnv)) in Hd.
          cbn [embedW Wide.inst_gran granW andb] in Hd.
          rewrite GWEqb.eqb_refl in Hd.
          injection Hd as <-; exists (n, v); split; [| reflexivity].
          apply mem_concurrentResolution; exact Hq.
        + cbn [decodePkg] in Hd.
          rewrite (proj2 (recognisedInt_embedW I n v m)
                     (ex_intro _ vs (conj Hd' Hs))) in Hd.
          discriminate Hd.
      - intros [[n v] [Hc ->]]; apply mem_concurrentResolution in Hc.
        exists (embedPkg (CN.inst_gran I) (n, v)); split; [exact Hc |].
        pose proof (embedPkg_mem_reduceReal I (n, v) (Hsub _ Hc)) as Hr.
        unfold embedPkg; cbn [fst snd decodePkg].
        rewrite (proj2 (Wide.PackageSet.mem_spec _ _)
                   (proj2 (mem_real_embedW I n v) Hr)).
        cbn [embedW Wide.inst_gran granW andb]; rewrite GWEqb.eqb_refl.
        reflexivity.
    Qed.

    Theorem decodeW_embedW : forall I S',
        C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
        decodeSetW (embedW I) S' =
          embedSetW (concurrentResolution (CN.inst_gran I) S') /\
        decodeParW (embedW I) S' = embedParW (parents I S').
    Proof.
      intros I S' Hsub.
      pose proof (decodeSetW_embedW I S' Hsub) as ES; split; [exact ES |].
      unfold decodeParW; rewrite ES.
      apply Wide.ParentRel.ext; intros [c p].
      rewrite SOdq.mem_unionMap, mem_embedParW; split.
      - intros [e [He Hc]]; apply mem_embedW_deps in He.
        destruct He as [[[n v] [m vs]] [Hd ->]].
        unfold parentsOf in Hc; apply SOvq.mem_filterMap_if in Hc.
        destruct Hc as [y [Hy [Hb Ec]]]; cbn [embedDepW fst snd] in Hy, Hb, Ec.
        apply mem_embedVSW in Hy; destruct Hy as [u [Hu ->]].
        injection Ec as -> ->.
        change (NW.Orig m, VW.Orig u) with (embedPkgW (m, u)) in Hb.
        rewrite !andb_true_iff in Hb.
        destruct Hb as [[Hnv Hmu] Hi].
        apply Wide.PackageSet.mem_spec, embedPkgW_in, mem_concurrentResolution
          in Hnv, Hmu.
        exists (m, u), (n, v); split; [| reflexivity].
        apply mem_parents; exists vs; repeat split; try assumption.
        intro Hs; unfold intOK in Hi; rewrite splitSrc_embedW in Hi;
          rewrite (proj2 (isSplitb_iff _ _) Hs) in Hi.
        cbn [embedW Wide.inst_gran granW] in Hi.
        apply C.PackageSet.mem_spec; exact Hi.
      - intros [[m u] [[n v] [Hp E]]]; injection E as -> ->.
        apply mem_parents in Hp.
        destruct Hp as (vs & Hd & Hu & Hnv & Hmu & Hs).
        exists (embedDepW ((n, v), (m, vs))); split;
          [apply mem_embedW_deps; exists ((n, v), (m, vs)); auto |].
        unfold parentsOf; apply SOvq.mem_filterMap_if.
        exists (VW.Orig u); cbn [embedDepW fst snd].
        split; [apply mem_embedVSW; exists u; auto |].
        split; [| reflexivity].
        change (NW.Orig m, VW.Orig u) with (embedPkgW (m, u)).
        rewrite !andb_true_iff, !Wide.PackageSet.mem_spec, !embedPkgW_in,
          !mem_concurrentResolution.
        split; [split; [exact Hnv | exact Hmu] |].
        unfold intOK; rewrite splitSrc_embedW.
        destruct (isSplitb (CN.inst_gran I) vs) eqn:Es; [| reflexivity].
        cbn [embedW Wide.inst_gran granW].
        apply C.PackageSet.mem_spec, Hs, isSplitb_iff; exact Es.
    Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus CN.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import CN.Reduction Codec.

    Definition RoundTripHyp (I : CN.AsReduction.Inst) :=
      CN.Source.FunctionalInName (CN.inst_deps I).
    Definition ResolutionsHyp (_ : CN.AsReduction.Inst)
        (_ : CN.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I Sp (_ : ResolutionsHyp I Sp) :=
      Lifting.concurrent_lift_resolutions I (fst Sp) (snd Sp).
    Definition lift_idempotent := Lifting.concurrent_lift_idempotent.

    Module KEqb := UOTEqb ReducedN_OT.
    Module WEqb := UOTEqb ReducedV_OT.

    (* Equality of core packages by components: PairUOT's eq_dec rewrites
       with an opaque proof, and would not reduce under reflexivity. *)
    Definition qeqb (p q : C.Package.t) : bool :=
      KEqb.eqb (fst p) (fst q) && WEqb.eqb (snd p) (snd q).

    (* The slot an edge from q takes for an original name: a granular name at
       its granularity, or q's own intermediate.  A Concurrent package has
       one parent version per name, so an original name is read as original
       only where each source fills one slot for it. *)
    Definition slotOf (q : C.Package.t) (k : ReducedN.t) :
        option (N.t * option G.t) :=
      match k with
      | ReducedN.Granular m w => Some (m, Some w)
      | ReducedN.Intermediate n v m =>
          match q with
          | (ReducedN.Granular n' _, ReducedV.Orig v') =>
              if NEqb.eqb n n' && VEqb.eqb v v' then Some (m, None) else None
          | _ => None
          end
      | ReducedN.Orig _ => None
      end.

    Definition slotEqb (a b : option G.t) : bool :=
      match a, b with
      | Some w, Some w' => granEqb w w'
      | None, None => true
      | _, _ => false
      end.

    (* An original name m is read as original when every real granular
       package of m is an original version at its granularity under g, and
       every source fills one slot for m. *)
    Definition recName (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (m : N.t) : bool :=
      C.PackageSet.for_all (fun q =>
          match q with
          | (ReducedN.Granular m' w, ReducedV.Orig v) =>
              negb (NEqb.eqb m' m) || granEqb w (g v)
          | (ReducedN.Granular m' _, ReducedV.Gran _) => negb (NEqb.eqb m' m)
          | _ => true
          end) R' &&
      C.DependencyRel.for_all (fun e1 => C.DependencyRel.for_all (fun e2 =>
          negb (qeqb (fst e1) (fst e2)) ||
          match slotOf (fst e1) (fst (snd e1)),
                slotOf (fst e2) (fst (snd e2)) with
          | Some (m1, s1), Some (m2, s2) =>
              negb (NEqb.eqb m1 m && NEqb.eqb m2 m) || slotEqb s1 s2
          | _, _ => true
          end) D') D'.

    Definition intoInt (n : N.t) (v : V.t) (m : N.t) (e : C.DependencyElt.t) :
        bool :=
      KEqb.eqb (fst (snd e)) (ReducedN.Intermediate n v m).

    Definition fromIntAt (n : N.t) (v : V.t) (m : N.t) (w : G.t)
        (e : C.DependencyElt.t) : bool :=
      qeqb (fst e) (ReducedN.Intermediate n v m, ReducedV.Gran w).

    Definition ownSrc (g : V.t -> G.t) (n : N.t) (v : V.t) (q : C.Package.t) :
        bool :=
      match q with
      | (ReducedN.Granular n' w, ReducedV.Orig v') =>
          NEqb.eqb n n' && VEqb.eqb v v' && granEqb w (g v)
      | _ => false
      end.

    (* The intermediate at w can meet every edge into its name. *)
    Definition admW (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (n : N.t) (v : V.t) (m : N.t) (w : G.t) : bool :=
      C.PackageSet.mem (ReducedN.Intermediate n v m, ReducedV.Gran w) R' &&
      C.DependencyRel.for_all (fun e =>
          negb (intoInt n v m e) || C.VSet.mem (ReducedV.Gran w) (snd (snd e)))
        D'.

    Module SOvw := SetOps ReducedV_OT VW C.VSet Wide.VSet.
    Module SOtw := SetOps C.DependencyElt VW C.DependencyRel Wide.VSet.

    (* The original versions of a granular name at w: the others name no
       real package of an original name. *)
    Definition origsAt (g : V.t -> G.t) (w : G.t) (ws : C.VSet.t) :
        Wide.VSet.t :=
      SOvw.filterMap (fun y =>
          match y with
          | ReducedV.Orig u => if granEqb (g u) w then Some (VW.Orig u)
            else None
          | ReducedV.Gran _ => None
          end) ws.

    Definition carriedVS (ws : C.VSet.t) : Wide.VSet.t :=
      SOvw.map VW.Carried ws.

    (* The versions the intermediates of (n, v, m) carry: u, when the
       intermediate at g u is admissible and every edge from it admits u. *)
    Definition fanVS (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (n : N.t) (v : V.t) (m : N.t) : Wide.VSet.t :=
      Wide.VSet.filter (fun y =>
          match y with
          | VW.Orig u =>
              admW R' D' n v m (g u) &&
              C.DependencyRel.for_all (fun e =>
                  negb (fromIntAt n v m (g u) e) ||
                  C.VSet.mem (ReducedV.Orig u) (snd (snd e))) D'
          | VW.Carried _ => false
          end)
        (SOtw.unionMap (fun e =>
            match fst e with
            | (ReducedN.Intermediate n' v' m', ReducedV.Gran w) =>
                if NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
                then origsAt g w (snd (snd e)) else Wide.VSet.empty
            | _ => Wide.VSet.empty
            end) D').

    (* The intermediates of (n, v, m) are read as the reduction's: n and m
       are read as original; every edge into them is from (n, v) at g v;
       none has an original version; each admissible one has edges, all to
       its granular name of m; none is the root; and the versions they
       carry have two granularities, so the dependency is split. *)
    Definition recInt (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (r' : C.Package.t) (n : N.t) (v : V.t)
        (m : N.t) : bool :=
      recName g R' D' n && recName g R' D' m &&
      C.DependencyRel.exists_ (intoInt n v m) D' &&
      C.DependencyRel.for_all (fun e1 => C.DependencyRel.for_all (fun e2 =>
          negb (intoInt n v m e1 && intoInt n v m e2) ||
          (qeqb (fst e1) (fst e2) && ownSrc g n v (fst e1))) D') D' &&
      C.PackageSet.for_all (fun q =>
          match q with
          | (ReducedN.Intermediate n' v' m', ReducedV.Orig _) =>
              negb (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m')
          | (ReducedN.Intermediate n' v' m', ReducedV.Gran w) =>
              negb (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m' &&
                    admW R' D' n v m w) ||
              (C.DependencyRel.exists_ (fromIntAt n v m w) D' &&
               C.DependencyRel.for_all (fun e =>
                   negb (fromIntAt n v m w e) ||
                   KEqb.eqb (fst (snd e)) (ReducedN.Granular m w)) D')
          | _ => true
          end) R' &&
      negb (KEqb.eqb (fst r') (ReducedN.Intermediate n v m)) &&
      Wide.Reduction.isSplitb (granW g) (fanVS g R' D' n v m).

    (* Read as original only at g's granularity, so that the reading is
       injective. *)
    Definition readPkg (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (q : C.Package.t) : Wide.Package.t :=
      match q with
      | (ReducedN.Granular n w, ReducedV.Orig v) =>
          if recName g R' D' n && granEqb w (g v) then origW n v
          else fromCore q
      | _ => fromCore q
      end.

    Definition isRecInt (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (r' : C.Package.t) (q : C.Package.t) : bool :=
      match fst q with
      | ReducedN.Intermediate n v m => recInt g R' D' r' n v m
      | _ => false
      end.

    Definition readOpt (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (r' : C.Package.t) (q : C.Package.t) :
        option Wide.Package.t :=
      if isRecInt g R' D' r' q then None else Some (readPkg g R' D' q).

    Definition tgtW (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (r' : C.Package.t) (k : ReducedN.t)
        (ws : C.VSet.t) : NW.t * Wide.VSet.t :=
      match k with
      | ReducedN.Granular m w =>
          if recName g R' D' m then (NW.Orig m, origsAt g w ws)
          else (NW.Carried k, carriedVS ws)
      | ReducedN.Intermediate n v m =>
          if recInt g R' D' r' n v m then (NW.Orig m, fanVS g R' D' n v m)
          else if C.VSet.is_empty ws then (NW.Orig m, Wide.VSet.empty)
          else (NW.Carried k, carriedVS ws)
      | ReducedN.Orig _ => (NW.Carried k, carriedVS ws)
      end.

    Definition liftDep (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (r' : C.Package.t) (e : C.DependencyElt.t) :
        option Wide.Source.DependencyElt.t :=
      if isRecInt g R' D' r' (fst e) then None
      else Some (readPkg g R' D' (fst e),
                 tgtW g R' D' r' (fst (snd e)) (snd (snd e))).

    Module SOdw := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel
      Wide.Source.DependencyRel.

    Definition liftAt (g : V.t -> G.t) (R' : C.PackageSet.t)
        (D' : C.DependencyRel.t) (r' : C.Package.t) : Wide.Inst :=
      Wide.MkInst (SOcw.filterMap (readOpt g R' D' r') R')
        (SOdw.filterMap (liftDep g R' D' r') D') (granW g)
        (readPkg g R' D' r').

    Definition lift (g : CarryInput) (I' : C.Inst) : Wide.Inst :=
      liftAt g (C.inst_real I') (C.inst_deps I') (C.inst_root I').

    Lemma qeqb_iff : forall p q, qeqb p q = true <-> p = q.
    Proof.
      intros [a b] [c d]; unfold qeqb; cbn [fst snd].
      rewrite andb_true_iff, KEqb.eqb_true_iff, WEqb.eqb_true_iff.
      split; [intros [-> ->]; reflexivity | intro E; injection E; auto].
    Qed.

    Lemma slotEqb_iff : forall a b, slotEqb a b = true <-> a = b.
    Proof.
      intros [w |] [w' |]; cbn [slotEqb]; try (split; congruence).
      rewrite granEqb_iff; split; congruence.
    Qed.

    Lemma slotOf_own : forall n w0 v m,
        slotOf (ReducedN.Granular n w0, ReducedV.Orig v)
          (ReducedN.Intermediate n v m) =
        Some (m, None).
    Proof.
      intros; cbn [slotOf]; rewrite NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
    Qed.

    Lemma ownSrc_spec : forall g n v q,
        ownSrc g n v q = true <-> q =
          (ReducedN.Granular n (g v), ReducedV.Orig v).
    Proof.
      intros g n v [[n0 | n' w0 | a b c] [v' | y]]; cbn [ownSrc];
        try (split; [discriminate | intro E; discriminate E]).
      rewrite !andb_true_iff, NEqb.eqb_true_iff, VEqb.eqb_true_iff,
        granEqb_iff; split.
      - intros [[-> ->] ->]; reflexivity.
      - intro E; injection E as -> -> ->; auto.
    Qed.

    Lemma mem_origsAt : forall g w ws y,
        Wide.VSet.In y (origsAt g w ws) <->
        exists u, y = VW.Orig u /\ g u = w /\ C.VSet.In (ReducedV.Orig u) ws.
    Proof.
      intros g w ws y; unfold origsAt; rewrite SOvw.mem_filterMap; split.
      - intros [[u | w'] [H E]]; cbv beta iota in E; [| discriminate E].
        destruct (granEqb (g u) w) eqn:B; [| discriminate E].
        apply granEqb_iff in B; injection E as <-; exists u; auto.
      - intros [u [-> [Hg H]]]; exists (ReducedV.Orig u); split; [exact H |].
        cbv beta iota; rewrite (proj2 (granEqb_iff _ _) Hg); reflexivity.
    Qed.

    Lemma mem_carriedVS : forall ws y,
        Wide.VSet.In y (carriedVS ws) <->
        exists y0, y = VW.Carried y0 /\ C.VSet.In y0 ws.
    Proof.
      intros ws y; unfold carriedVS; rewrite SOvw.mem_map; split;
        intros [y0 [H1 H2]]; exists y0; auto.
    Qed.

    Lemma isSplitb_origsAt : forall g w ws,
        Wide.Reduction.isSplitb (granW g) (origsAt g w ws) = false.
    Proof.
      intros g w ws;
        destruct (Wide.Reduction.isSplitb (granW g) (origsAt g w ws)) eqn:E;
        [| reflexivity].
      apply Wide.Reduction.isSplitb_iff in E.
      destruct E as [y [y' [Hy [Hy' Hn]]]].
      apply mem_origsAt in Hy, Hy'.
      destruct Hy as [u [-> [Hu _]]], Hy' as [u' [-> [Hu' _]]].
      exfalso; apply Hn; cbn [granW]; rewrite Hu, Hu'; reflexivity.
    Qed.

    Lemma isSplitb_emptyW : forall g,
        Wide.Reduction.isSplitb (granW g) Wide.VSet.empty = false.
    Proof.
      intro g; destruct (Wide.Reduction.isSplitb (granW g) Wide.VSet.empty)
        eqn:E; [| reflexivity].
      apply Wide.Reduction.isSplitb_iff in E.
      destruct E as [y [_ [Hy _]]]; destruct (Wide.VSet.empty_spec Hy).
    Qed.

    Lemma intoInt_iff : forall n v m e,
        intoInt n v m e = true <-> fst (snd e) = ReducedN.Intermediate n v m.
    Proof. intros; apply KEqb.eqb_true_iff. Qed.

    Lemma fromIntAt_iff : forall n v m w e,
        fromIntAt n v m w e = true <->
        fst e = (ReducedN.Intermediate n v m, ReducedV.Gran w).
    Proof. intros; apply qeqb_iff. Qed.

    Section LiftAt.
    Variables (g : V.t -> G.t) (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t).

    Definition Lft : Wide.Inst := liftAt g R' D' r'.

    Definition RecNameP (m : N.t) : Prop :=
      (forall w y, C.PackageSet.In (ReducedN.Granular m w, y) R' ->
         exists v, y = ReducedV.Orig v /\ w = g v)
      /\
      (forall q k1 ws1 k2 ws2 s1 s2,
         C.DependencyRel.In (q, (k1, ws1)) D' ->
         C.DependencyRel.In (q, (k2, ws2)) D' ->
         slotOf q k1 = Some (m, s1) -> slotOf q k2 = Some (m, s2) -> s1 = s2).

    Lemma recName_spec : forall m, recName g R' D' m = true <-> RecNameP m.
    Proof.
      intro m; unfold recName, RecNameP.
      rewrite andb_true_iff, C.PackageSet.for_all_spec',
        C.DependencyRel.for_all_spec'.
      split; intros [H1 H2]; split.
      - intros w y Hq; specialize (H1 _ Hq); cbv beta iota in H1.
        destruct y as [v | y]; rewrite NEqb.eqb_refl in H1;
          cbn [negb orb] in H1; [| discriminate H1].
        apply granEqb_iff in H1; exists v; auto.
      - intros q k1 ws1 k2 ws2 s1 s2 He1 He2 E1 E2.
        specialize (H2 _ He1); cbv beta in H2.
        rewrite C.DependencyRel.for_all_spec' in H2.
        specialize (H2 _ He2); cbn [fst snd] in H2.
        rewrite E1, E2, (proj2 (qeqb_iff q q) eq_refl), !NEqb.eqb_refl in H2.
        apply slotEqb_iff; exact H2.
      - intros [[m0 | m' w | a b c] [v' | y]] Hq; cbv beta iota;
          try reflexivity.
        + destruct (NEqb.eqb m' m) eqn:E; [| reflexivity].
          apply NEqb.eqb_true_iff in E; subst m'.
          destruct (H1 _ _ Hq) as [v [Ev ->]]; injection Ev as <-.
          cbn [negb orb]; apply granEqb_iff; reflexivity.
        + apply negb_true_iff, NEqb.eqb_false_iff; intros ->.
          destruct (H1 _ _ Hq) as [v [Ev _]]; discriminate Ev.
      - intros [q [k1 ws1]] He1; cbv beta.
        apply C.DependencyRel.for_all_spec'; intros [q2 [k2 ws2]] He2.
        cbn [fst snd].
        destruct (qeqb q q2) eqn:Eq; [| reflexivity].
        apply qeqb_iff in Eq; subst q2; cbn [negb orb].
        destruct (slotOf q k1) as [[m1 s1] |] eqn:E1; [| reflexivity].
        destruct (slotOf q k2) as [[m2 s2] |] eqn:E2; [| reflexivity].
        destruct (NEqb.eqb m1 m && NEqb.eqb m2 m) eqn:Em; [| reflexivity].
        apply andb_true_iff in Em; destruct Em as [Em1 Em2].
        apply NEqb.eqb_true_iff in Em1, Em2; subst m1 m2; cbn [negb orb].
        apply slotEqb_iff; exact (H2 _ _ _ _ _ _ _ He1 He2 E1 E2).
    Qed.

    Definition AdmW (n : N.t) (v : V.t) (m : N.t) (w : G.t) : Prop :=
      C.PackageSet.In (ReducedN.Intermediate n v m, ReducedV.Gran w) R' /\
      forall q ws,
        C.DependencyRel.In (q, (ReducedN.Intermediate n v m, ws)) D' ->
        C.VSet.In (ReducedV.Gran w) ws.

    Lemma admW_spec : forall n v m w,
        admW R' D' n v m w = true <-> AdmW n v m w.
    Proof.
      intros n v m w; unfold admW, AdmW.
      rewrite andb_true_iff, C.PackageSet.mem_spec,
        C.DependencyRel.for_all_spec'.
      split; intros [Hr H]; split; try exact Hr.
      - intros q ws He; specialize (H _ He); unfold intoInt in H.
        cbn [fst snd] in H; rewrite KEqb.eqb_refl in H; cbn [negb orb] in H.
        apply C.VSet.mem_spec; exact H.
      - intros [q [k ws]] He; cbv beta.
        destruct (intoInt n v m (q, (k, ws))) eqn:E; [| reflexivity].
        apply intoInt_iff in E; cbn [fst snd] in E |- *; subst k.
        cbn [negb orb]; apply C.VSet.mem_spec; exact (H q ws He).
    Qed.

    Lemma mem_fanVS : forall n v m y,
        Wide.VSet.In y (fanVS g R' D' n v m) <->
        exists u, y = VW.Orig u /\ AdmW n v m (g u) /\
          (exists k ws, C.DependencyRel.In
             ((ReducedN.Intermediate n v m, ReducedV.Gran (g u)), (k, ws)) D' /\
             C.VSet.In (ReducedV.Orig u) ws) /\
          (forall k ws, C.DependencyRel.In
             ((ReducedN.Intermediate n v m, ReducedV.Gran (g u)), (k, ws)) D' ->
             C.VSet.In (ReducedV.Orig u) ws).
    Proof.
      intros n v m y; unfold fanVS; rewrite Wide.VSet.filter_spec',
        SOtw.mem_unionMap; split.
      - intros [[[[[n0 | n' w0 | n' v' m'] [y0 | w]] [k ws]] [He Hy]] Hf];
          cbv beta iota in Hy; cbn [fst snd] in Hy;
          try (destruct (Wide.VSet.empty_spec Hy)).
        destruct (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m') eqn:B;
          [| destruct (Wide.VSet.empty_spec Hy)].
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in B.
        destruct B as [[<- <-] <-].
        apply mem_origsAt in Hy; destruct Hy as [u [-> [Hgu Hu]]].
        subst w.
        cbv beta iota in Hf; apply andb_true_iff in Hf; destruct Hf as [Ha Hf].
        apply admW_spec in Ha; rewrite C.DependencyRel.for_all_spec' in Hf.
        exists u; split; [reflexivity | split; [exact Ha |]].
        split; [exists k, ws; auto |].
        intros k' ws' He'; specialize (Hf _ He'); unfold fromIntAt in Hf.
        cbn [fst snd] in Hf.
        rewrite (proj2 (qeqb_iff _ _) eq_refl) in Hf; cbn [negb orb] in Hf.
        apply C.VSet.mem_spec; exact Hf.
      - intros [u [-> [Ha [[k [ws [He Hu]]] Hall]]]]; split.
        + exists ((ReducedN.Intermediate n v m, ReducedV.Gran (g u)), (k, ws)).
          split; [exact He |]; cbv beta iota; cbn [fst snd].
          rewrite !NEqb.eqb_refl, VEqb.eqb_refl; cbn [andb].
          apply mem_origsAt; exists u; auto.
        + cbv beta iota; apply andb_true_iff; split;
            [apply admW_spec; exact Ha |].
          apply C.DependencyRel.for_all_spec'; intros [q [k' ws']] He'.
          destruct (fromIntAt n v m (g u) (q, (k', ws'))) eqn:E;
            [| reflexivity].
          apply fromIntAt_iff in E; cbn [fst snd] in E |- *; subst q.
          cbn [negb orb]; apply C.VSet.mem_spec; exact (Hall _ _ He').
    Qed.

    Definition RecIntP (n : N.t) (v : V.t) (m : N.t) : Prop :=
      RecNameP n /\ RecNameP m /\
      (exists q ws,
         C.DependencyRel.In (q, (ReducedN.Intermediate n v m, ws)) D') /\
      (forall q1 ws1 q2 ws2,
         C.DependencyRel.In (q1, (ReducedN.Intermediate n v m, ws1)) D' ->
         C.DependencyRel.In (q2, (ReducedN.Intermediate n v m, ws2)) D' ->
         q1 = q2 /\ q1 = (ReducedN.Granular n (g v), ReducedV.Orig v)) /\
      (forall u,
         ~ C.PackageSet.In (ReducedN.Intermediate n v m, ReducedV.Orig u) R') /\
      (forall w, AdmW n v m w ->
         (exists k ws, C.DependencyRel.In
            ((ReducedN.Intermediate n v m, ReducedV.Gran w), (k, ws)) D') /\
         (forall k ws, C.DependencyRel.In
            ((ReducedN.Intermediate n v m, ReducedV.Gran w), (k, ws)) D' ->
            k = ReducedN.Granular m w)) /\
      fst r' <> ReducedN.Intermediate n v m /\
      Wide.Reduction.IsSplit (granW g) (fanVS g R' D' n v m).

    Lemma recInt_spec : forall n v m,
        recInt g R' D' r' n v m = true <-> RecIntP n v m.
    Proof.
      intros n v m; unfold recInt, RecIntP.
      rewrite !andb_true_iff, !recName_spec, C.DependencyRel.exists_spec',
        C.DependencyRel.for_all_spec', C.PackageSet.for_all_spec',
        negb_true_iff, KEqb.eqb_false_iff, Wide.Reduction.isSplitb_iff.
      split.
      - intros [[[[[[Hn Hm] He] H1] HR] Hr] Hs].
        refine (conj Hn (conj Hm (conj _ (conj _ (conj _ (conj _
                  (conj Hr Hs))))))).
        + destruct He as [[q [k ws]] [Hq Hk]]; apply intoInt_iff in Hk.
          cbn [fst snd] in Hk; subst k; exists q, ws; exact Hq.
        + intros q1 ws1 q2 ws2 E1 E2; specialize (H1 _ E1); cbv beta in H1.
          rewrite C.DependencyRel.for_all_spec' in H1; specialize (H1 _ E2).
          unfold intoInt in H1; cbn [fst snd] in H1.
          rewrite KEqb.eqb_refl in H1; cbn [andb negb orb] in H1.
          apply andb_true_iff in H1; destruct H1 as [Hq Ho].
          apply qeqb_iff in Hq; apply ownSrc_spec in Ho; auto.
        + intros u Hu; specialize (HR _ Hu); cbv beta iota in HR.
          rewrite !NEqb.eqb_refl, VEqb.eqb_refl in HR; discriminate HR.
        + intros w Ha; pose proof Ha as Ha'; destruct Ha as [Hw _].
          specialize (HR _ Hw); cbv beta iota in HR.
          rewrite !NEqb.eqb_refl, VEqb.eqb_refl,
            (proj2 (admW_spec _ _ _ _) Ha') in HR; cbn [andb negb orb] in HR.
          apply andb_true_iff in HR; destruct HR as [Hx Hall].
          rewrite C.DependencyRel.exists_spec' in Hx.
          rewrite C.DependencyRel.for_all_spec' in Hall; split.
          * destruct Hx as [[q [k ws]] [Hq Hf]]; apply fromIntAt_iff in Hf.
            cbn [fst] in Hf; subst q; exists k, ws; exact Hq.
          * intros k ws Hk; specialize (Hall _ Hk); unfold fromIntAt in Hall.
            cbn [fst snd] in Hall.
            rewrite (proj2 (qeqb_iff _ _) eq_refl) in Hall.
            cbn [negb orb] in Hall; apply KEqb.eqb_true_iff; exact Hall.
      - intros (Hn & Hm & He & H1 & HR & HA & Hr & Hs).
        refine (conj (conj (conj (conj (conj (conj Hn Hm) _) _) _) Hr) Hs).
        + destruct He as [q [ws Hq]].
          exists (q, (ReducedN.Intermediate n v m, ws)); split;
            [exact Hq | apply intoInt_iff; reflexivity].
        + intros [q1 [k1 ws1]] E1; cbv beta.
          apply C.DependencyRel.for_all_spec'; intros [q2 [k2 ws2]] E2.
          destruct (intoInt n v m (q1, (k1, ws1)) &&
                    intoInt n v m (q2, (k2, ws2))) eqn:B; [| reflexivity].
          apply andb_true_iff in B; destruct B as [B1 B2].
          apply intoInt_iff in B1, B2; cbn [fst snd] in B1, B2; subst k1 k2.
          destruct (H1 _ _ _ _ E1 E2) as [<- ->]; cbn [negb orb fst].
          apply andb_true_iff; split;
            [apply qeqb_iff; reflexivity | apply ownSrc_spec; reflexivity].
        + intros [[a0 | a b | n' v' m'] [u | w]] Hq; cbv beta iota;
            try reflexivity.
          * destruct (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m') eqn:B;
              [| reflexivity].
            rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff
              in B.
            destruct B as [[<- <-] <-]; contradiction (HR u Hq).
          * destruct (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m' &&
                      admW R' D' n v m w) eqn:B; [| reflexivity].
            rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff,
              admW_spec in B.
            destruct B as [[[<- <-] <-] Ha].
            destruct (HA w Ha) as [[k [ws Hk]] Hall]; cbn [negb orb].
            apply andb_true_iff; split.
            -- apply C.DependencyRel.exists_spec'.
               exists ((ReducedN.Intermediate n v m, ReducedV.Gran w), (k, ws)).
               split; [exact Hk | apply fromIntAt_iff; reflexivity].
            -- apply C.DependencyRel.for_all_spec'; intros [q [k' ws']] Hq'.
               destruct (fromIntAt n v m w (q, (k', ws'))) eqn:F;
                 [| reflexivity].
               apply fromIntAt_iff in F; cbn [fst] in F; subst q.
               cbn [negb orb fst snd]; apply KEqb.eqb_true_iff.
               exact (Hall _ _ Hq').
    Qed.

    Lemma readPkg_cases : forall q,
        (exists n v, q = (ReducedN.Granular n (g v), ReducedV.Orig v) /\
           RecNameP n /\ readPkg g R' D' q = origW n v) \/
        (readPkg g R' D' q = fromCore q /\
         forall n v, q = (ReducedN.Granular n (g v), ReducedV.Orig v) ->
           ~ RecNameP n).
    Proof.
      intros [[n0 | n w | a b c] [v | y]]; cbn [readPkg];
        try (right; split; [reflexivity | intros n' v' Eq; discriminate Eq]).
      destruct (recName g R' D' n && granEqb w (g v)) eqn:E.
      - apply andb_true_iff in E; destruct E as [E Ew].
        apply granEqb_iff in Ew; subst w.
        left; exists n, v; split; [reflexivity |].
        split; [apply recName_spec; exact E | reflexivity].
      - right; split; [reflexivity |].
        intros n' v' Eq Hr; injection Eq as <- -> <-.
        apply recName_spec in Hr; rewrite Hr in E; cbn [andb] in E.
        rewrite (proj2 (granEqb_iff _ _) eq_refl) in E; discriminate E.
    Qed.

    Lemma toCore_readPkg : forall q, toCore Lft (readPkg g R' D' q) = Some q.
    Proof.
      intro q; destruct (readPkg_cases q) as [(n & v & -> & _ & ->)
                                              | [-> _]];
        [reflexivity | apply toCore_fromCore].
    Qed.

    Lemma readPkg_injective : forall q1 q2,
        readPkg g R' D' q1 = readPkg g R' D' q2 -> q1 = q2.
    Proof.
      intros q1 q2 E; pose proof (toCore_readPkg q1) as H1.
      rewrite E, toCore_readPkg in H1; injection H1 as ->; reflexivity.
    Qed.

    Lemma readPkg_origW : forall n v, RecNameP n ->
        readPkg g R' D' (ReducedN.Granular n (g v), ReducedV.Orig v) =
          origW n v.
    Proof.
      intros n v H; cbn [readPkg]; rewrite (proj2 (recName_spec n) H).
      rewrite (proj2 (granEqb_iff _ _) eq_refl); reflexivity.
    Qed.

    Lemma readPkg_embed : forall n v, RecNameP n ->
        readPkg g R' D' (embedPkg g (n, v)) = embedPkgW (n, v).
    Proof. intros; apply readPkg_origW; assumption. Qed.

    Lemma readPkg_orig : forall q m y, readPkg g R' D' q = (NW.Orig m, y) ->
        exists u, q = (ReducedN.Granular m (g u), ReducedV.Orig u) /\
          y = VW.Orig u /\ RecNameP m.
    Proof.
      intros q m y E; destruct (readPkg_cases q) as
        [(n & v & -> & Hn & Er) | [Er _]]; rewrite Er in E.
      - unfold origW in E; injection E as <- <-; exists v; auto.
      - unfold fromCore in E; discriminate E.
    Qed.

    Lemma readPkg_carried : forall q k y,
        readPkg g R' D' q = (NW.Carried k, y) ->
        exists y0, q = (k, y0) /\ y = VW.Carried y0.
    Proof.
      intros [k0 y0] k y E; destruct (readPkg_cases (k0, y0)) as
        [(n & v & Eq & Hn & Er) | [Er _]]; rewrite Er in E.
      - unfold origW in E; discriminate E.
      - unfold fromCore in E; cbn [fst snd] in E; injection E as <- <-.
        exists y0; auto.
    Qed.

    Lemma isRecInt_spec : forall q, isRecInt g R' D' r' q = true <->
        exists n v m y, q = (ReducedN.Intermediate n v m, y) /\ RecIntP n v m.
    Proof.
      intros [[a0 | a b | n v m] y]; cbn [isRecInt fst];
        try (split; [discriminate
                    | intros (n & v & m & y' & E & _); discriminate E]).
      rewrite recInt_spec; split.
      - intro H; exists n, v, m, y; auto.
      - intros (n' & v' & m' & y' & E & H); injection E as <- <- <- <-.
        exact H.
    Qed.

    Lemma mem_realL : forall p, Wide.PackageSet.In p (Wide.inst_real Lft) <->
        exists q, C.PackageSet.In q R' /\ isRecInt g R' D' r' q = false /\
          p = readPkg g R' D' q.
    Proof.
      intro p; unfold Lft, liftAt; cbn [Wide.inst_real].
      rewrite SOcw.mem_filterMap; unfold readOpt; split.
      - intros [q [Hq E]]; destruct (isRecInt g R' D' r' q) eqn:B;
          [discriminate E |]; injection E as <-; exists q; auto.
      - intros [q [Hq [B ->]]]; exists q; rewrite B; auto.
    Qed.

    Lemma mem_depsL : forall d,
        Wide.Source.DependencyRel.In d (Wide.inst_deps Lft) <->
        exists q k ws, C.DependencyRel.In (q, (k, ws)) D' /\
          isRecInt g R' D' r' q = false /\
          d = (readPkg g R' D' q, tgtW g R' D' r' k ws).
    Proof.
      intro d; unfold Lft, liftAt; cbn [Wide.inst_deps].
      rewrite SOdw.mem_filterMap; unfold liftDep; split.
      - intros [[q [k ws]] [He E]]; cbn [fst snd] in E.
        destruct (isRecInt g R' D' r' q) eqn:B; [discriminate E |].
        injection E as <-; exists q, k, ws; auto.
      - intros (q & k & ws & He & B & ->); exists (q, (k, ws)).
        cbn [fst snd]; rewrite B; auto.
    Qed.

    Lemma splitSrc_L : forall q k ws n v m,
        C.DependencyRel.In (q, (k, ws)) D' ->
        splitSrc Lft (readPkg g R' D' q, tgtW g R' D' r' k ws) =
          Some (n, v, m) ->
        RecIntP n v m /\ k = ReducedN.Intermediate n v m /\
        q = (ReducedN.Granular n (g v), ReducedV.Orig v) /\
        tgtW g R' D' r' k ws = (NW.Orig m, fanVS g R' D' n v m).
    Proof.
      intros q k ws n v m He H.
      destruct (readPkg_cases q) as [(n0 & v0 & Eq & Hn0 & Er) | [Er _]];
        rewrite Er in H; [| destruct q; discriminate H].
      unfold origW in H.
      destruct k as [k0 | m0 w | n1 v1 m1]; cbn [tgtW] in H |- *.
      - cbn [splitSrc] in H; discriminate H.
      - destruct (recName g R' D' m0); cbn [splitSrc] in H;
          [| discriminate H].
        unfold Lft, liftAt in H; cbn [Wide.inst_gran] in H.
        rewrite isSplitb_origsAt in H; discriminate H.
      - destruct (recInt g R' D' r' n1 v1 m1) eqn:Ri.
        + cbn [splitSrc] in H; unfold Lft, liftAt in H.
          cbn [Wide.inst_gran] in H.
          apply recInt_spec in Ri.
          destruct (Wide.Reduction.isSplitb (granW g)
                      (fanVS g R' D' n1 v1 m1));
            [| discriminate H].
          injection H as <- <- <-.
          destruct Ri as (Hn & Hm & Hx & H1 & Rest).
          destruct (H1 _ _ _ _ He He) as [_ E1].
          rewrite Eq in E1; injection E1 as -> _ ->.
          split; [exact (conj Hn (conj Hm (conj Hx (conj H1 Rest)))) |].
          split; [reflexivity | split; [exact Eq | reflexivity]].
        + destruct (C.VSet.is_empty ws); cbn [splitSrc] in H;
            [| discriminate H].
          unfold Lft, liftAt in H; cbn [Wide.inst_gran] in H.
          rewrite isSplitb_emptyW in H; discriminate H.
    Qed.

    Lemma recognisedInt_L : forall n v m,
        recognisedInt Lft n v m = true <-> RecIntP n v m.
    Proof.
      intros n v m; unfold recognisedInt;
        rewrite Wide.Source.DependencyRel.exists_spec'; split.
      - intros [d [Hd Hb]]; apply mem_depsL in Hd.
        destruct Hd as (q & k & ws & He & _ & ->).
        destruct (splitSrc Lft (readPkg g R' D' q, tgtW g R' D' r' k ws))
          as [[[n' v'] m'] |] eqn:Es; [| discriminate Hb].
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Hb.
        destruct Hb as [[-> ->] ->].
        exact (proj1 (splitSrc_L _ _ _ _ _ _ He Es)).
      - intro H; pose proof H as H'.
        destruct H' as (Hn & _ & [q [ws He]] & H1 & _ & _ & _ & Hs).
        destruct (H1 _ _ _ _ He He) as [_ ->].
        exists (readPkg g R' D' (ReducedN.Granular n (g v), ReducedV.Orig v),
                tgtW g R' D' r' (ReducedN.Intermediate n v m) ws).
        split; [apply mem_depsL;
                exists (ReducedN.Granular n (g v), ReducedV.Orig v),
                  (ReducedN.Intermediate n v m), ws; auto |].
        rewrite readPkg_origW by exact Hn; cbn [tgtW].
        rewrite (proj2 (recInt_spec n v m) H); unfold origW.
        cbn [splitSrc]; unfold Lft, liftAt; cbn [Wide.inst_gran].
        rewrite (proj2 (Wide.Reduction.isSplitb_iff _ _) Hs).
        rewrite !NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
    Qed.

    Lemma decodePkg_L : forall q, C.PackageSet.In q R' ->
        decodePkg Lft q = readOpt g R' D' r' q.
    Proof.
      intros [[n0 | n w | n v m] [v0 | y]] Hq; cbn [decodePkg]; unfold readOpt;
        try reflexivity.
      - cbn [isRecInt fst readPkg].
        change (Wide.inst_gran Lft) with (granW g); cbn [granW].
        rewrite gwEqb_inl.
        destruct (granEqb w (g v0)) eqn:Ew;
          rewrite ?andb_true_r, ?andb_false_r; [| reflexivity].
        apply granEqb_iff in Ew; subst w.
        destruct (recName g R' D' n) eqn:E.
        + rewrite (proj2 (Wide.PackageSet.mem_spec _ _)); [reflexivity |].
          apply mem_realL;
            exists (ReducedN.Granular n (g v0), ReducedV.Orig v0).
          split; [exact Hq | split; [reflexivity |]].
          symmetry; apply readPkg_origW, recName_spec; exact E.
        + destruct (Wide.PackageSet.mem (origW n v0) (Wide.inst_real Lft))
            eqn:M; [| reflexivity].
          apply Wide.PackageSet.mem_spec, mem_realL in M.
          destruct M as (q' & _ & _ & Eq).
          symmetry in Eq.
          destruct (readPkg_orig _ _ _ Eq) as (u & _ & _ & Hr).
          apply recName_spec in Hr; congruence.
      - cbn [isRecInt fst readPkg].
        replace (recognisedInt Lft n v m) with (recInt g R' D' r' n v m);
          [reflexivity |].
        apply Bool.eq_iff_eq_true; rewrite recognisedInt_L, recInt_spec.
        reflexivity.
      - cbn [isRecInt fst readPkg].
        replace (recognisedInt Lft n v m) with (recInt g R' D' r' n v m);
          [reflexivity |].
        apply Bool.eq_iff_eq_true; rewrite recognisedInt_L, recInt_spec.
        reflexivity.
    Qed.

    Lemma mem_decodeL : forall S', C.PackageSet.Subset S' R' ->
        forall p, Wide.PackageSet.In p (decodeSetW Lft S') <->
        exists q, C.PackageSet.In q S' /\ isRecInt g R' D' r' q = false /\
          p = readPkg g R' D' q.
    Proof.
      intros S' Hsub p; unfold decodeSetW; rewrite SOcw.mem_filterMap; split.
      - intros [q [Hq E]]; rewrite (decodePkg_L q (Hsub _ Hq)) in E.
        unfold readOpt in E; destruct (isRecInt g R' D' r' q) eqn:B;
          [discriminate E |]; injection E as <-; exists q; auto.
      - intros [q [Hq [B ->]]]; exists q; split; [exact Hq |].
        rewrite (decodePkg_L q (Hsub _ Hq)); unfold readOpt; rewrite B.
        reflexivity.
    Qed.

    Lemma mem_decodeParL : forall S' c,
        Wide.ParentRel.In c (decodeParW Lft S') <->
        exists d y, Wide.Source.DependencyRel.In d (Wide.inst_deps Lft) /\
          Wide.VSet.In y (snd (snd d)) /\
          Wide.PackageSet.In (fst d) (decodeSetW Lft S') /\
          Wide.PackageSet.In (fst (snd d), y) (decodeSetW Lft S') /\
          intOK Lft S' d y = true /\ c = ((fst (snd d), y), fst d).
    Proof.
      intros S' c; unfold decodeParW; rewrite SOdq.mem_unionMap; split.
      - intros [d [Hd Hc]]; unfold parentsOf in Hc.
        apply SOvq.mem_filterMap_if in Hc; destruct Hc as [y [Hy [B ->]]].
        rewrite !andb_true_iff, !Wide.PackageSet.mem_spec in B.
        destruct B as [[B1 B2] B3]; exists d, y; auto 7.
      - intros (d & y & Hd & Hy & B1 & B2 & B3 & ->); exists d; split;
          [exact Hd |].
        unfold parentsOf; apply SOvq.mem_filterMap_if; exists y.
        split; [exact Hy | split; [| reflexivity]].
        rewrite !andb_true_iff, !Wide.PackageSet.mem_spec; auto.
    Qed.

    Lemma tgtW_rec : forall n v m ws, RecIntP n v m ->
        tgtW g R' D' r' (ReducedN.Intermediate n v m) ws =
        (NW.Orig m, fanVS g R' D' n v m).
    Proof.
      intros n v m ws H; cbn [tgtW]; rewrite (proj2 (recInt_spec n v m) H).
      reflexivity.
    Qed.

    Lemma splitSrc_rec : forall n v m, RecIntP n v m ->
        splitSrc Lft (origW n v, (NW.Orig m, fanVS g R' D' n v m)) =
        Some (n, v, m).
    Proof.
      intros n v m H; unfold origW; cbn [splitSrc]; unfold Lft, liftAt.
      cbn [Wide.inst_gran].
      destruct H as (_ & _ & _ & _ & _ & _ & _ & Hs).
      rewrite (proj2 (Wide.Reduction.isSplitb_iff _ _) Hs); reflexivity.
    Qed.

    Lemma splitSrc_origsAt : forall p m w ws,
        splitSrc Lft (p, (NW.Orig m, origsAt g w ws)) = None.
    Proof.
      intros [[a | a] [b | b]] m w ws; cbn [splitSrc]; try reflexivity.
      unfold Lft, liftAt; cbn [Wide.inst_gran]; rewrite isSplitb_origsAt.
      reflexivity.
    Qed.

    Lemma splitSrc_carried : forall J p k vs,
        splitSrc J (p, (NW.Carried k, vs)) = None.
    Proof. intros J [[a | a] [b | b]] k vs; reflexivity. Qed.

    Lemma tgtW_orig : forall k ws m vs y,
        tgtW g R' D' r' k ws = (NW.Orig m, vs) -> Wide.VSet.In y vs ->
        (exists w, k = ReducedN.Granular m w /\ RecNameP m /\
           vs = origsAt g w ws) \/
        (exists n v, k = ReducedN.Intermediate n v m /\ RecIntP n v m /\
           vs = fanVS g R' D' n v m).
    Proof.
      intros [k0 | m0 w | n v m0] ws m vs y E Hy; cbn [tgtW] in E;
        [discriminate E | |].
      - destruct (recName g R' D' m0) eqn:R; [| discriminate E].
        injection E as <- <-; left; exists w; split; [reflexivity |].
        split; [apply recName_spec; exact R | reflexivity].
      - destruct (recInt g R' D' r' n v m0) eqn:R.
        + injection E as <- <-; right; exists n, v.
          split; [reflexivity | split; [apply recInt_spec; exact R |
                                         reflexivity]].
        + destruct (C.VSet.is_empty ws); [| discriminate E].
          injection E as <- <-; destruct (Wide.VSet.empty_spec Hy).
    Qed.

    Lemma mem_encodeL : forall S pi q,
        C.PackageSet.In q (encodeW' Lft S pi) ->
        (exists p, Wide.PackageSet.In p S /\ toCore Lft p = Some q) \/
        (exists n v m u ws,
           RecIntP n v m /\
           C.DependencyRel.In ((ReducedN.Granular n (g v), ReducedV.Orig v),
                               (ReducedN.Intermediate n v m, ws)) D' /\
           Wide.PackageSet.In (origW n v) S /\
           Wide.VSet.In (VW.Orig u) (fanVS g R' D' n v m) /\
           Wide.PackageSet.In (origW m u) S /\
           Wide.ParentRel.In ((NW.Orig m, VW.Orig u), origW n v) pi /\
           q = (ReducedN.Intermediate n v m, ReducedV.Gran (g u))).
    Proof.
      intros S pi q H; unfold encodeW' in H.
      rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap
        in H.
      destruct H as [H | [d [Hd Hq]]]; [left; exact H | right].
      apply mem_depsL in Hd; destruct Hd as (q0 & k & ws & He & _ & ->).
      unfold intermediatesW in Hq.
      destruct (splitSrc Lft (readPkg g R' D' q0, tgtW g R' D' r' k ws))
        as [[[n v] m] |] eqn:Es; [| destruct (SOvc.empty_in _ Hq)].
      destruct (splitSrc_L _ _ _ _ _ _ He Es) as (Hri & -> & -> & Et).
      pose proof Hri as (Hn & _).
      rewrite Et in Hq; cbn [fst snd] in Hq.
      rewrite readPkg_origW in Hq by exact Hn.
      destruct (Wide.PackageSet.mem (origW n v) S) eqn:Hm;
        [| destruct (SOvc.empty_in _ Hq)].
      apply SOvc.mem_filterMap in Hq; destruct Hq as [y [Hy Hf]].
      pose proof Hy as Hy'; apply mem_fanVS in Hy'.
      destruct Hy' as (u & -> & _).
      change (Wide.inst_gran Lft) with (granW g) in Hf.
      cbn [granW] in Hf.
      match type of Hf with
      | (if ?b then _ else _) = _ => destruct b eqn:B; [| discriminate Hf]
      end.
      injection Hf as <-.
      rewrite andb_true_iff, Wide.PackageSet.mem_spec, Wide.ParentRel.mem_spec
        in B.
      destruct B as [Bm Bp]; apply Wide.PackageSet.mem_spec in Hm.
      exists n, v, m, u, ws; auto 8.
    Qed.

    Lemma encode_left : forall S pi p q, Wide.PackageSet.In p S ->
        toCore Lft p = Some q -> C.PackageSet.In q (encodeW' Lft S pi).
    Proof.
      intros S pi p q Hp Ht; unfold encodeW'; apply C.PackageSet.union_spec.
      left; apply SOe.mem_filterMap; exists p; auto.
    Qed.

    Lemma encode_int : forall S pi n v m u ws,
        RecIntP n v m ->
        C.DependencyRel.In ((ReducedN.Granular n (g v), ReducedV.Orig v),
                            (ReducedN.Intermediate n v m, ws)) D' ->
        Wide.PackageSet.In (origW n v) S ->
        Wide.VSet.In (VW.Orig u) (fanVS g R' D' n v m) ->
        Wide.PackageSet.In (origW m u) S ->
        Wide.ParentRel.In ((NW.Orig m, VW.Orig u), origW n v) pi ->
        C.PackageSet.In (ReducedN.Intermediate n v m, ReducedV.Gran (g u))
          (encodeW' Lft S pi).
    Proof.
      intros S pi n v m u ws Hri He Hs0 Hy Hmu Hpi.
      pose proof Hri as (Hn & _).
      unfold encodeW'; apply C.PackageSet.union_spec; right.
      apply SOdc.mem_unionMap.
      exists (origW n v, (NW.Orig m, fanVS g R' D' n v m)); split.
      - apply mem_depsL; exists (ReducedN.Granular n (g v), ReducedV.Orig v),
          (ReducedN.Intermediate n v m), ws.
        split; [exact He | split; [reflexivity |]].
        rewrite readPkg_origW, tgtW_rec by assumption; reflexivity.
      - unfold intermediatesW; rewrite splitSrc_rec by exact Hri.
        cbn [fst snd]; rewrite (proj2 (Wide.PackageSet.mem_spec _ _) Hs0).
        apply SOvc.mem_filterMap; exists (VW.Orig u); split; [exact Hy |].
        change (Wide.inst_gran Lft) with (granW g); cbn [granW].
        match goal with
        | |- (if ?b then _ else _) = _ =>
            replace b with true; [reflexivity |]
        end.
        symmetry; apply andb_true_iff; split;
          [apply Wide.PackageSet.mem_spec; exact Hmu
          | apply Wide.ParentRel.mem_spec; exact Hpi].
    Qed.

    Theorem lift_sound : forall S pi, Wide.IsResolution Lft S pi ->
        C.IsResolution (C.MkInst R' D' r') (encodeW' Lft S pi).
    Proof.
      intros S pi HW.
      destruct HW as [Wsub Wroot Wcl Wfun Wgran Wps].
      assert (Htc : forall p q, Wide.PackageSet.In p S ->
                 toCore Lft p = Some q ->
                 C.PackageSet.In q R' /\ isRecInt g R' D' r' q = false /\
                 p = readPkg g R' D' q).
      { intros p q Hp Ht; apply Wsub, mem_realL in Hp.
        destruct Hp as (q' & Hq' & B & ->); rewrite toCore_readPkg in Ht.
        injection Ht as <-; auto. }
      constructor; cbn [C.inst_real C.inst_deps C.inst_root].
      - intros q Hq; apply mem_encodeL in Hq.
        destruct Hq as [[p [Hp Ht]] |
                        (n & v & m & u & ws & _ & _ & _ & Hy & _ & _ & ->)].
        + exact (proj1 (Htc _ _ Hp Ht)).
        + apply mem_fanVS in Hy.
          destruct Hy as (u' & E & [Hr _] & _).
          injection E as <-; exact Hr.
      - apply (encode_left _ _ (readPkg g R' D' r')); [exact Wroot |].
        apply toCore_readPkg.
      - intros q Hq k ws He; apply mem_encodeL in Hq.
        destruct Hq as [[p [Hp Ht]] |
                        (n & v & m & u & ws0 & Hri & He0 & Hs0 & Hy &
                         Hmu & Hpi & ->)].
        + destruct (Htc _ _ Hp Ht) as (Hq & B & ->).
          assert (Hd : Wide.Source.DependencyRel.In
                         (readPkg g R' D' q, tgtW g R' D' r' k ws)
                         (Wide.inst_deps Lft))
            by (apply mem_depsL; exists q, k, ws; auto).
          destruct (tgtW g R' D' r' k ws) as [nw vsw] eqn:Et.
          destruct (Wcl _ Hp _ _ Hd) as (y & Hy & Hny & Hpi).
          destruct k as [k0 | m w | n v m]; cbn [tgtW] in Et.
          * injection Et as <- <-.
            apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & Hy0).
            exists y0; split; [exact Hy0 |].
            exact (encode_left _ _ _ _ Hny eq_refl).
          * destruct (recName g R' D' m) eqn:Rm; injection Et as <- <-.
            -- apply mem_origsAt in Hy; destruct Hy as (u & -> & Hgu & Hu).
               subst w; exists (ReducedV.Orig u); split; [exact Hu |].
               exact (encode_left _ _ _ _ Hny eq_refl).
            -- apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & Hy0).
               exists y0; split; [exact Hy0 |].
               exact (encode_left _ _ _ _ Hny eq_refl).
          * destruct (recInt g R' D' r' n v m) eqn:Ri.
            -- injection Et as <- <-; apply recInt_spec in Ri.
               pose proof Hy as Hy'; apply mem_fanVS in Hy'.
               destruct Hy' as (u & -> & Ha & _ & _).
               exists (ReducedV.Gran (g u)); split;
                 [exact (proj2 Ha q ws He) |].
               pose proof Ri as (Hn & _ & _ & H1 & _).
               destruct (H1 _ _ _ _ He He) as [_ ->].
               rewrite readPkg_origW in Hp, Hpi by exact Hn.
               exact (encode_int _ _ _ _ _ _ _ Ri He Hp Hy Hny Hpi).
            -- destruct (C.VSet.is_empty ws) eqn:Em; injection Et as <- <-.
               ++ destruct (Wide.VSet.empty_spec Hy).
               ++ apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & Hy0).
                  exists y0; split; [exact Hy0 |].
                  exact (encode_left _ _ _ _ Hny eq_refl).
        + apply mem_fanVS in Hy.
          destruct Hy as (u' & E & Ha & _ & Hall).
          injection E as <-.
          pose proof Hri as (_ & _ & _ & _ & _ & HA & _).
          destruct (HA (g u) Ha) as [_ Htg]; rewrite (Htg _ _ He).
          exists (ReducedV.Orig u); split; [exact (Hall _ _ He) |].
          exact (encode_left _ _ _ _ Hmu eq_refl).
      - intros k y1 y2 H1 H2.
        apply mem_encodeL in H1, H2.
        destruct H1 as [[p1 [Hp1 Ht1]] |
                        (n & v & m & u1 & ws1 & Hri1 & He1 & Hs1 &
                         Hy1 & Hmu1 & Hpi1 & E1)];
        destruct H2 as [[p2 [Hp2 Ht2]] |
                        (n' & v' & m' & u2 & ws2 & Hri2 & He2 & Hs2 &
                         Hy2 & Hmu2 & Hpi2 & E2)].
        + destruct (Htc _ _ Hp1 Ht1) as (Hq1 & _ & ->).
          destruct (Htc _ _ Hp2 Ht2) as (Hq2 & _ & ->).
          destruct (readPkg_cases (k, y1)) as
            [(n1 & v1 & Eq1 & Hn1 & Er1) | [Er1 Hc1]];
          destruct (readPkg_cases (k, y2)) as
            [(n2 & v2 & Eq2 & Hn2 & Er2) | [Er2 Hc2]];
            rewrite ?Er1 in Hp1; rewrite ?Er2 in Hp2.
          * injection Eq1 as -> ->; injection Eq2 as <- Eg ->.
            destruct (V.eq_dec v1 v2) as [-> | Hne]; [reflexivity | exfalso].
            refine (Wgran (NW.Orig n1) (VW.Orig v1) (VW.Orig v2) Hp1 Hp2 _ _).
            -- intro E; injection E as E; exact (Hne E).
            -- change (granW g (VW.Orig v1) = granW g (VW.Orig v2)).
               cbn [granW]; rewrite Eg; reflexivity.
          * injection Eq1 as -> ->; destruct y2 as [v2 | y2].
            -- destruct (proj1 Hn1 _ _ Hq2) as [v [Ev Eg]].
               injection Ev as <-.
               exfalso; apply (Hc2 n1 v2);
                 [rewrite Eg; reflexivity | exact Hn1].
            -- destruct (proj1 Hn1 _ _ Hq2) as [v [Ev _]]; discriminate Ev.
          * injection Eq2 as -> ->; destruct y1 as [v1 | y1].
            -- destruct (proj1 Hn2 _ _ Hq1) as [v [Ev Eg]].
               injection Ev as <-.
               exfalso; apply (Hc1 n2 v1);
                 [rewrite Eg; reflexivity | exact Hn2].
            -- destruct (proj1 Hn2 _ _ Hq1) as [v [Ev _]]; discriminate Ev.
          * unfold fromCore in Hp1, Hp2; cbn [fst snd] in Hp1, Hp2.
            destruct (ReducedV_OT.eq_dec y1 y2) as [-> | Hne];
              [reflexivity | exfalso].
            refine (Wgran (NW.Carried k) (VW.Carried y1) (VW.Carried y2)
                      Hp1 Hp2 _ eq_refl).
            intro E; injection E as E; exact (Hne E).
        + destruct (Htc _ _ Hp1 Ht1) as (_ & B1 & _).
          assert (Hk : k = ReducedN.Intermediate n' v' m') by congruence.
          assert (Hb : isRecInt g R' D' r' (k, y1) = true)
            by (apply isRecInt_spec; exists n', v', m', y1;
                rewrite Hk; auto).
          congruence.
        + destruct (Htc _ _ Hp2 Ht2) as (_ & B2 & _).
          assert (Hk : k = ReducedN.Intermediate n v m) by congruence.
          assert (Hb : isRecInt g R' D' r' (k, y2) = true)
            by (apply isRecInt_spec; exists n, v, m, y2; rewrite Hk; auto).
          congruence.
        + injection E1 as -> ->.
          assert (n' = n /\ v' = v /\ m' = m /\ y2 = ReducedV.Gran (g u2))
            as (-> & -> & -> & ->) by (injection E2; auto).
          pose proof (Wfun _ _ _ _ Hpi1 Hpi2) as E'; congruence.
    Qed.

    Lemma intOK_rec : forall S' n v m u, RecIntP n v m ->
        intOK Lft S' (origW n v, (NW.Orig m, fanVS g R' D' n v m)) (VW.Orig u) =
        C.PackageSet.mem (ReducedN.Intermediate n v m, ReducedV.Gran (g u)) S'.
    Proof.
      intros; unfold intOK; rewrite splitSrc_rec by assumption; reflexivity.
    Qed.

    Theorem lift_complete : forall S',
        C.IsResolution (C.MkInst R' D' r') S' ->
        Wide.IsResolution Lft (decodeSetW Lft S') (decodeParW Lft S').
    Proof.
      intros S' HC; destruct HC as [Csub Croot Ccl Cuniq];
        cbn [C.inst_real C.inst_deps C.inst_root] in Csub, Croot, Ccl.
      pose proof (mem_decodeL S' Csub) as HD.
      assert (Hin : forall q, C.PackageSet.In q S' ->
                 isRecInt g R' D' r' q = false ->
                 Wide.PackageSet.In (readPkg g R' D' q) (decodeSetW Lft S'))
        by (intros q Hq B; apply HD; exists q; auto).
      (* A dependency the lift carries: its target, as the core's. *)
      assert (Hcar : forall q k ws z,
                 C.PackageSet.In q S' -> isRecInt g R' D' r' q = false ->
                 C.DependencyRel.In (q, (k, ws)) D' ->
                 tgtW g R' D' r' k ws = (NW.Carried k, carriedVS ws) ->
                 C.VSet.In z ws -> C.PackageSet.In (k, z) S' ->
                 isRecInt g R' D' r' (k, z) = false ->
                 readPkg g R' D' (k, z) = (NW.Carried k, VW.Carried z) ->
                 exists y, Wide.VSet.In y (carriedVS ws) /\
                   Wide.PackageSet.In (NW.Carried k, y) (decodeSetW Lft S') /\
                   Wide.ParentRel.In ((NW.Carried k, y), readPkg g R' D' q)
                     (decodeParW Lft S')).
      { intros q k ws z Hq B He Et Hz Hkz Bz Hr.
        exists (VW.Carried z); split; [apply mem_carriedVS; exists z; auto |].
        assert (Hz' : Wide.PackageSet.In (NW.Carried k, VW.Carried z)
                        (decodeSetW Lft S'))
          by (rewrite <- Hr; apply Hin; assumption).
        split; [exact Hz' |].
        apply mem_decodeParL.
        exists (readPkg g R' D' q, (NW.Carried k, carriedVS ws)),
          (VW.Carried z).
        split; [apply mem_depsL; exists q, k, ws; rewrite Et; auto |].
        split; [apply mem_carriedVS; exists z; auto |].
        split; [apply Hin; assumption |].
        split; [exact Hz' |].
        split; [unfold intOK; rewrite splitSrc_carried; reflexivity
               | reflexivity]. }
      constructor.
      - intros p Hp; apply HD in Hp; destruct Hp as (q & Hq & B & ->).
        apply mem_realL; exists q; auto.
      - change (Wide.PackageSet.In (readPkg g R' D' r') (decodeSetW Lft S')).
        apply Hin; [exact Croot |].
        destruct (isRecInt g R' D' r' r') eqn:B; [| reflexivity].
        apply isRecInt_spec in B; destruct B as (n & v & m & y & Er & Hri).
        destruct Hri as (_ & _ & _ & _ & _ & _ & Hr & _).
        rewrite Er in Hr; contradiction Hr; reflexivity.
      - intros p Hp n' vs Hd.
        apply HD in Hp; destruct Hp as (q & Hq & B & ->).
        apply mem_depsL in Hd; destruct Hd as (q' & k & ws & He & B' & E).
        assert (Eq : readPkg g R' D' q = readPkg g R' D' q') by congruence.
        apply readPkg_injective in Eq; subst q'.
        assert (Et : tgtW g R' D' r' k ws = (n', vs)) by congruence.
        destruct (Ccl _ Hq _ _ He) as (z & Hz & Hkz).
        destruct k as [k0 | m w | n v m]; cbn [tgtW] in Et.
        + injection Et as <- <-.
          exact (Hcar q (ReducedN.Orig k0) ws z Hq B He eq_refl Hz Hkz
                   eq_refl eq_refl).
        + destruct (recName g R' D' m) eqn:Rm.
          * injection Et as <- <-; apply recName_spec in Rm.
            destruct (proj1 Rm _ _ (Csub _ Hkz)) as [u [-> ->]].
            exists (VW.Orig u); split; [apply mem_origsAt; exists u; auto |].
            assert (Hmu : Wide.PackageSet.In (origW m u)
                            (decodeSetW Lft S')).
            { rewrite <- readPkg_origW by exact Rm.
              apply Hin; [exact Hkz | reflexivity]. }
            split; [exact Hmu |].
            apply mem_decodeParL.
            exists (readPkg g R' D' q, (NW.Orig m, origsAt g (g u) ws)),
              (VW.Orig u).
            split; [apply mem_depsL; exists q, (ReducedN.Granular m (g u)), ws;
                    cbn [tgtW]; rewrite (proj2 (recName_spec m) Rm); auto |].
            split; [apply mem_origsAt; exists u; auto |].
            split; [apply Hin; assumption |].
            split; [exact Hmu |].
            split; [unfold intOK; rewrite splitSrc_origsAt; reflexivity
                   | reflexivity].
          * injection Et as <- <-.
            apply (Hcar q (ReducedN.Granular m w) ws z Hq B He); try assumption.
            -- cbn [tgtW]; rewrite Rm; reflexivity.
            -- reflexivity.
            -- destruct z; cbn [readPkg]; [rewrite Rm |]; reflexivity.
        + destruct (recInt g R' D' r' n v m) eqn:Ri.
          * injection Et as <- <-; apply recInt_spec in Ri.
            pose proof Ri as (Hn & Hm & _ & H1 & HI2 & HA & _ & _).
            destruct (H1 _ _ _ _ He He) as [_ Eq0]; subst q.
            destruct z as [u0 | w];
              [exfalso; exact (HI2 u0 (Csub _ Hkz)) |].
            assert (Ha : AdmW n v m w).
            { split; [exact (Csub _ Hkz) |].
              intros q2 ws2 He2.
              destruct (H1 _ _ _ _ He He2) as [Eq2 _]; rewrite <- Eq2 in He2.
              destruct (Ccl _ Hq _ _ He2) as (z2 & Hz2 & Hkz2).
              rewrite (Cuniq _ _ _ Hkz2 Hkz) in Hz2; exact Hz2. }
            destruct (HA w Ha) as [[k1 [ws1 He1]] Htg].
            pose proof (Htg _ _ He1) as Ek1; subst k1.
            destruct (Ccl _ Hkz _ _ He1) as (z1 & Hz1 & Hkz1).
            destruct (proj1 Hm _ _ (Csub _ Hkz1)) as [u [-> ->]].
            assert (Hy : Wide.VSet.In (VW.Orig u) (fanVS g R' D' n v m)).
            { apply mem_fanVS; exists u; split; [reflexivity |].
              split; [exact Ha |].
              split; [exists (ReducedN.Granular m (g u)), ws1; auto |].
              intros k' ws' He'; pose proof (Htg _ _ He') as Ek'; subst k'.
              destruct (Ccl _ Hkz _ _ He') as (z' & Hz' & Hkz').
              rewrite (Cuniq _ _ _ Hkz' Hkz1) in Hz'; exact Hz'. }
            exists (VW.Orig u); split; [exact Hy |].
            assert (Hmu : Wide.PackageSet.In (origW m u)
                            (decodeSetW Lft S')).
            { rewrite <- readPkg_origW by exact Hm.
              apply Hin; [exact Hkz1 | reflexivity]. }
            split; [exact Hmu |].
            apply mem_decodeParL.
            exists (readPkg g R' D'
                    (ReducedN.Granular n (g v), ReducedV.Orig v),
                    (NW.Orig m, fanVS g R' D' n v m)), (VW.Orig u).
            split; [apply mem_depsL;
                    exists (ReducedN.Granular n (g v), ReducedV.Orig v),
                      (ReducedN.Intermediate n v m), ws;
                    rewrite tgtW_rec by assumption; auto |].
            split; [exact Hy |].
            split; [apply Hin; [exact Hq | reflexivity] |].
            split; [exact Hmu |].
            split; [rewrite readPkg_origW by exact Hn;
                    rewrite intOK_rec by exact Ri;
                    apply C.PackageSet.mem_spec; exact Hkz | reflexivity].
          * destruct (C.VSet.is_empty ws) eqn:Em.
            -- apply C.VSet.is_empty_iff in Em; subst ws.
               destruct (C.VSet.empty_spec Hz).
            -- injection Et as <- <-.
               apply (Hcar q (ReducedN.Intermediate n v m) ws z Hq B He);
                 try assumption;
                 [cbn [tgtW]; rewrite Ri, Em; reflexivity | reflexivity].
      - intros n' y1 y2 p H1 H2.
        apply mem_decodeParL in H1, H2.
        destruct H1 as (d1 & x1 & Hd1 & Hx1 & Hp1 & Hn1 & Hi1 & E1).
        destruct H2 as (d2 & x2 & Hd2 & Hx2 & Hp2 & Hn2 & Hi2 & E2).
        apply mem_depsL in Hd1, Hd2.
        destruct Hd1 as (q1 & k1 & ws1 & He1 & _ & ->).
        destruct Hd2 as (q2 & k2 & ws2 & He2 & _ & ->).
        destruct (tgtW g R' D' r' k1 ws1) as [t1 vs1] eqn:Et1.
        destruct (tgtW g R' D' r' k2 ws2) as [t2 vs2] eqn:Et2.
        cbn [fst snd] in *.
        injection E1 as En1 Ey1 Ep1; injection E2 as En2 Ey2 Ep2.
        subst n' y1 y2 p.
        apply readPkg_injective in Ep2; subst q2 t2.
        apply HD in Hn1, Hn2.
        destruct Hn1 as (c1 & Hc1 & _ & Er1).
        destruct Hn2 as (c2 & Hc2 & _ & Er2).
        destruct t1 as [m | k0].
        + symmetry in Er1, Er2; apply readPkg_orig in Er1, Er2.
          destruct Er1 as (u1 & -> & -> & Hm).
          destruct Er2 as (u2 & -> & -> & _).
          destruct (tgtW_orig _ _ _ _ _ Et1 Hx1) as
            [(wa & -> & _ & ->) | (na & va & -> & Ra & ->)];
          destruct (tgtW_orig _ _ _ _ _ Et2 Hx2) as
            [(wb & -> & _ & ->) | (nb & vb & -> & Rb & ->)].
          * assert (Some wa = Some wb) as Ew
              by exact (proj2 Hm _ _ _ _ _ _ _ He1 He2 eq_refl eq_refl).
            apply mem_origsAt in Hx1, Hx2.
            destruct Hx1 as (u1' & E1 & G1 & _),
              Hx2 as (u2' & E2 & G2 & _).
            injection E1 as <-; injection E2 as <-; injection Ew as <-.
            assert (ReducedV.Orig u1 = ReducedV.Orig u2) as Eu
              by (apply (Cuniq (ReducedN.Granular m (g u1))); [exact Hc1 |];
                  rewrite G1, <- G2; exact Hc2).
            congruence.
          * pose proof Rb as (_ & _ & _ & H1 & _).
            destruct (H1 _ _ _ _ He2 He2) as [_ Eq0].
            assert (Hs : slotOf q1 (ReducedN.Intermediate nb vb m) =
                         Some (m, None))
              by (rewrite Eq0; apply slotOf_own).
            pose proof (proj2 Hm _ _ _ _ _ _ _ He1 He2 eq_refl Hs) as C1.
            discriminate C1.
          * pose proof Ra as (_ & _ & _ & H1 & _).
            destruct (H1 _ _ _ _ He1 He1) as [_ Eq0].
            assert (Hs : slotOf q1 (ReducedN.Intermediate na va m) =
                         Some (m, None))
              by (rewrite Eq0; apply slotOf_own).
            pose proof (proj2 Hm _ _ _ _ _ _ _ He1 He2 Hs eq_refl) as C1.
            discriminate C1.
          * pose proof Ra as (_ & _ & _ & H1a & _).
            pose proof Rb as (_ & _ & _ & H1b & _).
            destruct (H1a _ _ _ _ He1 He1) as [_ Eq0].
            destruct (H1b _ _ _ _ He2 He2) as [_ Eq0'].
            assert (nb = na /\ vb = va) as [-> ->] by (split; congruence).
            subst q1.
            rewrite readPkg_origW in Hi1, Hi2 by exact (proj1 Ra).
            rewrite intOK_rec in Hi1, Hi2 by exact Ra.
            apply C.PackageSet.mem_spec in Hi1, Hi2.
            assert (ReducedV.Gran (g u1) = ReducedV.Gran (g u2)) as Ew
              by exact (Cuniq _ _ _ Hi1 Hi2).
            injection Ew as Ew.
            assert (ReducedV.Orig u1 = ReducedV.Orig u2) as Eu
              by (apply (Cuniq (ReducedN.Granular m (g u1))); [exact Hc1 |];
                  rewrite Ew; exact Hc2).
            congruence.
        + symmetry in Er1, Er2; apply readPkg_carried in Er1, Er2.
          destruct Er1 as (y01 & -> & ->), Er2 as (y02 & -> & ->).
          rewrite (Cuniq _ _ _ Hc1 Hc2); reflexivity.
      - intros n' y1 y2 H1 H2 Hne Hg.
        apply HD in H1, H2.
        destruct H1 as (c1 & Hc1 & _ & Er1), H2 as (c2 & Hc2 & _ & Er2).
        change (granW g y1 = granW g y2) in Hg.
        destruct n' as [m | k0].
        + symmetry in Er1, Er2; apply readPkg_orig in Er1, Er2.
          destruct Er1 as (u1 & -> & -> & _).
          destruct Er2 as (u2 & -> & -> & _).
          cbn [granW] in Hg; injection Hg as Hg.
          assert (ReducedV.Orig u1 = ReducedV.Orig u2) as Eu
            by (apply (Cuniq (ReducedN.Granular m (g u1))); [exact Hc1 |];
                rewrite Hg; exact Hc2).
          apply Hne; congruence.
        + symmetry in Er1, Er2; apply readPkg_carried in Er1, Er2.
          destruct Er1 as (y01 & -> & ->), Er2 as (y02 & -> & ->).
          apply Hne; rewrite (Cuniq _ _ _ Hc1 Hc2); reflexivity.
      - intros c p H; apply mem_decodeParL in H.
        destruct H as (d & y & _ & _ & Hp & Hc & _ & E).
        injection E as -> ->; split; assumption.
    Qed.

    End LiftAt.

    Section RoundTrip.
    Variable I : CN.Inst.
    Hypothesis Hfun : CN.Source.FunctionalInName (CN.inst_deps I).

    Lemma mem_embedVS : forall vs y,
        C.VSet.In y (embedVS vs) <->
        exists u, CN.VSet.In u vs /\ y = ReducedV.Orig u.
    Proof. intros; apply SOvcv.mem_map. Qed.

    Lemma mem_gransOfVS : forall g vs y,
        C.VSet.In y (gransOfVS g vs) <->
        exists u, CN.VSet.In u vs /\ y = ReducedV.Gran (g u).
    Proof. intros; apply SOvcv.mem_map. Qed.

    Lemma red_edge : forall q k ws,
        C.DependencyRel.In (q, (k, ws)) (reduceDeps I) ->
        (exists n v m vs u, q = embedPkg (CN.inst_gran I) (n, v) /\
           CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
           IsDirect (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
           k = ReducedN.Granular m (CN.inst_gran I u) /\ ws = embedVS vs) \/
        (exists n v m vs, q = embedPkg (CN.inst_gran I) (n, v) /\
           CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
           IsSplit (CN.inst_gran I) vs /\ k = ReducedN.Intermediate n v m /\
           ws = gransOfVS (CN.inst_gran I) vs) \/
        (exists n v m vs u,
           q = (ReducedN.Intermediate n v m,
                ReducedV.Gran (CN.inst_gran I u)) /\
           CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
           IsSplit (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
           k = ReducedN.Granular m (CN.inst_gran I u) /\
           ws = embedVS (filterGran (CN.inst_gran I) u vs)) \/
        (exists n v m, q = embedPkg (CN.inst_gran I) (n, v) /\
           CN.Source.DependencyRel.In ((n, v), (m, CN.VSet.empty))
             (CN.inst_deps I) /\
           k = ReducedN.Intermediate n v m /\ ws = C.VSet.empty).
    Proof.
      intros q k ws H; apply mem_reduceDeps in H.
      inversion H as [n v m vs u HD Hd Hu | n v m vs HD Hs
                     | n v m vs u HD Hs Hu | n v m HD]; subst.
      - left; exists n, v, m, vs, u; auto 7.
      - right; left; exists n, v, m, vs; auto 7.
      - right; right; left; exists n, v, m, vs, u; auto 8.
      - right; right; right; exists n, v, m; auto 7.
    Qed.

    Lemma int_real : forall n v m y,
        C.PackageSet.In (ReducedN.Intermediate n v m, y) (reduceReal I) ->
        exists vs u,
          CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
          IsSplit (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
          y = ReducedV.Gran (CN.inst_gran I u).
    Proof.
      intros n v m y H; apply mem_reduceReal in H.
      inversion H as [| n' v' m' vs u HD Hs Hu]; subst; exists vs, u; auto.
    Qed.

    Lemma recName_reduce : forall m,
        RecNameP (CN.inst_gran I) (reduceReal I) (reduceDeps I) m.
    Proof.
      intro m; split.
      { intros w y H; apply mem_reduceReal in H.
        inversion H as [n v Hp |]; subst; exists v; auto. }
      assert (Hcl : forall q k ws s,
          C.DependencyRel.In (q, (k, ws)) (reduceDeps I) ->
          slotOf q k = Some (m, s) ->
          (exists n v vs, q = embedPkg (CN.inst_gran I) (n, v) /\
             CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
             ((exists u, IsDirect (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
                 s = Some (CN.inst_gran I u)) \/
              ((IsSplit (CN.inst_gran I) vs \/ vs = CN.VSet.empty) /\
               s = None))) \/
          (exists n v w, q = (ReducedN.Intermediate n v m, ReducedV.Gran w) /\
             s = Some w)).
      { intros q k ws s' He Hs; apply red_edge in He.
        destruct He as [(n & v & m' & vs & u & -> & HD & Hd & Hu & -> & ->) |
                       [(n & v & m' & vs & -> & HD & Hsp & -> & ->) |
                       [(n & v & m' & vs & u & -> & HD & Hsp & Hu & -> & ->) |
                        (n & v & m' & -> & HD & -> & ->)]]];
          unfold embedPkg in Hs; cbn [fst snd slotOf] in Hs;
          rewrite ?NEqb.eqb_refl, ?VEqb.eqb_refl in Hs; cbn [andb] in Hs;
          injection Hs as <- <-.
        - left; exists n, v, vs; split; [reflexivity |].
          split; [exact HD | left; exists u; auto].
        - left; exists n, v, vs; split; [reflexivity |].
          split; [exact HD | right; auto].
        - right; exists n, v, (CN.inst_gran I u); auto.
        - left; exists n, v, CN.VSet.empty; split; [reflexivity |].
          split; [exact HD | right; auto]. }
      intros q k1 ws1 k2 ws2 s1 s2 E1 E2 S1 S2.
      destruct (Hcl _ _ _ _ E1 S1) as
        [(n1 & v1 & vs1 & -> & D1 & C1) | (n1 & v1 & w1 & -> & ->)];
      destruct (Hcl _ _ _ _ E2 S2) as
        [(n2 & v2 & vs2 & Eq & D2 & C2) | (n2 & v2 & w2 & Eq & ->)].
      - apply embedPkg_injective in Eq; injection Eq as <- <-.
        rewrite (Hfun _ _ _ _ D2 D1) in C2.
        destruct C1 as [(u1 & Hd1 & Hu1 & ->) | [Hs1 ->]];
        destruct C2 as [(u2 & Hd2 & Hu2 & ->) | [Hs2 ->]].
        + rewrite (Hd1 u1 u2 Hu1 Hu2); reflexivity.
        + exfalso; destruct Hs2 as [[a [b [Ha [Hb Hn]]]] | ->];
            [exact (Hn (Hd1 a b Ha Hb)) | destruct (CN.VSet.empty_spec Hu1)].
        + exfalso; destruct Hs1 as [[a [b [Ha [Hb Hn]]]] | ->];
            [exact (Hn (Hd2 a b Ha Hb)) | destruct (CN.VSet.empty_spec Hu2)].
        + reflexivity.
      - unfold embedPkg in Eq; discriminate Eq.
      - unfold embedPkg in Eq; discriminate Eq.
      - assert (w2 = w1) as -> by congruence; reflexivity.
    Qed.

    Lemma into_int : forall q n v m ws,
        C.DependencyRel.In (q, (ReducedN.Intermediate n v m, ws))
          (reduceDeps I) ->
        q = embedPkg (CN.inst_gran I) (n, v) /\
        ((exists vs,
            CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
            IsSplit (CN.inst_gran I) vs /\ ws = gransOfVS (CN.inst_gran I) vs)
         \/ (CN.Source.DependencyRel.In ((n, v), (m, CN.VSet.empty))
               (CN.inst_deps I) /\ ws = C.VSet.empty)).
    Proof.
      intros q n v m ws H; apply red_edge in H.
      destruct H as [(n' & v' & m' & vs & u & _ & _ & _ & _ & E & _) |
                    [(n' & v' & m' & vs & -> & HD & Hsp & E & ->) |
                    [(n' & v' & m' & vs & u & _ & _ & _ & _ & E & _) |
                     (n' & v' & m' & -> & HD & E & ->)]]];
        try discriminate E; injection E as -> -> ->.
      - split; [reflexivity | left; exists vs; auto].
      - split; [reflexivity | right; auto].
    Qed.

    Lemma from_int : forall n v m w k ws,
        C.DependencyRel.In
          ((ReducedN.Intermediate n v m, ReducedV.Gran w), (k, ws))
          (reduceDeps I) ->
        exists vs u,
          CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
          IsSplit (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
          w = CN.inst_gran I u /\ k = ReducedN.Granular m (CN.inst_gran I u) /\
          ws = embedVS (filterGran (CN.inst_gran I) u vs).
    Proof.
      intros n v m w k ws H; apply red_edge in H.
      destruct H as [(n' & v' & m' & vs & u & E & _) |
                    [(n' & v' & m' & vs & E & _) |
                    [(n' & v' & m' & vs & u & E & HD & Hsp & Hu & -> & ->) |
                     (n' & v' & m' & E & _)]]];
        try (unfold embedPkg in E; discriminate E).
      assert (n' = n /\ v' = v /\ m' = m /\ w = CN.inst_gran I u)
        as (-> & -> & -> & ->) by (split; [| split; [| split]]; congruence).
      exists vs, u; auto 7.
    Qed.

    Lemma fanVS_reduce : forall n v m vs,
        CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) ->
        IsSplit (CN.inst_gran I) vs ->
        fanVS (CN.inst_gran I) (reduceReal I) (reduceDeps I) n v m =
        embedVSW vs.
    Proof.
      intros n v m vs HD Hs; apply Wide.VSet.ext; intro y.
      rewrite mem_fanVS, mem_embedVSW; split.
      - intros (u & -> & [Hr _] & [k [ws [He Hu]]] & _).
        apply from_int in He.
        destruct He as (vs' & u' & HD' & _ & Hu' & _ & -> & ->).
        rewrite (Hfun _ _ _ _ HD' HD) in Hu.
        apply mem_embedVS in Hu; destruct Hu as (u0 & Hu0 & E).
        injection E as <-; apply mem_filterGran in Hu0.
        destruct Hu0 as [Hu0 _]; exists u; auto.
      - intros (u & Hu & ->); exists u.
        split; [reflexivity |].
        split; [split |].
        + apply mem_reduceReal.
          exact (PkgIntermediate _ _ _ _ _ _ _ _ HD Hs Hu).
        + intros q ws He; apply into_int in He.
          destruct He as [_ [(vs' & HD' & _ & ->) | [HD' _]]].
          * rewrite (Hfun _ _ _ _ HD' HD); apply mem_gransOfVS.
            exists u; auto.
          * rewrite <- (Hfun _ _ _ _ HD' HD) in Hu.
            destruct (CN.VSet.empty_spec Hu).
        + split.
          * exists (ReducedN.Granular m (CN.inst_gran I u)),
              (embedVS (filterGran (CN.inst_gran I) u vs)); split;
              [apply mem_reduceDeps, EdgeSplitFanout; assumption |].
            apply mem_embedVS; exists u; split; [| reflexivity].
            apply mem_filterGran; auto.
          * intros k ws He; apply from_int in He.
            destruct He as (vs' & u' & HD' & _ & Hu' & Eg & -> & ->).
            rewrite (Hfun _ _ _ _ HD' HD).
            apply mem_embedVS; exists u; split; [| reflexivity].
            apply mem_filterGran; auto.
    Qed.

    Lemma recInt_reduce : forall n v m vs,
        CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) ->
        IsSplit (CN.inst_gran I) vs ->
        RecIntP (CN.inst_gran I) (reduceReal I) (reduceDeps I)
          (embedPkg (CN.inst_gran I) (CN.inst_root I)) n v m.
    Proof.
      intros n v m vs HD Hs.
      split; [apply recName_reduce |]; split; [apply recName_reduce |].
      split; [exists (embedPkg (CN.inst_gran I) (n, v)),
                (gransOfVS (CN.inst_gran I) vs);
              apply mem_reduceDeps, EdgeSplitEntry; assumption |].
      split; [intros q1 ws1 q2 ws2 E1 E2;
              apply into_int in E1, E2;
              destruct E1 as [-> _], E2 as [-> _];
              split; reflexivity |].
      split; [intros u Hu; apply int_real in Hu;
              destruct Hu as (vs0 & u0 & _ & _ & _ & E); discriminate E |].
      split; [| split; [unfold embedPkg; cbn [fst]; discriminate |]].
      - intros w [Hr _]; apply int_real in Hr.
        destruct Hr as (vs' & u & HD' & Hs' & Hu & E); injection E as ->.
        split.
        + exists (ReducedN.Granular m (CN.inst_gran I u)),
            (embedVS (filterGran (CN.inst_gran I) u vs')).
          apply mem_reduceDeps, EdgeSplitFanout; assumption.
        + intros k ws He; apply from_int in He.
          destruct He as (vs'' & u' & _ & _ & _ & Eg & -> & _).
          rewrite Eg; reflexivity.
      - rewrite (fanVS_reduce n v m vs HD Hs); apply isSplit_embedVSW.
        exact Hs.
    Qed.

    Lemma not_recInt_empty : forall n v m,
        CN.Source.DependencyRel.In ((n, v), (m, CN.VSet.empty))
          (CN.inst_deps I) ->
        ~ RecIntP (CN.inst_gran I) (reduceReal I) (reduceDeps I)
            (embedPkg (CN.inst_gran I) (CN.inst_root I)) n v m.
    Proof.
      intros n v m HD (_ & _ & _ & _ & _ & _ & _ & Hs).
      destruct Hs as [y [_ [Hy _]]]; apply mem_fanVS in Hy.
      destruct Hy as (u & _ & [Hr _] & _).
      apply int_real in Hr; destruct Hr as (vs & u' & HD' & Hs' & Hu' & _).
      rewrite (Hfun _ _ _ _ HD' HD) in Hu'.
      destruct (CN.VSet.empty_spec Hu').
    Qed.

    Lemma origsAt_embedVS : forall vs u,
        IsDirect (CN.inst_gran I) vs -> CN.VSet.In u vs ->
        origsAt (CN.inst_gran I) (CN.inst_gran I u) (embedVS vs) =
        embedVSW vs.
    Proof.
      intros vs u Hd Hu; apply Wide.VSet.ext; intro y.
      rewrite mem_origsAt, mem_embedVSW; split.
      - intros (u' & -> & _ & Hu'); apply mem_embedVS in Hu'.
        destruct Hu' as (u'' & Hu'' & E); injection E as <-.
        exists u'; auto.
      - intros (u' & Hu' & ->); exists u'.
        split; [reflexivity | split; [exact (Hd u' u Hu' Hu) |]].
        apply mem_embedVS; exists u'; auto.
    Qed.

    Lemma embedVSW_empty : Wide.VSet.empty = embedVSW CN.VSet.empty.
    Proof.
      apply Wide.VSet.ext; intro y; rewrite mem_embedVSW; split;
        [intro Hy; destruct (Wide.VSet.empty_spec Hy)
        | intros (u & Hu & _); destruct (CN.VSet.empty_spec Hu)].
    Qed.

    Theorem lift_round_trip_at :
        liftAt (CN.inst_gran I) (reduceReal I) (reduceDeps I)
          (embedPkg (CN.inst_gran I) (CN.inst_root I)) = embedW I.
    Proof.
      unfold embedW, liftAt; f_equal.
      - apply Wide.PackageSet.ext; intro p.
        change (Wide.PackageSet.In p
                  (Wide.inst_real (Lft (CN.inst_gran I) (reduceReal I)
                     (reduceDeps I)
                     (embedPkg (CN.inst_gran I) (CN.inst_root I)))) <->
                Wide.PackageSet.In p
                  (SOp.map embedPkgW (CN.inst_real I))).
        rewrite mem_realL, SOp.mem_map; split.
        + intros (q & Hq & B & ->).
          pose proof Hq as Hq'; apply mem_reduceReal in Hq'.
          destruct Hq' as [n v Hnv | n v m vs u HD Hs Hu].
          * exists (n, v); split; [exact Hnv |].
            rewrite readPkg_origW by apply recName_reduce; reflexivity.
          * exfalso; cbn [isRecInt fst] in B.
            rewrite (proj2 (recInt_spec _ _ _ _ _ _ _)
                       (recInt_reduce _ _ _ _ HD Hs)) in B.
            discriminate B.
        + intros [[n v] [Hnv ->]].
          exists (embedPkg (CN.inst_gran I) (n, v)); split;
            [apply mem_reduceReal, PkgEmbed; exact Hnv |].
          split; [reflexivity |].
          rewrite readPkg_embed by apply recName_reduce.
          reflexivity.
      - apply Wide.Source.DependencyRel.ext; intro d.
        change (Wide.Source.DependencyRel.In d
                  (Wide.inst_deps (Lft (CN.inst_gran I) (reduceReal I)
                     (reduceDeps I)
                     (embedPkg (CN.inst_gran I) (CN.inst_root I)))) <->
                Wide.Source.DependencyRel.In d
                  (SOd.map embedDepW (CN.inst_deps I))).
        rewrite mem_depsL, SOd.mem_map; split.
        + intros (q & k & ws & He & B & ->).
          pose proof He as He'; apply red_edge in He'.
          destruct He' as
            [(n & v & m & vs & u & -> & HD & Hd & Hu & -> & ->) |
            [(n & v & m & vs & -> & HD & Hsp & -> & ->) |
            [(n & v & m & vs & u & -> & HD & Hsp & Hu & -> & ->) |
             (n & v & m & -> & HD & -> & ->)]]].
          * exists ((n, v), (m, vs)); split; [exact HD |].
            rewrite readPkg_embed by apply recName_reduce.
            cbn [tgtW]; rewrite (proj2 (recName_spec _ _ _ m)
                                   (recName_reduce m)).
            rewrite origsAt_embedVS by assumption; reflexivity.
          * exists ((n, v), (m, vs)); split; [exact HD |].
            rewrite readPkg_embed by apply recName_reduce.
            rewrite tgtW_rec by exact (recInt_reduce _ _ _ _ HD Hsp).
            rewrite (fanVS_reduce _ _ _ _ HD Hsp); reflexivity.
          * exfalso; cbn [isRecInt fst] in B.
            rewrite (proj2 (recInt_spec _ _ _ _ _ _ _)
                       (recInt_reduce _ _ _ _ HD Hsp)) in B.
            discriminate B.
          * exists ((n, v), (m, CN.VSet.empty)); split; [exact HD |].
            rewrite readPkg_embed by apply recName_reduce.
            cbn [tgtW].
            destruct (recInt (CN.inst_gran I) (reduceReal I) (reduceDeps I)
                       (embedPkg (CN.inst_gran I) (CN.inst_root I)) n v m)
              eqn:Ri.
            { exfalso; apply recInt_spec in Ri.
              exact (not_recInt_empty _ _ _ HD Ri). }
            rewrite (proj2 (C.VSet.is_empty_iff _) eq_refl).
            rewrite embedVSW_empty; reflexivity.
        + intros [[[n v] [m vs]] [HD ->]].
          destruct (CN.VSet.is_empty vs) eqn:Em.
          * apply CN.VSet.is_empty_iff in Em; subst vs.
            exists (embedPkg (CN.inst_gran I) (n, v)),
              (ReducedN.Intermediate n v m), C.VSet.empty.
            split; [apply mem_reduceDeps, EdgeEmpty; exact HD |].
            split; [reflexivity |].
            rewrite readPkg_embed by apply recName_reduce.
            cbn [tgtW].
            destruct (recInt (CN.inst_gran I) (reduceReal I) (reduceDeps I)
                       (embedPkg (CN.inst_gran I) (CN.inst_root I)) n v m)
              eqn:Ri.
            { exfalso; apply recInt_spec in Ri.
              exact (not_recInt_empty _ _ _ HD Ri). }
            rewrite (proj2 (C.VSet.is_empty_iff _) eq_refl).
            rewrite embedVSW_empty; reflexivity.
          * destruct (CN.VSet.choose_nonempty _ Em) as [u Hu].
            destruct (isSplitb (CN.inst_gran I) vs) eqn:Hs.
            -- apply isSplitb_iff in Hs.
               exists (embedPkg (CN.inst_gran I) (n, v)),
                 (ReducedN.Intermediate n v m),
                 (gransOfVS (CN.inst_gran I) vs).
               split; [apply mem_reduceDeps, EdgeSplitEntry; assumption |].
               split; [reflexivity |].
               rewrite readPkg_embed by apply recName_reduce.
               rewrite tgtW_rec by exact (recInt_reduce _ _ _ _ HD Hs).
               rewrite (fanVS_reduce _ _ _ _ HD Hs); reflexivity.
            -- apply isSplitb_false_iff in Hs.
               exists (embedPkg (CN.inst_gran I) (n, v)),
                 (ReducedN.Granular m (CN.inst_gran I u)),
                 (embedVS vs).
               split; [apply mem_reduceDeps, EdgeDirect; assumption |].
               split; [reflexivity |].
               rewrite readPkg_embed by apply recName_reduce.
               cbn [tgtW]; rewrite (proj2 (recName_spec _ _ _ m)
                                      (recName_reduce m)).
               rewrite origsAt_embedVS by assumption; reflexivity.
      - unfold embedPkg, embedPkgW.
        rewrite readPkg_origW by apply recName_reduce; reflexivity.
    Qed.
    End RoundTrip.

    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c [R' D' r'] _; split.
      - intros [S pi] H; exact (lift_sound c R' D' r' S pi H).
      - intros S' H; exact (lift_complete c R' D' r' S' H).
    Qed.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (CN.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof. intros I H; exact (lift_round_trip_at I H). Qed.

    Theorem embedW_correct : forall I, RoundTripHyp I ->
        K.Sound (embedW I) (CN.AsReduction.reduce I) /\
        K.Complete (embedW I) (CN.AsReduction.reduce I).
    Proof.
      intros I H; change (embedW I) with (embedW (normalForm I)).
      rewrite <- (lift_round_trip I H).
      destruct (CN.AsReduction.reduce I) as [R' D' r']; split.
      - intros [S pi] H'; exact (lift_sound _ R' D' r' S pi H').
      - intros S' H'; exact (lift_complete _ R' D' r' S' H').
    Qed.

    (* The lift creates no mixed package: every package it has, and every
       package its dependencies name, has a core package. *)
    Theorem lift_canonical : forall x I',
        (forall p, Wide.PackageSet.In p (Wide.inst_real (lift x I')) ->
           toCore (lift x I') p <> None) /\
        (forall p n vs y,
           Wide.Source.DependencyRel.In (p, (n, vs))
             (Wide.inst_deps (lift x I')) ->
           Wide.VSet.In y vs ->
           toCore (lift x I') p <> None /\ toCore (lift x I') (n, y) <> None).
    Proof.
      intros x [R' D' r'].
      change (lift x (C.MkInst R' D' r')) with (Lft x R' D' r'); split.
      - intros p Hp; destruct (proj1 (mem_realL x R' D' r' p) Hp)
          as (q & _ & _ & ->).
        rewrite toCore_readPkg; discriminate.
      - intros p n vs y Hd Hy.
        destruct (proj1 (mem_depsL x R' D' r' _) Hd)
          as (q & k & ws & _ & _ & E).
        injection E as -> Et.
        split; [rewrite toCore_readPkg; discriminate |].
        destruct k as [k0 | m w | a b m]; cbn [tgtW] in Et.
        + injection Et as -> ->.
          apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & _).
          discriminate.
        + destruct (recName x R' D' m); injection Et as -> ->.
          * apply mem_origsAt in Hy; destruct Hy as (u & -> & _).
            unfold Lft, liftAt; cbn; discriminate.
          * apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & _).
            discriminate.
        + destruct (recInt x R' D' r' a b m).
          * injection Et as -> ->; apply mem_fanVS in Hy.
            destruct Hy as (u & -> & _).
            unfold Lft, liftAt; cbn; discriminate.
          * destruct (C.VSet.is_empty ws); injection Et as -> ->.
            -- destruct (Wide.VSet.empty_spec Hy).
            -- apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & _).
               discriminate.
    Qed.

    Lemma mem_lift_deps : forall x R' D' r' p a vs,
        Wide.Source.DependencyRel.In (p, (a, vs))
          (Wide.inst_deps (lift x (C.MkInst R' D' r'))) <->
        exists q k ws, C.DependencyRel.In (q, (k, ws)) D' /\
          (forall n v m, fst q = ReducedN.Intermediate n v m ->
             ~ RecIntP x R' D' r' n v m) /\
          p = readPkg x R' D' q /\
          ((exists m w, k = ReducedN.Granular m w /\ RecNameP x R' D' m /\
              a = NW.Orig m /\ vs = origsAt x w ws) \/
           (exists m w, k = ReducedN.Granular m w /\ ~ RecNameP x R' D' m /\
              a = NW.Carried k /\ vs = carriedVS ws) \/
           (exists n v m, k = ReducedN.Intermediate n v m /\
              RecIntP x R' D' r' n v m /\ a = NW.Orig m /\
              vs = fanVS x R' D' n v m) \/
           (exists n v m, k = ReducedN.Intermediate n v m /\
              ~ RecIntP x R' D' r' n v m /\ ws = C.VSet.empty /\
              a = NW.Orig m /\ vs = Wide.VSet.empty) \/
           (exists n v m, k = ReducedN.Intermediate n v m /\
              ~ RecIntP x R' D' r' n v m /\ ws <> C.VSet.empty /\
              a = NW.Carried k /\ vs = carriedVS ws) \/
           (exists n0, k = ReducedN.Orig n0 /\ a = NW.Carried k /\
              vs = carriedVS ws)).
    Proof.
      intros x R' D' r' p a vs; unfold lift; cbn [C.inst_real C.inst_deps
        C.inst_root].
      change (liftAt x R' D' r') with (Lft x R' D' r'); rewrite mem_depsL.
      split.
      - intros (q & k & ws & He & B & E); exists q, k, ws.
        split; [exact He |]; split.
        { intros n v m Eq Hr.
          assert (T : isRecInt x R' D' r' q = true)
            by (apply isRecInt_spec; destruct q as [k0 y]; cbn [fst] in Eq;
                subst k0; exists n, v, m, y; auto).
          congruence. }
        injection E as -> Et; split; [reflexivity |].
        destruct k as [k0 | m w | n v m]; cbn [tgtW] in Et.
        + injection Et as -> ->; right; right; right; right; right.
          exists k0; auto.
        + destruct (recName x R' D' m) eqn:Rm; injection Et as -> ->.
          * left; exists m, w; split; [reflexivity |].
            split; [apply recName_spec; exact Rm | auto].
          * right; left; exists m, w; split; [reflexivity |].
            split; [intro H; apply recName_spec in H; congruence | auto].
        + destruct (recInt x R' D' r' n v m) eqn:Ri.
          * injection Et as -> ->; right; right; left; exists n, v, m.
            split; [reflexivity |].
            split; [apply recInt_spec; exact Ri | auto].
          * assert (Hn : ~ RecIntP x R' D' r' n v m)
              by (intro H; apply recInt_spec in H; congruence).
            destruct (C.VSet.is_empty ws) eqn:Em; injection Et as -> ->.
            -- apply C.VSet.is_empty_iff in Em.
               right; right; right; left; exists n, v, m.
               split; [reflexivity | split; [exact Hn | auto]].
            -- right; right; right; right; left; exists n, v, m.
               split; [reflexivity | split; [exact Hn |]].
               split; [| auto].
               intro E; apply C.VSet.is_empty_iff in E; congruence.
      - intros (q & k & ws & He & Hi & -> & Hk); exists q, k, ws.
        split; [exact He |]; split.
        { destruct (isRecInt x R' D' r' q) eqn:B; [| reflexivity].
          apply isRecInt_spec in B; destruct B as (n & v & m & y & -> & Hr).
          exfalso; exact (Hi n v m eq_refl Hr). }
        f_equal.
        destruct Hk as [(m & w & -> & Hm & -> & ->)
                      | [(m & w & -> & Hm & -> & ->)
                      | [(n & v & m & -> & Hr & -> & ->)
                      | [(n & v & m & -> & Hr & -> & -> & ->)
                      | [(n & v & m & -> & Hr & Hne & -> & ->)
                      | (n0 & -> & -> & ->)]]]]];
          cbn [tgtW].
        + rewrite (proj2 (recName_spec x R' D' m) Hm); reflexivity.
        + destruct (recName x R' D' m) eqn:Rm; [| reflexivity].
          apply recName_spec in Rm; contradiction.
        + rewrite (proj2 (recInt_spec x R' D' r' n v m) Hr); reflexivity.
        + destruct (recInt x R' D' r' n v m) eqn:Ri;
            [apply recInt_spec in Ri; contradiction |].
          rewrite (proj2 (C.VSet.is_empty_iff C.VSet.empty) eq_refl).
          reflexivity.
        + destruct (recInt x R' D' r' n v m) eqn:Ri;
            [apply recInt_spec in Ri; contradiction |].
          destruct (C.VSet.is_empty ws) eqn:Em; [| reflexivity].
          apply C.VSet.is_empty_iff in Em; contradiction.
        + reflexivity.
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryConcurrent.

Module NatCarry := CarryConcurrent Nat_as_OT Nat_as_OT Nat_as_OT.

(* The lift on the reduction's output and on core instances it never
   produces.  The resolutions on both sides and the codec between them are
   checked in test/theories/CarryConcurrentExamples.v. *)
Module Examples.
  Import NatCarry CN.Reduction Codec.

  Definition g (v : nat) : nat := v / 10.

  Definition e (n v : nat) : C.Package.t := embedPkg g (n, v).
  Definition i (n v m w : nat) : C.Package.t :=
    (ReducedN.Intermediate n v m, ReducedV.Gran w).
  Definition gn (m w : nat) : ReducedN.t := ReducedN.Granular m w.
  Definition orv (l : list nat) : C.VSet.t :=
    C.VSet.ofList (map ReducedV.Orig l).
  Definition grv (l : list nat) : C.VSet.t :=
    C.VSet.ofList (map ReducedV.Gran l).
  Definition sv (l : list nat) : CN.VSet.t := CN.VSet.ofList l.

  (* W packages and version sets. *)
  Definition o (n v : nat) : Wide.Package.t := origW n v.
  Definition cr (q : C.Package.t) : Wide.Package.t := fromCore q.
  Definition ov (l : list nat) : Wide.VSet.t :=
    Wide.VSet.ofList (map VW.Orig l).
  Definition cv (l : list ReducedV.t) : Wide.VSet.t :=
    Wide.VSet.ofList (map VW.Carried l).

  Definition wNameEq (n m : NW.t) : bool :=
    match NW.compare n m with Eq => true | _ => false end.
  Definition wVerEq (v w : VW.t) : bool :=
    match VW.compare v w with Eq => true | _ => false end.
  Definition wPkgEq (p q : Wide.Package.t) : bool :=
    wNameEq (fst p) (fst q) && wVerEq (snd p) (snd q).

  Definition sameW (I J : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real I) (Wide.inst_real J) &&
    Wide.Source.DependencyRel.equal (Wide.inst_deps I) (Wide.inst_deps J) &&
    wPkgEq (Wide.inst_root I) (Wide.inst_root J).

  Definition mkConc Rl Dl r : CN.Inst :=
    CN.MkInst (CN.PackageSet.ofList Rl) (CN.Source.DependencyRel.ofList Dl)
      g r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl r : Wide.Inst :=
    Wide.MkInst (Wide.PackageSet.ofList Rl)
      (Wide.Source.DependencyRel.ofList Dl) (granW g) r.

  Definition L (I' : C.Inst) : Wide.Inst := Lift.lift g I'.

  (* (a) A reduction: (1,10) needs 2 at 10 or 20, of two granularities,
     so through intermediates.  The lift is the embedding. *)
  Definition Ia := mkConc [(1, 10); (2, 10); (2, 20)]
    [((1, 10), (2, sv [10; 20]))] (1, 10).
  Definition A := reduce Ia.
  Example a_lift : sameW (L A) (embedW Ia) = true.
  Proof. reflexivity. Qed.

  (* (b) No intermediate: (1,10) needs granular name (2, 2) at 20 or 30.
     Both names are read as original.  30 has granularity 3, so (2, 2) has
     no package at 30, and W drops it. *)
  Definition B := mkCore [e 1 10; e 2 20]
    [(e 1 10, (gn 2 2, orv [20; 30]))] (e 1 10).
  Example b_lift : sameW (L B)
    (mkW [o 1 10; o 2 20] [(o 1 10, (NW.Orig 2, ov [20]))] (o 1 10)) = true.
  Proof. reflexivity. Qed.

  (* (d) Intermediates the reduction never makes: the one at
     granularity 2 has no edge, so choosing it needs no version of 2.
     They are carried, with the root's edge into them and their edges. *)
  Definition Dd := mkCore [e 1 10; i 1 10 2 1; i 1 10 2 2; e 2 10]
    [(e 1 10, (ReducedN.Intermediate 1 10 2, grv [1; 2]));
     (i 1 10 2 1, (gn 2 1, orv [10]))] (e 1 10).
  Example d_lift : sameW (L Dd)
    (mkW [o 1 10; cr (i 1 10 2 1); cr (i 1 10 2 2); o 2 10]
       [(o 1 10, (NW.Carried (ReducedN.Intermediate 1 10 2),
                  cv [ReducedV.Gran 1; ReducedV.Gran 2]));
        (cr (i 1 10 2 1), (NW.Orig 2, ov [10]))] (o 1 10)) = true.
  Proof. reflexivity. Qed.

  (* (o) Another ecosystem's name 2 enters the core as Orig 2, beside this
     one's granular name (2, 2).  The lift carries it, so the two stay
     apart in W, and 2 is still read as original. *)
  Definition Oo := mkCore [e 1 10; e 2 20; (ReducedN.Orig 2, ReducedV.Orig 20)]
    [(e 1 10, (gn 2 2, orv [20]));
     (e 1 10, (ReducedN.Orig 2, orv [20]))] (e 1 10).
  Example o_lift : sameW (L Oo)
    (mkW [o 1 10; o 2 20; cr (ReducedN.Orig 2, ReducedV.Orig 20)]
       [(o 1 10, (NW.Orig 2, ov [20]));
        (o 1 10, (NW.Carried (ReducedN.Orig 2), cv [ReducedV.Orig 20]))]
          (o 1 10))
    = true.
  Proof. reflexivity. Qed.
End Examples.
