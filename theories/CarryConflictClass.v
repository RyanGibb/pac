From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core ConflictClass.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Conflict Class's lift.  W is Conflict Class over the wider
   names Orig N + Carried N and versions Orig V + Carried N, which name
   every core package: Orig for an original name or version, Carried for
   a class name or an OfName version. *)
Module CarryConflictClass (N V : UsualOrderedType).
  Module CC := ConflictClass N V.
  Module C := CC.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus CC.AsReduction.
    Import CC.Reduction.
    Module NW := LiftedUOT N N.
    Module VW := LiftedUOT V N.
    Module Wide := ConflictClass NW VW.
    Module W := Wide.AsReduction.

    (* The lift takes only what the reduction erases, here nothing. *)
    Definition CarryInput := unit.
    Definition carryInput (_ : CC.Inst) : CarryInput := tt.

    Definition toName (a : NW.t) : ReducedN.t :=
      match a with NW.Orig n => ReducedN.Orig n | NW.Carried k =>
        ReducedN.Class k end.
    Definition toVer (b : VW.t) : ReducedV.t :=
      match b with
      | VW.Orig v => ReducedV.Orig v
      | VW.Carried n => ReducedV.OfName n
      end.
    Definition fromName (m : ReducedN.t) : NW.t :=
      match m with ReducedN.Orig n => NW.Orig n | ReducedN.Class k =>
        NW.Carried k end.
    Definition fromVer (w : ReducedV.t) : VW.t :=
      match w with
      | ReducedV.Orig v => VW.Orig v
      | ReducedV.OfName n => VW.Carried n
      end.

    Definition toCore (p : Wide.Package.t) : C.Package.t :=
      match p with
      | (NW.Orig n, VW.Orig v) => (ReducedN.Orig n, ReducedV.Orig v)
      | (NW.Orig n, VW.Carried m) => (ReducedN.Orig n, ReducedV.OfName m)
      | (NW.Carried k, VW.Orig v) => (ReducedN.Class k, ReducedV.Orig v)
      | (NW.Carried k, VW.Carried m) => (ReducedN.Class k, ReducedV.OfName m)
      end.

    Definition fromCore (q : C.Package.t) : Wide.Package.t :=
      match q with
      | (ReducedN.Orig n, ReducedV.Orig v) => (NW.Orig n, VW.Orig v)
      | (ReducedN.Orig n, ReducedV.OfName m) => (NW.Orig n, VW.Carried m)
      | (ReducedN.Class k, ReducedV.Orig v) => (NW.Carried k, VW.Orig v)
      | (ReducedN.Class k, ReducedV.OfName m) => (NW.Carried k, VW.Carried m)
      end.

    Module SOvw := SetOps ReducedV_OT VW C.VSet Wide.VSet.
    Definition fromVS (ws : C.VSet.t) : Wide.VSet.t := SOvw.map fromVer ws.

    Definition embedPkgW (p : CC.Package.t) : Wide.Package.t :=
      (NW.Orig (fst p), VW.Orig (snd p)).

    Module SOp := SetOps CC.Package Wide.Package CC.PackageSet
      Wide.PackageSet.
    Module SOv := SetOps V VW CC.VSet Wide.VSet.
    Module SOd := SetOps CC.Source.DependencyElt Wide.Source.DependencyElt
      CC.Source.DependencyRel Wide.Source.DependencyRel.
    Module SOc := SetOps CC.ConflictClassElt Wide.ConflictClassElt
      CC.ConflictClassRel Wide.ConflictClassRel.

    Definition embedW (I : CC.Inst) : W.Inst :=
      Wide.MkInst (SOp.map embedPkgW (CC.inst_real I))
        (SOd.map (fun '(p, (n, vs)) =>
                    (embedPkgW p, (NW.Orig n, SOv.map VW.Orig vs)))
           (CC.inst_deps I))
        (SOc.map (fun '(p, k) => (embedPkgW p, NW.Orig k)) (CC.inst_cls I))
        (embedPkgW (CC.inst_root I)).

    (* A class the lift recognises: one its instance has a member of. *)
    Definition recognised (J : Wide.Inst) (k : N.t) : bool :=
      existsb (fun '((_, c)) =>
                 match c with
                 | NW.Orig k' =>
                     match N.compare k k' with Eq => true | _ => false end
                 | NW.Carried _ => false
                 end)
        (Wide.ConflictClassRel.elements (Wide.inst_cls J)).

    Module SOe := SetOps Wide.Package C.Package Wide.PackageSet
      C.PackageSet.
    Module SOk := SetOps Wide.ConflictClassElt C.Package
      Wide.ConflictClassRel C.PackageSet.

    (* The reduction's encode on recognised classes: a chosen member (n, v)
       of class Orig k brings (Class k, OfName n).  Carried packages map to
       themselves. *)
    Definition encodeW (J : W.Inst) (S : W.Resolution) : C.PackageSet.t :=
      C.PackageSet.union (SOe.map toCore S)
        (SOk.filterMap (fun '((p, c)) =>
            match p, c with
            | (NW.Orig n, VW.Orig _), NW.Orig k =>
                if Wide.PackageSet.mem p S
                then Some (ReducedN.Class k, ReducedV.OfName n) else None
            | _, _ => None
            end)
          (Wide.inst_cls J)).

    Module SOd' := SetOps C.Package Wide.Package C.PackageSet
      Wide.PackageSet.

    Definition keepBy (g : N.t -> bool) (q : C.Package.t) :
        option Wide.Package.t :=
      match q with
      | (ReducedN.Class k, ReducedV.OfName _) =>
          if g k then None else Some (fromCore q)
      | _ => Some (fromCore q)
      end.

    (* The reduction's decode drops the class packages of recognised
       classes; every other core package maps to itself. *)
    Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) : W.Resolution :=
      SOd'.filterMap (keepBy (recognised J)) S'.

    Lemma toCore_pair : forall a b, toCore (a, b) = (toName a, toVer b).
    Proof. intros [n | k] [v | m]; reflexivity. Qed.

    Lemma fromCore_pair : forall m w, fromCore (m, w) = (fromName m, fromVer w).
    Proof. intros [n | k] [v | m]; reflexivity. Qed.

    Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
    Proof. intros [[n | k] [v | m]]; reflexivity. Qed.

    Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
    Proof. intros [[n | k] [v | m]]; reflexivity. Qed.

    Lemma toVer_inj : forall b b', toVer b = toVer b' -> b = b'.
    Proof. intros [v | n] [v' | n'] E; cbn in E; congruence. Qed.

    Lemma fromVer_inj : forall w w', fromVer w = fromVer w' -> w = w'.
    Proof. intros [v | n] [v' | n'] E; cbn in E; congruence. Qed.

    Lemma fromCore_embedPkg : forall p, fromCore (embedPkg p) = embedPkgW p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma toCore_embedPkgW : forall p, toCore (embedPkgW p) = embedPkg p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma mem_fromVS : forall ws w',
        Wide.VSet.In w' (fromVS ws) <->
        exists w, C.VSet.In w ws /\ w' = fromVer w.
    Proof. intros ws w'; unfold fromVS; apply SOvw.mem_map. Qed.

    Lemma mem_encodeW : forall J T q,
        C.PackageSet.In q (encodeW J T) <->
        (exists p, Wide.PackageSet.In p T /\ q = toCore p) \/
        (exists n v k,
           Wide.ConflictClassRel.In ((NW.Orig n, VW.Orig v), NW.Orig k)
             (Wide.inst_cls J) /\
           Wide.PackageSet.In (NW.Orig n, VW.Orig v) T /\
           q = (ReducedN.Class k, ReducedV.OfName n)).
    Proof.
      intros J T q; unfold encodeW.
      rewrite C.PackageSet.union_spec, SOe.mem_map, SOk.mem_filterMap.
      split; (intros [H | H]; [left; exact H | right]).
      - destruct H as [[[[n | k0] [v | m]] [k | k1]] [Hc Hf]];
          cbn beta iota in Hf; try discriminate Hf.
        apply if_some_iff in Hf; destruct Hf as [Hm <-].
        exists n, v, k; split; [exact Hc |].
        split; [apply Wide.PackageSet.mem_spec; exact Hm | reflexivity].
      - destruct H as [n [v [k [Hc [Hp ->]]]]].
        exists ((NW.Orig n, VW.Orig v), NW.Orig k); split; [exact Hc |];
          cbn beta iota.
        rewrite (proj2 (Wide.PackageSet.mem_spec _ _) Hp); reflexivity.
    Qed.

    Lemma mem_keepBy : forall g U p,
        Wide.PackageSet.In p (SOd'.filterMap (keepBy g) U) <->
        C.PackageSet.In (toCore p) U /\
        (forall k n, p = (NW.Carried k, VW.Carried n) -> g k = false).
    Proof.
      intros g U p; rewrite SOd'.mem_filterMap; split.
      - intros [[[n | k] [v | m]] [Hq Hf]]; cbn [keepBy fromCore] in Hf.
        4: destruct (g k) eqn:Hg; cbn iota in Hf; [discriminate Hf |].
        all: injection Hf as <-; split; [exact Hq |].
        all: intros k' n' E; try discriminate E.
        injection E as -> ->; exact Hg.
      - intros [Hp Hg]; exists (toCore p); split; [exact Hp |].
        destruct p as [[n | k] [v | m]]; cbn [toCore keepBy]; try reflexivity.
        rewrite (Hg k m eq_refl); reflexivity.
    Qed.

    Lemma recognised_spec : forall J k,
        recognised J k = true <->
        exists p, Wide.ConflictClassRel.In (p, NW.Orig k) (Wide.inst_cls J).
    Proof.
      intros J k; unfold recognised; rewrite existsb_exists; split.
      - intros [[p [k' | k']] [Hin Hf]]; cbn beta iota in Hf;
          [| discriminate Hf].
        destruct (N.compare k k') eqn:E; try discriminate Hf.
        apply NFacts.compare_eq_iff in E; subst k'.
        exists p; apply SOk.elements_in; exact Hin.
      - intros [p Hp]; exists (p, NW.Orig k); split;
          [apply SOk.elements_in; exact Hp |].
        cbn beta iota; rewrite (proj2 (NFacts.compare_eq_iff k k) eq_refl).
        reflexivity.
    Qed.

    Lemma mem_embedCls : forall I n v k,
        Wide.ConflictClassRel.In ((NW.Orig n, VW.Orig v), NW.Orig k)
          (Wide.inst_cls (embedW I))
        <-> CC.ConflictClassRel.In ((n, v), k) (CC.inst_cls I).
    Proof.
      intros I n v k; unfold embedW; cbn [Wide.inst_cls]; rewrite SOc.mem_map.
      split.
      - intros [[[n' v'] k'] [Hc E]]; cbn beta iota in E.
        unfold embedPkgW in E; cbn [fst snd] in E.
        injection E as -> -> ->; exact Hc.
      - intro Hc; exists ((n, v), k); split; [exact Hc | reflexivity].
    Qed.

    Lemma mem_embedSetW : forall (T : CC.PackageSet.t) n v,
        Wide.PackageSet.In (NW.Orig n, VW.Orig v) (SOp.map embedPkgW T) <->
        CC.PackageSet.In (n, v) T.
    Proof.
      intros T n v; rewrite SOp.mem_map; split.
      - intros [[n' v'] [Hp E]]; unfold embedPkgW in E; cbn [fst snd] in E.
        injection E as -> ->; exact Hp.
      - intro Hp; exists (n, v); split; [exact Hp | reflexivity].
    Qed.

    (* The codec, on the reduction's output: encodeW and decodeW at the
       embedded instance are the reduction's encode and decode. *)
    Theorem encodeW_embedW : forall I (T : CC.PackageSet.t),
        encodeW (embedW I) (SOp.map embedPkgW T) = coreResolution I T.
    Proof.
      intros I T; apply C.PackageSet.ext; intro q.
      rewrite mem_encodeW; unfold coreResolution; rewrite mem_reduceReal.
      cbn [CC.inst_real CC.inst_cls]; split.
      - intros [[p [Hp ->]] | [n [v [k [Hc [Hp ->]]]]]].
        + apply SOp.mem_map in Hp; destruct Hp as [p' [Hp' ->]].
          left; exists p'; split; [exact Hp' | apply toCore_embedPkgW].
        + right; exists n, v, k; split; [apply mem_embedCls; exact Hc |].
          split; [apply mem_embedSetW; exact Hp | reflexivity].
      - intros [[p [Hp ->]] | [n [v [k [Hc [Hp ->]]]]]].
        + left; exists (embedPkgW p); split;
            [apply SOp.mem_map; exists p; auto
            | symmetry; apply toCore_embedPkgW].
        + right; exists n, v, k; split; [apply mem_embedCls; exact Hc |].
          split; [apply mem_embedSetW; exact Hp | reflexivity].
    Qed.

    Theorem decodeW_embedW : forall I (U : C.PackageSet.t),
        C.PackageSet.Subset U (C.inst_real (reduce I)) ->
        decodeW (embedW I) U = SOp.map embedPkgW (conflictClassResolution U).
    Proof.
      intros I U Hsub; apply Wide.PackageSet.ext; intro p.
      unfold decodeW; rewrite mem_keepBy, SOp.mem_map; split.
      - intros [Hp Hr]; pose proof (Hsub _ Hp) as Hq.
        unfold reduce in Hq; cbn [C.inst_real] in Hq.
        apply mem_reduceReal in Hq.
        destruct Hq as [[q [_ E]] | [n [v [k [Hc [_ E]]]]]].
        + exists q; split; [apply mem_conflictClassResolution; rewrite <- E;
                            exact Hp |].
          rewrite <- (fromCore_toCore p), E; apply fromCore_embedPkg.
        + exfalso; rewrite <- (fromCore_toCore p), E in Hr.
          specialize (Hr k n eq_refl).
          assert (Ht : recognised (embedW I) k = true)
            by (apply recognised_spec; exists (NW.Orig n, VW.Orig v);
                apply mem_embedCls; exact Hc).
          congruence.
      - intros [q [Hq ->]]; apply mem_conflictClassResolution in Hq.
        split; [rewrite toCore_embedPkgW; exact Hq |].
        intros k n E; destruct q; discriminate E.
    Qed.

    Lemma fromVS_embedVS : forall vs, fromVS (embedVS vs) = SOv.map VW.Orig vs.
    Proof.
      intro vs; apply Wide.VSet.ext; intro w'.
      rewrite mem_fromVS, SOv.mem_map; split.
      - intros [w [Hw ->]]; unfold embedVS in Hw; apply SOvt.mem_map in Hw.
        destruct Hw as [v [Hv ->]]; exists v; auto.
      - intros [v [Hv ->]]; exists (ReducedV.Orig v); split; [| reflexivity].
        unfold embedVS; apply SOvt.mem_map; exists v; auto.
    Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus CC.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import CC.Reduction Codec.

    Definition RoundTripHyp (_ : CC.AsReduction.Inst) := True.
    Definition ResolutionsHyp (_ : CC.AsReduction.Inst)
        (_ : CC.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      Lifting.conflict_class_lift_resolutions I S.
    Definition lift_idempotent := Lifting.conflict_class_lift_idempotent.

    Module NEqb := UOTEqb N.

    Definition intoClass (k : N.t) (e : C.DependencyElt.t) : bool :=
      match e with
      | (_, (ReducedN.Class k', _)) => NEqb.eqb k' k
      | _ => false
      end.

    Definition classShaped (R' : C.PackageSet.t) (k : N.t)
        (e : C.DependencyElt.t) : bool :=
      match e with
      | ((ReducedN.Orig n, ReducedV.Orig v), (_, ws)) =>
          C.VSet.equal ws (C.VSet.singleton (ReducedV.OfName n)) &&
          (negb (C.PackageSet.mem (ReducedN.Orig n, ReducedV.Orig v) R') ||
           C.PackageSet.mem (ReducedN.Class k, ReducedV.OfName n) R')
      | _ => false
      end.

    Definition fromClassPkg (k : N.t) (e : C.DependencyElt.t) : bool :=
      match e with
      | ((ReducedN.Class k', _), _) => NEqb.eqb k' k
      | _ => false
      end.

    Definition edgeOK (R' : C.PackageSet.t) (k : N.t)
        (e : C.DependencyElt.t) : bool :=
      (negb (intoClass k e) || classShaped R' k e) && negb (fromClassPkg k e).

    Definition junkAt (k : N.t) (q : C.Package.t) : bool :=
      match q with
      | (ReducedN.Class k', ReducedV.Orig _) => NEqb.eqb k' k
      | _ => false
      end.

    Definition classAt (k : N.t) (q : C.Package.t) : bool :=
      match q with
      | (ReducedN.Class k', _) => NEqb.eqb k' k
      | _ => false
      end.

    (* Class k has the reduction's shape: some edge goes into it, every such
       edge is a member's (from (n, v) at exactly {OfName n}, whose class
       package is real when (n, v) is), no class package of k has an edge,
       no package (Class k, Orig v) is real, and the root is not of k. *)
    Definition recog (I' : C.Inst) (k : N.t) : bool :=
      C.DependencyRel.exists_ (intoClass k) (C.inst_deps I') &&
      C.DependencyRel.for_all (edgeOK (C.inst_real I') k) (C.inst_deps I') &&
      negb (C.PackageSet.exists_ (junkAt k) (C.inst_real I')) &&
      negb (classAt k (C.inst_root I')).

    Definition droppedName (I' : C.Inst) (m : ReducedN.t) : bool :=
      match m with ReducedN.Class k => recog I' k | ReducedN.Orig _ => false
        end.

    Module SOdw := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel Wide.Source.DependencyRel.
    Definition carryDep (I' : C.Inst) (e : C.DependencyElt.t) :
        option Wide.Source.DependencyElt.t :=
      match e with
      | (q, (m, ws)) =>
          if droppedName I' m then None
          else Some (fromCore q, (fromName m, fromVS ws))
      end.

    Module SOdc := SetOps C.DependencyElt Wide.ConflictClassElt
      C.DependencyRel Wide.ConflictClassRel.
    Definition member (I' : C.Inst) (e : C.DependencyElt.t) :
        option Wide.ConflictClassElt.t :=
      match e with
      | ((ReducedN.Orig n, ReducedV.Orig v), (ReducedN.Class k, _)) =>
          if recog I' k then Some ((NW.Orig n, VW.Orig v), NW.Orig k) else None
      | _ => None
      end.

    Definition lift (_ : CarryInput) (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst (SOd'.filterMap (keepBy (recog I')) (C.inst_real I'))
        (SOdw.filterMap (carryDep I') (C.inst_deps I'))
        (SOdc.filterMap (member I') (C.inst_deps I'))
        (fromCore (C.inst_root I')).

    Definition RecogP (I' : C.Inst) (k : N.t) : Prop :=
      (exists q ws,
         C.DependencyRel.In (q, (ReducedN.Class k, ws)) (C.inst_deps I')) /\
      (forall q ws,
         C.DependencyRel.In (q, (ReducedN.Class k, ws)) (C.inst_deps I') ->
         exists n v, q = (ReducedN.Orig n, ReducedV.Orig v) /\
           (forall w, C.VSet.In w ws <-> w = ReducedV.OfName n) /\
           (C.PackageSet.In q (C.inst_real I') ->
            C.PackageSet.In (ReducedN.Class k, ReducedV.OfName n)
              (C.inst_real I')))
      /\
      (forall w h, ~ C.DependencyRel.In ((ReducedN.Class k, w), h)
                       (C.inst_deps I')) /\
      (forall v, ~ C.PackageSet.In (ReducedN.Class k, ReducedV.Orig v)
                     (C.inst_real I')) /\
      (forall w, C.inst_root I' <> (ReducedN.Class k, w)).

    Lemma recog_spec : forall I' k, recog I' k = true <-> RecogP I' k.
    Proof.
      intros [R' D' r'] k; unfold recog, RecogP;
        cbn [C.inst_real C.inst_deps C.inst_root].
      rewrite !andb_true_iff, !negb_true_iff; split.
      - intros [[[Hex Hall] Hjunk] Hroot].
        apply C.DependencyRel.exists_spec' in Hex.
        rewrite C.DependencyRel.for_all_spec' in Hall.
        split; [| split; [| split; [| split]]].
        + destruct Hex as [[q [[a | k'] ws]] [He Hi]]; cbn [intoClass] in Hi;
            [discriminate Hi |].
          apply NEqb.eqb_true_iff in Hi; subst k'; exists q, ws; exact He.
        + intros q ws He; specialize (Hall _ He); unfold edgeOK in Hall.
          apply andb_true_iff in Hall; destruct Hall as [H1 _].
          cbn [intoClass] in H1; rewrite NEqb.eqb_refl in H1;
            cbn [negb orb] in H1.
          destruct q as [[n | k'] [v | m]]; cbn [classShaped] in H1;
            try discriminate H1.
          exists n, v; split; [reflexivity |].
          apply andb_true_iff in H1; destruct H1 as [Heq Hr]; split.
          * apply C.VSet.equal_spec in Heq; intro w.
            rewrite (Heq w), C.VSet.singleton_spec; reflexivity.
          * intro Hq; apply orb_true_iff in Hr; destruct Hr as [Hr | Hr].
            -- apply negb_true_iff, not_true_iff_false in Hr.
               exfalso; apply Hr, C.PackageSet.mem_spec; exact Hq.
            -- apply C.PackageSet.mem_spec; exact Hr.
        + intros w [m ws] He; specialize (Hall _ He); unfold edgeOK in Hall.
          apply andb_true_iff in Hall; destruct Hall as [_ H2].
          cbn [fromClassPkg] in H2; rewrite NEqb.eqb_refl in H2;
            discriminate H2.
        + intros v Hv.
          assert (E : C.PackageSet.exists_ (junkAt k) R' = true)
            by (apply C.PackageSet.exists_spec'; exists (ReducedN.Class k,
                  ReducedV.Orig v); split; [exact Hv | apply NEqb.eqb_refl]).
          congruence.
        + intros w Hw; subst r'; cbn [classAt] in Hroot.
          rewrite NEqb.eqb_refl in Hroot; discriminate Hroot.
      - intros [[q [ws He]] [Hshape [Hout [Hjunk Hroot]]]].
        split; [split; [split |] |].
        + apply C.DependencyRel.exists_spec';
          exists (q, (ReducedN.Class k, ws)).
          split; [exact He | apply NEqb.eqb_refl].
        + apply C.DependencyRel.for_all_spec'; intros [q' [m ws']] He'.
          unfold edgeOK; apply andb_true_iff; split.
          * destruct m as [a | k']; cbn [intoClass]; [reflexivity |].
            destruct (NEqb.eqb k' k) eqn:E; [| reflexivity].
            apply NEqb.eqb_true_iff in E; subst k'; cbn [negb orb].
            destruct (Hshape _ _ He') as [n [v [-> [Hws Hr]]]].
            cbn [classShaped]; apply andb_true_iff; split.
            -- apply C.VSet.equal_spec; intro w.
               rewrite (Hws w), C.VSet.singleton_spec; reflexivity.
            -- match goal with
               | |- context [C.PackageSet.mem ?q R'] =>
                   destruct (C.PackageSet.mem q R') eqn:Hm; [| reflexivity]
               end.
               cbn [negb orb]; apply C.PackageSet.mem_spec, Hr.
               apply C.PackageSet.mem_spec; exact Hm.
          * destruct q' as [[n | k'] w]; cbn [fromClassPkg];
              try reflexivity.
            destruct (NEqb.eqb k' k) eqn:E; [| reflexivity].
            apply NEqb.eqb_true_iff in E; subst k'.
            destruct (Hout w _ He').
        + destruct (C.PackageSet.exists_ (junkAt k) R') eqn:E;
            [| reflexivity].
          apply C.PackageSet.exists_spec' in E.
          destruct E as [[[n | k'] [v | m]] [Hq Hj]]; cbn [junkAt] in Hj;
            try discriminate Hj.
          apply NEqb.eqb_true_iff in Hj; subst k'; destruct (Hjunk v Hq).
        + destruct r' as [[n | k'] w]; cbn [classAt]; [reflexivity |].
          destruct (NEqb.eqb k' k) eqn:E; [| reflexivity].
          apply NEqb.eqb_true_iff in E; subst k'; destruct (Hroot w eq_refl).
    Qed.

    Lemma mem_liftReal : forall x I' p,
        Wide.PackageSet.In p (Wide.inst_real (lift x I')) <->
        C.PackageSet.In (toCore p) (C.inst_real I') /\
        (forall k n, p = (NW.Carried k, VW.Carried n) -> recog I' k = false).
    Proof. intros; unfold lift; cbn [Wide.inst_real]; apply mem_keepBy. Qed.

    Lemma mem_liftDeps : forall x I' p m' ws',
        Wide.Source.DependencyRel.In (p, (m', ws'))
          (Wide.inst_deps (lift x I')) <->
        exists m ws,
          C.DependencyRel.In (toCore p, (m, ws)) (C.inst_deps I') /\
          droppedName I' m = false /\ m' = fromName m /\ ws' = fromVS ws.
    Proof.
      intros x I' p m' ws'; unfold lift; cbn [Wide.inst_deps].
      rewrite SOdw.mem_filterMap; split.
      - intros [[q [m ws]] [He Hf]]; cbn [carryDep] in Hf.
        destruct (droppedName I' m) eqn:Hd; [discriminate Hf |].
        injection Hf as <- <- <-; exists m, ws.
        rewrite toCore_fromCore; auto.
      - intros [m [ws [He [Hd [-> ->]]]]]; exists (toCore p, (m, ws)).
        split; [exact He |]; cbn [carryDep]; rewrite Hd, fromCore_toCore.
        reflexivity.
    Qed.

    Lemma mem_liftCls : forall x I' p c,
        Wide.ConflictClassRel.In (p, c) (Wide.inst_cls (lift x I')) <->
        exists n v k ws, p = (NW.Orig n, VW.Orig v) /\ c = NW.Orig k /\
          C.DependencyRel.In
            ((ReducedN.Orig n, ReducedV.Orig v), (ReducedN.Class k, ws))
            (C.inst_deps I') /\ recog I' k = true.
    Proof.
      intros x I' p c; unfold lift; cbn [Wide.inst_cls].
      rewrite SOdc.mem_filterMap; split.
      - intros [[[[n | k0] [v | m0]] [[a | k] ws]] [He Hf]]; cbn [member] in Hf;
          try discriminate Hf.
        apply if_some_iff in Hf; destruct Hf as [Hk E].
        injection E as <- <-; exists n, v, k, ws; auto.
      - intros [n [v [k [ws [-> [-> [He Hk]]]]]]].
        exists ((ReducedN.Orig n, ReducedV.Orig v), (ReducedN.Class k, ws)).
        split; [exact He |]; cbn [member]; rewrite Hk; reflexivity.
    Qed.

    Lemma recognised_lift : forall x I' k,
        recognised (lift x I') k = recog I' k.
    Proof.
      intros x I' k; destruct (recog I' k) eqn:Hk.
      - apply recognised_spec; pose proof Hk as HP; apply recog_spec in HP.
        destruct HP as [[q [ws He]] [Hshape _]].
        destruct (Hshape _ _ He) as [n [v [-> _]]].
        exists (NW.Orig n, VW.Orig v); apply mem_liftCls;
          exists n, v, k, ws; auto.
      - destruct (recognised (lift x I') k) eqn:Hr; [| reflexivity].
        apply recognised_spec in Hr; destruct Hr as [p Hp].
        apply mem_liftCls in Hp.
        destruct Hp as [n [v [k' [ws [_ [E [_ Hk']]]]]]].
        injection E as <-; congruence.
    Qed.

    Lemma mem_decodeW_lift : forall x I' U p,
        Wide.PackageSet.In p (decodeW (lift x I') U) <->
        C.PackageSet.In (toCore p) U /\
        (forall k n, p = (NW.Carried k, VW.Carried n) -> recog I' k = false).
    Proof.
      intros x I' U p; unfold decodeW; rewrite mem_keepBy.
      setoid_rewrite recognised_lift; reflexivity.
    Qed.

    Theorem lift_sound : forall x I', K.Sound (lift x I') I'.
    Proof.
      intros x I' T [[Hsub Hroot Hdep Huniq] Hexcl].
      cbn [Wide.Source.inst_real Wide.Source.inst_deps Wide.Source.inst_root]
        in Hsub, Hroot, Hdep.
      assert (HR : forall p, Wide.PackageSet.In p T ->
                C.PackageSet.In (toCore p) (C.inst_real I') /\
                (forall k n, p = (NW.Carried k, VW.Carried n) ->
                   recog I' k = false))
        by (intros p Hp; apply (proj1 (mem_liftReal x I' p)), Hsub, Hp).
      constructor.
      - intros q Hq; apply mem_encodeW in Hq.
        destruct Hq as [[p [Hp ->]] | [n [v [k [Hc [Hp ->]]]]]].
        + exact (proj1 (HR p Hp)).
        + apply mem_liftCls in Hc.
          destruct Hc as [n' [v' [k' [ws [Ep [Ec [He Hk]]]]]]].
          injection Ep as <- <-; injection Ec as <-.
          apply recog_spec in Hk; destruct Hk as [_ [Hshape _]].
          destruct (Hshape _ _ He) as [n0 [v0 [Eq [_ Hreal]]]].
          injection Eq as <- <-; apply Hreal; exact (proj1 (HR _ Hp)).
      - apply mem_encodeW; left; exists (fromCore (C.inst_root I')).
        split; [exact Hroot | symmetry; apply toCore_fromCore].
      - intros q Hq m ws He; apply mem_encodeW in Hq.
        destruct Hq as [[p [Hp ->]] | [n [v [k [Hc [Hp ->]]]]]].
        + destruct (droppedName I' m) eqn:Hd.
          * destruct m as [a | k]; cbn [droppedName] in Hd; [discriminate Hd |].
            apply recog_spec in Hd as HP; destruct HP as [_ [Hshape _]].
            destruct (Hshape _ _ He) as [n [v [Eq [Hws _]]]].
            exists (ReducedV.OfName n); split; [apply Hws; reflexivity |].
            apply mem_encodeW; right; exists n, v, k.
            assert (Ep : p = (NW.Orig n, VW.Orig v))
              by (rewrite <- (fromCore_toCore p), Eq; reflexivity).
            split; [| split; [rewrite <- Ep; exact Hp | reflexivity]].
            apply mem_liftCls; exists n, v, k, ws; rewrite <- Eq; auto.
          * assert (Hd' : Wide.Source.DependencyRel.In
                            (p, (fromName m, fromVS ws))
                            (Wide.inst_deps (lift x I')))
              by (apply mem_liftDeps; exists m, ws; auto).
            destruct (Hdep _ Hp _ _ Hd') as [w' [Hw' Hw'T]].
            apply mem_fromVS in Hw'; destruct Hw' as [w [Hw ->]].
            exists w; split; [exact Hw |].
            apply mem_encodeW; left; exists (fromName m, fromVer w).
            split; [exact Hw'T |].
            rewrite <- fromCore_pair, toCore_fromCore; reflexivity.
        + exfalso; apply mem_liftCls in Hc.
          destruct Hc as [n' [v' [k' [ws' [_ [Ec [_ Hk]]]]]]].
          injection Ec as <-; apply recog_spec in Hk.
          destruct Hk as [_ [_ [Hout _]]];
            exact (Hout (ReducedV.OfName n) _ He).
      - assert (Hcls : forall n v k w, Wide.PackageSet.In (NW.Carried k, w) T ->
                  Wide.ConflictClassRel.In ((NW.Orig n, VW.Orig v), NW.Orig k)
                    (Wide.inst_cls (lift x I')) -> False).
        { intros n v k w Hp Hc; apply mem_liftCls in Hc.
          destruct Hc as [n' [v' [k' [ws [_ [Ec [_ Hk]]]]]]].
          injection Ec as <-; destruct (HR _ Hp) as [Hr Hn].
          destruct w as [u | m].
          - apply recog_spec in Hk; destruct Hk as [_ [_ [_ [Hjunk _]]]].
            exact (Hjunk u Hr).
          - rewrite (Hn k m eq_refl) in Hk; discriminate Hk. }
        intros nm w w' Hw Hw'; apply mem_encodeW in Hw, Hw'.
        destruct Hw as [[p [Hp E]] | [n [v [k [Hc [Hp E]]]]]];
          destruct Hw' as [[p' [Hp' E']] | [n' [v' [k' [Hc' [Hp' E']]]]]].
        + assert (Ep : p = (fromName nm, fromVer w))
            by (rewrite <- (fromCore_toCore p), <- E; apply fromCore_pair).
          assert (Ep' : p' = (fromName nm, fromVer w'))
            by (rewrite <- (fromCore_toCore p'), <- E'; apply fromCore_pair).
          subst p p'; apply fromVer_inj.
          exact (Huniq _ _ _ Hp Hp').
        + exfalso; injection E' as -> ->.
          destruct p as [[a | j] [b | b]]; cbn [toCore] in E;
            try discriminate E.
          all: injection E as <- _; exact (Hcls n' v' k' _ Hp Hc').
        + exfalso; injection E as -> ->.
          destruct p' as [[a | j] [b | b]]; cbn [toCore] in E';
            try discriminate E'.
          all: injection E' as <- _; exact (Hcls n v k _ Hp' Hc).
        + injection E as -> ->; injection E' as <- ->.
          pose proof (Hexcl (NW.Orig k) _ _ Hp Hp' Hc Hc') as Epp.
          injection Epp as <- _; reflexivity.
    Qed.

    Theorem lift_complete : forall x I', K.Complete (lift x I') I'.
    Proof.
      intros x I' U [Hsub Hroot Hdep Huniq].
      pose proof (mem_decodeW_lift x I' U) as HD.
      constructor; [constructor |];
        cbn [Wide.Source.inst_real Wide.Source.inst_deps Wide.Source.inst_root].
      - intros p Hp; apply HD in Hp; apply mem_liftReal.
        split; [apply Hsub |]; apply Hp.
      - apply HD; cbn [lift Wide.inst_root]; rewrite toCore_fromCore.
        split; [exact Hroot |]; intros k n E.
        destruct (recog I' k) eqn:Hk; [exfalso | reflexivity].
        apply recog_spec in Hk; destruct Hk as [_ [_ [_ [_ Hr]]]].
        apply (Hr (ReducedV.OfName n)).
        rewrite <- (toCore_fromCore (C.inst_root I')), E; reflexivity.
      - intros p Hp m' ws' Hd; apply HD in Hp; apply mem_liftDeps in Hd.
        destruct Hd as [m [ws [He [Hdn [-> ->]]]]].
        destruct (Hdep _ (proj1 Hp) _ _ He) as [w [Hw HwU]].
        exists (fromVer w); split; [apply mem_fromVS; exists w; auto |].
        apply HD; rewrite <- fromCore_pair, toCore_fromCore.
        split; [exact HwU |]; intros k n E.
        destruct m as [a | j]; cbn [fromName fromCore] in E;
          destruct w; try discriminate E.
        injection E as <- _; exact Hdn.
      - intros nm v v' Hv Hv'; apply HD in Hv, Hv'.
        rewrite toCore_pair in Hv, Hv'; apply toVer_inj.
        exact (Huniq _ _ _ (proj1 Hv) (proj1 Hv')).
      - intros c p p' Hp Hp' Hc Hc'; apply mem_liftCls in Hc, Hc'.
        destruct Hc as [n [v [k [ws [-> [-> [He Hk]]]]]]].
        destruct Hc' as [n' [v' [k' [ws' [-> [Ek [He' _]]]]]]].
        injection Ek as <-.
        apply HD in Hp, Hp'; cbn [toCore] in Hp, Hp'.
        apply recog_spec in Hk; destruct Hk as [_ [Hshape _]].
        assert (Hcl : forall n0 v0 ws0, C.PackageSet.In
                    (ReducedN.Orig n0, ReducedV.Orig v0) U ->
                  C.DependencyRel.In ((ReducedN.Orig n0, ReducedV.Orig v0),
                    (ReducedN.Class k, ws0)) (C.inst_deps I') ->
                  C.PackageSet.In (ReducedN.Class k, ReducedV.OfName n0) U).
        { intros n0 v0 ws0 HU H0.
          destruct (Hshape _ _ H0) as [n1 [v1 [Eq [Hws _]]]].
          injection Eq as <- <-.
          destruct (Hdep _ HU _ _ H0) as [w [Hw HwU]].
          apply Hws in Hw; subst w; exact HwU. }
        pose proof (Huniq _ _ _ (Hcl _ _ _ (proj1 Hp) He)
                      (Hcl _ _ _ (proj1 Hp') He')) as E.
        injection E as <-.
        pose proof (Huniq _ _ _ (proj1 Hp) (proj1 Hp')) as E.
        injection E as <-; reflexivity.
    Qed.

    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c I' _; split; [apply lift_sound | apply lift_complete].
    Qed.

    Lemma recog_reduce : forall I n v k,
        CC.ConflictClassRel.In ((n, v), k) (CC.inst_cls I) ->
        recog (reduce I) k = true.
    Proof.
      intros I n v k Hc; apply recog_spec; unfold reduce;
        cbn [C.inst_real C.inst_deps C.inst_root].
      split; [| split; [| split; [| split]]].
      - exists (embedPkg (n, v)),
          (Reduced.VSet.singleton (ReducedV.OfName n)).
        apply mem_reduceDeps; right; exists n, v, k; auto.
      - intros q ws He; apply mem_reduceDeps in He.
        destruct He as [[p [m [vs [_ E]]]] | [n' [v' [k' [Hc' E]]]]];
          [discriminate E |].
        injection E as -> <- ->; exists n', v'; split; [reflexivity |].
        split; [intro w; apply SOvt.singleton_in |].
        intro Hq; apply mem_reduceReal; right; exists n', v', k.
        split; [exact Hc' |]; split; [| reflexivity].
        exact (embedPkg_mem_real (n', v') I Hq).
      - intros w h He; apply mem_reduceDeps in He.
        destruct He as [[p [m [vs [_ E]]]] | [n0 [v0 [k0 [_ E]]]]];
          discriminate E.
      - intros u Hu; apply mem_reduceReal in Hu.
        destruct Hu as [[p [_ E]] | [n0 [v0 [k0 [_ [_ E]]]]]];
          discriminate E.
      - intros w E; discriminate E.
    Qed.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (CC.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros I _; change (lift tt (reduce I) = embedW I); unfold embedW.
      assert (Hr : Wide.inst_real (lift tt (reduce I)) =
                   SOp.map embedPkgW (CC.inst_real I)).
      { apply Wide.PackageSet.ext; intro p; rewrite mem_liftReal, SOp.mem_map.
        change (C.inst_real (reduce I)) with (reduceReal I); split.
        - intros [Hp Hn]; apply mem_reduceReal in Hp.
          destruct Hp as [[q [Hq E]] | [n [v [k [Hc [_ E]]]]]].
          + exists q; split; [exact Hq |].
            rewrite <- (fromCore_toCore p), E; apply fromCore_embedPkg.
          + exfalso; rewrite <- (fromCore_toCore p), E in Hn.
            specialize (Hn k n eq_refl).
            rewrite (recog_reduce I n v k Hc) in Hn.
            discriminate Hn.
        - intros [q [Hq ->]]; split.
          + rewrite toCore_embedPkgW; apply mem_reduceReal; left.
            exists q; auto.
          + intros k n E; destruct q; discriminate E. }
      assert (Hd : Wide.inst_deps (lift tt (reduce I)) =
                   SOd.map (fun '(p, (n, vs)) =>
                              (embedPkgW p, (NW.Orig n, SOv.map VW.Orig vs)))
                     (CC.inst_deps I)).
      { apply Wide.Source.DependencyRel.ext; intros [p [m' ws']].
        rewrite mem_liftDeps, SOd.mem_map.
        change (C.inst_deps (reduce I)) with (reduceDeps I).
        split.
        - intros [m [ws [He [Hdn [-> ->]]]]]; apply mem_reduceDeps in He.
          destruct He as [[q [n [vs [Hq E]]]] | [n [v [k [Hc E]]]]].
          + injection E as Ep -> ->; exists (q, (n, vs)); split; [exact Hq |].
            rewrite <- (fromCore_toCore p), Ep, fromCore_embedPkg,
              fromVS_embedVS; reflexivity.
          + injection E as _ -> _; cbn [droppedName] in Hdn.
            rewrite (recog_reduce I n v k Hc) in Hdn; discriminate Hdn.
        - intros [[q [n vs]] [Hq E]]; cbn beta iota in E.
          injection E as -> -> ->; exists (ReducedN.Orig n), (embedVS vs).
          split; [| split; [reflexivity | split; [reflexivity |]]];
            [| symmetry; apply fromVS_embedVS].
          rewrite toCore_embedPkgW; apply mem_reduceDeps; left.
          exists q, n, vs; auto. }
      assert (Hc : Wide.inst_cls (lift tt (reduce I)) =
                   SOc.map (fun '(p, k) => (embedPkgW p, NW.Orig k))
                     (CC.inst_cls I)).
      { apply Wide.ConflictClassRel.ext; intros [p c].
        rewrite mem_liftCls, SOc.mem_map.
        change (C.inst_deps (reduce I)) with (reduceDeps I).
        split.
        - intros [n [v [k [ws [-> [-> [He _]]]]]]]; apply mem_reduceDeps in He.
          destruct He as [[q [m [vs [_ E]]]] | [n' [v' [k' [Hc E]]]]];
            [discriminate E |].
          injection E as <- <- <- _; exists ((n, v), k); auto.
        - intros [[[n v] k] [Hc E]]; cbn beta iota in E; injection E as -> ->.
          exists n, v, k, (Reduced.VSet.singleton (ReducedV.OfName n)).
          split; [reflexivity | split; [reflexivity |]].
          split; [apply mem_reduceDeps; right; exists n, v, k; auto |].
          exact (recog_reduce I n v k Hc). }
      destruct (lift tt (reduce I)) as [R0 D0 O0 r0] eqn:EL.
      cbn [Wide.inst_real Wide.inst_deps Wide.inst_cls] in Hr, Hd, Hc.
      subst R0 D0 O0; f_equal.
      assert (Er : Wide.inst_root (lift tt (reduce I)) = r0)
        by (rewrite EL; reflexivity).
      rewrite <- Er; cbn [lift Wide.inst_root reduce C.inst_root].
      apply fromCore_embedPkg.
    Qed.

    Corollary embedW_correct : forall I,
        K.Sound (embedW I) (reduce I) /\ K.Complete (embedW I) (reduce I).
    Proof.
      intro I; pose proof (lift_round_trip I Logic.I) as E.
      change (lift tt (reduce I) = embedW I) in E; rewrite <- E.
      split; [apply lift_sound | apply lift_complete].
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryConflictClass.

Module NatCarry := CarryConflictClass Nat_as_OT Nat_as_OT.

(* The lift on the reduction's output and on core instances it never
   produces.  The resolutions on both sides and the codec between them are
   checked in test/theories/CarryConflictClassExamples.v. *)
Module Examples.
  Import NatCarry CC.Reduction Codec.

  Definition o (n v : nat) : C.Package.t := (ReducedN.Orig n, ReducedV.Orig v).
  Definition kp (k n : nat) : C.Package.t :=
    (ReducedN.Class k, ReducedV.OfName n).
  Definition wo (n v : nat) : Wide.Package.t := (NW.Orig n, VW.Orig v).
  Definition wk (k n : nat) : Wide.Package.t := (NW.Carried k, VW.Carried n).

  Definition nwEq (a b : NW.t) : bool :=
    match NW.compare a b with Eq => true | _ => false end.
  Definition vwEq (a b : VW.t) : bool :=
    match VW.compare a b with Eq => true | _ => false end.
  Definition pwEq (p q : Wide.Package.t) : bool :=
    nwEq (fst p) (fst q) && vwEq (snd p) (snd q).

  Definition sameW (I J : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real I) (Wide.inst_real J) &&
    Wide.Source.DependencyRel.equal (Wide.inst_deps I) (Wide.inst_deps J) &&
    Wide.ConflictClassRel.equal (Wide.inst_cls I) (Wide.inst_cls J) &&
    pwEq (Wide.inst_root I) (Wide.inst_root J).

  Definition mkCC Rl Dl Oml r : CC.Inst :=
    CC.MkInst (CC.PackageSet.ofList Rl) (CC.Source.DependencyRel.ofList Dl)
      (CC.ConflictClassRel.ofList Oml) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl Oml r : Wide.Inst :=
    Wide.MkInst (Wide.PackageSet.ofList Rl)
      (Wide.Source.DependencyRel.ofList Dl)
      (Wide.ConflictClassRel.ofList Oml) r.

  Definition cvs (l : list ReducedV.t) := C.VSet.ofList l.
  Definition wvs (l : list VW.t) := Wide.VSet.ofList l.

  (* (a) The reduction of Smoke's clsI: (1,10), (1,11), (2,20), all in
     class 0, root (1,10).  Class 0 is recognised, and the lift is clsI
     embedded. *)
  Definition clsI : CC.Inst :=
    mkCC [(1, 10); (1, 11); (2, 20)] [] [((1, 10), 0); ((1, 11), 0);
                                        ((2, 20), 0)] (1, 10).
  Definition ccA := reduce clsI.
  Definition liftA := Lift.lift tt ccA.
  Example ccA_lift : sameW liftA (embedW clsI) = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  Nothing to recognise;
     the lift carries the instance as it is. *)
  Definition ccB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (ReducedN.Orig 2, cvs [ReducedV.Orig 20]))] (o 1 10).
  Definition liftB := Lift.lift tt ccB.
  Example ccB_lift : sameW liftB
    (mkW [wo 1 10; wo 2 20] [(wo 1 10, (NW.Orig 2, wvs [VW.Orig 20]))] []
       (wo 1 10)) = true.
  Proof. reflexivity. Qed.

  (* (d) The root (1,1) needs class 0 at name 2 or name 3.  Not the
     reduction's edge, so class 0 is carried.  In the first design no lift
     was correct here. *)
  Definition ccD := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    [(o 1 1, (ReducedN.Class 0, cvs [ReducedV.OfName 2; ReducedV.OfName 3]));
     (o 2 1, (ReducedN.Class 0, cvs [ReducedV.OfName 2]));
     (o 3 1, (ReducedN.Class 0, cvs [ReducedV.OfName 3]))] (o 1 1).
  Definition liftD := Lift.lift tt ccD.
  Example ccD_lift : sameW liftD
    (mkW [wo 1 1; wo 2 1; wo 3 1; wk 0 2; wk 0 3]
       [(wo 1 1, (NW.Carried 0, wvs [VW.Carried 2; VW.Carried 3]));
        (wo 2 1, (NW.Carried 0, wvs [VW.Carried 2]));
        (wo 3 1, (NW.Carried 0, wvs [VW.Carried 3]))]
       [] (wo 1 1)) = true.
  Proof. reflexivity. Qed.
End Examples.
