From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core ConflictClass StructuralCarry.
Import ListNotations.

Module StructuralCarryConflictClass (N V : UsualOrderedType).
  Module S := StructuralCarry N V.
  Import S.
  Import CC.Reduction.
  Module NEqb := UOTEqb N.

  Definition fromName (m : Name.t) : NW.t :=
    match m with Name.Orig n => inl n | Name.Class k => inr k end.
  Definition fromVer (w : Version.t) : VW.t :=
    match w with Version.Orig v => inl v | Version.Name n => inr n end.

  Module SOvw := SetOps VersionOT VW C.VSet W.VSet.
  Definition fromVS (ws : C.VSet.t) : W.VSet.t := SOvw.map fromVer ws.

  Definition intoClass (k : N.t) (e : C.DependencyElt.t) : bool :=
    match e with
    | (_, (Name.Class k', _)) => NEqb.eqb k' k
    | _ => false
    end.

  Definition classShaped (R' : C.PackageSet.t) (k : N.t)
      (e : C.DependencyElt.t) : bool :=
    match e with
    | ((Name.Orig n, Version.Orig v), (_, ws)) =>
        C.VSet.equal ws (C.VSet.singleton (Version.Name n)) &&
        (negb (C.PackageSet.mem (Name.Orig n, Version.Orig v) R') ||
         C.PackageSet.mem (Name.Class k, Version.Name n) R')
    | _ => false
    end.

  Definition fromClassPkg (k : N.t) (e : C.DependencyElt.t) : bool :=
    match e with
    | ((Name.Class k', Version.Name _), _) => NEqb.eqb k' k
    | _ => false
    end.

  Definition edgeOK (R' : C.PackageSet.t) (k : N.t)
      (e : C.DependencyElt.t) : bool :=
    (negb (intoClass k e) || classShaped R' k e) && negb (fromClassPkg k e).

  Definition junkAt (k : N.t) (q : C.Package.t) : bool :=
    match q with
    | (Name.Class k', Version.Orig _) => NEqb.eqb k' k
    | _ => false
    end.

  Definition classAt (k : N.t) (q : C.Package.t) : bool :=
    match q with
    | (Name.Class k', _) => NEqb.eqb k' k
    | _ => false
    end.

  (* Class k has the reduction's shape: some edge goes into it, every such
     edge is a member's (from (n, v) at exactly {Name n}, whose class
     package is real when (n, v) is), no class package of k has an edge,
     no package (Class k, Orig v) is real, and the root is not of k. *)
  Definition recog (I' : C.Inst) (k : N.t) : bool :=
    C.DependencyRel.exists_ (intoClass k) (C.inst_deps I') &&
    C.DependencyRel.for_all (edgeOK (C.inst_real I') k) (C.inst_deps I') &&
    negb (C.PackageSet.exists_ (junkAt k) (C.inst_real I')) &&
    negb (classAt k (C.inst_root I')).

  (* decodeW's filter, with the recogniser as a parameter. *)
  Definition keepBy (g : N.t -> bool) (q : C.Package.t) :
      option W.Package.t :=
    match q with
    | (Name.Class k, Version.Name _) => if g k then None else Some (fromCore q)
    | _ => Some (fromCore q)
    end.

  Definition droppedName (I' : C.Inst) (m : Name.t) : bool :=
    match m with Name.Class k => recog I' k | Name.Orig _ => false end.

  Module SOdw := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.
  Definition carryDep (I' : C.Inst) (e : C.DependencyElt.t) :
      option W.Source.DependencyElt.t :=
    match e with
    | (q, (m, ws)) =>
        if droppedName I' m then None
        else Some (fromCore q, (fromName m, fromVS ws))
    end.

  Module SOdc := SetOps C.DependencyElt W.ConflictClassElt
    C.DependencyRel W.ConflictClassRel.
  Definition member (I' : C.Inst) (e : C.DependencyElt.t) :
      option W.ConflictClassElt.t :=
    match e with
    | ((Name.Orig n, Version.Orig v), (Name.Class k, _)) =>
        if recog I' k then Some ((inl n, inl v), inl k) else None
    | _ => None
    end.

  Definition lift (_ : CC.Package.t) (I' : C.Inst) : W.Inst :=
    W.MkInst (SOd'.filterMap (keepBy (recog I')) (C.inst_real I'))
      (SOdw.filterMap (carryDep I') (C.inst_deps I'))
      (SOdc.filterMap (member I') (C.inst_deps I'))
      (fromCore (C.inst_root I')).

  Definition toName (a : NW.t) : Name.t :=
    match a with inl n => Name.Orig n | inr k => Name.Class k end.
  Definition toVer (b : VW.t) : Version.t :=
    match b with inl v => Version.Orig v | inr n => Version.Name n end.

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
      W.VSet.In w' (fromVS ws) <-> exists w, C.VSet.In w ws /\ w' = fromVer w.
  Proof. intros ws w'; unfold fromVS; apply SOvw.mem_map. Qed.

  Lemma mem_encodeW : forall J T q,
      C.PackageSet.In q (encodeW J T) <->
      (exists p, W.PackageSet.In p T /\ q = toCore p) \/
      (exists n v k,
         W.ConflictClassRel.In ((inl n, inl v), inl k) (W.inst_cls J) /\
         W.PackageSet.In (inl n, inl v) T /\
         q = (Name.Class k, Version.Name n)).
  Proof.
    intros J T q; unfold encodeW.
    rewrite C.PackageSet.union_spec, SOe.mem_map, SOk.mem_filterMap.
    split; (intros [H | H]; [left; exact H | right]).
    - destruct H as [[[[n | k0] [v | m]] [k | k1]] [Hc Hf]];
        cbn beta iota in Hf; try discriminate Hf.
      apply if_some_iff in Hf; destruct Hf as [Hm <-].
      exists n, v, k; split; [exact Hc |].
      split; [apply W.PackageSet.mem_spec; exact Hm | reflexivity].
    - destruct H as [n [v [k [Hc [Hp ->]]]]].
      exists ((inl n, inl v), inl k); split; [exact Hc |]; cbn beta iota.
      rewrite (proj2 (W.PackageSet.mem_spec _ _) Hp); reflexivity.
  Qed.

  Lemma mem_keepBy : forall g U p,
      W.PackageSet.In p (SOd'.filterMap (keepBy g) U) <->
      C.PackageSet.In (toCore p) U /\
      (forall k n, p = (inr k, inr n) -> g k = false).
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

  Lemma decodeW_keepBy : forall J U,
      decodeW J U = SOd'.filterMap (keepBy (recognised J)) U.
  Proof. reflexivity. Qed.

  Lemma recognised_spec : forall J k,
      recognised J k = true <->
      exists p, W.ConflictClassRel.In (p, inl k) (W.inst_cls J).
  Proof.
    intros J k; unfold recognised; rewrite existsb_exists; split.
    - intros [[p [k' | k']] [Hin Hf]]; cbn beta iota in Hf;
        [| discriminate Hf].
      destruct (N.compare k k') eqn:E; try discriminate Hf.
      apply NFacts.compare_eq_iff in E; subst k'.
      exists p; apply SOk.elements_in; exact Hin.
    - intros [p Hp]; exists (p, inl k); split;
        [apply SOk.elements_in; exact Hp |].
      cbn beta iota; rewrite (proj2 (NFacts.compare_eq_iff k k) eq_refl).
      reflexivity.
  Qed.

  Lemma mem_embedCls : forall I n v k,
      W.ConflictClassRel.In ((inl n, inl v), inl k) (W.inst_cls (embedW I))
      <-> CC.ConflictClassRel.In ((n, v), k) (CC.inst_cls I).
  Proof.
    intros I n v k; unfold embedW; cbn [W.inst_cls]; rewrite SOc.mem_map.
    split.
    - intros [[[n' v'] k'] [Hc E]]; cbn beta iota in E.
      unfold embedPkgW in E; cbn [fst snd] in E.
      injection E as -> -> ->; exact Hc.
    - intro Hc; exists ((n, v), k); split; [exact Hc | reflexivity].
  Qed.

  Lemma mem_embedSetW : forall (T : CC.PackageSet.t) n v,
      W.PackageSet.In (inl n, inl v) (SOp.map embedPkgW T) <->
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
    intros I U Hsub; apply W.PackageSet.ext; intro p.
    rewrite decodeW_keepBy, mem_keepBy, SOp.mem_map; split.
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
          by (apply recognised_spec; exists (inl n, inl v);
              apply mem_embedCls; exact Hc).
        congruence.
    - intros [q [Hq ->]]; apply mem_conflictClassResolution in Hq.
      split; [rewrite toCore_embedPkgW; exact Hq |].
      intros k n E; destruct q; discriminate E.
  Qed.

  Definition RecogP (I' : C.Inst) (k : N.t) : Prop :=
    (exists q ws,
       C.DependencyRel.In (q, (Name.Class k, ws)) (C.inst_deps I')) /\
    (forall q ws,
       C.DependencyRel.In (q, (Name.Class k, ws)) (C.inst_deps I') ->
       exists n v, q = (Name.Orig n, Version.Orig v) /\
         (forall w, C.VSet.In w ws <-> w = Version.Name n) /\
         (C.PackageSet.In q (C.inst_real I') ->
          C.PackageSet.In (Name.Class k, Version.Name n) (C.inst_real I')))
    /\
    (forall n h, ~ C.DependencyRel.In ((Name.Class k, Version.Name n), h)
                     (C.inst_deps I')) /\
    (forall v, ~ C.PackageSet.In (Name.Class k, Version.Orig v)
                   (C.inst_real I')) /\
    (forall w, C.inst_root I' <> (Name.Class k, w)).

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
      + intros n [m ws] He; specialize (Hall _ He); unfold edgeOK in Hall.
        apply andb_true_iff in Hall; destruct Hall as [_ H2].
        cbn [fromClassPkg] in H2; rewrite NEqb.eqb_refl in H2;
          discriminate H2.
      + intros v Hv.
        assert (E : C.PackageSet.exists_ (junkAt k) R' = true)
          by (apply C.PackageSet.exists_spec'; exists (Name.Class k,
                Version.Orig v); split; [exact Hv | apply NEqb.eqb_refl]).
        congruence.
      + intros w Hw; subst r'; cbn [classAt] in Hroot.
        rewrite NEqb.eqb_refl in Hroot; discriminate Hroot.
    - intros [[q [ws He]] [Hshape [Hout [Hjunk Hroot]]]].
      split; [split; [split |] |].
      + apply C.DependencyRel.exists_spec'; exists (q, (Name.Class k, ws)).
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
        * destruct q' as [[n | k'] [v | m']]; cbn [fromClassPkg];
            try reflexivity.
          destruct (NEqb.eqb k' k) eqn:E; [| reflexivity].
          apply NEqb.eqb_true_iff in E; subst k'.
          destruct (Hout m' _ He').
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
      W.PackageSet.In p (W.inst_real (lift x I')) <->
      C.PackageSet.In (toCore p) (C.inst_real I') /\
      (forall k n, p = (inr k, inr n) -> recog I' k = false).
  Proof. intros; unfold lift; cbn [W.inst_real]; apply mem_keepBy. Qed.

  Lemma mem_liftDeps : forall x I' p m' ws',
      W.Source.DependencyRel.In (p, (m', ws')) (W.inst_deps (lift x I')) <->
      exists m ws,
        C.DependencyRel.In (toCore p, (m, ws)) (C.inst_deps I') /\
        droppedName I' m = false /\ m' = fromName m /\ ws' = fromVS ws.
  Proof.
    intros x I' p m' ws'; unfold lift; cbn [W.inst_deps].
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
      W.ConflictClassRel.In (p, c) (W.inst_cls (lift x I')) <->
      exists n v k ws, p = (inl n, inl v) /\ c = inl k /\
        C.DependencyRel.In ((Name.Orig n, Version.Orig v), (Name.Class k, ws))
          (C.inst_deps I') /\ recog I' k = true.
  Proof.
    intros x I' p c; unfold lift; cbn [W.inst_cls].
    rewrite SOdc.mem_filterMap; split.
    - intros [[[[n | k0] [v | m0]] [[a | k] ws]] [He Hf]]; cbn [member] in Hf;
        try discriminate Hf.
      apply if_some_iff in Hf; destruct Hf as [Hk E].
      injection E as <- <-; exists n, v, k, ws; auto.
    - intros [n [v [k [ws [-> [-> [He Hk]]]]]]].
      exists ((Name.Orig n, Version.Orig v), (Name.Class k, ws)).
      split; [exact He |]; cbn [member]; rewrite Hk; reflexivity.
  Qed.

  Lemma recognised_lift : forall x I' k,
      recognised (lift x I') k = recog I' k.
  Proof.
    intros x I' k; destruct (recog I' k) eqn:Hk.
    - apply recognised_spec; pose proof Hk as HP; apply recog_spec in HP.
      destruct HP as [[q [ws He]] [Hshape _]].
      destruct (Hshape _ _ He) as [n [v [-> _]]].
      exists (inl n, inl v); apply mem_liftCls; exists n, v, k, ws; auto.
    - destruct (recognised (lift x I') k) eqn:Hr; [| reflexivity].
      apply recognised_spec in Hr; destruct Hr as [p Hp].
      apply mem_liftCls in Hp.
      destruct Hp as [n [v [k' [ws [_ [E [_ Hk']]]]]]].
      injection E as <-; congruence.
  Qed.

  Lemma mem_decodeW_lift : forall x I' U p,
      W.PackageSet.In p (decodeW (lift x I') U) <->
      C.PackageSet.In (toCore p) U /\
      (forall k n, p = (inr k, inr n) -> recog I' k = false).
  Proof.
    intros x I' U p; rewrite decodeW_keepBy, mem_keepBy.
    setoid_rewrite recognised_lift; reflexivity.
  Qed.

  Theorem lift_sound : forall x I', Sound (lift x I') I'.
  Proof.
    intros x I' T [[Hsub Hroot Hdep Huniq] Hexcl].
    cbn [W.Source.inst_real W.Source.inst_deps W.Source.inst_root]
      in Hsub, Hroot, Hdep.
    assert (HR : forall p, W.PackageSet.In p T ->
              C.PackageSet.In (toCore p) (C.inst_real I') /\
              (forall k n, p = (inr k, inr n) -> recog I' k = false))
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
          exists (Version.Name n); split; [apply Hws; reflexivity |].
          apply mem_encodeW; right; exists n, v, k.
          assert (Ep : p = (inl n, inl v))
            by (rewrite <- (fromCore_toCore p), Eq; reflexivity).
          split; [| split; [rewrite <- Ep; exact Hp | reflexivity]].
          apply mem_liftCls; exists n, v, k, ws; rewrite <- Eq; auto.
        * assert (Hd' : W.Source.DependencyRel.In (p, (fromName m, fromVS ws))
                          (W.inst_deps (lift x I')))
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
        destruct Hk as [_ [_ [Hout _]]]; exact (Hout n _ He).
    - assert (Hcls : forall n v k w, W.PackageSet.In (inr k, w) T ->
                W.ConflictClassRel.In ((inl n, inl v), inl k)
                  (W.inst_cls (lift x I')) -> False).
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
        pose proof (Hexcl (inl k) _ _ Hp Hp' Hc Hc') as Epp.
        injection Epp as <- _; reflexivity.
  Qed.

  Theorem lift_complete : forall x I', Complete (lift x I') I'.
  Proof.
    intros x I' U [Hsub Hroot Hdep Huniq].
    pose proof (mem_decodeW_lift x I' U) as HD.
    constructor; [constructor |];
      cbn [W.Source.inst_real W.Source.inst_deps W.Source.inst_root].
    - intros p Hp; apply HD in Hp; apply mem_liftReal.
      split; [apply Hsub |]; apply Hp.
    - apply HD; cbn [lift W.inst_root]; rewrite toCore_fromCore.
      split; [exact Hroot |]; intros k n E.
      destruct (recog I' k) eqn:Hk; [exfalso | reflexivity].
      apply recog_spec in Hk; destruct Hk as [_ [_ [_ [_ Hr]]]].
      apply (Hr (Version.Name n)).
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
                  (Name.Orig n0, Version.Orig v0) U ->
                C.DependencyRel.In ((Name.Orig n0, Version.Orig v0),
                  (Name.Class k, ws0)) (C.inst_deps I') ->
                C.PackageSet.In (Name.Class k, Version.Name n0) U).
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

  (* Neither x nor Liftable is used: the lift is sound and complete on
     every core instance. *)
  Theorem lift_correct_all : forall x I',
      Sound (lift x I') I' /\ Complete (lift x I') I'.
  Proof. intros; split; [apply lift_sound | apply lift_complete]. Qed.

  Lemma recog_reduce : forall I n v k,
      CC.ConflictClassRel.In ((n, v), k) (CC.inst_cls I) ->
      recog (reduce I) k = true.
  Proof.
    intros I n v k Hc; apply recog_spec; unfold reduce;
      cbn [C.inst_real C.inst_deps C.inst_root].
    split; [| split; [| split; [| split]]].
    - exists (embedPkg (n, v)),
        (Reduced.VSet.singleton (Version.Name n)).
      apply mem_reduceDeps; right; exists n, v, k; auto.
    - intros q ws He; apply mem_reduceDeps in He.
      destruct He as [[p [m [vs [_ E]]]] | [n' [v' [k' [Hc' E]]]]];
        [discriminate E |].
      injection E as -> <- ->; exists n', v'; split; [reflexivity |].
      split; [intro w; apply SOvt.singleton_in |].
      intro Hq; apply mem_reduceReal; right; exists n', v', k.
      split; [exact Hc' |]; split; [| reflexivity].
      exact (embedPkg_mem_real (n', v') I Hq).
    - intros n' h He; apply mem_reduceDeps in He.
      destruct He as [[p [m [vs [_ E]]]] | [n0 [v0 [k0 [_ E]]]]];
        discriminate E.
    - intros u Hu; apply mem_reduceReal in Hu.
      destruct Hu as [[p [_ E]] | [n0 [v0 [k0 [_ [_ E]]]]]];
        discriminate E.
    - intros w E; discriminate E.
  Qed.

  Lemma fromVS_embedVS : forall vs, fromVS (embedVS vs) = SOv.map inl vs.
  Proof.
    intro vs; apply W.VSet.ext; intro w'.
    rewrite mem_fromVS, SOv.mem_map; split.
    - intros [w [Hw ->]]; unfold embedVS in Hw; apply SOvt.mem_map in Hw.
      destruct Hw as [v [Hv ->]]; exists v; auto.
    - intros [v [Hv ->]]; exists (Version.Orig v); split; [| reflexivity].
      unfold embedVS; apply SOvt.mem_map; exists v; auto.
  Qed.

  Theorem lift_round_trip : forall I,
      lift (CC.inst_root I) (reduce I) = embedW I.
  Proof.
    intro I; unfold embedW.
    assert (Hr : W.inst_real (lift (CC.inst_root I) (reduce I)) =
                 SOp.map embedPkgW (CC.inst_real I)).
    { apply W.PackageSet.ext; intro p; rewrite mem_liftReal, SOp.mem_map.
      change (C.inst_real (reduce I)) with (reduceReal I); split.
      - intros [Hp Hn]; apply mem_reduceReal in Hp.
        destruct Hp as [[q [Hq E]] | [n [v [k [Hc [_ E]]]]]].
        + exists q; split; [exact Hq |].
          rewrite <- (fromCore_toCore p), E; apply fromCore_embedPkg.
        + exfalso; rewrite <- (fromCore_toCore p), E in Hn.
          specialize (Hn k n eq_refl); rewrite (recog_reduce I n v k Hc) in Hn.
          discriminate Hn.
      - intros [q [Hq ->]]; split.
        + rewrite toCore_embedPkgW; apply mem_reduceReal; left.
          exists q; auto.
        + intros k n E; destruct q; discriminate E. }
    assert (Hd : W.inst_deps (lift (CC.inst_root I) (reduce I)) =
                 SOd.map (fun '(p, (n, vs)) =>
                            (embedPkgW p, (inl n, SOv.map inl vs)))
                   (CC.inst_deps I)).
    { apply W.Source.DependencyRel.ext; intros [p [m' ws']].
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
        injection E as -> -> ->; exists (Name.Orig n), (embedVS vs).
        split; [| split; [reflexivity | split; [reflexivity |]]];
          [| symmetry; apply fromVS_embedVS].
        rewrite toCore_embedPkgW; apply mem_reduceDeps; left.
        exists q, n, vs; auto. }
    assert (Hc : W.inst_cls (lift (CC.inst_root I) (reduce I)) =
                 SOc.map (fun '(p, k) => (embedPkgW p, inl k))
                   (CC.inst_cls I)).
    { apply W.ConflictClassRel.ext; intros [p c].
      rewrite mem_liftCls, SOc.mem_map.
      change (C.inst_deps (reduce I)) with (reduceDeps I).
      split.
      - intros [n [v [k [ws [-> [-> [He _]]]]]]]; apply mem_reduceDeps in He.
        destruct He as [[q [m [vs [_ E]]]] | [n' [v' [k' [Hc E]]]]];
          [discriminate E |].
        injection E as <- <- <- _; exists ((n, v), k); auto.
      - intros [[[n v] k] [Hc E]]; cbn beta iota in E; injection E as -> ->.
        exists n, v, k, (Reduced.VSet.singleton (Version.Name n)).
        split; [reflexivity | split; [reflexivity |]].
        split; [apply mem_reduceDeps; right; exists n, v, k; auto |].
        exact (recog_reduce I n v k Hc). }
    destruct (lift (CC.inst_root I) (reduce I)) as [R0 D0 O0 r0] eqn:EL.
    cbn [W.inst_real W.inst_deps W.inst_cls] in Hr, Hd, Hc.
    subst R0 D0 O0; f_equal.
    assert (Er : W.inst_root (lift (CC.inst_root I) (reduce I)) = r0)
      by (rewrite EL; reflexivity).
    rewrite <- Er; cbn [lift W.inst_root reduce C.inst_root].
    apply fromCore_embedPkg.
  Qed.

  Corollary embedW_correct : forall I,
      Sound (embedW I) (reduce I) /\ Complete (embedW I) (reduce I).
  Proof.
    intro I; rewrite <- lift_round_trip; apply lift_correct_all.
  Qed.

  (* Liftable holds whenever the core root is the input's root, embedded:
     the lift itself is the witness. *)
  Theorem liftable_root : forall x I',
      C.inst_root I' = embedPkg x -> Liftable x I'.
  Proof.
    intros x I' Er; exists (lift x I'); split; [| apply lift_correct_all].
    cbn [lift W.inst_root]; rewrite Er; apply fromCore_embedPkg.
  Qed.

  Module AsCarryingLift <: S.IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip := lift_round_trip.
    Definition StructuralHyp (_ : CC.Package.t) (_ : C.Inst) : Prop := True.
    Definition structural_hyp_reduce (I0 : CC.Inst) :
        StructuralHyp (CC.inst_root I0) (reduce I0) := Logic.I.
    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ _; apply lift_correct_all. Qed.
  End AsCarryingLift.
End StructuralCarryConflictClass.

Module NatCarry := StructuralCarryConflictClass Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output and on core
   instances it never produces, with the resolutions on both sides and the
   codec between them. *)
Module Examples.
  Module L := NatCarry.
  Module S := L.S.
  Module CC := S.CC.
  Module R := CC.Reduction.
  Module C := S.C.
  Module W := S.W.

  Definition o (n v : nat) : C.Package.t := (R.Name.Orig n, R.Version.Orig v).
  Definition kp (k n : nat) : C.Package.t :=
    (R.Name.Class k, R.Version.Name n).
  Definition wo (n v : nat) : W.Package.t := (inl n, inl v).
  Definition wk (k n : nat) : W.Package.t := (inr k, inr n).

  (* Core's resolution conditions as a boolean, by membership alone, as in
     StructuralExamples.v. *)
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
        negb (nameEq (fst p) (fst q)) ||
        match R.Version.compare (snd p) (snd q) with Eq => true | _ => false
        end) Sl) Sl.

  Definition nwEq (a b : S.NW.t) : bool :=
    match S.NW.compare a b with Eq => true | _ => false end.
  Definition vwEq (a b : S.VW.t) : bool :=
    match S.VW.compare a b with Eq => true | _ => false end.
  Definition pwEq (p q : W.Package.t) : bool :=
    nwEq (fst p) (fst q) && vwEq (snd p) (snd q).

  Definition wOK (I : W.Inst) (Sl : list W.Package.t) : bool :=
    let SS := W.PackageSet.ofList Sl in
    let Om := W.ConflictClassRel.elements (W.inst_cls I) in
    forallb (fun p => W.PackageSet.mem p (W.inst_real I)) Sl &&
    W.PackageSet.mem (W.inst_root I) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) ||
        existsb (fun q => nwEq n (fst q) && W.VSet.mem (snd q) vs) Sl)
      (W.Source.DependencyRel.elements (W.inst_deps I)) &&
    forallb (fun p => forallb (fun q =>
        negb (nwEq (fst p) (fst q)) || vwEq (snd p) (snd q)) Sl) Sl &&
    forallb (fun '((p, k)) => forallb (fun '((q, k')) =>
        negb (nwEq k k' && W.PackageSet.mem p SS &&
              W.PackageSet.mem q SS) || pwEq p q) Om) Om.

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.Source.DependencyRel.equal (W.inst_deps I) (W.inst_deps J) &&
    W.ConflictClassRel.equal (W.inst_cls I) (W.inst_cls J) &&
    pwEq (W.inst_root I) (W.inst_root J).

  (* The codec on the lift: encodeW of a W resolution, decodeW of a core
     one, each compared with the set expected. *)
  Definition encOK (J : W.Inst) (Sl : list W.Package.t)
      (El : list C.Package.t) : bool :=
    C.PackageSet.equal (S.encodeW J (W.PackageSet.ofList Sl))
      (C.PackageSet.ofList El).
  Definition decOK (J : W.Inst) (El : list C.Package.t)
      (Sl : list W.Package.t) : bool :=
    W.PackageSet.equal (S.decodeW J (C.PackageSet.ofList El))
      (W.PackageSet.ofList Sl).

  Definition mkCC Rl Dl Oml r : CC.Inst :=
    CC.MkInst (CC.PackageSet.ofList Rl) (CC.Source.DependencyRel.ofList Dl)
      (CC.ConflictClassRel.ofList Oml) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl Oml r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.Source.DependencyRel.ofList Dl)
      (W.ConflictClassRel.ofList Oml) r.

  Definition cvs (l : list R.Version.t) := C.VSet.ofList l.
  Definition wvs (l : list S.VW.t) := W.VSet.ofList l.

  (* (a) The reduction of Smoke's clsI: (1,10), (1,11), (2,20), all in
     class 0, root (1,10).  Class 0 is recognised, and the lift is clsI
     embedded.  Its one resolution is {(1,10)}; the core's is {(1,10),
     class 0 at name 1}; choosing (2,20) as well is excluded on both
     sides. *)
  Definition clsI : CC.Inst :=
    mkCC [(1, 10); (1, 11); (2, 20)] [] [((1, 10), 0); ((1, 11), 0);
                                        ((2, 20), 0)] (1, 10).
  Definition ccA := R.reduce clsI.
  Definition liftA := L.lift (1, 10) ccA.
  Example ccA_lift : sameW liftA (S.embedW clsI) = true.
  Proof. reflexivity. Qed.
  Example ccA_lift_explicit : sameW liftA
    (mkW [wo 1 10; wo 1 11; wo 2 20] []
       [(wo 1 10, inl 0); (wo 1 11, inl 0); (wo 2 20, inl 0)] (wo 1 10))
    = true.
  Proof. reflexivity. Qed.
  Example ccA_w : wOK liftA [wo 1 10] = true.
  Proof. reflexivity. Qed.
  Example ccA_w_excl : wOK liftA [wo 1 10; wo 2 20] = false.
  Proof. reflexivity. Qed.
  Example ccA_core : coreOK ccA [o 1 10; kp 0 1] = true.
  Proof. reflexivity. Qed.
  Example ccA_core_excl :
    coreOK ccA [o 1 10; kp 0 1; o 2 20; kp 0 2] = false.
  Proof. reflexivity. Qed.
  Example ccA_enc : encOK liftA [wo 1 10] [o 1 10; kp 0 1] = true.
  Proof. reflexivity. Qed.
  Example ccA_dec : decOK liftA [o 1 10; kp 0 1] [wo 1 10] = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  Nothing to recognise;
     the lift carries the instance as it is, and both sides have
     {(1,10), (2,20)}. *)
  Definition ccB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (R.Name.Orig 2, cvs [R.Version.Orig 20]))] (o 1 10).
  Definition liftB := L.lift (1, 10) ccB.
  Example ccB_lift : sameW liftB
    (mkW [wo 1 10; wo 2 20] [(wo 1 10, (inl 2, wvs [inl 20]))] []
       (wo 1 10)) = true.
  Proof. reflexivity. Qed.
  Example ccB_core : coreOK ccB [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_w : wOK liftB [wo 1 10; wo 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_enc : encOK liftB [wo 1 10; wo 2 20] [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_dec : decOK liftB [o 1 10; o 2 20] [wo 1 10; wo 2 20] = true.
  Proof. reflexivity. Qed.

  (* (c) The root needs class 0 with no version.  The edge is not at
     {Name 1}, so class 0 is carried: the root needs (inr 0) at no
     version.  Neither side has a resolution. *)
  Definition ccC := mkCore [o 1 10; kp 0 1]
    [(o 1 10, (R.Name.Class 0, C.VSet.empty))] (o 1 10).
  Definition liftC := L.lift (1, 10) ccC.
  Example ccC_lift : sameW liftC
    (mkW [wo 1 10; wk 0 1] [(wo 1 10, (inr 0, W.VSet.empty))] []
       (wo 1 10)) = true.
  Proof. reflexivity. Qed.
  Example ccC_core_root : coreOK ccC [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example ccC_core_cls : coreOK ccC [o 1 10; kp 0 1] = false.
  Proof. reflexivity. Qed.
  Example ccC_w_root : wOK liftC [wo 1 10] = false.
  Proof. reflexivity. Qed.
  Example ccC_w_cls : wOK liftC [wo 1 10; wk 0 1] = false.
  Proof. reflexivity. Qed.

  (* (d) The root (1,1) needs class 0 at name 2 or name 3.  Not the
     reduction's edge, so class 0 is carried, and the lift's resolutions
     are the core's: {(1,1), class 0 at 2}, with (2,1) or not, and the
     same at 3.  In the first design no lift was correct here. *)
  Definition ccD := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    [(o 1 1, (R.Name.Class 0, cvs [R.Version.Name 2; R.Version.Name 3]));
     (o 2 1, (R.Name.Class 0, cvs [R.Version.Name 2]));
     (o 3 1, (R.Name.Class 0, cvs [R.Version.Name 3]))] (o 1 1).
  Definition liftD := L.lift (1, 1) ccD.
  Example ccD_lift : sameW liftD
    (mkW [wo 1 1; wo 2 1; wo 3 1; wk 0 2; wk 0 3]
       [(wo 1 1, (inr 0, wvs [inr 2; inr 3]));
        (wo 2 1, (inr 0, wvs [inr 2])); (wo 3 1, (inr 0, wvs [inr 3]))]
       [] (wo 1 1)) = true.
  Proof. reflexivity. Qed.
  Example ccD_core : coreOK ccD [o 1 1; kp 0 2] = true.
  Proof. reflexivity. Qed.
  Example ccD_core_root_alone : coreOK ccD [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example ccD_core_both : coreOK ccD [o 1 1; kp 0 2; kp 0 3] = false.
  Proof. reflexivity. Qed.
  Example ccD_w : wOK liftD [wo 1 1; wk 0 2] = true.
  Proof. reflexivity. Qed.
  Example ccD_w_root_alone : wOK liftD [wo 1 1] = false.
  Proof. reflexivity. Qed.
  Example ccD_w_both : wOK liftD [wo 1 1; wk 0 2; wk 0 3] = false.
  Proof. reflexivity. Qed.
  Example ccD_enc : encOK liftD [wo 1 1; wk 0 2] [o 1 1; kp 0 2] = true.
  Proof. reflexivity. Qed.
  Example ccD_dec : decOK liftD [o 1 1; kp 0 2] [wo 1 1; wk 0 2] = true.
  Proof. reflexivity. Qed.

  (* (h) The first pilot's ccH: the root needs class 0 at another name, 2,
     and that class package needs (2,1).  Class 0 is carried; both sides
     have {(1,1), class 0 at 2, (2,1)}, and not without (2,1). *)
  Definition ccH := mkCore [o 1 1; kp 0 2; o 2 1]
    [(o 1 1, (R.Name.Class 0, cvs [R.Version.Name 2]));
     (kp 0 2, (R.Name.Orig 2, cvs [R.Version.Orig 1]))] (o 1 1).
  Definition liftH := L.lift (1, 1) ccH.
  Example ccH_lift : sameW liftH
    (mkW [wo 1 1; wk 0 2; wo 2 1]
       [(wo 1 1, (inr 0, wvs [inr 2])); (wk 0 2, (inl 2, wvs [inl 1]))]
       [] (wo 1 1)) = true.
  Proof. reflexivity. Qed.
  Example ccH_core : coreOK ccH [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example ccH_core_no2 : coreOK ccH [o 1 1; kp 0 2] = false.
  Proof. reflexivity. Qed.
  Example ccH_w : wOK liftH [wo 1 1; wk 0 2; wo 2 1] = true.
  Proof. reflexivity. Qed.
  Example ccH_w_no2 : wOK liftH [wo 1 1; wk 0 2] = false.
  Proof. reflexivity. Qed.
  Example ccH_enc :
    encOK liftH [wo 1 1; wk 0 2; wo 2 1] [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example ccH_dec :
    decOK liftH [o 1 1; kp 0 2; o 2 1] [wo 1 1; wk 0 2; wo 2 1] = true.
  Proof. reflexivity. Qed.

  (* (p2), (p3) The first pilot's pair: the root (1,1) needs class 0 at
     name 2 or name 3; each member needs its class package and each class
     package its member; in p2 (3,1) needs the missing (4,1), in p3 (2,1)
     does.  Class 0 is carried, so the lift need not find the dead branch:
     the lift's resolution is p2's {(1,1), class 0 at 2, (2,1)}, and p3's
     at 3. *)
  Definition pEdges (dead : nat) :=
    [(o 1 1, (R.Name.Class 0, cvs [R.Version.Name 2; R.Version.Name 3]));
     (o 2 1, (R.Name.Class 0, cvs [R.Version.Name 2]));
     (o 3 1, (R.Name.Class 0, cvs [R.Version.Name 3]));
     (kp 0 2, (R.Name.Orig 2, cvs [R.Version.Orig 1]));
     (kp 0 3, (R.Name.Orig 3, cvs [R.Version.Orig 1]));
     (o dead 1, (R.Name.Orig 4, cvs [R.Version.Orig 1]))].
  Definition p2 := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    (pEdges 3) (o 1 1).
  Definition p3 := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    (pEdges 2) (o 1 1).
  Definition wpEdges (dead : nat) :=
    [(wo 1 1, (inr 0, wvs [inr 2; inr 3]));
     (wo 2 1, (inr 0, wvs [inr 2])); (wo 3 1, (inr 0, wvs [inr 3]));
     (wk 0 2, (inl 2, wvs [inl 1])); (wk 0 3, (inl 3, wvs [inl 1]));
     (wo dead 1, (inl 4, wvs [inl 1]))].
  Definition liftP2 := L.lift (1, 1) p2.
  Definition liftP3 := L.lift (1, 1) p3.
  Example p2_lift : sameW liftP2
    (mkW [wo 1 1; wo 2 1; wo 3 1; wk 0 2; wk 0 3] (wpEdges 3) [] (wo 1 1))
    = true.
  Proof. reflexivity. Qed.
  Example p3_lift : sameW liftP3
    (mkW [wo 1 1; wo 2 1; wo 3 1; wk 0 2; wk 0 3] (wpEdges 2) [] (wo 1 1))
    = true.
  Proof. reflexivity. Qed.
  Example p2_core : coreOK p2 [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example p2_core_3 : coreOK p2 [o 1 1; kp 0 3; o 3 1] = false.
  Proof. reflexivity. Qed.
  Example p3_core : coreOK p3 [o 1 1; kp 0 3; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example p3_core_2 : coreOK p3 [o 1 1; kp 0 2; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example p2_w : wOK liftP2 [wo 1 1; wk 0 2; wo 2 1] = true.
  Proof. reflexivity. Qed.
  Example p2_w_3 : wOK liftP2 [wo 1 1; wk 0 3; wo 3 1] = false.
  Proof. reflexivity. Qed.
  Example p3_w : wOK liftP3 [wo 1 1; wk 0 3; wo 3 1] = true.
  Proof. reflexivity. Qed.
  Example p3_w_2 : wOK liftP3 [wo 1 1; wk 0 2; wo 2 1] = false.
  Proof. reflexivity. Qed.
  Example p2_enc :
    encOK liftP2 [wo 1 1; wk 0 2; wo 2 1] [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example p3_dec :
    decOK liftP3 [o 1 1; kp 0 3; o 3 1] [wo 1 1; wk 0 3; wo 3 1] = true.
  Proof. reflexivity. Qed.

  (* (m) A recognised class and a carried one, sharing the root: (1,10)
     and (2,20) are members of class 0 in the reduction's shape; (1,10)
     also needs class 1 at name 2, whose class package needs (3,30).
     Class 0 becomes a class of the lift and class 1 is carried.  Both
     sides have {(1,10), (class 1 at 2), (3,30)}, the core with class 0
     at 1 as well, and choosing (2,20) too is excluded on both. *)
  Definition ccM := mkCore [o 1 10; kp 0 1; o 2 20; kp 0 2; kp 1 2; o 3 30]
    [(o 1 10, (R.Name.Class 0, cvs [R.Version.Name 1]));
     (o 2 20, (R.Name.Class 0, cvs [R.Version.Name 2]));
     (o 1 10, (R.Name.Class 1, cvs [R.Version.Name 2]));
     (kp 1 2, (R.Name.Orig 3, cvs [R.Version.Orig 30]))] (o 1 10).
  Definition liftM := L.lift (1, 10) ccM.
  Example ccM_lift : sameW liftM
    (mkW [wo 1 10; wo 2 20; wk 1 2; wo 3 30]
       [(wo 1 10, (inr 1, wvs [inr 2])); (wk 1 2, (inl 3, wvs [inl 30]))]
       [(wo 1 10, inl 0); (wo 2 20, inl 0)] (wo 1 10)) = true.
  Proof. reflexivity. Qed.
  Example ccM_core : coreOK ccM [o 1 10; kp 0 1; kp 1 2; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example ccM_core_excl :
    coreOK ccM [o 1 10; kp 0 1; kp 1 2; o 3 30; o 2 20; kp 0 2] = false.
  Proof. reflexivity. Qed.
  Example ccM_w : wOK liftM [wo 1 10; wk 1 2; wo 3 30] = true.
  Proof. reflexivity. Qed.
  Example ccM_w_excl : wOK liftM [wo 1 10; wk 1 2; wo 3 30; wo 2 20] = false.
  Proof. reflexivity. Qed.
  Example ccM_enc : encOK liftM [wo 1 10; wk 1 2; wo 3 30]
    [o 1 10; kp 0 1; kp 1 2; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example ccM_dec : decOK liftM [o 1 10; kp 0 1; kp 1 2; o 3 30]
    [wo 1 10; wk 1 2; wo 3 30] = true.
  Proof. reflexivity. Qed.

  (* (d), (h), p2 and p3 are liftable here, with the lift as witness. *)
  Theorem ccD_liftable : S.Liftable (1, 1) ccD.
  Proof. apply L.liftable_root; reflexivity. Qed.
  Theorem ccH_liftable : S.Liftable (1, 1) ccH.
  Proof. apply L.liftable_root; reflexivity. Qed.
  Theorem p2_liftable : S.Liftable (1, 1) p2.
  Proof. apply L.liftable_root; reflexivity. Qed.
  Theorem p3_liftable : S.Liftable (1, 1) p3.
  Proof. apply L.liftable_root; reflexivity. Qed.
End Examples.
