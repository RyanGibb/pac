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
End Examples.
