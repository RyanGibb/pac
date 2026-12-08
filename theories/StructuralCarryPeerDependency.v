From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Concurrent PeerDependency
  CarryPeerDependency.
Import ListNotations.

Module StructuralCarryPeerDependency (N V G : UsualOrderedType).
  Module S := CarryPeerDependency N V G.
  Import S.
  Import PD.Reduction.

  (* Carrying: a core package read by rd, an edge as itself.  Every edge
     goes to a core name, so none is recognised. *)
  Module SOvw := SetOps PD.Concurrent.Reduction.VersionOT VW C.VSet W.VSet.
  Definition carryVS (ws : C.VSet.t) : W.VSet.t := SOvw.map inr ws.

  Definition carryDep (rd : C.Package.t -> W.Package.t)
      (e : C.DependencyElt.t) : W.Source.DependencyElt.t :=
    (rd (fst e), (inr (fst (snd e)), carryVS (snd (snd e)))).

  Module SOcd := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.

  Definition carryWith (rd : C.Package.t -> W.Package.t) (I' : C.Inst) :
      W.Inst :=
    W.MkInst (SOcw.map rd (C.inst_real I'))
      (SOcd.map (carryDep rd) (C.inst_deps I')) W.PeerDependencyRel.empty
      granW (rd (C.inst_root I')).

  Definition carryAll (I' : C.Inst) : W.Inst := carryWith fromCore I'.

  Definition pkgEqb (p q : C.Package.t) : bool :=
    match C.Package.compare p q with Eq => true | _ => false end.

  Definition instEqb (A B : C.Inst) : bool :=
    C.PackageSet.equal (C.inst_real A) (C.inst_real B) &&
    C.DependencyRel.equal (C.inst_deps A) (C.inst_deps B) &&
    pkgEqb (C.inst_root A) (C.inst_root B).

  (* The lift recognises the core instance when it is the reduction of
     lift_0 of it, and then is that instance read in the wider names;
     otherwise it carries every package and edge as itself. *)
  Definition lift (x : PD.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    let J := Lifting.lift (fst x) (snd x) I' in
    if instEqb (reduce J) I' then embedW J else carryAll I'.

  Definition StructuralHyp (_ : PD.AsLift.LiftInput) (_ : C.Inst) : Prop :=
    True.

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

  Lemma instEqb_true : forall A B, instEqb A B = true -> A = B.
  Proof.
    intros [RA DA rA] [RB DB rB]; unfold instEqb;
      cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite !andb_true_iff; intros [[H1 H2] H3].
    apply C.PackageSet.equal_spec, C.PackageSet.ext in H1.
    apply C.DependencyRel.equal_spec, C.DependencyRel.ext in H2.
    apply pkgEqb_true in H3; subst; reflexivity.
  Qed.

  Lemma instEqb_refl : forall A, instEqb A A = true.
  Proof.
    intros [R D r]; unfold instEqb; cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite pkgEqb_refl.
    rewrite (proj2 (C.PackageSet.equal_spec R R) (fun _ => iff_refl _)).
    rewrite (proj2 (C.DependencyRel.equal_spec D D) (fun _ => iff_refl _)).
    reflexivity.
  Qed.

  (* Carrying is correct wherever its reading of packages is faithful. *)
  Lemma mem_carryVS : forall ws y,
      W.VSet.In y (carryVS ws) <-> exists y', C.VSet.In y' ws /\ y = inr y'.
  Proof. intros; apply SOvw.mem_map. Qed.

  Lemma recSrc_carryDep : forall rd d, recSrc (carryDep rd d) = None.
  Proof.
    intros rd [p [k ws]]; unfold recSrc, carryDep; cbn [fst snd].
    destruct (rd p) as [[n | k'] [[v w] | y]]; reflexivity.
  Qed.

  Lemma mem_carry_real : forall rd I' x,
      W.PackageSet.In x (W.inst_real (carryWith rd I')) <->
      exists q, C.PackageSet.In q (C.inst_real I') /\ x = rd q.
  Proof. intros; apply SOcw.mem_map. Qed.

  Lemma mem_carry_deps : forall rd I' p nm vs,
      W.Source.DependencyRel.In (p, (nm, vs)) (W.inst_deps (carryWith rd I'))
      <-> exists q k ws, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
        p = rd q /\ nm = inr k /\ vs = carryVS ws.
  Proof.
    intros rd I' p nm vs; cbn [carryWith W.inst_deps]; rewrite SOcd.mem_map.
    split.
    - intros [[q [k ws]] [H E]]; unfold carryDep in E; cbn [fst snd] in E.
      injection E as -> -> ->; exists q, k, ws; auto.
    - intros (q & k & ws & H & -> & -> & ->); exists (q, (k, ws)); auto.
  Qed.

  Lemma recognisedInt_carry : forall rd I' n v m,
      recognisedInt (carryWith rd I') n v m = false.
  Proof.
    intros rd I' n v m; destruct (recognisedInt _ n v m) eqn:E;
      [exfalso | reflexivity].
    unfold recognisedInt in E; apply W.Source.DependencyRel.exists_spec' in E.
    destruct E as [[p [nm vs]] [He Hb]].
    apply mem_carry_deps in He; destruct He as (q & k & ws & _ & -> & -> & ->).
    change (rd q, (inr k, carryVS ws)) with (carryDep rd (q, (k, ws))) in Hb.
    rewrite recSrc_carryDep in Hb; discriminate Hb.
  Qed.

  Record CarryOK (rd : C.Package.t -> W.Package.t) (I' : C.Inst) : Prop :=
    { co_toCore : forall q, toCore (rd q) = Some q
    ; co_target : forall p k ws y,
        C.DependencyRel.In (p, (k, ws)) (C.inst_deps I') ->
        rd (k, y) = fromCore (k, y)
    ; co_name : forall q1 q2, C.PackageSet.In q1 (C.inst_real I') ->
        C.PackageSet.In q2 (C.inst_real I') -> fst q1 = fst q2 ->
        fst (rd q1) = fst (rd q2)
    ; co_decode : forall q, C.PackageSet.In q (C.inst_real I') ->
        decodePkg (carryWith rd I') q = Some (rd q) }.

  Lemma rd_injective : forall rd, (forall q, toCore (rd q) = Some q) ->
      forall q q', rd q = rd q' -> q = q'.
  Proof.
    intros rd H q q' E; assert (Some q = Some q') as E'
      by (rewrite <- (H q), <- (H q'), E; reflexivity).
    injection E' as ->; reflexivity.
  Qed.

  (* Two packages that toCore reads, with one name and one granularity,
     are two versions of one core name. *)
  Lemma toCore_name : forall nm z1 z2 q1 q2,
      toCore (nm, z1) = Some q1 -> toCore (nm, z2) = Some q2 ->
      granW z1 = granW z2 -> fst q1 = fst q2.
  Proof.
    intros [n | k] [[v1 w1] | y1] [[v2 w2] | y2] q1 q2 E1 E2 Eg;
      cbn [toCore granW] in *; try discriminate E1; try discriminate E2.
    - injection E1 as <-; injection E2 as <-; injection Eg as ->.
      reflexivity.
    - injection E1 as <-; injection E2 as <-; reflexivity.
  Qed.

  Lemma encode_carry : forall rd I' Sw pi q,
      C.PackageSet.In q (encodeW (carryWith rd I') Sw pi) <->
      exists p, W.PackageSet.In p Sw /\ toCore p = Some q.
  Proof.
    intros rd I' Sw pi q; unfold encodeW.
    rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap.
    split;
      [intros [H | [e [He Hq]]]; [exact H | exfalso] | intro H; left; exact H].
    destruct e as [p [nm vs]]; apply mem_carry_deps in He.
    destruct He as (q' & k & ws & _ & -> & -> & ->).
    change (rd q', (inr k, carryVS ws)) with (carryDep rd (q', (k, ws)))
      in Hq.
    unfold intermediatesW in Hq; rewrite recSrc_carryDep in Hq.
    exact (C.PackageSet.empty_spec Hq).
  Qed.

  Theorem carryWith_sound : forall rd I', CarryOK rd I' ->
      Sound (carryWith rd I') I'.
  Proof.
    intros rd I' Hc Sw pi [[Hsub Hroot Hpc Hpf Hvg Hps] _].
    cbn [W.Concurrent.inst_real W.Concurrent.inst_deps W.Concurrent.inst_gran
         W.Concurrent.inst_root] in Hsub, Hroot, Hpc, Hvg.
    pose proof (co_toCore _ _ Hc) as Ht.
    assert (Henc : forall q, C.PackageSet.In q (encodeW (carryWith rd I') Sw pi)
              <-> W.PackageSet.In (rd q) Sw).
    { intro q; rewrite encode_carry; split.
      - intros [p [Hp Hpq]].
        destruct (proj1 (mem_carry_real _ _ _) (Hsub _ Hp)) as [q0 [_ ->]].
        rewrite Ht in Hpq; injection Hpq as ->; exact Hp.
      - intro H; exists (rd q); auto. }
    assert (Hreal : forall q, W.PackageSet.In (rd q) Sw ->
              C.PackageSet.In q (C.inst_real I')).
    { intros q H.
      destruct (proj1 (mem_carry_real _ _ _) (Hsub _ H)) as [q0 [Hq0 E]].
      rewrite (rd_injective _ Ht _ _ E); exact Hq0. }
    constructor.
    - intros q Hq; apply Henc in Hq; exact (Hreal _ Hq).
    - apply Henc; exact Hroot.
    - intros q Hq k ws Hd; apply Henc in Hq.
      destruct (Hpc _ Hq (inr k) (carryVS ws)) as [y [Hy [HyS _]]];
        [apply mem_carry_deps; exists q, k, ws; auto |].
      apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
      exists y'; split; [exact Hy' |].
      pose proof (co_target _ _ Hc _ _ _ y' Hd) as Et.
      apply (proj2 (Henc (k, y'))).
      exact (eq_ind_r (fun z => W.PackageSet.In z Sw) HyS Et).
    - intros k y1 y2 H1 H2; apply Henc in H1, H2.
      pose proof (Hreal _ H1) as R1; pose proof (Hreal _ H2) as R2.
      pose proof (co_name _ _ Hc _ _ R1 R2 eq_refl) as En.
      destruct (PD.Concurrent.Reduction.VersionOT.eq_dec y1 y2) as [E | Ne];
        [exact E | exfalso].
      destruct (rd (k, y1)) as [nm z1] eqn:E1;
        destruct (rd (k, y2)) as [nm' z2] eqn:E2.
      cbn [fst] in En; subst nm'.
      apply (Hvg nm z1 z2 H1 H2).
      + intros ->; apply Ne.
        assert (E : rd (k, y1) = rd (k, y2)) by congruence.
        apply (rd_injective _ Ht) in E; congruence.
      + pose proof (Ht (k, y1)) as T1; pose proof (Ht (k, y2)) as T2.
        rewrite E1 in T1; rewrite E2 in T2.
        destruct nm as [n | k']; destruct z1 as [[v1 w1] | z1];
          destruct z2 as [[v2 w2] | z2]; cbn [toCore granW] in *;
          try discriminate T1; try discriminate T2; [| reflexivity].
        injection T1 as Tk1 _; injection T2 as Tk2 _.
        rewrite <- Tk2 in Tk1; injection Tk1 as ->; reflexivity.
  Qed.

  Theorem carryWith_complete : forall rd I', CarryOK rd I' ->
      Complete (carryWith rd I') I'.
  Proof.
    intros rd I' Hc S' HS'; pose proof HS' as [Hsub Hroot Hdep Huniq].
    pose proof (co_toCore _ _ Hc) as Ht.
    assert (Hdec : forall x,
              W.PackageSet.In x (decodeSetW (carryWith rd I') S') <->
              exists q, C.PackageSet.In q S' /\ x = rd q).
    { intro x; unfold decodeSetW; rewrite SOcw.mem_filterMap; split.
      - intros [q [Hq Hd]]; rewrite (co_decode _ _ Hc _ (Hsub _ Hq)) in Hd.
        injection Hd as <-; exists q; auto.
      - intros [q [Hq ->]]; exists q; split; [exact Hq |].
        exact (co_decode _ _ Hc _ (Hsub _ Hq)). }
    assert (Hin : forall q, C.PackageSet.In q S' ->
              W.PackageSet.In (rd q) (decodeSetW (carryWith rd I') S'))
      by (intros q Hq; apply Hdec; exists q; auto).
    assert (Hback : forall x q,
              W.PackageSet.In x (decodeSetW (carryWith rd I') S') ->
              toCore x = Some q -> C.PackageSet.In q S').
    { intros x q Hx Hq; apply Hdec in Hx; destruct Hx as [q0 [Hq0 ->]].
      rewrite Ht in Hq; injection Hq as <-; exact Hq0. }
    assert (Hpar : forall c,
              W.ParentRel.In c (decodeParW (carryWith rd I') S') <->
              exists q k ws y, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I')
                /\ C.VSet.In y ws /\
                W.PackageSet.In (rd q) (decodeSetW (carryWith rd I') S') /\
                W.PackageSet.In (inr k, inr y)
                  (decodeSetW (carryWith rd I') S') /\
                c = ((inr k, inr y), rd q)).
    { intro c; unfold decodeParW; rewrite SOdq.mem_unionMap; split.
      - intros [[p [nm vs]] [He Hc']].
        apply mem_carry_deps in He.
        destruct He as (q & k & ws & Hd & -> & -> & ->).
        unfold parentsOf in Hc'; apply SOvq.mem_filterMap_if in Hc'.
        destruct Hc' as [y [Hy [Hb ->]]]; cbn [fst snd] in Hy, Hb |- *.
        apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
        unfold parentOK in Hb; cbn [fst snd] in Hb.
        change (rd q, (inr k, carryVS ws)) with (carryDep rd (q, (k, ws)))
          in Hb.
        rewrite recSrc_carryDep in Hb; cbn [fst snd] in Hb.
        rewrite andb_true_iff, !W.PackageSet.mem_spec in Hb.
        exists q, k, ws, y'; tauto.
      - intros (q & k & ws & y & Hd & Hy & Hq & Hk & ->).
        exists (carryDep rd (q, (k, ws))); split;
          [apply mem_carry_deps; exists q, k, ws; auto |].
        unfold parentsOf; apply SOvq.mem_filterMap_if.
        exists (inr y); unfold carryDep; cbn [fst snd].
        split; [apply mem_carryVS; exists y; auto |].
        split; [| reflexivity].
        unfold parentOK; cbn [fst snd].
        change (rd q, (inr k, carryVS ws)) with (carryDep rd (q, (k, ws))).
        rewrite recSrc_carryDep; cbn [fst snd].
        rewrite andb_true_iff, !W.PackageSet.mem_spec; auto. }
    constructor; [constructor |];
      cbn [W.Concurrent.inst_real W.Concurrent.inst_deps W.Concurrent.inst_gran
           W.Concurrent.inst_root].
    - intros x Hx; apply Hdec in Hx; destruct Hx as [q [Hq ->]].
      apply mem_carry_real; exists q; auto.
    - exact (Hin _ Hroot).
    - intros x Hx nm vs Hd; apply Hdec in Hx; destruct Hx as [q [Hq ->]].
      apply mem_carry_deps in Hd.
      destruct Hd as (q' & k & ws & Hd & E & -> & ->).
      apply (rd_injective _ Ht) in E; subst q'.
      destruct (Hdep _ Hq _ _ Hd) as [y [Hy HyS]].
      assert (Hk : W.PackageSet.In (inr k, inr y)
                     (decodeSetW (carryWith rd I') S')).
      { pose proof (co_target _ _ Hc _ _ _ y Hd) as Et.
        exact (eq_ind (rd (k, y))
                 (fun z => W.PackageSet.In z (decodeSetW (carryWith rd I') S'))
                 (Hin _ HyS) _ Et). }
      exists (inr y); split; [apply mem_carryVS; exists y; auto |].
      split; [exact Hk |].
      apply Hpar; exists q, k, ws, y; repeat split; auto.
    - intros nm z1 z2 P H1 H2; apply Hpar in H1, H2.
      destruct H1 as (q1 & k1 & ws1 & y1 & _ & _ & _ & Hk1 & E1).
      destruct H2 as (q2 & k2 & ws2 & y2 & _ & _ & _ & Hk2 & E2).
      injection E1 as -> -> ->; injection E2; intros; subst.
      rewrite (Huniq _ _ _ (Hback _ _ Hk1 eq_refl) (Hback _ _ Hk2 eq_refl)).
      reflexivity.
    - intros nm z1 z2 H1 H2 Hne Eg.
      destruct (toCore (nm, z1)) as [q1 |] eqn:T1;
        [| apply Hdec in H1; destruct H1 as [q [_ E]];
           rewrite E, Ht in T1; discriminate T1].
      destruct (toCore (nm, z2)) as [q2 |] eqn:T2;
        [| apply Hdec in H2; destruct H2 as [q [_ E]];
           rewrite E, Ht in T2; discriminate T2].
      pose proof (toCore_name _ _ _ _ _ T1 T2 Eg) as En.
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
    - intros p _ n vs Hth; cbn [carryWith W.inst_peers] in Hth.
      destruct (W.PeerDependencyRel.empty_spec Hth).
  Qed.

  Lemma carryAll_ok : forall I', CarryOK fromCore I'.
  Proof.
    intro I'; constructor.
    - exact toCore_fromCore.
    - reflexivity.
    - intros q1 q2 _ _ E; unfold fromCore; cbn [fst]; rewrite E; reflexivity.
    - intros [[n w | n v m] [v' | w']] _; cbn [decodePkg]; try reflexivity.
      + destruct (W.PackageSet.mem _ _) eqn:E; [exfalso | reflexivity].
        apply W.PackageSet.mem_spec, mem_carry_real in E.
        destruct E as [q [_ E]]; exact (origW_fromCore _ _ _ _ E).
      + rewrite recognisedInt_carry; reflexivity.
      + rewrite recognisedInt_carry; reflexivity.
  Qed.

  (* A core instance rooted at an embedded package that nothing else names
     is liftable: carry it, reading the root as original. *)
  Definition rdRoot (r0 : C.Package.t) (o : W.Package.t) (q : C.Package.t) :
      W.Package.t :=
    if pkgEqb q r0 then o else fromCore q.

  Lemma rdRoot_ok : forall g r I',
      let r0 := (Name.Granular (fst r) (g (snd r)), Version.Orig (snd r)) in
      (forall p k ws, C.DependencyRel.In (p, (k, ws)) (C.inst_deps I') ->
         k <> fst r0) ->
      (forall q, C.PackageSet.In q (C.inst_real I') -> fst q = fst r0 ->
         q = r0) ->
      CarryOK (rdRoot r0 (embedPkgW g r)) I'.
  Proof.
    intros g r I' r0 Hk Hq.
    assert (Hne : forall q, q <> r0 -> rdRoot r0 (embedPkgW g r) q =
                                      fromCore q).
    { intros q Ne; unfold rdRoot; destruct (pkgEqb q r0) eqn:E;
        [apply pkgEqb_true in E; contradiction | reflexivity]. }
    assert (Hr0 : rdRoot r0 (embedPkgW g r) r0 = embedPkgW g r)
      by (unfold rdRoot; rewrite pkgEqb_refl; reflexivity).
    constructor.
    - intro q; destruct (C.Package.eq_dec q r0) as [-> | Ne];
        [rewrite Hr0; reflexivity | rewrite (Hne q Ne); apply toCore_fromCore].
    - intros p k ws y Hd; apply Hne; intro E.
      apply (Hk p k ws Hd); rewrite <- E; reflexivity.
    - intros q1 q2 H1 H2 E.
      destruct (C.Package.eq_dec q1 r0) as [-> | N1].
      + rewrite (Hq q2 H2 (eq_sym E)); reflexivity.
      + destruct (C.Package.eq_dec q2 r0) as [-> | N2];
          [exfalso; exact (N1 (Hq q1 H1 E)) |].
        rewrite (Hne _ N1), (Hne _ N2); unfold fromCore; cbn [fst].
        rewrite E; reflexivity.
    - intros q Hq0.
      destruct (C.Package.eq_dec q r0) as [-> | Ne].
      + rewrite Hr0; unfold r0; cbn [decodePkg].
        replace (W.PackageSet.mem _ _) with true; [reflexivity |].
        symmetry; apply W.PackageSet.mem_spec, mem_carry_real.
        exists r0; split; [exact Hq0 | symmetry; exact Hr0].
      + rewrite (Hne _ Ne).
        destruct q as [[n w | n v m] [v' | w']]; cbn [decodePkg];
          try reflexivity; try (rewrite recognisedInt_carry; reflexivity).
        destruct (W.PackageSet.mem _ _) eqn:E; [exfalso | reflexivity].
        apply W.PackageSet.mem_spec, mem_carry_real in E.
        destruct E as [q0 [_ E]].
        destruct (C.Package.eq_dec q0 r0) as [-> | N0].
        * rewrite Hr0 in E; unfold embedPkgW, origW in E.
          injection E as -> -> ->; apply Ne; reflexivity.
        * rewrite (Hne _ N0) in E; exact (origW_fromCore _ _ _ _ E).
  Qed.

  Theorem liftable_root : forall g r I',
      C.inst_root I' =
        (Name.Granular (fst r) (g (snd r)), Version.Orig (snd r)) ->
      (forall p k ws, C.DependencyRel.In (p, (k, ws)) (C.inst_deps I') ->
         k <> Name.Granular (fst r) (g (snd r))) ->
      (forall q, C.PackageSet.In q (C.inst_real I') ->
         fst q = Name.Granular (fst r) (g (snd r)) ->
         q = (Name.Granular (fst r) (g (snd r)), Version.Orig (snd r))) ->
      Liftable (g, r) I'.
  Proof.
    intros g r I' Er Hk Hq.
    pose proof (rdRoot_ok g r I' Hk Hq) as Hc.
    exists (carryWith (rdRoot (Name.Granular (fst r) (g (snd r)),
                               Version.Orig (snd r)) (embedPkgW g r)) I').
    split; [reflexivity |]; split.
    - cbn [carryWith W.inst_root]; rewrite Er; unfold rdRoot.
      rewrite pkgEqb_refl; reflexivity.
    - split; [apply carryWith_sound | apply carryWith_complete]; exact Hc.
  Qed.

  (* The embedding reads an instance's resolutions exactly. *)
  Lemma mem_embedDeps : forall g D p nm vs,
      W.Source.DependencyRel.In (p, (nm, vs)) (SOd.map (embedDepW g) D) <->
      exists a m us, PD.Source.DependencyRel.In (a, (m, us)) D /\
        p = embedPkgW g a /\ nm = inl m /\ vs = embedVSW g us.
  Proof.
    intros g D p nm vs; rewrite SOd.mem_map; split.
    - intros [[a [m us]] [H E]]; unfold embedDepW in E; cbn [fst snd] in E.
      injection E as -> -> ->; exists a, m, us; auto.
    - intros (a & m & us & H & -> & -> & ->); exists (a, (m, us)); auto.
  Qed.

  Lemma mem_embedPeers : forall g T p nm vs,
      W.PeerDependencyRel.In (p, (nm, vs)) (SOt.map (embedPeerW g) T) <->
      exists a m us, PD.PeerDependencyRel.In (a, (m, us)) T /\
        p = embedPkgW g a /\ nm = inl m /\ vs = embedVSW g us.
  Proof.
    intros g T p nm vs; rewrite SOt.mem_map; split.
    - intros [[a [m us]] [H E]]; unfold embedPeerW in E; cbn [fst snd] in E.
      injection E as -> -> ->; exists a, m, us; auto.
    - intros (a & m & us & H & -> & -> & ->); exists (a, (m, us)); auto.
  Qed.

  Lemma mem_embedParW2 : forall g pi x y,
      W.ParentRel.In (x, y) (embedParW g pi) <->
      exists a b, PD.ParentRel.In (a, b) pi /\ x = embedPkgW g a /\
        y = embedPkgW g b.
  Proof.
    intros g pi x y; rewrite mem_embedParW; split.
    - intros [a [b [H E]]]; injection E as -> ->; exists a, b; auto.
    - intros (a & b & H & -> & ->); exists a, b; auto.
  Qed.

  Lemma embedPkgW_pair : forall g m u nm z,
      (nm, z) = embedPkgW g (m, u) -> nm = inl m /\ z = inl (u, g u).
  Proof. intros g m u nm z E; injection E as -> ->; auto. Qed.

  Theorem embed_resolution : forall K S0 pi0,
      PD.IsResolution K S0 pi0 <->
      W.IsResolution (embedW K) (embedSetW (PD.inst_gran K) S0)
        (embedParW (PD.inst_gran K) pi0).
  Proof.
    intros K S0 pi0; set (g := PD.inst_gran K); split.
    - intros [[Hsub Hroot Hpc Hpf Hvg Hps] Hpeer].
      cbn [PD.Concurrent.inst_real PD.Concurrent.inst_deps
           PD.Concurrent.inst_gran PD.Concurrent.inst_root] in *.
      constructor; [constructor |];
        cbn [W.Concurrent.inst_real W.Concurrent.inst_deps
             W.Concurrent.inst_gran W.Concurrent.inst_root
             embedW W.inst_real W.inst_deps W.inst_gran W.inst_root
             W.inst_peers]; fold g.
      + intros x Hx; apply mem_embedSetW in Hx; destruct Hx as [a [Ha ->]].
        exact (proj2 (embedPkgW_in g _ a) (Hsub _ Ha)).
      + exact (proj2 (embedPkgW_in g _ _) Hroot).
      + intros p Hp nm vs Hd; apply mem_embedSetW in Hp.
        destruct Hp as [a [Ha ->]].
        apply mem_embedDeps in Hd.
        destruct Hd as (a' & m & us & Hd & E & -> & ->).
        apply embedPkgW_injective in E; subst a'.
        destruct (Hpc a Ha m us Hd) as [u [Hu [HuS Hpi]]].
        exists (inl (u, g u)); split; [apply mem_embedVSW; exists u; auto |].
        split; [exact (proj2 (embedPkgW_in g S0 (m, u)) HuS) |].
        exact (proj2 (embedParW_in g pi0 (m, u) a) Hpi).
      + intros nm z z' p H1 H2; apply mem_embedParW2 in H1, H2.
        destruct H1 as ([m u] & b & H1 & E1 & ->).
        destruct H2 as ([m' u'] & b' & H2 & E2 & Eb).
        apply embedPkgW_injective in Eb; subst b'.
        apply embedPkgW_pair in E1, E2.
        destruct E1 as [-> ->], E2 as [E2 ->]; injection E2 as <-.
        rewrite (Hpf m u u' b H1 H2); reflexivity.
      + intros nm z z' H1 H2 Hne Eg; apply mem_embedSetW in H1, H2.
        destruct H1 as ([n v] & H1 & E1), H2 as ([n' v'] & H2 & E2).
        apply embedPkgW_pair in E1, E2.
        destruct E1 as [-> ->], E2 as [E2 ->]; injection E2 as <-.
        cbn [granW] in Eg; injection Eg as Eg.
        apply (Hvg n v v' H1 H2); [| exact Eg].
        intros ->; apply Hne; reflexivity.
      + intros q p H; apply mem_embedParW2 in H.
        destruct H as (a & b & H & -> & ->).
        destruct (Hps a b H) as [Ha Hb]; split;
          apply embedPkgW_in; assumption.
      + intros p Hp nm vs Hth q Hq us Hd z Hz Hpz.
        apply mem_embedSetW in Hp; destruct Hp as [a [Ha ->]].
        apply mem_embedPeers in Hth.
        destruct Hth as (a' & m & ws & Hth & E & -> & ->).
        apply embedPkgW_injective in E; subst a'.
        apply mem_embedParW2 in Hq; destruct Hq as (a' & b & Hq & E & ->).
        apply embedPkgW_injective in E; subst a'.
        apply mem_embedDeps in Hd.
        destruct Hd as (b' & m' & us0 & Hd & E & Em & ->).
        apply embedPkgW_injective in E; subst b'; injection Em as <-.
        apply mem_embedVSW in Hz; destruct Hz as [u [Hu ->]].
        apply mem_embedParW2 in Hpz.
        destruct Hpz as (c & b' & Hpz & Ec & Eb).
        apply embedPkgW_injective in Eb; subst b'.
        change (inl m, inl (u, g u)) with (embedPkgW g (m, u)) in Ec.
        apply embedPkgW_injective in Ec; subst c.
        apply mem_embedVSW; exists u; split; [| reflexivity].
        exact (Hpeer a Ha m ws Hth b Hq us0 Hd u Hu Hpz).
    - intros [[Hsub Hroot Hpc Hpf Hvg Hps] Hpeer].
      cbn [W.Concurrent.inst_real W.Concurrent.inst_deps
           W.Concurrent.inst_gran W.Concurrent.inst_root
           embedW W.inst_real W.inst_deps W.inst_gran W.inst_root
           W.inst_peers] in *; fold g in Hsub, Hroot, Hpc, Hpeer.
      constructor; [constructor |];
        cbn [PD.Concurrent.inst_real PD.Concurrent.inst_deps
             PD.Concurrent.inst_gran PD.Concurrent.inst_root]; fold g.
      + intros a Ha; apply (embedPkgW_in g).
        exact (Hsub _ (proj2 (embedPkgW_in g S0 a) Ha)).
      + apply (embedPkgW_in g); exact Hroot.
      + intros a Ha m us Hd.
        destruct (Hpc (embedPkgW g a) (proj2 (embedPkgW_in g S0 a) Ha)
                    (inl m) (embedVSW g us)) as [z [Hz [HzS Hpi]]];
          [apply mem_embedDeps; exists a, m, us; auto |].
        apply mem_embedVSW in Hz; destruct Hz as [u [Hu ->]].
        change (inl m, inl (u, g u)) with (embedPkgW g (m, u)) in HzS, Hpi.
        exists u; split; [exact Hu |].
        split; [exact (proj1 (embedPkgW_in g S0 _) HzS) |].
        exact (proj1 (embedParW_in g pi0 _ _) Hpi).
      + intros m u u' b H1 H2.
        pose proof (Hpf (inl m) (inl (u, g u)) (inl (u', g u'))
                      (embedPkgW g b)
                      (proj2 (embedParW_in g pi0 (m, u) b) H1)
                      (proj2 (embedParW_in g pi0 (m, u') b) H2)) as E.
        injection E as E; exact E.
      + intros n v v' H1 H2 Hne Eg.
        apply (Hvg (inl n) (inl (v, g v)) (inl (v', g v'))
                 (proj2 (embedPkgW_in g S0 (n, v)) H1)
                 (proj2 (embedPkgW_in g S0 (n, v')) H2)).
        * intro E; injection E as E; exact (Hne E).
        * cbn [granW]; rewrite Eg; reflexivity.
      + intros a b H.
        destruct (Hps _ _ (proj2 (embedParW_in g pi0 a b) H)) as [Ha Hb].
        split; apply (embedPkgW_in g S0); assumption.
      + intros a Ha m ws Hth b Hq us Hd u Hu Hpz.
        assert (Hw : W.VSet.In (inl (u, g u)) (embedVSW g ws)).
        { refine (Hpeer (embedPkgW g a) (proj2 (embedPkgW_in g S0 a) Ha)
                    (inl m) (embedVSW g ws) _ (embedPkgW g b)
                    (proj2 (embedParW_in g pi0 a b) Hq) (embedVSW g us) _
                    (inl (u, g u)) _
                    (proj2 (embedParW_in g pi0 (m, u) b) Hpz)).
          - apply mem_embedPeers; exists a, m, ws; auto.
          - apply mem_embedDeps; exists b, m, us; auto.
          - apply mem_embedVSW; exists u; auto. }
        apply mem_embedVSW in Hw; destruct Hw as [u' [Hu' E]].
        injection E as <- _; exact Hu'.
  Qed.

  (* Every resolution of an embedded instance is an embedded one. *)
  Definition unembed (g : V.t -> G.t) (p : W.Package.t) :
      option PD.Package.t :=
    match p with
    | (inl n, inl (v, w)) => if G.eq_dec w (g v) then Some (n, v) else None
    | _ => None
    end.

  Lemma unembed_embed : forall g a, unembed g (embedPkgW g a) = Some a.
  Proof.
    intros g [n v]; unfold embedPkgW, origW; cbn [fst snd unembed].
    destruct (G.eq_dec (g v) (g v)) as [_ | C]; [reflexivity | contradiction].
  Qed.

  Lemma unembed_some : forall g p a, unembed g p = Some a ->
      embedPkgW g a = p.
  Proof.
    intros g [[n | k] [[v w] | y]] a E; cbn [unembed] in E;
      try discriminate E.
    destruct (G.eq_dec w (g v)) as [-> | _]; [| discriminate E].
    injection E as <-; reflexivity.
  Qed.

  Module SOu := SetOps W.Package PD.Package W.PackageSet PD.PackageSet.
  Module SOur := SetOps W.ParentElt PD.ParentElt W.ParentRel PD.ParentRel.

  Lemma resolution_embedW_inv : forall K Sw pi,
      W.IsResolution (embedW K) Sw pi ->
      exists S0 pi0, Sw = embedSetW (PD.inst_gran K) S0 /\
        pi = embedParW (PD.inst_gran K) pi0.
  Proof.
    intros K Sw pi [[Hsub _ _ _ _ Hps] _].
    cbn [W.Concurrent.inst_real embedW W.inst_real] in Hsub.
    set (g := PD.inst_gran K) in *.
    assert (Hu : forall x, W.PackageSet.In x Sw ->
              exists a, x = embedPkgW g a).
    { intros x Hx; apply Hsub, SOp.mem_map in Hx.
      destruct Hx as [a [_ ->]]; exists a; reflexivity. }
    exists (SOu.filterMap (unembed g) Sw).
    exists (SOur.filterMap (fun c =>
        match unembed g (fst c), unembed g (snd c) with
        | Some a, Some b => Some (a, b)
        | _, _ => None
        end) pi).
    split.
    - apply W.PackageSet.ext; intro x; rewrite mem_embedSetW; split.
      + intro Hx; destruct (Hu x Hx) as [a ->]; exists a; split;
          [| reflexivity].
        apply SOu.mem_filterMap; exists (embedPkgW g a); split;
          [exact Hx | apply unembed_embed].
      + intros [a [Ha ->]]; apply SOu.mem_filterMap in Ha.
        destruct Ha as [x [Hx E]]; apply unembed_some in E.
        rewrite E; exact Hx.
    - apply W.ParentRel.ext; intros [x y]; rewrite mem_embedParW2; split.
      + intro H; destruct (Hps _ _ H) as [Hx Hy].
        destruct (Hu x Hx) as [a ->], (Hu y Hy) as [b ->].
        exists a, b; split; [| auto].
        apply SOur.mem_filterMap; exists (embedPkgW g a, embedPkgW g b).
        split; [exact H |]; cbn [fst snd]; rewrite !unembed_embed.
        reflexivity.
      + intros (a & b & H & -> & ->); apply SOur.mem_filterMap in H.
        destruct H as [[x y] [H E]]; cbn [fst snd] in E.
        destruct (unembed g x) as [a' |] eqn:Ex; [| discriminate E].
        destruct (unembed g y) as [b' |] eqn:Ey; [| discriminate E].
        injection E as -> ->.
        apply unembed_some in Ex, Ey; subst x y; exact H.
  Qed.

  Lemma reduce_nf : forall I0,
      reduce (Lifting.normalForm I0) = reduce I0.
  Proof.
    intro I0; destruct (Lifting.peer_reduce_lift_reduce I0) as [Er Ed].
    unfold reduce; rewrite Er, Ed; reflexivity.
  Qed.

  (* On the reduction's output, the embedded normal form is correct. *)
  Theorem embedW_correct : forall I0,
      Sound (embedW (PD.AsLift.normalForm I0)) (reduce I0) /\
      Complete (embedW (PD.AsLift.normalForm I0)) (reduce I0).
  Proof.
    intro I0; split.
    - intros Sw pi H.
      destruct (resolution_embedW_inv _ _ _ H) as [S0 [pi0 [-> ->]]].
      apply embed_resolution in H.
      change (PD.inst_gran (PD.AsLift.normalForm I0)) with (PD.inst_gran I0).
      rewrite encodeW_embedW.
      pose proof (peer_completeness _ _ _ H) as Hc.
      change (PD.AsLift.normalForm I0) with (Lifting.normalForm I0) in Hc.
      rewrite reduce_nf in Hc; exact Hc.
    - intros S' HS'.
      assert (Hsub : C.PackageSet.Subset S' (C.inst_real (reduce I0)))
        by (destruct HS' as [H _ _ _]; exact H).
      destruct (decodeW_embedW I0 S' Hsub) as [E1 E2]; rewrite E1, E2.
      change (PD.inst_gran I0)
        with (PD.inst_gran (PD.AsLift.normalForm I0)).
      apply embed_resolution.
      apply (Lifting.peer_lift_resolutions I0).
      + intros m u n v H; apply mem_parents in H.
        destruct H as (vs & Hd & Hu & _); exists vs; auto.
      + exact (peer_soundness I0 S' HS').
  Qed.

  Theorem lift_round_trip : forall I0,
      lift (PD.AsLift.liftInput I0) (reduce I0) =
      embedW (PD.AsLift.normalForm I0).
  Proof.
    intro I0; unfold lift, PD.AsLift.liftInput; cbn [fst snd].
    rewrite Lifting.peer_lift_round_trip, reduce_nf, instEqb_refl.
    reflexivity.
  Qed.

  Theorem lift_correct_all : forall x I',
      Sound (lift x I') I' /\ Complete (lift x I') I'.
  Proof.
    intros [g r] I'; unfold lift; cbn [fst snd].
    remember (Lifting.lift g r I') as J eqn:EJ.
    destruct (instEqb (reduce J) I') eqn:E.
    - apply instEqb_true in E.
      assert (HJ : J = Lifting.normalForm J).
      { pose proof (Lifting.peer_lift_round_trip J) as H.
        assert (Hg : PD.inst_gran J = g) by (rewrite EJ; reflexivity).
        assert (Hr : PD.inst_root J = r) by (rewrite EJ; reflexivity).
        rewrite Hg, Hr, E, <- EJ in H; exact H. }
      pose proof (embedW_correct J) as H.
      change (PD.AsLift.normalForm J) with (Lifting.normalForm J) in H.
      rewrite <- HJ, E in H; exact H.
    - split; [apply carryWith_sound | apply carryWith_complete];
        apply carryAll_ok.
  Qed.

  Module AsCarryingLift <: S.IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip I0 (_ : PD.AsLift.RoundTripHyp I0) :
        lift (PD.AsLift.liftInput I0) (PD.AsReduction.reduce I0) =
        embedW (PD.AsLift.normalForm I0) := lift_round_trip I0.
    Definition StructuralHyp := StructuralHyp.
    Lemma structural_hyp_reduce : forall I0,
        PD.AsReduction.SoundnessHyp I0 -> PD.AsReduction.CompletenessHyp I0 ->
        PD.AsLift.RoundTripHyp I0 ->
        StructuralHyp (PD.AsLift.liftInput I0) (PD.AsReduction.reduce I0).
    Proof. intros; exact Logic.I. Qed.
    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ _; exact (lift_correct_all x I'). Qed.
  End AsCarryingLift.
End StructuralCarryPeerDependency.

Module NatSC := StructuralCarryPeerDependency Nat_as_OT Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on the first design's pair. *)
Module Examples.
  Module SC := NatSC.
  Module S := NatSC.S.
  Module PD := S.PD.
  Module R := NatSC.S.PD.Reduction.
  Module C := R.Reduced.
  Module W := S.W.

  Definition g (v : nat) : nat := v.
  Definition gr (n v : nat) : C.Package.t :=
    (R.Name.Granular n (g v), R.Version.Orig v).
  Definition it (n v m u : nat) : C.Package.t :=
    (R.Name.Intermediate n v m, R.Version.Orig u).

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

  (* Peer Dependency's conditions in the wider names, likewise. *)
  Definition wpEq (p q : W.Package.t) : bool :=
    match W.Package.compare p q with Eq => true | _ => false end.
  Definition wnEq (a b : S.NW.t) : bool :=
    match S.NW.compare a b with Eq => true | _ => false end.
  Definition wvEq (a b : S.VW.t) : bool :=
    match S.VW.compare a b with Eq => true | _ => false end.
  Definition wgEq (a b : S.GW.t) : bool :=
    match S.GW.compare a b with Eq => true | _ => false end.
  Definition inW (p : W.Package.t) (l : list W.Package.t) : bool :=
    existsb (wpEq p) l.
  Definition inPiW (e : W.Package.t * W.Package.t)
      (l : list (W.Package.t * W.Package.t)) : bool :=
    existsb (fun f => wpEq (fst e) (fst f) && wpEq (snd e) (snd f)) l.

  Definition wOK (J : W.Inst) (Sl : list W.Package.t)
      (pil : list (W.Package.t * W.Package.t)) : bool :=
    let gJ := W.inst_gran J in
    let Dl := W.Source.DependencyRel.elements (W.inst_deps J) in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    inW (W.inst_root J) Sl &&
    forallb (fun '((p, (n, vs))) =>
        negb (inW p Sl) ||
        existsb (fun q => wnEq n (fst q) && W.VSet.mem (snd q) vs &&
                          inPiW (q, p) pil) Sl) Dl &&
    forallb (fun '((q, p)) => forallb (fun '((q', p')) =>
        negb (wnEq (fst q) (fst q') && wpEq p p') ||
        wvEq (snd q) (snd q')) pil) pil &&
    forallb (fun p => forallb (fun q =>
        negb (wnEq (fst p) (fst q)) || wvEq (snd p) (snd q) ||
        negb (wgEq (gJ (snd p)) (gJ (snd q)))) Sl) Sl &&
    forallb (fun '((q, p)) => inW q Sl && inW p Sl) pil &&
    forallb (fun '((p, (n, vs))) =>
        negb (inW p Sl) ||
        forallb (fun '((p', q)) =>
          negb (wpEq p' p) ||
          forallb (fun '((q', (n', us))) =>
             negb (wpEq q' q && wnEq n' n) ||
             forallb (fun '((mv, q'')) =>
                negb (wnEq (fst mv) n && wpEq q'' q &&
                      W.VSet.mem (snd mv) us) ||
                W.VSet.mem (snd mv) vs) pil) Dl) pil)
      (W.PeerDependencyRel.elements (W.inst_peers J)).

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.Source.DependencyRel.equal (W.inst_deps I) (W.inst_deps J) &&
    W.PeerDependencyRel.equal (W.inst_peers I) (W.inst_peers J) &&
    wpEq (W.inst_root I) (W.inst_root J).

  Definition vs (l : list nat) := PD.VSet.ofList l.
  Definition cvs (l : list nat) :=
    C.VSet.ofList (map R.Version.Orig l).

  Definition mkPD Rl Dl Pl r : PD.Inst :=
    PD.MkInst (PD.PackageSet.ofList Rl) (PD.Source.DependencyRel.ofList Dl)
      (PD.PeerDependencyRel.ofList Pl) g r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition lift r I' := SC.lift (g, r) I'.

  (* A core resolution and the lift's, through decode; and back, through
     encode. *)
  Definition decOK (J : W.Inst) (Sl : list C.Package.t) : bool :=
    wOK J (W.PackageSet.elements (S.decodeSetW J (C.PackageSet.ofList Sl)))
      (W.ParentRel.elements (S.decodeParW J (C.PackageSet.ofList Sl))).
  Definition encOK (I' : C.Inst) (J : W.Inst) (Sl : list W.Package.t)
      (pil : list (W.Package.t * W.Package.t)) : bool :=
    coreOK I' (C.PackageSet.elements
      (S.encodeW J (W.PackageSet.ofList Sl) (W.ParentRel.ofList pil))).

  (* (a) The reduction of a small instance: (1,1) needs 2 at {1,2} and 3 at
     {1,2}, and (2,1) peers on 3 at {1}.  The lift is the instance, read in
     the wider names.  Its resolution with (2,1) and (3,1) and the core's
     with their intermediates correspond; with (3,2) in place of (3,1),
     neither side has one. *)
  Definition pdA := mkPD [(1, 1); (2, 1); (2, 2); (3, 1); (3, 2)]
    [((1, 1), (2, vs [1; 2])); ((1, 1), (3, vs [1; 2]))]
    [((2, 1), (3, vs [1]))] (1, 1).
  Definition coreA := R.reduce pdA.
  Definition e := S.embedPkgW g.
  Example a_lift : sameW (lift (1, 1) coreA) (S.embedW pdA) = true.
  Proof. reflexivity. Qed.
  Example a_core :
    coreOK coreA [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1] = true.
  Proof. reflexivity. Qed.
  Example a_dec : decOK (lift (1, 1) coreA)
    [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1] = true.
  Proof. reflexivity. Qed.
  Example a_w : wOK (lift (1, 1) coreA) [e (1, 1); e (2, 1); e (3, 1)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example a_enc : encOK coreA (lift (1, 1) coreA)
    [e (1, 1); e (2, 1); e (3, 1)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example a_core_peer :
    coreOK coreA [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 2; gr 3 2] = false.
  Proof. reflexivity. Qed.
  Example a_w_peer : wOK (lift (1, 1) coreA) [e (1, 1); e (2, 1); e (3, 2)]
    [(e (2, 1), e (1, 1)); (e (3, 2), e (1, 1))] = false.
  Proof. reflexivity. Qed.

  (* (b) No intermediate, no edge: the reduction of the instance with the
     two packages and no dependency, so it is recognised. *)
  Definition coreB := mkCore [gr 1 1; gr 2 1] [] (gr 1 1).
  Example b_lift : sameW (lift (1, 1) coreB)
    (S.embedW (mkPD [(1, 1); (2, 1)] [] [] (1, 1))) = true.
  Proof. reflexivity. Qed.
  Example b_dec : decOK (lift (1, 1) coreB) [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.

  (* (K) No intermediate, and an edge the reduction never makes: (1,1)
     needs 2 at 1 directly.  The first statements could not carry it.  Now
     the lift carries it: the edge is a dependency on the core name, whose
     parent decode reads off the chosen package.  Both sides have
     {(1,1), (2,1)}, and neither has the root alone. *)
  Definition coreK :=
    mkCore [gr 1 1; gr 2 1] [(gr 1 1, (R.Name.Granular 2 1, cvs [1]))]
      (gr 1 1).
  Example K_lift : sameW (lift (1, 1) coreK) (SC.carryAll coreK) = true.
  Proof. reflexivity. Qed.
  Example K_core : coreOK coreK [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.
  Example K_core_root : coreOK coreK [gr 1 1] = false.
  Proof. reflexivity. Qed.
  Example K_dec : decOK (lift (1, 1) coreK) [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.
  Example K_w_root :
    wOK (lift (1, 1) coreK) [S.fromCore (gr 1 1)] [] = false.
  Proof. reflexivity. Qed.

  (* (K2) One package needs two granularity classes of one name: 2 at 1
     and 2 at 2 (the granularity is the identity).  Carried, they are two
     names in W, each with its own child. *)
  Definition coreK2 :=
    mkCore [gr 1 1; gr 2 1; gr 2 2]
      [(gr 1 1, (R.Name.Granular 2 1, cvs [1]));
       (gr 1 1, (R.Name.Granular 2 2, cvs [2]))] (gr 1 1).
  Example K2_core : coreOK coreK2 [gr 1 1; gr 2 1; gr 2 2] = true.
  Proof. reflexivity. Qed.
  Example K2_dec : decOK (lift (1, 1) coreK2) [gr 1 1; gr 2 1; gr 2 2] =
    true.
  Proof. reflexivity. Qed.
  Example K2_core_one : coreOK coreK2 [gr 1 1; gr 2 1] = false.
  Proof. reflexivity. Qed.

  (* (c) An intermediate the reduction never makes: (1,1) needs 2 at
     {1,2}, and the intermediate for 2 at 2 needs (9,9), which is not
     real.  Carried; both sides take 2 at 1 only. *)
  Definition coreC :=
    mkCore [gr 1 1; it 1 1 2 1; it 1 1 2 2; gr 2 1; gr 2 2]
      [(gr 1 1, (R.Name.Intermediate 1 1 2, cvs [1; 2]));
       (it 1 1 2 1, (R.Name.Granular 2 1, cvs [1]));
       (it 1 1 2 2, (R.Name.Granular 9 9, cvs [9]))] (gr 1 1).
  Example c_lift : sameW (lift (1, 1) coreC) (SC.carryAll coreC) = true.
  Proof. reflexivity. Qed.
  Example c_dec : decOK (lift (1, 1) coreC) [gr 1 1; it 1 1 2 1; gr 2 1] =
    true.
  Proof. reflexivity. Qed.
  Example c_core_2 : coreOK coreC [gr 1 1; it 1 1 2 2; gr 2 2] = false.
  Proof. reflexivity. Qed.
  Example c_w_2 : wOK (lift (1, 1) coreC)
    [S.fromCore (gr 1 1); S.fromCore (it 1 1 2 2); S.fromCore (gr 2 2)]
    [(S.fromCore (it 1 1 2 2), S.fromCore (gr 1 1));
     (S.fromCore (gr 2 2), S.fromCore (it 1 1 2 2))] = false.
  Proof. reflexivity. Qed.

  (* (pA), (pB) The first design's pair: a peer edge that one parent has
     and another lacks, the other parent dead.  Carried, so which parent
     is dead is never decided: pA's resolution is a resolution of its lift
     and pB's of its lift. *)
  Definition pReal := [gr 1 1; it 1 1 2 1; it 1 1 2 2; gr 2 1; gr 2 2;
    it 2 1 5 1; it 2 1 6 1; it 2 1 6 2; it 2 2 5 1; it 2 2 6 1; it 2 2 6 2;
    gr 5 1; gr 6 1; gr 6 2].
  Definition pEdges (dead : nat) :=
    [(gr 1 1, (R.Name.Intermediate 1 1 2, cvs [1; 2]));
     (it 1 1 2 1, (R.Name.Granular 2 1, cvs [1]));
     (it 1 1 2 2, (R.Name.Granular 2 2, cvs [2]));
     (gr 2 1, (R.Name.Intermediate 2 1 5, cvs [1]));
     (gr 2 1, (R.Name.Intermediate 2 1 6, cvs [1; 2]));
     (gr 2 2, (R.Name.Intermediate 2 2 5, cvs [1]));
     (gr 2 2, (R.Name.Intermediate 2 2 6, cvs [1; 2]));
     (it 2 1 5 1, (R.Name.Granular 5 1, cvs [1]));
     (it 2 1 6 1, (R.Name.Granular 6 1, cvs [1]));
     (it 2 1 6 2, (R.Name.Granular 6 2, cvs [2]));
     (it 2 2 5 1, (R.Name.Granular 5 1, cvs [1]));
     (it 2 2 6 1, (R.Name.Granular 6 1, cvs [1]));
     (it 2 2 6 2, (R.Name.Granular 6 2, cvs [2]));
     (it 2 1 5 1, (R.Name.Intermediate 2 1 6, cvs [1]));
     (gr 2 dead, (R.Name.Intermediate 2 dead 7, cvs [1]))].
  Definition pA := mkCore pReal (pEdges 2) (gr 1 1).
  Definition pB := mkCore pReal (pEdges 1) (gr 1 1).
  Definition resA :=
    [gr 1 1; it 1 1 2 1; gr 2 1; it 2 1 5 1; gr 5 1; it 2 1 6 1; gr 6 1].
  Definition resB :=
    [gr 1 1; it 1 1 2 2; gr 2 2; it 2 2 5 1; gr 5 1; it 2 2 6 2; gr 6 2].
  Example pA_lift : sameW (lift (1, 1) pA) (SC.carryAll pA) = true.
  Proof. reflexivity. Qed.
  Example pB_lift : sameW (lift (1, 1) pB) (SC.carryAll pB) = true.
  Proof. reflexivity. Qed.
  Example pA_core : coreOK pA resA = true.
  Proof. reflexivity. Qed.
  Example pA_dec : decOK (lift (1, 1) pA) resA = true.
  Proof. reflexivity. Qed.
  Example pB_core : coreOK pB resB = true.
  Proof. reflexivity. Qed.
  Example pB_dec : decOK (lift (1, 1) pB) resB = true.
  Proof. reflexivity. Qed.
  Example pA_core_B : coreOK pA resB = false.
  Proof. reflexivity. Qed.
  Example pA_w_B : wOK (lift (1, 1) pA)
    (W.PackageSet.elements (S.decodeSetW (lift (1, 1) pA)
       (C.PackageSet.ofList resB)))
    (W.ParentRel.elements (S.decodeParW (lift (1, 1) pA)
       (C.PackageSet.ofList resB))) = false.
  Proof. reflexivity. Qed.
  (* Liftable: K, K2, pA and pB are rooted at an embedded package nothing
     else names, so carrying with the root read as original is sound and
     complete for each. *)
  Ltac rooted :=
    apply SC.liftable_root; [reflexivity | |];
    [ intros p k ws H; apply C.DependencyRel.mem_ofList in H;
      repeat destruct H as [H | H]; try contradiction;
      injection H; intros; subst; discriminate
    | intros q H E; apply C.PackageSet.mem_ofList in H;
      repeat destruct H as [H | H]; try contradiction; subst;
      cbn in E; try discriminate E; reflexivity ].

  Theorem K_liftable : S.Liftable (g, (1, 1)) coreK.
  Proof. rooted. Qed.
  Theorem K2_liftable : S.Liftable (g, (1, 1)) coreK2.
  Proof. rooted. Qed.
  Theorem pA_liftable : S.Liftable (g, (1, 1)) pA.
  Proof. rooted. Qed.
  Theorem pB_liftable : S.Liftable (g, (1, 1)) pB.
  Proof. rooted. Qed.
End Examples.
