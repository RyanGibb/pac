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

  (* The piecewise recogniser.  It starts from every name and every
     dependency and drops, round by round, whatever breaks the reduction's
     shape given what is still recognised; what is dropped is carried. *)
  Module GEqb := UOTEqb G.
  Module NS := FSetUOT N.
  Module TS := FSetUOT PD.Concurrent.Reduction.IntermediateName.
  Module SOcp := SetOps C.DependencyElt W.PeerDependencyElt C.DependencyRel
    W.PeerDependencyRel.
  Module SOpn := SetOps C.Package N C.PackageSet NS.
  Module SOdn := SetOps C.DependencyElt N C.DependencyRel NS.
  Module SOdt := SetOps C.DependencyElt PD.Concurrent.Reduction.IntermediateName
    C.DependencyRel TS.

  Definition nameEqb (a b : Name.t) : bool :=
    match Name.compare a b with Eq => true | _ => false end.

  Lemma nameEqb_iff : forall a b, nameEqb a b = true <-> a = b.
  Proof.
    intros a b; unfold nameEqb; rewrite <- Name.compare_eq_iff.
    destruct (Name.compare a b); split; congruence.
  Qed.

  Lemma pkgEqb_iff : forall p q, pkgEqb p q = true <-> p = q.
  Proof.
    intros p q; split; [apply pkgEqb_true | intros ->; apply pkgEqb_refl].
  Qed.

  Definition grP (g : V.t -> G.t) (a : N.t) (b : V.t) : C.Package.t :=
    (Name.Granular a (g b), Version.Orig b).
  Definition itmP (a : N.t) (b : V.t) (m : N.t) (u : V.t) : C.Package.t :=
    (Name.Intermediate a b m, Version.Orig u).
  Definition single (u : V.t) : C.VSet.t := C.VSet.singleton (Version.Orig u).

  Section Piece.
  Variables (g : V.t -> G.t) (I' : C.Inst) (Xn : NS.t) (Xd : TS.t).

  Definition hasS1b (a : N.t) (b : V.t) (m : N.t) : bool :=
    C.DependencyRel.exists_ (fun '(p, (k, _)) =>
        pkgEqb p (grP g a b) && nameEqb k (Name.Intermediate a b m))
      (C.inst_deps I').
  Definition recDb (a : N.t) (b : V.t) (m : N.t) : bool :=
    hasS1b a b m && negb (TS.mem (a, (b, m)) Xd).
  Definition recNb (n : N.t) : bool := negb (NS.mem n Xn).
  Definition recNamedb (q : C.Package.t) : bool :=
    match q with (Name.Intermediate a b m, _) => recDb a b m | _ => false end.

  Definition rdP (q : C.Package.t) : W.Package.t :=
    match q with
    | (Name.Granular n w, Version.Orig v) =>
        if recNb n then origW n v w else fromCore q
    | _ => fromCore q
    end.

  Definition isRecS1b (e : C.DependencyElt.t) : bool :=
    match e with
    | ((Name.Granular a w, Version.Orig b), (Name.Intermediate a' b' m, _)) =>
        GEqb.eqb w (g b) && NEqb.eqb a' a && VEqb.eqb b' b && recDb a b m
    | _ => false
    end.
  Definition carriedb (e : C.DependencyElt.t) : bool :=
    negb (recNamedb (fst e)) && negb (isRecS1b e).

  Definition recVS (ws : C.VSet.t) : W.VSet.t :=
    SOvw.filterMap (fun y => match y with
        | Version.Orig u => Some (inl (u, g u))
        | Version.Gran _ => None
        end) ws.

  Definition recDep (e : C.DependencyElt.t) :
      option W.Source.DependencyElt.t :=
    match e with
    | ((Name.Granular a _, Version.Orig b), (Name.Intermediate _ _ m, ws)) =>
        if isRecS1b e then Some (origW a b (g b), (inl m, recVS ws)) else None
    | _ => None
    end.
  Definition carDep (e : C.DependencyElt.t) :
      option W.Source.DependencyElt.t :=
    if carriedb e then Some (carryDep rdP e) else None.

  Definition recPeer (e : C.DependencyElt.t) : option W.PeerDependencyElt.t :=
    match e with
    | ((Name.Intermediate a b o, Version.Orig u),
       (Name.Intermediate a' b' m, ws)) =>
        if NEqb.eqb a' a && VEqb.eqb b' b &&
           C.PackageSet.mem (itmP a b o u) (C.inst_real I') &&
           recDb a b o && recDb a b m
        then Some (origW o u (g u), (inl m, recVS ws)) else None
    | _ => None
    end.

  Definition mixed : W.Inst :=
    W.MkInst
      (SOcw.filterMap (fun q => if recNamedb q then None else Some (rdP q))
         (C.inst_real I'))
      (W.Source.DependencyRel.union (SOcd.filterMap carDep (C.inst_deps I'))
         (SOcd.filterMap recDep (C.inst_deps I')))
      (SOcp.filterMap recPeer (C.inst_deps I'))
      granW (rdP (C.inst_root I')).

  (* The reduction's shape, given what is recognised. *)
  Definition okN1 (n : N.t) : bool :=
    C.PackageSet.for_all (fun q => match q with
        | (Name.Granular n' w, y) =>
            negb (NEqb.eqb n' n) ||
            match y with
            | Version.Orig v => GEqb.eqb w (g v)
            | Version.Gran _ => false
            end
        | _ => true
        end) (C.inst_real I').
  Definition isS2b (p : C.Package.t) (n : N.t) (w : G.t) (ws : C.VSet.t) :
      bool :=
    match p with
    | (Name.Intermediate a b m, Version.Orig u) =>
        NEqb.eqb m n && recDb a b m && GEqb.eqb w (g u) &&
        C.VSet.equal ws (single u)
    | _ => false
    end.
  Definition okN2 (n : N.t) : bool :=
    C.DependencyRel.for_all (fun '(p, (k, ws)) => match k with
        | Name.Granular n' w => negb (NEqb.eqb n' n) || isS2b p n' w ws
        | _ => true
        end) (C.inst_deps I').
  Definition okN (n : N.t) : bool := okN1 n && okN2 n.

  Definition intEdgeOKb (a : N.t) (b : V.t) (m : N.t) (u : V.t)
      (k : Name.t) (ws : C.VSet.t) : bool :=
    match k with
    | Name.Granular m' w =>
        NEqb.eqb m' m && GEqb.eqb w (g u) && C.VSet.equal ws (single u)
    | Name.Intermediate a' b' m' =>
        NEqb.eqb a' a && VEqb.eqb b' b && recDb a b m'
    end.
  Definition okD2 (a : N.t) (b : V.t) (m : N.t) : bool :=
    C.PackageSet.for_all (fun q => match q with
        | (Name.Intermediate a' b' m', y) =>
            negb (NEqb.eqb a' a && VEqb.eqb b' b && NEqb.eqb m' m) ||
            match y with
            | Version.Orig u => C.DependencyRel.for_all (fun '(p, (k, ws)) =>
                  negb (pkgEqb p (itmP a b m u)) || intEdgeOKb a b m u k ws)
                (C.inst_deps I')
            | Version.Gran _ => false
            end
        | _ => true
        end) (C.inst_real I').
  Definition hasS2b (a : N.t) (b : V.t) (m : N.t) (u : V.t) : bool :=
    C.DependencyRel.exists_ (fun '(p, (k, ws)) =>
        pkgEqb p (itmP a b m u) && nameEqb k (Name.Granular m (g u)) &&
        C.VSet.equal ws (single u)) (C.inst_deps I').
  Definition okD2' (a : N.t) (b : V.t) (m : N.t) : bool :=
    C.DependencyRel.for_all (fun '(p, (k, ws)) =>
        negb (pkgEqb p (grP g a b) && nameEqb k (Name.Intermediate a b m)) ||
        C.VSet.for_all (fun x => match x with
            | Version.Orig u =>
                C.PackageSet.mem (itmP a b m u) (C.inst_real I') &&
                hasS2b a b m u
            | Version.Gran _ => false
            end) ws) (C.inst_deps I').
  Definition okD3 (a : N.t) (b : V.t) (m : N.t) : bool :=
    C.DependencyRel.for_all (fun '(p, (k, _)) =>
        negb (nameEqb k (Name.Intermediate a b m)) || pkgEqb p (grP g a b) ||
        match p with
        | (Name.Intermediate a' b' o, Version.Orig _) =>
            NEqb.eqb a' a && VEqb.eqb b' b && recDb a b o
        | _ => false
        end) (C.inst_deps I').
  Definition okD7 (a : N.t) (b : V.t) (m : N.t) : bool :=
    match C.inst_root I' with
    | (Name.Intermediate a' b' m', _) =>
        negb (NEqb.eqb a' a && VEqb.eqb b' b && NEqb.eqb m' m)
    | _ => true
    end.
  (* A peer edge of (a, b)'s intermediate for o at u is had by every
     recognised parent that may take o at u. *)
  Definition okD6 (a : N.t) (b : V.t) (o : N.t) : bool :=
    C.DependencyRel.for_all (fun '(p, (k, ws)) =>
        match p, k with
        | (Name.Intermediate a0 b0 o0, Version.Orig u),
          Name.Intermediate a1 b1 m =>
            negb (NEqb.eqb a0 a && VEqb.eqb b0 b && NEqb.eqb o0 o &&
                  NEqb.eqb a1 a && VEqb.eqb b1 b &&
                  C.PackageSet.mem (itmP a b o u) (C.inst_real I') &&
                  recDb a b m) ||
            C.DependencyRel.for_all (fun '(p2, (k2, ws1)) =>
                match p2, k2 with
                | (Name.Granular a2 w2, Version.Orig b2),
                  Name.Intermediate a3 b3 o3 =>
                    negb (GEqb.eqb w2 (g b2) && NEqb.eqb a3 a2 &&
                          VEqb.eqb b3 b2 && NEqb.eqb o3 o &&
                          C.VSet.mem (Version.Orig u) ws1 &&
                          recDb a2 b2 o && recDb a2 b2 m) ||
                    C.DependencyRel.exists_ (fun '(p3, (k3, ws3)) =>
                        pkgEqb p3 (itmP a2 b2 o u) &&
                        nameEqb k3 (Name.Intermediate a2 b2 m) &&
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
           | (Name.Granular n _, _) => Some n | _ => None end)
         (C.inst_real I'))
      (SOdn.filterMap (fun e => match e with
           | (_, (Name.Granular n _, _)) => Some n | _ => None end)
         (C.inst_deps I')).
  Definition candD : TS.t :=
    SOdt.filterMap (fun e => match e with
        | ((Name.Granular a w, Version.Orig b),
           (Name.Intermediate a' b' m, _)) =>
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
      exists ws, C.DependencyRel.In (grP g a b, (Name.Intermediate a b m, ws))
                   (C.inst_deps I').
  Proof.
    intros a b m; unfold hasS1b; rewrite C.DependencyRel.exists_spec'; split.
    - intros [[p [k ws]] [H Hb]]; cbn beta iota in Hb.
      rewrite andb_true_iff, pkgEqb_iff, nameEqb_iff in Hb.
      destruct Hb as [-> ->]; exists ws; exact H.
    - intros [ws H]; exists (grP g a b, (Name.Intermediate a b m, ws)).
      split; [exact H |]; cbn beta iota.
      rewrite andb_true_iff, pkgEqb_iff, nameEqb_iff; auto.
  Qed.

  Lemma RecD_S1 : forall a b m, RecD a b m ->
      exists ws, C.DependencyRel.In (grP g a b, (Name.Intermediate a b m, ws))
                   (C.inst_deps I').
  Proof.
    intros a b m H; unfold RecD, recDb in H; apply andb_true_iff in H.
    apply hasS1b_iff; exact (proj1 H).
  Qed.

  Lemma toCore_rdP : forall q, toCore (rdP q) = Some q.
  Proof.
    intros [[n w | a b m] [v | z]]; cbn [rdP]; try reflexivity.
    destruct (recNb n); reflexivity.
  Qed.

  Lemma rdP_inj : forall q q', rdP q = rdP q' -> q = q'.
  Proof. exact (rd_injective rdP toCore_rdP). Qed.

  Lemma rdP_gr : forall n w v, RecN n ->
      rdP (Name.Granular n w, Version.Orig v) = origW n v w.
  Proof. intros n w v H; cbn [rdP]; unfold RecN in H; rewrite H; reflexivity.
  Qed.

  Lemma rdP_other : forall q,
      (forall n w v, q = (Name.Granular n w, Version.Orig v) -> ~ RecN n) ->
      rdP q = fromCore q.
  Proof.
    intros [[n w | a b m] [v | z]] H; cbn [rdP]; try reflexivity.
    destruct (recNb n) eqn:E; [exfalso; exact (H n w v eq_refl E) |].
    reflexivity.
  Qed.

  Lemma recNamedb_true : forall q, recNamedb q = true ->
      exists a b m y, q = (Name.Intermediate a b m, y) /\ RecD a b m.
  Proof.
    intros [[n w | a b m] y] H; cbn [recNamedb] in H; [discriminate H |].
    exists a, b, m, y; auto.
  Qed.

  Lemma mem_recVS : forall ws x, W.VSet.In x (recVS ws) <->
      exists u, C.VSet.In (Version.Orig u) ws /\ x = inl (u, g u).
  Proof.
    intros ws x; unfold recVS; rewrite SOvw.mem_filterMap; split.
    - intros [[u | z] [H E]]; [| discriminate E].
      injection E as <-; exists u; auto.
    - intros [u [H ->]]; exists (Version.Orig u); auto.
  Qed.

  Lemma unmarked_recVS : forall ws, unmarked (recVS ws) = true.
  Proof.
    intro ws; apply W.VSet.for_all_spec'; intros y Hy.
    apply mem_recVS in Hy; destruct Hy as [u [_ ->]]; reflexivity.
  Qed.

  Lemma isRecS1b_true : forall e, isRecS1b e = true ->
      exists a b m ws, e = (grP g a b, (Name.Intermediate a b m, ws)) /\
        RecD a b m.
  Proof.
    intros [[[a w | x1 x2 x3] [b | z1]] [[y1 y2 | a' b' m] ws]] H;
      cbn [isRecS1b] in H; try discriminate H.
    rewrite !andb_true_iff, GEqb.eqb_true_iff, NEqb.eqb_true_iff,
      VEqb.eqb_true_iff in H.
    destruct H as [[[-> ->] ->] H]; exists a, b, m, ws; split;
      [reflexivity | exact H].
  Qed.

  Lemma isRecS1b_grP : forall a b m ws, RecD a b m ->
      isRecS1b (grP g a b, (Name.Intermediate a b m, ws)) = true.
  Proof.
    intros a b m ws H; unfold isRecS1b, grP.
    rewrite GEqb.eqb_refl, NEqb.eqb_refl, VEqb.eqb_refl; exact H.
  Qed.

  Lemma mem_mixed_real : forall x,
      W.PackageSet.In x (W.inst_real mixed) <->
      exists q, C.PackageSet.In q (C.inst_real I') /\ recNamedb q = false /\
        x = rdP q.
  Proof.
    intro x; cbn [mixed W.inst_real]; rewrite SOcw.mem_filterMap; split.
    - intros [q [Hq Hf]]; destruct (recNamedb q) eqn:E; [discriminate Hf |].
      injection Hf as <-; exists q; auto.
    - intros [q [Hq [E ->]]]; exists q; rewrite E; auto.
  Qed.

  Lemma mem_mixed_deps : forall p nm vs,
      W.Source.DependencyRel.In (p, (nm, vs)) (W.inst_deps mixed) <->
      (exists q k ws, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
         carriedb (q, (k, ws)) = true /\ p = rdP q /\ nm = inr k /\
         vs = carryVS ws) \/
      (exists a b m ws, C.DependencyRel.In
         (grP g a b, (Name.Intermediate a b m, ws)) (C.inst_deps I') /\
         RecD a b m /\ p = origW a b (g b) /\ nm = inl m /\ vs = recVS ws).
  Proof.
    intros p nm vs; cbn [mixed W.inst_deps].
    rewrite W.Source.DependencyRel.union_spec, !SOcd.mem_filterMap.
    split.
    - intros [[[q [k ws]] [H E]] | [e [H E]]].
      + left; unfold carDep, carryDep in E; cbn [fst snd] in E.
        destruct (carriedb (q, (k, ws))) eqn:Ec; [| discriminate E].
        injection E; clear E; intros; subst; exists q, k, ws; auto.
      + right.
        assert (Hr : isRecS1b e = true).
        { destruct e as [[[a w | x1 x2 x3] [b | z1]] [[y1 y2 | a' b' m] ws]];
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
      + right; exists (grP g a b, (Name.Intermediate a b m, ws)).
        split; [exact H |]; cbn [recDep grP].
        match goal with
        | |- context [isRecS1b ?x] =>
            replace (isRecS1b x) with true
              by (symmetry; exact (isRecS1b_grP a b m ws Hr))
        end.
        reflexivity.
  Qed.

  Lemma mem_mixed_peers : forall p nm vs,
      W.PeerDependencyRel.In (p, (nm, vs)) (W.inst_peers mixed) <->
      exists a b o u m ws, C.DependencyRel.In
        (itmP a b o u, (Name.Intermediate a b m, ws)) (C.inst_deps I') /\
        C.PackageSet.In (itmP a b o u) (C.inst_real I') /\
        RecD a b o /\ RecD a b m /\ p = origW o u (g u) /\ nm = inl m /\
        vs = recVS ws.
  Proof.
    intros p nm vs; cbn [mixed W.inst_peers]; rewrite SOcp.mem_filterMap.
    split.
    - intros [e [H E]].
      destruct e as [[[x1 x2 | a b o] [u | z1]] [[y1 y2 | a' b' m] ws]];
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
      exists (itmP a b o u, (Name.Intermediate a b m, ws)); split;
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
      recSrc (origW a b (g b), (inl m, recVS ws)) = Some (a, b, m).
  Proof.
    intros a b m ws; unfold recSrc, origW; rewrite unmarked_recVS.
    reflexivity.
  Qed.

  Lemma recognisedInt_mixed : forall a b m,
      recognisedInt mixed a b m = true <-> RecD a b m.
  Proof.
    intros a b m; unfold recognisedInt;
      rewrite W.Source.DependencyRel.exists_spec'; split.
    - intros [[p [nm vs]] [He Hb]]; apply mem_mixed_deps in He.
      destruct He as [(q & k & ws & _ & _ & -> & -> & ->) |
                      (a2 & b2 & m2 & ws & _ & Hr & -> & -> & ->)].
      + change (rdP q, (inr k, carryVS ws)) with (carryDep rdP (q, (k, ws)))
          in Hb.
        rewrite recSrc_carryDep in Hb; discriminate Hb.
      + rewrite recSrc_rec in Hb.
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Hb.
        destruct Hb as [[-> ->] ->]; exact Hr.
    - intro Hr; destruct (RecD_S1 a b m Hr) as [ws H].
      exists (origW a b (g b), (inl m, recVS ws)); split.
      + apply mem_mixed_deps; right; exists a, b, m, ws; auto.
      + rewrite recSrc_rec, !NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
  Qed.

  Lemma decodePkg_mixed : forall q,
      C.PackageSet.In q (C.inst_real I') ->
      decodePkg mixed q = if recNamedb q then None else Some (rdP q).
  Proof.
    intros [[n w | a b m] [v | z]] Hq; cbn [decodePkg recNamedb].
    - destruct (recNb n) eqn:En.
      + replace (W.PackageSet.mem (origW n v w) (W.inst_real mixed))
          with true; [rewrite rdP_gr; [reflexivity | exact En] |].
        symmetry; apply W.PackageSet.mem_spec, mem_mixed_real.
        exists (Name.Granular n w, Version.Orig v); split; [exact Hq |].
        split; [reflexivity | symmetry; apply rdP_gr; exact En].
      + replace (W.PackageSet.mem (origW n v w) (W.inst_real mixed))
          with false; [cbn [rdP]; rewrite En; reflexivity |].
        symmetry; apply not_true_iff_false; intro E.
        apply W.PackageSet.mem_spec, mem_mixed_real in E.
        destruct E as [q [_ [_ E]]].
        pose proof (toCore_rdP q) as T; rewrite <- E in T.
        cbn [toCore origW] in T; injection T as <-.
        cbn [rdP] in E; rewrite En in E; discriminate E.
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
    - apply C.PackageSet.for_all_spec'; intros [[n' w | a b m] y] Hq;
        cbn beta iota; [| reflexivity].
      destruct (NEqb.eqb n' n) eqn:E; [exfalso | reflexivity].
      apply NEqb.eqb_true_iff in E; subst n'; apply Hn.
      unfold candN; apply NS.union_spec; left; apply SOpn.mem_filterMap.
      exists (Name.Granular n w, y); auto.
    - apply C.DependencyRel.for_all_spec'; intros [p [[n' w | a b m] ws]] Hd;
        cbn beta iota; [| reflexivity].
      destruct (NEqb.eqb n' n) eqn:E; [exfalso | reflexivity].
      apply NEqb.eqb_true_iff in E; subst n'; apply Hn.
      unfold candN; apply NS.union_spec; right; apply SOdn.mem_filterMap.
      exists (p, (Name.Granular n w, ws)); auto.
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
        exists (grP g a b, (Name.Intermediate a b m, ws)); split; [exact H |].
        unfold grP; cbn beta iota.
        rewrite GEqb.eqb_refl, NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
      - cbn [fst snd]; unfold RecD, recDb in Hr; apply andb_true_iff in Hr.
        destruct Hr as [_ Hx]; rewrite Hx, E; reflexivity. }
    rewrite H2 in Hin; exact (TS.empty_spec Hin).
  Qed.

  Lemma nameEqb_refl : forall a, nameEqb a a = true.
  Proof. intro a; apply nameEqb_iff; reflexivity. Qed.

  Lemma N1P : forall n, okN n = true -> forall w y,
      C.PackageSet.In (Name.Granular n w, y) (C.inst_real I') ->
      exists v, y = Version.Orig v /\ w = g v.
  Proof.
    intros n H w y Hq; unfold okN in H; apply andb_true_iff in H.
    destruct H as [H _]; unfold okN1 in H.
    rewrite C.PackageSet.for_all_spec' in H; specialize (H _ Hq).
    cbn beta iota in H; rewrite NEqb.eqb_refl in H; cbn [negb orb] in H.
    destruct y as [v | z]; [| discriminate H].
    apply GEqb.eqb_true_iff in H; exists v; auto.
  Qed.

  Lemma N2P : forall n, okN n = true -> forall p w ws,
      C.DependencyRel.In (p, (Name.Granular n w, ws)) (C.inst_deps I') ->
      exists a b u, p = itmP a b n u /\ RecD a b n /\ w = g u /\
        ws = single u.
  Proof.
    intros n H p w ws Hd; unfold okN in H; apply andb_true_iff in H.
    destruct H as [_ H]; unfold okN2 in H.
    rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd).
    cbn beta iota in H; rewrite NEqb.eqb_refl in H; cbn [negb orb] in H.
    destruct p as [[x1 x2 | a b m] [u | z]]; cbn [isS2b] in H;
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
      C.PackageSet.In (Name.Intermediate a b m, y) (C.inst_real I') ->
      exists u, y = Version.Orig u /\ forall k ws,
        C.DependencyRel.In (itmP a b m u, (k, ws)) (C.inst_deps I') ->
        (k = Name.Granular m (g u) /\ ws = single u) \/
        (exists m', k = Name.Intermediate a b m' /\ RecD a b m').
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
    destruct k as [m' w | a' b' m']; cbn [intEdgeOKb] in H;
      rewrite !andb_true_iff in H.
    - rewrite NEqb.eqb_true_iff, GEqb.eqb_true_iff, vsEq_iff in H.
      destruct H as [[-> ->] ->]; left; auto.
    - rewrite NEqb.eqb_true_iff, VEqb.eqb_true_iff in H.
      destruct H as [[-> ->] Hr]; right; exists m'; auto.
  Qed.

  Lemma D2'P : forall a b m, okD a b m = true -> forall ws,
      C.DependencyRel.In (grP g a b, (Name.Intermediate a b m, ws))
        (C.inst_deps I') ->
      forall x, C.VSet.In x ws -> exists u, x = Version.Orig u /\
        C.PackageSet.In (itmP a b m u) (C.inst_real I') /\
        C.DependencyRel.In (itmP a b m u, (Name.Granular m (g u), single u))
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
    destruct H as [Hr Hs]; exists u; split; [reflexivity | split; [exact Hr |]].
    unfold hasS2b in Hs; apply C.DependencyRel.exists_spec' in Hs.
    destruct Hs as [[p [k ws']] [Hs Hb]]; cbn beta iota in Hb.
    rewrite !andb_true_iff, pkgEqb_iff, nameEqb_iff, vsEq_iff in Hb.
    destruct Hb as [[-> ->] ->]; exact Hs.
  Qed.

  Lemma D3P : forall a b m, okD a b m = true -> forall p ws,
      C.DependencyRel.In (p, (Name.Intermediate a b m, ws)) (C.inst_deps I') ->
      p = grP g a b \/ exists o u, p = itmP a b o u /\ RecD a b o.
  Proof.
    intros a b m H p ws Hd; apply okD_split in H.
    destruct H as (_ & _ & _ & _ & H & _); unfold okD3 in H.
    rewrite C.DependencyRel.for_all_spec' in H; specialize (H _ Hd).
    cbn beta iota in H; rewrite nameEqb_refl in H; cbn [negb orb] in H.
    apply orb_true_iff in H; destruct H as [H | H];
      [left; apply pkgEqb_iff; exact H | right].
    destruct p as [[x1 x2 | a' b' o] [u | z]]; try discriminate H.
    rewrite !andb_true_iff, NEqb.eqb_true_iff, VEqb.eqb_true_iff in H.
    destruct H as [[-> ->] Ho]; exists o, u; auto.
  Qed.

  Lemma D7P : forall a b m, okD a b m = true -> forall y,
      C.inst_root I' <> (Name.Intermediate a b m, y).
  Proof.
    intros a b m H y E; apply okD_split in H.
    destruct H as (_ & _ & _ & _ & _ & H & _); unfold okD7 in H.
    rewrite E, !NEqb.eqb_refl, VEqb.eqb_refl in H; discriminate H.
  Qed.

  Lemma D6P : forall a b o, okD a b o = true -> forall u m ws,
      C.PackageSet.In (itmP a b o u) (C.inst_real I') ->
      C.DependencyRel.In (itmP a b o u, (Name.Intermediate a b m, ws))
        (C.inst_deps I') ->
      RecD a b m -> forall a2 b2 ws1,
      C.DependencyRel.In (grP g a2 b2, (Name.Intermediate a2 b2 o, ws1))
        (C.inst_deps I') ->
      C.VSet.In (Version.Orig u) ws1 -> RecD a2 b2 o -> RecD a2 b2 m ->
      C.DependencyRel.In (itmP a2 b2 o u, (Name.Intermediate a2 b2 m, ws))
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

  Lemma toCore_gran : forall nm z1 z2 k y1 y2,
      toCore (nm, z1) = Some (k, y1) -> toCore (nm, z2) = Some (k, y2) ->
      granW z1 = granW z2.
  Proof.
    intros [n | k'] [[v1 w1] | y1'] [[v2 w2] | y2'] k y1 y2 T1 T2;
      cbn [toCore granW] in *; try discriminate T1; try discriminate T2;
      [| reflexivity].
    injection T1 as Tk1 _; injection T2 as Tk2 _.
    rewrite <- Tk2 in Tk1; injection Tk1 as ->; reflexivity.
  Qed.

  Lemma rdP_name : fixedb = true -> forall k y1 y2,
      C.PackageSet.In (k, y1) (C.inst_real I') ->
      C.PackageSet.In (k, y2) (C.inst_real I') ->
      fst (rdP (k, y1)) = fst (rdP (k, y2)).
  Proof.
    intros Hf [n w | a b m] y1 y2 H1 H2; [| reflexivity].
    destruct (recNb n) eqn:En.
    - destruct (N1P n (fixed_okN Hf n En) w y1 H1) as [v1 [-> _]].
      destruct (N1P n (fixed_okN Hf n En) w y2 H2) as [v2 [-> _]].
      rewrite !rdP_gr by exact En; reflexivity.
    - destruct y1, y2; cbn [rdP]; rewrite ?En; reflexivity.
  Qed.

  Theorem mixed_sound : fixedb = true -> Sound mixed I'.
  Proof.
    intros Hfix Sw pi [[Hsub Hroot Hpc Hpf Hvg Hps] Hpeer].
    cbn [W.Concurrent.inst_real W.Concurrent.inst_deps W.Concurrent.inst_gran
         W.Concurrent.inst_root] in Hsub, Hroot, Hpc, Hvg.
    pose proof (fixed_okN Hfix) as HN; pose proof (fixed_okD Hfix) as HD.
    assert (HS : forall x, W.PackageSet.In x Sw -> exists q,
              C.PackageSet.In q (C.inst_real I') /\ recNamedb q = false /\
              x = rdP q) by (intros x Hx; apply mem_mixed_real, Hsub, Hx).
    assert (Henc : forall q', C.PackageSet.In q' (encodeW mixed Sw pi) <->
      (exists p, W.PackageSet.In p Sw /\ toCore p = Some q') \/
      (exists a b m u ws, q' = itmP a b m u /\ RecD a b m /\
         C.DependencyRel.In (grP g a b, (Name.Intermediate a b m, ws))
           (C.inst_deps I') /\
         C.VSet.In (Version.Orig u) ws /\
         W.PackageSet.In (origW a b (g b)) Sw /\
         W.PackageSet.In (inl m, inl (u, g u)) Sw /\
         W.ParentRel.In ((inl m, inl (u, g u)), origW a b (g b)) pi)).
    { intro q'; unfold encodeW.
      rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap.
      split.
      - intros [H | [[p [nm vs]] [He Hq]]]; [left; exact H | right].
        apply mem_mixed_deps in He.
        destruct He as [(q & k & ws & _ & _ & -> & -> & ->) |
                        (a & b & m & ws & Hd & Hr & -> & -> & ->)].
        + change (rdP q, (inr k, carryVS ws)) with
            (carryDep rdP (q, (k, ws))) in Hq.
          unfold intermediatesW in Hq; rewrite recSrc_carryDep in Hq.
          destruct (C.PackageSet.empty_spec Hq).
        + unfold intermediatesW in Hq; rewrite recSrc_rec in Hq.
          cbn [fst snd] in Hq.
          destruct (W.PackageSet.mem (origW a b (g b)) Sw) eqn:Ho;
            [| destruct (C.PackageSet.empty_spec Hq)].
          apply SOvc.mem_filterMap in Hq; destruct Hq as [y [Hy Hf]].
          apply mem_recVS in Hy; destruct Hy as [u [Hu ->]].
          cbv beta iota in Hf.
          match type of Hf with
          | (if ?c then _ else _) = _ => destruct c eqn:Hb;
              [| discriminate Hf]
          end.
          injection Hf as <-.
          rewrite andb_true_iff, W.PackageSet.mem_spec, W.ParentRel.mem_spec
            in Hb.
          destruct Hb as [Hm Hpi]; apply W.PackageSet.mem_spec in Ho.
          exists a, b, m, u, ws; repeat split; assumption.
      - intros [H | (a & b & m & u & ws & -> & Hr & Hd & Hu & Ho & Hm & Hpi)];
          [left; exact H | right].
        exists (origW a b (g b), (inl m, recVS ws)); split;
          [apply mem_mixed_deps; right; exists a, b, m, ws; auto |].
        unfold intermediatesW; rewrite recSrc_rec; cbn [fst snd].
        rewrite (proj2 (W.PackageSet.mem_spec _ _) Ho).
        apply SOvc.mem_filterMap; exists (inl (u, g u)); split;
          [apply mem_recVS; exists u; auto |].
        cbv beta iota.
        match goal with
        | |- context [if ?c then _ else _] => replace c with true;
            [reflexivity |]
        end.
        symmetry; apply andb_true_iff; split;
          [apply W.PackageSet.mem_spec; exact Hm
          | apply W.ParentRel.mem_spec; exact Hpi]. }
    assert (Hback : forall p q, W.PackageSet.In p Sw -> toCore p = Some q ->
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
        * destruct (Hpc (rdP q') Hp (inr k) (carryVS ws)) as [y [Hy [HyS _]]];
            [apply mem_mixed_deps; left; exists q', k, ws; auto |].
          apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
          exists y'; split; [exact Hy' |].
          apply Henc; left; exists (inr k, inr y'); split;
            [exact HyS | reflexivity].
        * unfold carriedb in Hc; cbn [fst] in Hc; rewrite Hn in Hc.
          cbn [negb andb] in Hc; apply negb_false_iff in Hc.
          destruct (isRecS1b_true _ Hc) as (a & b & m & ws' & E & Hr).
          injection E as -> -> ->.
          destruct (D1P _ _ _ (HD a b m Hr)) as [Ha _].
          unfold grP in Hp; rewrite (rdP_gr _ _ _ Ha) in Hp.
          destruct (Hpc (origW a b (g b)) Hp (inl m) (recVS ws'))
            as [x [Hx [HxS Hpx]]];
            [apply mem_mixed_deps; right; exists a, b, m, ws'; auto |].
          apply mem_recVS in Hx; destruct Hx as [u [Hu ->]].
          exists (Version.Orig u); split; [exact Hu |].
          apply Henc; right; exists a, b, m, u, ws'; repeat split; assumption.
      + destruct (D2'P a b m (HD a b m Hr) ws0 Hd0 _ Hu)
          as [u' [Eu [Hreal _]]]; injection Eu as <-.
        destruct (D2P a b m (HD a b m Hr) (Version.Orig u) Hreal)
          as [u' [Eu Hedges]]; injection Eu as <-.
        destruct (Hedges k ws Hd) as [[-> ->] | [m' [-> Hr']]].
        * exists (Version.Orig u); split;
            [apply C.VSet.singleton_spec; reflexivity |].
          apply Henc; left; exists (inl m, inl (u, g u)); split;
            [exact Hm | reflexivity].
        * destruct (RecD_S1 a b m' Hr') as [ws' Hd'].
          destruct (Hpc (origW a b (g b)) Ho (inl m') (recVS ws'))
            as [x [Hx [HxS Hpx]]];
            [apply mem_mixed_deps; right; exists a, b, m', ws'; auto |].
          apply mem_recVS in Hx; destruct Hx as [w [Hw ->]].
          assert (Hpe : W.VSet.In (inl (w, g w)) (recVS ws)).
          { refine (Hpeer (inl m, inl (u, g u)) Hm (inl m') (recVS ws) _
                      (origW a b (g b)) Hpi (recVS ws') _ (inl (w, g w)) _
                      Hpx).
            - apply mem_mixed_peers; exists a, b, m, u, m', ws.
              repeat split; assumption.
            - apply mem_mixed_deps; right; exists a, b, m', ws'; auto.
            - apply mem_recVS; exists w; auto. }
          apply mem_recVS in Hpe; destruct Hpe as [w' [Hw' E]].
          injection E as <- _.
          exists (Version.Orig w); split; [exact Hw' |].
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
        destruct (PD.Concurrent.Reduction.VersionOT.eq_dec y1 y2)
          as [E | Ne]; [exact E | exfalso].
        pose proof (rdP_name Hfix k y1 y2 R1 R2) as En.
        destruct p1 as [nm z1], p2 as [nm' z2].
        rewrite <- E1, <- E2 in En; cbn [fst] in En; subst nm'.
        apply (Hvg nm z1 z2 Hp1 Hp2).
        * intros ->; apply Ne; rewrite E1 in E2; apply rdP_inj in E2.
          injection E2 as ->; reflexivity.
        * exact (toCore_gran _ _ _ _ _ _ Ht1 Ht2).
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

  Theorem mixed_complete : fixedb = true -> Complete mixed I'.
  Proof.
    intros Hfix S' HS'; pose proof HS' as [Hsub Hroot Hdep Huniq].
    pose proof (fixed_okN Hfix) as HN; pose proof (fixed_okD Hfix) as HD.
    assert (Hdec : forall x, W.PackageSet.In x (decodeSetW mixed S') <->
              exists q, C.PackageSet.In q S' /\ recNamedb q = false /\
                x = rdP q).
    { intro x; unfold decodeSetW; rewrite SOcw.mem_filterMap; split.
      - intros [q [Hq Hd]]; rewrite (decodePkg_mixed q (Hsub _ Hq)) in Hd.
        destruct (recNamedb q) eqn:E; [discriminate Hd |].
        injection Hd as <-; exists q; auto.
      - intros [q [Hq [E ->]]]; exists q; split; [exact Hq |].
        rewrite (decodePkg_mixed q (Hsub _ Hq)), E; reflexivity. }
    assert (Hback : forall x q, W.PackageSet.In x (decodeSetW mixed S') ->
              toCore x = Some q ->
              C.PackageSet.In q S' /\ recNamedb q = false /\ x = rdP q).
    { intros x q Hx Ht; apply Hdec in Hx; destruct Hx as [q0 [H0 [E0 ->]]].
      rewrite toCore_rdP in Ht; injection Ht as <-; auto. }
    assert (Hchild : forall a b m u ws, RecD a b m ->
              C.DependencyRel.In (grP g a b, (Name.Intermediate a b m, ws))
                (C.inst_deps I') ->
              C.VSet.In (Version.Orig u) ws ->
              C.PackageSet.In (itmP a b m u) S' ->
              W.PackageSet.In (inl m, inl (u, g u)) (decodeSetW mixed S')).
    { intros a b m u ws Hr Hd Hu Hi.
      destruct (D2'P a b m (HD a b m Hr) ws Hd _ Hu) as [u' [Eu [_ Hs2]]].
      injection Eu as <-.
      destruct (Hdep _ Hi _ _ Hs2) as [y [Hy HyS]].
      unfold single in Hy; apply C.VSet.singleton_spec in Hy; subst y.
      destruct (D1P _ _ _ (HD a b m Hr)) as [_ Hm].
      apply Hdec; exists (Name.Granular m (g u), Version.Orig u).
      split; [exact HyS |]; split; [reflexivity |].
      symmetry; apply rdP_gr; exact Hm. }
    assert (Hpar : forall c, W.ParentRel.In c (decodeParW mixed S') <->
      (exists q k ws y, C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') /\
         carriedb (q, (k, ws)) = true /\ C.VSet.In y ws /\
         W.PackageSet.In (rdP q) (decodeSetW mixed S') /\
         W.PackageSet.In (inr k, inr y) (decodeSetW mixed S') /\
         c = ((inr k, inr y), rdP q)) \/
      (exists a b m ws u, C.DependencyRel.In
         (grP g a b, (Name.Intermediate a b m, ws)) (C.inst_deps I') /\
         RecD a b m /\ C.VSet.In (Version.Orig u) ws /\
         W.PackageSet.In (origW a b (g b)) (decodeSetW mixed S') /\
         C.PackageSet.In (itmP a b m u) S' /\
         c = ((inl m, inl (u, g u)), origW a b (g b)))).
    { intro c; unfold decodeParW; rewrite SOdq.mem_unionMap; split.
      - intros [[p [nm vs]] [He Hc]]; apply mem_mixed_deps in He.
        destruct He as [(q & k & ws & Hd & Hcar & -> & -> & ->) |
                        (a & b & m & ws & Hd & Hr & -> & -> & ->)].
        + left; unfold parentsOf in Hc; apply SOvq.mem_filterMap_if in Hc.
          destruct Hc as [y [Hy [Hb ->]]]; cbn [fst snd] in Hy, Hb |- *.
          apply mem_carryVS in Hy; destruct Hy as [y' [Hy' ->]].
          unfold parentOK in Hb; cbn [fst snd] in Hb.
          change (rdP q, (inr k, carryVS ws)) with
            (carryDep rdP (q, (k, ws))) in Hb.
          rewrite recSrc_carryDep in Hb; cbn [fst snd] in Hb.
          rewrite andb_true_iff, !W.PackageSet.mem_spec in Hb.
          destruct Hb as [Hq Hk]; exists q, k, ws, y'; repeat split;
            assumption.
        + right; unfold parentsOf in Hc; apply SOvq.mem_filterMap_if in Hc.
          destruct Hc as [y [Hy [Hb ->]]]; cbn [fst snd] in Hy, Hb |- *.
          apply mem_recVS in Hy; destruct Hy as [u [Hu ->]].
          unfold parentOK in Hb; cbn [fst snd] in Hb.
          rewrite recSrc_rec in Hb; cbn [fst snd] in Hb.
          rewrite andb_true_iff, W.PackageSet.mem_spec, C.PackageSet.mem_spec
            in Hb.
          destruct Hb as [Ho Hi]; exists a, b, m, ws, u; repeat split;
            assumption.
      - intros [(q & k & ws & y & Hd & Hcar & Hy & Hq & Hk & ->) |
                (a & b & m & ws & u & Hd & Hr & Hu & Ho & Hi & ->)].
        + exists (rdP q, (inr k, carryVS ws)); split;
            [apply mem_mixed_deps; left; exists q, k, ws; auto |].
          unfold parentsOf; apply SOvq.mem_filterMap_if.
          exists (inr y); cbn [fst snd]; split;
            [apply mem_carryVS; exists y; auto |].
          split; [| reflexivity].
          unfold parentOK; cbn [fst snd].
          change (rdP q, (inr k, carryVS ws)) with
            (carryDep rdP (q, (k, ws))).
          rewrite recSrc_carryDep; cbn [fst snd].
          rewrite andb_true_iff, !W.PackageSet.mem_spec; auto.
        + exists (origW a b (g b), (inl m, recVS ws)); split;
            [apply mem_mixed_deps; right; exists a, b, m, ws; auto |].
          unfold parentsOf; apply SOvq.mem_filterMap_if.
          exists (inl (u, g u)); cbn [fst snd]; split;
            [apply mem_recVS; exists u; auto |].
          split; [| reflexivity].
          unfold parentOK; cbn [fst snd]; rewrite recSrc_rec; cbn [fst snd].
          rewrite andb_true_iff, W.PackageSet.mem_spec, C.PackageSet.mem_spec.
          auto. }
    assert (Htgt : forall q k ws y,
              C.DependencyRel.In (q, (k, ws)) (C.inst_deps I') ->
              carriedb (q, (k, ws)) = true -> C.PackageSet.In (k, y) S' ->
              W.PackageSet.In (inr k, inr y) (decodeSetW mixed S')).
    { intros q k ws y Hd Hc Hy; unfold carriedb in Hc; cbn [fst] in Hc.
      apply andb_true_iff in Hc; destruct Hc as [Hn Hs].
      apply negb_true_iff in Hn, Hs.
      apply Hdec; exists (k, y); split; [exact Hy |].
      destruct k as [n w | a b m].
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
      cbn [W.Concurrent.inst_real W.Concurrent.inst_deps W.Concurrent.inst_gran
           W.Concurrent.inst_root].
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
        exists (inr y); split; [apply mem_carryVS; exists y; auto |].
        split; [exact Hk |].
        apply Hpar; left; exists q, k, ws, y; repeat split; try assumption;
          try reflexivity.
        apply Hdec; exists q; auto.
      + pose proof (toCore_rdP q) as T; rewrite E in T.
        cbn [toCore origW] in T; injection T as <-.
        destruct (Hdep _ Hq _ _ Hd) as [x [Hx HxS]].
        destruct (D2'P a b m (HD a b m Hr) ws Hd x Hx) as [u [-> _]].
        exists (inl (u, g u)); split; [apply mem_recVS; exists u; auto |].
        split; [exact (Hchild a b m u ws Hr Hd Hx HxS) |].
        apply Hpar; right; exists a, b, m, ws, u.
        split; [exact Hd |]; split; [exact Hr |]; split; [exact Hx |].
        split; [| split; [exact HxS | rewrite E; reflexivity]].
        apply Hdec; exists (Name.Granular a (g b), Version.Orig b).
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
      destruct (toCore (nm, z1)) as [q1 |] eqn:T1;
        [| apply Hdec in H1; destruct H1 as [q [_ [_ E]]];
           rewrite E, toCore_rdP in T1; discriminate T1].
      destruct (toCore (nm, z2)) as [q2 |] eqn:T2;
        [| apply Hdec in H2; destruct H2 as [q [_ [_ E]]];
           rewrite E, toCore_rdP in T2; discriminate T2].
      pose proof (toCore_name _ _ _ _ _ T1 T2 Eg) as En.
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
  Definition liftP (x : PD.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    let g := fst x in
    let X := iterP g I'
               (NS.cardinal (candN I') + TS.cardinal (candD g I') + 1)
               NS.empty TS.empty in
    if fixedb g I' (fst X) (snd X) then mixed g I' (fst X) (snd X)
    else carryAll I'.

  Theorem liftP_correct_all : forall x I',
      Sound (liftP x I') I' /\ Complete (liftP x I') I'.
  Proof.
    intros x I'; unfold liftP.
    destruct (fixedb _ _ _ _) eqn:E.
    - split; [apply mixed_sound | apply mixed_complete]; exact E.
    - split; [apply carryWith_sound | apply carryWith_complete];
        apply carryAll_ok.
  Qed.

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
    destruct e as [[[a0 w | x1 x2 x3] [b0 | z1]] [[y1 y2 | a' b' m'] ws]];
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
         k = Name.Intermediate a b m /\
         ws = PD.Concurrent.Reduction.embedVS vs /\
         PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0)) \/
      (exists a b m vs u, p = itmP a b m u /\
         k = Name.Granular m (PD.inst_gran I0 u) /\ ws = single u /\
         PD.Source.DependencyRel.In ((a, b), (m, vs)) (PD.inst_deps I0) /\
         PD.VSet.In u vs) \/
      (exists a b m vs o us u ws0, p = itmP a b o u /\
         k = Name.Intermediate a b m /\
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
      (exists n v, q = (Name.Granular n (PD.inst_gran I0 v), Version.Orig v)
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
      C.VSet.In (Version.Orig u) (PD.Concurrent.Reduction.embedVS vs) <->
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
                (Name.Granular m (PD.inst_gran I0 u), single u)).
        split.
        * unfold reduce, itmP, single; cbn [C.inst_deps].
          apply mem_reduceDeps; eapply EdgeIntermediateToDep; eassumption.
        * cbn beta iota; rewrite pkgEqb_refl, nameEqb_refl,
            (proj2 (vsEq_iff _ _) eq_refl); reflexivity.
    - unfold okD3; apply C.DependencyRel.for_all_spec'.
      intros [p [k ws]] Hd2; cbn beta iota.
      destruct (nameEqb k (Name.Intermediate a b m)) eqn:Ek;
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
              (Name.Intermediate a2 b2 m1,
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

  Lemma W_inst_ext : forall J K, W.inst_real J = W.inst_real K ->
      W.inst_deps J = W.inst_deps K -> W.inst_peers J = W.inst_peers K ->
      W.inst_gran J = W.inst_gran K -> W.inst_root J = W.inst_root K ->
      J = K.
  Proof.
    intros [? ? ? ? ?] [? ? ? ? ?]; cbn; intros; subst; reflexivity.
  Qed.

  Lemma recVS_embedVS : forall vs,
      recVS (PD.inst_gran I0) (PD.Concurrent.Reduction.embedVS vs) =
      embedVSW (PD.inst_gran I0) vs.
  Proof.
    intro vs; apply W.VSet.ext; intro x; rewrite mem_recVS, mem_embedVSW.
    split; intros [u [Hu ->]]; exists u; split; auto; apply embedVS_in;
      exact Hu.
  Qed.

  Lemma mixed_reduce :
      mixed (PD.inst_gran I0) (reduce I0) NS.empty TS.empty =
      embedW (PD.AsLift.normalForm I0).
  Proof.
    apply W_inst_ext.
    - apply W.PackageSet.ext; intro x; rewrite mem_mixed_real.
      cbn [embedW W.inst_real]; rewrite SOp.mem_map; split.
      + intros [q [Hq [Hn ->]]].
        destruct (pkg_cases q Hq) as [(n & v & -> & Hr) |
                                      (a & b & m & vs & u & -> & Hd)].
        * exists (n, v); split; [exact Hr |].
          rewrite rdP_gr by apply recNb_empty; reflexivity.
        * exfalso; cbn [recNamedb itmP] in Hn.
          rewrite (recD_reduce a b m vs Hd) in Hn; discriminate Hn.
      + intros [[n v] [Hr ->]].
        exists (Name.Granular n (PD.inst_gran I0 v), Version.Orig v).
        split; [unfold reduce; cbn [C.inst_real]; apply mem_reduceReal;
                apply PkgEmbed; exact Hr |].
        split; [reflexivity |].
        rewrite rdP_gr by apply recNb_empty; reflexivity.
    - apply W.Source.DependencyRel.ext; intros [p [nm vs]].
      rewrite mem_mixed_deps; cbn [embedW W.inst_deps]; rewrite SOd.mem_map.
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
    - apply W.PeerDependencyRel.ext; intros [p [nm vs]].
      rewrite mem_mixed_peers; cbn [embedW W.inst_peers]; rewrite SOt.mem_map.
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
        * cbn [PD.AsLift.normalForm Lifting.normalForm PD.inst_peers].
          exact (Lifting.restrictGrounded_entry _ _ a b m vs2 o us u ws0
                   Hdm Hdo Hu Hth).
        * unfold embedPeerW, embedPkgW, origW; cbn [fst snd].
          rewrite recVS_embedVS; reflexivity.
      + intros [[[o u] [m ws0]] [Hp E]].
        unfold embedPeerW, embedPkgW, origW in E; cbn [fst snd] in E.
        injection E as -> -> ->.
        cbn [PD.AsLift.normalForm Lifting.normalForm PD.inst_peers] in Hp.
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
    - cbn [mixed embedW W.inst_root]; unfold reduce; cbn [C.inst_root].
      unfold PD.Concurrent.Reduction.embedPkg.
      rewrite rdP_gr by apply recNb_empty.
      reflexivity.
  Qed.

  End RoundTrip.

  Theorem liftP_round_trip : forall I0,
      liftP (PD.AsLift.liftInput I0) (reduce I0) =
      embedW (PD.AsLift.normalForm I0).
  Proof.
    intro I0; unfold liftP, PD.AsLift.liftInput; cbn [fst snd].
    rewrite iter_reduce; cbn [fst snd]; rewrite fixed_reduce.
    apply mixed_reduce.
  Qed.

  Module AsCarryingLiftP <: S.IsCarryingLift.
    Definition lift := liftP.
    Definition lift_round_trip I0 (_ : PD.AsLift.RoundTripHyp I0) :
        lift (PD.AsLift.liftInput I0) (PD.AsReduction.reduce I0) =
        embedW (PD.AsLift.normalForm I0) := liftP_round_trip I0.
    Definition StructuralHyp := StructuralHyp.
    Lemma structural_hyp_reduce : forall I0,
        PD.AsReduction.SoundnessHyp I0 -> PD.AsReduction.CompletenessHyp I0 ->
        PD.AsLift.RoundTripHyp I0 ->
        StructuralHyp (PD.AsLift.liftInput I0) (PD.AsReduction.reduce I0).
    Proof. intros; exact Logic.I. Qed.
    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ _; exact (liftP_correct_all x I'). Qed.
  End AsCarryingLiftP.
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
  (* The piecewise lift.  On the reduction's output it recognises
     everything; on (F), the reduction of (a) with one foreign edge, from
     (1,1) to (9,9), it carries only that edge and (9,9), where the image
     test carries everything. *)
  Definition liftP r I' := SC.liftP (g, r) I'.
  Example a_liftP : sameW (liftP (1, 1) coreA) (S.embedW pdA) = true.
  Proof. reflexivity. Qed.

  Definition coreF :=
    C.MkInst (C.PackageSet.add (gr 9 9) (C.inst_real coreA))
      (C.DependencyRel.add (gr 1 1, (R.Name.Granular 9 9, cvs [9]))
         (C.inst_deps coreA)) (gr 1 1).
  Definition liftF : W.Inst :=
    let J := S.embedW pdA in
    W.MkInst (W.PackageSet.add (S.fromCore (gr 9 9)) (W.inst_real J))
      (W.Source.DependencyRel.add
         (e (1, 1), (inr (R.Name.Granular 9 9), SC.carryVS (cvs [9])))
         (W.inst_deps J))
      (W.inst_peers J) S.granW (W.inst_root J).
  Example F_liftP : sameW (liftP (1, 1) coreF) liftF = true.
  Proof. reflexivity. Qed.
  Example F_lift_image : sameW (lift (1, 1) coreF) (SC.carryAll coreF) =
    true.
  Proof. reflexivity. Qed.
  Definition resF :=
    [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1; gr 9 9].
  Example F_core : coreOK coreF resF = true.
  Proof. reflexivity. Qed.
  Example F_dec : decOK (liftP (1, 1) coreF) resF = true.
  Proof. reflexivity. Qed.
  Example F_w : wOK (liftP (1, 1) coreF)
    [e (1, 1); e (2, 1); e (3, 1); S.fromCore (gr 9 9)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1));
     (S.fromCore (gr 9 9), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example F_enc : encOK coreF (liftP (1, 1) coreF)
    [e (1, 1); e (2, 1); e (3, 1); S.fromCore (gr 9 9)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1));
     (S.fromCore (gr 9 9), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example F_core_peer : coreOK coreF
    [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 2; gr 3 2; gr 9 9] = false.
  Proof. reflexivity. Qed.
  Example F_w_peer : wOK (liftP (1, 1) coreF)
    [e (1, 1); e (2, 1); e (3, 2); S.fromCore (gr 9 9)]
    [(e (2, 1), e (1, 1)); (e (3, 2), e (1, 1));
     (S.fromCore (gr 9 9), e (1, 1))] = false.
  Proof. reflexivity. Qed.

  (* The first design's pair, piecewise: the resolutions still agree. *)
  Example pA_decP : decOK (liftP (1, 1) pA) resA = true.
  Proof. reflexivity. Qed.
  Example pB_decP : decOK (liftP (1, 1) pB) resB = true.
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
