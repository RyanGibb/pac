From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Concurrent CarryConcurrent.
Import ListNotations.

Module StructuralCarryConcurrent (N V G : UsualOrderedType).
  Module S := CarryConcurrent N V G.
  Import S.
  Import S.CN.Reduction.
  Module KEqb := UOTEqb NameOT.
  Module WEqb := UOTEqb VersionOT.

  (* Equality of core packages by components: PairUOT's eq_dec rewrites
     with an opaque proof, and would not reduce under reflexivity. *)
  Definition qeqb (p q : C.Package.t) : bool :=
    KEqb.eqb (fst p) (fst q) && WEqb.eqb (snd p) (snd q).

  (* The slot an edge from q takes for an original name: a granular name at
     its granularity, or q's own intermediate.  A Concurrent package has
     one parent version per name, so an original name is read as original
     only where each source fills one slot for it. *)
  Definition slotOf (q : C.Package.t) (k : Name.t) :
      option (N.t * option G.t) :=
    match k with
    | Name.Granular m w => Some (m, Some w)
    | Name.Intermediate n v m =>
        match q with
        | (Name.Granular n' _, Version.Orig v') =>
            if NEqb.eqb n n' && VEqb.eqb v v' then Some (m, None) else None
        | _ => None
        end
    end.

  Definition slotEqb (a b : option G.t) : bool :=
    match a, b with
    | Some w, Some w' => granEqb w w'
    | None, None => true
    | _, _ => false
    end.

  (* An original name m is read as original when no real granular package
     of m has a granularity as version, and every source fills one slot
     for m. *)
  Definition recName (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (m : N.t) : bool :=
    C.PackageSet.for_all (fun q =>
        match q with
        | (Name.Granular m' _, Version.Gran _) => negb (NEqb.eqb m' m)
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
    KEqb.eqb (fst (snd e)) (Name.Intermediate n v m).

  Definition fromIntAt (n : N.t) (v : V.t) (m : N.t) (w : G.t)
      (e : C.DependencyElt.t) : bool :=
    qeqb (fst e) (Name.Intermediate n v m, Version.Gran w).

  Definition ownSrc (n : N.t) (v : V.t) (q : C.Package.t) : bool :=
    match q with
    | (Name.Granular n' _, Version.Orig v') => NEqb.eqb n n' && VEqb.eqb v v'
    | _ => false
    end.

  (* The intermediate at w can meet every edge into its name. *)
  Definition admW (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (n : N.t) (v : V.t) (m : N.t) (w : G.t) : bool :=
    C.PackageSet.mem (Name.Intermediate n v m, Version.Gran w) R' &&
    C.DependencyRel.for_all (fun e =>
        negb (intoInt n v m e) || C.VSet.mem (Version.Gran w) (snd (snd e)))
      D'.

  Module SOvw := SetOps VersionOT VW C.VSet W.VSet.
  Module SOtw := SetOps C.DependencyElt VW C.DependencyRel W.VSet.

  Definition origsAt (w : G.t) (ws : C.VSet.t) : W.VSet.t :=
    SOvw.filterMap (fun y =>
        match y with
        | Version.Orig u => Some (inl (u, w))
        | Version.Gran _ => None
        end) ws.

  Definition carriedVS (ws : C.VSet.t) : W.VSet.t := SOvw.map inr ws.

  (* The versions the intermediates of (n, v, m) carry: u at w, when the
     intermediate at w is admissible and every edge from it admits u. *)
  Definition fanVS (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (n : N.t) (v : V.t) (m : N.t) : W.VSet.t :=
    W.VSet.filter (fun y =>
        match y with
        | inl (u, w) =>
            admW R' D' n v m w &&
            C.DependencyRel.for_all (fun e =>
                negb (fromIntAt n v m w e) ||
                C.VSet.mem (Version.Orig u) (snd (snd e))) D'
        | inr _ => false
        end)
      (SOtw.unionMap (fun e =>
          match fst e with
          | (Name.Intermediate n' v' m', Version.Gran w) =>
              if NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
              then origsAt w (snd (snd e)) else W.VSet.empty
          | _ => W.VSet.empty
          end) D').

  (* The intermediates of (n, v, m) are read as the reduction's: n and m
     are read as original; every edge into them is from one package of
     (n, v); none has an original version; each admissible one has edges,
     all to its granular name of m; none is the root; and the versions
     they carry have two granularities, so the dependency is split. *)
  Definition recInt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (n : N.t) (v : V.t) (m : N.t) : bool :=
    recName R' D' n && recName R' D' m &&
    C.DependencyRel.exists_ (intoInt n v m) D' &&
    C.DependencyRel.for_all (fun e1 => C.DependencyRel.for_all (fun e2 =>
        negb (intoInt n v m e1 && intoInt n v m e2) ||
        (qeqb (fst e1) (fst e2) && ownSrc n v (fst e1))) D') D' &&
    C.PackageSet.for_all (fun q =>
        match q with
        | (Name.Intermediate n' v' m', Version.Orig _) =>
            negb (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m')
        | (Name.Intermediate n' v' m', Version.Gran w) =>
            negb (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m' &&
                  admW R' D' n v m w) ||
            (C.DependencyRel.exists_ (fromIntAt n v m w) D' &&
             C.DependencyRel.for_all (fun e =>
                 negb (fromIntAt n v m w e) ||
                 KEqb.eqb (fst (snd e)) (Name.Granular m w)) D')
        | _ => true
        end) R' &&
    negb (KEqb.eqb (fst r') (Name.Intermediate n v m)) &&
    W.Reduction.isSplitb granW (fanVS R' D' n v m).

  Definition readPkg (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (q : C.Package.t) : W.Package.t :=
    match q with
    | (Name.Granular n w, Version.Orig v) =>
        if recName R' D' n then origW n v w else fromCore q
    | _ => fromCore q
    end.

  Definition isRecInt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (q : C.Package.t) : bool :=
    match fst q with
    | Name.Intermediate n v m => recInt R' D' r' n v m
    | Name.Granular _ _ => false
    end.

  Definition readOpt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (q : C.Package.t) : option W.Package.t :=
    if isRecInt R' D' r' q then None else Some (readPkg R' D' q).

  Definition tgtW (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (k : Name.t) (ws : C.VSet.t) : NW.t * W.VSet.t :=
    match k with
    | Name.Granular m w =>
        if recName R' D' m then (inl m, origsAt w ws)
        else (inr k, carriedVS ws)
    | Name.Intermediate n v m =>
        if recInt R' D' r' n v m then (inl m, fanVS R' D' n v m)
        else if C.VSet.is_empty ws then (inl m, W.VSet.empty)
        else (inr k, carriedVS ws)
    end.

  Definition liftDep (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (e : C.DependencyElt.t) :
      option W.Source.DependencyElt.t :=
    if isRecInt R' D' r' (fst e) then None
    else Some (readPkg R' D' (fst e),
               tgtW R' D' r' (fst (snd e)) (snd (snd e))).

  Module SOdw := SetOps C.DependencyElt W.Source.DependencyElt C.DependencyRel
    W.Source.DependencyRel.

  Definition liftAt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) : W.Inst :=
    W.MkInst (SOcw.filterMap (readOpt R' D' r') R')
      (SOdw.filterMap (liftDep R' D' r') D') granW (readPkg R' D' r').

  (* The input is not needed: the root is the core root, read. *)
  Definition lift (_ : CN.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    liftAt (C.inst_real I') (C.inst_deps I') (C.inst_root I').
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
      slotOf (Name.Granular n w0, Version.Orig v) (Name.Intermediate n v m) =
      Some (m, None).
  Proof.
    intros; cbn [slotOf]; rewrite NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
  Qed.

  Lemma ownSrc_spec : forall n v q,
      ownSrc n v q = true <->
      exists w0, q = (Name.Granular n w0, Version.Orig v).
  Proof.
    intros n v [[n' w0 | a b c] [v' | y]]; cbn [ownSrc];
      try (split; [discriminate | intros [w1 E]; discriminate E]).
    rewrite andb_true_iff, NEqb.eqb_true_iff, VEqb.eqb_true_iff; split.
    - intros [-> ->]; exists w0; reflexivity.
    - intros [w1 E]; injection E; auto.
  Qed.

  Lemma slotOf_int : forall q n v m m' s,
      slotOf q (Name.Intermediate n v m) = Some (m', s) ->
      m' = m /\ s = None /\ exists w0, q = (Name.Granular n w0, Version.Orig v).
  Proof.
    intros [[n' w0 | a b c] [v' | y]] n v m m' s E; cbn [slotOf] in E;
      try discriminate E.
    destruct (NEqb.eqb n n' && VEqb.eqb v v') eqn:B; [| discriminate E].
    apply andb_true_iff in B; destruct B as [B1 B2].
    apply NEqb.eqb_true_iff in B1; apply VEqb.eqb_true_iff in B2; subst.
    injection E as <- <-; split; [reflexivity | split; [reflexivity |]].
    exists w0; reflexivity.
  Qed.

  Lemma mem_origsAt : forall w ws y,
      W.VSet.In y (origsAt w ws) <->
      exists u, y = inl (u, w) /\ C.VSet.In (Version.Orig u) ws.
  Proof.
    intros w ws y; unfold origsAt; rewrite SOvw.mem_filterMap; split.
    - intros [[u | w'] [H E]]; cbv beta iota in E; [| discriminate E].
      injection E as <-; exists u; auto.
    - intros [u [-> H]]; exists (Version.Orig u); auto.
  Qed.

  Lemma mem_carriedVS : forall ws y,
      W.VSet.In y (carriedVS ws) <->
      exists y0, y = inr y0 /\ C.VSet.In y0 ws.
  Proof.
    intros ws y; unfold carriedVS; rewrite SOvw.mem_map; split;
      intros [y0 [H1 H2]]; exists y0; auto.
  Qed.

  Lemma isSplitb_origsAt : forall w ws,
      W.Reduction.isSplitb granW (origsAt w ws) = false.
  Proof.
    intros w ws; destruct (W.Reduction.isSplitb granW (origsAt w ws)) eqn:E;
      [| reflexivity].
    apply W.Reduction.isSplitb_iff in E.
    destruct E as [y [y' [Hy [Hy' Hn]]]].
    apply mem_origsAt in Hy, Hy'.
    destruct Hy as [u [-> _]], Hy' as [u' [-> _]].
    contradiction Hn; reflexivity.
  Qed.

  Lemma isSplitb_emptyW : W.Reduction.isSplitb granW W.VSet.empty = false.
  Proof.
    destruct (W.Reduction.isSplitb granW W.VSet.empty) eqn:E; [| reflexivity].
    apply W.Reduction.isSplitb_iff in E.
    destruct E as [y [_ [Hy _]]]; destruct (W.VSet.empty_spec Hy).
  Qed.

  Lemma intoInt_iff : forall n v m e,
      intoInt n v m e = true <-> fst (snd e) = Name.Intermediate n v m.
  Proof. intros; apply KEqb.eqb_true_iff. Qed.

  Lemma fromIntAt_iff : forall n v m w e,
      fromIntAt n v m w e = true <->
      fst e = (Name.Intermediate n v m, Version.Gran w).
  Proof. intros; apply qeqb_iff. Qed.

  Section Lift.
  Variables (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
    (r' : C.Package.t).

  Definition RecNameP (m : N.t) : Prop :=
    (forall w y, ~ C.PackageSet.In (Name.Granular m w, Version.Gran y) R')
    /\
    (forall q k1 ws1 k2 ws2 s1 s2,
       C.DependencyRel.In (q, (k1, ws1)) D' ->
       C.DependencyRel.In (q, (k2, ws2)) D' ->
       slotOf q k1 = Some (m, s1) -> slotOf q k2 = Some (m, s2) -> s1 = s2).

  Lemma recName_spec : forall m, recName R' D' m = true <-> RecNameP m.
  Proof.
    intro m; unfold recName, RecNameP.
    rewrite andb_true_iff, C.PackageSet.for_all_spec',
      C.DependencyRel.for_all_spec'.
    split; intros [H1 H2]; split.
    - intros w y Hq; specialize (H1 _ Hq); cbv beta iota in H1.
      rewrite NEqb.eqb_refl in H1; discriminate H1.
    - intros q k1 ws1 k2 ws2 s1 s2 He1 He2 E1 E2.
      specialize (H2 _ He1); cbv beta in H2.
      rewrite C.DependencyRel.for_all_spec' in H2.
      specialize (H2 _ He2); cbn [fst snd] in H2.
      rewrite E1, E2, (proj2 (qeqb_iff q q) eq_refl), !NEqb.eqb_refl in H2.
      apply slotEqb_iff; exact H2.
    - intros [[m' w | a b c] [v' | y]] Hq; cbv beta iota; try reflexivity.
      apply negb_true_iff, NEqb.eqb_false_iff; intros ->.
      exact (H1 _ _ Hq).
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
    C.PackageSet.In (Name.Intermediate n v m, Version.Gran w) R' /\
    forall q ws, C.DependencyRel.In (q, (Name.Intermediate n v m, ws)) D' ->
      C.VSet.In (Version.Gran w) ws.

  Lemma admW_spec : forall n v m w, admW R' D' n v m w = true <-> AdmW n v m w.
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
      W.VSet.In y (fanVS R' D' n v m) <->
      exists u w, y = inl (u, w) /\ AdmW n v m w /\
        (exists k ws, C.DependencyRel.In
           ((Name.Intermediate n v m, Version.Gran w), (k, ws)) D' /\
           C.VSet.In (Version.Orig u) ws) /\
        (forall k ws, C.DependencyRel.In
           ((Name.Intermediate n v m, Version.Gran w), (k, ws)) D' ->
           C.VSet.In (Version.Orig u) ws).
  Proof.
    intros n v m y; unfold fanVS; rewrite W.VSet.filter_spec',
      SOtw.mem_unionMap; split.
    - intros [[[[[n' w0 | n' v' m'] [y0 | w]] [k ws]] [He Hy]] Hf];
        cbv beta iota in Hy; cbn [fst snd] in Hy;
        try (destruct (W.VSet.empty_spec Hy)).
      destruct (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m') eqn:B;
        [| destruct (W.VSet.empty_spec Hy)].
      rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in B.
      destruct B as [[<- <-] <-].
      apply mem_origsAt in Hy; destruct Hy as [u [-> Hu]].
      cbv beta iota in Hf; apply andb_true_iff in Hf; destruct Hf as [Ha Hf].
      apply admW_spec in Ha; rewrite C.DependencyRel.for_all_spec' in Hf.
      exists u, w; split; [reflexivity | split; [exact Ha |]].
      split; [exists k, ws; auto |].
      intros k' ws' He'; specialize (Hf _ He'); unfold fromIntAt in Hf.
      cbn [fst snd] in Hf.
      rewrite (proj2 (qeqb_iff _ _) eq_refl) in Hf; cbn [negb orb] in Hf.
      apply C.VSet.mem_spec; exact Hf.
    - intros [u [w [-> [Ha [[k [ws [He Hu]]] Hall]]]]]; split.
      + exists ((Name.Intermediate n v m, Version.Gran w), (k, ws)).
        split; [exact He |]; cbv beta iota; cbn [fst snd].
        rewrite !NEqb.eqb_refl, VEqb.eqb_refl; cbn [andb].
        apply mem_origsAt; exists u; auto.
      + cbv beta iota; apply andb_true_iff; split;
          [apply admW_spec; exact Ha |].
        apply C.DependencyRel.for_all_spec'; intros [q [k' ws']] He'.
        destruct (fromIntAt n v m w (q, (k', ws'))) eqn:E; [| reflexivity].
        apply fromIntAt_iff in E; cbn [fst snd] in E |- *; subst q.
        cbn [negb orb]; apply C.VSet.mem_spec; exact (Hall _ _ He').
  Qed.
  Definition RecIntP (n : N.t) (v : V.t) (m : N.t) : Prop :=
    RecNameP n /\ RecNameP m /\
    (exists q ws,
       C.DependencyRel.In (q, (Name.Intermediate n v m, ws)) D') /\
    (forall q1 ws1 q2 ws2,
       C.DependencyRel.In (q1, (Name.Intermediate n v m, ws1)) D' ->
       C.DependencyRel.In (q2, (Name.Intermediate n v m, ws2)) D' ->
       q1 = q2 /\ exists w0, q1 = (Name.Granular n w0, Version.Orig v)) /\
    (forall u,
       ~ C.PackageSet.In (Name.Intermediate n v m, Version.Orig u) R') /\
    (forall w, AdmW n v m w ->
       (exists k ws, C.DependencyRel.In
          ((Name.Intermediate n v m, Version.Gran w), (k, ws)) D') /\
       (forall k ws, C.DependencyRel.In
          ((Name.Intermediate n v m, Version.Gran w), (k, ws)) D' ->
          k = Name.Granular m w)) /\
    fst r' <> Name.Intermediate n v m /\
    W.Reduction.IsSplit granW (fanVS R' D' n v m).

  Lemma recInt_spec : forall n v m,
      recInt R' D' r' n v m = true <-> RecIntP n v m.
  Proof.
    intros n v m; unfold recInt, RecIntP.
    rewrite !andb_true_iff, !recName_spec, C.DependencyRel.exists_spec',
      C.DependencyRel.for_all_spec', C.PackageSet.for_all_spec',
      negb_true_iff, KEqb.eqb_false_iff, W.Reduction.isSplitb_iff.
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
        exists (q, (Name.Intermediate n v m, ws)); split;
          [exact Hq | apply intoInt_iff; reflexivity].
      + intros [q1 [k1 ws1]] E1; cbv beta.
        apply C.DependencyRel.for_all_spec'; intros [q2 [k2 ws2]] E2.
        destruct (intoInt n v m (q1, (k1, ws1)) &&
                  intoInt n v m (q2, (k2, ws2))) eqn:B; [| reflexivity].
        apply andb_true_iff in B; destruct B as [B1 B2].
        apply intoInt_iff in B1, B2; cbn [fst snd] in B1, B2; subst k1 k2.
        destruct (H1 _ _ _ _ E1 E2) as [<- [w0 ->]]; cbn [negb orb fst].
        apply andb_true_iff; split;
          [apply qeqb_iff; reflexivity
          | apply ownSrc_spec; exists w0; reflexivity].
      + intros [[a b | n' v' m'] [u | w]] Hq; cbv beta iota;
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
             exists ((Name.Intermediate n v m, Version.Gran w), (k, ws)).
             split; [exact Hk | apply fromIntAt_iff; reflexivity].
          -- apply C.DependencyRel.for_all_spec'; intros [q [k' ws']] Hq'.
             destruct (fromIntAt n v m w (q, (k', ws'))) eqn:F;
               [| reflexivity].
             apply fromIntAt_iff in F; cbn [fst] in F; subst q.
             cbn [negb orb fst snd]; apply KEqb.eqb_true_iff.
             exact (Hall _ _ Hq').
  Qed.

  Lemma readPkg_cases : forall q,
      (exists n v w, q = (Name.Granular n w, Version.Orig v) /\
         RecNameP n /\ readPkg R' D' q = origW n v w) \/
      (readPkg R' D' q = fromCore q /\
       forall n v w, q = (Name.Granular n w, Version.Orig v) -> ~ RecNameP n).
  Proof.
    intros [[n w | a b c] [v | y]]; cbn [readPkg].
    - destruct (recName R' D' n) eqn:E.
      + left; exists n, v, w; split; [reflexivity |].
        split; [apply recName_spec; exact E | reflexivity].
      + right; split; [reflexivity |].
        intros n' v' w' Eq Hr; injection Eq as <- <- <-.
        apply recName_spec in Hr; congruence.
    - right; split; [reflexivity | intros n' v' w' Eq; discriminate Eq].
    - right; split; [reflexivity | intros n' v' w' Eq; discriminate Eq].
    - right; split; [reflexivity | intros n' v' w' Eq; discriminate Eq].
  Qed.

  Lemma toCore_readPkg : forall q, toCore (readPkg R' D' q) = Some q.
  Proof.
    intro q; destruct (readPkg_cases q) as [(n & v & w & -> & _ & ->)
                                            | [-> _]];
      [reflexivity | apply toCore_fromCore].
  Qed.

  Lemma readPkg_injective : forall q1 q2,
      readPkg R' D' q1 = readPkg R' D' q2 -> q1 = q2.
  Proof.
    intros q1 q2 E; pose proof (toCore_readPkg q1) as H1.
    rewrite E, toCore_readPkg in H1; injection H1 as ->; reflexivity.
  Qed.

  Lemma readPkg_origW : forall n v w, RecNameP n ->
      readPkg R' D' (Name.Granular n w, Version.Orig v) = origW n v w.
  Proof.
    intros n v w H; cbn [readPkg]; rewrite (proj2 (recName_spec n) H).
    reflexivity.
  Qed.

  Lemma readPkg_embed : forall g n v, RecNameP n ->
      readPkg R' D' (embedPkg g (n, v)) = embedPkgW g (n, v).
  Proof. intros; apply readPkg_origW; assumption. Qed.

  Lemma readPkg_inl : forall q m y, readPkg R' D' q = (inl m, y) ->
      exists u w, q = (Name.Granular m w, Version.Orig u) /\
        y = inl (u, w) /\ RecNameP m.
  Proof.
    intros q m y E; destruct (readPkg_cases q) as
      [(n & v & w & -> & Hn & Er) | [Er _]]; rewrite Er in E.
    - unfold origW in E; injection E as <- <-; exists v, w; auto.
    - unfold fromCore in E; discriminate E.
  Qed.

  Lemma readPkg_inr : forall q k y, readPkg R' D' q = (inr k, y) ->
      exists y0, q = (k, y0) /\ y = inr y0.
  Proof.
    intros [k0 y0] k y E; destruct (readPkg_cases (k0, y0)) as
      [(n & v & w & Eq & Hn & Er) | [Er _]]; rewrite Er in E.
    - unfold origW in E; discriminate E.
    - unfold fromCore in E; cbn [fst snd] in E; injection E as <- <-.
      exists y0; auto.
  Qed.

  Lemma isRecInt_spec : forall q, isRecInt R' D' r' q = true <->
      exists n v m y, q = (Name.Intermediate n v m, y) /\ RecIntP n v m.
  Proof.
    intros [[a b | n v m] y]; cbn [isRecInt fst].
    - split; [discriminate | intros (n & v & m & y' & E & _); discriminate E].
    - rewrite recInt_spec; split.
      + intro H; exists n, v, m, y; auto.
      + intros (n' & v' & m' & y' & E & H); injection E as <- <- <- <-.
        exact H.
  Qed.

  Definition Lft : W.Inst := liftAt R' D' r'.

  Lemma mem_realL : forall p, W.PackageSet.In p (W.inst_real Lft) <->
      exists q, C.PackageSet.In q R' /\ isRecInt R' D' r' q = false /\
        p = readPkg R' D' q.
  Proof.
    intro p; unfold Lft, liftAt; cbn [W.inst_real].
    rewrite SOcw.mem_filterMap; unfold readOpt; split.
    - intros [q [Hq E]]; destruct (isRecInt R' D' r' q) eqn:B;
        [discriminate E |]; injection E as <-; exists q; auto.
    - intros [q [Hq [B ->]]]; exists q; rewrite B; auto.
  Qed.

  Lemma mem_depsL : forall d, W.Source.DependencyRel.In d (W.inst_deps Lft) <->
      exists q k ws, C.DependencyRel.In (q, (k, ws)) D' /\
        isRecInt R' D' r' q = false /\
        d = (readPkg R' D' q, tgtW R' D' r' k ws).
  Proof.
    intro d; unfold Lft, liftAt; cbn [W.inst_deps].
    rewrite SOdw.mem_filterMap; unfold liftDep; split.
    - intros [[q [k ws]] [He E]]; cbn [fst snd] in E.
      destruct (isRecInt R' D' r' q) eqn:B; [discriminate E |].
      injection E as <-; exists q, k, ws; auto.
    - intros (q & k & ws & He & B & ->); exists (q, (k, ws)).
      cbn [fst snd]; rewrite B; auto.
  Qed.

  Lemma splitSrc_L : forall q k ws n v m,
      C.DependencyRel.In (q, (k, ws)) D' ->
      splitSrc Lft (readPkg R' D' q, tgtW R' D' r' k ws) = Some (n, v, m) ->
      RecIntP n v m /\ k = Name.Intermediate n v m /\
      (exists w0, q = (Name.Granular n w0, Version.Orig v)) /\
      tgtW R' D' r' k ws = (inl m, fanVS R' D' n v m).
  Proof.
    intros q k ws n v m He H.
    destruct (readPkg_cases q) as [(n0 & v0 & w0 & Eq & Hn0 & Er) | [Er _]];
      rewrite Er in H; [| destruct q; discriminate H].
    unfold origW in H.
    destruct k as [m0 w | n1 v1 m1]; cbn [tgtW] in H |- *.
    - destruct (recName R' D' m0); cbn [splitSrc] in H;
        [| discriminate H].
      unfold Lft, liftAt in H; cbn [W.inst_gran] in H.
      rewrite isSplitb_origsAt in H; discriminate H.
    - destruct (recInt R' D' r' n1 v1 m1) eqn:Ri.
      + cbn [splitSrc] in H; unfold Lft, liftAt in H; cbn [W.inst_gran] in H.
        apply recInt_spec in Ri.
        destruct (W.Reduction.isSplitb granW (fanVS R' D' n1 v1 m1));
          [| discriminate H].
        injection H as <- <- <-.
        destruct Ri as (Hn & Hm & Hx & H1 & Rest).
        destruct (H1 _ _ _ _ He He) as [_ [w1 E1]].
        rewrite Eq in E1; injection E1 as -> _ ->.
        split; [exact (conj Hn (conj Hm (conj Hx (conj H1 Rest)))) |].
        split; [reflexivity | split; [exists w0; exact Eq | reflexivity]].
      + destruct (C.VSet.is_empty ws); cbn [splitSrc] in H;
          [| discriminate H].
        unfold Lft, liftAt in H; cbn [W.inst_gran] in H.
        rewrite isSplitb_emptyW in H; discriminate H.
  Qed.

  Lemma recognisedInt_L : forall n v m,
      recognisedInt Lft n v m = true <-> RecIntP n v m.
  Proof.
    intros n v m; unfold recognisedInt;
      rewrite W.Source.DependencyRel.exists_spec'; split.
    - intros [d [Hd Hb]]; apply mem_depsL in Hd.
      destruct Hd as (q & k & ws & He & _ & ->).
      destruct (splitSrc Lft (readPkg R' D' q, tgtW R' D' r' k ws))
        as [[[n' v'] m'] |] eqn:Es; [| discriminate Hb].
      rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff in Hb.
      destruct Hb as [[-> ->] ->].
      exact (proj1 (splitSrc_L _ _ _ _ _ _ He Es)).
    - intro H; pose proof H as H'.
      destruct H' as (Hn & _ & [q [ws He]] & H1 & _ & _ & _ & Hs).
      destruct (H1 _ _ _ _ He He) as [_ [w0 ->]].
      exists (readPkg R' D' (Name.Granular n w0, Version.Orig v),
              tgtW R' D' r' (Name.Intermediate n v m) ws).
      split; [apply mem_depsL; exists (Name.Granular n w0, Version.Orig v),
                (Name.Intermediate n v m), ws; auto |].
      rewrite readPkg_origW by exact Hn; cbn [tgtW].
      rewrite (proj2 (recInt_spec n v m) H); unfold origW.
      cbn [splitSrc]; unfold Lft, liftAt; cbn [W.inst_gran].
      rewrite (proj2 (W.Reduction.isSplitb_iff _ _) Hs).
      rewrite !NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
  Qed.

  Lemma decodePkg_L : forall q, C.PackageSet.In q R' ->
      decodePkg Lft q = readOpt R' D' r' q.
  Proof.
    intros [[n w | n v m] [v0 | y]] Hq; cbn [decodePkg]; unfold readOpt.
    - cbn [isRecInt fst readPkg].
      destruct (recName R' D' n) eqn:E.
      + rewrite (proj2 (W.PackageSet.mem_spec _ _)); [reflexivity |].
        apply mem_realL; exists (Name.Granular n w, Version.Orig v0).
        split; [exact Hq | split; [reflexivity |]].
        cbn [readPkg]; rewrite E; reflexivity.
      + destruct (W.PackageSet.mem (origW n v0 w) (W.inst_real Lft)) eqn:M;
          [| reflexivity].
        apply W.PackageSet.mem_spec, mem_realL in M.
        destruct M as (q' & _ & _ & Eq).
        symmetry in Eq.
        destruct (readPkg_inl _ _ _ Eq) as (u & w' & _ & _ & Hr).
        apply recName_spec in Hr; congruence.
    - reflexivity.
    - cbn [isRecInt fst readPkg].
      replace (recognisedInt Lft n v m) with (recInt R' D' r' n v m);
        [reflexivity |].
      apply Bool.eq_iff_eq_true; rewrite recognisedInt_L, recInt_spec.
      reflexivity.
    - cbn [isRecInt fst readPkg].
      replace (recognisedInt Lft n v m) with (recInt R' D' r' n v m);
        [reflexivity |].
      apply Bool.eq_iff_eq_true; rewrite recognisedInt_L, recInt_spec.
      reflexivity.
  Qed.

  Lemma mem_decodeL : forall S', C.PackageSet.Subset S' R' ->
      forall p, W.PackageSet.In p (decodeSetW Lft S') <->
      exists q, C.PackageSet.In q S' /\ isRecInt R' D' r' q = false /\
        p = readPkg R' D' q.
  Proof.
    intros S' Hsub p; unfold decodeSetW; rewrite SOcw.mem_filterMap; split.
    - intros [q [Hq E]]; rewrite (decodePkg_L q (Hsub _ Hq)) in E.
      unfold readOpt in E; destruct (isRecInt R' D' r' q) eqn:B;
        [discriminate E |]; injection E as <-; exists q; auto.
    - intros [q [Hq [B ->]]]; exists q; split; [exact Hq |].
      rewrite (decodePkg_L q (Hsub _ Hq)); unfold readOpt; rewrite B.
      reflexivity.
  Qed.

  Lemma mem_decodeParL : forall S' c,
      W.ParentRel.In c (decodeParW Lft S') <->
      exists d y, W.Source.DependencyRel.In d (W.inst_deps Lft) /\
        W.VSet.In y (snd (snd d)) /\
        W.PackageSet.In (fst d) (decodeSetW Lft S') /\
        W.PackageSet.In (fst (snd d), y) (decodeSetW Lft S') /\
        intOK Lft S' d y = true /\ c = ((fst (snd d), y), fst d).
  Proof.
    intros S' c; unfold decodeParW; rewrite SOdq.mem_unionMap; split.
    - intros [d [Hd Hc]]; unfold parentsOf in Hc.
      apply SOvq.mem_filterMap_if in Hc; destruct Hc as [y [Hy [B ->]]].
      rewrite !andb_true_iff, !W.PackageSet.mem_spec in B.
      destruct B as [[B1 B2] B3]; exists d, y; auto 7.
    - intros (d & y & Hd & Hy & B1 & B2 & B3 & ->); exists d; split;
        [exact Hd |].
      unfold parentsOf; apply SOvq.mem_filterMap_if; exists y.
      split; [exact Hy | split; [| reflexivity]].
      rewrite !andb_true_iff, !W.PackageSet.mem_spec; auto.
  Qed.

  Lemma tgtW_rec : forall n v m ws, RecIntP n v m ->
      tgtW R' D' r' (Name.Intermediate n v m) ws = (inl m, fanVS R' D' n v m).
  Proof.
    intros n v m ws H; cbn [tgtW]; rewrite (proj2 (recInt_spec n v m) H).
    reflexivity.
  Qed.

  Lemma splitSrc_rec : forall n v m w0, RecIntP n v m ->
      splitSrc Lft (origW n v w0, (inl m, fanVS R' D' n v m)) =
      Some (n, v, m).
  Proof.
    intros n v m w0 H; unfold origW; cbn [splitSrc]; unfold Lft, liftAt.
    cbn [W.inst_gran].
    destruct H as (_ & _ & _ & _ & _ & _ & _ & Hs).
    rewrite (proj2 (W.Reduction.isSplitb_iff _ _) Hs); reflexivity.
  Qed.

  Lemma splitSrc_origsAt : forall p m w ws,
      splitSrc Lft (p, (inl m, origsAt w ws)) = None.
  Proof.
    intros [[a | a] [[b c] | b]] m w ws; cbn [splitSrc]; try reflexivity.
    unfold Lft, liftAt; cbn [W.inst_gran]; rewrite isSplitb_origsAt.
    reflexivity.
  Qed.

  Lemma splitSrc_inr : forall J p k vs, splitSrc J (p, (inr k, vs)) = None.
  Proof. intros J [[a | a] [[b c] | b]] k vs; reflexivity. Qed.

  Lemma tgtW_inl : forall k ws m vs y,
      tgtW R' D' r' k ws = (inl m, vs) -> W.VSet.In y vs ->
      (exists w, k = Name.Granular m w /\ RecNameP m /\ vs = origsAt w ws) \/
      (exists n v, k = Name.Intermediate n v m /\ RecIntP n v m /\
         vs = fanVS R' D' n v m).
  Proof.
    intros [m0 w | n v m0] ws m vs y E Hy; cbn [tgtW] in E.
    - destruct (recName R' D' m0) eqn:R; [| discriminate E].
      injection E as <- <-; left; exists w; split; [reflexivity |].
      split; [apply recName_spec; exact R | reflexivity].
    - destruct (recInt R' D' r' n v m0) eqn:R.
      + injection E as <- <-; right; exists n, v.
        split; [reflexivity | split; [apply recInt_spec; exact R |
                                       reflexivity]].
      + destruct (C.VSet.is_empty ws); [| discriminate E].
        injection E as <- <-; destruct (W.VSet.empty_spec Hy).
  Qed.

  Lemma mem_encodeL : forall S pi q,
      C.PackageSet.In q (encodeW Lft S pi) ->
      (exists p, W.PackageSet.In p S /\ toCore p = Some q) \/
      (exists n v m w0 u w ws,
         RecIntP n v m /\
         C.DependencyRel.In ((Name.Granular n w0, Version.Orig v),
                             (Name.Intermediate n v m, ws)) D' /\
         W.PackageSet.In (origW n v w0) S /\
         W.VSet.In (inl (u, w)) (fanVS R' D' n v m) /\
         W.PackageSet.In (origW m u w) S /\
         W.ParentRel.In ((inl m, inl (u, w)), origW n v w0) pi /\
         q = (Name.Intermediate n v m, Version.Gran w)).
  Proof.
    intros S pi q H; unfold encodeW in H.
    rewrite C.PackageSet.union_spec, SOe.mem_filterMap, SOdc.mem_unionMap
      in H.
    destruct H as [H | [d [Hd Hq]]]; [left; exact H | right].
    apply mem_depsL in Hd; destruct Hd as (q0 & k & ws & He & _ & ->).
    unfold intermediatesW in Hq.
    destruct (splitSrc Lft (readPkg R' D' q0, tgtW R' D' r' k ws))
      as [[[n v] m] |] eqn:Es; [| destruct (SOvc.empty_in _ Hq)].
    destruct (splitSrc_L _ _ _ _ _ _ He Es) as (Hri & -> & [w0 ->] & Et).
    pose proof Hri as (Hn & _).
    rewrite Et in Hq; cbn [fst snd] in Hq.
    rewrite readPkg_origW in Hq by exact Hn.
    destruct (W.PackageSet.mem (origW n v w0) S) eqn:Hm;
      [| destruct (SOvc.empty_in _ Hq)].
    apply SOvc.mem_filterMap in Hq; destruct Hq as [y [Hy Hf]].
    destruct y as [[u w] | y0]; [| discriminate Hf]; cbv beta iota in Hf.
    match type of Hf with
    | (if ?b then _ else _) = _ => destruct b eqn:B; [| discriminate Hf]
    end.
    injection Hf as <-.
    rewrite andb_true_iff, W.PackageSet.mem_spec, W.ParentRel.mem_spec in B.
    destruct B as [Bm Bp]; apply W.PackageSet.mem_spec in Hm.
    exists n, v, m, w0, u, w, ws; auto 8.
  Qed.

  Lemma encode_left : forall S pi p q, W.PackageSet.In p S ->
      toCore p = Some q -> C.PackageSet.In q (encodeW Lft S pi).
  Proof.
    intros S pi p q Hp Ht; unfold encodeW; apply C.PackageSet.union_spec.
    left; apply SOe.mem_filterMap; exists p; auto.
  Qed.

  Lemma encode_int : forall S pi n v m w0 u w ws,
      RecIntP n v m ->
      C.DependencyRel.In ((Name.Granular n w0, Version.Orig v),
                          (Name.Intermediate n v m, ws)) D' ->
      W.PackageSet.In (origW n v w0) S ->
      W.VSet.In (inl (u, w)) (fanVS R' D' n v m) ->
      W.PackageSet.In (origW m u w) S ->
      W.ParentRel.In ((inl m, inl (u, w)), origW n v w0) pi ->
      C.PackageSet.In (Name.Intermediate n v m, Version.Gran w)
        (encodeW Lft S pi).
  Proof.
    intros S pi n v m w0 u w ws Hri He Hs0 Hy Hmu Hpi.
    pose proof Hri as (Hn & _).
    unfold encodeW; apply C.PackageSet.union_spec; right.
    apply SOdc.mem_unionMap.
    exists (origW n v w0, (inl m, fanVS R' D' n v m)); split.
    - apply mem_depsL; exists (Name.Granular n w0, Version.Orig v),
        (Name.Intermediate n v m), ws.
      split; [exact He | split; [reflexivity |]].
      rewrite readPkg_origW, tgtW_rec by assumption; reflexivity.
    - unfold intermediatesW; rewrite splitSrc_rec by exact Hri.
      cbn [fst snd]; rewrite (proj2 (W.PackageSet.mem_spec _ _) Hs0).
      apply SOvc.mem_filterMap; exists (inl (u, w)); split; [exact Hy |].
      cbv beta iota.
      match goal with
      | |- (if ?b then _ else _) = _ =>
          replace b with true; [reflexivity |]
      end.
      symmetry; apply andb_true_iff; split;
        [apply W.PackageSet.mem_spec; exact Hmu
        | apply W.ParentRel.mem_spec; exact Hpi].
  Qed.

  Theorem lift_sound : forall S pi, W.IsResolution Lft S pi ->
      C.IsResolution (C.MkInst R' D' r') (encodeW Lft S pi).
  Proof.
    intros S pi HW.
    destruct HW as [Wsub Wroot Wcl Wfun Wgran Wps].
    assert (Htc : forall p q, W.PackageSet.In p S -> toCore p = Some q ->
               C.PackageSet.In q R' /\ isRecInt R' D' r' q = false /\
               p = readPkg R' D' q).
    { intros p q Hp Ht; apply Wsub, mem_realL in Hp.
      destruct Hp as (q' & Hq' & B & ->); rewrite toCore_readPkg in Ht.
      injection Ht as <-; auto. }
    constructor; cbn [C.inst_real C.inst_deps C.inst_root].
    - intros q Hq; apply mem_encodeL in Hq.
      destruct Hq as [[p [Hp Ht]] |
                      (n & v & m & w0 & u & w & ws & _ & _ & _ & Hy & _ &
                       _ & ->)].
      + exact (proj1 (Htc _ _ Hp Ht)).
      + apply mem_fanVS in Hy.
        destruct Hy as (u' & w' & E & [Hr _] & _).
        injection E as <- <-; exact Hr.
    - apply (encode_left _ _ (readPkg R' D' r')); [exact Wroot |].
      apply toCore_readPkg.
    - intros q Hq k ws He; apply mem_encodeL in Hq.
      destruct Hq as [[p [Hp Ht]] |
                      (n & v & m & w0 & u & w & ws0 & Hri & He0 & Hs0 & Hy &
                       Hmu & Hpi & ->)].
      + destruct (Htc _ _ Hp Ht) as (Hq & B & ->).
        assert (Hd : W.Source.DependencyRel.In
                       (readPkg R' D' q, tgtW R' D' r' k ws)
                       (W.inst_deps Lft))
          by (apply mem_depsL; exists q, k, ws; auto).
        destruct (tgtW R' D' r' k ws) as [nw vsw] eqn:Et.
        destruct (Wcl _ Hp _ _ Hd) as (y & Hy & Hny & Hpi).
        destruct k as [m w | n v m]; cbn [tgtW] in Et.
        * destruct (recName R' D' m) eqn:Rm; injection Et as <- <-.
          -- apply mem_origsAt in Hy; destruct Hy as (u & -> & Hu).
             exists (Version.Orig u); split; [exact Hu |].
             exact (encode_left _ _ _ _ Hny eq_refl).
          -- apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & Hy0).
             exists y0; split; [exact Hy0 |].
             exact (encode_left _ _ _ _ Hny eq_refl).
        * destruct (recInt R' D' r' n v m) eqn:Ri.
          -- injection Et as <- <-; apply recInt_spec in Ri.
             pose proof Hy as Hy'; apply mem_fanVS in Hy'.
             destruct Hy' as (u & w & -> & Ha & _ & _).
             exists (Version.Gran w); split; [exact (proj2 Ha q ws He) |].
             pose proof Ri as (Hn & _ & _ & H1 & _).
             destruct (H1 _ _ _ _ He He) as [_ [w0 ->]].
             rewrite readPkg_origW in Hp, Hpi by exact Hn.
             exact (encode_int _ _ _ _ _ _ _ _ _ Ri He Hp Hy Hny Hpi).
          -- destruct (C.VSet.is_empty ws) eqn:Em; injection Et as <- <-.
             ++ destruct (W.VSet.empty_spec Hy).
             ++ apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & Hy0).
                exists y0; split; [exact Hy0 |].
                exact (encode_left _ _ _ _ Hny eq_refl).
      + apply mem_fanVS in Hy.
        destruct Hy as (u' & w' & E & Ha & _ & Hall).
        injection E as <- <-.
        pose proof Hri as (_ & _ & _ & _ & _ & HA & _).
        destruct (HA w Ha) as [_ Htg]; rewrite (Htg _ _ He).
        exists (Version.Orig u); split; [exact (Hall _ _ He) |].
        exact (encode_left _ _ _ _ Hmu eq_refl).
    - intros k y1 y2 H1 H2.
      apply mem_encodeL in H1, H2.
      destruct H1 as [[p1 [Hp1 Ht1]] |
                      (n & v & m & w01 & u1 & w1 & ws1 & Hri1 & He1 & Hs1 &
                       Hy1 & Hmu1 & Hpi1 & E1)];
      destruct H2 as [[p2 [Hp2 Ht2]] |
                      (n' & v' & m' & w02 & u2 & w2 & ws2 & Hri2 & He2 & Hs2 &
                       Hy2 & Hmu2 & Hpi2 & E2)].
      + destruct (Htc _ _ Hp1 Ht1) as (Hq1 & _ & ->).
        destruct (Htc _ _ Hp2 Ht2) as (Hq2 & _ & ->).
        destruct (readPkg_cases (k, y1)) as
          [(n1 & v1 & x1 & Eq1 & Hn1 & Er1) | [Er1 Hc1]];
        destruct (readPkg_cases (k, y2)) as
          [(n2 & v2 & x2 & Eq2 & Hn2 & Er2) | [Er2 Hc2]];
          rewrite ?Er1 in Hp1; rewrite ?Er2 in Hp2.
        * assert (n2 = n1 /\ x2 = x1) as [-> ->] by (split; congruence).
          assert (y1 = Version.Orig v1) as -> by congruence.
          assert (y2 = Version.Orig v2) as -> by congruence.
          destruct (V.eq_dec v1 v2) as [-> | Hne]; [reflexivity | exfalso].
          refine (Wgran (inl n1) (inl (v1, x1)) (inl (v2, x1)) Hp1 Hp2 _
                    eq_refl).
          intro E; injection E as E; exact (Hne E).
        * injection Eq1 as -> ->; destruct y2 as [v2 | y2].
          -- exact (False_ind _ (Hc2 _ _ _ eq_refl Hn1)).
          -- exact (False_ind _ (proj1 Hn1 _ _ Hq2)).
        * injection Eq2 as -> ->; destruct y1 as [v1 | y1].
          -- exact (False_ind _ (Hc1 _ _ _ eq_refl Hn2)).
          -- exact (False_ind _ (proj1 Hn2 _ _ Hq1)).
        * unfold fromCore in Hp1, Hp2; cbn [fst snd] in Hp1, Hp2.
          destruct (VersionOT.eq_dec y1 y2) as [-> | Hne];
            [reflexivity | exfalso].
          refine (Wgran (inr k) (inr y1) (inr y2) Hp1 Hp2 _ eq_refl).
          intro E; injection E as E; exact (Hne E).
      + destruct (Htc _ _ Hp1 Ht1) as (_ & B1 & _).
        assert (Hk : k = Name.Intermediate n' v' m') by congruence.
        assert (Hb : isRecInt R' D' r' (k, y1) = true)
          by (apply isRecInt_spec; exists n', v', m', y1;
              rewrite Hk; auto).
        congruence.
      + destruct (Htc _ _ Hp2 Ht2) as (_ & B2 & _).
        assert (Hk : k = Name.Intermediate n v m) by congruence.
        assert (Hb : isRecInt R' D' r' (k, y2) = true)
          by (apply isRecInt_spec; exists n, v, m, y2; rewrite Hk; auto).
        congruence.
      + injection E1 as -> ->.
        assert (n' = n /\ v' = v /\ m' = m /\ y2 = Version.Gran w2)
          as (-> & -> & -> & ->) by (injection E2; auto).
        pose proof Hri1 as (_ & _ & _ & H1 & _).
        destruct (H1 _ _ _ _ He1 He2) as [E _].
        assert (w02 = w01) as -> by congruence.
        pose proof (Wfun _ _ _ _ Hpi1 Hpi2) as E'; congruence.
  Qed.

  Lemma intOK_rec : forall S' n v m w0 u w, RecIntP n v m ->
      intOK Lft S' (origW n v w0, (inl m, fanVS R' D' n v m)) (inl (u, w)) =
      C.PackageSet.mem (Name.Intermediate n v m, Version.Gran w) S'.
  Proof.
    intros; unfold intOK; rewrite splitSrc_rec by assumption; reflexivity.
  Qed.

  Theorem lift_complete : forall S',
      C.IsResolution (C.MkInst R' D' r') S' ->
      W.IsResolution Lft (decodeSetW Lft S') (decodeParW Lft S').
  Proof.
    intros S' HC; destruct HC as [Csub Croot Ccl Cuniq];
      cbn [C.inst_real C.inst_deps C.inst_root] in Csub, Croot, Ccl.
    pose proof (mem_decodeL S' Csub) as HD.
    assert (Hin : forall q, C.PackageSet.In q S' ->
               isRecInt R' D' r' q = false ->
               W.PackageSet.In (readPkg R' D' q) (decodeSetW Lft S'))
      by (intros q Hq B; apply HD; exists q; auto).
    constructor.
    - intros p Hp; apply HD in Hp; destruct Hp as (q & Hq & B & ->).
      apply mem_realL; exists q; auto.
    - change (W.PackageSet.In (readPkg R' D' r') (decodeSetW Lft S')).
      apply Hin; [exact Croot |].
      destruct (isRecInt R' D' r' r') eqn:B; [| reflexivity].
      apply isRecInt_spec in B; destruct B as (n & v & m & y & Er & Hri).
      destruct Hri as (_ & _ & _ & _ & _ & _ & Hr & _).
      rewrite Er in Hr; contradiction Hr; reflexivity.
    - intros p Hp n' vs Hd.
      apply HD in Hp; destruct Hp as (q & Hq & B & ->).
      apply mem_depsL in Hd; destruct Hd as (q' & k & ws & He & B' & E).
      assert (Eq : readPkg R' D' q = readPkg R' D' q') by congruence.
      apply readPkg_injective in Eq; subst q'.
      assert (Et : tgtW R' D' r' k ws = (n', vs)) by congruence.
      destruct (Ccl _ Hq _ _ He) as (z & Hz & Hkz).
      destruct k as [m w | n v m]; cbn [tgtW] in Et.
      + destruct (recName R' D' m) eqn:Rm.
        * injection Et as <- <-; apply recName_spec in Rm.
          destruct z as [u | y0];
            [| exfalso; exact (proj1 Rm w y0 (Csub _ Hkz))].
          exists (inl (u, w)); split; [apply mem_origsAt; exists u; auto |].
          assert (Hmu : W.PackageSet.In (origW m u w) (decodeSetW Lft S')).
          { rewrite <- readPkg_origW by exact Rm.
            apply Hin; [exact Hkz | reflexivity]. }
          split; [exact Hmu |].
          apply mem_decodeParL.
          exists (readPkg R' D' q, (inl m, origsAt w ws)), (inl (u, w)).
          split; [apply mem_depsL; exists q, (Name.Granular m w), ws;
                  cbn [tgtW]; rewrite (proj2 (recName_spec m) Rm); auto |].
          split; [apply mem_origsAt; exists u; auto |].
          split; [apply Hin; assumption |].
          split; [exact Hmu |].
          split; [unfold intOK; rewrite splitSrc_origsAt; reflexivity
                 | reflexivity].
        * injection Et as <- <-.
          exists (inr z); split; [apply mem_carriedVS; exists z; auto |].
          assert (Hr : readPkg R' D' (Name.Granular m w, z) =
                       (inr (Name.Granular m w), inr z))
            by (destruct z; cbn [readPkg]; [rewrite Rm |]; reflexivity).
          assert (Hz' : W.PackageSet.In (inr (Name.Granular m w), inr z)
                          (decodeSetW Lft S'))
            by (rewrite <- Hr; apply Hin; [exact Hkz | reflexivity]).
          split; [exact Hz' |].
          apply mem_decodeParL.
          exists (readPkg R' D' q, (inr (Name.Granular m w), carriedVS ws)),
            (inr z).
          split; [apply mem_depsL; exists q, (Name.Granular m w), ws;
                  cbn [tgtW]; rewrite Rm; auto |].
          split; [apply mem_carriedVS; exists z; auto |].
          split; [apply Hin; assumption |].
          split; [exact Hz' |].
          split; [unfold intOK; rewrite splitSrc_inr; reflexivity
                 | reflexivity].
      + destruct (recInt R' D' r' n v m) eqn:Ri.
        * injection Et as <- <-; apply recInt_spec in Ri.
          pose proof Ri as (Hn & Hm & _ & H1 & HI2 & HA & _ & _).
          destruct (H1 _ _ _ _ He He) as [_ [w0 Eq0]]; subst q.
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
          destruct z1 as [u | y1];
            [| exfalso; exact (proj1 Hm w y1 (Csub _ Hkz1))].
          assert (Hy : W.VSet.In (inl (u, w)) (fanVS R' D' n v m)).
          { apply mem_fanVS; exists u, w; split; [reflexivity |].
            split; [exact Ha |].
            split; [exists (Name.Granular m w), ws1; auto |].
            intros k' ws' He'; pose proof (Htg _ _ He') as Ek'; subst k'.
            destruct (Ccl _ Hkz _ _ He') as (z' & Hz' & Hkz').
            rewrite (Cuniq _ _ _ Hkz' Hkz1) in Hz'; exact Hz'. }
          exists (inl (u, w)); split; [exact Hy |].
          assert (Hmu : W.PackageSet.In (origW m u w) (decodeSetW Lft S')).
          { rewrite <- readPkg_origW by exact Hm.
            apply Hin; [exact Hkz1 | reflexivity]. }
          split; [exact Hmu |].
          apply mem_decodeParL.
          exists (readPkg R' D' (Name.Granular n w0, Version.Orig v),
                  (inl m, fanVS R' D' n v m)), (inl (u, w)).
          split; [apply mem_depsL;
                  exists (Name.Granular n w0, Version.Orig v),
                    (Name.Intermediate n v m), ws;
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
             exists (inr z); split; [apply mem_carriedVS; exists z; auto |].
             assert (Hz' : W.PackageSet.In (inr (Name.Intermediate n v m),
                                            inr z) (decodeSetW Lft S')).
             { change (inr (Name.Intermediate n v m), inr z) with
                 (readPkg R' D' (Name.Intermediate n v m, z)).
               apply Hin; [exact Hkz | cbn [isRecInt fst]; exact Ri]. }
             split; [exact Hz' |].
             apply mem_decodeParL.
             exists (readPkg R' D' q,
                     (inr (Name.Intermediate n v m), carriedVS ws)), (inr z).
             split; [apply mem_depsL; exists q, (Name.Intermediate n v m), ws;
                     cbn [tgtW]; rewrite Ri, Em; auto |].
             split; [apply mem_carriedVS; exists z; auto |].
             split; [apply Hin; assumption |].
             split; [exact Hz' |].
             split; [unfold intOK; rewrite splitSrc_inr; reflexivity
                    | reflexivity].
    - intros n' y1 y2 p H1 H2.
      apply mem_decodeParL in H1, H2.
      destruct H1 as (d1 & x1 & Hd1 & Hx1 & Hp1 & Hn1 & Hi1 & E1).
      destruct H2 as (d2 & x2 & Hd2 & Hx2 & Hp2 & Hn2 & Hi2 & E2).
      apply mem_depsL in Hd1, Hd2.
      destruct Hd1 as (q1 & k1 & ws1 & He1 & _ & ->).
      destruct Hd2 as (q2 & k2 & ws2 & He2 & _ & ->).
      destruct (tgtW R' D' r' k1 ws1) as [t1 vs1] eqn:Et1.
      destruct (tgtW R' D' r' k2 ws2) as [t2 vs2] eqn:Et2.
      cbn [fst snd] in *.
      injection E1 as En1 Ey1 Ep1; injection E2 as En2 Ey2 Ep2.
      subst n' y1 y2 p.
      apply readPkg_injective in Ep2; subst q2 t2.
      apply HD in Hn1, Hn2.
      destruct Hn1 as (c1 & Hc1 & _ & Er1).
      destruct Hn2 as (c2 & Hc2 & _ & Er2).
      destruct t1 as [m | k0].
      + symmetry in Er1, Er2; apply readPkg_inl in Er1, Er2.
        destruct Er1 as (u1 & w1 & -> & -> & Hm).
        destruct Er2 as (u2 & w2 & -> & -> & _).
        destruct (tgtW_inl _ _ _ _ _ Et1 Hx1) as
          [(wa & -> & _ & ->) | (na & va & -> & Ra & ->)];
        destruct (tgtW_inl _ _ _ _ _ Et2 Hx2) as
          [(wb & -> & _ & ->) | (nb & vb & -> & Rb & ->)].
        * assert (Some wa = Some wb) as Ew
            by exact (proj2 Hm _ _ _ _ _ _ _ He1 He2 eq_refl eq_refl).
          apply mem_origsAt in Hx1, Hx2.
          destruct Hx1 as (u1' & E1 & _), Hx2 as (u2' & E2 & _).
          assert (w1 = wa) by congruence; assert (w2 = wb) by congruence.
          subst w1 w2; injection Ew as <-.
          assert (Version.Orig u1 = Version.Orig u2) as Eu
            by exact (Cuniq _ _ _ Hc1 Hc2).
          congruence.
        * pose proof Rb as (_ & _ & _ & H1 & _).
          destruct (H1 _ _ _ _ He2 He2) as [_ [w0 Eq0]].
          assert (Some (m, Some wa) = Some (m, None)) as Es.
          { change (slotOf q1 (Name.Granular m wa) = Some (m, None)).
            exfalso.
            assert (Hs : slotOf q1 (Name.Intermediate nb vb m) =
                         Some (m, None))
              by (rewrite Eq0; apply slotOf_own).
            pose proof (proj2 Hm _ _ _ _ _ _ _ He1 He2 eq_refl Hs) as C1.
            discriminate C1. }
          discriminate Es.
        * pose proof Ra as (_ & _ & _ & H1 & _).
          destruct (H1 _ _ _ _ He1 He1) as [_ [w0 Eq0]].
          assert (Hs : slotOf q1 (Name.Intermediate na va m) =
                       Some (m, None))
            by (rewrite Eq0; apply slotOf_own).
          pose proof (proj2 Hm _ _ _ _ _ _ _ He1 He2 Hs eq_refl) as C1.
          discriminate C1.
        * pose proof Ra as (_ & _ & _ & H1a & _).
          pose proof Rb as (_ & _ & _ & H1b & _).
          destruct (H1a _ _ _ _ He1 He1) as [_ [w0 Eq0]].
          destruct (H1b _ _ _ _ He2 He2) as [_ [w0' Eq0']].
          assert (nb = na /\ vb = va) as [-> ->] by (split; congruence).
          subst q1.
          rewrite readPkg_origW in Hi1, Hi2 by exact (proj1 Ra).
          rewrite intOK_rec in Hi1, Hi2 by exact Ra.
          apply C.PackageSet.mem_spec in Hi1, Hi2.
          assert (Version.Gran w1 = Version.Gran w2) as Ew
            by exact (Cuniq _ _ _ Hi1 Hi2).
          injection Ew as <-.
          assert (Version.Orig u1 = Version.Orig u2) as Eu
            by exact (Cuniq _ _ _ Hc1 Hc2).
          congruence.
      + symmetry in Er1, Er2; apply readPkg_inr in Er1, Er2.
        destruct Er1 as (y01 & -> & ->), Er2 as (y02 & -> & ->).
        rewrite (Cuniq _ _ _ Hc1 Hc2); reflexivity.
    - intros n' y1 y2 H1 H2 Hne Hg.
      apply HD in H1, H2.
      destruct H1 as (c1 & Hc1 & _ & Er1), H2 as (c2 & Hc2 & _ & Er2).
      change (granW y1 = granW y2) in Hg.
      destruct n' as [m | k0].
      + symmetry in Er1, Er2; apply readPkg_inl in Er1, Er2.
        destruct Er1 as (u1 & w1 & -> & -> & _).
        destruct Er2 as (u2 & w2 & -> & -> & _).
        cbn [granW] in Hg; injection Hg as <-.
        assert (Version.Orig u1 = Version.Orig u2) as Eu
          by exact (Cuniq _ _ _ Hc1 Hc2).
        apply Hne; congruence.
      + symmetry in Er1, Er2; apply readPkg_inr in Er1, Er2.
        destruct Er1 as (y01 & -> & ->), Er2 as (y02 & -> & ->).
        apply Hne; rewrite (Cuniq _ _ _ Hc1 Hc2); reflexivity.
    - intros c p H; apply mem_decodeParL in H.
      destruct H as (d & y & _ & _ & Hp & Hc & _ & E).
      injection E as -> ->; split; assumption.
  Qed.

  End Lift.
  Section RoundTrip.
  Variable I : CN.Inst.
  Hypothesis Hfun : CN.Source.FunctionalInName (CN.inst_deps I).

  Lemma mem_embedVS : forall vs y,
      C.VSet.In y (embedVS vs) <->
      exists u, CN.VSet.In u vs /\ y = Version.Orig u.
  Proof. intros; apply SOvcv.mem_map. Qed.

  Lemma mem_gransOfVS : forall g vs y,
      C.VSet.In y (gransOfVS g vs) <->
      exists u, CN.VSet.In u vs /\ y = Version.Gran (g u).
  Proof. intros; apply SOvcv.mem_map. Qed.

  Lemma red_edge : forall q k ws,
      C.DependencyRel.In (q, (k, ws)) (reduceDeps I) ->
      (exists n v m vs u, q = embedPkg (CN.inst_gran I) (n, v) /\
         CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
         IsDirect (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
         k = Name.Granular m (CN.inst_gran I u) /\ ws = embedVS vs) \/
      (exists n v m vs, q = embedPkg (CN.inst_gran I) (n, v) /\
         CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
         IsSplit (CN.inst_gran I) vs /\ k = Name.Intermediate n v m /\
         ws = gransOfVS (CN.inst_gran I) vs) \/
      (exists n v m vs u,
         q = (Name.Intermediate n v m, Version.Gran (CN.inst_gran I u)) /\
         CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
         IsSplit (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
         k = Name.Granular m (CN.inst_gran I u) /\
         ws = embedVS (filterGran (CN.inst_gran I) u vs)) \/
      (exists n v m, q = embedPkg (CN.inst_gran I) (n, v) /\
         CN.Source.DependencyRel.In ((n, v), (m, CN.VSet.empty))
           (CN.inst_deps I) /\
         k = Name.Intermediate n v m /\ ws = C.VSet.empty).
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
      C.PackageSet.In (Name.Intermediate n v m, y) (reduceReal I) ->
      exists vs u,
        CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
        IsSplit (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
        y = Version.Gran (CN.inst_gran I u).
  Proof.
    intros n v m y H; apply mem_reduceReal in H.
    inversion H as [| n' v' m' vs u HD Hs Hu]; subst; exists vs, u; auto.
  Qed.

  Lemma no_gran_gran : forall m w y,
      ~ C.PackageSet.In (Name.Granular m w, Version.Gran y) (reduceReal I).
  Proof.
    intros m w y H; apply mem_reduceReal in H; inversion H.
  Qed.

  Lemma recName_reduce : forall m, RecNameP (reduceReal I) (reduceDeps I) m.
  Proof.
    intro m; split; [exact (no_gran_gran m) |].
    assert (Hcl : forall q k ws s,
        C.DependencyRel.In (q, (k, ws)) (reduceDeps I) ->
        slotOf q k = Some (m, s) ->
        (exists n v vs, q = embedPkg (CN.inst_gran I) (n, v) /\
           CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
           ((exists u, IsDirect (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
               s = Some (CN.inst_gran I u)) \/
            ((IsSplit (CN.inst_gran I) vs \/ vs = CN.VSet.empty) /\
             s = None))) \/
        (exists n v w, q = (Name.Intermediate n v m, Version.Gran w) /\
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
      C.DependencyRel.In (q, (Name.Intermediate n v m, ws)) (reduceDeps I) ->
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
      C.DependencyRel.In ((Name.Intermediate n v m, Version.Gran w), (k, ws))
        (reduceDeps I) ->
      exists vs u,
        CN.Source.DependencyRel.In ((n, v), (m, vs)) (CN.inst_deps I) /\
        IsSplit (CN.inst_gran I) vs /\ CN.VSet.In u vs /\
        w = CN.inst_gran I u /\ k = Name.Granular m (CN.inst_gran I u) /\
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
      fanVS (reduceReal I) (reduceDeps I) n v m =
      embedVSW (CN.inst_gran I) vs.
  Proof.
    intros n v m vs HD Hs; apply W.VSet.ext; intro y.
    rewrite mem_fanVS, mem_embedVSW; split.
    - intros (u & w & -> & [Hr _] & [k [ws [He Hu]]] & _).
      apply from_int in He.
      destruct He as (vs' & u' & HD' & _ & Hu' & -> & -> & ->).
      rewrite (Hfun _ _ _ _ HD' HD) in Hu.
      apply mem_embedVS in Hu; destruct Hu as (u0 & Hu0 & E).
      injection E as <-; apply mem_filterGran in Hu0.
      destruct Hu0 as [Hu0 Hg]; exists u; rewrite Hg; auto.
    - intros (u & Hu & ->); exists u, (CN.inst_gran I u).
      split; [reflexivity |].
      split; [split |].
      + apply mem_reduceReal; exact (PkgIntermediate _ _ _ _ _ _ _ _ HD Hs Hu).
      + intros q ws He; apply into_int in He.
        destruct He as [_ [(vs' & HD' & _ & ->) | [HD' _]]].
        * rewrite (Hfun _ _ _ _ HD' HD); apply mem_gransOfVS.
          exists u; auto.
        * rewrite <- (Hfun _ _ _ _ HD' HD) in Hu.
          destruct (CN.VSet.empty_spec Hu).
      + split.
        * exists (Name.Granular m (CN.inst_gran I u)),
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
      RecIntP (reduceReal I) (reduceDeps I)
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
            split; [reflexivity | exists (CN.inst_gran I v); reflexivity] |].
    split; [intros u Hu; apply int_real in Hu;
            destruct Hu as (vs0 & u0 & _ & _ & _ & E); discriminate E |].
    split; [| split; [unfold embedPkg; cbn [fst]; discriminate |]].
    - intros w [Hr _]; apply int_real in Hr.
      destruct Hr as (vs' & u & HD' & Hs' & Hu & E); injection E as ->.
      split.
      + exists (Name.Granular m (CN.inst_gran I u)),
          (embedVS (filterGran (CN.inst_gran I) u vs')).
        apply mem_reduceDeps, EdgeSplitFanout; assumption.
      + intros k ws He; apply from_int in He.
        destruct He as (vs'' & u' & _ & _ & _ & Eg & -> & _).
        rewrite Eg; reflexivity.
    - rewrite (fanVS_reduce n v m vs HD Hs); apply isSplit_embedVSW; exact Hs.
  Qed.

  Lemma not_recInt_empty : forall n v m,
      CN.Source.DependencyRel.In ((n, v), (m, CN.VSet.empty))
        (CN.inst_deps I) ->
      ~ RecIntP (reduceReal I) (reduceDeps I)
          (embedPkg (CN.inst_gran I) (CN.inst_root I)) n v m.
  Proof.
    intros n v m HD (_ & _ & _ & _ & _ & _ & _ & Hs).
    destruct Hs as [y [_ [Hy _]]]; apply mem_fanVS in Hy.
    destruct Hy as (u & w & _ & [Hr _] & _).
    apply int_real in Hr; destruct Hr as (vs & u' & HD' & Hs' & Hu' & _).
    rewrite (Hfun _ _ _ _ HD' HD) in Hu'.
    destruct (CN.VSet.empty_spec Hu').
  Qed.

  Lemma origsAt_embedVS : forall vs u,
      IsDirect (CN.inst_gran I) vs -> CN.VSet.In u vs ->
      origsAt (CN.inst_gran I u) (embedVS vs) =
      embedVSW (CN.inst_gran I) vs.
  Proof.
    intros vs u Hd Hu; apply W.VSet.ext; intro y.
    rewrite mem_origsAt, mem_embedVSW; split.
    - intros (u' & -> & Hu'); apply mem_embedVS in Hu'.
      destruct Hu' as (u'' & Hu'' & E); injection E as <-.
      exists u'; rewrite (Hd u' u Hu'' Hu); auto.
    - intros (u' & Hu' & ->); exists u'; rewrite (Hd u' u Hu' Hu).
      split; [reflexivity | apply mem_embedVS; exists u'; auto].
  Qed.

  Lemma embedVSW_empty : forall g,
      W.VSet.empty = embedVSW g CN.VSet.empty.
  Proof.
    intro g; apply W.VSet.ext; intro y; rewrite mem_embedVSW; split;
      [intro Hy; destruct (W.VSet.empty_spec Hy)
      | intros (u & Hu & _); destruct (CN.VSet.empty_spec Hu)].
  Qed.

  Theorem lift_round_trip_at :
      liftAt (reduceReal I) (reduceDeps I)
        (embedPkg (CN.inst_gran I) (CN.inst_root I)) = embedW I.
  Proof.
    unfold embedW, liftAt; f_equal.
    - apply W.PackageSet.ext; intro p.
      change (W.PackageSet.In p
                (W.inst_real (Lft (reduceReal I) (reduceDeps I)
                   (embedPkg (CN.inst_gran I) (CN.inst_root I)))) <->
              W.PackageSet.In p
                (SOp.map (embedPkgW (CN.inst_gran I)) (CN.inst_real I))).
      rewrite mem_realL, SOp.mem_map; split.
      + intros (q & Hq & B & ->).
        pose proof Hq as Hq'; apply mem_reduceReal in Hq'.
        destruct Hq' as [n v Hnv | n v m vs u HD Hs Hu].
        * exists (n, v); split; [exact Hnv |].
          rewrite readPkg_origW by apply recName_reduce; reflexivity.
        * exfalso; cbn [isRecInt fst] in B.
          rewrite (proj2 (recInt_spec _ _ _ _ _ _)
                     (recInt_reduce _ _ _ _ HD Hs)) in B.
          discriminate B.
      + intros [[n v] [Hnv ->]].
        exists (embedPkg (CN.inst_gran I) (n, v)); split;
          [apply mem_reduceReal, PkgEmbed; exact Hnv |].
        split; [reflexivity |].
        rewrite readPkg_embed by apply recName_reduce.
        reflexivity.
    - apply W.Source.DependencyRel.ext; intro d.
      change (W.Source.DependencyRel.In d
                (W.inst_deps (Lft (reduceReal I) (reduceDeps I)
                   (embedPkg (CN.inst_gran I) (CN.inst_root I)))) <->
              W.Source.DependencyRel.In d
                (SOd.map (embedDepW (CN.inst_gran I)) (CN.inst_deps I))).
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
          cbn [tgtW]; rewrite (proj2 (recName_spec _ _ m)
                                 (recName_reduce m)).
          rewrite origsAt_embedVS by assumption; reflexivity.
        * exists ((n, v), (m, vs)); split; [exact HD |].
          rewrite readPkg_embed by apply recName_reduce.
          rewrite tgtW_rec by exact (recInt_reduce _ _ _ _ HD Hsp).
          rewrite (fanVS_reduce _ _ _ _ HD Hsp); reflexivity.
        * exfalso; cbn [isRecInt fst] in B.
          rewrite (proj2 (recInt_spec _ _ _ _ _ _)
                     (recInt_reduce _ _ _ _ HD Hsp)) in B.
          discriminate B.
        * exists ((n, v), (m, CN.VSet.empty)); split; [exact HD |].
          rewrite readPkg_embed by apply recName_reduce.
          cbn [tgtW].
          destruct (recInt (reduceReal I) (reduceDeps I)
                     (embedPkg (CN.inst_gran I) (CN.inst_root I)) n v m)
            eqn:Ri.
          { exfalso; apply recInt_spec in Ri.
            exact (not_recInt_empty _ _ _ HD Ri). }
          rewrite (proj2 (C.VSet.is_empty_iff _) eq_refl).
          rewrite (embedVSW_empty (CN.inst_gran I)); reflexivity.
      + intros [[[n v] [m vs]] [HD ->]].
        destruct (CN.VSet.is_empty vs) eqn:Em.
        * apply CN.VSet.is_empty_iff in Em; subst vs.
          exists (embedPkg (CN.inst_gran I) (n, v)), (Name.Intermediate n v m),
            C.VSet.empty.
          split; [apply mem_reduceDeps, EdgeEmpty; exact HD |].
          split; [reflexivity |].
          rewrite readPkg_embed by apply recName_reduce.
          cbn [tgtW].
          destruct (recInt (reduceReal I) (reduceDeps I)
                     (embedPkg (CN.inst_gran I) (CN.inst_root I)) n v m)
            eqn:Ri.
          { exfalso; apply recInt_spec in Ri.
            exact (not_recInt_empty _ _ _ HD Ri). }
          rewrite (proj2 (C.VSet.is_empty_iff _) eq_refl).
          rewrite (embedVSW_empty (CN.inst_gran I)); reflexivity.
        * destruct (CN.VSet.choose_nonempty _ Em) as [u Hu].
          destruct (isSplitb (CN.inst_gran I) vs) eqn:Hs.
          -- apply isSplitb_iff in Hs.
             exists (embedPkg (CN.inst_gran I) (n, v)),
               (Name.Intermediate n v m),
               (gransOfVS (CN.inst_gran I) vs).
             split; [apply mem_reduceDeps, EdgeSplitEntry; assumption |].
             split; [reflexivity |].
             rewrite readPkg_embed by apply recName_reduce.
             rewrite tgtW_rec by exact (recInt_reduce _ _ _ _ HD Hs).
             rewrite (fanVS_reduce _ _ _ _ HD Hs); reflexivity.
          -- apply isSplitb_false_iff in Hs.
             exists (embedPkg (CN.inst_gran I) (n, v)),
               (Name.Granular m (CN.inst_gran I u)),
               (embedVS vs).
             split; [apply mem_reduceDeps, EdgeDirect; assumption |].
             split; [reflexivity |].
             rewrite readPkg_embed by apply recName_reduce.
             cbn [tgtW]; rewrite (proj2 (recName_spec _ _ m)
                                    (recName_reduce m)).
             rewrite origsAt_embedVS by assumption; reflexivity.
    - unfold embedPkg, embedPkgW.
      rewrite readPkg_origW by apply recName_reduce; reflexivity.
  Qed.
  End RoundTrip.
  (* Correct on every core instance: neither Liftable nor the input is
     needed. *)
  Theorem lift_correct_all : forall x I',
      Sound (lift x I') I' /\ Complete (lift x I') I'.
  Proof.
    intros x [R' D' r']; split.
    - intros S pi H; exact (lift_sound R' D' r' S pi H).
    - intros S' H; exact (lift_complete R' D' r' S' H).
  Qed.

  Theorem lift_round_trip : forall I, CN.AsLift.RoundTripHyp I ->
      lift (CN.AsLift.liftInput I) (CN.AsReduction.reduce I) =
      embedW (CN.AsLift.normalForm I).
  Proof. intros I H; exact (lift_round_trip_at I H). Qed.

  Theorem embedW_correct : forall I, CN.AsLift.RoundTripHyp I ->
      Sound (embedW I) (CN.AsReduction.reduce I) /\
      Complete (embedW I) (CN.AsReduction.reduce I).
  Proof.
    intros I H; change (embedW I) with (embedW (CN.AsLift.normalForm I)).
    rewrite <- (lift_round_trip I H); apply lift_correct_all.
  Qed.

  (* The lift creates no mixed package: every package it has, and every
     package its dependencies name, has a core package. *)
  Theorem lift_canonical : forall x I',
      (forall p, W.PackageSet.In p (W.inst_real (lift x I')) ->
         toCore p <> None) /\
      (forall p n vs y,
         W.Source.DependencyRel.In (p, (n, vs)) (W.inst_deps (lift x I')) ->
         W.VSet.In y vs -> toCore p <> None /\ toCore (n, y) <> None).
  Proof.
    intros x [R' D' r']; split.
    - intros p Hp; destruct (proj1 (mem_realL R' D' r' p) Hp)
        as (q & _ & _ & ->).
      rewrite toCore_readPkg; discriminate.
    - intros p n vs y Hd Hy.
      destruct (proj1 (mem_depsL R' D' r' _) Hd) as (q & k & ws & _ & _ & E).
      injection E as -> Et.
      split; [rewrite toCore_readPkg; discriminate |].
      destruct k as [m w | a b m]; cbn [tgtW] in Et.
      + destruct (recName R' D' m); injection Et as -> ->.
        * apply mem_origsAt in Hy; destruct Hy as (u & -> & _).
          discriminate.
        * apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & _).
          discriminate.
      + destruct (recInt R' D' r' a b m).
        * injection Et as -> ->; apply mem_fanVS in Hy.
          destruct Hy as (u & w & -> & _); discriminate.
        * destruct (C.VSet.is_empty ws); injection Et as -> ->.
          -- destruct (W.VSet.empty_spec Hy).
          -- apply mem_carriedVS in Hy; destruct Hy as (y0 & -> & _).
             discriminate.
  Qed.

  Module AsCarryingLift <: S.IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip : forall I, CN.AsLift.RoundTripHyp I ->
        lift (CN.AsLift.liftInput I) (CN.AsReduction.reduce I) =
        embedW (CN.AsLift.normalForm I) := lift_round_trip.

    Definition StructuralHyp (_ : CN.AsLift.LiftInput) (_ : C.Inst) : Prop :=
      True.
    Definition structural_hyp_reduce (I : CN.Inst)
        (_ : CN.AsReduction.SoundnessHyp I)
        (_ : CN.AsReduction.CompletenessHyp I)
        (_ : CN.AsLift.RoundTripHyp I) :
        StructuralHyp (CN.AsLift.liftInput I) (CN.AsReduction.reduce I) :=
      Logic.I.

    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ _; apply lift_correct_all. Qed.
  End AsCarryingLift.
End StructuralCarryConcurrent.

Module NatCarry := StructuralCarryConcurrent Nat_as_OT Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on the first design's instance outside its
   StructuralHyp. *)
Module Examples.
  Module T := NatCarry.
  Module S := T.S.
  Module CN := S.CN.
  Module R := CN.Reduction.
  Module C := R.Reduced.
  Module W := S.W.

  Definition g (v : nat) : nat := v / 10.

  Definition e (n v : nat) : C.Package.t := R.embedPkg g (n, v).
  Definition i (n v m w : nat) : C.Package.t :=
    (R.Name.Intermediate n v m, R.Version.Gran w).
  Definition gn (m w : nat) : R.Name.t := R.Name.Granular m w.
  Definition orv (l : list nat) : C.VSet.t :=
    C.VSet.ofList (map R.Version.Orig l).
  Definition grv (l : list nat) : C.VSet.t :=
    C.VSet.ofList (map R.Version.Gran l).
  Definition sv (l : list nat) : CN.VSet.t := CN.VSet.ofList l.

  (* W packages and version sets. *)
  Definition o (n v w : nat) : W.Package.t := S.origW n v w.
  Definition cr (q : C.Package.t) : W.Package.t := S.fromCore q.
  Definition ov (l : list (nat * nat)) : W.VSet.t :=
    W.VSet.ofList (map inl l).
  Definition cv (l : list R.Version.t) : W.VSet.t := W.VSet.ofList (map inr l).

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : R.Version.t) : bool :=
    match R.Version.compare v w with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  Definition wNameEq (n m : S.NW.t) : bool :=
    match S.NW.compare n m with Eq => true | _ => false end.
  Definition wVerEq (v w : S.VW.t) : bool :=
    match S.VW.compare v w with Eq => true | _ => false end.
  Definition wPkgEq (p q : W.Package.t) : bool :=
    wNameEq (fst p) (fst q) && wVerEq (snd p) (snd q).
  Definition granEq (a b : S.GW.t) : bool :=
    match S.GW.compare a b with Eq => true | _ => false end.

  (* Concurrent's resolution conditions on W, by membership alone. *)
  Definition wOK (J : W.Inst) (Sl : list W.Package.t)
      (Pl : list (W.Package.t * W.Package.t)) : bool :=
    let SS := W.PackageSet.ofList Sl in
    let PP := W.ParentRel.ofList Pl in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    W.PackageSet.mem (W.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) ||
        existsb (fun q => wNameEq n (fst q) && W.VSet.mem (snd q) vs &&
                  W.ParentRel.mem (q, p) PP) Sl)
      (W.Source.DependencyRel.elements (W.inst_deps J)) &&
    forallb (fun c => forallb (fun c' =>
        negb (wNameEq (fst (fst c)) (fst (fst c')) && wPkgEq (snd c) (snd c'))
        || wVerEq (snd (fst c)) (snd (fst c'))) Pl) Pl &&
    forallb (fun p => forallb (fun q =>
        negb (wNameEq (fst p) (fst q)) || wVerEq (snd p) (snd q) ||
        negb (granEq (W.inst_gran J (snd p)) (W.inst_gran J (snd q))))
      Sl) Sl &&
    forallb (fun c => W.PackageSet.mem (fst c) SS &&
                      W.PackageSet.mem (snd c) SS) Pl.

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.Source.DependencyRel.equal (W.inst_deps I) (W.inst_deps J) &&
    wPkgEq (W.inst_root I) (W.inst_root J).

  Definition mkConc Rl Dl r : CN.Inst :=
    CN.MkInst (CN.PackageSet.ofList Rl) (CN.Source.DependencyRel.ofList Dl)
      g r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.Source.DependencyRel.ofList Dl)
      S.granW r.

  Definition encodeL (J : W.Inst) Sl Pl : list C.Package.t :=
    C.PackageSet.elements
      (S.encodeW J (W.PackageSet.ofList Sl) (W.ParentRel.ofList Pl)).
  Definition decodeOK (J : W.Inst) (Sl' : list C.Package.t) Sl Pl : bool :=
    W.PackageSet.equal (S.decodeSetW J (C.PackageSet.ofList Sl'))
      (W.PackageSet.ofList Sl) &&
    W.ParentRel.equal (S.decodeParW J (C.PackageSet.ofList Sl'))
      (W.ParentRel.ofList Pl).

  Definition L (I' : C.Inst) : W.Inst := T.lift (g, (0, 0)) I'.

  (* (a) A reduction: (1,10) needs 2 at 10 or 20, of two granularities,
     so through intermediates.  The lift is the embedding.  Each side has
     a resolution per branch; the cross one is excluded on both. *)
  Definition Ia := mkConc [(1, 10); (2, 10); (2, 20)]
    [((1, 10), (2, sv [10; 20]))] (1, 10).
  Definition A := R.reduce Ia.
  Example a_lift : sameW (L A) (S.embedW Ia) = true.
  Proof. reflexivity. Qed.
  Example a_w_10 :
    wOK (L A) [o 1 10 1; o 2 10 1] [(o 2 10 1, o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example a_w_both : wOK (L A) [o 1 10 1; o 2 10 1; o 2 20 2]
    [(o 2 10 1, o 1 10 1); (o 2 20 2, o 1 10 1)] = false.
  Proof. reflexivity. Qed.
  Example a_core_10 : coreOK A [e 1 10; i 1 10 2 1; e 2 10] = true.
  Proof. reflexivity. Qed.
  Example a_core_cross : coreOK A [e 1 10; i 1 10 2 1; e 2 20] = false.
  Proof. reflexivity. Qed.
  Example a_encode : encodeL (L A) [o 1 10 1; o 2 10 1]
    [(o 2 10 1, o 1 10 1)] = C.PackageSet.elements
      (C.PackageSet.ofList [e 1 10; i 1 10 2 1; e 2 10]).
  Proof. reflexivity. Qed.
  Example a_decode : decodeOK (L A) [e 1 10; i 1 10 2 1; e 2 10]
    [o 1 10 1; o 2 10 1] [(o 2 10 1, o 1 10 1)] = true.
  Proof. reflexivity. Qed.

  (* (b) No intermediate: (1,10) needs granular name (2, 2) at 20 or 30.
     Both names are read as original; 30 keeps granularity 2 in W.  Both
     sides have {(1,10), (2,20)}. *)
  Definition B := mkCore [e 1 10; e 2 20]
    [(e 1 10, (gn 2 2, orv [20; 30]))] (e 1 10).
  Example b_lift : sameW (L B)
    (mkW [o 1 10 1; o 2 20 2]
       [(o 1 10 1, (inl 2, ov [(20, 2); (30, 2)]))] (o 1 10 1)) = true.
  Proof. reflexivity. Qed.
  Example b_core : coreOK B [e 1 10; e 2 20] = true.
  Proof. reflexivity. Qed.
  Example b_w : wOK (L B) [o 1 10 1; o 2 20 2] [(o 2 20 2, o 1 10 1)]
    = true.
  Proof. reflexivity. Qed.
  Example b_decode : decodeOK (L B) [e 1 10; e 2 20]
    [o 1 10 1; o 2 20 2] [(o 2 20 2, o 1 10 1)] = true.
  Proof. reflexivity. Qed.

  (* (c) An intermediate with an extra edge: the one at granularity 1
     also admits only 11.  The intermediates are still read as the
     reduction's, and carry 11 at 1 and 20 at 2.  The core has
     {(1,10), i1, (2,11)}, not {(1,10), i1, (2,10)}; W the same. *)
  Definition Cc := mkCore
    [e 1 10; i 1 10 2 1; i 1 10 2 2; e 2 10; e 2 11; e 2 20]
    [(e 1 10, (R.Name.Intermediate 1 10 2, grv [1; 2]));
     (i 1 10 2 1, (gn 2 1, orv [10; 11]));
     (i 1 10 2 1, (gn 2 1, orv [11]));
     (i 1 10 2 2, (gn 2 2, orv [20]))] (e 1 10).
  Example c_lift : sameW (L Cc)
    (mkW [o 1 10 1; o 2 10 1; o 2 11 1; o 2 20 2]
       [(o 1 10 1, (inl 2, ov [(11, 1); (20, 2)]))] (o 1 10 1)) = true.
  Proof. reflexivity. Qed.
  Example c_core_11 : coreOK Cc [e 1 10; i 1 10 2 1; e 2 11] = true.
  Proof. reflexivity. Qed.
  Example c_core_10 : coreOK Cc [e 1 10; i 1 10 2 1; e 2 10] = false.
  Proof. reflexivity. Qed.
  Example c_w_11 :
    wOK (L Cc) [o 1 10 1; o 2 11 1] [(o 2 11 1, o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example c_w_10 :
    wOK (L Cc) [o 1 10 1; o 2 10 1] [(o 2 10 1, o 1 10 1)] = false.
  Proof. reflexivity. Qed.
  Example c_encode : encodeL (L Cc) [o 1 10 1; o 2 11 1]
    [(o 2 11 1, o 1 10 1)] = C.PackageSet.elements
      (C.PackageSet.ofList [e 1 10; i 1 10 2 1; e 2 11]).
  Proof. reflexivity. Qed.

  (* (d) Intermediates the reduction never makes: the one at
     granularity 2 has no edge, so choosing it needs no version of 2.
     They are carried, with the root's edge into them and their edges.
     The core has {(1,10), i2}; so does W, read back. *)
  Definition Dd := mkCore [e 1 10; i 1 10 2 1; i 1 10 2 2; e 2 10]
    [(e 1 10, (R.Name.Intermediate 1 10 2, grv [1; 2]));
     (i 1 10 2 1, (gn 2 1, orv [10]))] (e 1 10).
  Example d_lift : sameW (L Dd)
    (mkW [o 1 10 1; cr (i 1 10 2 1); cr (i 1 10 2 2); o 2 10 1]
       [(o 1 10 1, (inr (R.Name.Intermediate 1 10 2),
                    cv [R.Version.Gran 1; R.Version.Gran 2]));
        (cr (i 1 10 2 1), (inl 2, ov [(10, 1)]))] (o 1 10 1)) = true.
  Proof. reflexivity. Qed.
  Example d_core : coreOK Dd [e 1 10; i 1 10 2 2] = true.
  Proof. reflexivity. Qed.
  Example d_w : wOK (L Dd) [o 1 10 1; cr (i 1 10 2 2)]
    [(cr (i 1 10 2 2), o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example d_decode : decodeOK (L Dd) [e 1 10; i 1 10 2 2]
    [o 1 10 1; cr (i 1 10 2 2)] [(cr (i 1 10 2 2), o 1 10 1)] = true.
  Proof. reflexivity. Qed.

  (* (h) The first design's instance outside its StructuralHyp: (1,10)
     needs name 2 at two granularities.  It fills two slots for 2, so 2
     is carried, as two names; 1 is still read as original.  Both sides
     have {(1,10), (2,10), (2,20)}. *)
  Definition H := mkCore [e 1 10; e 2 10; e 2 20]
    [(e 1 10, (gn 2 1, orv [10])); (e 1 10, (gn 2 2, orv [20]))] (e 1 10).
  Example h_lift : sameW (L H)
    (mkW [o 1 10 1; cr (e 2 10); cr (e 2 20)]
       [(o 1 10 1, (inr (gn 2 1), cv [R.Version.Orig 10]));
        (o 1 10 1, (inr (gn 2 2), cv [R.Version.Orig 20]))] (o 1 10 1))
    = true.
  Proof. reflexivity. Qed.
  Example h_core : coreOK H [e 1 10; e 2 10; e 2 20] = true.
  Proof. reflexivity. Qed.
  Example h_w : wOK (L H) [o 1 10 1; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10 1); (cr (e 2 20), o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example h_encode : encodeL (L H) [o 1 10 1; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10 1); (cr (e 2 20), o 1 10 1)] =
    C.PackageSet.elements (C.PackageSet.ofList [e 1 10; e 2 10; e 2 20]).
  Proof. reflexivity. Qed.
  Example h_decode : decodeOK (L H) [e 1 10; e 2 10; e 2 20]
    [o 1 10 1; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10 1); (cr (e 2 20), o 1 10 1)] = true.
  Proof. reflexivity. Qed.
End Examples.
