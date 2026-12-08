From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core Feature ConcurrentFeature
  CarryConcurrentFeature.
Import ListNotations.

Module StructuralCarryConcurrentFeature (N V F G : UsualOrderedType).
  Module S := CarryConcurrentFeature N V F G.
  Import S.
  Import CF.Reduction.
  Module GEqb := UOTEqb G.
  Module CPF := UOTCompareFacts C.Package.
  Module NmEqb := UOTEqb CF.Reduction.NameOT.

  Module SOcw := SetOps C.Package W.Package C.PackageSet W.PackageSet.
  Module SOcs := SetOps C.Package W.Feature.PackageF C.PackageSet
    W.Feature.SupportRel.
  Module SOvx := SetOps V VW C.VSet W.VSet.
  Module SOeF := SetOps C.DependencyElt W.Feature.ParameterisedDependencyElt
    C.DependencyRel W.Feature.ParameterisedDependencyRel.
  Module SOeA := SetOps C.DependencyElt W.Feature.AdditionalDependencyElt
    C.DependencyRel W.Feature.AdditionalDependencyRel.

  Definition isInter (h : Name.t) : bool :=
    match h with
    | Name.GranularOrig _ _ | Name.GranularFeaturePackage _ _ _ => false
    | _ => true
    end.

  Definition granOf (n : N.t) (h : Name.t) : option G.t :=
    match h with
    | Name.GranularOrig n' w => if NEqb.eqb n n' then Some w else None
    | Name.GranularFeaturePackage n' _ w =>
        if NEqb.eqb n n' then Some w else None
    | _ => None
    end.

  Definition sameGran (o1 o2 : option G.t) : bool :=
    match o1, o2 with Some w1, Some w2 => GEqb.eqb w1 w2 | _, _ => true end.

  Definition famOf (h : Name.t) : option (N.t * V.t * N.t) :=
    match h with
    | Name.Intermediate n v m => Some (n, v, m)
    | Name.IntermediateF n v m _ => Some (n, v, m)
    | Name.IntermediateA n v _ m _ => Some (n, v, m)
    | _ => None
    end.

  Definition famIs (h : Name.t) (n : N.t) (v : V.t) (m : N.t) : bool :=
    match famOf h with
    | Some (n', v', m') => NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
    | None => false
    end.

  (* Equalities by compare: the eq_dec of a pair over Name casts through
     an opaque proof, so it does not compute. *)
  Definition pkEqb (p q : C.Package.t) : bool :=
    match C.Package.compare p q with Eq => true | _ => false end.

  Lemma pkEqb_true_iff : forall p q, pkEqb p q = true <-> p = q.
  Proof.
    intros p q; unfold pkEqb; split.
    - intro H; destruct (C.Package.compare p q) eqn:E; try discriminate H.
      apply CPF.compare_eq_iff; exact E.
    - intro E; subst q.
      assert (H : C.Package.compare p p = Eq)
        by (apply CPF.compare_eq_iff; reflexivity).
      rewrite H; reflexivity.
  Qed.

  Lemma pkEqb_refl : forall p, pkEqb p p = true.
  Proof. intro p; apply pkEqb_true_iff; reflexivity. Qed.

  Definition depEqb (h : Name.t) (ws : C.VSet.t) (e : C.Dependee.t) : bool :=
    NmEqb.eqb h (fst e) && C.VSet.equal ws (snd e).

  Section Recognise.
    Variable g : V.t -> G.t.
    Variable I' : C.Inst.

    Definition realb (q : C.Package.t) : bool :=
      C.PackageSet.mem q (C.inst_real I').

    Definition edgesFrom (q : C.Package.t) (P : Name.t -> C.VSet.t -> bool)
        : bool :=
      C.DependencyRel.for_all (fun '(q', (h, ws)) =>
          negb (pkEqb q' q) || P h ws) (C.inst_deps I').

    Definition go (n : N.t) (v : V.t) : C.Package.t :=
      (Name.GranularOrig n (g v), v).
    Definition gfp (n : N.t) (f : F.t) (v : V.t) : C.Package.t :=
      (Name.GranularFeaturePackage n f (g v), v).

    (* A name is recognised when its packages are originals at g, with
       edges only into intermediates, and no package has edges into two of
       its granules. *)
    Definition nameGood (n : N.t) : bool :=
      C.PackageSet.for_all (fun q =>
          match q with
          | (Name.GranularOrig n' w, v) =>
              negb (NEqb.eqb n n') ||
              (GEqb.eqb w (g v) && edgesFrom q (fun h _ => isInter h))
          | _ => true
          end) (C.inst_real I') &&
      C.DependencyRel.for_all (fun '(q, (h1, _)) =>
          negb (realb q) ||
          edgesFrom q (fun h2 _ => sameGran (granOf n h1) (granOf n h2)))
        (C.inst_deps I').

    Definition gfpEdge (n : N.t) (w : G.t) (v : V.t) (h : Name.t)
        (ws : C.VSet.t) : bool :=
      match h with
      | Name.GranularOrig n' w' =>
          NEqb.eqb n n' && GEqb.eqb w w' && C.VSet.mem v ws
      | Name.GranularFeaturePackage _ _ _ => false
      | _ => true
      end.

    Definition isGFP (n : N.t) (f : F.t) (w : G.t) (h : Name.t) : bool :=
      match h with
      | Name.GranularFeaturePackage n' f' w' =>
          NEqb.eqb n n' && FEqb.eqb f f' && GEqb.eqb w w'
      | _ => false
      end.

    (* A feature package is recognised when its name is, it is at g, it
       has its support edge, and its other edges go to intermediates. *)
    Definition gfpGood (n : N.t) (f : F.t) (w : G.t) : bool :=
      nameGood n && negb (isGFP n f w (fst (C.inst_root I'))) &&
      C.PackageSet.for_all (fun q =>
          negb (isGFP n f w (fst q)) ||
          (GEqb.eqb w (g (snd q)) &&
           C.DependencyRel.mem (q, (Name.GranularOrig n w, singVS (snd q)))
             (C.inst_deps I') &&
           edgesFrom q (gfpEdge n w (snd q)))) (C.inst_real I').

    (* An edge that gives a dependency of the family (n, v, m): from the
       original or one of its feature packages, to the intermediate or a
       feature intermediate. *)
    Definition keyF (n : N.t) (v : V.t) (m : N.t) (e : C.DependencyElt.t) :
        bool :=
      let '(q, (h, _)) := e in
      pkEqb q (go n v) &&
      match h with
      | Name.Intermediate _ _ _ | Name.IntermediateF _ _ _ _ => famIs h n v m
      | _ => false
      end.

    Definition keyA (n : N.t) (v : V.t) (m : N.t) (e : C.DependencyElt.t) :
        bool :=
      let '(q, (h, _)) := e in
      match h with
      | Name.Intermediate _ _ _ =>
          match fst q with
          | Name.GranularFeaturePackage _ f _ =>
              pkEqb q (gfp n f v) && famIs h n v m
          | _ => false
          end
      | Name.IntermediateA _ _ f _ _ =>
          pkEqb q (gfp n f v) && famIs h n v m
      | _ => false
      end.

    Definition allowedIn (n : N.t) (v : V.t) (m : N.t) (q : C.Package.t)
        (h : Name.t) : bool :=
      match h with
      | Name.Intermediate _ _ _ =>
          pkEqb q (go n v) ||
          match q with
          | (Name.GranularFeaturePackage _ f _, _) =>
              pkEqb q (gfp n f v) && gfpGood n f (g v)
          | (Name.IntermediateF _ _ _ _, _)
          | (Name.IntermediateA _ _ _ _ _, _) => famIs (fst q) n v m
          | _ => false
          end
      | Name.IntermediateF _ _ _ _ => pkEqb q (go n v)
      | Name.IntermediateA _ _ f _ _ =>
          pkEqb q (gfp n f v) && gfpGood n f (g v)
      | _ => false
      end.

    Definition hasE4 (n : N.t) (v : V.t) (m : N.t) (f : F.t) : bool :=
      C.DependencyRel.exists_ (fun '(q, (h, _)) =>
          pkEqb q (go n v) && NmEqb.eqb h (Name.IntermediateF n v m f))
        (C.inst_deps I').

    Definition hasE9 (n : N.t) (v : V.t) (f : F.t) (m : N.t) (f' : F.t) :
        bool :=
      C.DependencyRel.exists_ (fun '(q, (h, _)) =>
          pkEqb q (gfp n f v) &&
          NmEqb.eqb h (Name.IntermediateA n v f m f'))
        (C.inst_deps I').

    (* The family's packages have exactly the reduction's edges. *)
    Definition pkgOK (n : N.t) (v : V.t) (m : N.t) (q : C.Package.t) : bool :=
      let u := snd q in
      let e3 := (Name.GranularOrig m (g u), singVS u) in
      match fst q with
      | Name.Intermediate _ _ _ =>
          C.DependencyRel.mem (q, e3) (C.inst_deps I') &&
          edgesFrom q (fun h ws => depEqb h ws e3)
      | Name.IntermediateF _ _ _ f =>
          let e5 := (Name.GranularFeaturePackage m f (g u), singVS u) in
          let e6 := (Name.Intermediate n v m, singVS u) in
          C.DependencyRel.mem (q, e5) (C.inst_deps I') &&
          C.DependencyRel.mem (q, e6) (C.inst_deps I') &&
          edgesFrom q (fun h ws => depEqb h ws e5 || depEqb h ws e6)
          && gfpGood m f (g u) && hasE4 n v m f
      | Name.IntermediateA _ _ f _ f' =>
          let e10 := (Name.GranularFeaturePackage m f' (g u), singVS u) in
          let e11 := (Name.Intermediate n v m, singVS u) in
          C.DependencyRel.mem (q, e10) (C.inst_deps I') &&
          C.DependencyRel.mem (q, e11) (C.inst_deps I') &&
          edgesFrom q (fun h ws => depEqb h ws e10 || depEqb h ws e11)
          && gfpGood m f' (g u) && hasE9 n v f m f'
      | _ => true
      end.

    (* A family is recognised when both names are, it has a dependency,
       every edge into it comes from its depender, every version of a
       dependency has its intermediates, and every package of it has
       exactly the reduction's edges. *)
    Definition famGood (n : N.t) (v : V.t) (m : N.t) : bool :=
      nameGood n && nameGood m &&
      C.DependencyRel.exists_ (fun e => keyF n v m e || keyA n v m e)
        (C.inst_deps I') &&
      C.DependencyRel.for_all (fun '(q, (h, _)) =>
          negb (realb q) || negb (famIs h n v m) || allowedIn n v m q h)
        (C.inst_deps I') &&
      C.DependencyRel.for_all (fun e =>
          negb (keyF n v m e || keyA n v m e) ||
          let '(_, (h, ws)) := e in
          C.VSet.for_all (fun u =>
            realb (Name.Intermediate n v m, u) && realb (h, u)) ws)
        (C.inst_deps I') &&
      C.PackageSet.for_all (fun q =>
          negb (famIs (fst q) n v m) || pkgOK n v m q) (C.inst_real I') &&
      negb (famIs (fst (C.inst_root I')) n v m).

    Definition famGoodOf (h : Name.t) : bool :=
      match famOf h with Some (n, v, m) => famGood n v m | None => false end.

    Definition isGoodGFP (q : C.Package.t) : bool :=
      match q with
      | (Name.GranularFeaturePackage n f w, _) => gfpGood n f w
      | _ => false
      end.

    (* What the lift keeps as a package: every granular original, and every
       other package it does not recognise. *)
    Definition keptL (q : C.Package.t) : bool :=
      match fst q with
      | Name.GranularOrig _ _ => true
      | Name.GranularFeaturePackage _ _ _ => negb (isGoodGFP q)
      | h => negb (famGoodOf h)
      end.

    Definition fromL (q : C.Package.t) : W.Package.t :=
      match q with
      | (Name.GranularOrig n w, v) =>
          if nameGood n then (inl n, inl (v, w)) else (inr (fst q), inr v)
      | (h, u) => (inr h, inr u)
      end.

    Definition liftReal : W.PackageSet.t :=
      SOcw.filterMap (fun q => if keptL q then Some (fromL q) else None)
        (C.inst_real I').

    Definition liftSupport : W.Feature.SupportRel.t :=
      SOcs.filterMap (fun q =>
          match q with
          | (Name.GranularFeaturePackage n f w, v) =>
              if gfpGood n f w then Some ((inl n, inl (v, w)), f) else None
          | _ => None
          end) (C.inst_real I').

    Definition VSW (ws : C.VSet.t) : W.VSet.t :=
      SOvx.map (fun u => inl (u, g u)) ws.

    Definition mkRF (q : C.Package.t) (n : N.t) (v : V.t) (m : N.t)
        (ws : C.VSet.t) : option W.Feature.ParameterisedDependencyElt.t :=
      if pkEqb q (go n v) && famGood n v m
      then Some ((inl n, inl (v, g v)),
                 (inl m, (VSW ws,
                   embedFS (Lifting.gatherF (C.inst_deps I') q n v m ws))))
      else None.

    Definition recF (e : C.DependencyElt.t) :
        option W.Feature.ParameterisedDependencyElt.t :=
      match e with
      | (q, (Name.Intermediate n v m, ws)) => mkRF q n v m ws
      | (q, (Name.IntermediateF n v m _, ws)) => mkRF q n v m ws
      | _ => None
      end.

    Definition mkRA (q : C.Package.t) (n : N.t) (v : V.t) (f : F.t)
        (m : N.t) (ws : C.VSet.t) :
        option W.Feature.AdditionalDependencyElt.t :=
      if pkEqb q (gfp n f v) && famGood n v m
      then Some (((inl n, inl (v, g v)), f),
                 (inl m, (VSW ws,
                   embedFS (Lifting.gatherA (C.inst_deps I') q n v f m ws))))
      else None.

    Definition recA (e : C.DependencyElt.t) :
        option W.Feature.AdditionalDependencyElt.t :=
      match e with
      | (q, (Name.Intermediate n v m, ws)) =>
          match fst q with
          | Name.GranularFeaturePackage _ f _ => mkRA q n v f m ws
          | _ => None
          end
      | (q, (Name.IntermediateA n v f m _, ws)) => mkRA q n v f m ws
      | _ => None
      end.

    (* Edges the recognised structure stands for: into or out of a
       recognised family, and a recognised feature package's edge to its
       own original. *)
    Definition absorbed (e : C.DependencyElt.t) : bool :=
      let '(q, (h, _)) := e in
      famGoodOf h || famGoodOf (fst q) ||
      match q, h with
      | (Name.GranularFeaturePackage n f w, _), Name.GranularOrig n' w' =>
          gfpGood n f w && NEqb.eqb n n' && GEqb.eqb w w'
      | _, _ => false
      end.

    Definition VW1 (w : G.t) (ws : C.VSet.t) : W.VSet.t :=
      SOvx.map (fun u => inl (u, w)) ws.
    Definition inrV (ws : C.VSet.t) : W.VSet.t := SOvx.map inr ws.

    (* A carried edge's target: a recognised original, a recognised feature
       of one, or a carried name. *)
    Definition tgt (h : Name.t) (ws : C.VSet.t) :
        NW.t * (W.VSet.t * W.Feature.FSet.t) :=
      match h with
      | Name.GranularOrig m w =>
          if nameGood m then (inl m, (VW1 w ws, W.Feature.FSet.empty))
          else (inr h, (inrV ws, W.Feature.FSet.empty))
      | Name.GranularFeaturePackage m f w =>
          if gfpGood m f w
          then (inl m, (VW1 w ws, W.Feature.FSet.singleton f))
          else (inr h, (inrV ws, W.Feature.FSet.empty))
      | _ => (inr h, (inrV ws, W.Feature.FSet.empty))
      end.

    Definition carF (e : C.DependencyElt.t) :
        option W.Feature.ParameterisedDependencyElt.t :=
      let '(q, (h, ws)) := e in
      if realb q && negb (absorbed e) && negb (isGoodGFP q)
      then Some (fromL q, tgt h ws) else None.

    Definition carA (e : C.DependencyElt.t) :
        option W.Feature.AdditionalDependencyElt.t :=
      let '(q, (h, ws)) := e in
      match q with
      | (Name.GranularFeaturePackage n f w, v) =>
          if realb q && negb (absorbed e) && gfpGood n f w
          then Some (((inl n, inl (v, w)), f), tgt h ws) else None
      | _ => None
      end.

    Definition liftDepsF : W.Feature.ParameterisedDependencyRel.t :=
      W.Feature.ParameterisedDependencyRel.union
        (SOeF.filterMap recF (C.inst_deps I'))
        (SOeF.filterMap carF (C.inst_deps I')).

    Definition liftDepsA : W.Feature.AdditionalDependencyRel.t :=
      W.Feature.AdditionalDependencyRel.union
        (SOeA.filterMap recA (C.inst_deps I'))
        (SOeA.filterMap carA (C.inst_deps I')).
  End Recognise.

  Definition lift (x : CF.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    W.MkInst (liftReal (fst x) I') (liftSupport (fst x) I')
      (liftDepsF (fst x) I') (liftDepsA (fst x) I') granW
      (fromL (fst x) I' (C.inst_root I')).

  (* The core root's own feature packages are not real: the reduction's
     soundness hypothesis, read on the core. *)
  Definition StructuralHyp (x : CF.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    forall n w v f, C.inst_root I' = (Name.GranularOrig n w, v) ->
      ~ C.PackageSet.In (Name.GranularFeaturePackage n f w, v)
          (C.inst_real I').

  Lemma famIs_spec : forall h n v m,
      famIs h n v m = true <-> famOf h = Some (n, v, m).
  Proof.
    intros [n' w | n' f w | n' v' m' | n' v' m' f | n' v' f m' f'] n v m;
      cbn [famIs famOf]; try (split; intro H; discriminate H);
      rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff;
      (split; [intros [[-> ->] ->]; reflexivity
              | intro H; injection H as -> -> ->; auto]).
  Qed.

  Lemma isGFP_spec : forall n f w h,
      isGFP n f w h = true <-> h = Name.GranularFeaturePackage n f w.
  Proof.
    intros n f w [n' w' | n' f' w' | a b c | a b c d | a b c d e];
      cbn [isGFP]; try (split; intro H; discriminate H).
    rewrite !andb_true_iff, NEqb.eqb_true_iff, FEqb.eqb_true_iff,
      GEqb.eqb_true_iff.
    split; [intros [[-> ->] ->]; reflexivity
           | intro H; injection H as -> -> ->; auto].
  Qed.

  Lemma depEqb_spec : forall h ws e, depEqb h ws e = true <-> (h, ws) = e.
  Proof.
    intros h ws [h' ws']; unfold depEqb; cbn [fst snd].
    rewrite andb_true_iff, NmEqb.eqb_true_iff, C.VSet.equal_spec.
    split.
    - intros [-> E]; apply C.VSet.eq_leibniz in E; subst; reflexivity.
    - intro E; injection E as -> ->; split; reflexivity.
  Qed.

  Section Specs.
    Variable g : V.t -> G.t.
    Variable I' : C.Inst.

    Lemma realb_spec : forall q,
        realb I' q = true <-> C.PackageSet.In q (C.inst_real I').
    Proof. intro q; apply C.PackageSet.mem_spec. Qed.

    Lemma edgesFrom_spec : forall q P, edgesFrom I' q P = true <->
        forall h ws, C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
          P h ws = true.
    Proof.
      intros q P; unfold edgesFrom; rewrite C.DependencyRel.for_all_spec'.
      split.
      - intros H h ws Hd; specialize (H _ Hd); cbn beta iota in H.
        rewrite pkEqb_refl in H; exact H.
      - intros H [q' [h ws]] Hd; cbn beta iota.
        destruct (pkEqb q' q) eqn:E; [| reflexivity].
        apply pkEqb_true_iff in E; subst q'; exact (H _ _ Hd).
    Qed.

    Definition NameGood (n : N.t) : Prop :=
      (forall w v, C.PackageSet.In (Name.GranularOrig n w, v)
                     (C.inst_real I') ->
         w = g v /\
         forall h ws, C.DependencyRel.In ((Name.GranularOrig n w, v), (h, ws))
                        (C.inst_deps I') -> isInter h = true) /\
      (forall q h1 ws1 h2 ws2, C.PackageSet.In q (C.inst_real I') ->
         C.DependencyRel.In (q, (h1, ws1)) (C.inst_deps I') ->
         C.DependencyRel.In (q, (h2, ws2)) (C.inst_deps I') ->
         sameGran (granOf n h1) (granOf n h2) = true).

    Lemma nameGood_spec : forall n, nameGood g I' n = true <-> NameGood n.
    Proof.
      intro n; unfold nameGood, NameGood.
      rewrite andb_true_iff, C.PackageSet.for_all_spec',
        C.DependencyRel.for_all_spec'.
      split; intros [H1 H2]; split.
      - intros w v Hq; specialize (H1 _ Hq); cbn beta iota in H1.
        rewrite NEqb.eqb_refl in H1; cbn [negb orb] in H1.
        apply andb_true_iff in H1; destruct H1 as [Hw He].
        apply GEqb.eqb_true_iff in Hw; split; [exact Hw |].
        exact (proj1 (edgesFrom_spec _ _) He).
      - intros q h1 ws1 h2 ws2 Hq Hd1 Hd2; specialize (H2 _ Hd1).
        cbn beta iota in H2; rewrite (proj2 (realb_spec q) Hq) in H2.
        cbn [negb orb] in H2.
        exact (proj1 (edgesFrom_spec _ _) H2 h2 ws2 Hd2).
      - intros [[n' w | n' f w | a b c | a b c d | a b c d e] v] Hq;
          cbn beta iota; try reflexivity.
        destruct (NEqb.eqb n n') eqn:E; [| reflexivity].
        apply NEqb.eqb_true_iff in E; subst n'.
        destruct (H1 _ _ Hq) as [Hw He]; subst w.
        rewrite GEqb.eqb_refl; cbn [negb orb andb].
        apply edgesFrom_spec; exact He.
      - intros [q [h1 ws1]] Hd; cbn beta iota.
        destruct (realb I' q) eqn:Hr; [| reflexivity].
        apply realb_spec in Hr; cbn [negb orb]; apply edgesFrom_spec.
        intros h2 ws2 Hd2; exact (H2 _ _ _ _ _ Hr Hd Hd2).
    Qed.

    Definition GfpGood (n : N.t) (f : F.t) (w : G.t) : Prop :=
      NameGood n /\
      (forall v, C.inst_root I' <> (Name.GranularFeaturePackage n f w, v)) /\
      (forall v, C.PackageSet.In (Name.GranularFeaturePackage n f w, v)
                   (C.inst_real I') ->
         w = g v /\
         C.DependencyRel.In ((Name.GranularFeaturePackage n f w, v),
           (Name.GranularOrig n w, singVS v)) (C.inst_deps I') /\
         forall h ws, C.DependencyRel.In
           ((Name.GranularFeaturePackage n f w, v), (h, ws)) (C.inst_deps I')
           -> gfpEdge n w v h ws = true).

    Lemma gfpGood_spec : forall n f w, gfpGood g I' n f w = true <->
        GfpGood n f w.
    Proof.
      intros n f w; unfold gfpGood, GfpGood.
      rewrite !andb_true_iff, negb_true_iff, nameGood_spec,
        C.PackageSet.for_all_spec'.
      split.
      - intros [[Hn Hr] H]; split; [exact Hn |]; split.
        + intros v E; rewrite E in Hr; cbn [fst] in Hr.
          rewrite (proj2 (isGFP_spec _ _ _ _) eq_refl) in Hr.
          discriminate Hr.
        + intros v Hq; specialize (H _ Hq); cbn [fst snd] in H.
          rewrite (proj2 (isGFP_spec _ _ _ _) eq_refl) in H.
          cbn [negb orb] in H; rewrite !andb_true_iff in H.
          destruct H as [[Hw He1] He].
          apply GEqb.eqb_true_iff in Hw; split; [exact Hw |].
          split; [apply C.DependencyRel.mem_spec; exact He1 |].
          exact (proj1 (edgesFrom_spec _ _) He).
      - intros [Hn [Hr H]]; split; [split; [exact Hn |] |].
        + destruct (isGFP n f w (fst (C.inst_root I'))) eqn:E;
            [| reflexivity].
          apply isGFP_spec in E; exfalso.
          apply (Hr (snd (C.inst_root I'))).
          destruct (C.inst_root I') as [h v]; cbn [fst snd] in *.
          subst h; reflexivity.
        + intros [h v] Hq; cbn [fst snd].
          destruct (isGFP n f w h) eqn:E; [| reflexivity].
          apply isGFP_spec in E; subst h.
          destruct (H _ Hq) as [Hw [He1 He]]; subst w; cbn [negb orb].
          apply andb_true_iff; split; [apply andb_true_iff; split |].
          * apply GEqb.eqb_refl.
          * apply C.DependencyRel.mem_spec; exact He1.
          * apply edgesFrom_spec; exact He.
    Qed.

    Lemma keyF_spec : forall n v m e, keyF g n v m e = true <->
        exists ws, e = (go g n v, (Name.Intermediate n v m, ws)) \/
          exists f, e = (go g n v, (Name.IntermediateF n v m f, ws)).
    Proof.
      intros n v m [q [h ws]]; unfold keyF; cbn beta iota.
      destruct h as [a b | a b c | a b c | a b c f | a b c d e];
        try (split; [intro H; apply andb_true_iff in H; destruct H as [_ H];
                     discriminate H
                    | intros [ws' [E | [f E]]]; discriminate E]);
        rewrite andb_true_iff, pkEqb_true_iff, famIs_spec; cbn [famOf].
      - split.
        + intros [-> E]; injection E as -> -> ->; exists ws; left; auto.
        + intros [ws' [E | [f E]]]; inversion E; subst; auto.
      - split.
        + intros [-> E]; injection E as -> -> ->; exists ws; right.
          exists f; auto.
        + intros [ws' [E | [f' E]]]; inversion E; subst; auto.
    Qed.

    Lemma keyA_spec : forall n v m e, keyA g n v m e = true <->
        exists ws f, e = (gfp g n f v, (Name.Intermediate n v m, ws)) \/
          exists f', e = (gfp g n f v, (Name.IntermediateA n v f m f', ws)).
    Proof.
      intros n v m [q [h ws]]; unfold keyA; cbn beta iota.
      destruct h as [a b | a b c | a b c | a b c f0 | a b f c f'].
      - split; [intro H; discriminate H |].
        intros (ws' & f & [E | [f' E]]); discriminate E.
      - split; [intro H; discriminate H |].
        intros (ws' & f & [E | [f' E]]); discriminate E.
      - destruct q as [[a0 b0 | n0 f w | a0 b0 c0 | a0 b0 c0 d0 | a0 b0 c0 d0 e0]
                       u]; cbn [fst];
          try (split; [intro H; discriminate H |];
               intros (ws' & f' & [E | [f'' E]]); unfold gfp in E;
               discriminate E).
        rewrite andb_true_iff, pkEqb_true_iff, famIs_spec; cbn [famOf].
        split.
        + intros [E E']; injection E' as -> -> ->; exists ws, f; left.
          rewrite E; reflexivity.
        + intros (ws' & f' & [E | [f'' E]]); unfold gfp in E;
            inversion E; subst; split; reflexivity.
      - split; [intro H; discriminate H |].
        intros (ws' & f & [E | [f' E]]); discriminate E.
      - rewrite andb_true_iff, pkEqb_true_iff, famIs_spec; cbn [famOf].
        split.
        + intros [E E']; injection E' as -> -> ->; exists ws, f; right.
          exists f'; rewrite E; reflexivity.
        + intros (ws' & f0 & [E | [f'' E]]); unfold gfp in E;
            inversion E; subst; split; reflexivity.
    Qed.
  End Specs.
End StructuralCarryConcurrentFeature.

Module NatCarryLift := StructuralCarryConcurrentFeature Nat_as_OT Nat_as_OT
  BoolOT Nat_as_OT.

(* Before any proof: the lift on reductions, on core instances with no
   intermediate, and on ones that use intermediates or originals in ways
   the reduction never does. *)
Module Examples.
  Module L := NatCarryLift.
  Module S := NatCarryLift.S.
  Module CF := S.CF.
  Module R := S.CF.Reduction.
  Module C := R.Reduced.
  Module Ft := S.CF.Feature.
  Module W := S.W.
  Module WF := S.W.Feature.

  Definition g0 (_ : nat) : nat := 0.
  Definition o (n v : nat) : C.Package.t := (R.Name.GranularOrig n 0, v).
  Definition fp (n : nat) (f : bool) (v : nat) : C.Package.t :=
    (R.Name.GranularFeaturePackage n f 0, v).
  Definition it (n v m u : nat) : C.Package.t :=
    (R.Name.Intermediate n v m, u).
  Definition itF (n v m : nat) (f : bool) (u : nat) : C.Package.t :=
    (R.Name.IntermediateF n v m f, u).
  Definition cvs (l : list nat) : C.VSet.t := C.VSet.ofList l.
  Definition vs (l : list nat) : CF.VSet.t := CF.VSet.ofList l.
  Definition fs (l : list bool) : Ft.FSet.t := Ft.FSet.ofList l.
  Definition wo (n v : nat) : W.Package.t := (inl n, inl (v, 0)).
  Definition wc (q : C.Package.t) : W.Package.t := (inr (fst q), inr (snd q)).

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, ws))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) ws) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  (* W's resolution conditions, likewise, on sets. *)
  Definition peq (p q : W.Package.t) : bool :=
    match W.Package.compare p q with Eq => true | _ => false end.
  Definition nweq (a b : S.NW.t) : bool :=
    match S.NW.compare a b with Eq => true | _ => false end.
  Definition vweq (a b : S.VW.t) : bool :=
    match S.VW.compare a b with Eq => true | _ => false end.
  Definition gweq (a b : S.GW.t) : bool :=
    match S.GW.compare a b with Eq => true | _ => false end.

  Definition wOK (J : W.Inst) (x : W.AsReduction.Resolution) : bool :=
    let Sl := WF.FeaturedSet.elements (fst x) in
    let Pl := W.ParentRel.elements (snd x) in
    let inS p := existsb (fun '(q, _) => peq p q) Sl in
    let chosen p a vs0 fs0 :=
      existsb (fun y =>
        existsb (fun '(q, fl) => peq q (a, y) && WF.FSet.subset fs0 fl) Sl &&
        existsb (fun '(c, d) => peq c (a, y) && peq d p) Pl)
        (W.VSet.elements vs0) in
    forallb (fun '(p, _) => W.PackageSet.mem p (W.inst_real J)) Sl &&
    WF.FeaturedSet.mem (W.inst_root J, WF.FSet.empty) (fst x) &&
    forallb (fun '(p, _) => forallb (fun '((p', (a, (vs0, fs0)))) =>
        negb (peq p p') || chosen p a vs0 fs0)
      (WF.ParameterisedDependencyRel.elements (W.inst_depsF J))) Sl &&
    forallb (fun '(p, fl) => forallb (fun f =>
        forallb (fun '(((p', f'), (a, (vs0, fs0)))) =>
          negb (peq p p' && Bool.eqb f f') || chosen p a vs0 fs0)
        (WF.AdditionalDependencyRel.elements (W.inst_depsA J)))
        (WF.FSet.elements fl)) Sl &&
    forallb (fun '(c, d) => forallb (fun '(c', d') =>
        negb (nweq (fst c) (fst c') && peq d d') || vweq (snd c) (snd c'))
      Pl) Pl &&
    forallb (fun '(p, _) => forallb (fun '(q, _) =>
        negb (nweq (fst p) (fst q)) || vweq (snd p) (snd q) ||
        negb (gweq (W.inst_gran J (snd p)) (W.inst_gran J (snd q)))) Sl) Sl
    && forallb (fun '(p, fl) => forallb (fun '(q, fl') =>
        negb (peq p q) || WF.FSet.equal fl fl') Sl) Sl &&
    forallb (fun '(p, fl) => forallb (fun f =>
        WF.SupportRel.mem (p, f) (W.inst_support J)) (WF.FSet.elements fl))
      Sl &&
    forallb (fun '(c, d) => inS c && inS d) Pl.

  Definition mkW (Sl : list (W.Package.t * list bool))
      (Pl : list (W.Package.t * W.Package.t)) : W.AsReduction.Resolution :=
    (WF.FeaturedSet.ofList (map (fun '(p, fl) => (p, WF.FSet.ofList fl)) Sl),
     W.ParentRel.ofList Pl).

  (* A core resolution and the W resolution that corresponds to it. *)
  Definition agree (J : W.Inst) (I' : C.Inst) (Sl : list C.Package.t)
      (y : W.AsReduction.Resolution) : bool :=
    coreOK I' Sl && wOK J y.

  Definition sameW (J K : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real J) (W.inst_real K) &&
    WF.SupportRel.equal (W.inst_support J) (W.inst_support K) &&
    WF.ParameterisedDependencyRel.equal (W.inst_depsF J) (W.inst_depsF K) &&
    WF.AdditionalDependencyRel.equal (W.inst_depsA J) (W.inst_depsA K) &&
    peq (W.inst_root J) (W.inst_root K).

  Definition mkCF Rl Supl Dfl Dal (g : nat -> nat) r : CF.Inst :=
    CF.MkInst (CF.PackageSet.ofList Rl) (Ft.SupportRel.ofList Supl)
      (Ft.ParameterisedDependencyRel.ofList Dfl)
      (Ft.AdditionalDependencyRel.ofList Dal) g r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition lift0 := L.lift (g0, (1, 1)).

  (* (a) A reduction: (1,1) needs 2 at 1 with feature true; (2,1)
     supports true, and with it needs 3 at 1.  Everything is recognised:
     the lift is the embedded instance. *)
  Definition Ia := mkCF [(1, 1); (2, 1); (3, 1)] [((2, 1), true)]
    [((1, 1), (2, (vs [1], fs [true])))]
    [(((2, 1), true), (3, (vs [1], fs [])))] g0 (1, 1).
  Definition ca := R.reduce Ia.
  Example a_lift : sameW (lift0 ca) (S.embedW Ia) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_agree : agree (lift0 ca) ca
    [o 1 1; it 1 1 2 1; itF 1 1 2 true 1; o 2 1; fp 2 true 1; it 2 1 3 1;
     o 3 1]
    (mkW [(wo 1 1, []); (wo 2 1, [true]); (wo 3 1, [])]
       [(wo 2 1, wo 1 1); (wo 3 1, wo 2 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.
  (* Without the feature, neither side has a resolution with (2,1). *)
  Example a_nofeat :
    coreOK ca [o 1 1; it 1 1 2 1; itF 1 1 2 true 1; o 2 1] = false /\
    wOK (lift0 ca) (mkW [(wo 1 1, []); (wo 2 1, [])] [(wo 2 1, wo 1 1)])
      = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (b) No intermediate: two originals, no edge.  Both are recognised,
     and both sides have {(1,1)} and {(1,1), (2,1)}. *)
  Definition cb := mkCore [o 1 1; o 2 1] [] (o 1 1).
  Example b_lift : sameW (lift0 cb) (S.embedW (mkCF [(1, 1); (2, 1)] [] []
    [] g0 (1, 1))) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b_agree : agree (lift0 cb) cb [o 1 1] (mkW [(wo 1 1, [])] []) &&
    agree (lift0 cb) cb [o 1 1; o 2 1] (mkW [(wo 1 1, []); (wo 2 1, [])] [])
    = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (b') An edge from (1,1) straight to 2, which no intermediate carries.
     Name 1 is carried, with the edge as a dependency on the original 2;
     name 2 stays recognised.  {(1,1), (2,1)} is a resolution on both
     sides, and (1,1) alone on neither. *)
  Definition cb' := mkCore [o 1 1; o 2 1]
    [(o 1 1, (R.Name.GranularOrig 2 0, cvs [1]))] (o 1 1).
  Example b'_lift :
    W.PackageSet.mem (wc (o 1 1)) (W.inst_real (lift0 cb')) &&
    W.PackageSet.mem (wo 2 1) (W.inst_real (lift0 cb')) &&
    peq (W.inst_root (lift0 cb')) (wc (o 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b'_agree : agree (lift0 cb') cb' [o 1 1; o 2 1]
    (mkW [(wc (o 1 1), []); (wo 2 1, [])] [(wo 2 1, wc (o 1 1))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b'_alone : coreOK cb' [o 1 1] = false /\
    wOK (lift0 cb') (mkW [(wc (o 1 1), [])] []) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (c) A missing intermediate: (1,1) needs 2 at 1 or 2, but only
     version 2's intermediate is real.  The family is carried: the
     intermediate stays a package, the edges stay dependencies, and both
     sides take (2,2). *)
  Definition cc := mkCore [o 1 1; it 1 1 2 2; o 2 1; o 2 2]
    [(o 1 1, (R.Name.Intermediate 1 1 2, cvs [1; 2]));
     (it 1 1 2 2, (R.Name.GranularOrig 2 0, cvs [2]))] (o 1 1).
  Example c_lift :
    W.PackageSet.mem (wc (it 1 1 2 2)) (W.inst_real (lift0 cc)) &&
    W.PackageSet.mem (wo 1 1) (W.inst_real (lift0 cc)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_agree : agree (lift0 cc) cc [o 1 1; it 1 1 2 2; o 2 2]
    (mkW [(wo 1 1, []); (wc (it 1 1 2 2), []); (wo 2 2, [])]
       [(wc (it 1 1 2 2), wo 1 1); (wo 2 2, wc (it 1 1 2 2))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_not21 :
    coreOK cc [o 1 1; it 1 1 2 1; o 2 1] = false /\
    wOK (lift0 cc) (mkW [(wo 1 1, []); (wc (it 1 1 2 1), []); (wo 2 1, [])]
      [(wc (it 1 1 2 1), wo 1 1); (wo 2 1, wc (it 1 1 2 1))]) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (d) A reduction whose root supports a feature.  Round-Trip makes the
     lift recognise the feature, so the core resolution that takes it
     decodes to a root with a feature, which is no resolution: this is
     why StructuralHyp asks that the root's feature packages not be
     real. *)
  Definition Id := mkCF [(1, 1)] [((1, 1), true)] [] [] g0 (1, 1).
  Example d_lift : sameW (lift0 (R.reduce Id)) (S.embedW Id) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_core : coreOK (R.reduce Id) [o 1 1; fp 1 true 1] = true /\
    wOK (lift0 (R.reduce Id)) (mkW [(wo 1 1, [true])] []) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (e) A package reaching two granules of one name, at g = identity: a
     carried package (5 at granule 7) needs 2 at 1 and 2 at 2, whose
     granules differ.  The core allows both versions; W would make one
     parent choose one version of 2.  So name 2 is carried, and both
     sides take both. *)
  Definition g1 (v : nat) : nat := v.
  Definition ce := mkCore
    [(R.Name.GranularOrig 5 7, 1); (R.Name.GranularOrig 2 1, 1);
     (R.Name.GranularOrig 2 2, 2)]
    [((R.Name.GranularOrig 5 7, 1), (R.Name.GranularOrig 2 1, cvs [1]));
     ((R.Name.GranularOrig 5 7, 1), (R.Name.GranularOrig 2 2, cvs [2]))]
    (R.Name.GranularOrig 5 7, 1).
  Definition q5 : C.Package.t := (R.Name.GranularOrig 5 7, 1).
  Definition q21 : C.Package.t := (R.Name.GranularOrig 2 1, 1).
  Definition q22 : C.Package.t := (R.Name.GranularOrig 2 2, 2).
  Example e_lift :
    W.PackageSet.mem (wc q21) (W.inst_real (L.lift (g1, (5, 1)) ce)) &&
    W.PackageSet.mem (wc q22) (W.inst_real (L.lift (g1, (5, 1)) ce))
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example e_agree : agree (L.lift (g1, (5, 1)) ce) ce [q5; q21; q22]
    (mkW [(wc q5, []); (wc q21, []); (wc q22, [])]
       [(wc q21, wc q5); (wc q22, wc q5)]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (p), (q) The first design's pair: a reduction with an added edge from
     (1,1) straight to (4,1).  (1,1) needs 2 at 1 or 2, and (2,1) needs 4
     at 1.  In p, (2,2) needs 9, which is not real, so the core takes
     (2,1) and (4,1).  In q it is (4,1) that needs 9, so the core has no
     resolution.  Name 1 is carried, with the added edge, so W decides
     the dead branch itself: p has its resolution on both sides, q none
     on either. *)
  Definition dir := (o 1 1, (R.Name.GranularOrig 4 0, cvs [1])).
  Definition Jpq (dead : nat * nat) := mkCF [(1, 1); (2, 1); (2, 2); (4, 1)]
    [] [((1, 1), (2, (vs [1; 2], fs []))); ((2, 1), (4, (vs [1], fs [])));
        (dead, (9, (vs [1], fs [])))] [] g0 (1, 1).
  Definition withDir (J : CF.Inst) : C.Inst :=
    C.MkInst (R.reduceReal J) (C.DependencyRel.add dir (R.reduceDeps J))
      (R.embedOrigPkg g0 (1, 1)).
  Definition cp := withDir (Jpq (2, 2)).
  Definition cq := withDir (Jpq (4, 1)).
  Example p_agree : agree (lift0 cp) cp
    [o 1 1; it 1 1 2 1; o 2 1; it 2 1 4 1; o 4 1]
    (mkW [(wc (o 1 1), []); (wc (it 1 1 2 1), []); (wo 2 1, []);
          (wo 4 1, [])]
       [(wc (it 1 1 2 1), wc (o 1 1)); (wo 4 1, wc (o 1 1));
        (wo 2 1, wc (it 1 1 2 1)); (wo 4 1, wo 2 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example q_none :
    coreOK cq [o 1 1; it 1 1 2 2; o 2 2] = false /\
    wOK (lift0 cq) (mkW [(wc (o 1 1), []); (wc (it 1 1 2 2), []);
                         (wo 2 2, [])]
       [(wc (it 1 1 2 2), wc (o 1 1)); (wo 2 2, wc (it 1 1 2 2))]) = false.
  Proof. split; vm_compute; reflexivity. Qed.
End Examples.
