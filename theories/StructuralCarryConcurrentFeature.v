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

  (* No real feature package of the core root is one the lift recognises:
     a resolution could take it, and decode would give the root a feature.
     This is the reduction's soundness hypothesis, read on the core. *)
  Definition StructuralHyp (x : CF.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    forall n w v f, C.inst_root I' = (Name.GranularOrig n w, v) ->
      C.PackageSet.In (Name.GranularFeaturePackage n f w, v)
        (C.inst_real I') ->
      gfpGood (fst x) I' n f w = false.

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
      - destruct q as [[a0 b0 | n0 f w | a0 b0 c0 | a0 b0 c0 d0
                        | a0 b0 c0 d0 e0] u]; cbn [fst];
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
    Definition FamGood (n : N.t) (v : V.t) (m : N.t) : Prop :=
      NameGood n /\ NameGood m /\
      (exists e, C.DependencyRel.In e (C.inst_deps I') /\
         (keyF g n v m e = true \/ keyA g n v m e = true)) /\
      (forall q h ws, C.PackageSet.In q (C.inst_real I') ->
         C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
         famIs h n v m = true -> allowedIn g I' n v m q h = true) /\
      (forall q h ws, C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
         keyF g n v m (q, (h, ws)) = true \/
         keyA g n v m (q, (h, ws)) = true ->
         forall u, C.VSet.In u ws ->
         C.PackageSet.In (Name.Intermediate n v m, u) (C.inst_real I') /\
         C.PackageSet.In (h, u) (C.inst_real I')) /\
      (forall q, C.PackageSet.In q (C.inst_real I') ->
         famIs (fst q) n v m = true -> pkgOK g I' n v m q = true) /\
      famIs (fst (C.inst_root I')) n v m = false.

    Lemma famGood_spec : forall n v m,
        famGood g I' n v m = true <-> FamGood n v m.
    Proof.
      intros n v m; unfold famGood, FamGood.
      rewrite !andb_true_iff, !nameGood_spec, negb_true_iff,
        C.DependencyRel.exists_spec', !C.DependencyRel.for_all_spec',
        C.PackageSet.for_all_spec'.
      split.
      - intros [[[[[[Hn Hm] Hk] Hin] Hks] Hp] Hr].
        split; [exact Hn |]; split; [exact Hm |]; split.
        { destruct Hk as [e [He Hb]]; exists e; split; [exact He |].
          apply orb_true_iff; exact Hb. }
        split.
        { intros q h ws Hq Hd Hf; specialize (Hin _ Hd); cbn beta iota in Hin.
          rewrite (proj2 (realb_spec q) Hq), Hf in Hin; exact Hin. }
        split.
        { intros q h ws Hd Hk' u Hu; specialize (Hks _ Hd).
          cbn beta iota in Hks.
          rewrite (proj2 (orb_true_iff _ _) Hk') in Hks; cbn [negb orb] in Hks.
          pose proof (proj1 (C.VSet.for_all_spec' _ ws) Hks u Hu) as Hu'.
          clear Hks; rename Hu' into Hks; cbn beta in Hks.
          apply andb_true_iff in Hks; destruct Hks as [H1 H2].
          split; apply realb_spec; assumption. }
        split; [| exact Hr].
        intros q Hq Hf; specialize (Hp _ Hq); rewrite Hf in Hp; exact Hp.
      - intros (Hn & Hm & [e [He Hb]] & Hin & Hks & Hp & Hr).
        refine (conj (conj (conj (conj (conj (conj Hn Hm) _) _) _) _) Hr).
        + exists e; split; [exact He | apply orb_true_iff; exact Hb].
        + intros [q [h ws]] Hd; cbn beta iota.
          destruct (realb I' q) eqn:Er; [| reflexivity].
          destruct (famIs h n v m) eqn:Ef; [| reflexivity].
          apply realb_spec in Er; exact (Hin _ _ _ Er Hd Ef).
        + intros [q [h ws]] Hd; cbn beta iota.
          destruct (keyF g n v m (q, (h, ws)) || keyA g n v m (q, (h, ws)))
            eqn:Eb; [| reflexivity].
          cbn [negb orb]; apply (proj2 (C.VSet.for_all_spec' _ ws)).
          intros u Hu.
          apply orb_true_iff in Eb.
          destruct (Hks _ _ _ Hd Eb u Hu) as [H1 H2].
          apply andb_true_iff; split; apply realb_spec; assumption.
        + intros q Hq; destruct (famIs (fst q) n v m) eqn:Ef; [| reflexivity].
          exact (Hp _ Hq Ef).
    Qed.

    Lemma hasE4_spec : forall n v m f, hasE4 g I' n v m f = true <->
        exists ws, C.DependencyRel.In
          (go g n v, (Name.IntermediateF n v m f, ws)) (C.inst_deps I').
    Proof.
      intros n v m f; unfold hasE4; rewrite C.DependencyRel.exists_spec'.
      split.
      - intros [[q [h ws]] [Hd Hb]]; cbn beta iota in Hb.
        apply andb_true_iff in Hb; destruct Hb as [Hq Hh].
        apply pkEqb_true_iff in Hq; apply NmEqb.eqb_true_iff in Hh; subst.
        exists ws; exact Hd.
      - intros [ws Hd]; exists (go g n v, (Name.IntermediateF n v m f, ws)).
        split; [exact Hd | cbn beta iota].
        rewrite pkEqb_refl, NmEqb.eqb_refl; reflexivity.
    Qed.

    Lemma hasE9_spec : forall n v f m f', hasE9 g I' n v f m f' = true <->
        exists ws, C.DependencyRel.In
          (gfp g n f v, (Name.IntermediateA n v f m f', ws)) (C.inst_deps I').
    Proof.
      intros n v f m f'; unfold hasE9; rewrite C.DependencyRel.exists_spec'.
      split.
      - intros [[q [h ws]] [Hd Hb]]; cbn beta iota in Hb.
        apply andb_true_iff in Hb; destruct Hb as [Hq Hh].
        apply pkEqb_true_iff in Hq; apply NmEqb.eqb_true_iff in Hh; subst.
        exists ws; exact Hd.
      - intros [ws Hd].
        exists (gfp g n f v, (Name.IntermediateA n v f m f', ws)).
        split; [exact Hd | cbn beta iota].
        rewrite pkEqb_refl, NmEqb.eqb_refl; reflexivity.
    Qed.

    Lemma pkgOK_Int : forall n v m a b c u,
        pkgOK g I' n v m (Name.Intermediate a b c, u) = true <->
        C.DependencyRel.In ((Name.Intermediate a b c, u),
          (Name.GranularOrig m (g u), singVS u)) (C.inst_deps I') /\
        forall h ws, C.DependencyRel.In ((Name.Intermediate a b c, u), (h, ws))
          (C.inst_deps I') -> (h, ws) = (Name.GranularOrig m (g u), singVS u).
    Proof.
      intros n v m a b c u; unfold pkgOK; cbn [fst snd].
      rewrite andb_true_iff, C.DependencyRel.mem_spec, edgesFrom_spec.
      split; intros [H1 H2]; split; try exact H1;
        intros h ws Hd; apply depEqb_spec; exact (H2 _ _ Hd).
    Qed.

    Lemma pkgOK_IntF : forall n v m a b c f u,
        pkgOK g I' n v m (Name.IntermediateF a b c f, u) = true <->
        C.DependencyRel.In ((Name.IntermediateF a b c f, u),
          (Name.GranularFeaturePackage m f (g u), singVS u)) (C.inst_deps I')
        /\
        C.DependencyRel.In ((Name.IntermediateF a b c f, u),
          (Name.Intermediate n v m, singVS u)) (C.inst_deps I') /\
        (forall h ws, C.DependencyRel.In ((Name.IntermediateF a b c f, u),
           (h, ws)) (C.inst_deps I') ->
           (h, ws) = (Name.GranularFeaturePackage m f (g u), singVS u) \/
           (h, ws) = (Name.Intermediate n v m, singVS u)) /\
        gfpGood g I' m f (g u) = true /\ hasE4 g I' n v m f = true.
    Proof.
      intros n v m a b c f u; unfold pkgOK; cbn [fst snd].
      rewrite !andb_true_iff, !C.DependencyRel.mem_spec, edgesFrom_spec.
      split.
      - intros [[[[H1 H2] H3] H4] H5]; split; [exact H1 |].
        split; [exact H2 |]; split; [| split; assumption].
        intros h ws Hd; specialize (H3 _ _ Hd).
        apply orb_true_iff in H3; destruct H3 as [E | E];
          apply depEqb_spec in E; [left | right]; exact E.
      - intros (H1 & H2 & H3 & H4 & H5).
        refine (conj (conj (conj (conj H1 H2) _) H4) H5).
        intros h ws Hd; apply orb_true_iff.
        destruct (H3 _ _ Hd) as [E | E]; [left | right];
          apply depEqb_spec; exact E.
    Qed.

    Lemma pkgOK_IntA : forall n v m a b f c f' u,
        pkgOK g I' n v m (Name.IntermediateA a b f c f', u) = true <->
        C.DependencyRel.In ((Name.IntermediateA a b f c f', u),
          (Name.GranularFeaturePackage m f' (g u), singVS u)) (C.inst_deps I')
        /\
        C.DependencyRel.In ((Name.IntermediateA a b f c f', u),
          (Name.Intermediate n v m, singVS u)) (C.inst_deps I') /\
        (forall h ws, C.DependencyRel.In ((Name.IntermediateA a b f c f', u),
           (h, ws)) (C.inst_deps I') ->
           (h, ws) = (Name.GranularFeaturePackage m f' (g u), singVS u) \/
           (h, ws) = (Name.Intermediate n v m, singVS u)) /\
        gfpGood g I' m f' (g u) = true /\ hasE9 g I' n v f m f' = true.
    Proof.
      intros n v m a b f c f' u; unfold pkgOK; cbn [fst snd].
      rewrite !andb_true_iff, !C.DependencyRel.mem_spec, edgesFrom_spec.
      split.
      - intros [[[[H1 H2] H3] H4] H5]; split; [exact H1 |].
        split; [exact H2 |]; split; [| split; assumption].
        intros h ws Hd; specialize (H3 _ _ Hd).
        apply orb_true_iff in H3; destruct H3 as [E | E];
          apply depEqb_spec in E; [left | right]; exact E.
      - intros (H1 & H2 & H3 & H4 & H5).
        refine (conj (conj (conj (conj H1 H2) _) H4) H5).
        intros h ws Hd; apply orb_true_iff.
        destruct (H3 _ _ Hd) as [E | E]; [left | right];
          apply depEqb_spec; exact E.
    Qed.

    (* Membership in the lift's parts. *)
    Lemma mem_liftReal : forall p,
        W.PackageSet.In p (liftReal g I') <->
        exists q, C.PackageSet.In q (C.inst_real I') /\
          keptL g I' q = true /\ p = fromL g I' q.
    Proof. intro p; unfold liftReal; apply SOcw.mem_filterMap_if. Qed.

    Lemma mem_liftSupport : forall p f,
        W.Feature.SupportRel.In (p, f) (liftSupport g I') <->
        exists n w v, p = (inl n, inl (v, w)) /\
          C.PackageSet.In (Name.GranularFeaturePackage n f w, v)
            (C.inst_real I') /\ gfpGood g I' n f w = true.
    Proof.
      intros p f; unfold liftSupport; rewrite SOcs.mem_filterMap; split.
      - intros [[[n0 w0 | n0 f0 w0 | a b c | a b c d | a b c d e] v0]
                 [Hq E]]; cbn beta iota in E; try discriminate E.
        match type of E with
        | (if ?b then _ else _) = _ => destruct b eqn:Eg
        end; [| cbn iota in E; discriminate E].
        injection E as E1 E2; subst; exists n0, w0, v0; auto.
      - intros (n & w & v & -> & Hq & Hg).
        exists (Name.GranularFeaturePackage n f w, v).
        split; [exact Hq | cbn beta iota; rewrite Hg; reflexivity].
    Qed.

    Lemma mem_recF : forall d,
        W.Feature.ParameterisedDependencyRel.In d
          (SOeF.filterMap (recF g I') (C.inst_deps I')) <->
        exists n v m ws,
          (C.DependencyRel.In (go g n v, (Name.Intermediate n v m, ws))
             (C.inst_deps I') \/
           exists f, C.DependencyRel.In
             (go g n v, (Name.IntermediateF n v m f, ws)) (C.inst_deps I')) /\
          famGood g I' n v m = true /\
          d = ((inl n, inl (v, g v)),
               (inl m, (VSW g ws, embedFS
                 (Lifting.gatherF (C.inst_deps I') (go g n v) n v m ws)))).
    Proof.
      intro d; rewrite SOeF.mem_filterMap; split.
      - intros [[q [h ws]] [Hd E]]; unfold recF in E.
        destruct h as [a b | a b c | n v m | n v m f | a b c d' e];
          cbn beta iota in E; try discriminate E; unfold mkRF in E;
          match type of E with
          | (if ?b then _ else _) = _ => destruct b eqn:Eb
          end; try (cbn iota in E; discriminate E); apply andb_true_iff in Eb;
          destruct Eb as [Eq Eg]; apply pkEqb_true_iff in Eq; subst q;
          injection E as <-; exists n, v, m, ws;
          (split; [| split; [exact Eg | reflexivity]]).
        + left; exact Hd.
        + right; exists f; exact Hd.
      - intros (n & v & m & ws & [Hd | [f Hd]] & Eg & ->);
          [exists (go g n v, (Name.Intermediate n v m, ws))
          | exists (go g n v, (Name.IntermediateF n v m f, ws))];
          (split; [exact Hd |]); unfold recF, mkRF; cbn beta iota;
          rewrite pkEqb_refl, Eg; reflexivity.
    Qed.

    Lemma mem_recA : forall d,
        W.Feature.AdditionalDependencyRel.In d
          (SOeA.filterMap (recA g I') (C.inst_deps I')) <->
        exists n v f m ws,
          (C.DependencyRel.In (gfp g n f v, (Name.Intermediate n v m, ws))
             (C.inst_deps I') \/
           exists f', C.DependencyRel.In
             (gfp g n f v, (Name.IntermediateA n v f m f', ws))
             (C.inst_deps I')) /\
          famGood g I' n v m = true /\
          d = (((inl n, inl (v, g v)), f),
               (inl m, (VSW g ws, embedFS
                 (Lifting.gatherA (C.inst_deps I') (gfp g n f v) n v f m
                    ws)))).
    Proof.
      intro d; rewrite SOeA.mem_filterMap; split.
      - intros [[[hq u] [h ws]] [Hd E]]; unfold recA in E.
        destruct h as [a b | a b c | n v m | a b c d' | n v f m f'];
          cbn beta iota in E; try discriminate E.
        + destruct hq as [a b | n0 f w | a b c | a b c d' | a b c d' e];
            cbn [fst] in E; try discriminate E; unfold mkRA in E.
          match type of E with
          | (if ?b then _ else _) = _ => destruct b eqn:Eb
          end; [| cbn iota in E; discriminate E].
          apply andb_true_iff in Eb; destruct Eb as [Eq Eg].
          apply pkEqb_true_iff in Eq; rewrite Eq in Hd, E.
          injection E as <-; exists n, v, f, m, ws.
          split; [left; exact Hd | split; [exact Eg | reflexivity]].
        + unfold mkRA in E.
          match type of E with
          | (if ?b then _ else _) = _ => destruct b eqn:Eb
          end; [| cbn iota in E; discriminate E].
          apply andb_true_iff in Eb; destruct Eb as [Eq Eg].
          apply pkEqb_true_iff in Eq; rewrite Eq in Hd, E.
          injection E as <-; exists n, v, f, m, ws.
          split; [right; exists f'; exact Hd | split; [exact Eg | reflexivity]].
      - intros (n & v & f & m & ws & [Hd | [f' Hd]] & Eg & ->);
          [exists (gfp g n f v, (Name.Intermediate n v m, ws))
          | exists (gfp g n f v, (Name.IntermediateA n v f m f', ws))];
          (split; [exact Hd |]); unfold recA, mkRA, gfp; cbn [fst];
          rewrite pkEqb_refl, Eg; reflexivity.
    Qed.

    Lemma mem_carF : forall d,
        W.Feature.ParameterisedDependencyRel.In d
          (SOeF.filterMap (carF g I') (C.inst_deps I')) <->
        exists q h ws, C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
          C.PackageSet.In q (C.inst_real I') /\
          absorbed g I' (q, (h, ws)) = false /\
          isGoodGFP g I' q = false /\ d = (fromL g I' q, tgt g I' h ws).
    Proof.
      intro d; rewrite SOeF.mem_filterMap; split.
      - intros [[q [h ws]] [Hd E]]; unfold carF in E; cbn beta iota in E.
        match type of E with
        | (if ?b then _ else _) = _ => destruct b eqn:Eb
        end; [| cbn iota in E; discriminate E].
        rewrite !andb_true_iff, !negb_true_iff in Eb.
        destruct Eb as [[Hr Ha] Hg]; apply realb_spec in Hr.
        injection E as <-; exists q, h, ws; auto.
      - intros (q & h & ws & Hd & Hq & Ha & Hg & ->).
        exists (q, (h, ws)); split; [exact Hd |].
        unfold carF; cbn beta iota.
        rewrite (proj2 (realb_spec q) Hq), Ha, Hg; reflexivity.
    Qed.

    Lemma mem_carA : forall d,
        W.Feature.AdditionalDependencyRel.In d
          (SOeA.filterMap (carA g I') (C.inst_deps I')) <->
        exists n f w v h ws, C.DependencyRel.In
          ((Name.GranularFeaturePackage n f w, v), (h, ws)) (C.inst_deps I') /\
          C.PackageSet.In (Name.GranularFeaturePackage n f w, v)
            (C.inst_real I') /\
          absorbed g I' ((Name.GranularFeaturePackage n f w, v), (h, ws))
            = false /\
          gfpGood g I' n f w = true /\
          d = (((inl n, inl (v, w)), f), tgt g I' h ws).
    Proof.
      intro d; rewrite SOeA.mem_filterMap; split.
      - intros [[q [h ws]] [Hd E]]; unfold carA in E; cbn beta iota in E.
        destruct q as [[a b | n f w | a b c | a b c d' | a b c d' e] v];
          try discriminate E.
        match type of E with
        | (if ?b then _ else _) = _ =>
            destruct b eqn:Eb; [| cbn iota in E; discriminate E]
        end.
        rewrite !andb_true_iff, negb_true_iff in Eb.
        destruct Eb as [[Hr Ha] Hg]; apply realb_spec in Hr.
        injection E as <-; exists n, f, w, v, h, ws; auto.
      - intros (n & f & w & v & h & ws & Hd & Hq & Ha & Hg & ->).
        exists ((Name.GranularFeaturePackage n f w, v), (h, ws)).
        split; [exact Hd |]; unfold carA; cbn beta iota.
        rewrite (proj2 (realb_spec _) Hq), Ha, Hg; reflexivity.
    Qed.

    Lemma mem_VW1 : forall w ws x,
        W.VSet.In x (VW1 w ws) <-> exists u, x = inl (u, w) /\ C.VSet.In u ws.
    Proof.
      intros w ws x; unfold VW1; rewrite SOvx.mem_map.
      split; intros [u [H E]]; exists u; auto.
    Qed.

    Lemma mem_inrV : forall ws x,
        W.VSet.In x (inrV ws) <-> exists u, x = inr u /\ C.VSet.In u ws.
    Proof.
      intros ws x; unfold inrV; rewrite SOvx.mem_map.
      split; intros [u [H E]]; exists u; auto.
    Qed.

    Lemma mem_VSW : forall ws x,
        W.VSet.In x (VSW g ws) <->
        exists u, x = inl (u, g u) /\ C.VSet.In u ws.
    Proof.
      intros ws x; unfold VSW; rewrite SOvx.mem_map.
      split; intros [u [H E]]; exists u; auto.
    Qed.

    Lemma tgt_inter : forall h ws, isInter h = true ->
        tgt g I' h ws = (inr h, (inrV ws, W.Feature.FSet.empty)).
    Proof.
      intros [a b | a b c | a b c | a b c d | a b c d e] ws H;
        try discriminate H; reflexivity.
    Qed.

    Lemma toCore_fromL : forall q, toCore (fromL g I' q) = Some q.
    Proof.
      intros [[n w | n f w | a b c | a b c d | a b c d e] u]; cbn;
        try reflexivity.
      destruct (nameGood g I' n); reflexivity.
    Qed.

    Lemma fromL_inj : forall q q', fromL g I' q = fromL g I' q' -> q = q'.
    Proof.
      intros q q' E; pose proof (toCore_fromL q) as E1.
      rewrite E, toCore_fromL in E1; injection E1 as ->; reflexivity.
    Qed.

    (* A carried dependency from an original goes to an intermediate. *)
    Lemma carF_inl_inter : forall q h ws n x,
        C.PackageSet.In q (C.inst_real I') ->
        C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
        fromL g I' q = (inl n, x) -> isInter h = true.
    Proof.
      intros [[n0 w | n0 f w | a b c | a b c d | a b c d e] v] h ws n x Hq Hd E;
        cbn in E; try discriminate E.
      destruct (nameGood g I' n0) eqn:Eg; [| discriminate E].
      apply nameGood_spec in Eg; destruct Eg as [Eg _].
      exact (proj2 (Eg _ _ Hq) _ _ Hd).
    Qed.

    Lemma carA_inter : forall n f w v h ws,
        C.PackageSet.In (Name.GranularFeaturePackage n f w, v)
          (C.inst_real I') ->
        C.DependencyRel.In ((Name.GranularFeaturePackage n f w, v), (h, ws))
          (C.inst_deps I') ->
        absorbed g I' ((Name.GranularFeaturePackage n f w, v), (h, ws))
          = false ->
        gfpGood g I' n f w = true -> isInter h = true.
    Proof.
      intros n f w v h ws Hq Hd Ha Hg.
      pose proof Hg as Hg'; apply gfpGood_spec in Hg'.
      destruct Hg' as [_ [_ Hg']]; destruct (Hg' _ Hq) as [_ [_ He]].
      specialize (He _ _ Hd).
      destruct h as [n' w' | a b c | a b c | a b c d | a b c d e];
        try reflexivity; try discriminate He.
      unfold gfpEdge in He; rewrite !andb_true_iff in He.
      destruct He as [[En Ew] _].
      unfold absorbed in Ha; cbn beta iota in Ha.
      rewrite Hg, En, Ew in Ha; rewrite !orb_true_r in Ha; discriminate Ha.
    Qed.

  End Specs.

  Section Main.
    Variable g : V.t -> G.t.
    Variable r : CF.Package.t.
    Variable I' : C.Inst.

    Lemma recName_lift : forall n,
        recName (lift (g, r) I') n = true <->
        nameGood g I' n = true /\
        exists w v, C.PackageSet.In (Name.GranularOrig n w, v)
                      (C.inst_real I').
    Proof.
      intro n; unfold recName; rewrite W.PackageSet.exists_spec'.
      cbn [lift W.inst_real fst]; split.
      - intros [p [Hp Hb]]; apply mem_liftReal in Hp.
        destruct Hp as (q & Hq & _ & ->).
        destruct q as [[n' w | a b c | a b c | a b c d | a b c d e] v];
          unfold fromL in Hb; cbn beta iota in Hb; try discriminate Hb.
        destruct (nameGood g I' n') eqn:Eg; cbn beta iota in Hb;
          [| discriminate Hb].
        apply NEqb.eqb_true_iff in Hb; subst n'.
        split; [exact Eg | exists w, v; exact Hq].
      - intros [Hg (w & v & Hq)]; exists (inl n, inl (v, w)); split.
        + apply mem_liftReal; exists (Name.GranularOrig n w, v).
          split; [exact Hq |]; split; [reflexivity |].
          unfold fromL; rewrite Hg; reflexivity.
        + cbn beta iota; apply NEqb.eqb_refl.
    Qed.

    Lemma fromCore_lift : forall q, C.PackageSet.In q (C.inst_real I') ->
        fromCore (lift (g, r) I') q = fromL g I' q.
    Proof.
      intros [[n w | a b c | a b c | a b c d | a b c d e] v] Hq;
        try reflexivity.
      unfold fromCore, fromL.
      destruct (nameGood g I' n) eqn:Eg.
      - rewrite (proj2 (recName_lift n)
                   (conj Eg (ex_intro _ w (ex_intro _ v Hq)))).
        reflexivity.
      - destruct (recName (lift (g, r) I') n) eqn:Er; [| reflexivity].
        apply recName_lift in Er; rewrite Eg in Er; destruct Er as [Er _].
        discriminate Er.
    Qed.

    Lemma recGFP_lift : forall n f w v,
        recGFP (lift (g, r) I') n f w v = true <->
        C.PackageSet.In (Name.GranularFeaturePackage n f w, v)
          (C.inst_real I') /\ gfpGood g I' n f w = true.
    Proof.
      intros n f w v; unfold recGFP; rewrite W.Feature.SupportRel.mem_spec.
      cbn [lift W.inst_support fst]; rewrite mem_liftSupport; split.
      - intros (n' & w' & v' & E & Hq & Hg); injection E as -> -> ->; auto.
      - intros [Hq Hg]; exists n, w, v; auto.
    Qed.

    Lemma depF_lift : forall d,
        W.Feature.ParameterisedDependencyRel.In d
          (W.inst_depsF (lift (g, r) I')) <->
        W.Feature.ParameterisedDependencyRel.In d
          (SOeF.filterMap (recF g I') (C.inst_deps I')) \/
        W.Feature.ParameterisedDependencyRel.In d
          (SOeF.filterMap (carF g I') (C.inst_deps I')).
    Proof.
      intro d; cbn [lift W.inst_depsF fst]; unfold liftDepsF.
      apply W.Feature.ParameterisedDependencyRel.union_spec.
    Qed.

    Lemma depA_lift : forall d,
        W.Feature.AdditionalDependencyRel.In d
          (W.inst_depsA (lift (g, r) I')) <->
        W.Feature.AdditionalDependencyRel.In d
          (SOeA.filterMap (recA g I') (C.inst_deps I')) \/
        W.Feature.AdditionalDependencyRel.In d
          (SOeA.filterMap (carA g I') (C.inst_deps I')).
    Proof.
      intro d; cbn [lift W.inst_depsA fst]; unfold liftDepsA.
      apply W.Feature.AdditionalDependencyRel.union_spec.
    Qed.

    (* A dependency of the lift between originals is a recognised one. *)
    Lemma recDepF : forall n v w m vs fs,
        W.Feature.ParameterisedDependencyRel.In
          ((inl n, inl (v, w)), (inl m, (vs, fs)))
          (W.inst_depsF (lift (g, r) I')) ->
        famGood g I' n v m = true /\ w = g v /\
        exists ws, vs = VSW g ws /\
          fs = embedFS (Lifting.gatherF (C.inst_deps I') (go g n v) n v m ws)
          /\
          (C.DependencyRel.In (go g n v, (Name.Intermediate n v m, ws))
             (C.inst_deps I') \/
           exists f, C.DependencyRel.In
             (go g n v, (Name.IntermediateF n v m f, ws)) (C.inst_deps I')).
    Proof.
      intros n v w m vs fs Hd; apply depF_lift in Hd.
      destruct Hd as [Hd | Hd].
      - apply mem_recF in Hd; destruct Hd as (n' & v' & m' & ws & Hk & Hg & E).
        injection E as -> -> -> -> -> ->.
        split; [exact Hg |]; split; [reflexivity |]; exists ws; auto.
      - apply mem_carF in Hd.
        destruct Hd as (q & h & ws & Hd & Hq & _ & _ & E).
        assert (E1 : fromL g I' q = (inl n, inl (v, w))) by congruence.
        pose proof (carF_inl_inter g I' _ _ _ _ _ Hq Hd E1) as Hi.
        rewrite (tgt_inter g I' _ ws Hi) in E; discriminate E.
    Qed.

    Lemma recDepA : forall n v w f m vs fs,
        W.Feature.AdditionalDependencyRel.In
          (((inl n, inl (v, w)), f), (inl m, (vs, fs)))
          (W.inst_depsA (lift (g, r) I')) ->
        famGood g I' n v m = true /\ w = g v /\
        exists ws, vs = VSW g ws /\
          fs = embedFS
                 (Lifting.gatherA (C.inst_deps I') (gfp g n f v) n v f m ws)
          /\
          (C.DependencyRel.In (gfp g n f v, (Name.Intermediate n v m, ws))
             (C.inst_deps I') \/
           exists f', C.DependencyRel.In
             (gfp g n f v, (Name.IntermediateA n v f m f', ws))
             (C.inst_deps I')).
    Proof.
      intros n v w f m vs fs Hd; apply depA_lift in Hd.
      destruct Hd as [Hd | Hd].
      - apply mem_recA in Hd.
        destruct Hd as (n' & v' & f' & m' & ws & Hk & Hg & E).
        injection E as -> -> -> -> -> -> ->.
        split; [exact Hg |]; split; [reflexivity |]; exists ws; auto.
      - apply mem_carA in Hd.
        destruct Hd as (n' & f' & w' & v' & h & ws & Hd & Hq & Ha & Hg & E).
        pose proof (carA_inter g I' _ _ _ _ _ _ Hq Hd Ha Hg) as Hi.
        rewrite (tgt_inter g I' _ ws Hi) in E; discriminate E.
    Qed.

    Lemma recInt_lift : forall n v m,
        recInt (lift (g, r) I') n v m = famGood g I' n v m.
    Proof.
      intros n v m; apply Bool.eq_iff_eq_true; split.
      - unfold recInt; intro H; apply orb_true_iff in H.
        destruct H as [H | H].
        + apply W.Feature.ParameterisedDependencyRel.exists_spec' in H.
          destruct H as [[p [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
          apply andb_true_iff in Hb; destruct Hb as [Hp Ha].
          destruct p as [[n' | h'] [[v' w] | u]]; cbn [isParent] in Hp;
            try discriminate Hp.
          destruct a as [m' | h'']; cbn [isOrigName] in Ha;
            [| discriminate Ha].
          apply andb_true_iff in Hp; destruct Hp as [E1 E2].
          apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
          apply NEqb.eqb_true_iff in Ha; subst.
          exact (proj1 (recDepF _ _ _ _ _ _ Hd)).
        + apply W.Feature.AdditionalDependencyRel.exists_spec' in H.
          destruct H as [[[p f] [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
          apply andb_true_iff in Hb; destruct Hb as [Hp Ha].
          destruct p as [[n' | h'] [[v' w] | u]]; cbn [isParent] in Hp;
            try discriminate Hp.
          destruct a as [m' | h'']; cbn [isOrigName] in Ha;
            [| discriminate Ha].
          apply andb_true_iff in Hp; destruct Hp as [E1 E2].
          apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
          apply NEqb.eqb_true_iff in Ha; subst.
          exact (proj1 (recDepA _ _ _ _ _ _ _ Hd)).
      - intro Hg; pose proof Hg as Hg'; apply famGood_spec in Hg'.
        destruct Hg' as (_ & _ & [e [He [Hk | Hk]]] & _); unfold recInt;
          apply orb_true_iff.
        + apply keyF_spec in Hk; destruct Hk as [ws Hk]; left.
          apply W.Feature.ParameterisedDependencyRel.exists_spec'.
          eexists; split.
          * apply depF_lift; left; apply mem_recF; exists n, v, m, ws.
            split; [destruct Hk as [-> | [f ->]];
                    [left | right; exists f]; exact He |].
            split; [exact Hg | reflexivity].
          * cbn beta iota; rewrite isParent_refl, isOrigName_refl.
            reflexivity.
        + apply keyA_spec in Hk; destruct Hk as [ws [f Hk]]; right.
          apply W.Feature.AdditionalDependencyRel.exists_spec'.
          eexists; split.
          * apply depA_lift; left; apply mem_recA; exists n, v, f, m, ws.
            split; [destruct Hk as [-> | [f' ->]];
                    [left | right; exists f']; exact He |].
            split; [exact Hg | reflexivity].
          * cbn beta iota; rewrite isParent_refl, isOrigName_refl.
            reflexivity.
    Qed.

    Lemma recIntF_lift : forall n v m f u,
        C.PackageSet.In (Name.IntermediateF n v m f, u) (C.inst_real I') ->
        recIntF (lift (g, r) I') n v m f = famGood g I' n v m.
    Proof.
      intros n v m f u Hq; apply Bool.eq_iff_eq_true; split.
      - unfold recIntF; intro H.
        apply W.Feature.ParameterisedDependencyRel.exists_spec' in H.
        destruct H as [[p [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
        apply andb_true_iff in Hb; destruct Hb as [Hb _].
        apply andb_true_iff in Hb; destruct Hb as [Hp Ha].
        destruct p as [[n' | h'] [[v' w] | u']]; cbn [isParent] in Hp;
          try discriminate Hp.
        destruct a as [m' | h'']; cbn [isOrigName] in Ha; [| discriminate Ha].
        apply andb_true_iff in Hp; destruct Hp as [E1 E2].
        apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
        apply NEqb.eqb_true_iff in Ha; subst.
        exact (proj1 (recDepF _ _ _ _ _ _ Hd)).
      - intro Hg; pose proof Hg as Hg'; apply famGood_spec in Hg'.
        destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
        assert (Hf : famIs (fst (Name.IntermediateF n v m f, u)) n v m = true)
          by (apply famIs_spec; reflexivity).
        specialize (Hp _ Hq Hf); apply pkgOK_IntF in Hp.
        destruct Hp as (_ & _ & _ & _ & H4); apply hasE4_spec in H4.
        destruct H4 as [ws Hd]; unfold recIntF.
        apply W.Feature.ParameterisedDependencyRel.exists_spec'.
        eexists; split.
        + apply depF_lift; left; apply mem_recF; exists n, v, m, ws.
          split; [right; exists f; exact Hd |].
          split; [exact Hg | reflexivity].
        + cbn beta iota; rewrite isParent_refl, isOrigName_refl.
          apply W.Feature.FSet.mem_spec, mem_embedFS, Lifting.mem_gatherF.
          exact Hd.
    Qed.

    Lemma recIntA_lift : forall n v f m f' u,
        C.PackageSet.In (Name.IntermediateA n v f m f', u) (C.inst_real I') ->
        recIntA (lift (g, r) I') n v f m f' = famGood g I' n v m.
    Proof.
      intros n v f m f' u Hq; apply Bool.eq_iff_eq_true; split.
      - unfold recIntA; intro H.
        apply W.Feature.AdditionalDependencyRel.exists_spec' in H.
        destruct H as [[[p f0] [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
        apply andb_true_iff in Hb; destruct Hb as [Hb _].
        apply andb_true_iff in Hb; destruct Hb as [Hb Ha].
        apply andb_true_iff in Hb; destruct Hb as [Hp _].
        destruct p as [[n' | h'] [[v' w] | u']]; cbn [isParent] in Hp;
          try discriminate Hp.
        destruct a as [m' | h'']; cbn [isOrigName] in Ha; [| discriminate Ha].
        apply andb_true_iff in Hp; destruct Hp as [E1 E2].
        apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
        apply NEqb.eqb_true_iff in Ha; subst.
        exact (proj1 (recDepA _ _ _ _ _ _ _ Hd)).
      - intro Hg; pose proof Hg as Hg'; apply famGood_spec in Hg'.
        destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
        assert (Hf : famIs (fst (Name.IntermediateA n v f m f', u)) n v m
                     = true) by (apply famIs_spec; reflexivity).
        specialize (Hp _ Hq Hf); apply pkgOK_IntA in Hp.
        destruct Hp as (_ & _ & _ & _ & H4); apply hasE9_spec in H4.
        destruct H4 as [ws Hd]; unfold recIntA.
        apply W.Feature.AdditionalDependencyRel.exists_spec'.
        eexists; split.
        + apply depA_lift; left; apply mem_recA; exists n, v, f, m, ws.
          split; [right; exists f'; exact Hd |].
          split; [exact Hg | reflexivity].
        + cbn beta iota; rewrite isParent_refl, isOrigName_refl,
            FEqb.eqb_refl.
          apply W.Feature.FSet.mem_spec, mem_embedFS, Lifting.mem_gatherA.
          exact Hd.
    Qed.

    Lemma kept_lift : forall q, C.PackageSet.In q (C.inst_real I') ->
        kept (lift (g, r) I') q = keptL g I' q.
    Proof.
      intros [[n w | n f w | n v m | n v m f | n v f m f'] u] Hq;
        unfold kept, keptL; cbn [isGO fst orb recognised].
      - reflexivity.
      - cbn [isGoodGFP]; f_equal; apply Bool.eq_iff_eq_true.
        rewrite recGFP_lift; split; [intros [_ H]; exact H | auto].
      - cbn [famGoodOf famOf]; f_equal; apply recInt_lift.
      - cbn [famGoodOf famOf]; f_equal; exact (recIntF_lift _ _ _ _ u Hq).
      - cbn [famGoodOf famOf]; f_equal; exact (recIntA_lift _ _ _ _ _ u Hq).
    Qed.

    Lemma keysReal_F : forall n v m h ws u, famGood g I' n v m = true ->
        C.DependencyRel.In (go g n v, (h, ws)) (C.inst_deps I') ->
        (h = Name.Intermediate n v m \/
         exists f, h = Name.IntermediateF n v m f) ->
        C.VSet.In u ws ->
        C.PackageSet.In (Name.Intermediate n v m, u) (C.inst_real I') /\
        C.PackageSet.In (h, u) (C.inst_real I').
    Proof.
      intros n v m h ws u Hg Hd Hh Hu; apply famGood_spec in Hg.
      destruct Hg as (_ & _ & _ & _ & Hks & _).
      apply (Hks _ _ _ Hd); [left | exact Hu].
      apply keyF_spec; exists ws.
      destruct Hh as [-> | [f ->]]; [left | right; exists f]; reflexivity.
    Qed.

    Lemma keysReal_A : forall n v f m h ws u, famGood g I' n v m = true ->
        C.DependencyRel.In (gfp g n f v, (h, ws)) (C.inst_deps I') ->
        (h = Name.Intermediate n v m \/
         exists f', h = Name.IntermediateA n v f m f') ->
        C.VSet.In u ws ->
        C.PackageSet.In (Name.Intermediate n v m, u) (C.inst_real I') /\
        C.PackageSet.In (h, u) (C.inst_real I').
    Proof.
      intros n v f m h ws u Hg Hd Hh Hu; apply famGood_spec in Hg.
      destruct Hg as (_ & _ & _ & _ & Hks & _).
      apply (Hks _ _ _ Hd); [right | exact Hu].
      apply keyA_spec; exists ws, f.
      destruct Hh as [-> | [f' ->]]; [left | right; exists f']; reflexivity.
    Qed.

    Lemma allowed_kept : forall n v m q h,
        famGood g I' n v m = true -> keptL g I' q = true ->
        allowedIn g I' n v m q h = true -> famIs h n v m = true ->
        q = go g n v /\ (h = Name.Intermediate n v m \/
                         exists f, h = Name.IntermediateF n v m f).
    Proof.
      intros n v m q h Hg Hk Ha Hf; apply famIs_spec in Hf.
      destruct h as [a b | a b c | a b c | a b c f | a b f c f'];
        cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
        unfold allowedIn in Ha.
      - apply orb_true_iff in Ha; destruct Ha as [Ha | Ha].
        + apply pkEqb_true_iff in Ha; auto.
        + exfalso.
          destruct q as [[a b | n' f w | a b c | a b c d | a b c d e] u];
            cbn beta iota in Ha; try discriminate Ha; unfold keptL in Hk;
            cbn [fst] in Hk.
          * apply andb_true_iff in Ha; destruct Ha as [Ha Hg'].
            apply pkEqb_true_iff in Ha; unfold gfp in Ha.
            injection Ha as -> -> ->; cbn [isGoodGFP] in Hk.
            rewrite Hg' in Hk; discriminate Hk.
          * cbn [fst] in Ha; apply famIs_spec in Ha; cbn [famOf] in Ha.
            injection Ha as -> -> ->; cbn [famGoodOf famOf] in Hk.
            rewrite Hg in Hk; discriminate Hk.
          * cbn [fst] in Ha; apply famIs_spec in Ha; cbn [famOf] in Ha.
            injection Ha as -> -> ->; cbn [famGoodOf famOf] in Hk.
            rewrite Hg in Hk; discriminate Hk.
      - apply pkEqb_true_iff in Ha; split; [exact Ha | right; exists f].
        reflexivity.
      - exfalso; apply andb_true_iff in Ha; destruct Ha as [Ha Hg'].
        apply pkEqb_true_iff in Ha; subst q; unfold keptL, gfp in Hk.
        cbn [fst isGoodGFP] in Hk; rewrite Hg' in Hk; discriminate Hk.
    Qed.

    Lemma allowed_gfp : forall n v m n' f w v' h,
        allowedIn g I' n v m (Name.GranularFeaturePackage n' f w, v') h
          = true -> famIs h n v m = true ->
        (Name.GranularFeaturePackage n' f w, v') = gfp g n f v /\
        (h = Name.Intermediate n v m \/
         exists f', h = Name.IntermediateA n v f m f').
    Proof.
      intros n v m n' f w v' h Ha Hf; apply famIs_spec in Hf.
      destruct h as [a b | a b c | a b c | a b c f0 | a b f0 c f''];
        cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
        unfold allowedIn in Ha.
      - apply orb_true_iff in Ha; destruct Ha as [Ha | Ha].
        + apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
        + cbn beta iota in Ha; apply andb_true_iff in Ha.
          destruct Ha as [Ha _]; apply pkEqb_true_iff in Ha; auto.
      - apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
      - apply andb_true_iff in Ha; destruct Ha as [Ha _].
        apply pkEqb_true_iff in Ha; pose proof Ha as Ha'.
        unfold gfp in Ha'; injection Ha' as -> -> -> ->.
        split; [exact Ha | right; exists f''; reflexivity].
    Qed.

    Lemma tgt_sound : forall h ws Sx pi a vs0 fs0 x fs',
        tgt g I' h ws = (a, (vs0, fs0)) -> W.VSet.In x vs0 ->
        W.Feature.FeaturedSet.In ((a, x), fs') Sx ->
        W.Feature.FSet.Subset fs0 fs' ->
        exists u, C.VSet.In u ws /\ EncW (lift (g, r) I') Sx pi (h, u).
    Proof.
      intros [m w | m f w | a1 b c | a1 b c d | a1 b c d e] ws Sx pi a vs0
        fs0 x fs' Et Hx HS Hs; cbn [tgt] in Et.
      - destruct (nameGood g I' m); injection Et as <- <- <-.
        + apply mem_VW1 in Hx; destruct Hx as (u & -> & Hu).
          exists u; split; [exact Hu | exact (EncPkg _ _ _ _ _ _ HS eq_refl)].
        + apply mem_inrV in Hx; destruct Hx as (u & -> & Hu).
          exists u; split; [exact Hu | exact (EncPkg _ _ _ _ _ _ HS eq_refl)].
      - destruct (gfpGood g I' m f w); injection Et as <- <- <-.
        + apply mem_VW1 in Hx; destruct Hx as (u & -> & Hu).
          exists u; split; [exact Hu |].
          apply (EncFeat _ _ _ m u w fs' f HS); apply Hs.
          apply W.Feature.FSet.singleton_spec; reflexivity.
        + apply mem_inrV in Hx; destruct Hx as (u & -> & Hu).
          exists u; split; [exact Hu | exact (EncPkg _ _ _ _ _ _ HS eq_refl)].
      - injection Et as <- <- <-; apply mem_inrV in Hx.
        destruct Hx as (u & -> & Hu).
        exists u; split; [exact Hu | exact (EncPkg _ _ _ _ _ _ HS eq_refl)].
      - injection Et as <- <- <-; apply mem_inrV in Hx.
        destruct Hx as (u & -> & Hu).
        exists u; split; [exact Hu | exact (EncPkg _ _ _ _ _ _ HS eq_refl)].
      - injection Et as <- <- <-; apply mem_inrV in Hx.
        destruct Hx as (u & -> & Hu).
        exists u; split; [exact Hu | exact (EncPkg _ _ _ _ _ _ HS eq_refl)].
    Qed.

    (* What an encoded package comes from. *)
    Lemma enc_view : forall Sx pi q,
        W.AsReduction.IsResolution (lift (g, r) I') (Sx, pi) ->
        EncW (lift (g, r) I') Sx pi q ->
        (exists fs, W.Feature.FeaturedSet.In (fromL g I' q, fs) Sx /\
           keptL g I' q = true /\ C.PackageSet.In q (C.inst_real I')) \/
        (exists n f w v fs, q = (Name.GranularFeaturePackage n f w, v) /\
           W.Feature.FeaturedSet.In ((inl n, inl (v, w)), fs) Sx /\
           W.Feature.FSet.In f fs /\ gfpGood g I' n f w = true /\
           C.PackageSet.In q (C.inst_real I')) \/
        (exists n v m, famOf (fst q) = Some (n, v, m) /\
           famGood g I' n v m = true /\
           W.ParentRel.In ((inl m, inl (snd q, g (snd q))),
                           (inl n, inl (v, g v))) pi /\
           C.PackageSet.In q (C.inst_real I')).
    Proof.
      intros Sx pi q HW Hq.
      destruct HW as [Hsub _ _ _ _ _ Hsupp _]; cbn [fst snd] in Hsub, Hsupp.
      destruct Hq as [p fs q H E | n v w fs f H Hf | n v w m vs fs u w' Hd Hx Ha
             | n v w m vs fs u w' f Hd Hx Ha Hf | n v w f m vs fs u w' Hd Hx Ha
             | n v w f m vs fs u w' f' Hd Hx Ha Hf].
      - left; pose proof (Hsub _ _ H) as Hp.
        cbn [lift W.inst_real fst] in Hp; apply mem_liftReal in Hp.
        destruct Hp as (q0 & Hq0 & Hk & ->).
        rewrite toCore_fromL in E; injection E as <-.
        exists fs; auto.
      - right; left; pose proof (Hsupp _ _ _ H Hf) as Hs.
        cbn [lift W.inst_support fst] in Hs; apply mem_liftSupport in Hs.
        destruct Hs as (n' & w' & v' & E & Hq & Hg).
        injection E as <- <- <-; exists n, f, w, v, fs; auto.
      - right; right.
        destruct (recDepF _ _ _ _ _ _ Hd) as (Hg & -> & ws & -> & _ & Hk).
        apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
        injection E as E1 E2; subst u0 w'.
        apply W.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
        exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
        split; [exact Hpi |].
        destruct Hk as [Hk | [f0 Hk]];
          exact (proj1 (keysReal_F _ _ _ _ _ _ Hg Hk
                          ltac:(eauto) Hu)).
      - right; right.
        destruct (recDepF _ _ _ _ _ _ Hd) as (Hg & -> & ws & -> & -> & _).
        apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
        injection E as E1 E2; subst u0 w'.
        apply W.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
        exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
        split; [exact Hpi |].
        apply mem_embedFS, Lifting.mem_gatherF in Hf.
        exact (proj2 (keysReal_F _ _ _ _ _ _ Hg Hf
                        (or_intror (ex_intro _ f eq_refl)) Hu)).
      - right; right.
        destruct (recDepA _ _ _ _ _ _ _ Hd) as (Hg & -> & ws & -> & _ & Hk).
        apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
        injection E as E1 E2; subst u0 w'.
        apply W.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
        exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
        split; [exact Hpi |].
        destruct Hk as [Hk | [f0 Hk]];
          exact (proj1 (keysReal_A _ _ _ _ _ _ _ Hg Hk
                          ltac:(eauto) Hu)).
      - right; right.
        destruct (recDepA _ _ _ _ _ _ _ Hd) as (Hg & -> & ws & -> & -> & _).
        apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
        injection E as E1 E2; subst u0 w'.
        apply W.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
        exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
        split; [exact Hpi |].
        apply mem_embedFS, Lifting.mem_gatherA in Hf.
        exact (proj2 (keysReal_A _ _ _ _ _ _ _ Hg Hf
                        (or_intror (ex_intro _ f' eq_refl)) Hu)).
    Qed.

    Lemma enc_real : forall Sx pi q,
        W.AsReduction.IsResolution (lift (g, r) I') (Sx, pi) ->
        EncW (lift (g, r) I') Sx pi q -> C.PackageSet.In q (C.inst_real I').
    Proof.
      intros Sx pi q HW Hq.
      destruct (enc_view _ _ _ HW Hq)
        as [(_ & _ & _ & H) | [(_ & _ & _ & _ & _ & _ & _ & _ & _ & H)
                              | (_ & _ & _ & _ & _ & _ & H)]]; exact H.
    Qed.

    Lemma fromL_same : forall h u1 u2, exists a x1 x2,
        fromL g I' (h, u1) = (a, x1) /\ fromL g I' (h, u2) = (a, x2) /\
        granW x1 = granW x2 /\ (x1 = x2 -> u1 = u2).
    Proof.
      intros [n w | a b c | a b c | a b c d | a b c d e] u1 u2;
        unfold fromL; try (do 3 eexists; split; [reflexivity |];
          split; [reflexivity |]; split; [reflexivity |];
          intro E; injection E as ->; reflexivity).
      destruct (nameGood g I' n); (do 3 eexists; split; [reflexivity |];
        split; [reflexivity |]; split; [reflexivity |];
        intro E; injection E as ->; reflexivity).
    Qed.

    Lemma keptL_inter : forall h u n v m, famOf h = Some (n, v, m) ->
        famGood g I' n v m = true -> keptL g I' (h, u) = false.
    Proof.
      intros [a b | a b c | a b c | a b c d | a b c d e] u n v m E Hg;
        cbn [famOf] in E; try discriminate E; injection E as -> -> ->;
        unfold keptL; cbn [fst famGoodOf famOf]; rewrite Hg; reflexivity.
    Qed.

    Theorem lift_sound : Sound (lift (g, r) I') I'.
    Proof.
      intros [Sx pi] HW.
      pose proof HW as [Hsub Hroot [Hcf Hca] Hfun Hgran Hunif Hsupp Hps].
      cbn [fst snd] in Hsub, Hroot, Hcf, Hca, Hfun, Hgran, Hunif, Hsupp, Hps.
      constructor.
      - intros q Hq; apply mem_encodeW in Hq; exact (enc_real _ _ _ HW Hq).
      - apply mem_encodeW; cbn [fst snd].
        exact (EncPkg _ _ _ _ _ _ Hroot (toCore_fromL g I' _)).
      - intros q Hq h ws Hd; apply mem_encodeW in Hq; cbn [fst snd] in Hq.
        assert (HqR := enc_real _ _ _ HW Hq).
        cut (exists u, C.VSet.In u ws /\ EncW (lift (g, r) I') Sx pi (h, u)).
        { intros [u [Hu He]]; exists u; split; [exact Hu |].
          apply mem_encodeW; exact He. }
        destruct Hq as [p fs q0 H E | n v w fs f H Hf
          | n v w m vs fs u w' Hd' Hx Ha | n v w m vs fs u w' f Hd' Hx Ha Hf
          | n v w f m vs fs u w' Hd' Hx Ha
          | n v w f m vs fs u w' f' Hd' Hx Ha Hf].
        + pose proof (Hsub _ _ H) as Hp; cbn [lift W.inst_real fst] in Hp.
          apply mem_liftReal in Hp; destruct Hp as (q1 & Hq1 & Hk & ->).
          rewrite toCore_fromL in E; injection E as <-.
          destruct (absorbed g I' (q1, (h, ws))) eqn:Ea.
          * unfold absorbed in Ea; cbn beta iota in Ea.
            apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
            1: apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
            -- unfold famGoodOf in Ea.
               destruct (famOf h) as [[[n v] m] |] eqn:Ef; [| discriminate Ea].
               assert (Hfi : famIs h n v m = true)
                 by (apply famIs_spec; exact Ef).
               pose proof Ea as Hg; apply famGood_spec in Hg.
               destruct Hg as (Hn & _ & _ & Hin & _).
               destruct (allowed_kept _ _ _ _ _ Ea Hk (Hin _ _ _ Hq1 Hd Hfi)
                           Hfi)
                 as [-> Hh].
               assert (Ep : fromL g I' (go g n v) = (inl n, inl (v, g v))).
               { unfold fromL, go.
                 rewrite (proj2 (nameGood_spec g I' n) Hn); reflexivity. }
               rewrite Ep in H.
               set (fsd := embedFS
                 (Lifting.gatherF (C.inst_deps I') (go g n v) n v m ws)).
               assert (Hdep : W.Feature.ParameterisedDependencyRel.In
                   ((inl n, inl (v, g v)), (inl m, (VSW g ws, fsd)))
                   (W.inst_depsF (lift (g, r) I'))).
               { apply depF_lift; left; apply mem_recF; exists n, v, m, ws.
                 split; [destruct Hh as [-> | [f ->]];
                         [left | right; exists f]; exact Hd |].
                 split; [exact Ea | reflexivity]. }
               destruct (Hcf _ _ H _ _ _ Hdep)
                 as (x & Hx & (fs' & Hs & HS) & Hpi).
               apply mem_VSW in Hx; destruct Hx as (u & -> & Hu).
               assert (Hact : W.Reduction.activeb Sx pi (inl n, inl (v, g v))
                         fsd (inl m) (inl (u, g u)) = true).
               { apply W.Reduction.activeb_iff; split; [exists fs; exact H |].
                 split; [exists fs'; auto | exact Hpi]. }
               assert (Hx : W.VSet.In (inl (u, g u)) (VSW g ws))
                 by (apply mem_VSW; exists u; auto).
               exists u; split; [exact Hu |].
               destruct Hh as [-> | [f ->]].
               ++ exact (EncFInt _ _ _ n v (g v) m _ fsd u (g u) Hdep Hx Hact).
               ++ apply (EncFIntF _ _ _ n v (g v) m _ fsd u (g u) f Hdep Hx
                           Hact).
                  apply mem_embedFS, Lifting.mem_gatherF; exact Hd.
            -- exfalso; destruct q1 as [h1 u1].
               destruct (famOf h1) as [[[n v] m] |] eqn:Ef.
               ++ unfold famGoodOf in Ea; cbn [fst] in Ea; rewrite Ef in Ea.
                  rewrite (keptL_inter _ _ _ _ _ Ef Ea) in Hk; discriminate Hk.
               ++ unfold famGoodOf in Ea; cbn [fst] in Ea; rewrite Ef in Ea.
                  discriminate Ea.
            -- exfalso.
               destruct q1 as [[a b | n f w | a b c | a b c d | a b c d e] v];
                 try discriminate Ea.
               destruct h; try discriminate Ea.
               apply andb_true_iff in Ea; destruct Ea as [Ea _].
               apply andb_true_iff in Ea; destruct Ea as [Ea _].
               unfold keptL in Hk; cbn [fst isGoodGFP] in Hk.
               rewrite Ea in Hk; discriminate Hk.
          * assert (Hng : isGoodGFP g I' q1 = false).
            { destruct q1 as [[a b | n f w | a b c | a b c d | a b c d e] v];
                try reflexivity.
              unfold keptL in Hk; cbn [fst] in Hk.
              apply negb_true_iff in Hk; exact Hk. }
            destruct (tgt g I' h ws) as [a [vs0 fs0]] eqn:Et.
            assert (Hdep : W.Feature.ParameterisedDependencyRel.In
                (fromL g I' q1, (a, (vs0, fs0)))
                (W.inst_depsF (lift (g, r) I'))).
            { apply depF_lift; right; apply mem_carF.
              exists q1, h, ws; split; [exact Hd |]; split; [exact Hq1 |].
              split; [exact Ea |]; split; [exact Hng | rewrite Et; reflexivity].
            }
            destruct (Hcf _ _ H _ _ _ Hdep) as (x & Hx & (fs' & Hs & HS) & _).
            exact (tgt_sound _ _ _ _ _ _ _ _ _ Et Hx HS Hs).
        + pose proof (Hsupp _ _ _ H Hf) as Hsp.
          cbn [lift W.inst_support fst] in Hsp; apply mem_liftSupport in Hsp.
          destruct Hsp as (n' & w' & v' & E & Hq' & Hg).
          injection E as <- <- <-.
          pose proof Hg as Hg'; apply gfpGood_spec in Hg'.
          destruct Hg' as (_ & _ & Hgv); destruct (Hgv _ Hq') as (Hw & _ & He).
          destruct (absorbed g I'
                      ((Name.GranularFeaturePackage n f w, v), (h, ws))) eqn:Ea.
          * unfold absorbed in Ea; cbn beta iota in Ea.
            apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
            1: apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
            -- unfold famGoodOf in Ea.
               destruct (famOf h) as [[[n0 v0] m] |] eqn:Ef;
                 [| discriminate Ea].
               assert (Hfi : famIs h n0 v0 m = true)
                 by (apply famIs_spec; exact Ef).
               pose proof Ea as Hgf; apply famGood_spec in Hgf.
               destruct Hgf as (_ & _ & _ & Hin & _).
               destruct (allowed_gfp _ _ _ _ _ _ _ _ (Hin _ _ _ Hq' Hd Hfi) Hfi)
                 as [Eq Hh].
               unfold gfp in Eq; injection Eq as -> -> ->.
               set (fsd := embedFS (Lifting.gatherA (C.inst_deps I')
                                      (gfp g n0 f v0) n0 v0 f m ws)).
               assert (Hdep : W.Feature.AdditionalDependencyRel.In
                   (((inl n0, inl (v0, g v0)), f),
                    (inl m, (VSW g ws, fsd)))
                   (W.inst_depsA (lift (g, r) I'))).
               { apply depA_lift; left; apply mem_recA.
                 exists n0, v0, f, m, ws.
                 split; [destruct Hh as [-> | [f' ->]];
                         [left | right; exists f']; exact Hd |].
                 split; [exact Ea | reflexivity]. }
               destruct (Hca _ _ H _ Hf _ _ _ Hdep)
                 as (x & Hx & (fs' & Hs & HS) & Hpi).
               apply mem_VSW in Hx; destruct Hx as (u & -> & Hu).
               assert (Hact : W.Reduction.activeb Sx pi
                         (inl n0, inl (v0, g v0)) fsd (inl m) (inl (u, g u))
                         = true).
               { apply W.Reduction.activeb_iff; split; [exists fs; exact H |].
                 split; [exists fs'; auto | exact Hpi]. }
               assert (Hx : W.VSet.In (inl (u, g u)) (VSW g ws))
                 by (apply mem_VSW; exists u; auto).
               exists u; split; [exact Hu |].
               destruct Hh as [-> | [f' ->]].
               ++ exact (EncAInt _ _ _ n0 v0 (g v0) f m _ fsd u (g u) Hdep Hx
                           Hact).
               ++ apply (EncAIntA _ _ _ n0 v0 (g v0) f m _ fsd u (g u) f' Hdep
                           Hx Hact).
                  apply mem_embedFS, Lifting.mem_gatherA; exact Hd.
            -- discriminate Ea.
            -- destruct h as [n' w'' | a b c | a b c | a b c d | a b c d e];
                 try discriminate Ea.
               rewrite !andb_true_iff in Ea; destruct Ea as [[_ En] Ew].
               apply NEqb.eqb_true_iff in En; apply GEqb.eqb_true_iff in Ew.
               subst n' w''; specialize (He _ _ Hd); unfold gfpEdge in He.
               rewrite !andb_true_iff in He; destruct He as [_ Hv].
               exists v; split; [apply C.VSet.mem_spec; exact Hv |].
               exact (EncPkg _ _ _ _ _ _ H eq_refl).
          * destruct (tgt g I' h ws) as [a [vs0 fs0]] eqn:Et.
            assert (Hdep : W.Feature.AdditionalDependencyRel.In
                (((inl n, inl (v, w)), f), (a, (vs0, fs0)))
                (W.inst_depsA (lift (g, r) I'))).
            { apply depA_lift; right; apply mem_carA.
              exists n, f, w, v, h, ws; split; [exact Hd |].
              split; [exact Hq' |]; split; [exact Ea |].
              split; [exact Hg | rewrite Et; reflexivity]. }
            destruct (Hca _ _ H _ Hf _ _ _ Hdep)
              as (x & Hx & (fs' & Hs & HS) & _).
            exact (tgt_sound _ _ _ _ _ _ _ _ _ Et Hx HS Hs).
        + destruct (recDepF _ _ _ _ _ _ Hd') as (Hg & -> & ws' & -> & _ & _).
          apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
          injection E as E1 E2; subst u0 w'.
          apply famGood_spec in Hg; destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
          assert (Hf : famIs (fst (Name.Intermediate n v m, u)) n v m = true)
            by (apply famIs_spec; reflexivity).
          specialize (Hp _ HqR Hf); apply pkgOK_Int in Hp.
          destruct Hp as [_ Hp]; specialize (Hp _ _ Hd).
          injection Hp as -> ->.
          apply W.Reduction.activeb_iff in Ha.
          destruct Ha as (_ & (fs' & _ & HS) & _).
          exists u; split; [apply mem_singVS; reflexivity |].
          exact (EncPkg _ _ _ _ _ _ HS eq_refl).
        + destruct (recDepF _ _ _ _ _ _ Hd') as (Hg & -> & ws' & -> & _ & _).
          pose proof Hx as Hx0.
          apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
          injection E as E1 E2; subst u0 w'.
          apply famGood_spec in Hg; destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
          assert (Hfi : famIs (fst (Name.IntermediateF n v m f, u)) n v m
                        = true) by (apply famIs_spec; reflexivity).
          specialize (Hp _ HqR Hfi); apply pkgOK_IntF in Hp.
          destruct Hp as (_ & _ & Hp & _); specialize (Hp _ _ Hd).
          pose proof Ha as Ha'; apply W.Reduction.activeb_iff in Ha.
          destruct Ha as (_ & (fs' & Hs & HS) & _).
          destruct Hp as [E | E]; injection E as -> ->;
            (exists u; split; [apply mem_singVS; reflexivity |]).
          * exact (EncFeat _ _ _ m u (g u) fs' f HS (Hs _ Hf)).
          * exact (EncFInt _ _ _ n v (g v) m _ _ u (g u) Hd' Hx0 Ha').
        + destruct (recDepA _ _ _ _ _ _ _ Hd') as (Hg & -> & ws' & -> & _ & _).
          apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
          injection E as E1 E2; subst u0 w'.
          apply famGood_spec in Hg; destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
          assert (Hf : famIs (fst (Name.Intermediate n v m, u)) n v m = true)
            by (apply famIs_spec; reflexivity).
          specialize (Hp _ HqR Hf); apply pkgOK_Int in Hp.
          destruct Hp as [_ Hp]; specialize (Hp _ _ Hd).
          injection Hp as -> ->.
          apply W.Reduction.activeb_iff in Ha.
          destruct Ha as (_ & (fs' & _ & HS) & _).
          exists u; split; [apply mem_singVS; reflexivity |].
          exact (EncPkg _ _ _ _ _ _ HS eq_refl).
        + destruct (recDepA _ _ _ _ _ _ _ Hd') as (Hg & -> & ws' & -> & _ & _).
          pose proof Hx as Hx0.
          apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
          injection E as E1 E2; subst u0 w'.
          apply famGood_spec in Hg; destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
          assert (Hfi : famIs (fst (Name.IntermediateA n v f m f', u)) n v m
                        = true) by (apply famIs_spec; reflexivity).
          specialize (Hp _ HqR Hfi); apply pkgOK_IntA in Hp.
          destruct Hp as (_ & _ & Hp & _); specialize (Hp _ _ Hd).
          pose proof Ha as Ha'; apply W.Reduction.activeb_iff in Ha.
          destruct Ha as (_ & (fs' & Hs & HS) & _).
          destruct Hp as [E | E]; injection E as -> ->;
            (exists u; split; [apply mem_singVS; reflexivity |]).
          * exact (EncFeat _ _ _ m u (g u) fs' f' HS (Hs _ Hf)).
          * exact (EncAInt _ _ _ n v (g v) f m _ _ u (g u) Hd' Hx0 Ha').
      - intros h u1 u2 H1 H2.
        apply mem_encodeW in H1, H2; cbn [fst snd] in H1, H2.
        destruct (enc_view _ _ _ HW H1)
          as [(fs1 & S1 & K1 & R1)
             | [(n1 & f1 & w1 & v1 & fs1 & E1 & S1 & F1 & G1 & R1)
             | (n1 & v1 & m1 & Ef1 & G1 & P1 & R1)]];
        destruct (enc_view _ _ _ HW H2)
          as [(fs2 & S2 & K2 & R2)
             | [(n2 & f2 & w2 & v2 & fs2 & E2 & S2 & F2 & G2 & R2)
             | (n2 & v2 & m2 & Ef2 & G2 & P2 & R2)]].
        + destruct (fromL_same h u1 u2) as (a & x1 & x2 & Ex1 & Ex2 & Eg & Ei).
          rewrite Ex1 in S1; rewrite Ex2 in S2; apply Ei.
          destruct (VW.eq_dec x1 x2) as [E | Ne]; [exact E | exfalso].
          exact (Hgran _ _ _ _ _ S1 S2 Ne Eg).
        + injection E2 as -> ->; unfold keptL in K1; cbn [fst isGoodGFP] in K1.
          rewrite G2 in K1; discriminate K1.
        + cbn [fst] in Ef2; rewrite (keptL_inter _ _ _ _ _ Ef2 G2) in K1.
          discriminate K1.
        + injection E1 as -> ->; unfold keptL in K2; cbn [fst isGoodGFP] in K2.
          rewrite G1 in K2; discriminate K2.
        + injection E1 as -> ->; injection E2 as <- <- <- <-.
          destruct (V.eq_dec v1 u2) as [E | Ne]; [exact E | exfalso].
          apply (Hgran _ _ _ _ _ S1 S2); [| reflexivity].
          intro E; injection E as E; exact (Ne E).
        + injection E1 as -> ->; cbn [fst famOf] in Ef2; discriminate Ef2.
        + cbn [fst] in Ef1; rewrite (keptL_inter _ _ _ _ _ Ef1 G1) in K2.
          discriminate K2.
        + injection E2 as -> ->; cbn [fst famOf] in Ef1; discriminate Ef1.
        + cbn [fst] in Ef1, Ef2; rewrite Ef1 in Ef2.
          injection Ef2 as <- <- <-; cbn [snd] in P1, P2.
          pose proof (Hfun _ _ _ _ P1 P2) as E; injection E as E; exact E.
    Qed.

    Lemma mem_chosenAny : forall J S' p a vs e,
        W.ParentRel.In e (chosenAny J S' p a vs) <->
        exists x, e = ((a, x), p) /\ W.VSet.In x vs /\ inDec J S' (a, x) = true.
    Proof.
      intros J S' p a vs e; unfold chosenAny; rewrite SOxp.mem_filterMap_if.
      split; intros (x & H1 & H2 & H3); exists x; auto.
    Qed.

    Lemma fromL_inl : forall q n x, fromL g I' q = (inl n, x) ->
        exists w v, q = (Name.GranularOrig n w, v) /\ x = inl (v, w) /\
          nameGood g I' n = true.
    Proof.
      intros [[n0 w | a b c | a b c | a b c d | a b c d e] v] n x E;
        unfold fromL in E; try discriminate E.
      destruct (nameGood g I' n0) eqn:Eg; [| discriminate E].
      injection E as -> <-; exists w, v; auto.
    Qed.

    Lemma fromL_inr : forall q h x, fromL g I' q = (inr h, x) ->
        exists u, q = (h, u) /\ x = inr u.
    Proof.
      intros [[n0 w | a b c | a b c | a b c d | a b c d e] v] h x E;
        unfold fromL in E;
        try (injection E as <- <-; exists v; auto).
      destruct (nameGood g I' n0); [discriminate E |].
      injection E as <- <-; exists v; auto.
    Qed.

    Lemma fromL_go : forall n v, nameGood g I' n = true ->
        fromL g I' (go g n v) = (inl n, inl (v, g v)).
    Proof. intros n v Hn; unfold fromL, go; rewrite Hn; reflexivity. Qed.

    Lemma allowed_gfp_good : forall n v m n' f w v' h,
        allowedIn g I' n v m (Name.GranularFeaturePackage n' f w, v') h
          = true -> famIs h n v m = true -> gfpGood g I' n f (g v) = true.
    Proof.
      intros n v m n' f w v' h Ha Hf; apply famIs_spec in Hf.
      destruct h as [a b | a b c | a b c | a b c f0 | a b f0 c f''];
        cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
        unfold allowedIn in Ha.
      - apply orb_true_iff in Ha; destruct Ha as [Ha | Ha].
        + apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
        + cbn beta iota in Ha; apply andb_true_iff in Ha; exact (proj2 Ha).
      - apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
      - apply andb_true_iff in Ha; destruct Ha as [Ha Hg].
        apply pkEqb_true_iff in Ha; unfold gfp in Ha.
        injection Ha as -> -> -> ->; exact Hg.
    Qed.

    Section Complete.
      Variable S' : C.PackageSet.t.
      Hypothesis HS' : C.IsResolution I' S'.

      Lemma S'_real : forall q, C.PackageSet.In q S' ->
          C.PackageSet.In q (C.inst_real I').
      Proof. intros q Hq; destruct HS' as [Hs _ _ _]; exact (Hs _ Hq). Qed.

      Lemma S'_dep : forall q h ws, C.PackageSet.In q S' ->
          C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
          exists u, C.VSet.In u ws /\ C.PackageSet.In (h, u) S'.
      Proof.
        intros q h ws Hq Hd; destruct HS' as [_ _ Hdep _].
        exact (Hdep _ Hq _ _ Hd).
      Qed.

      Lemma S'_single : forall q h u, C.PackageSet.In q S' ->
          C.DependencyRel.In (q, (h, singVS u)) (C.inst_deps I') ->
          C.PackageSet.In (h, u) S'.
      Proof.
        intros q h u Hq Hd; destruct (S'_dep _ _ _ Hq Hd) as [u' [Hu H]].
        apply mem_singVS in Hu; subst u'; exact H.
      Qed.

      Lemma S'_uniq : forall h u u', C.PackageSet.In (h, u) S' ->
          C.PackageSet.In (h, u') S' -> u = u'.
      Proof.
        intros h u u' H1 H2; destruct HS' as [_ _ _ Hu].
        exact (Hu _ _ _ H1 H2).
      Qed.

      Lemma dec_in : forall q, C.PackageSet.In q S' -> keptL g I' q = true ->
          W.Feature.FeaturedSet.In (fromL g I' q,
            featsDec (lift (g, r) I') q S') (decSet (lift (g, r) I') S').
      Proof.
        intros q Hq Hk; apply mem_decSet; exists q; split; [exact Hq |].
        rewrite kept_lift, fromCore_lift by exact (S'_real _ Hq).
        auto.
      Qed.

      Lemma dec_inv : forall p fs,
          W.Feature.FeaturedSet.In (p, fs) (decSet (lift (g, r) I') S') ->
          exists q, C.PackageSet.In q S' /\ keptL g I' q = true /\
            p = fromL g I' q /\ fs = featsDec (lift (g, r) I') q S'.
      Proof.
        intros p fs H; apply mem_decSet in H.
        destruct H as (q & Hq & Hk & -> & ->); exists q.
        rewrite kept_lift, fromCore_lift in * by exact (S'_real _ Hq).
        auto.
      Qed.

      Lemma dec_in' : forall q p, C.PackageSet.In q S' ->
          keptL g I' q = true -> fromL g I' q = p ->
          W.Feature.FeaturedSet.In (p, featsDec (lift (g, r) I') q S')
            (decSet (lift (g, r) I') S').
      Proof. intros q p Hq Hk <-; exact (dec_in _ Hq Hk). Qed.

      Lemma inDec_lift : forall p, inDec (lift (g, r) I') S' p = true <->
          exists q, C.PackageSet.In q S' /\ keptL g I' q = true /\
            p = fromL g I' q.
      Proof.
        intro p; unfold inDec; split.
        - destruct (toCore p) as [q |] eqn:Et; [| discriminate].
          intro H; apply andb_true_iff in H; destruct H as [H Hk].
          apply andb_true_iff in H; destruct H as [Hm He].
          apply C.PackageSet.mem_spec in Hm; apply WPEqb.eqb_true_iff in He.
          rewrite kept_lift, fromCore_lift in * by exact (S'_real _ Hm).
          exists q; auto.
        - intros (q & Hq & Hk & ->); rewrite toCore_fromL.
          rewrite kept_lift, fromCore_lift by exact (S'_real _ Hq).
          rewrite (proj2 (C.PackageSet.mem_spec _ _) Hq), WPEqb.eqb_refl, Hk.
          reflexivity.
      Qed.

      Lemma inDec_dec : forall p, inDec (lift (g, r) I') S' p = true ->
          exists fs, W.Feature.FeaturedSet.In (p, fs)
                       (decSet (lift (g, r) I') S').
      Proof.
        intros p H; apply inDec_lift in H; destruct H as (q & Hq & Hk & ->).
        eexists; exact (dec_in _ Hq Hk).
      Qed.

      Lemma featsDec_go : forall n w v f,
          C.PackageSet.In (Name.GranularOrig n w, v) S' ->
          nameGood g I' n = true ->
          W.Feature.FSet.In f
            (featsDec (lift (g, r) I') (Name.GranularOrig n w, v) S') <->
          C.PackageSet.In (Name.GranularFeaturePackage n f w, v) S' /\
          gfpGood g I' n f w = true.
      Proof.
        intros n w v f Hq Hn; unfold featsDec.
        rewrite (proj2 (recName_lift n)
                   (conj Hn (ex_intro _ w (ex_intro _ v (S'_real _ Hq))))).
        rewrite mem_featsW, recGFP_lift; split.
        - intros [H1 [_ H2]]; auto.
        - intros [H1 H2]; split; [exact H1 |]; split; [exact (S'_real _ H1) |].
          exact H2.
      Qed.

      (* The version an intermediate of a recognised family picks, with
         its feature intermediates and their targets. *)
      Lemma choiceF : forall n v m h ws,
          famGood g I' n v m = true ->
          C.PackageSet.In (go g n v) S' ->
          C.DependencyRel.In (go g n v, (h, ws)) (C.inst_deps I') ->
          (h = Name.Intermediate n v m \/
           exists f, h = Name.IntermediateF n v m f) ->
          exists u, C.VSet.In u ws /\
            C.PackageSet.In (Name.Intermediate n v m, u) S' /\
            C.PackageSet.In (Name.GranularOrig m (g u), u) S' /\
            forall f, C.DependencyRel.In
              (go g n v, (Name.IntermediateF n v m f, ws)) (C.inst_deps I') ->
              C.PackageSet.In (Name.GranularFeaturePackage m f (g u), u) S'
              /\ gfpGood g I' m f (g u) = true.
      Proof.
        intros n v m h ws Hg Hq Hd Hh.
        pose proof Hg as Hg'; apply famGood_spec in Hg'.
        destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
        assert (HF : forall f u, C.PackageSet.In
                    (Name.IntermediateF n v m f, u) S' ->
                  C.PackageSet.In (Name.Intermediate n v m, u) S' /\
                  C.PackageSet.In (Name.GranularFeaturePackage m f (g u), u) S'
                  /\ gfpGood g I' m f (g u) = true).
        { intros f u Hu.
          assert (Hf : famIs (fst (Name.IntermediateF n v m f, u)) n v m
                       = true) by (apply famIs_spec; reflexivity).
          pose proof (Hp _ (S'_real _ Hu) Hf) as Hk; apply pkgOK_IntF in Hk.
          destruct Hk as (H5 & H6 & _ & Hgf & _).
          split; [exact (S'_single _ _ _ Hu H6) |].
          split; [exact (S'_single _ _ _ Hu H5) | exact Hgf]. }
        assert (Hu0 : exists u, C.VSet.In u ws /\
                  C.PackageSet.In (Name.Intermediate n v m, u) S').
        { destruct (S'_dep _ _ _ Hq Hd) as [u [Hu Hh']].
          destruct Hh as [-> | [f ->]]; exists u; split; auto.
          exact (proj1 (HF _ _ Hh')). }
        destruct Hu0 as [u [Hu Hi]]; exists u; split; [exact Hu |].
        split; [exact Hi |]; split.
        - assert (Hf : famIs (fst (Name.Intermediate n v m, u)) n v m = true)
            by (apply famIs_spec; reflexivity).
          pose proof (Hp _ (S'_real _ Hi) Hf) as Hk; apply pkgOK_Int in Hk.
          exact (S'_single _ _ _ Hi (proj1 Hk)).
        - intros f Hdf; destruct (S'_dep _ _ _ Hq Hdf) as [u1 [_ Hu1]].
          destruct (HF _ _ Hu1) as (Hi1 & HG & Hgf).
          rewrite <- (S'_uniq _ _ _ Hi Hi1) in HG, Hgf; auto.
      Qed.

      Lemma choiceA : forall n v f m h ws,
          famGood g I' n v m = true ->
          C.PackageSet.In (gfp g n f v) S' ->
          C.DependencyRel.In (gfp g n f v, (h, ws)) (C.inst_deps I') ->
          (h = Name.Intermediate n v m \/
           exists f', h = Name.IntermediateA n v f m f') ->
          exists u, C.VSet.In u ws /\
            C.PackageSet.In (Name.Intermediate n v m, u) S' /\
            C.PackageSet.In (Name.GranularOrig m (g u), u) S' /\
            forall f', C.DependencyRel.In
              (gfp g n f v, (Name.IntermediateA n v f m f', ws))
              (C.inst_deps I') ->
              C.PackageSet.In (Name.GranularFeaturePackage m f' (g u), u) S'
              /\ gfpGood g I' m f' (g u) = true.
      Proof.
        intros n v f m h ws Hg Hq Hd Hh.
        pose proof Hg as Hg'; apply famGood_spec in Hg'.
        destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
        assert (HF : forall f' u, C.PackageSet.In
                    (Name.IntermediateA n v f m f', u) S' ->
                  C.PackageSet.In (Name.Intermediate n v m, u) S' /\
                  C.PackageSet.In (Name.GranularFeaturePackage m f' (g u), u)
                    S' /\ gfpGood g I' m f' (g u) = true).
        { intros f' u Hu.
          assert (Hf : famIs (fst (Name.IntermediateA n v f m f', u)) n v m
                       = true) by (apply famIs_spec; reflexivity).
          pose proof (Hp _ (S'_real _ Hu) Hf) as Hk; apply pkgOK_IntA in Hk.
          destruct Hk as (H10 & H11 & _ & Hgf & _).
          split; [exact (S'_single _ _ _ Hu H11) |].
          split; [exact (S'_single _ _ _ Hu H10) | exact Hgf]. }
        assert (Hu0 : exists u, C.VSet.In u ws /\
                  C.PackageSet.In (Name.Intermediate n v m, u) S').
        { destruct (S'_dep _ _ _ Hq Hd) as [u [Hu Hh']].
          destruct Hh as [-> | [f' ->]]; exists u; split; auto.
          exact (proj1 (HF _ _ Hh')). }
        destruct Hu0 as [u [Hu Hi]]; exists u; split; [exact Hu |].
        split; [exact Hi |]; split.
        - assert (Hf : famIs (fst (Name.Intermediate n v m, u)) n v m = true)
            by (apply famIs_spec; reflexivity).
          pose proof (Hp _ (S'_real _ Hi) Hf) as Hk; apply pkgOK_Int in Hk.
          exact (S'_single _ _ _ Hi (proj1 Hk)).
        - intros f' Hdf; destruct (S'_dep _ _ _ Hq Hdf) as [u1 [_ Hu1]].
          destruct (HF _ _ Hu1) as (Hi1 & HG & Hgf).
          rewrite <- (S'_uniq _ _ _ Hi Hi1) in HG, Hgf; auto.
      Qed.

      (* A carried edge's target is chosen in the decoded set. *)
      Lemma tgt_complete : forall h ws u a vs0 fs0,
          C.PackageSet.In (h, u) S' -> C.VSet.In u ws ->
          famGoodOf g I' h = false ->
          tgt g I' h ws = (a, (vs0, fs0)) ->
          exists x, W.VSet.In x vs0 /\
            (exists fs', W.Feature.FSet.Subset fs0 fs' /\
               W.Feature.FeaturedSet.In ((a, x), fs')
                 (decSet (lift (g, r) I') S')) /\
            inDec (lift (g, r) I') S' (a, x) = true.
      Proof.
        intros h ws u a vs0 fs0 Hh Hu Hf Et.
        destruct h as [m w | m f w | a1 b c | a1 b c d | a1 b c d e];
          cbn [tgt] in Et.
        - destruct (nameGood g I' m) eqn:Eg; injection Et as <- <- <-.
          + assert (Ef : fromL g I' (Name.GranularOrig m w, u) =
                         (inl m, inl (u, w)))
              by (unfold fromL; rewrite Eg; reflexivity).
            exists (inl (u, w)); split; [apply mem_VW1; exists u; auto |].
            split; [eexists; split; [apply W.Feature.FSet.empty_subset |] |].
            * exact (dec_in' _ _ Hh eq_refl Ef).
            * apply inDec_lift; exists (Name.GranularOrig m w, u).
              split; [exact Hh | split; [reflexivity | symmetry; exact Ef]].
          + assert (Ef : fromL g I' (Name.GranularOrig m w, u) =
                         (inr (Name.GranularOrig m w), inr u))
              by (unfold fromL; rewrite Eg; reflexivity).
            exists (inr u); split; [apply mem_inrV; exists u; auto |].
            split; [eexists; split; [apply W.Feature.FSet.empty_subset |] |].
            * exact (dec_in' _ _ Hh eq_refl Ef).
            * apply inDec_lift; exists (Name.GranularOrig m w, u).
              split; [exact Hh | split; [reflexivity | symmetry; exact Ef]].
        - destruct (gfpGood g I' m f w) eqn:Eg; injection Et as <- <- <-.
          + pose proof Eg as Eg'; apply gfpGood_spec in Eg'.
            destruct Eg' as (Hn & _ & Hv).
            destruct (Hv _ (S'_real _ Hh)) as (_ & H1 & _).
            pose proof (S'_single _ _ _ Hh H1) as Ho.
            assert (Hn' : nameGood g I' m = true)
              by (apply nameGood_spec; exact Hn).
            assert (Ef : fromL g I' (Name.GranularOrig m w, u) =
                         (inl m, inl (u, w)))
              by (unfold fromL; rewrite Hn'; reflexivity).
            exists (inl (u, w)); split; [apply mem_VW1; exists u; auto |].
            split.
            * eexists; split; [| exact (dec_in' _ _ Ho eq_refl Ef)].
              intros f' Hf'; apply W.Feature.FSet.singleton_spec in Hf'.
              subst f'; apply featsDec_go; auto.
            * apply inDec_lift; exists (Name.GranularOrig m w, u).
              split; [exact Ho | split; [reflexivity | symmetry; exact Ef]].
          + exists (inr u); split; [apply mem_inrV; exists u; auto |].
            assert (Hk : keptL g I' (Name.GranularFeaturePackage m f w, u)
                         = true) by (unfold keptL; cbn [fst isGoodGFP];
                                     rewrite Eg; reflexivity).
            split.
            * eexists; split; [apply W.Feature.FSet.empty_subset |].
              exact (dec_in _ Hh Hk).
            * apply inDec_lift; exists (Name.GranularFeaturePackage m f w, u).
              auto.
        - injection Et as <- <- <-.
          assert (Hk : keptL g I' (Name.Intermediate a1 b c, u) = true)
            by (unfold keptL; cbn [fst]; rewrite Hf; reflexivity).
          exists (inr u); split; [apply mem_inrV; exists u; auto |].
          split; [eexists; split; [apply W.Feature.FSet.empty_subset |];
                  exact (dec_in _ Hh Hk) |].
          apply inDec_lift; eexists; split; [exact Hh |]; split; [exact Hk |].
          reflexivity.
        - injection Et as <- <- <-.
          assert (Hk : keptL g I' (Name.IntermediateF a1 b c d, u) = true)
            by (unfold keptL; cbn [fst]; rewrite Hf; reflexivity).
          exists (inr u); split; [apply mem_inrV; exists u; auto |].
          split; [eexists; split; [apply W.Feature.FSet.empty_subset |];
                  exact (dec_in _ Hh Hk) |].
          apply inDec_lift; eexists; split; [exact Hh |]; split; [exact Hk |].
          reflexivity.
        - injection Et as <- <- <-.
          assert (Hk : keptL g I' (Name.IntermediateA a1 b c d e, u) = true)
            by (unfold keptL; cbn [fst]; rewrite Hf; reflexivity).
          exists (inr u); split; [apply mem_inrV; exists u; auto |].
          split; [eexists; split; [apply W.Feature.FSet.empty_subset |];
                  exact (dec_in _ Hh Hk) |].
          apply inDec_lift; eexists; split; [exact Hh |]; split; [exact Hk |].
          reflexivity.
      Qed.

      Lemma carF_orig : forall q h ws, C.PackageSet.In q (C.inst_real I') ->
          C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
          OrigDep (fromL g I' q) (fst (tgt g I' h ws)) = false.
      Proof.
        intros q h ws Hq Hd.
        destruct (fromL g I' q) as [[n | h0] [x0 | x0]] eqn:Ef;
          try reflexivity.
        rewrite (tgt_inter g I' _ ws (carF_inl_inter g I' _ _ _ _ _ Hq Hd Ef)).
        reflexivity.
      Qed.

      Lemma absorbed_tgt : forall q h ws,
          absorbed g I' (q, (h, ws)) = false -> famGoodOf g I' h = false.
      Proof.
        intros q h ws Ha; unfold absorbed in Ha; cbn beta iota in Ha.
        apply orb_false_iff in Ha; destruct Ha as [Ha _].
        apply orb_false_iff in Ha; exact (proj1 Ha).
      Qed.

      (* An entry of the decoded parent relation: the reduction's, through
         an intermediate, or a carried edge's. *)
      Lemma entry_view : forall a x p,
          W.ParentRel.In ((a, x), p) (decPi (lift (g, r) I') S') ->
          (exists n v m u, a = inl m /\ p = (inl n, inl (v, g v)) /\
             x = inl (u, g u) /\ famGood g I' n v m = true /\
             C.PackageSet.In (Name.Intermediate n v m, u) S' /\
             C.PackageSet.In (Name.GranularOrig n (g v), v) S') \/
          (OrigDep p a = false /\
           inDec (lift (g, r) I') S' p = true /\
           inDec (lift (g, r) I') S' (a, x) = true /\
           forall m, a = inl m -> exists q h ws w u,
             C.PackageSet.In q (C.inst_real I') /\
             C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
             p = fromL g I' q /\ granOf m h = Some w /\ x = inl (u, w) /\
             nameGood g I' m = true).
      Proof.
        intros a x p H; apply mem_decPi in H.
        destruct H as [(n & v & w & m & vs & fs & Hd & Hgo & He)
                     | [(p' & a' & vs & fs & Hd & Ho & Hp & He)
                     | [(n & v & w & f & m & vs & fs & Hd & Hgfp & He)
                     | (p' & f & a' & vs & fs & Hd & Ho & Hp & He)]]].
        - left; destruct (recDepF _ _ _ _ _ _ Hd) as (Hg & -> & ws & -> & _).
          apply mem_chosenInt in He; destruct He as (u & w' & E & Hx & Hi).
          apply mem_VSW in Hx; destruct Hx as (u0 & E' & _).
          injection E' as E1 E2; subst u0 w'; injection E as -> -> ->.
          exists n, v, m, u; auto 7.
        - right; apply mem_chosenAny in He; destruct He as (x0 & E & Hx & Hin).
          injection E as -> -> ->; split; [exact Ho |]; split; [exact Hp |].
          split; [exact Hin |]; intros m ->.
          apply depF_lift in Hd; destruct Hd as [Hd | Hd].
          + apply mem_recF in Hd; destruct Hd as (n & v & m' & ws & _ & _ & E).
            injection E as -> -> _ _; discriminate Ho.
          + apply mem_carF in Hd.
            destruct Hd as (q & h & ws & Hd & Hq & _ & _ & E).
            injection E as Ep Et; exists q, h, ws.
            destruct h as [m' w | m' f w | a1 b c | a1 b c d | a1 b c d e];
              cbn [tgt] in Et.
            * destruct (nameGood g I' m') eqn:Eg; [| discriminate Et].
              injection Et as <- -> _; apply mem_VW1 in Hx.
              destruct Hx as (u & -> & _); exists w, u.
              cbn [granOf]; rewrite NEqb.eqb_refl; auto 7.
            * destruct (gfpGood g I' m' f w) eqn:Eg; [| discriminate Et].
              injection Et as <- -> _; apply mem_VW1 in Hx.
              destruct Hx as (u & -> & _); exists w, u.
              cbn [granOf]; rewrite NEqb.eqb_refl.
              apply gfpGood_spec in Eg; destruct Eg as (Hn & _).
              apply nameGood_spec in Hn; auto 7.
            * discriminate Et.
            * discriminate Et.
            * discriminate Et.
        - left.
          destruct (recDepA _ _ _ _ _ _ _ Hd) as (Hg & -> & ws & -> & _ & Hk).
          apply mem_chosenInt in He; destruct He as (u & w' & E & Hx & Hi).
          apply mem_VSW in Hx; destruct Hx as (u0 & E' & _).
          injection E' as E1 E2; subst u0 w'; injection E as -> -> ->.
          exists n, v, m, u; split; [reflexivity |]; split; [reflexivity |].
          split; [reflexivity |]; split; [exact Hg |]; split; [exact Hi |].
          pose proof Hg as Hg'; apply famGood_spec in Hg'.
          destruct Hg' as (_ & _ & _ & Hin & _).
          assert (Hgg : gfpGood g I' n f (g v) = true).
          { destruct Hk as [Hk | [f' Hk]].
            - apply (allowed_gfp_good n v m n f (g v) v
                       (Name.Intermediate n v m));
                [apply (Hin _ _ ws (S'_real _ Hgfp) Hk) |];
                apply famIs_spec; reflexivity.
            - apply (allowed_gfp_good n v m n f (g v) v
                       (Name.IntermediateA n v f m f'));
                [apply (Hin _ _ ws (S'_real _ Hgfp) Hk) |];
                apply famIs_spec; reflexivity. }
          apply gfpGood_spec in Hgg; destruct Hgg as (_ & _ & Hv).
          destruct (Hv _ (S'_real _ Hgfp)) as (_ & H1 & _).
          exact (S'_single _ _ _ Hgfp H1).
        - right; apply mem_chosenAny in He; destruct He as (x0 & E & Hx & Hin).
          injection E as -> -> ->; split; [exact Ho |].
          split; [unfold hasFeat in Hp; apply andb_true_iff in Hp;
                  exact (proj1 Hp) |].
          split; [exact Hin |]; intros m ->.
          apply depA_lift in Hd; destruct Hd as [Hd | Hd].
          + apply mem_recA in Hd.
            destruct Hd as (n & v & f' & m' & ws & _ & _ & E).
            injection E as -> -> _ _ _; discriminate Ho.
          + apply mem_carA in Hd.
            destruct Hd as (n & f' & w & v & h & ws & Hd & Hq & Ha & Hg & E).
            pose proof (carA_inter g I' _ _ _ _ _ _ Hq Hd Ha Hg) as Hi.
            rewrite (tgt_inter g I' _ ws Hi) in E; discriminate E.
      Qed.

      Lemma root_kept : keptL g I' (C.inst_root I') = true.
      Proof.
        destruct (C.inst_root I') as [h u] eqn:Er.
        destruct h as [n w | n f w | a b c | a b c d | a b c d e];
          unfold keptL; cbn [fst]; try reflexivity.
        1: { cbn [isGoodGFP]; destruct (gfpGood g I' n f w) eqn:Eg;
               [| reflexivity].
             apply gfpGood_spec in Eg; destruct Eg as (_ & Hnr & _).
             destruct (Hnr u Er). }
        all: cbn [famGoodOf famOf].
        all: match goal with
               | |- negb (famGood g I' ?n ?v ?m) = true =>
                   destruct (famGood g I' n v m) eqn:Eg; [| reflexivity];
                   apply famGood_spec in Eg;
                   destruct Eg as (_ & _ & _ & _ & _ & _ & Hr);
                   rewrite Er in Hr; cbn [fst] in Hr;
                   match type of Hr with
                   | famIs ?h _ _ _ = false =>
                       rewrite (proj2 (famIs_spec h n v m) eq_refl) in Hr
                   end; discriminate Hr
               end.
      Qed.

      Theorem lift_complete_at : StructuralHyp (g, r) I' ->
          W.AsReduction.IsResolution (lift (g, r) I')
            (decodeW (lift (g, r) I') S').
      Proof.
        intro Hh; unfold decodeW, W.AsReduction.IsResolution; cbn [fst snd].
        constructor.
        - intros p fs Hp; apply dec_inv in Hp.
          destruct Hp as (q & Hq & Hk & -> & _).
          cbn [lift W.inst_real fst]; apply mem_liftReal.
          exists q; split; [exact (S'_real _ Hq) | auto].
        - cbn [lift W.inst_root fst].
          assert (Hr : C.PackageSet.In (C.inst_root I') S')
            by (destruct HS' as [_ H _ _]; exact H).
          assert (Hf : featsDec (lift (g, r) I') (C.inst_root I') S' =
                       W.Feature.FSet.empty).
          { destruct (C.inst_root I') as [h u] eqn:Er.
            destruct h as [n w | n f w | a b c | a b c d | a b c d e];
              try reflexivity.
            unfold featsDec; destruct (recName (lift (g, r) I') n);
              [| reflexivity].
            apply W.Feature.FSet.ext; intro f; split; intro H;
              [| destruct (W.Feature.FSet.empty_spec H)].
            exfalso; apply mem_featsW in H; destruct H as [H Hrg].
            apply recGFP_lift in Hrg; destruct Hrg as [Hq Hgg].
            pose proof (Hh n w u f Er Hq) as Hb; cbn [fst] in Hb.
            rewrite Hb in Hgg; discriminate Hgg. }
          rewrite <- Hf; exact (dec_in _ Hr root_kept).
        - split.
          + intros p fs_p Hp a vs fs Hd; apply dec_inv in Hp.
            destruct Hp as (q0 & Hq0 & Hk0 & -> & ->).
            apply depF_lift in Hd; destruct Hd as [Hd | Hd].
            * apply mem_recF in Hd.
              destruct Hd as (n & v & m & ws & Hkey & Hg & E).
              injection E as Ep -> -> ->.
              pose proof Hg as Hg'; apply famGood_spec in Hg'.
              destruct Hg' as (Hn & Hm & _).
              apply nameGood_spec in Hn; apply nameGood_spec in Hm.
              rewrite <- (fromL_go n v Hn) in Ep; apply fromL_inj in Ep.
              subst q0; rewrite (fromL_go n v Hn).
              assert (Hc : exists u, C.VSet.In u ws /\
                  C.PackageSet.In (Name.Intermediate n v m, u) S' /\
                  C.PackageSet.In (Name.GranularOrig m (g u), u) S' /\
                  forall f, C.DependencyRel.In
                    (go g n v, (Name.IntermediateF n v m f, ws))
                    (C.inst_deps I') ->
                  C.PackageSet.In (Name.GranularFeaturePackage m f (g u), u)
                    S' /\ gfpGood g I' m f (g u) = true)
                by (destruct Hkey as [Hk | [f Hk]];
                    [exact (choiceF _ _ _ _ _ Hg Hq0 Hk (or_introl eq_refl))
                    | exact (choiceF _ _ _ _ _ Hg Hq0 Hk
                               (or_intror (ex_intro _ f eq_refl)))]).
              destruct Hc as (u & Hu & Hi & Ho & Hfeat).
              exists (inl (u, g u)); split; [apply mem_VSW; exists u; auto |].
              split.
              -- eexists; split;
                   [| exact (dec_in' _ _ Ho eq_refl (fromL_go m u Hm))].
                 intros f Hf; apply mem_embedFS, Lifting.mem_gatherF in Hf.
                 apply featsDec_go; [exact Ho | exact Hm | exact (Hfeat _ Hf)].
              -- apply mem_decPi; left.
                 exists n, v, (g v), m, (VSW g ws),
                   (embedFS (Lifting.gatherF (C.inst_deps I') (go g n v) n v m
                               ws)).
                 split.
                 { apply depF_lift; left; apply mem_recF.
                   exists n, v, m, ws; auto. }
                 split; [exact Hq0 |].
                 apply mem_chosenInt; exists u, (g u); split; [reflexivity |].
                 split; [apply mem_VSW; exists u; auto | exact Hi].
            * apply mem_carF in Hd.
              destruct Hd as (q & h & ws & Hd & Hq & Ha & Hng & E).
              injection E as Ep Et; apply fromL_inj in Ep; subst q0.
              destruct (S'_dep _ _ _ Hq0 Hd) as [u [Hu Hhu]].
              destruct (tgt_complete h ws u a vs fs Hhu Hu
                          (absorbed_tgt _ _ _ Ha) (eq_sym Et))
                as (x & Hx & [fs' [Hs HS]] & Hin).
              exists x; split; [exact Hx |]; split; [exists fs'; auto |].
              apply mem_decPi; right; left.
              exists (fromL g I' q), a, vs, fs; split.
              { apply depF_lift; right; apply mem_carF.
                exists q, h, ws; repeat split; auto.
                rewrite <- Et; reflexivity. }
              split; [pose proof (carF_orig _ _ ws Hq Hd) as Ho;
                      rewrite <- Et in Ho; exact Ho |].
              split; [apply inDec_lift; exists q; auto |].
              apply mem_chosenAny; exists x; auto.
          + intros p fs_p Hp f Hf a vs fs Hd; apply dec_inv in Hp.
            destruct Hp as (q0 & Hq0 & Hk0 & Ep & ->).
            destruct q0 as [[n0 w0 | a1 b c | a1 b c | a1 b c d | a1 b c d e]
                            v0]; cbn [featsDec] in Hf;
              try destruct (W.Feature.FSet.empty_spec Hf).
            destruct (recName (lift (g, r) I') n0) eqn:Er;
              [| destruct (W.Feature.FSet.empty_spec Hf)].
            pose proof Er as Er'; apply recName_lift in Er'.
            destruct Er' as [Hn0 _].
            assert (Ef0 : fromL g I' (Name.GranularOrig n0 w0, v0) =
                          (inl n0, inl (v0, w0)))
              by (unfold fromL; rewrite Hn0; reflexivity).
            assert (Ep' : p = (inl n0, inl (v0, w0)))
              by (rewrite Ep; exact Ef0).
            clear Ep; subst p.
            apply mem_featsW in Hf; destruct Hf as [Hgfp Hrg].
            apply recGFP_lift in Hrg; destruct Hrg as [_ Hgg].
            apply depA_lift in Hd; destruct Hd as [Hd | Hd].
            * apply mem_recA in Hd.
              destruct Hd as (n & v & f' & m & ws & Hkey & Hg & E).
              injection E as -> -> Ew <- -> -> ->.
              subst w0.
              assert (Hc : exists u, C.VSet.In u ws /\
                  C.PackageSet.In (Name.Intermediate n v m, u) S' /\
                  C.PackageSet.In (Name.GranularOrig m (g u), u) S' /\
                  forall f'', C.DependencyRel.In
                    (gfp g n f v, (Name.IntermediateA n v f m f'', ws))
                    (C.inst_deps I') ->
                  C.PackageSet.In (Name.GranularFeaturePackage m f'' (g u), u)
                    S' /\ gfpGood g I' m f'' (g u) = true)
                by (destruct Hkey as [Hk | [f'' Hk]];
                    [exact (choiceA _ _ _ _ _ _ Hg Hgfp Hk (or_introl eq_refl))
                    | exact (choiceA _ _ _ _ _ _ Hg Hgfp Hk
                               (or_intror (ex_intro _ f'' eq_refl)))]).
              destruct Hc as (u & Hu & Hi & Ho & Hfeat).
              pose proof Hg as Hg'; apply famGood_spec in Hg'.
              destruct Hg' as (_ & Hm & _); apply nameGood_spec in Hm.
              exists (inl (u, g u)); split; [apply mem_VSW; exists u; auto |].
              split.
              -- eexists; split;
                   [| exact (dec_in' _ _ Ho eq_refl (fromL_go m u Hm))].
                 intros f'' Hf''.
                 apply mem_embedFS, Lifting.mem_gatherA in Hf''.
                 apply featsDec_go;
                   [exact Ho | exact Hm | exact (Hfeat _ Hf'')].
              -- apply mem_decPi; right; right; left.
                 exists n, v, (g v), f, m, (VSW g ws),
                   (embedFS (Lifting.gatherA (C.inst_deps I') (gfp g n f v)
                               n v f m ws)).
                 split.
                 { apply depA_lift; left; apply mem_recA.
                   exists n, v, f, m, ws; auto. }
                 split; [exact Hgfp |].
                 apply mem_chosenInt; exists u, (g u); split; [reflexivity |].
                 split; [apply mem_VSW; exists u; auto | exact Hi].
            * apply mem_carA in Hd.
              destruct Hd as (n & f' & w & v & h & ws & Hd & Hq & Ha & Hg & E).
              injection E as <- <- <- <- Et.
              destruct (S'_dep _ _ _ Hgfp Hd) as [u [Hu Hhu]].
              destruct (tgt_complete h ws u a vs fs Hhu Hu
                          (absorbed_tgt _ _ _ Ha) (eq_sym Et))
                as (x & Hx & [fs' [Hs HS]] & Hin).
              exists x; split; [exact Hx |]; split; [exists fs'; auto |].
              apply mem_decPi; right; right; right.
              exists (inl n0, inl (v0, w0)), f, a, vs, fs; split.
              { apply depA_lift; right; apply mem_carA.
                exists n0, f, w0, v0, h, ws; repeat split; auto.
                rewrite <- Et; reflexivity. }
              split.
              { pose proof (carA_inter g I' _ _ _ _ _ _ Hq Hd Ha Hg) as Hi.
                rewrite (tgt_inter g I' _ ws Hi) in Et.
                injection Et as -> _ _; reflexivity. }
              split.
              { unfold hasFeat; apply andb_true_iff; split.
                - apply inDec_lift; exists (Name.GranularOrig n0 w0, v0).
                  split; [exact Hq0 |]; split; [exact Hk0 |].
                  symmetry; exact Ef0.
                - apply andb_true_iff; split;
                    [apply C.PackageSet.mem_spec; exact Hgfp |].
                  apply recGFP_lift; split; [exact Hq | exact Hg]. }
              apply mem_chosenAny; exists x; auto.
        - intros a x x' p H1 H2.
          destruct (entry_view _ _ _ H1)
            as [(n & v & m & u & -> & -> & -> & _ & Hi & _)
               | (Ho & _ & Hx & Hv)];
          destruct (entry_view _ _ _ H2)
            as [(n' & v' & m' & u' & E1 & E2 & -> & _ & Hi' & _)
               | (Ho' & _ & Hx' & Hv')].
          + injection E1 as <-; injection E2 as <- <- _.
            rewrite (S'_uniq _ _ _ Hi Hi'); reflexivity.
          + discriminate Ho'.
          + subst a p; discriminate Ho.
          + destruct a as [m | h].
            * destruct (Hv m eq_refl) as (q & h & ws & w & u & Hq & Hd & Ep & Eg
                                         & -> & Hm).
              destruct (Hv' m eq_refl)
                as (q' & h' & ws' & w' & u' & Hq' & Hd' & Ep' & Eg' & -> & _).
              rewrite Ep in Ep'; apply fromL_inj in Ep'; subst q'.
              apply nameGood_spec in Hm; destruct Hm as [_ Hm].
              pose proof (Hm _ _ _ _ _ Hq Hd Hd') as Es.
              rewrite Eg, Eg' in Es; cbn [sameGran] in Es.
              apply GEqb.eqb_true_iff in Es; subst w'.
              apply inDec_lift in Hx, Hx'.
              destruct Hx as (q1 & Hq1 & _ & E1).
              destruct Hx' as (q2 & Hq2 & _ & E2).
              destruct (fromL_inl q1 m (inl (u, w)) (eq_sym E1))
                as (w1 & v1 & -> & E1' & _).
              destruct (fromL_inl q2 m (inl (u', w)) (eq_sym E2))
                as (w2 & v2 & -> & E2' & _).
              injection E1' as <- <-; injection E2' as <- E; subst w2.
              rewrite (S'_uniq _ _ _ Hq1 Hq2); reflexivity.
            * apply inDec_lift in Hx, Hx'.
              destruct Hx as (q1 & Hq1 & _ & E1).
              destruct Hx' as (q2 & Hq2 & _ & E2).
              destruct (fromL_inr q1 h x (eq_sym E1)) as (u1 & -> & ->).
              destruct (fromL_inr q2 h x' (eq_sym E2)) as (u2 & -> & ->).
              rewrite (S'_uniq _ _ _ Hq1 Hq2); reflexivity.
        - intros a x1 x2 fs1 fs2 H1 H2 Hne Hgr.
          apply dec_inv in H1, H2.
          destruct H1 as (q1 & Hq1 & _ & E1 & _).
          destruct H2 as (q2 & Hq2 & _ & E2 & _).
          apply Hne; destruct a as [n | h].
          + destruct (fromL_inl q1 n x1 (eq_sym E1)) as (w1 & v1 & -> & -> & _).
            destruct (fromL_inl q2 n x2 (eq_sym E2)) as (w2 & v2 & -> & -> & _).
            cbn [lift W.inst_gran granW] in Hgr; injection Hgr as <-.
            rewrite (S'_uniq _ _ _ Hq1 Hq2); reflexivity.
          + destruct (fromL_inr q1 h x1 (eq_sym E1)) as (u1 & -> & ->).
            destruct (fromL_inr q2 h x2 (eq_sym E2)) as (u2 & -> & ->).
            rewrite (S'_uniq _ _ _ Hq1 Hq2); reflexivity.
        - intros a x fs1 fs2 H1 H2.
          apply dec_inv in H1, H2.
          destruct H1 as (q1 & Hq1 & _ & E1 & ->).
          destruct H2 as (q2 & Hq2 & _ & E2 & ->).
          rewrite E1 in E2; apply fromL_inj in E2; subst q2; reflexivity.
        - intros p fs f Hp Hf; apply dec_inv in Hp.
          destruct Hp as (q & Hq & _ & -> & ->).
          destruct q as [[n w | a1 b c | a1 b c | a1 b c d | a1 b c d e] v];
            cbn [featsDec] in Hf; try destruct (W.Feature.FSet.empty_spec Hf).
          destruct (recName (lift (g, r) I') n) eqn:Er;
            [| destruct (W.Feature.FSet.empty_spec Hf)].
          apply recName_lift in Er; destruct Er as [Hn _].
          apply mem_featsW in Hf; destruct Hf as [_ Hrg].
          unfold recGFP in Hrg; apply W.Feature.SupportRel.mem_spec in Hrg.
          unfold fromL; rewrite Hn; exact Hrg.
        - intros [a x] p H.
          destruct (entry_view _ _ _ H)
            as [(n & v & m & u & -> & -> & -> & Hg & Hi & Hgo)
               | (_ & Hp & Hx & _)].
          + pose proof Hg as Hg'; apply famGood_spec in Hg'.
            destruct Hg' as (Hn & Hm & _ & _ & _ & Hpk & _).
            apply nameGood_spec in Hn; apply nameGood_spec in Hm.
            assert (Hf : famIs (fst (Name.Intermediate n v m, u)) n v m = true)
              by (apply famIs_spec; reflexivity).
            pose proof (Hpk _ (S'_real _ Hi) Hf) as Hk; apply pkgOK_Int in Hk.
            pose proof (S'_single _ _ _ Hi (proj1 Hk)) as Ho.
            split; eexists.
            * exact (dec_in' _ _ Ho eq_refl (fromL_go m u Hm)).
            * exact (dec_in' _ _ Hgo eq_refl (fromL_go n v Hn)).
          + split; [exact (inDec_dec _ Hx) | exact (inDec_dec _ Hp)].
      Qed.
    End Complete.
  End Main.

  Section RoundTrip.
    Variable I : CF.Inst.

    Lemma rt_edge_gran : forall q h ws n w,
        C.DependencyRel.In (q, (h, ws)) (reduceDeps I) ->
        granOf n h = Some w -> w = CF.inst_gran I (snd q).
    Proof.
      intros q h ws n w Hd Hg; apply mem_reduceDeps in Hd.
      inversion Hd; subst; cbn [granOf snd] in *; try discriminate Hg;
        destruct (NEqb.eqb _ _); try discriminate Hg;
        injection Hg as <-; reflexivity.
    Qed.

    Lemma rt_nameGood : forall n,
        nameGood (CF.inst_gran I) (reduce I) n = true.
    Proof.
      intro n; apply nameGood_spec; split.
      - intros w v Hq; unfold reduce in Hq; cbn [C.inst_real] in Hq.
        apply mem_reduceReal in Hq; inversion Hq; subst.
        split; [reflexivity |].
        intros h ws Hd; unfold reduce in Hd; cbn [C.inst_deps] in Hd.
        apply mem_reduceDeps in Hd; inversion Hd; subst; reflexivity.
      - intros q h1 ws1 h2 ws2 _ Hd1 Hd2; unfold sameGran.
        destruct (granOf n h1) as [w1 |] eqn:E1;
          destruct (granOf n h2) as [w2 |] eqn:E2; try reflexivity.
        rewrite (rt_edge_gran _ _ _ _ _ Hd1 E1),
          (rt_edge_gran _ _ _ _ _ Hd2 E2).
        apply GEqb.eqb_refl.
    Qed.

    Lemma rt_gfpGood : forall n f w,
        gfpGood (CF.inst_gran I) (reduce I) n f w = true.
    Proof.
      intros n f w; apply gfpGood_spec; split;
        [apply nameGood_spec, rt_nameGood |]; split.
      - intros v E; unfold reduce in E; cbn [C.inst_root] in E.
        unfold embedOrigPkg in E; destruct (CF.inst_root I); discriminate E.
      - intros v Hq; unfold reduce in Hq; cbn [C.inst_real] in Hq.
        apply mem_reduceReal in Hq; inversion Hq; subst.
        match goal with
        | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
            apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H;
            destruct H as [Hs Hr]
        end.
        split; [reflexivity |]; split.
        + unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
          exact (EdgeSupport _ _ _ _ Hs Hr).
        + intros h ws Hd; unfold reduce in Hd; cbn [C.inst_deps] in Hd.
          apply mem_reduceDeps in Hd; inversion Hd; subst; try reflexivity.
          unfold gfpEdge; rewrite NEqb.eqb_refl, GEqb.eqb_refl.
          cbn [andb]; apply C.VSet.mem_spec, mem_singVS; reflexivity.
    Qed.

    Lemma rt_famGood : forall n v m,
        (exists vs fs, CF.Feature.ParameterisedDependencyRel.In
           ((n, v), (m, (vs, fs))) (CF.inst_depsF I)) \/
        (exists f vs fs, CF.Feature.AdditionalDependencyRel.In
           (((n, v), f), (m, (vs, fs))) (CF.inst_depsA I)) ->
        famGood (CF.inst_gran I) (reduce I) n v m = true.
    Proof.
      intros n v m Hdep; apply famGood_spec.
      split; [apply nameGood_spec, rt_nameGood |].
      split; [apply nameGood_spec, rt_nameGood |].
      split; [| split; [| split; [| split]]].
      - destruct Hdep as [(vs & fs & Hd) | (f & vs & fs & Hd)].
        + exists (go (CF.inst_gran I) n v, (Name.Intermediate n v m,
                                              embedVS vs)).
          split; [unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps;
                  exact (EdgeFDepToIntermediate _ _ _ _ _ _ Hd) |].
          left; apply keyF_spec; exists (embedVS vs); left; reflexivity.
        + exists (gfp (CF.inst_gran I) n f v, (Name.Intermediate n v m,
                                                 embedVS vs)).
          split; [unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps;
                  exact (EdgeADepToIntermediate _ _ _ _ _ _ _ Hd) |].
          right; apply keyA_spec; exists (embedVS vs), f; left; reflexivity.
      - intros q h ws _ Hd Hf; apply famIs_spec in Hf.
        unfold reduce in Hd; cbn [C.inst_deps] in Hd.
        apply mem_reduceDeps in Hd; inversion Hd; subst;
          cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
          unfold allowedIn, go, gfp.
        + rewrite pkEqb_refl; reflexivity.
        + rewrite pkEqb_refl; reflexivity.
        + apply orb_true_iff; right; cbn beta iota; apply famIs_spec.
          reflexivity.
        + apply orb_true_iff; right; cbn beta iota.
          rewrite pkEqb_refl, rt_gfpGood; reflexivity.
        + rewrite pkEqb_refl, rt_gfpGood; reflexivity.
        + apply orb_true_iff; right; cbn beta iota; apply famIs_spec.
          reflexivity.
      - intros q h ws Hd Hk u Hu; unfold reduce in Hd; cbn [C.inst_deps] in Hd.
        unfold reduce; cbn [C.inst_real]; rewrite !mem_reduceReal.
        destruct Hk as [Hk | Hk].
        + apply keyF_spec in Hk; destruct Hk as [ws' [E | [f E]]];
            injection E as -> -> ->; apply mem_reduceDeps in Hd;
            inversion Hd; subst; apply mem_embedVS in Hu.
          * split; eapply RealFIntermediate; eassumption.
          * split; [eapply RealFIntermediate | eapply RealFIntermediateF];
              eassumption.
        + apply keyA_spec in Hk; destruct Hk as [ws' [f [E | [f' E]]]];
            injection E as -> -> ->; apply mem_reduceDeps in Hd;
            inversion Hd; subst; apply mem_embedVS in Hu.
          * split; eapply RealAIntermediate; eassumption.
          * split; [eapply RealAIntermediate | eapply RealAIntermediateA];
              eassumption.
      - intros q Hq Hf; unfold reduce in Hq; cbn [C.inst_real] in Hq.
        apply mem_reduceReal in Hq; inversion Hq; subst;
          cbn [fst] in Hf; apply famIs_spec in Hf; cbn [famOf] in Hf;
          try discriminate Hf; injection Hf as -> -> ->.
        + apply pkgOK_Int; unfold reduce; cbn [C.inst_deps]; split.
          * apply mem_reduceDeps; eapply EdgeFIntermediateToOrig; eassumption.
          * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
              reflexivity.
        + apply pkgOK_IntF; unfold reduce; cbn [C.inst_deps].
          split; [apply mem_reduceDeps; eapply EdgeFIntermediateToFeat;
                  eassumption |].
          split; [apply mem_reduceDeps;
                  eapply EdgeFIntermediateFeatToIntermediate; eassumption |].
          split; [| split; [apply rt_gfpGood |]].
          * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
              [left | right]; reflexivity.
          * apply hasE4_spec; exists (embedVS vs); apply mem_reduceDeps.
            eapply EdgeFDepToIntermediateFeat; eassumption.
        + apply pkgOK_Int; unfold reduce; cbn [C.inst_deps]; split.
          * apply mem_reduceDeps; eapply EdgeAIntermediateToOrig; eassumption.
          * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
              reflexivity.
        + apply pkgOK_IntA; unfold reduce; cbn [C.inst_deps].
          split; [apply mem_reduceDeps; eapply EdgeAIntermediateToFeat;
                  eassumption |].
          split; [apply mem_reduceDeps;
                  eapply EdgeAIntermediateFeatToIntermediate; eassumption |].
          split; [| split; [apply rt_gfpGood |]].
          * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
              [left | right]; reflexivity.
          * apply hasE9_spec; exists (embedVS vs); apply mem_reduceDeps.
            eapply EdgeADepToIntermediateFeat; eassumption.
      - unfold reduce; cbn [C.inst_root]; unfold embedOrigPkg.
        destruct (CF.inst_root I); reflexivity.
    Qed.

    Lemma rt_absorbed : forall e, C.DependencyRel.In e (reduceDeps I) ->
        absorbed (CF.inst_gran I) (reduce I) e = true.
    Proof.
      intros [q [h ws]] Hd; pose proof Hd as Hd'; apply mem_reduceDeps in Hd.
      unfold absorbed; cbn beta iota.
      inversion Hd; subst.
      all: try (apply orb_true_iff; left; apply orb_true_iff; left;
                unfold famGoodOf; cbn [famOf]; apply rt_famGood;
                solve [left; eauto | right; eauto]).
      all: try (apply orb_true_iff; left; apply orb_true_iff; right;
                unfold famGoodOf; cbn [famOf fst]; apply rt_famGood;
                solve [left; eauto | right; eauto]).
      apply orb_true_iff; right; rewrite rt_gfpGood, NEqb.eqb_refl,
        GEqb.eqb_refl; reflexivity.
    Qed.

    Lemma rt_VSW : forall vs,
        VSW (CF.inst_gran I) (embedVS vs) = embedVSW (CF.inst_gran I) vs.
    Proof.
      intro vs; apply W.VSet.ext; intro x; rewrite mem_VSW, mem_embedVSW.
      split; intros [u [-> Hu]]; exists u; split; auto;
        apply mem_embedVS; exact Hu.
    Qed.

    Lemma rt_real : liftReal (CF.inst_gran I) (reduce I) =
        SOp.map (embedPkgW (CF.inst_gran I)) (CF.inst_real I).
    Proof.
      apply W.PackageSet.ext; intro p; rewrite mem_liftReal, SOp.mem_map.
      unfold reduce; cbn [C.inst_real]; split.
      - intros (q & Hq & Hk & ->); pose proof Hq as Hq'.
        apply mem_reduceReal in Hq; inversion Hq; subst;
          unfold keptL in Hk; cbn [fst isGoodGFP famGoodOf famOf] in Hk.
        + exists (n, v); split.
          * match goal with
            | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
                apply CF.Feature.Reduction.mem_reduceReal_orig in H; exact H
            end.
          * unfold fromL; rewrite rt_nameGood; reflexivity.
        + rewrite rt_gfpGood in Hk; discriminate Hk.
        + rewrite rt_famGood in Hk; [discriminate Hk | left; eauto].
        + rewrite rt_famGood in Hk; [discriminate Hk | left; eauto].
        + rewrite rt_famGood in Hk; [discriminate Hk | right; eauto].
        + rewrite rt_famGood in Hk; [discriminate Hk | right; eauto].
      - intros [[n v] [Hr ->]].
        exists (Name.GranularOrig n (CF.inst_gran I v), v); split.
        + apply mem_reduceReal, RealOrig.
          apply CF.Feature.Reduction.mem_reduceReal_orig; exact Hr.
        + split; [reflexivity |].
          unfold fromL; rewrite rt_nameGood; reflexivity.
    Qed.

    Lemma rt_support : liftSupport (CF.inst_gran I) (reduce I) =
        SOs.map (fun '(p, f) => (embedPkgW (CF.inst_gran I) p, f))
          (Lifting.restrictReal (CF.inst_real I) (CF.inst_support I)).
    Proof.
      apply W.Feature.SupportRel.ext; intros [p f].
      rewrite mem_liftSupport, SOs.mem_map; unfold reduce; cbn [C.inst_real].
      split.
      - intros (n & w & v & -> & Hq & _).
        apply mem_reduceReal in Hq; inversion Hq; subst.
        match goal with
        | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
            apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H;
            destruct H as [Hs Hr]
        end.
        exists ((n, v), f); split; [| reflexivity].
        apply Lifting.mem_restrictReal; auto.
      - intros [[[n v] f'] [Hs E]]; cbn beta iota in E.
        injection E as -> <-; apply Lifting.mem_restrictReal in Hs.
        destruct Hs as [Hs Hr].
        exists n, (CF.inst_gran I v), v; split; [reflexivity |].
        split; [| apply rt_gfpGood].
        apply mem_reduceReal, RealFeaturePackage.
        apply CF.Feature.Reduction.mem_reduceReal_featurePackage; auto.
    Qed.

    Lemma rt_carF : forall d, ~ W.Feature.ParameterisedDependencyRel.In d
        (SOeF.filterMap (carF (CF.inst_gran I) (reduce I))
           (C.inst_deps (reduce I))).
    Proof.
      intros d H; apply mem_carF in H.
      destruct H as (q & h & ws & Hd & _ & Ha & _).
      rewrite (rt_absorbed _ Hd) in Ha; discriminate Ha.
    Qed.

    Lemma rt_carA : forall d, ~ W.Feature.AdditionalDependencyRel.In d
        (SOeA.filterMap (carA (CF.inst_gran I) (reduce I))
           (C.inst_deps (reduce I))).
    Proof.
      intros d H; apply mem_carA in H.
      destruct H as (n & f & w & v & h & ws & Hd & _ & Ha & _).
      rewrite (rt_absorbed _ Hd) in Ha; discriminate Ha.
    Qed.

    Lemma rt_depsF : liftDepsF (CF.inst_gran I) (reduce I) =
        SOdF.map (fun '(p, (m, (vs, fs))) =>
            (embedPkgW (CF.inst_gran I) p,
             (inl m, (embedVSW (CF.inst_gran I) vs, embedFS fs))))
          (Lifting.mergeDepsF (CF.inst_depsF I)).
    Proof.
      apply W.Feature.ParameterisedDependencyRel.ext; intro d.
      unfold liftDepsF; rewrite W.Feature.ParameterisedDependencyRel.union_spec,
        SOdF.mem_map.
      split.
      - intros [H | H]; [| destruct (rt_carF _ H)].
        apply mem_recF in H; destruct H as (n & v & m & ws & Hk & _ & ->).
        unfold reduce in Hk; cbn [C.inst_deps] in Hk.
        destruct Hk as [Hk | [f Hk]]; apply mem_reduceDeps in Hk;
          inversion Hk; subst;
          exists ((n, v), (m, (vs, Lifting.mergedFsF (CF.inst_depsF I)
                                  (n, v) m vs)));
          (split; [eapply Lifting.mergeDepsF_of; eassumption |]);
          cbn beta iota; unfold go, reduce; cbn [C.inst_deps];
          rewrite rt_VSW, Lifting.gatherF_reduceDeps; reflexivity.
      - intros [[[n v] [m [vs fs]]] [Hd ->]]; cbn beta iota; left.
        apply Lifting.mem_mergeDepsF in Hd; destruct Hd as [[fs0 Hd] ->].
        apply mem_recF; exists n, v, m, (embedVS vs); split.
        + left; unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
          exact (EdgeFDepToIntermediate _ _ _ _ _ _ Hd).
        + split; [apply rt_famGood; left; eauto |].
          unfold go, reduce; cbn [C.inst_deps].
          rewrite rt_VSW, Lifting.gatherF_reduceDeps; reflexivity.
    Qed.

    Lemma rt_depsA : liftDepsA (CF.inst_gran I) (reduce I) =
        SOdA.map (fun '((p, f), (m, (vs, fs))) =>
            ((embedPkgW (CF.inst_gran I) p, f),
             (inl m, (embedVSW (CF.inst_gran I) vs, embedFS fs))))
          (Lifting.mergeDepsA (CF.inst_depsA I)).
    Proof.
      apply W.Feature.AdditionalDependencyRel.ext; intro d.
      unfold liftDepsA; rewrite W.Feature.AdditionalDependencyRel.union_spec,
        SOdA.mem_map.
      split.
      - intros [H | H]; [| destruct (rt_carA _ H)].
        apply mem_recA in H; destruct H as (n & v & f & m & ws & Hk & _ & ->).
        unfold reduce in Hk; cbn [C.inst_deps] in Hk.
        destruct Hk as [Hk | [f' Hk]]; apply mem_reduceDeps in Hk;
          inversion Hk; subst;
          exists (((n, v), f), (m, (vs, Lifting.mergedFsA (CF.inst_depsA I)
                                       ((n, v), f) m vs)));
          (split; [eapply Lifting.mergeDepsA_of; eassumption |]);
          cbn beta iota; unfold gfp, reduce; cbn [C.inst_deps];
          rewrite rt_VSW, Lifting.gatherA_reduceDeps; reflexivity.
      - intros [[[[n v] f] [m [vs fs]]] [Hd ->]]; cbn beta iota; left.
        apply Lifting.mem_mergeDepsA in Hd; destruct Hd as [[fs0 Hd] ->].
        apply mem_recA; exists n, v, f, m, (embedVS vs); split.
        + left; unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
          exact (EdgeADepToIntermediate _ _ _ _ _ _ _ Hd).
        + split; [apply rt_famGood; right; eauto |].
          unfold gfp, reduce; cbn [C.inst_deps].
          rewrite rt_VSW, Lifting.gatherA_reduceDeps; reflexivity.
    Qed.

    Theorem lift_round_trip :
        lift (CF.AsLift.liftInput I) (CF.AsReduction.reduce I) =
        embedW (CF.AsLift.normalForm I).
    Proof.
      unfold lift, embedW, CF.AsLift.liftInput, CF.AsLift.normalForm,
        Lifting.normalForm, CF.AsReduction.reduce; cbv zeta.
      cbn [fst snd CF.inst_real CF.inst_support CF.inst_depsF CF.inst_depsA
           CF.inst_gran CF.inst_root].
      rewrite rt_real, rt_support, rt_depsF, rt_depsA; f_equal.
      change (C.inst_root (reduce I)) with
        (embedOrigPkg (CF.inst_gran I) (CF.inst_root I)).
      unfold embedOrigPkg, fromL.
      destruct (CF.inst_root I) as [n v]; rewrite rt_nameGood; reflexivity.
    Qed.

    Theorem structural_hyp_reduce :
        CF.AsReduction.SoundnessHyp I ->
        StructuralHyp (CF.AsLift.liftInput I) (CF.AsReduction.reduce I).
    Proof.
      intros Hs n w v f Er Hq; exfalso.
      unfold CF.AsReduction.reduce, reduce in Er, Hq.
      cbn [C.inst_root C.inst_real] in Er, Hq.
      unfold CF.AsReduction.SoundnessHyp in Hs.
      destruct (CF.inst_root I) as [rn rv] eqn:Er0; cbn in Er.
      injection Er as <- <- <-.
      apply mem_reduceReal in Hq; inversion Hq; subst.
      match goal with
      | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
          apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H;
          destruct H as [Hsp _]
      end.
      apply (Hs f); try rewrite Er0; exact Hsp.
    Qed.
  End RoundTrip.

  Theorem lift_correct_all : forall x I', StructuralHyp x I' ->
      Sound (lift x I') I' /\ Complete (lift x I') I'.
  Proof.
    intros [g r] I' Hh; split; [apply lift_sound |].
    intros S' HS'; exact (lift_complete_at g r I' S' HS' Hh).
  Qed.

  Module AsCarryingLift <: S.IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip I (_ : CF.AsLift.RoundTripHyp I) :
        lift (CF.AsLift.liftInput I) (CF.AsReduction.reduce I) =
        embedW (CF.AsLift.normalForm I) := lift_round_trip I.

    Definition StructuralHyp := StructuralHyp.
    Definition structural_hyp_reduce I (Hs : CF.AsReduction.SoundnessHyp I)
        (_ : CF.AsReduction.CompletenessHyp I)
        (_ : CF.AsLift.RoundTripHyp I) :
        StructuralHyp (CF.AsLift.liftInput I) (CF.AsReduction.reduce I) :=
      structural_hyp_reduce I Hs.

    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' -> Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ Hh; exact (lift_correct_all x I' Hh). Qed.
  End AsCarryingLift.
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
     why StructuralHyp asks that the lift recognise no real feature
     package of the root (see Liftability). *)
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

(* Why StructuralHyp cannot be True.  Example (d), a reduction whose root
   supports a feature, is liftable: the lift of the same instance with one
   redundant edge, which makes the root's feature package unrecognised, is
   sound and complete for it.  But Round-Trip fixes every carrying lift of
   (d) to its embedded normal form, which recognises that feature, and the
   core resolution that takes it then decodes to a root with a feature. *)
Module Liftability.
  Import Examples.
  Module NL := NatCarryLift.

  Lemma nameEq_iff : forall n m, nameEq n m = true <-> n = m.
  Proof.
    intros n m; unfold nameEq; rewrite <- R.Name.compare_eq_iff.
    destruct (R.Name.compare n m); split; congruence.
  Qed.

  Lemma coreOK_spec : forall I' l,
      coreOK I' l = true <-> C.IsResolution I' (C.PackageSet.ofList l).
  Proof.
    intros [R' D' r] l; unfold coreOK; cbv zeta.
    cbn [C.inst_real C.inst_deps C.inst_root].
    rewrite !andb_true_iff, !forallb_forall; split.
    - intros [[[Hs Hr] Hd] Hu]; constructor;
        cbn [C.inst_real C.inst_deps C.inst_root].
      + intros p Hp; apply C.PackageSet.mem_ofList in Hp.
        apply C.PackageSet.mem_spec; exact (Hs p Hp).
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros p Hp n vs He; apply NL.SOeF.elements_in in He.
        specialize (Hd _ He); cbv beta iota in Hd.
        apply orb_true_iff in Hd; destruct Hd as [Hd | Hd].
        * apply C.PackageSet.mem_spec in Hp; rewrite Hp in Hd.
          discriminate Hd.
        * apply existsb_exists in Hd; destruct Hd as [[m w] [Hq Hm]].
          apply andb_true_iff in Hm; destruct Hm as [Hn Hw];
            cbn [fst snd] in Hn, Hw.
          apply nameEq_iff in Hn; subst m; exists w; split;
            [apply C.VSet.mem_spec; exact Hw
            | apply C.PackageSet.mem_ofList; exact Hq].
      + intros n v v' Hv Hv'; apply C.PackageSet.mem_ofList in Hv, Hv'.
        specialize (Hu _ Hv); cbv beta in Hu; rewrite forallb_forall in Hu.
        specialize (Hu _ Hv'); cbn [fst snd] in Hu.
        apply orb_true_iff in Hu; destruct Hu as [Hu | Hu].
        * rewrite (proj2 (nameEq_iff n n) eq_refl) in Hu; discriminate Hu.
        * apply PeanoNat.Nat.eqb_eq in Hu; exact Hu.
    - intros [Hs Hr Hd Hu]; cbn [C.inst_real C.inst_deps C.inst_root] in *.
      split; [split; [split |] |].
      + intros p Hp; apply C.PackageSet.mem_spec, Hs.
        apply C.PackageSet.mem_ofList; exact Hp.
      + apply C.PackageSet.mem_spec; exact Hr.
      + intros [p [n vs]] He; apply NL.SOeF.elements_in in He.
        cbv beta iota; apply orb_true_iff.
        destruct (C.PackageSet.mem p (C.PackageSet.ofList l)) eqn:Hp;
          [right | left; reflexivity].
        apply C.PackageSet.mem_spec in Hp.
        destruct (Hd p Hp n vs He) as [w [Hw HwS]].
        apply existsb_exists; exists (n, w); split;
          [apply C.PackageSet.mem_ofList; exact HwS |].
        cbn [fst snd]; apply andb_true_iff; split;
          [apply nameEq_iff; reflexivity | apply C.VSet.mem_spec; exact Hw].
      + intros [n v] Hv; cbv beta; apply forallb_forall.
        intros [n' v'] Hv'; cbn [fst snd]; apply orb_true_iff.
        destruct (nameEq n n') eqn:E; [right | left; reflexivity].
        apply nameEq_iff in E; subst n'.
        apply PeanoNat.Nat.eqb_eq; apply (Hu n v v');
          apply C.PackageSet.mem_ofList; assumption.
  Qed.

  Definition cd := R.reduce Id.
  Definition selfE : C.DependencyElt.t :=
    (fp 1 true 1, (R.Name.GranularFeaturePackage 1 true 0, cvs [1])).
  Definition cd' : C.Inst :=
    C.MkInst (C.inst_real cd) (C.DependencyRel.add selfE (C.inst_deps cd))
      (C.inst_root cd).

  Lemma res_cd' : forall S, C.IsResolution cd' S <-> C.IsResolution cd S.
  Proof.
    intro S; split; intros [Hs Hr Hd Hu]; constructor; try assumption.
    - intros p Hp n ws He; apply (Hd p Hp).
      apply C.DependencyRel.add_spec; right; exact He.
    - intros p Hp n ws He; apply C.DependencyRel.add_spec in He.
      destruct He as [E | He]; [| exact (Hd _ Hp _ _ He)].
      unfold selfE, fp, cvs in E; injection E as -> -> ->.
      exists 1; split; [apply C.VSet.mem_ofList; left; reflexivity | exact Hp].
  Qed.

  Lemma cd'_hyp : NL.StructuralHyp (g0, (1, 1)) cd'.
  Proof.
    intros n w v f Er Hq; vm_compute in Er; injection Er as <- <- <-.
    destruct f; [vm_compute; reflexivity |].
    exfalso; apply C.PackageSet.mem_spec in Hq; vm_compute in Hq.
    discriminate Hq.
  Qed.

  Theorem cd_liftable : S.Liftable (g0, (1, 1)) cd.
  Proof.
    exists (NL.lift (g0, (1, 1)) cd'); split.
    - unfold W.AsLift.liftInput; f_equal; vm_compute; reflexivity.
    - destruct (NL.lift_correct_all _ _ cd'_hyp) as [Hs Hc]; split.
      + intros y Hy; apply res_cd'; exact (Hs y Hy).
      + intros S' HS'; apply Hc, res_cd'; exact HS'.
  Qed.

  Lemma cd_core : C.IsResolution cd (C.PackageSet.ofList [o 1 1; fp 1 true 1]).
  Proof. apply coreOK_spec; vm_compute; reflexivity. Qed.

  Lemma cd_not_hyp : ~ NL.StructuralHyp (g0, (1, 1)) cd.
  Proof.
    intro H; specialize (H 1 0 1 true eq_refl).
    assert (Hq : C.PackageSet.In (fp 1 true 1) (C.inst_real cd))
      by (apply C.PackageSet.mem_spec; vm_compute; reflexivity).
    specialize (H Hq); vm_compute in H; discriminate H.
  Qed.

  Module NoTrue (M : NatCarryLift.S.IsCarryingLift).
    Theorem not_hyp :
        ~ M.StructuralHyp (CF.AsLift.liftInput Id) (CF.AsReduction.reduce Id).
    Proof.
      intro H.
      destruct (M.lift_correct (CF.AsLift.liftInput Id)
                  (CF.AsReduction.reduce Id) cd_liftable H) as [_ Hc].
      rewrite (M.lift_round_trip Id Logic.I) in Hc.
      specialize (Hc _ cd_core).
      destruct Hc as [_ Hroot _ _ _ _ _ _].
      unfold S.decodeW in Hroot; cbn [fst] in Hroot.
      apply S.mem_decSet in Hroot; destruct Hroot as (q & Hq & _ & Eq & Ef).
      apply C.PackageSet.mem_ofList in Hq; destruct Hq as [<- | [<- | []]].
      - assert (Ht : WF.FSet.In true
                  (S.featsDec (S.embedW (CF.AsLift.normalForm Id)) (o 1 1)
                     (C.PackageSet.ofList [o 1 1; fp 1 true 1]))).
        { unfold S.featsDec, o; cbn beta iota.
          replace (S.recName (S.embedW (CF.AsLift.normalForm Id)) 1)
            with true by (vm_compute; reflexivity).
          apply S.mem_featsW; split;
            [apply C.PackageSet.mem_ofList; right; left; reflexivity
            | vm_compute; reflexivity]. }
        rewrite <- Ef in Ht; destruct (WF.FSet.empty_spec Ht).
      - vm_compute in Eq; discriminate Eq.
    Qed.
  End NoTrue.
End Liftability.
