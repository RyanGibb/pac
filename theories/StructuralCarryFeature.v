From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Feature CarryFeature.
Import ListNotations.

Module StructuralCarryFeature (N V F : UsualOrderedType).
  Module S := CarryFeature N V F.
  Import S.
  Import Fe.Reduction.
  Module FEqb := UOTEqb F.

  Definition sameFP (m : N.t) (g : F.t) (h : Name.t) : bool :=
    match h with
    | Name.FeaturePackage m' g' => NEqb.eqb m' m && FEqb.eqb g' g
    | Name.Orig _ => false
    end.

  (* Feature name (m, g) has the reduction's shape: every real package of
     it has the edge to its own package at exactly its version, and the
     root is not of it.  Then a chosen feature package brings its own
     package, so it can be read as a feature. *)
  Definition recB (I' : C.Inst) (m : N.t) (g : F.t) : bool :=
    C.PackageSet.for_all (fun q =>
        negb (sameFP m g (fst q)) ||
        C.DependencyRel.mem (q, (Name.Orig m, C.VSet.singleton (snd q)))
          (C.inst_deps I'))
      (C.inst_real I') &&
    negb (sameFP m g (fst (C.inst_root I'))).

  Definition RecogP (I' : C.Inst) (m : N.t) (g : F.t) : Prop :=
    (forall w,
       C.PackageSet.In (Name.FeaturePackage m g, w) (C.inst_real I') ->
       C.DependencyRel.In ((Name.FeaturePackage m g, w),
         (Name.Orig m, C.VSet.singleton w)) (C.inst_deps I')) /\
    fst (C.inst_root I') <> Name.FeaturePackage m g.

  (* The lift, for any choice of recognised feature names.  Main's lift
     reads the original packages, the recognised feature packages and the
     edges between them; everything else is carried as it is. *)
  Definition Rec := N.t -> F.t -> bool.

  Definition isRec (rec : Rec) (h : Name.t) : bool :=
    match h with
    | Name.Orig _ => true
    | Name.FeaturePackage m g => rec m g
    end.

  Definition mainReal (rec : Rec) (I' : C.Inst) : C.PackageSet.t :=
    C.PackageSet.filter (fun q => isRec rec (fst q)) (C.inst_real I').
  Definition mainDeps (rec : Rec) (I' : C.Inst) : C.DependencyRel.t :=
    C.DependencyRel.filter (fun e => isRec rec (fst (fst e)) &&
                                     isRec rec (fst (snd e)))
      (C.inst_deps I').

  Module SOcw := SetOps C.Package W.Package C.PackageSet W.PackageSet.
  Definition carriedReal (rec : Rec) (R' : C.PackageSet.t) :
      W.PackageSet.t :=
    SOcw.filterMap (fun q =>
        if isRec rec (fst q) then None else Some (fromCore q)) R'.

  Module SOvw := SetOps V V C.VSet W.VSet.
  Definition vsW (ws : C.VSet.t) : W.VSet.t := SOvw.map (fun v => v) ws.

  Definition carriedHead (rec : Rec) (h : Name.t) (ws : C.VSet.t) :
      W.Dependee.t :=
    match h with
    | Name.FeaturePackage m g =>
        if rec m g then (Name.Orig m, (vsW ws, W.FSet.singleton g))
        else (h, (vsW ws, W.FSet.empty))
    | Name.Orig m => (h, (vsW ws, W.FSet.empty))
    end.

  Module SOdF := SetOps C.DependencyElt W.ParameterisedDependencyElt
    C.DependencyRel W.ParameterisedDependencyRel.
  Definition carriedF (rec : Rec) (D' : C.DependencyRel.t) :
      W.ParameterisedDependencyRel.t :=
    SOdF.filterMap (fun '(q, (h, ws)) =>
        match fst q with
        | Name.Orig _ =>
            if isRec rec h then None
            else Some (fromCore q, carriedHead rec h ws)
        | Name.FeaturePackage n f =>
            if rec n f then None
            else Some (fromCore q, carriedHead rec h ws)
        end) D'.

  Module SOdA := SetOps C.DependencyElt W.AdditionalDependencyElt
    C.DependencyRel W.AdditionalDependencyRel.
  Definition carriedA (rec : Rec) (D' : C.DependencyRel.t) :
      W.AdditionalDependencyRel.t :=
    SOdA.filterMap (fun '(q, (h, ws)) =>
        match q with
        | (Name.FeaturePackage n f, v) =>
            if rec n f && negb (isRec rec h)
            then Some (((Name.Orig n, v), f), (h, (vsW ws, W.FSet.empty)))
            else None
        | _ => None
        end) D'.

  Definition liftR (rec : Rec) (I' : C.Inst) : W.Inst :=
    W.MkInst
      (W.PackageSet.union
         (SOp.map embedPkgW (Lifting.liftReal (C.inst_real I')))
         (carriedReal rec (C.inst_real I')))
      (SOs.map (fun '(p, f) => (embedPkgW p, f))
         (Lifting.liftSupport (mainReal rec I')))
      (W.ParameterisedDependencyRel.union
         (SOdf.map (fun '(p, (n, (vs, fs))) =>
                      (embedPkgW p,
                       (Name.Orig n, (embedVSW vs, embedFSW fs))))
            (Lifting.liftDepsF (mainDeps rec I')))
         (carriedF rec (C.inst_deps I')))
      (W.AdditionalDependencyRel.union
         (SOda.map (fun '((p, f), (n, (vs, fs))) =>
                      ((embedPkgW p, f),
                       (Name.Orig n, (embedVSW vs, embedFSW fs))))
            (Lifting.liftDepsA (mainReal rec I') (mainDeps rec I')))
         (carriedA rec (C.inst_deps I')))
      (fromCore (C.inst_root I')).

  Definition lift (_ : Fe.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    liftR (recB I') I'.

  (* The reduction's soundness hypothesis, read on the core: no feature of
     the root's own package is both real and recognised. *)
  Definition StructuralHyp (_ : Fe.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    forall a b g, C.inst_root I' = (Name.Orig a, b) -> RecogP I' a g ->
      ~ C.PackageSet.In (Name.FeaturePackage a g, b) (C.inst_real I').
End StructuralCarryFeature.

Module NatCarry := StructuralCarryFeature Nat_as_OT Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on one whose root has a supported feature. *)
Module Examples.
  Module SC := NatCarry.
  Module CF := SC.S.
  Module Fe := CF.Fe.
  Module W := CF.W.
  Module R := Fe.Reduction.
  Module C := R.Reduced.

  Definition o (n v : nat) : C.Package.t := (R.Name.Orig n, v).
  Definition fp (n f v : nat) : C.Package.t :=
    (R.Name.FeaturePackage n f, v).
  Definition cvs (l : list nat) : C.VSet.t := C.VSet.ofList l.
  Definition vs (l : list nat) : Fe.VSet.t := Fe.VSet.ofList l.
  Definition fs (l : list nat) : Fe.FSet.t := Fe.FSet.ofList l.
  Definition wvs (l : list nat) : W.VSet.t := W.VSet.ofList l.
  Definition wfs (l : list nat) : W.FSet.t := W.FSet.ofList l.

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.
  Definition pkgEq (p q : C.Package.t) : bool :=
    nameEq (fst p) (fst q) && Nat.eqb (snd p) (snd q).

  (* Core's resolution conditions as a boolean, by membership alone, as in
     StructuralExamples.v. *)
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

  (* W's, likewise: a package with the list of its features. *)
  Definition provides (Sl : list (C.Package.t * list nat)) (n : R.Name.t)
      (ws : W.VSet.t) (need : W.FSet.t) : bool :=
    existsb (fun '((m, w), l) =>
        nameEq n m && W.VSet.mem w ws && W.FSet.subset need (wfs l)) Sl.

  Definition wOK (I : W.Inst) (Sl : list (C.Package.t * list nat)) : bool :=
    forallb (fun '(p, _) => W.PackageSet.mem p (W.inst_real I)) Sl &&
    existsb (fun '(p, l) =>
        pkgEq p (W.inst_root I) && W.FSet.is_empty (wfs l)) Sl &&
    forallb (fun '(p, _) => forallb (fun '((q, (n, (ws, need)))) =>
        negb (pkgEq p q) || provides Sl n ws need)
      (W.ParameterisedDependencyRel.elements (W.inst_depsF I))) Sl &&
    forallb (fun '(p, l) => forallb (fun '(((q, f), (n, (ws, need)))) =>
        negb (pkgEq p q && W.FSet.mem f (wfs l)) || provides Sl n ws need)
      (W.AdditionalDependencyRel.elements (W.inst_depsA I))) Sl &&
    forallb (fun '((n, v), l) => forallb (fun '((n', v'), l') =>
        negb (nameEq n n') ||
        (Nat.eqb v v' && W.FSet.equal (wfs l) (wfs l'))) Sl) Sl &&
    forallb (fun '(p, l) => forallb (fun f =>
        W.SupportRel.mem (p, f) (W.inst_support I)) l) Sl.

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.SupportRel.equal (W.inst_support I) (W.inst_support J) &&
    W.ParameterisedDependencyRel.equal (W.inst_depsF I) (W.inst_depsF J) &&
    W.AdditionalDependencyRel.equal (W.inst_depsA I) (W.inst_depsA J) &&
    pkgEq (W.inst_root I) (W.inst_root J).

  Definition wres (Sl : list (C.Package.t * list nat)) : W.FeaturedSet.t :=
    W.FeaturedSet.ofList (map (fun '(p, l) => (p, wfs l)) Sl).

  (* decodeW of a core resolution, and encodeW of a W one. *)
  Definition decEq J (Sl : list C.Package.t) Tl : bool :=
    W.FeaturedSet.equal (CF.decodeW J (C.PackageSet.ofList Sl)) (wres Tl).
  Definition encEq J Tl (Sl : list C.Package.t) : bool :=
    C.PackageSet.equal (CF.encodeW J (wres Tl)) (C.PackageSet.ofList Sl).

  Definition mkFe Rl Sl Dfl Dal r : Fe.Inst :=
    Fe.MkInst (Fe.PackageSet.ofList Rl) (Fe.SupportRel.ofList Sl)
      (Fe.ParameterisedDependencyRel.ofList Dfl)
      (Fe.AdditionalDependencyRel.ofList Dal) r.
  Definition mkW Rl Sl Dfl Dal r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.SupportRel.ofList Sl)
      (W.ParameterisedDependencyRel.ofList Dfl)
      (W.AdditionalDependencyRel.ofList Dal) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  (* (a) A reduction: the root (1,1) needs 2 with feature 0, and feature 0
     of (2,1) needs 3.  Every feature name is recognised and the lift is
     featI embedded.  W's one resolution has (2,1) with {0}; the core's has
     the feature package instead. *)
  Definition featI := mkFe [(1, 1); (2, 1); (3, 1)] [((2, 1), 0)]
    [((1, 1), (2, (vs [1], fs [0])))]
    [(((2, 1), 0), (3, (vs [1], fs [])))] (1, 1).
  Definition featA := R.reduce featI.
  Definition featAres : list (C.Package.t * list nat) :=
    [(o 1 1, []); (o 2 1, [0]); (o 3 1, [])].
  Definition featAcore := [o 1 1; o 2 1; fp 2 0 1; o 3 1].
  Example featA_lift :
    sameW (SC.lift (1, 1) featA) (CF.embedW (R.Lifting.normalForm featI))
    = true.
  Proof. reflexivity. Qed.
  Example featA_w : wOK (SC.lift (1, 1) featA) featAres = true.
  Proof. reflexivity. Qed.
  Example featA_w_nofeat : wOK (SC.lift (1, 1) featA)
    [(o 1 1, []); (o 2 1, []); (o 3 1, [])] = false.
  Proof. reflexivity. Qed.
  Example featA_core : coreOK featA featAcore = true.
  Proof. reflexivity. Qed.
  Example featA_core_nofeat : coreOK featA [o 1 1; o 2 1; o 3 1] = false.
  Proof. reflexivity. Qed.
  Example featA_dec : decEq (SC.lift (1, 1) featA) featAcore featAres = true.
  Proof. reflexivity. Qed.
  Example featA_enc : encEq (SC.lift (1, 1) featA) featAres featAcore = true.
  Proof. reflexivity. Qed.

  (* (a') The normal form is not the identity: support over a package that
     is not real, and an additional dependency that restates the
     feature's own package, leave no trace in the reduction. *)
  Definition featI' := mkFe [(1, 1); (2, 1); (3, 1)]
    [((2, 1), 0); ((4, 1), 0)] [((1, 1), (2, (vs [1], fs [0])))]
    [(((2, 1), 0), (3, (vs [1], fs []))); (((2, 1), 0), (2, (vs [1], fs [])))]
    (1, 1).
  Example featA'_lift : sameW (SC.lift (1, 1) (R.reduce featI'))
    (CF.embedW featI) = true.
  Proof. reflexivity. Qed.
  Example featA'_nf : sameW (CF.embedW (R.Lifting.normalForm featI'))
    (CF.embedW featI) = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,1) needs 2 at 1.  Both sides have
     {(1,1), (2,1)}, with no features. *)
  Definition featB := mkCore [o 1 1; o 2 1]
    [(o 1 1, (R.Name.Orig 2, cvs [1]))] (o 1 1).
  Example featB_lift : sameW (SC.lift (1, 1) featB)
    (mkW [o 1 1; o 2 1] [] [(o 1 1, (R.Name.Orig 2, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featB_core : coreOK featB [o 1 1; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example featB_w :
    wOK (SC.lift (1, 1) featB) [(o 1 1, []); (o 2 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featB_dec : decEq (SC.lift (1, 1) featB) [o 1 1; o 2 1]
    [(o 1 1, []); (o 2 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (c) A feature package as the root, which the reduction never makes.
     Feature name (2, 0) is not recognised, so its package is carried as
     the root, with its edges.  Both sides have one resolution. *)
  Definition featC := mkCore [o 1 1; o 2 1; fp 2 0 1]
    [(fp 2 0 1, (R.Name.Orig 2, cvs [1]));
     (fp 2 0 1, (R.Name.Orig 1, cvs [1]))]
    (fp 2 0 1).
  Definition featCres : list (C.Package.t * list nat) :=
    [(fp 2 0 1, []); (o 1 1, []); (o 2 1, [])].
  Example featC_lift : sameW (SC.lift (1, 1) featC)
    (mkW [o 1 1; o 2 1; fp 2 0 1] []
       [(fp 2 0 1, (R.Name.Orig 2, (wvs [1], wfs [])));
        (fp 2 0 1, (R.Name.Orig 1, (wvs [1], wfs [])))] [] (fp 2 0 1))
    = true.
  Proof. reflexivity. Qed.
  Example featC_core : coreOK featC [o 1 1; o 2 1; fp 2 0 1] = true.
  Proof. reflexivity. Qed.
  Example featC_core_root : coreOK featC [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example featC_w : wOK (SC.lift (1, 1) featC) featCres = true.
  Proof. reflexivity. Qed.
  Example featC_dec : decEq (SC.lift (1, 1) featC)
    [o 1 1; o 2 1; fp 2 0 1] featCres = true.
  Proof. reflexivity. Qed.

  (* (d) A feature package with no edge to its own package: the root needs
     feature 0 of 2 at 1.  Not recognised, so carried: {(1,1), the feature
     package} is a resolution on both sides, with or without (2,1).  (The
     first design could not lift this.) *)
  Definition featD := mkCore [o 1 1; o 2 1; fp 2 0 1]
    [(o 1 1, (R.Name.FeaturePackage 2 0, cvs [1]))] (o 1 1).
  Example featD_lift : sameW (SC.lift (1, 1) featD)
    (mkW [o 1 1; o 2 1; fp 2 0 1] []
       [(o 1 1, (R.Name.FeaturePackage 2 0, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featD_core : coreOK featD [o 1 1; fp 2 0 1] = true.
  Proof. reflexivity. Qed.
  Example featD_core_root : coreOK featD [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example featD_w :
    wOK (SC.lift (1, 1) featD) [(o 1 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featD_w_full : wOK (SC.lift (1, 1) featD)
    [(o 1 1, []); (o 2 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featD_dec : decEq (SC.lift (1, 1) featD) [o 1 1; fp 2 0 1]
    [(o 1 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (e) A reduction whose input's root has a supported feature, against
     the reduction's soundness hypothesis.  Round-Trip makes the lift
     recognise (1, 0), so the core resolution with the feature package
     decodes to the root with feature 0: not a resolution of the lift.
     Carrying everything gives an instance that is correct here. *)
  Definition featRootI := mkFe [(1, 1)] [((1, 1), 0)] [] [] (1, 1).
  Definition featE := R.reduce featRootI.
  Example featE_lift : sameW (SC.lift (1, 1) featE)
    (CF.embedW (R.Lifting.normalForm featRootI)) = true.
  Proof. reflexivity. Qed.
  Example featE_core : coreOK featE [o 1 1; fp 1 0 1] = true.
  Proof. reflexivity. Qed.
  Example featE_dec : decEq (SC.lift (1, 1) featE) [o 1 1; fp 1 0 1]
    [(o 1 1, [0])] = true.
  Proof. reflexivity. Qed.
  Example featE_w : wOK (SC.lift (1, 1) featE) [(o 1 1, [0])] = false.
  Proof. reflexivity. Qed.
  Example featE_carry : sameW (SC.liftR (fun _ _ => false) featE)
    (mkW [o 1 1; fp 1 0 1] []
       [(fp 1 0 1, (R.Name.Orig 1, (wvs [1], wfs [])))] [] (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featE_carry_dec : decEq (SC.liftR (fun _ _ => false) featE)
    [o 1 1; fp 1 0 1] [(o 1 1, []); (fp 1 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featE_carry_w : wOK (SC.liftR (fun _ _ => false) featE)
    [(o 1 1, []); (fp 1 0 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (m) One feature name recognised, another carried, from one root:
     (2, 0) has its edge to its own package, (3, 0) does not. *)
  Definition featM := mkCore [o 1 1; o 2 1; o 3 1; fp 2 0 1; fp 3 0 1]
    [(o 1 1, (R.Name.FeaturePackage 2 0, cvs [1]));
     (o 1 1, (R.Name.FeaturePackage 3 0, cvs [1]));
     (fp 2 0 1, (R.Name.Orig 2, cvs [1]))] (o 1 1).
  Definition featMres : list (C.Package.t * list nat) :=
    [(o 1 1, []); (o 2 1, [0]); (fp 3 0 1, [])].
  Definition featMcore := [o 1 1; o 2 1; fp 2 0 1; fp 3 0 1].
  Example featM_lift : sameW (SC.lift (1, 1) featM)
    (mkW [o 1 1; o 2 1; o 3 1; fp 3 0 1] [(o 2 1, 0)]
       [(o 1 1, (R.Name.Orig 2, (wvs [1], wfs [0])));
        (o 1 1, (R.Name.FeaturePackage 3 0, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featM_core : coreOK featM featMcore = true.
  Proof. reflexivity. Qed.
  Example featM_core_no2 : coreOK featM [o 1 1; fp 2 0 1; fp 3 0 1] = false.
  Proof. reflexivity. Qed.
  Example featM_w : wOK (SC.lift (1, 1) featM) featMres = true.
  Proof. reflexivity. Qed.
  Example featM_dec : decEq (SC.lift (1, 1) featM) featMcore featMres
    = true.
  Proof. reflexivity. Qed.
  Example featM_enc : encEq (SC.lift (1, 1) featM) featMres featMcore
    = true.
  Proof. reflexivity. Qed.
End Examples.
