From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryFeature.
Import ListNotations.

(* The resolutions of each example on both sides, and the codec between
   them, by membership alone, as in CarryConflictClassExamples.v. *)
Module FeExamples.
  Import NatCarry Fe.Reduction Codec Examples.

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
  Definition provides (Sl : list (C.Package.t * list nat)) (n : ReducedN.t)
      (ws : Wide.VSet.t) (need : Wide.FSet.t) : bool :=
    existsb (fun '((m, w), l) =>
        nameEq n m && Wide.VSet.mem w ws && Wide.FSet.subset need (wfs l))
      Sl.

  Definition wOK (I : Wide.Inst) (Sl : list (C.Package.t * list nat)) :
      bool :=
    forallb (fun '(p, _) => Wide.PackageSet.mem p (Wide.inst_real I)) Sl &&
    existsb (fun '(p, l) =>
        pkgEq p (Wide.inst_root I) && Wide.FSet.is_empty (wfs l)) Sl &&
    forallb (fun '(p, _) => forallb (fun '((q, (n, (ws, need)))) =>
        negb (pkgEq p q) || provides Sl n ws need)
      (Wide.ParameterisedDependencyRel.elements (Wide.inst_depsF I))) Sl &&
    forallb (fun '(p, l) => forallb (fun '(((q, f), (n, (ws, need)))) =>
        negb (pkgEq p q && Wide.FSet.mem f (wfs l)) ||
        provides Sl n ws need)
      (Wide.AdditionalDependencyRel.elements (Wide.inst_depsA I))) Sl &&
    forallb (fun '((n, v), l) => forallb (fun '((n', v'), l') =>
        negb (nameEq n n') ||
        (Nat.eqb v v' && Wide.FSet.equal (wfs l) (wfs l'))) Sl) Sl &&
    forallb (fun '(p, l) => forallb (fun f =>
        Wide.SupportRel.mem (p, f) (Wide.inst_support I)) l) Sl.

  Definition wres (Sl : list (C.Package.t * list nat)) :
      Wide.FeaturedSet.t :=
    Wide.FeaturedSet.ofList (map (fun '(p, l) => (p, wfs l)) Sl).

  (* decodeW of a core resolution, and encodeW of a W one. *)
  Definition decEq J (Sl : list C.Package.t) Tl : bool :=
    Wide.FeaturedSet.equal (decodeW J (C.PackageSet.ofList Sl)) (wres Tl).
  Definition encEq J Tl (Sl : list C.Package.t) : bool :=
    C.PackageSet.equal (encodeW J (wres Tl)) (C.PackageSet.ofList Sl).

  (* (a) fig.features: W's one resolution has (4,1) with {0, 1}; the core's
     has its two feature packages instead.  Without feature 0, neither side
     has one. *)
  Definition featAres : list (C.Package.t * list nat) :=
    [(o 1 1, []); (o 2 1, []); (o 3 1, []); (o 4 1, [0; 1]); (o 5 1, []);
     (o 6 1, [])].
  Definition featAcore :=
    [o 1 1; o 2 1; o 3 1; o 4 1; fp 4 0 1; fp 4 1 1; o 5 1; o 6 1].
  Example featA_w : wOK (Lift.lift tt featA) featAres = true.
  Proof. reflexivity. Qed.
  Example featA_w_nofeat : wOK (Lift.lift tt featA)
    [(o 1 1, []); (o 2 1, []); (o 3 1, []); (o 4 1, [1]); (o 6 1, [])]
    = false.
  Proof. reflexivity. Qed.
  Example featA_core : coreOK featA featAcore = true.
  Proof. reflexivity. Qed.
  Example featA_core_nofeat :
    coreOK featA [o 1 1; o 2 1; o 3 1; o 4 1; fp 4 1 1; o 6 1] = false.
  Proof. reflexivity. Qed.
  Example featA_dec :
    decEq (Lift.lift tt featA) featAcore featAres = true.
  Proof. reflexivity. Qed.
  Example featA_enc :
    encEq (Lift.lift tt featA) featAres featAcore = true.
  Proof. reflexivity. Qed.

  (* (a') The normal form is not the identity: support over a package that
     is not real, and an additional dependency that restates the
     feature's own package, leave no trace in the reduction. *)
  Definition featI' := mkFe [(1, 1); (2, 1); (3, 1)]
    [((2, 1), 0); ((4, 1), 0)] [((1, 1), (2, (vs [1], fs [0])))]
    [(((2, 1), 0), (3, (vs [1], fs [])));
     (((2, 1), 0), (2, (vs [1], fs [])))]
    (1, 1).
  Example featA'_lift : sameW (Lift.lift tt (reduce featI'))
    (embedW (Lifting.normalForm featI')) = true.
  Proof. reflexivity. Qed.
  Example featA'_nf : sameW (embedW (Lifting.normalForm featI'))
    (embedW (mkFe [(1, 1); (2, 1); (3, 1)] [((2, 1), 0)]
       [((1, 1), (2, (vs [1], fs [0])))]
       [(((2, 1), 0), (3, (vs [1], fs [])))] (1, 1))) = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,1) needs 2 at 1.  Both sides have
     {(1,1), (2,1)}, with no features. *)
  Definition featB := mkCore [o 1 1; o 2 1]
    [(o 1 1, (ReducedN.Orig 2, cvs [1]))] (o 1 1).
  Example featB_lift : sameW (Lift.lift tt featB)
    (mkW [o 1 1; o 2 1] [] [(o 1 1, (ReducedN.Orig 2, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featB_core : coreOK featB [o 1 1; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example featB_w :
    wOK (Lift.lift tt featB) [(o 1 1, []); (o 2 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featB_dec : decEq (Lift.lift tt featB) [o 1 1; o 2 1]
    [(o 1 1, []); (o 2 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (c) A feature package as the root, which the reduction never makes.
     Feature name (2, 0) is not recognised, so its package is carried as
     the root, with its edges.  Both sides have one resolution. *)
  Definition featC := mkCore [o 1 1; o 2 1; fp 2 0 1]
    [(fp 2 0 1, (ReducedN.Orig 2, cvs [1]));
     (fp 2 0 1, (ReducedN.Orig 1, cvs [1]))]
    (fp 2 0 1).
  Definition featCres : list (C.Package.t * list nat) :=
    [(fp 2 0 1, []); (o 1 1, []); (o 2 1, [])].
  Example featC_lift : sameW (Lift.lift tt featC)
    (mkW [o 1 1; o 2 1; fp 2 0 1] []
       [(fp 2 0 1, (ReducedN.Orig 2, (wvs [1], wfs [])));
        (fp 2 0 1, (ReducedN.Orig 1, (wvs [1], wfs [])))] [] (fp 2 0 1))
    = true.
  Proof. reflexivity. Qed.
  Example featC_core : coreOK featC [o 1 1; o 2 1; fp 2 0 1] = true.
  Proof. reflexivity. Qed.
  Example featC_core_root : coreOK featC [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example featC_w : wOK (Lift.lift tt featC) featCres = true.
  Proof. reflexivity. Qed.
  Example featC_dec : decEq (Lift.lift tt featC)
    [o 1 1; o 2 1; fp 2 0 1] featCres = true.
  Proof. reflexivity. Qed.

  (* (d) {(1,1), the feature package} is a resolution on both sides, with
     or without (2,1). *)
  Example featD_core : coreOK featD [o 1 1; fp 2 0 1] = true.
  Proof. reflexivity. Qed.
  Example featD_core_root : coreOK featD [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example featD_w :
    wOK (Lift.lift tt featD) [(o 1 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featD_w_full : wOK (Lift.lift tt featD)
    [(o 1 1, []); (o 2 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.
  Example featD_dec : decEq (Lift.lift tt featD) [o 1 1; fp 2 0 1]
    [(o 1 1, []); (fp 2 0 1, [])] = true.
  Proof. reflexivity. Qed.

  (* (e) Both sides have {(1,1), (1,0,1)}. *)
  Example featE_res :
    coreOK featE [o 1 1; fp 1 0 1] &&
    decEq (Lift.lift tt featE) [o 1 1; fp 1 0 1]
      [(o 1 1, []); (fp 1 0 1, [])] &&
    wOK (Lift.lift tt featE) [(o 1 1, []); (fp 1 0 1, [])] &&
    encEq (Lift.lift tt featE) [(o 1 1, []); (fp 1 0 1, [])]
      [o 1 1; fp 1 0 1] = true.
  Proof. reflexivity. Qed.

  (* (m) One feature name recognised, another carried, from one root:
     (2, 0) has its edge to its own package, (3, 0) does not. *)
  Definition featM := mkCore [o 1 1; o 2 1; o 3 1; fp 2 0 1; fp 3 0 1]
    [(o 1 1, (ReducedN.FeaturePackage 2 0, cvs [1]));
     (o 1 1, (ReducedN.FeaturePackage 3 0, cvs [1]));
     (fp 2 0 1, (ReducedN.Orig 2, cvs [1]))] (o 1 1).
  Definition featMres : list (C.Package.t * list nat) :=
    [(o 1 1, []); (o 2 1, [0]); (fp 3 0 1, [])].
  Definition featMcore := [o 1 1; o 2 1; fp 2 0 1; fp 3 0 1].
  Example featM_lift : sameW (Lift.lift tt featM)
    (mkW [o 1 1; o 2 1; o 3 1; fp 3 0 1] [(o 2 1, 0)]
       [(o 1 1, (ReducedN.Orig 2, (wvs [1], wfs [0])));
        (o 1 1, (ReducedN.FeaturePackage 3 0, (wvs [1], wfs [])))] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featM_core : coreOK featM featMcore = true.
  Proof. reflexivity. Qed.
  Example featM_core_no2 :
    coreOK featM [o 1 1; fp 2 0 1; fp 3 0 1] = false.
  Proof. reflexivity. Qed.
  Example featM_w : wOK (Lift.lift tt featM) featMres = true.
  Proof. reflexivity. Qed.
  Example featM_dec : decEq (Lift.lift tt featM) featMcore featMres
    = true.
  Proof. reflexivity. Qed.
  Example featM_enc : encEq (Lift.lift tt featM) featMres featMcore
    = true.
  Proof. reflexivity. Qed.

  (* (n) A core functional in name whose lift is not: the root needs 2 at
     {1, 2} and feature package (2, 0) at {1}, two names in the core and
     one in W.  The codec carries the resolution over. *)
  Definition featN := mkCore [o 1 1; o 2 1; o 2 2; fp 2 0 1]
    [(o 1 1, (ReducedN.Orig 2, cvs [1; 2]));
     (o 1 1, (ReducedN.FeaturePackage 2 0, cvs [1]));
     (fp 2 0 1, (ReducedN.Orig 2, cvs [1]))] (o 1 1).
  Definition featNres : list (C.Package.t * list nat) :=
    [(o 1 1, []); (o 2 1, [0])].
  Definition featNcore := [o 1 1; o 2 1; fp 2 0 1].
  Example featN_lift : sameW (Lift.lift tt featN)
    (mkW [o 1 1; o 2 1; o 2 2] [(o 2 1, 0)]
       [(o 1 1, (ReducedN.Orig 2, (wvs [1; 2], wfs [])));
        (o 1 1, (ReducedN.Orig 2, (wvs [1], wfs [0])))] [] (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example featN_core : coreOK featN featNcore = true.
  Proof. reflexivity. Qed.
  Example featN_w : wOK (Lift.lift tt featN) featNres = true.
  Proof. reflexivity. Qed.
  Example featN_dec :
    decEq (Lift.lift tt featN) featNcore featNres = true.
  Proof. reflexivity. Qed.
  Example featN_enc :
    encEq (Lift.lift tt featN) featNres featNcore = true.
  Proof. reflexivity. Qed.
End FeExamples.
