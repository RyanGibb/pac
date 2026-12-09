From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryConcurrent.
Import ListNotations.

(* The resolutions of each example on both sides, and the codec between
   them, by membership alone, as in CarryConflictClassExamples.v. *)
Module CoExamples.
  Import NatCarry CN.Reduction Codec Examples.

  Definition nameEq (n m : Name.t) : bool :=
    match Name.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : Version.t) : bool :=
    match Version.compare v w with Eq => true | _ => false end.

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

  Definition granEq (a b : GW.t) : bool :=
    match GW.compare a b with Eq => true | _ => false end.

  (* Concurrent's resolution conditions on W. *)
  Definition wOK (J : Wide.Inst) (Sl : list Wide.Package.t)
      (Pl : list (Wide.Package.t * Wide.Package.t)) : bool :=
    let SS := Wide.PackageSet.ofList Sl in
    let PP := Wide.ParentRel.ofList Pl in
    forallb (fun p => Wide.PackageSet.mem p (Wide.inst_real J)) Sl &&
    Wide.PackageSet.mem (Wide.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wide.PackageSet.mem p SS) ||
        existsb (fun q => wNameEq n (fst q) && Wide.VSet.mem (snd q) vs &&
                  Wide.ParentRel.mem (q, p) PP) Sl)
      (Wide.Source.DependencyRel.elements (Wide.inst_deps J)) &&
    forallb (fun c => forallb (fun c' =>
        negb (wNameEq (fst (fst c)) (fst (fst c')) && wPkgEq (snd c) (snd c'))
        || wVerEq (snd (fst c)) (snd (fst c'))) Pl) Pl &&
    forallb (fun p => forallb (fun q =>
        negb (wNameEq (fst p) (fst q)) || wVerEq (snd p) (snd q) ||
        negb (granEq (Wide.inst_gran J (snd p)) (Wide.inst_gran J (snd q))))
      Sl) Sl &&
    forallb (fun c => Wide.PackageSet.mem (fst c) SS &&
                      Wide.PackageSet.mem (snd c) SS) Pl.

  (* The codec on lists. *)
  Definition encodeL (J : Wide.Inst) Sl Pl : list C.Package.t :=
    C.PackageSet.elements
      (encodeW J (Wide.PackageSet.ofList Sl, Wide.ParentRel.ofList Pl)).
  Definition decodeOK (J : Wide.Inst) (Sl' : list C.Package.t) Sl Pl :
      bool :=
    let x := decodeW J (C.PackageSet.ofList Sl') in
    Wide.PackageSet.equal (fst x) (Wide.PackageSet.ofList Sl) &&
    Wide.ParentRel.equal (snd x) (Wide.ParentRel.ofList Pl).

  (* (a) Each side has a resolution per branch; the cross one is excluded
     on both. *)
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

  (* (b) Both sides have {(1,10), (2,20)}. *)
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
    [(e 1 10, (Name.Intermediate 1 10 2, grv [1; 2]));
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

  (* (d) The core has {(1,10), i2}; so does W, read back. *)
  Example d_core : coreOK Dd [e 1 10; i 1 10 2 2] = true.
  Proof. reflexivity. Qed.
  Example d_w : wOK (L Dd) [o 1 10 1; cr (i 1 10 2 2)]
    [(cr (i 1 10 2 2), o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example d_decode : decodeOK (L Dd) [e 1 10; i 1 10 2 2]
    [o 1 10 1; cr (i 1 10 2 2)] [(cr (i 1 10 2 2), o 1 10 1)] = true.
  Proof. reflexivity. Qed.

  (* (h) (1,10) needs name 2 at two granularities.  It fills two slots for
     2, so 2 is carried, as two names; 1 is still read as original.  Both
     sides have {(1,10), (2,10), (2,20)}. *)
  Definition H := mkCore [e 1 10; e 2 10; e 2 20]
    [(e 1 10, (gn 2 1, orv [10])); (e 1 10, (gn 2 2, orv [20]))] (e 1 10).
  Example h_lift : sameW (L H)
    (mkW [o 1 10 1; cr (e 2 10); cr (e 2 20)]
       [(o 1 10 1, (inr (gn 2 1), cv [Version.Orig 10]));
        (o 1 10 1, (inr (gn 2 2), cv [Version.Orig 20]))] (o 1 10 1))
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
End CoExamples.
