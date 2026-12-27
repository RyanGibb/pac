From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryConcurrent.
Import ListNotations.

(* The resolutions of each example on both sides, and the codec between
   them, by membership alone, as in CarryConflictClassExamples.v. *)
Module CoExamples.
  Import NatCarry CN.Reduction Codec Examples.

  Definition nameEq (n m : ReducedN.t) : bool :=
    match ReducedN.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : ReducedV.t) : bool :=
    match ReducedV.compare v w with Eq => true | _ => false end.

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

  (* (a) fig.concurrent: each side has the resolution where (2,10) takes 4 at 21
     and (3,10) at 30; (2,10) taking 21 and (3,10) 20, of one granularity,
     is excluded on both. *)
  Definition aS := [o 1 10; o 2 10; o 3 10; o 4 21; o 4 30].
  Definition aP :=
    [(o 2 10, o 1 10); (o 3 10, o 1 10); (o 4 21, o 2 10); (o 4 30, o 3 10)].
  Definition aCore :=
    [e 1 10; e 2 10; e 3 10; i 2 10 4 2; e 4 21; i 3 10 4 3; e 4 30].
  Example a_w : wOK (L A) aS aP = true.
  Proof. reflexivity. Qed.
  Example a_w_cross : wOK (L A) [o 1 10; o 2 10; o 3 10; o 4 20; o 4 21]
    [(o 2 10, o 1 10); (o 3 10, o 1 10); (o 4 21, o 2 10); (o 4 20, o 3 10)]
    = false.
  Proof. reflexivity. Qed.
  Example a_core : coreOK A aCore = true.
  Proof. reflexivity. Qed.
  Example a_core_cross : coreOK A
    [e 1 10; e 2 10; e 3 10; i 2 10 4 2; i 3 10 4 2; e 4 20; e 4 21] = false.
  Proof. reflexivity. Qed.
  Example a_encode : encodeL (L A) aS aP =
    C.PackageSet.elements (C.PackageSet.ofList aCore).
  Proof. reflexivity. Qed.
  Example a_decode : decodeOK (L A) aCore aS aP = true.
  Proof. reflexivity. Qed.

  (* (b) Both sides have {(1,10), (2,20)}. *)
  Example b_core : coreOK B [e 1 10; e 2 20] = true.
  Proof. reflexivity. Qed.
  Example b_w : wOK (L B) [o 1 10; o 2 20] [(o 2 20, o 1 10)]
    = true.
  Proof. reflexivity. Qed.
  Example b_decode : decodeOK (L B) [e 1 10; e 2 20]
    [o 1 10; o 2 20] [(o 2 20, o 1 10)] = true.
  Proof. reflexivity. Qed.

  (* (c) An intermediate with an extra edge: the one at granularity 1
     also admits only 11.  The intermediates are still read as the
     reduction's, and carry 11 at 1 and 20 at 2.  The core has
     {(1,10), i1, (2,11)}, not {(1,10), i1, (2,10)}; W the same. *)
  Definition Cc := mkCore
    [e 1 10; i 1 10 2 1; i 1 10 2 2; e 2 10; e 2 11; e 2 20]
    [(e 1 10, (ReducedN.Intermediate 1 10 2, grv [1; 2]));
     (i 1 10 2 1, (gn 2 1, orv [10; 11]));
     (i 1 10 2 1, (gn 2 1, orv [11]));
     (i 1 10 2 2, (gn 2 2, orv [20]))] (e 1 10).
  Example c_lift : sameW (L Cc)
    (mkW [o 1 10; o 2 10; o 2 11; o 2 20]
       [(o 1 10, (NW.Orig 2, ov [11; 20]))] (o 1 10)) = true.
  Proof. reflexivity. Qed.
  Example c_core_11 : coreOK Cc [e 1 10; i 1 10 2 1; e 2 11] = true.
  Proof. reflexivity. Qed.
  Example c_core_10 : coreOK Cc [e 1 10; i 1 10 2 1; e 2 10] = false.
  Proof. reflexivity. Qed.
  Example c_w_11 :
    wOK (L Cc) [o 1 10; o 2 11] [(o 2 11, o 1 10)] = true.
  Proof. reflexivity. Qed.
  Example c_w_10 :
    wOK (L Cc) [o 1 10; o 2 10] [(o 2 10, o 1 10)] = false.
  Proof. reflexivity. Qed.
  Example c_encode : encodeL (L Cc) [o 1 10; o 2 11]
    [(o 2 11, o 1 10)] = C.PackageSet.elements
      (C.PackageSet.ofList [e 1 10; i 1 10 2 1; e 2 11]).
  Proof. reflexivity. Qed.

  (* (d) The core has {(1,10), i2}; so does W, read back. *)
  Example d_core : coreOK Dd [e 1 10; i 1 10 2 2] = true.
  Proof. reflexivity. Qed.
  Example d_w : wOK (L Dd) [o 1 10; cr (i 1 10 2 2)]
    [(cr (i 1 10 2 2), o 1 10)] = true.
  Proof. reflexivity. Qed.
  Example d_decode : decodeOK (L Dd) [e 1 10; i 1 10 2 2]
    [o 1 10; cr (i 1 10 2 2)] [(cr (i 1 10 2 2), o 1 10)] = true.
  Proof. reflexivity. Qed.

  (* (h) (1,10) needs name 2 at two granularities.  It fills two slots for
     2, so 2 is carried, as two names; 1 is still read as original.  Both
     sides have {(1,10), (2,10), (2,20)}. *)
  Definition H := mkCore [e 1 10; e 2 10; e 2 20]
    [(e 1 10, (gn 2 1, orv [10])); (e 1 10, (gn 2 2, orv [20]))] (e 1 10).
  Example h_lift : sameW (L H)
    (mkW [o 1 10; cr (e 2 10); cr (e 2 20)]
       [(o 1 10, (NW.Carried (gn 2 1), cv [ReducedV.Orig 10]));
        (o 1 10, (NW.Carried (gn 2 2), cv [ReducedV.Orig 20]))] (o 1 10))
    = true.
  Proof. reflexivity. Qed.
  Example h_core : coreOK H [e 1 10; e 2 10; e 2 20] = true.
  Proof. reflexivity. Qed.
  Example h_w : wOK (L H) [o 1 10; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10); (cr (e 2 20), o 1 10)] = true.
  Proof. reflexivity. Qed.
  Example h_encode : encodeL (L H) [o 1 10; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10); (cr (e 2 20), o 1 10)] =
    C.PackageSet.elements (C.PackageSet.ofList [e 1 10; e 2 10; e 2 20]).
  Proof. reflexivity. Qed.
  Example h_decode : decodeOK (L H) [e 1 10; e 2 10; e 2 20]
    [o 1 10; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10); (cr (e 2 20), o 1 10)] = true.
  Proof. reflexivity. Qed.

  (* (g) A granular package off g: (2, 5) at 20, where g 20 = 2.  No
     original package of W is at that granularity, so 2 is carried, as the
     name (2, 5); 1 is still read as original.  Both sides have
     {(1,10), (2,20)}. *)
  Definition Gg := mkCore [e 1 10; (gn 2 5, ReducedV.Orig 20)]
    [(e 1 10, (gn 2 5, orv [20]))] (e 1 10).
  Example g_lift : sameW (L Gg)
    (mkW [o 1 10; cr (gn 2 5, ReducedV.Orig 20)]
       [(o 1 10, (NW.Carried (gn 2 5), cv [ReducedV.Orig 20]))] (o 1 10)) =
         true.
  Proof. reflexivity. Qed.
  Example g_core : coreOK Gg [e 1 10; (gn 2 5, ReducedV.Orig 20)] = true.
  Proof. reflexivity. Qed.
  Example g_w : wOK (L Gg) [o 1 10; cr (gn 2 5, ReducedV.Orig 20)]
    [(cr (gn 2 5, ReducedV.Orig 20), o 1 10)] = true.
  Proof. reflexivity. Qed.
  Example g_decode : decodeOK (L Gg) [e 1 10; (gn 2 5, ReducedV.Orig 20)]
    [o 1 10; cr (gn 2 5, ReducedV.Orig 20)]
    [(cr (gn 2 5, ReducedV.Orig 20), o 1 10)] = true.
  Proof. reflexivity. Qed.

  (* (o) Another ecosystem's 2, as Orig 2, beside this one's (2, 2): both
     sides have {(1,10), (2,20), Orig 2 at 20}, and W keeps them apart. *)
  Example o_core :
    coreOK Oo [e 1 10; e 2 20; (ReducedN.Orig 2, ReducedV.Orig 20)] = true.
  Proof. reflexivity. Qed.
  Example o_w : wOK (L Oo)
    [o 1 10; o 2 20; cr (ReducedN.Orig 2, ReducedV.Orig 20)]
    [(o 2 20, o 1 10); (cr (ReducedN.Orig 2, ReducedV.Orig 20), o 1 10)] = true.
  Proof. reflexivity. Qed.
  Example o_encode : encodeL (L Oo)
    [o 1 10; o 2 20; cr (ReducedN.Orig 2, ReducedV.Orig 20)]
    [(o 2 20, o 1 10); (cr (ReducedN.Orig 2, ReducedV.Orig 20), o 1 10)] =
    C.PackageSet.elements (C.PackageSet.ofList
      [e 1 10; e 2 20; (ReducedN.Orig 2, ReducedV.Orig 20)]).
  Proof. reflexivity. Qed.
  Example o_decode : decodeOK (L Oo)
    [e 1 10; e 2 20; (ReducedN.Orig 2, ReducedV.Orig 20)]
    [o 1 10; o 2 20; cr (ReducedN.Orig 2, ReducedV.Orig 20)]
    [(o 2 20, o 1 10); (cr (ReducedN.Orig 2, ReducedV.Orig 20), o 1 10)] = true.
  Proof. reflexivity. Qed.
End CoExamples.
