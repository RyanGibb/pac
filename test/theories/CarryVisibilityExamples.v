From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryVisibility.
Import ListNotations.

(* Outside Parent Dependency the normal form can change the encoding:
   (1,0) is public on 2 with no dependency on 2, and the normal form drops
   that publicity, so (2,0) is no longer seen from the root. *)
Module CodecExamples.
  Import NatCarry Vis.Reduction Codec.

  Definition eI : Vis.Inst :=
    Vis.MkInst (Vis.PackageSet.ofList [(0, 0); (1, 0); (2, 0)])
      (Vis.Source.DependencyRel.ofList [((0, 0), (1, Vis.VSet.ofList [0]))])
      (Vis.PublicDependencyRel.ofList [((1, 0), 2)]) (0, 0).
  Definition eS := Vis.PackageSet.ofList [(0, 0); (1, 0); (2, 0)].
  Definition ePi := Vis.ParentRel.ofList [((1, 0), (0, 0)); ((2, 0), (1, 0))].
  Definition o20 : C.Package.t := (ReducedN.Occurrence 2 (0, 0), 0).

  Example enc_I : C.PackageSet.mem o20 (coreResolution eI eS ePi) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example enc_normal :
    C.PackageSet.mem o20
      (coreResolution (Lifting.normalForm eI) eS ePi) = false.
  Proof. vm_compute; reflexivity. Qed.
End CodecExamples.

(* Examples, decided by membership booleans.  For each core instance and
   one of its resolutions S', decOK checks that the lift's decode of S' is
   a resolution of W and encodes back to S'. *)
Module VisExamples.
  Import NatCarry Vis.Reduction Codec Examples.

  Definition nameEq (n m : ReducedN.t) : bool :=
    match ReducedN.compare n m with Eq => true | _ => false end.
  Definition tagEq (n m : NW.t) : bool :=
    match NW.compare n m with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  (* W's resolution conditions; granularity is the identity. *)
  Definition wOK (J : Wide.Inst) (Sl : list Wide.Package.t)
      (Pl : list (Wide.Package.t * Wide.Package.t)) : bool :=
    let SS := Wide.PackageSet.ofList Sl in
    let P := Wide.ParentRel.ofList Pl in
    forallb (fun p => Wide.PackageSet.mem p (Wide.inst_real J)) Sl &&
    Wide.PackageSet.mem (Wide.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wide.PackageSet.mem p SS) ||
        existsb (fun q => tagEq n (fst q) && Wide.VSet.mem (snd q) vs &&
                          Wide.ParentRel.mem (q, p) P) Sl)
      (Wide.Source.DependencyRel.elements (Wide.inst_deps J)) &&
    forallb (fun '((c, p)) => forallb (fun '((c', p')) =>
        negb (wpeqb p p' && tagEq (fst c) (fst c')) || wpeqb c c') Pl)
      Pl &&
    forallb (fun '((c, p)) =>
        Wide.PackageSet.mem c SS && Wide.PackageSet.mem p SS) Pl &&
    forallb (fun p =>
        let X := Wide.PackageSet.elements (subW (Wide.inst_pub J) P p) in
        forallb (fun a => forallb (fun b =>
            negb (tagEq (fst a) (fst b)) || Nat.eqb (snd a) (snd b)) X) X)
      Sl.

  Definition decOK (J : Wide.Inst) (I' : C.Inst) (Sl : list C.Package.t) :
      bool :=
    let d := decodeW J (C.PackageSet.ofList Sl) in
    coreOK I' Sl &&
    wOK J (Wide.PackageSet.elements (fst d))
      (Wide.ParentRel.elements (snd d)) &&
    C.PackageSet.equal (encodeW J d) (C.PackageSet.ofList Sl).

  Definition sameW (J K : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real J) (Wide.inst_real K) &&
    Wide.Source.DependencyRel.equal (Wide.inst_deps J) (Wide.inst_deps K) &&
    Wide.PublicDependencyRel.equal (Wide.inst_pub J) (Wide.inst_pub K) &&
    wpeqb (Wide.inst_root J) (Wide.inst_root K).

  Definition lift := Lift.lift tt.

  (* (a) fig.visibility passes the image test, and the lift is the instance.
     Its resolution, where (1,1) and (2,1) agree on 3 at 1 and (4,1) takes
     3 at 2, corresponds on both sides, writing a for (1,1) and d for
     (4,1); (1,1) taking 3 at 2 beside (2,1)'s 3 at 1 is excluded on
     both. *)
  Definition aEnc :=
    let a := (1, 1) in let d := (4, 1) in
    [occ 1 a 1; occ 2 a 1; occ 3 a 1; occ 3 d 2; occ 4 a 1; occ 4 d 1;
     occ 5 a 1; occ 5 d 1;
     itm 1 1 2 a 1; itm 1 1 3 a 1; itm 1 1 4 a 1; itm 2 1 3 a 1;
     itm 4 1 3 d 2; itm 4 1 5 a 1; itm 4 1 5 d 1;
     agr 1 1 2 1; agr 1 1 3 1; agr 1 1 4 1; agr 2 1 3 1; agr 4 1 3 2;
     agr 4 1 5 1].
  Example a_image : Lift.imageb (1, 1) aCore = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_lift : sameW (lift aCore) (embedW fig4_7) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_dec : decOK (lift aCore) aCore aEnc = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_w_excl : wOK (lift aCore)
    (map embedPkg [(1, 1); (2, 1); (3, 1); (3, 2); (4, 1); (5, 1)])
    (map (fun '(c, p) => (embedPkg c, embedPkg p))
       [((2, 1), (1, 1)); ((3, 2), (1, 1)); ((3, 1), (2, 1));
        ((3, 2), (4, 1)); ((4, 1), (1, 1)); ((5, 1), (4, 1))]) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example a_core_excl : coreOK aCore
    (let a := (1, 1) in let d := (4, 1) in
     [occ 1 a 1; occ 2 a 1; occ 3 a 1; occ 3 a 2; occ 3 d 2; occ 4 a 1;
      occ 4 d 1; occ 5 a 1; occ 5 d 1;
      itm 1 1 2 a 1; itm 1 1 3 a 2; itm 1 1 4 a 1; itm 2 1 3 a 1;
      itm 4 1 3 d 2; itm 4 1 5 a 1; itm 4 1 5 d 1;
      agr 1 1 2 1; agr 1 1 3 2; agr 1 1 4 1; agr 2 1 3 1; agr 4 1 3 2;
      agr 4 1 5 1]) = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (k) aCore's smaller sibling, plus one unrelated package: the
     reduction of "the root needs 1 at 0", and (X,0) with no edges.  It
     fails the image test and is carried. *)
  Definition kI : Vis.Inst :=
    mkVis [(0, 0); (1, 0)] [((0, 0), (1, vsl [0]))] [] r0.
  Definition kCore : C.Inst :=
    C.MkInst (C.PackageSet.add (xN, 0) (C.inst_real (reduce kI)))
      (C.inst_deps (reduce kI)) (C.inst_root (reduce kI)).
  Definition kL := [occ 0 r0 0; itm 0 0 1 r0 0; occ 1 r0 0; agr 0 0 1 0].
  Example k_image : Lift.imageb r0 kCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example k_dec : decOK (lift kCore) kCore kL = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (i) The root needs a carried name X at 1 or 2.  W accepts both
     versions with only one a child of the root, and encodes the visible
     one. *)
  Definition i12 :=
    mkCore [occ 0 r0 0; (xN, 1); (xN, 2)]
      [(occ 0 r0 0, (xN, cvs [1; 2]))] (occ 0 r0 0).
  Definition rootW := fromCore (occ 0 r0 0).
  Example i12_image : Lift.imageb r0 i12 = false.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_dec : decOK (lift i12) i12 [occ 0 r0 0; (xN, 2)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_w : wOK (lift i12) [rootW; fromCore (xN, 1);
                                  fromCore (xN, 2)]
    [(fromCore (xN, 1), rootW)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i12_enc :
    C.PackageSet.equal
      (encodeW (lift i12)
         (Wide.PackageSet.ofList [rootW; fromCore (xN, 1);
                                  fromCore (xN, 2)],
          Wide.ParentRel.ofList [(fromCore (xN, 1), rootW)]))
      (C.PackageSet.ofList [occ 0 r0 0; (xN, 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (g) The root needs X at 1, and (X,1) needs the Occurrence of 7 at the
     root's origin.  The lift mentions no 7, so that Occurrence is
     carried. *)
  Definition gCore :=
    mkCore [occ 0 r0 0; (xN, 1); occ 7 r0 0]
      [(occ 0 r0 0, (xN, cvs [1]));
       ((xN, 1), (ReducedN.Occurrence 7 r0, cvs [0]))]
      (occ 0 r0 0).
  Example g_image : Lift.imageb r0 gCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example g_dec : decOK (lift gCore) gCore
    [occ 0 r0 0; (xN, 1); occ 7 r0 0] = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (n) (X,1) needs the root's name at 5: the core has no resolution.
     (o) at 0, the root's own version. *)
  Definition nCore (v : nat) :=
    mkCore [occ 0 r0 0; (xN, 1)]
      [(occ 0 r0 0, (xN, cvs [1]));
       ((xN, 1), (ReducedN.Occurrence 0 r0, cvs [v]))] (occ 0 r0 0).
  Example n_core : coreOK (nCore 5) [occ 0 r0 0; (xN, 1)] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example o_dec : decOK (lift (nCore 0)) (nCore 0) [occ 0 r0 0; (xN, 1)]
    = true.
  Proof. vm_compute; reflexivity. Qed.

  (* Roots of other shapes, carried: (X,0) needing the Occurrence of 0
     at r0; an Occurrence at another origin; and the root's name at
     another version. *)
  Definition tX :=
    mkCore [(xN, 0); occ 0 r0 0] [((xN, 0), (ReducedN.Occurrence 0 r0,
                                             cvs [0]))] (xN, 0).
  Example tX_dec : decOK (lift tX) tX [(xN, 0); occ 0 r0 0] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example tO_dec : decOK (lift tO) tO [occ 1 (3, 3) 2; (xN, 2)] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example tR_dec : decOK (lift tR) tR [occ 0 r0 5; occ 1 r0 0] = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (x) (a)'s core, with the root also needing another ecosystem's name
     7 at 1 or 2.  It fails the image test, so everything is carried, the
     Orig name among the rest. *)
  Definition x7 (v : nat) : C.Package.t := (ReducedN.Orig 7, v).
  Definition xCore :=
    C.MkInst (C.PackageSet.add (x7 1) (C.PackageSet.add (x7 2)
                (C.inst_real aCore)))
      (C.DependencyRel.add (occ 1 (1, 1) 1, (ReducedN.Orig 7, cvs [1; 2]))
         (C.inst_deps aCore))
      (C.inst_root aCore).
  Example x_image : Lift.imageb (1, 1) xCore = false.
  Proof. vm_compute; reflexivity. Qed.
  Example x_carried :
    Wide.PackageSet.mem (fromCore (x7 1)) (Wide.inst_real (lift xCore))
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example x_core : coreOK xCore aEnc = false.
  Proof. vm_compute; reflexivity. Qed.
  Example x_dec : decOK (lift xCore) xCore (x7 1 :: aEnc) = true.
  Proof. vm_compute; reflexivity. Qed.
End VisExamples.

(* The pair px and py: the root (0,0) needs 1 at 0
   or 1 and 2 at 0; (1,0) needs 2 at 0, privately; (2,0) needs 3 at 1 or
   2, publicly.  One branch of the root's choice of 1 is dead: (1,0) in
   px, (1,1) in py.  Both lack the package for (2,0) choosing (3,2) seen
   from (1,0).  Both fail the image test and are carried. *)
Module Pair.
  Import NatCarry Vis.Reduction Codec Examples VisExamples.

  Definition pxI (dead : nat * nat) (vs3 : list nat) : Vis.Inst :=
    mkVis [(0, 0); (1, 0); (1, 1); (2, 0); (3, 1); (3, 2)]
      [((0, 0), (1, vsl [0; 1])); ((0, 0), (2, vsl [0]));
       ((1, 0), (2, vsl [0])); (dead, (9, vsl [0]));
       ((2, 0), (3, vsl vs3))]
      [(dead, 9); ((2, 0), 3)] r0.
  Definition removePkg (z : C.Package.t) (K : C.Inst) : C.Inst :=
    C.MkInst (C.PackageSet.remove z (C.inst_real K))
      (C.DependencyRel.filter (fun e => negb (Lift.ceqb (fst e) z))
         (C.inst_deps K))
      (C.inst_root K).
  Definition z := itm 2 0 3 p0 2.
  Definition jx := pxI (1, 0) [1; 2].
  Definition px := removePkg z (reduce jx).
  Definition py := removePkg z (reduce (pxI (1, 1) [1; 2])).

  Definition sxL :=
    C.PackageSet.elements
      (coreResolution jx (Vis.PackageSet.ofList [(0, 0); (1, 1); (2, 0);
                                                  (3, 2)])
         (Vis.ParentRel.ofList [((1, 1), (0, 0)); ((2, 0), (0, 0));
                                ((3, 2), (2, 0))])).
  Definition syL :=
    C.PackageSet.elements
      (coreResolution (pxI (1, 1) [1; 2])
         (Vis.PackageSet.ofList [(0, 0); (1, 0); (2, 0); (3, 1)])
         (Vis.ParentRel.ofList [((1, 0), (0, 0)); ((2, 0), (0, 0));
                                ((2, 0), (1, 0)); ((3, 1), (2, 0))])).

  Example px_image : Lift.imageb r0 px = false.
  Proof. vm_compute; reflexivity. Qed.
  Example py_image : Lift.imageb r0 py = false.
  Proof. vm_compute; reflexivity. Qed.
  Example px_dec : decOK (lift px) px sxL = true.
  Proof. vm_compute; reflexivity. Qed.
  Example py_dec : decOK (lift py) py syL = true.
  Proof. vm_compute; reflexivity. Qed.
End Pair.
