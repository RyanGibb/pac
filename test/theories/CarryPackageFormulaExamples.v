From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryPackageFormula.
Import ListNotations.

(* The lift on the reduction's output, the resolutions of each example on
   both sides, and the codec between them, by membership alone, as in
   CarryConflictClassExamples.v. *)
Module PFExamples.
  Import NatCarry PF.Reduction Codec Examples.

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

  Definition wOK (J : Wide.Inst) (Sl : list Wide.Package.t) : bool :=
    let SS := Wide.PackageSet.ofList Sl in
    forallb (fun p => Wide.PackageSet.mem p (Wide.inst_real J)) Sl &&
    Wide.PackageSet.mem (Wide.inst_root J) SS &&
    forallb (fun '((p, psi)) =>
        negb (Wide.PackageSet.mem p SS) || Wide.satisfiesb SS psi)
      (Wide.DependencyRel.elements (Wide.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  Definition sameC (A B : C.PackageSet.t) : bool := C.PackageSet.equal A B.
  Definition sameWS (A B : Wide.PackageSet.t) : bool :=
    Wide.PackageSet.equal A B.

  Definition cS (l : list C.Package.t) := C.PackageSet.ofList l.
  Definition wS (l : list Wide.Package.t) := Wide.PackageSet.ofList l.

  (* (a) The reduction of fig.package-formula's instance, writing A, B, C as 1,
     2, 3: (1,1) needs (2 at 2 and 3 at 1) or (2 at 1 and not 3 at 1).  The lift
     is the embedded normal form, here the instance.  W's resolution {(1,1),
     (2,1)} encodes to the core's, which takes the second alternative and the
     absent 3, and that decodes back; (2,1) beside (3,1) is excluded on both
     sides. *)
  Definition sA := [PF.FConj (PF.FAtom 2 (PF.VSet.singleton 2)) (at1 3);
                    PF.FConj (at1 2) (PF.FNeg (at1 3))].
  Definition fig4_9 : PF.Inst :=
    mkPF [(1, 1); (2, 1); (2, 2); (3, 1)]
      [((1, 1), PF.FDisj (PF.FConj (PF.FAtom 2 (PF.VSet.singleton 2)) (at1 3))
                  (PF.FConj (at1 2) (PF.FNeg (at1 3))))] (1, 1).
  Definition pfA := reduce fig4_9.
  Definition liftA := Lift.lift tt pfA.
  Example pfA_lift :
    sameW liftA (embedW (Lifting.normalForm fig4_9)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_w : wOK liftA [o 1 1; o 2 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_w_0 : wOK liftA [o 1 1; o 2 2; o 3 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_w_excl : wOK liftA [o 1 1; o 2 1; o 3 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_w_none : wOK liftA [o 1 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_core : coreOK pfA [o 1 1; o 2 1; dj sA 1; bot 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_encode : sameC (encodeW liftA (wS [o 1 1; o 2 1]))
    (cS [o 1 1; o 2 1; dj sA 1; bot 3]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_decode : sameWS
    (decodeW liftA (cS [o 1 1; o 2 1; dj sA 1; bot 3]))
    (wS [o 1 1; o 2 1]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_core_excl :
    coreOK pfA [o 1 1; o 2 1; o 3 1; dj sA 1] = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (b) Both sides have {(1,10), (2,20)}, and the encoding pads
     nothing. *)
  Example pfB_core : coreOK pfB [o 1 10; o 2 20] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_core_no2 : coreOK pfB [o 1 10] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_w : wOK liftB [o 1 10; o 2 20] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_w_no2 : wOK liftB [o 1 10] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_w_ph : wOK liftB [o 1 10; o 2 20; bot 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_encode :
    sameC (encodeW liftB (wS [o 1 10; o 2 20])) (cS [o 1 10; o 2 20])
    = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (c) Neither side has a resolution. *)
  Example pfC_core : coreOK pfC [o 1 1; dj dA 0; o 2 1; bot 3] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfC_w : wOK liftC [o 1 1; dj dA 0; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (d) Both sides choose alternative 0 with (5,1), and the encoding pads
     the absent 2 and 3. *)
  Example pfD_core :
    coreOK pfD [o 1 1; dj dA 0; o 5 1; bot 2; bot 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_w : wOK liftD [o 1 1; dj dA 0; o 5 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_w_2 : wOK liftD [o 1 1; dj dA 0; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_encode : sameC (encodeW liftD (wS [o 1 1; dj dA 0; o 5 1]))
    (cS [o 1 1; dj dA 0; o 5 1; bot 2; bot 3]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_decode : sameWS
    (decodeW liftD (cS [o 1 1; dj dA 0; o 5 1; bot 2; bot 3]))
    (wS [o 1 1; dj dA 0; o 5 1]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (pA), (pB) The root (1,1) needs 5 at 1 or 2; (5,1) needs (2,1) and
     (5,2) needs (3,1); in pA it is (3,1) that needs (4,1), which is not
     real, and in pB (2,1).  Only 4 has an absent package.  The lift
     recognises it, and holds a placeholder for each of 1, 2, 3 and 5, so
     the encoding pads 4 alone.  It never decides which branch is dead:
     W's own semantics do. *)
  Definition pEdges (dead : nat) :=
    [(o 1 1, (ReducedN.Orig 5, cvs [ReducedV.Orig 1; ReducedV.Orig 2]));
     (o 5 1, (ReducedN.Orig 2, cvs [ReducedV.Orig 1]));
     (o 5 2, (ReducedN.Orig 3, cvs [ReducedV.Orig 1]));
     (o dead 1, (ReducedN.Orig 4, cvs [ReducedV.Orig 1]))].
  Definition pA := mkCore [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 4]
    (pEdges 3) (o 1 1).
  Definition pB := mkCore [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 4]
    (pEdges 2) (o 1 1).
  Definition wEdges (dead : nat) :=
    [(o 1 1, wat (ReducedN.Orig 5) [ReducedV.Orig 1; ReducedV.Orig 2]);
     (o 5 1, wat (ReducedN.Orig 2) [ReducedV.Orig 1]);
     (o 5 2, wat (ReducedN.Orig 3) [ReducedV.Orig 1]);
     (o dead 1, wat (ReducedN.Orig 4) [ReducedV.Orig 1]);
     ph 1; ph 2; ph 3; ph 5].
  Definition liftPA := Lift.lift tt pA.
  Definition liftPB := Lift.lift tt pB.
  Example pA_lift : sameW liftPA
    (mkW [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 1; bot 2; bot 3; bot 5]
       (wEdges 3) (o 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_lift : sameW liftPB
    (mkW [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 1; bot 2; bot 3; bot 5]
       (wEdges 2) (o 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_core : coreOK pA [o 1 1; o 5 1; o 2 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_core_3 : coreOK pA [o 1 1; o 5 2; o 3 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_core : coreOK pB [o 1 1; o 5 2; o 3 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_core_2 : coreOK pB [o 1 1; o 5 1; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_w : wOK liftPA [o 1 1; o 5 1; o 2 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_w_3 : wOK liftPA [o 1 1; o 5 2; o 3 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_w : wOK liftPB [o 1 1; o 5 2; o 3 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_w_2 : wOK liftPB [o 1 1; o 5 1; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_encode :
    sameC (encodeW liftPA (wS [o 1 1; o 5 1; o 2 1]))
      (cS [o 1 1; o 5 1; o 2 1; bot 4]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_encode_core :
    coreOK pA [o 1 1; o 5 1; o 2 1; bot 4] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_encode :
    sameC (encodeW liftPB (wS [o 1 1; o 5 2; o 3 1]))
      (cS [o 1 1; o 5 2; o 3 1; bot 4]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_encode_core :
    coreOK pB [o 1 1; o 5 2; o 3 1; bot 4] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_decode :
    sameWS (decodeW liftPA (cS [o 1 1; o 5 1; o 2 1; bot 4]))
      (wS [o 1 1; o 5 1; o 2 1]) = true.
  Proof. vm_compute; reflexivity. Qed.
End PFExamples.
