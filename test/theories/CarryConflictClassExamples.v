From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryConflictClass.
Import ListNotations.

(* The resolutions of each example on both sides, and the codec between
   them, by membership alone: the checker does not reduce under reflexivity
   on these types. *)
Module CCExamples.
  Import NatCarry CC.Reduction Codec Examples.

  Definition nameEq (n m : ReducedN.t) : bool :=
    match ReducedN.compare n m with Eq => true | _ => false end.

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
        match ReducedV.compare (snd p) (snd q) with Eq => true | _ => false
        end) Sl) Sl.

  Definition wOK (I : Wide.Inst) (Sl : list Wide.Package.t) : bool :=
    let SS := Wide.PackageSet.ofList Sl in
    let Om := Wide.ConflictClassRel.elements (Wide.inst_cls I) in
    forallb (fun p => Wide.PackageSet.mem p (Wide.inst_real I)) Sl &&
    Wide.PackageSet.mem (Wide.inst_root I) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wide.PackageSet.mem p SS) ||
        existsb (fun q => nwEq n (fst q) && Wide.VSet.mem (snd q) vs) Sl)
      (Wide.Source.DependencyRel.elements (Wide.inst_deps I)) &&
    forallb (fun p => forallb (fun q =>
        negb (nwEq (fst p) (fst q)) || vwEq (snd p) (snd q)) Sl) Sl &&
    forallb (fun '((p, k)) => forallb (fun '((q, k')) =>
        negb (nwEq k k' && Wide.PackageSet.mem p SS &&
              Wide.PackageSet.mem q SS) || pwEq p q) Om) Om.

  Definition encOK (J : Wide.Inst) (Sl : list Wide.Package.t)
      (El : list C.Package.t) : bool :=
    C.PackageSet.equal (encodeW J (Wide.PackageSet.ofList Sl))
      (C.PackageSet.ofList El).
  Definition decOK (J : Wide.Inst) (El : list C.Package.t)
      (Sl : list Wide.Package.t) : bool :=
    Wide.PackageSet.equal (decodeW J (C.PackageSet.ofList El))
      (Wide.PackageSet.ofList Sl).

  (* (a) fig.conflict-class: its resolution is {(1,1), (2,2), (3,1)}; the core's
     adds class 0 at name 3; choosing (2,1), in class 0 with (3,1), is
     excluded on both sides. *)
  Example ccA_lift_explicit : sameW liftA
    (mkW [wo 1 1; wo 2 1; wo 2 2; wo 3 1; wo 4 1]
       [(wo 1 1, (NW.Orig 2, wvs [VW.Orig 1; VW.Orig 2]));
        (wo 1 1, (NW.Orig 3, wvs [VW.Orig 1]))]
       [(wo 2 1, NW.Orig 0); (wo 3 1, NW.Orig 0); (wo 4 1, NW.Orig 0)]
       (wo 1 1))
    = true.
  Proof. reflexivity. Qed.
  Example ccA_w : wOK liftA [wo 1 1; wo 2 2; wo 3 1] = true.
  Proof. reflexivity. Qed.
  Example ccA_w_excl : wOK liftA [wo 1 1; wo 2 1; wo 3 1] = false.
  Proof. reflexivity. Qed.
  Example ccA_core : coreOK ccA [o 1 1; o 2 2; o 3 1; kp 0 3] = true.
  Proof. reflexivity. Qed.
  Example ccA_core_excl :
    coreOK ccA [o 1 1; o 2 1; kp 0 2; o 3 1; kp 0 3] = false.
  Proof. reflexivity. Qed.
  Example ccA_enc :
    encOK liftA [wo 1 1; wo 2 2; wo 3 1] [o 1 1; o 2 2; o 3 1; kp 0 3] = true.
  Proof. reflexivity. Qed.
  Example ccA_dec :
    decOK liftA [o 1 1; o 2 2; o 3 1; kp 0 3] [wo 1 1; wo 2 2; wo 3 1] = true.
  Proof. reflexivity. Qed.

  (* (b) Both sides have {(1,10), (2,20)}. *)
  Example ccB_core : coreOK ccB [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_w : wOK liftB [wo 1 10; wo 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_enc : encOK liftB [wo 1 10; wo 2 20] [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example ccB_dec : decOK liftB [o 1 10; o 2 20] [wo 1 10; wo 2 20] = true.
  Proof. reflexivity. Qed.

  (* (c) The root needs class 0 with no version.  The edge is not at
     {OfName 1}, so class 0 is carried: the root needs (Carried 0) at no
     version.  Neither side has a resolution. *)
  Definition ccC := mkCore [o 1 10; kp 0 1]
    [(o 1 10, (ReducedN.Class 0, C.VSet.empty))] (o 1 10).
  Definition liftC := Lift.lift tt ccC.
  Example ccC_lift : sameW liftC
    (mkW [wo 1 10; wk 0 1] [(wo 1 10, (NW.Carried 0, Wide.VSet.empty))] []
       (wo 1 10)) = true.
  Proof. reflexivity. Qed.
  Example ccC_core_root : coreOK ccC [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example ccC_core_cls : coreOK ccC [o 1 10; kp 0 1] = false.
  Proof. reflexivity. Qed.
  Example ccC_w_root : wOK liftC [wo 1 10] = false.
  Proof. reflexivity. Qed.
  Example ccC_w_cls : wOK liftC [wo 1 10; wk 0 1] = false.
  Proof. reflexivity. Qed.

  (* (d) The lift's resolutions are the core's: {(1,1), class 0 at 2},
     with (2,1) or not, and the same at 3. *)
  Example ccD_core : coreOK ccD [o 1 1; kp 0 2] = true.
  Proof. reflexivity. Qed.
  Example ccD_core_root_alone : coreOK ccD [o 1 1] = false.
  Proof. reflexivity. Qed.
  Example ccD_core_both : coreOK ccD [o 1 1; kp 0 2; kp 0 3] = false.
  Proof. reflexivity. Qed.
  Example ccD_w : wOK liftD [wo 1 1; wk 0 2] = true.
  Proof. reflexivity. Qed.
  Example ccD_w_root_alone : wOK liftD [wo 1 1] = false.
  Proof. reflexivity. Qed.
  Example ccD_w_both : wOK liftD [wo 1 1; wk 0 2; wk 0 3] = false.
  Proof. reflexivity. Qed.
  Example ccD_enc : encOK liftD [wo 1 1; wk 0 2] [o 1 1; kp 0 2] = true.
  Proof. reflexivity. Qed.
  Example ccD_dec : decOK liftD [o 1 1; kp 0 2] [wo 1 1; wk 0 2] = true.
  Proof. reflexivity. Qed.

  (* (h) The root needs class 0 at another name, 2, and that class package
     needs (2,1).  Class 0 is carried; both sides have {(1,1), class 0 at
     2, (2,1)}, and not without (2,1). *)
  Definition ccH := mkCore [o 1 1; kp 0 2; o 2 1]
    [(o 1 1, (ReducedN.Class 0, cvs [ReducedV.OfName 2]));
     (kp 0 2, (ReducedN.Orig 2, cvs [ReducedV.Orig 1]))] (o 1 1).
  Definition liftH := Lift.lift tt ccH.
  Example ccH_lift : sameW liftH
    (mkW [wo 1 1; wk 0 2; wo 2 1]
       [(wo 1 1, (NW.Carried 0, wvs [VW.Carried 2]));
        (wk 0 2, (NW.Orig 2, wvs [VW.Orig 1]))]
       [] (wo 1 1)) = true.
  Proof. reflexivity. Qed.
  Example ccH_core : coreOK ccH [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example ccH_core_no2 : coreOK ccH [o 1 1; kp 0 2] = false.
  Proof. reflexivity. Qed.
  Example ccH_w : wOK liftH [wo 1 1; wk 0 2; wo 2 1] = true.
  Proof. reflexivity. Qed.
  Example ccH_w_no2 : wOK liftH [wo 1 1; wk 0 2] = false.
  Proof. reflexivity. Qed.
  Example ccH_enc :
    encOK liftH [wo 1 1; wk 0 2; wo 2 1] [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example ccH_dec :
    decOK liftH [o 1 1; kp 0 2; o 2 1] [wo 1 1; wk 0 2; wo 2 1] = true.
  Proof. reflexivity. Qed.

  (* (p2), (p3) The root (1,1) needs class 0 at name 2 or name 3; each
     member needs its class package and each class package its member; in
     p2 (3,1) needs the missing (4,1), in p3 (2,1) does.  Class 0 is
     carried, so the lift need not find the dead branch: the lift's
     resolution is p2's {(1,1), class 0 at 2, (2,1)}, and p3's at 3. *)
  Definition pEdges (dead : nat) :=
    [(o 1 1, (ReducedN.Class 0, cvs [ReducedV.OfName 2; ReducedV.OfName 3]));
     (o 2 1, (ReducedN.Class 0, cvs [ReducedV.OfName 2]));
     (o 3 1, (ReducedN.Class 0, cvs [ReducedV.OfName 3]));
     (kp 0 2, (ReducedN.Orig 2, cvs [ReducedV.Orig 1]));
     (kp 0 3, (ReducedN.Orig 3, cvs [ReducedV.Orig 1]));
     (o dead 1, (ReducedN.Orig 4, cvs [ReducedV.Orig 1]))].
  Definition p2 := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    (pEdges 3) (o 1 1).
  Definition p3 := mkCore [o 1 1; o 2 1; o 3 1; kp 0 2; kp 0 3]
    (pEdges 2) (o 1 1).
  Definition wpEdges (dead : nat) :=
    [(wo 1 1, (NW.Carried 0, wvs [VW.Carried 2; VW.Carried 3]));
     (wo 2 1, (NW.Carried 0, wvs [VW.Carried 2]));
     (wo 3 1, (NW.Carried 0, wvs [VW.Carried 3]));
     (wk 0 2, (NW.Orig 2, wvs [VW.Orig 1]));
     (wk 0 3, (NW.Orig 3, wvs [VW.Orig 1]));
     (wo dead 1, (NW.Orig 4, wvs [VW.Orig 1]))].
  Definition liftP2 := Lift.lift tt p2.
  Definition liftP3 := Lift.lift tt p3.
  Example p2_lift : sameW liftP2
    (mkW [wo 1 1; wo 2 1; wo 3 1; wk 0 2; wk 0 3] (wpEdges 3) [] (wo 1 1))
    = true.
  Proof. reflexivity. Qed.
  Example p3_lift : sameW liftP3
    (mkW [wo 1 1; wo 2 1; wo 3 1; wk 0 2; wk 0 3] (wpEdges 2) [] (wo 1 1))
    = true.
  Proof. reflexivity. Qed.
  Example p2_core : coreOK p2 [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example p2_core_3 : coreOK p2 [o 1 1; kp 0 3; o 3 1] = false.
  Proof. reflexivity. Qed.
  Example p3_core : coreOK p3 [o 1 1; kp 0 3; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example p3_core_2 : coreOK p3 [o 1 1; kp 0 2; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example p2_w : wOK liftP2 [wo 1 1; wk 0 2; wo 2 1] = true.
  Proof. reflexivity. Qed.
  Example p2_w_3 : wOK liftP2 [wo 1 1; wk 0 3; wo 3 1] = false.
  Proof. reflexivity. Qed.
  Example p3_w : wOK liftP3 [wo 1 1; wk 0 3; wo 3 1] = true.
  Proof. reflexivity. Qed.
  Example p3_w_2 : wOK liftP3 [wo 1 1; wk 0 2; wo 2 1] = false.
  Proof. reflexivity. Qed.
  Example p2_enc :
    encOK liftP2 [wo 1 1; wk 0 2; wo 2 1] [o 1 1; kp 0 2; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example p3_dec :
    decOK liftP3 [o 1 1; kp 0 3; o 3 1] [wo 1 1; wk 0 3; wo 3 1] = true.
  Proof. reflexivity. Qed.

  (* (m) A recognised class and a carried one, sharing the root: (1,10)
     and (2,20) are members of class 0 in the reduction's shape; (1,10)
     also needs class 1 at name 2, whose class package needs (3,30).
     Class 0 becomes a class of the lift and class 1 is carried.  Both
     sides have {(1,10), (class 1 at 2), (3,30)}, the core with class 0
     at 1 as well, and choosing (2,20) too is excluded on both. *)
  Definition ccM := mkCore [o 1 10; kp 0 1; o 2 20; kp 0 2; kp 1 2; o 3 30]
    [(o 1 10, (ReducedN.Class 0, cvs [ReducedV.OfName 1]));
     (o 2 20, (ReducedN.Class 0, cvs [ReducedV.OfName 2]));
     (o 1 10, (ReducedN.Class 1, cvs [ReducedV.OfName 2]));
     (kp 1 2, (ReducedN.Orig 3, cvs [ReducedV.Orig 30]))] (o 1 10).
  Definition liftM := Lift.lift tt ccM.
  Example ccM_lift : sameW liftM
    (mkW [wo 1 10; wo 2 20; wk 1 2; wo 3 30]
       [(wo 1 10, (NW.Carried 1, wvs [VW.Carried 2]));
        (wk 1 2, (NW.Orig 3, wvs [VW.Orig 30]))]
       [(wo 1 10, NW.Orig 0); (wo 2 20, NW.Orig 0)] (wo 1 10)) = true.
  Proof. reflexivity. Qed.
  Example ccM_core : coreOK ccM [o 1 10; kp 0 1; kp 1 2; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example ccM_core_excl :
    coreOK ccM [o 1 10; kp 0 1; kp 1 2; o 3 30; o 2 20; kp 0 2] = false.
  Proof. reflexivity. Qed.
  Example ccM_w : wOK liftM [wo 1 10; wk 1 2; wo 3 30] = true.
  Proof. reflexivity. Qed.
  Example ccM_w_excl : wOK liftM [wo 1 10; wk 1 2; wo 3 30; wo 2 20] = false.
  Proof. reflexivity. Qed.
  Example ccM_enc : encOK liftM [wo 1 10; wk 1 2; wo 3 30]
    [o 1 10; kp 0 1; kp 1 2; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example ccM_dec : decOK liftM [o 1 10; kp 0 1; kp 1 2; o 3 30]
    [wo 1 10; wk 1 2; wo 3 30] = true.
  Proof. reflexivity. Qed.

  (* (x) The reduction of fig.conflict-class's instance with a dependency from
     (Class 0, Orig 5), which is not real.  A package of class 0 has a
     dependency, so class 0 is carried. *)
  Definition ccX := C.MkInst (C.inst_real ccA)
    (C.DependencyRel.add ((ReducedN.Class 0, ReducedV.Orig 5),
       (ReducedN.Orig 1, cvs [ReducedV.Orig 1])) (C.inst_deps ccA))
    (C.inst_root ccA).
  Example ccX_rec : Lift.recog ccX 0 = false.
  Proof. reflexivity. Qed.
  Example ccX_cls : Wide.ConflictClassRel.is_empty
    (Wide.inst_cls (Lift.lift tt ccX)) = true.
  Proof. reflexivity. Qed.
End CCExamples.
