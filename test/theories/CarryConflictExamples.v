From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryConflict.
Import ListNotations.

(* The resolutions of each example on both sides, and the codec between
   them, by membership alone, as in CarryConflictClassExamples.v. *)
Module CfExamples.
  Import NatCarry Cf.Reduction Codec Examples.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  Definition hitsW (Sl : list Wide.Package.t) (n : nat)
      (vs : Wide.VSet.t) :=
    existsb (fun q => Nat.eqb n (fst q) && Wide.VSet.mem (snd q) vs) Sl.

  Definition wOK (J : Wide.Inst) (Sl : list Wide.Package.t) : bool :=
    let SS := Wide.PackageSet.ofList Sl in
    forallb (fun p => Wide.PackageSet.mem p (Wide.inst_real J)) Sl &&
    Wide.PackageSet.mem (Wide.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wide.PackageSet.mem p SS) || hitsW Sl n vs)
      (Wide.Source.DependencyRel.elements (Wide.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wide.PackageSet.mem p SS) || negb (hitsW Sl n vs))
      (Wide.ConflictRel.elements (Wide.inst_conf J)).

  (* The codec on lists. *)
  Definition enc (J : Wide.Inst) (Sl : list Wide.Package.t) :=
    C.PackageSet.elements (encodeW J (Wide.PackageSet.ofList Sl)).
  Definition dec (J : Wide.Inst) (Sl : list C.Package.t) :=
    Wide.PackageSet.elements (decodeW J (C.PackageSet.ofList Sl)).

  (* (a) fig.conflict: W has {(1,1)} and {(1,1), (2,1)}; the core's
     resolution of the first adds ⊥2.  Choosing (2,2) is excluded on both
     sides. *)
  Example cfA_w : wOK cfA_lift [o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfA_w_21 : wOK cfA_lift [o 1 1; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example cfA_w_conf : wOK cfA_lift [o 1 1; o 2 2] = false.
  Proof. reflexivity. Qed.
  Example cfA_core : coreOK cfA [o 1 1; b 2] = true.
  Proof. reflexivity. Qed.
  Example cfA_core_conf : coreOK cfA [o 1 1; o 2 2] = false.
  Proof. reflexivity. Qed.
  Example cfA_enc : enc cfA_lift [o 1 1] = [o 1 1; b 2].
  Proof. reflexivity. Qed.
  Example cfA_dec : dec cfA_lift [o 1 1; b 2] = [o 1 1].
  Proof. reflexivity. Qed.

  (* (b) Both sides have {(1,10), (2,20)}, and encode adds nothing. *)
  Example cfB_core : coreOK cfB [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfB_w : wOK (Lift.lift tt cfB) [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfB_enc : enc (Lift.lift tt cfB) [o 1 10; o 2 20] =
    [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (b') (3,30) is optional.  Carried, both sides have it optional. *)
  Definition cfG := mkCore [o 1 10; o 2 20; o 3 30]
    [(o 1 10, (2, cvs [O 20]))] (o 1 10).
  Example cfG_core : coreOK cfG [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfG_core_3 : coreOK cfG [o 1 10; o 2 20; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example cfG_w : wOK (Lift.lift tt cfG) [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfG_w_3 :
    wOK (Lift.lift tt cfG) [o 1 10; o 2 20; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example cfG_enc : enc (Lift.lift tt cfG) [o 1 10; o 2 20] =
    [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (c) Neither side has a resolution. *)
  Example cfC_core : coreOK cfC [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example cfC_core_2 : coreOK cfC [o 1 10; o 2 20] = false.
  Proof. reflexivity. Qed.
  Example cfC_w : wOK (Lift.lift tt cfC) [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example cfC_w_2 : wOK (Lift.lift tt cfC) [o 1 10; o 2 20] = false.
  Proof. reflexivity. Qed.

  (* (d) Both sides have {(1,1), ⊥2, (3,1)}. *)
  Example cfD_core : coreOK cfD [o 1 1; b 2; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example cfD_w : wOK (Lift.lift tt cfD) [o 1 1; b 2; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example cfD_w_no3 : wOK (Lift.lift tt cfD) [o 1 1; b 2] = false.
  Proof. reflexivity. Qed.
  Example cfD_enc : enc (Lift.lift tt cfD) [o 1 1; b 2; o 3 1] =
    [o 1 1; b 2; o 3 1].
  Proof. reflexivity. Qed.

  (* (u) A dead package of a name without ⊥: (2,1) needs a version of 2
     that does not exist.  Carried, no resolution of either side has it,
     and encode does not pad 2. *)
  Definition cfU := mkCore [o 1 1; o 2 1] [(o 2 1, (2, cvs [O 2]))] (o 1 1).
  Example cfU_core : coreOK cfU [o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfU_w : wOK (Lift.lift tt cfU) [o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfU_w_2 : wOK (Lift.lift tt cfU) [o 1 1; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example cfU_enc : enc (Lift.lift tt cfU) [o 1 1] = [o 1 1].
  Proof. reflexivity. Qed.

  (* (r) The core root is an absent package.  Its name is carried; both
     sides have {⊥2, (1,1)}. *)
  Definition cfR := mkCore [b 2; o 1 1] [(b 2, (1, cvs [O 1]))] (b 2).
  Example cfR_core : coreOK cfR [b 2; o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfR_w : wOK (Lift.lift tt cfR) [b 2; o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfR_enc : enc (Lift.lift tt cfR) [b 2; o 1 1] = [o 1 1; b 2].
  Proof. reflexivity. Qed.

  (* (qa), (qb) ⊥2 is not real; in qa every resolution has (2,1), in qb
     none has.  Carried, 2 is never padded, so nothing has to decide which
     branch is dead.  4 is recognised and padded on both. *)
  Definition qEdges (dead : nat) :=
    [(o 1 1, (3, cvs [O 1; O 2])); (o 3 1, (2, cvs [O 1]));
     (o 2 1, (3, cvs [O 1])); (o 3 dead, (4, cvs [O 1]))].
  Definition qa := mkCore [o 1 1; o 2 1; o 3 1; o 3 2; b 4]
    (qEdges 2) (o 1 1).
  Definition qb := mkCore [o 1 1; o 2 1; o 3 1; o 3 2; b 4]
    (qEdges 1) (o 1 1).
  Example qa_core : coreOK qa [o 1 1; o 3 1; o 2 1; b 4] = true.
  Proof. reflexivity. Qed.
  Example qa_w : wOK (Lift.lift tt qa) [o 1 1; o 3 1; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example qa_w_32 : wOK (Lift.lift tt qa) [o 1 1; o 3 2] = false.
  Proof. reflexivity. Qed.
  Example qa_enc : enc (Lift.lift tt qa) [o 1 1; o 3 1; o 2 1] =
    [o 1 1; o 2 1; o 3 1; b 4].
  Proof. reflexivity. Qed.
  Example qb_core : coreOK qb [o 1 1; o 3 2; b 4] = true.
  Proof. reflexivity. Qed.
  Example qb_w : wOK (Lift.lift tt qb) [o 1 1; o 3 2] = true.
  Proof. reflexivity. Qed.
  Example qb_w_31 : wOK (Lift.lift tt qb) [o 1 1; o 3 1; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example qb_enc : enc (Lift.lift tt qb) [o 1 1; o 3 2] =
    [o 1 1; o 3 2; b 4].
  Proof. reflexivity. Qed.
  Example qb_dec : dec (Lift.lift tt qb) [o 1 1; o 3 2; b 4] =
    [o 1 1; o 3 2].
  Proof. reflexivity. Qed.
End CfExamples.
