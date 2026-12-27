From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import Core VersionFormula CarryVersionFormula.
Import ListNotations.

(* The lift on the reduction's output and on core instances it never
   produces, and the resolutions on both sides. *)
Module VFExamples.
  Import NatCarry VF.Reduction Examples.

  (* Resolution conditions as booleans, by membership alone, as in
     test/theories/CarryConflictClassExamples.v. *)
  Definition coreOK (I' : C.Inst) (Sl : list (nat * nat)) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  Definition vfOK (I : VF.Inst) (Sl : list (nat * nat)) : bool :=
    let SS := VF.PackageSet.ofList Sl in
    forallb (fun p => VF.PackageSet.mem p (VF.inst_real I)) Sl &&
    VF.PackageSet.mem (VF.inst_root I) SS &&
    forallb (fun '((p, (n, phi))) =>
        negb (VF.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && VF.satisfiesb (snd q) phi) Sl)
      (VF.DependencyRel.elements (VF.inst_deps I)) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  (* (a) sec.a-la-carte.lifting's example, writing the name as 2 and the root as
     (1,1): over real versions 1, 2 and 3, (= 1) or (= 2), and (<= 2),
     both reduce to 2 at {1, 2}, which lifts to (>= 1) and (<= 2), the
     normal form of both.  Both sides choose (2,1) or (2,2), never (2,3). *)
  Definition rA := [(1, 1); (2, 1); (2, 2); (2, 3)].
  Definition vfI := mkVF rA [((1, 1), (2, VF.FDisj (veq 1) (veq 2)))] (1, 1).
  Definition vfI' := mkVF rA [((1, 1), (2, VF.FCmp OpLe 2))] (1, 1).
  Definition vfJ := mkVF rA
    [((1, 1), (2, VF.FConj (VF.FCmp OpGe 1) (VF.FCmp OpLe 2)))] (1, 1).
  Definition vfA := VF.Reduction.reduce vfI.
  Example vfA_core_edge : C.DependencyRel.equal (C.inst_deps vfA)
    (C.DependencyRel.ofList [((1, 1), (2, vs [1; 2]))]) = true.
  Proof. reflexivity. Qed.
  Example vfA_core_edge' : C.DependencyRel.equal
    (C.inst_deps (VF.Reduction.reduce vfI')) (C.inst_deps vfA) = true.
  Proof. reflexivity. Qed.
  Example vfA_lift : sameInst (Lift.lift tt vfA) vfJ = true.
  Proof. reflexivity. Qed.
  Example vfA_normalForm : sameInst (Lifting.normalForm vfI) vfJ = true.
  Proof. reflexivity. Qed.
  Example vfA_normalForm' : sameInst (Lifting.normalForm vfI') vfJ = true.
  Proof. reflexivity. Qed.
  Example vfA_source : vfOK vfI [(1, 1); (2, 1)] = true.
  Proof. reflexivity. Qed.
  Example vfA_source_2 : vfOK vfI [(1, 1); (2, 2)] = true.
  Proof. reflexivity. Qed.
  Example vfA_source_excl : vfOK vfI [(1, 1); (2, 3)] = false.
  Proof. reflexivity. Qed.
  Example vfA_source_excl' : vfOK vfI' [(1, 1); (2, 3)] = false.
  Proof. reflexivity. Qed.
  Example vfA_source_root : vfOK vfI [(1, 1)] = false.
  Proof. reflexivity. Qed.
  Example vfA_core : coreOK vfA [(1, 1); (2, 1)] = true.
  Proof. reflexivity. Qed.
  Example vfA_core_2 : coreOK vfA [(1, 1); (2, 2)] = true.
  Proof. reflexivity. Qed.
  Example vfA_core_excl : coreOK vfA [(1, 1); (2, 3)] = false.
  Proof. reflexivity. Qed.
  Example vfA_lift_excl : vfOK (Lift.lift tt vfA) [(1, 1); (2, 3)] = false.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name, as every core instance: (1,10) needs 2 at 20.
     The lift is (1,10) needs 2 at =20; both sides have {(1,10), (2,20)}
     and not {(1,10)}. *)
  Definition vfB := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20]))] (1, 10).
  Example vfB_lift : sameInst (Lift.lift tt vfB)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfB_core : coreOK vfB [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_core_root : coreOK vfB [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfB_source : vfOK (Lift.lift tt vfB) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_source_root : vfOK (Lift.lift tt vfB) [(1, 10)] = false.
  Proof. reflexivity. Qed.

  (* (c) Both sides have {(1,10), (2,20)}. *)
  Example vfC_core : coreOK vfC [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfC_source : vfOK (Lift.lift tt vfC) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.

  (* (c') Only the unreal version: the lift's edge is FBot, and neither
     side has a resolution. *)
  Definition vfC' := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [21]))] (1, 10).
  Example vfC'_lift : sameInst (Lift.lift tt vfC')
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, VF.FBot))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfC'_core : coreOK vfC' [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_core_2 : coreOK vfC' [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source : vfOK (Lift.lift tt vfC') [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source_2 :
    vfOK (Lift.lift tt vfC') [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.

  (* (r) Both sides have {(2,20)}. *)
  Example vfR_core : coreOK vfR [(2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfR_source : vfOK (Lift.lift tt vfR) [(2, 20)] = true.
  Proof. reflexivity. Qed.
End VFExamples.
