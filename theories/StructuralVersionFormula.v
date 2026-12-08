From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core VersionFormula.
From PackageCalculus Require Signatures StructuralLift.
Import ListNotations.

(* Version Formula reduces to Core over the same names and versions, so no
   core package is synthetic: every one is carried as itself.  What the
   reduction never produces is a version set naming a version that is not
   real, and a core root other than the given one. *)
Module StructuralVersionFormula (N V : UsualOrderedType).
  Module VF := VersionFormula N V.
  Import VF.Reduction.
  Module C := VF.Source.
  Module PEqb := UOTEqb VF.Package.

  (* The given root must bring the core root when it is another package:
     an edge to it at its own version. *)
  Definition rootDeps (x r' : VF.Package.t) : VF.DependencyRel.t :=
    if PEqb.eqb x r' then VF.DependencyRel.empty
    else VF.DependencyRel.singleton (x, (fst r', VF.FCmp OpEq (snd r'))).

  Definition lift (x : VF.Package.t) (I' : C.Inst) : VF.Inst :=
    VF.MkInst (C.inst_real I')
      (VF.DependencyRel.union
         (Lifting.liftDeps (C.inst_real I') (C.inst_deps I'))
         (rootDeps x (C.inst_root I'))) x.

  Definition StructuralHyp (_ : VF.Package.t) (_ : C.Inst) : Prop := True.
End StructuralVersionFormula.

Module NatVF := StructuralVersionFormula Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and with a given root that is not the core root. *)
Module Examples.
  Module S := NatVF.
  Module VF := S.VF.
  Module C := VF.Source.
  Module L := VF.Reduction.Lifting.

  (* Resolution conditions as booleans, by membership alone, as in
     StructuralExamples.v. *)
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

  Definition sameInst (I J : VF.Inst) : bool :=
    VF.PackageSet.equal (VF.inst_real I) (VF.inst_real J) &&
    VF.DependencyRel.equal (VF.inst_deps I) (VF.inst_deps J) &&
    (let '(n, v) := VF.inst_root I in let '(m, u) := VF.inst_root J in
     Nat.eqb n m && Nat.eqb v u).

  Definition mkVF Rl Dl r : VF.Inst :=
    VF.MkInst (VF.PackageSet.ofList Rl) (VF.DependencyRel.ofList Dl) r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition vs (l : list nat) := C.VSet.ofList l.
  Definition veq (v : nat) := VF.FCmp OpEq v.

  (* (a) The reduction of a small instance: (1,10) needs 2 at any version
     but 21, of 20, 21 and 22.  The core edge is 2 at {20, 22}; the lift
     is the normal form, 2 at =20 or =22.  Both sides choose (2,20) or
     (2,22), never (2,21). *)
  Definition vfI := mkVF [(1, 10); (2, 20); (2, 21); (2, 22)]
    [((1, 10), (2, VF.FCmp OpNe 21))] (1, 10).
  Definition vfA := VF.Reduction.reduce vfI.
  Example vfA_core_edge : C.DependencyRel.equal (C.inst_deps vfA)
    (C.DependencyRel.ofList [((1, 10), (2, vs [20; 22]))]) = true.
  Proof. reflexivity. Qed.
  Example vfA_lift : sameInst (S.lift (1, 10) vfA) (L.normalForm vfI) = true.
  Proof. reflexivity. Qed.
  Example vfA_lift_edge : sameInst (S.lift (1, 10) vfA)
    (mkVF [(1, 10); (2, 20); (2, 21); (2, 22)]
       [((1, 10), (2, VF.FDisj (veq 20) (veq 22)))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfA_source : vfOK vfI [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfA_source_22 : vfOK vfI [(1, 10); (2, 22)] = true.
  Proof. reflexivity. Qed.
  Example vfA_source_excl : vfOK vfI [(1, 10); (2, 21)] = false.
  Proof. reflexivity. Qed.
  Example vfA_source_root : vfOK vfI [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfA_core : coreOK vfA [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfA_core_22 : coreOK vfA [(1, 10); (2, 22)] = true.
  Proof. reflexivity. Qed.
  Example vfA_core_excl : coreOK vfA [(1, 10); (2, 21)] = false.
  Proof. reflexivity. Qed.
  Example vfA_lift_excl : vfOK (S.lift (1, 10) vfA) [(1, 10); (2, 21)] = false.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name, as every core instance: (1,10) needs 2 at 20.
     The lift is (1,10) needs 2 at =20; both sides have {(1,10), (2,20)}
     and not {(1,10)}. *)
  Definition vfB := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20]))] (1, 10).
  Example vfB_lift : sameInst (S.lift (1, 10) vfB)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfB_core : coreOK vfB [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_core_root : coreOK vfB [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfB_source : vfOK (S.lift (1, 10) vfB) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfB_source_root : vfOK (S.lift (1, 10) vfB) [(1, 10)] = false.
  Proof. reflexivity. Qed.

  (* (c) A version set the reduction never makes, as it names 21, which is
     not real.  The lift reads it at the real versions: =20.  Both sides
     have {(1,10), (2,20)}. *)
  Definition vfC := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20; 21]))] (1, 10).
  Example vfC_lift : sameInst (S.lift (1, 10) vfC)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfC_core : coreOK vfC [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfC_source : vfOK (S.lift (1, 10) vfC) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.

  (* (c') Only the unreal version: the lift's edge is FBot, and neither
     side has a resolution. *)
  Definition vfC' := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [21]))] (1, 10).
  Example vfC'_lift : sameInst (S.lift (1, 10) vfC')
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, VF.FBot))] (1, 10)) = true.
  Proof. reflexivity. Qed.
  Example vfC'_core : coreOK vfC' [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_core_2 : coreOK vfC' [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source : vfOK (S.lift (1, 10) vfC') [(1, 10)] = false.
  Proof. reflexivity. Qed.
  Example vfC'_source_2 :
    vfOK (S.lift (1, 10) vfC') [(1, 10); (2, 20)] = false.
  Proof. reflexivity. Qed.

  (* (r) The given root (2,20) is not the core root (1,10), but every core
     resolution contains it, so the instance is liftable.  lift_0 roots at (2,20) and accepts {(2,20)}, which lacks the core root.
     This lift adds (2,20) needs 1 at =10, and has the core's one
     resolution. *)
  Definition vfR := vfB.
  Example vfR_lift : sameInst (S.lift (2, 20) vfR)
    (mkVF [(1, 10); (2, 20)]
       [((1, 10), (2, veq 20)); ((2, 20), (1, veq 10))] (2, 20)) = true.
  Proof. reflexivity. Qed.
  Example vfR_core_2 : coreOK vfR [(2, 20)] = false.
  Proof. reflexivity. Qed.
  Example vfR_lift_main : vfOK (L.lift (2, 20) vfR) [(2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfR_source : vfOK (S.lift (2, 20) vfR) [(1, 10); (2, 20)] = true.
  Proof. reflexivity. Qed.
  Example vfR_source_2 : vfOK (S.lift (2, 20) vfR) [(2, 20)] = false.
  Proof. reflexivity. Qed.
End Examples.
