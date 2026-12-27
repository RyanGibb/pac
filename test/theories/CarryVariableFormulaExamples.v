From Stdlib Require Import List Bool.
From PackageCalculus Require Import Core VersionFormula PackageFormula
  VariableFormula CarryVariableFormula.
Import ListNotations.

(* The lift on the reduction's output and on core instances it never
   produces, the resolutions on both sides, and the codec between them. *)
Module VFExamples.
  Import NatCarry VF VF.Reduction Codec Lift Examples.
  Local Open Scope bool_scope.

  Definition nameEq (a b : ReducedN.t) : bool := nameEqb a b.

  Definition coreOK (I' : Reduced.Inst) (S : Reduced.PackageSet.t) : bool :=
    Reduced.PackageSet.subset S (Reduced.inst_real I') &&
    Reduced.PackageSet.mem (Reduced.inst_root I') S &&
    Reduced.DependencyRel.for_all (fun e =>
        negb (Reduced.PackageSet.mem (fst e) S) ||
        Reduced.VSet.exists_
          (fun w => Reduced.PackageSet.mem (fst (snd e), w) S)
          (snd (snd e))) (Reduced.inst_deps I') &&
    Reduced.PackageSet.for_all (fun a => Reduced.PackageSet.for_all (fun b =>
        negb (nameEq (fst a) (fst b)) || pkgEqb a b) S) S.

  Definition wOK (J : W.Inst) (S : W.Resolution) : bool :=
    let '(S0, sigma) := S in
    Wide.PackageSet.subset S0 (Wide.inst_real J) &&
    Wide.PackageSet.mem (Wide.inst_root J) S0 &&
    Wide.DependencyRel.for_all (fun e =>
        negb (Wide.PackageSet.mem (fst e) S0) ||
        Wide.satisfiesb S0 sigma (snd e)) (Wide.inst_deps J) &&
    Wide.PackageSet.for_all (fun a => Wide.PackageSet.for_all (fun b =>
        negb (nameEq (fst a) (fst b)) || pkgEqb a b) S0) S0 &&
    List.forallb (fun x => Wide.YSet.mem (sigma x) (Wide.inst_dom J x))
      BoolFinite.enum.

  (* (a) fig.variable-formula: W has {(1,1), (2,1)} with os = linux, and {(1,1)}
     with os = macos; (1,1) alone with os = linux is excluded.  Each
     encodes to a core resolution or not likewise, and decodes back. *)
  Example a_w : wOK (Lift.lift c0 Ca) (embedRes Sa) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_w_macos :
    wOK (Lift.lift c0 Ca) (Wide.PackageSet.ofList [o 1 1], fun _ => 2) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_w_excl :
    wOK (Lift.lift c0 Ca) (Wide.PackageSet.ofList [o 1 1], fun _ => 1) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example a_core :
    coreOK Ca (encodeW (Lift.lift c0 Ca) (embedRes Sa)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_core_macos :
    coreOK Ca (encodeW (Lift.lift c0 Ca)
      (Wide.PackageSet.ofList [o 1 1], fun _ => 2)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_core_excl :
    coreOK Ca (encodeW (Lift.lift c0 Ca)
      (Wide.PackageSet.ofList [o 1 1], fun _ => 1)) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example a_decode :
    let x := decodeW (Lift.lift c0 Ca)
               (encodeW (Lift.lift c0 Ca) (embedRes Sa)) in
    wOK (Lift.lift c0 Ca) x &&
    Wide.PackageSet.equal (fst x) (fst (embedRes Sa)) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (b) *)
  Example b_core :
    coreOK Cb (Reduced.PackageSet.ofList [o 1 10; o 2 20]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b_core_no2 : coreOK Cb (Reduced.PackageSet.ofList [o 1 10]) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example b_w :
    wOK (Lift.lift c0 Cb)
      (decodeW (Lift.lift c0 Cb)
         (Reduced.PackageSet.ofList [o 1 10; o 2 20])) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b_w_no2 :
    wOK (Lift.lift c0 Cb)
      (Wide.PackageSet.ofList [o 1 10], fun _ => 1) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example b_encode :
    Reduced.PackageSet.equal
      (encodeW (Lift.lift c0 Cb)
         (Wide.PackageSet.ofList [o 1 10; o 2 20], fun _ => 1))
      (Reduced.PackageSet.ofList [o 1 10; o 2 20]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (c) A variable package the reduction never makes: x at 7, outside
     its value set {1, 2}.  The lift carries it as a package. *)
  Definition x7 : Reduced.Package.t :=
    (ReducedN.Orig (inr false), ReducedV.Orig (inr 7)).
  Definition Cc : Reduced.Inst :=
    Reduced.MkInst (Reduced.PackageSet.ofList [o 1 10; x7])
      (Reduced.DependencyRel.singleton
         (o 1 10, (ReducedN.Orig (inr false),
                   Reduced.VSet.singleton (ReducedV.Orig (inr 7)))))
      (o 1 10).
  Example c_carried :
    instEqb (AsReduction.reduce (Lifting.lift dom (1, 10) Cc)) Cc = false.
  Proof. vm_compute; reflexivity. Qed.
  Example c_core : coreOK Cc (Reduced.PackageSet.ofList [o 1 10; x7]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_w :
    wOK (Lift.lift c0 Cc)
      (decodeW (Lift.lift c0 Cc) (Reduced.PackageSet.ofList [o 1 10; x7]))
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_encode :
    Reduced.PackageSet.equal
      (encodeW (Lift.lift c0 Cc)
         (decodeW (Lift.lift c0 Cc) (Reduced.PackageSet.ofList [o 1 10; x7])))
      (Reduced.PackageSet.ofList [o 1 10; x7]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (d) x <= 2, and x = 1 or x = 2, over {1, 2}: one value set, but
     their reductions differ, and so do their lifts; each is recognised. *)
  Definition I1 : AsReduction.Inst :=
    MkInst (PackageSet.singleton (0, 0))
      (DependencyRel.singleton ((0, 0), FVarCmp false OpLe 2)) dom (0, 0).
  Definition C1 := AsReduction.reduce I1.
  Definition S1 : AsReduction.Resolution :=
    (PackageSet.singleton (0, 0), fun _ => 1).
  Definition I2 : AsReduction.Inst :=
    MkInst (PackageSet.singleton (0, 0))
      (DependencyRel.singleton
         ((0, 0), FDisj (FVarCmp false OpEq 1) (FVarCmp false OpEq 2)))
      dom (0, 0).
  Definition C2 := AsReduction.reduce I2.
  Example d_recognised :
    instEqb (AsReduction.reduce (Lifting.lift dom (0, 0) C2)) C2 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_lifts_differ :
    Wide.DependencyRel.equal (Wide.inst_deps (Lift.lift c0 C1))
      (Wide.inst_deps (Lift.lift c0 C2)) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example d_core :
    coreOK C2 (encodeW (Lift.lift c0 C2) (embedRes S1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_w : wOK (Lift.lift c0 C2) (embedRes S1) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (e) A variable with no value: (0,0) alone, every value set empty.
     It has no resolution, but its reduction has {(0,0)}.  Round-Trip
     does not cover it, so the lift carries it with a value filled in. *)
  Definition Ie : AsReduction.Inst :=
    MkInst (PackageSet.singleton (0, 0)) DependencyRel.empty
      (fun _ => YSet.empty) (0, 0).
  Definition Ce := AsReduction.reduce Ie.
  Definition Se := Reduced.PackageSet.ofList [o 0 0].
  Example e_core : coreOK Ce Se = true.
  Proof. vm_compute; reflexivity. Qed.
  Example e_carried :
    Wide.DependencyRel.equal
      (Wide.inst_deps (Lift.lift (carryInput Ie) Ce))
      (Wide.inst_deps (embedW (Lift.normalForm Ie))) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example e_w :
    wOK (Lift.lift (carryInput Ie) Ce)
      (decodeW (Lift.lift (carryInput Ie) Ce) Se)
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example e_normalForm :
    wOK (embedW (Lift.normalForm Ie))
      (decodeW (embedW (Lift.normalForm Ie)) Se)
    = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (f) The normal form keeps comparisons: x <= 2 over {1, 2} stays one,
     x >= 1, and x = 1 or x = 2 is read back as x = 1 or x <> 1. *)
  Example f_I1 :
    DependencyRel.equal (inst_deps (Lift.normalForm I1))
      (DependencyRel.singleton ((0, 0), FVarCmp false OpGe 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example f_I2 :
    DependencyRel.equal (inst_deps (Lift.normalForm I2))
      (DependencyRel.singleton
         ((0, 0), FDisj (FVarCmp false OpEq 1) (FVarCmp false OpNe 1)))
    = true.
  Proof. vm_compute; reflexivity. Qed.
End VFExamples.
