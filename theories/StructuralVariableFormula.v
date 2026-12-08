From Stdlib Require Import Orders OrdersEx List.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula
  VariableFormula.
From PackageCalculus Require Signatures StructuralLift.
Import ListNotations.

Module BoolFinite <: FiniteUsualOrderedType.
  Include UOTFromCompare BoolComp.
  Definition enum : list t := (false :: true :: nil).
  Lemma enum_complete : forall x : t, List.In x enum.
  Proof. intros [|]; simpl; auto. Qed.
End BoolFinite.

Module NatVF := VariableFormula Nat_as_OT Nat_as_OT BoolFinite Nat_as_OT.

Module Examples.
  Import NatVF.Reduction.
  Module C := NatVF.Reduction.Reduced.
  Module FC := NatVF.FormulaCalculus.

  Definition dom (_ : bool) : NatVF.YSet.t := NatVF.YSet.ofList [1; 2].
  Definition p0 : NatVF.Package.t := (0, 0).

  (* (0,0) needs x <= 2, where x ranges over {1, 2}. *)
  Definition I0 : NatVF.AsReduction.Inst :=
    (NatVF.MkInst (NatVF.PackageSet.singleton p0)
       (NatVF.DependencyRel.singleton (p0, NatVF.FVarCmp false OpLe 2))
       dom p0, 0).

  Definition S0 : NatVF.AsReduction.Resolution :=
    (NatVF.PackageSet.singleton p0, fun _ => 1).

  Definition N0 := NatVF.AsLift.normalForm I0.

  (* The normal form reads x <= 2 as x = 1 or x = 2. *)
  Example N0_deps :
    NatVF.DependencyRel.equal (NatVF.inst_deps (fst N0))
      (NatVF.DependencyRel.singleton
         (p0, NatVF.FDisj (NatVF.FVarCmp false OpEq 1)
                (NatVF.FVarCmp false OpEq 2))) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* So its encoding picks a disjunct that reduce I0 does not have. *)
  Definition w : C.Package.t :=
    (Name.Disjunct
       [FC.FAtom (inr false) (cmpVersionSet dom false OpEq 1);
        FC.FAtom (inr false) (cmpVersionSet dom false OpEq 2)],
     Version.Idx 0).

  Example enc_N0_w :
    C.PackageSet.mem w (NatVF.AsReduction.encode N0 S0) = true.
  Proof. vm_compute; reflexivity. Qed.

  Example reduce_I0_no_w :
    C.PackageSet.mem w (C.inst_real (NatVF.AsReduction.reduce I0)) = false.
  Proof. vm_compute; reflexivity. Qed.

  Example enc_I0_in_reduce :
    C.PackageSet.subset (NatVF.AsReduction.encode I0 S0)
      (C.inst_real (NatVF.AsReduction.reduce I0)) = true.
  Proof. vm_compute; reflexivity. Qed.

  Example enc_N0_not_in_reduce :
    C.PackageSet.subset (NatVF.AsReduction.encode N0 S0)
      (C.inst_real (NatVF.AsReduction.reduce I0)) = false.
  Proof. vm_compute; reflexivity. Qed.
End Examples.
