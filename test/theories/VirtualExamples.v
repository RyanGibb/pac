From Stdlib Require Import List Bool OrdersEx.
From PackageCalculus Require Import Virtual.
Import ListNotations.

(* Instances whose dependencies on one name are met by different
   provides, or by a provide and a real version: none is functional in
   name.  Names: A = 0, N = 1 (provided), M = 2 and K = 3 (providers). *)
Module VExamples.
  Module VN := Virtual Nat_as_OT Nat_as_OT.
  Import VN VN.Reduction.

  Definition vs (l : list nat) : VSet.t := VSet.ofList l.
  Definition mkV Rl Dl Pl r : Inst :=
    MkInst (PackageSet.ofList Rl) (Source.DependencyRel.ofList Dl)
      (ProvidesRel.ofList Pl) r.

  Definition virtualOK (I : Inst) (Sl : list Package.t) : bool :=
    let S := PackageSet.ofList Sl in
    forallb (fun p => PackageSet.mem p (inst_real I)) Sl &&
    PackageSet.mem (inst_root I) S &&
    Source.DependencyRel.for_all (fun '((p, (n, vs))) =>
        negb (PackageSet.mem p S) ||
        VSet.exists_ (fun v => PackageSet.mem (n, v) S) vs ||
        ProvidesRel.exists_ (fun '((q, (n', v))) =>
            PackageSet.mem q S && Nat.eqb n' n && memTopb v vs)
          (inst_prov I))
      (inst_deps I) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  Definition nameEq (n m : ReducedN.t) : bool :=
    match ReducedN.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : ReducedV.t) : bool :=
    match ReducedV.compare v w with Eq => true | _ => false end.

  Definition coreOK (I' : Reduced.Inst) (S' : Reduced.PackageSet.t) : bool :=
    let Sl := Reduced.PackageSet.elements S' in
    Reduced.PackageSet.subset S' (Reduced.inst_real I') &&
    Reduced.PackageSet.mem (Reduced.inst_root I') S' &&
    Reduced.DependencyRel.for_all (fun '((p, (n, ws))) =>
        negb (Reduced.PackageSet.mem p S') ||
        Reduced.VSet.exists_ (fun w => Reduced.PackageSet.mem (n, w) S') ws)
      (Reduced.inst_deps I') &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  Definition o (n v : nat) : Reduced.Package.t :=
    (ReducedN.Orig n, ReducedV.Orig v).
  Definition sel (n : nat) (l : list nat) (m w v : nat) : Reduced.Package.t :=
    (ReducedN.Selector n (vs l), ReducedV.Provider m w (VTVal v)).
  Definition sameS (S' : Reduced.PackageSet.t) l : bool :=
    Reduced.PackageSet.equal S' (Reduced.PackageSet.ofList l).

  (* I1: M provides N at 2 and at 3, and A depends on N at {2} and at {3}.
     Each dependency has its own selector, which M's provide meets. *)
  Definition I1 := mkV [(0, 1); (2, 1)]
    [((0, 1), (1, vs [2])); ((0, 1), (1, vs [3]))]
    [((2, 1), (1, VTVal 2)); ((2, 1), (1, VTVal 3))] (0, 1).
  Definition S1 := [(0, 1); (2, 1)].

  Example i1_virtual : virtualOK I1 S1 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i1_encode : sameS (coreResolution I1 (PackageSet.ofList S1))
    [o 0 1; o 2 1; sel 1 [2] 2 1 2; sel 1 [3] 2 1 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i1_core :
    coreOK (reduce I1) (coreResolution I1 (PackageSet.ofList S1)) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* I2: as I1, but A's second dependency is on N at {1, 3} and (N,1) is
     real.  Merged, A's one dependency on N is at {2} ∩ {1, 3} = ∅; unmerged,
     the resolution with M and (N,1) has a core counterpart. *)
  Definition I2 := mkV [(0, 1); (2, 1); (1, 1)]
    [((0, 1), (1, vs [2])); ((0, 1), (1, vs [1; 3]))]
    [((2, 1), (1, VTVal 2)); ((2, 1), (1, VTVal 3))] (0, 1).
  Definition S2 := [(0, 1); (2, 1); (1, 1)].

  Example i2_virtual : virtualOK I2 S2 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i2_core :
    coreOK (reduce I2) (coreResolution I2 (PackageSet.ofList S2)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i2_retract : PackageSet.equal
    (virtualResolution (coreResolution I2 (PackageSet.ofList S2)))
    (PackageSet.ofList S2) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* I3: M provides N at 2, K provides N at 3, and A depends on N at {2}
     and at {3}: the two dependencies are met by different providers. *)
  Definition I3 := mkV [(0, 1); (2, 1); (3, 1)]
    [((0, 1), (1, vs [2])); ((0, 1), (1, vs [3]))]
    [((2, 1), (1, VTVal 2)); ((3, 1), (1, VTVal 3))] (0, 1).
  Definition S3 := [(0, 1); (2, 1); (3, 1)].

  Example i3_virtual : virtualOK I3 S3 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i3_encode : sameS (coreResolution I3 (PackageSet.ofList S3))
    [o 0 1; o 2 1; o 3 1; sel 1 [2] 2 1 2; sel 1 [3] 3 1 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i3_core :
    coreOK (reduce I3) (coreResolution I3 (PackageSet.ofList S3)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example i3_without_k : virtualOK I3 [(0, 1); (2, 1)] = false.
  Proof. vm_compute; reflexivity. Qed.
End VExamples.
