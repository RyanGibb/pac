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

  Ltac memsimpl :=
    cbn [MemTop] in *;
    repeat first
      [ rewrite PackageSet.mem_ofList in *
      | rewrite Source.DependencyRel.mem_ofList in *
      | rewrite ProvidesRel.mem_ofList in *
      | rewrite VSet.mem_ofList in * ];
    cbn [List.In] in *.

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

  Lemma i1_virtual : IsResolution I1 (PackageSet.ofList S1).
  Proof.
    unfold I1, S1, mkV; constructor;
      cbn [inst_real inst_deps inst_prov inst_root].
    - intros x Hx; exact Hx.
    - memsimpl; auto.
    - intros p Hp n vs0 HD; memsimpl.
      destruct HD as [E | [E | []]]; inversion E; subst;
        right; exists 2, 1; (split; [memsimpl; auto |]);
        [exists (VTVal 2) | exists (VTVal 3)]; unfold vs; memsimpl; auto.
    - intros n v v' H H'; memsimpl; intuition congruence.
  Qed.
  Example i1_encode : sameS (coreResolution I1 (PackageSet.ofList S1))
    [o 0 1; o 2 1; sel 1 [2] 2 1 2; sel 1 [3] 2 1 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Lemma i1_core :
    Reduced.IsResolution (reduce I1) (coreResolution I1 (PackageSet.ofList S1)).
  Proof. exact (virtual_completeness _ _ i1_virtual). Qed.

  (* I2: as I1, but A's second dependency is on N at {1, 3} and (N,1) is
     real.  Merged, A's one dependency on N is at {2} ∩ {1, 3} = ∅; unmerged,
     the resolution with M and (N,1) has a core counterpart. *)
  Definition I2 := mkV [(0, 1); (2, 1); (1, 1)]
    [((0, 1), (1, vs [2])); ((0, 1), (1, vs [1; 3]))]
    [((2, 1), (1, VTVal 2)); ((2, 1), (1, VTVal 3))] (0, 1).
  Definition S2 := [(0, 1); (2, 1); (1, 1)].

  Lemma i2_virtual : IsResolution I2 (PackageSet.ofList S2).
  Proof.
    unfold I2, S2, mkV; constructor;
      cbn [inst_real inst_deps inst_prov inst_root].
    - intros x Hx; exact Hx.
    - memsimpl; auto.
    - intros p Hp n vs0 HD; memsimpl.
      destruct HD as [E | [E | []]]; inversion E; subst.
      + right; exists 2, 1; split; [memsimpl; auto |].
        exists (VTVal 2); unfold vs; memsimpl; auto.
      + left; exists 1; unfold vs; memsimpl; auto.
    - intros n v v' H H'; memsimpl; intuition congruence.
  Qed.
  Lemma i2_core :
    Reduced.IsResolution (reduce I2) (coreResolution I2 (PackageSet.ofList S2)).
  Proof. exact (virtual_completeness _ _ i2_virtual). Qed.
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

  Lemma i3_virtual : IsResolution I3 (PackageSet.ofList S3).
  Proof.
    unfold I3, S3, mkV; constructor;
      cbn [inst_real inst_deps inst_prov inst_root].
    - intros x Hx; exact Hx.
    - memsimpl; auto.
    - intros p Hp n vs0 HD; memsimpl.
      destruct HD as [E | [E | []]]; inversion E; subst; right;
        [exists 2, 1; split; [memsimpl; auto |]; exists (VTVal 2)
        | exists 3, 1; split; [memsimpl; auto |]; exists (VTVal 3)];
        unfold vs; memsimpl; auto.
    - intros n v v' H H'; memsimpl; intuition congruence.
  Qed.
  Example i3_encode : sameS (coreResolution I3 (PackageSet.ofList S3))
    [o 0 1; o 2 1; o 3 1; sel 1 [2] 2 1 2; sel 1 [3] 3 1 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Lemma i3_core :
    Reduced.IsResolution (reduce I3) (coreResolution I3 (PackageSet.ofList S3)).
  Proof. exact (virtual_completeness _ _ i3_virtual). Qed.
  Lemma i3_without_k : ~ IsResolution I3 (PackageSet.ofList [(0, 1); (2, 1)]).
  Proof.
    intros [_ Hr Hclo _]; unfold I3, mkV in *;
      cbn [inst_real inst_deps inst_prov inst_root] in *.
    assert (HD : Source.DependencyRel.In ((0, 1), (1, vs [3]))
                   (Source.DependencyRel.ofList
                      [((0, 1), (1, vs [2])); ((0, 1), (1, vs [3]))]))
      by (memsimpl; auto).
    destruct (Hclo _ Hr _ _ HD)
      as [(v & Hv & HvS) | (m & w & Hmw & v & Hm & HP)];
      unfold vs in *; memsimpl; [intuition congruence |].
    destruct HP as [E | [E | []]]; inversion E; subst; memsimpl;
      intuition congruence.
  Qed.
End VExamples.
