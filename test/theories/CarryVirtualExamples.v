From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryVirtual.
Import ListNotations.

(* The resolutions of each example on both sides, and the codec between
   them, by membership. *)
Module VExamples.
  Import NatCarry Vt.Reduction Codec Examples.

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

  Definition wOK (J : Wide.Inst) (Sl : list C.Package.t)
      (rl : list (C.Package.t * (ReducedN.t * C.Package.t))) : bool :=
    let SS := Wide.PackageSet.ofList Sl in
    forallb (fun p => Wide.PackageSet.mem p (Wide.inst_real J)) Sl &&
    Wide.PackageSet.mem (Wide.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wide.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && Wide.VSet.mem (snd q) vs) Sl ||
        existsb (fun '((q, (n', p'))) =>
            nameEq n' n && pkgEq p' p && Wide.PackageSet.mem q SS &&
            Wide.ProvidesRel.exists_ (fun '((q', (n'', v))) =>
                pkgEq q' q && nameEq n'' n && Wide.memTopb v vs)
              (Wide.inst_prov J)) rl)
      (Wide.Source.DependencyRel.elements (Wide.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl &&
    forallb (fun '((q, (_, p))) =>
        Wide.PackageSet.mem q SS && Wide.PackageSet.mem p SS) rl &&
    forallb (fun '((q, (n, p))) => forallb (fun '((q', (n', p'))) =>
        negb (nameEq n n' && pkgEq p p') || pkgEq q q') rl) rl.

  (* A W resolution's encoding is a core resolution, and a core
     resolution's decoding is a W resolution. *)
  Definition encOK (J : Wide.Inst) (I' : C.Inst) (Sl : list C.Package.t)
      (rl : list (C.Package.t * (ReducedN.t * C.Package.t))) : bool :=
    coreOK I' (C.PackageSet.elements
      (encodeW J (Wide.PackageSet.ofList Sl, Wide.ProviderRel.ofList rl))).
  Definition decOK (J : Wide.Inst) (Sl : list C.Package.t) : bool :=
    let d := decodeW J (C.PackageSet.ofList Sl) in
    wOK J (Wide.PackageSet.elements (fst d))
      (Wide.ProviderRel.elements (snd d)).

  (* (a) Each side has two resolutions, by the provider and by (5,1), and
     they correspond through encodeW and decodeW; neither has one without
     name 5. *)
  Definition aProv := [o 1 10; o 2 20; o 3 30; sel (1, 10) 5 (pv 2 20 1)].
  Definition aDir := [o 1 10; o 5 1; o 3 30; sel (1, 10) 5 (ov 1)].
  Definition aProvW := [o 1 10; o 2 20; o 3 30].
  Definition aDirW := [o 1 10; o 5 1; o 3 30].
  Definition aRho := [(o 2 20, (ReducedN.Orig 5, o 1 10))].

  Example a_rec : Lift.recN aCore 5 = true.
  Proof. reflexivity. Qed.
  Example a_w_prov : wOK aJ aProvW aRho = true.
  Proof. reflexivity. Qed.
  Example a_w_dir : wOK aJ aDirW [] = true.
  Proof. reflexivity. Qed.
  Example a_w_excl : wOK aJ [o 1 10; o 3 30] [] = false.
  Proof. reflexivity. Qed.
  Example a_core_prov : coreOK aCore aProv = true.
  Proof. reflexivity. Qed.
  Example a_core_dir : coreOK aCore aDir = true.
  Proof. reflexivity. Qed.
  Example a_core_excl :
    coreOK aCore [o 1 10; o 3 30; sel (1, 10) 5 (pv 2 20 1)] = false.
  Proof. reflexivity. Qed.
  Example a_enc_prov : encOK aJ aCore aProvW aRho = true.
  Proof. reflexivity. Qed.
  Example a_enc_dir : encOK aJ aCore aDirW [] = true.
  Proof. reflexivity. Qed.
  Example a_dec_prov : decOK aJ aProv = true.
  Proof. reflexivity. Qed.
  Example a_dec_dir : decOK aJ aDir = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  The lift is the
     embedded instance with no provide; both sides have {(1,10),
     (2,20)}. *)
  Definition bCore := mkCore [o 1 10; o 2 20]
    [(o 1 10, (ReducedN.Orig 2, cvs [ov 20]))] (o 1 10).
  Definition bJ := Lift.lift tt bCore.

  Example b_lift : sameW bJ
    (embedW (mkV [(1, 10); (2, 20)] [((1, 10), (2, vs [20]))] []
       (1, 10))) = true.
  Proof. reflexivity. Qed.
  Example b_core : coreOK bCore [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example b_w : wOK bJ [o 1 10; o 2 20] [] = true.
  Proof. reflexivity. Qed.
  Example b_w_excl : wOK bJ [o 1 10] [] = false.
  Proof. reflexivity. Qed.

  (* (c) A selector the reduction never makes: the root needs another
     package's selector, of which nothing is real.  Not recognised, so
     carried as it is: neither side has a resolution. *)
  Definition cCore := mkCore [o 1 10; o 5 1]
    [(o 1 10, (ReducedN.Selector (2, 20) 5, cvs [ov 1]))] (o 1 10).
  Definition cJ := Lift.lift tt cCore.

  Example c_rec : Lift.recN cCore 5 = false.
  Proof. reflexivity. Qed.
  Example c_lift : sameW cJ (Lift.liftX (fun _ => false) cCore) = true.
  Proof. reflexivity. Qed.
  Example c_core : coreOK cCore [o 1 10; o 5 1] = false.
  Proof. reflexivity. Qed.
  Example c_w : wOK cJ [o 1 10; o 5 1] [] = false.
  Proof. reflexivity. Qed.

  (* (d) The root's own selector at 5 admits only (5,1) itself, which no
     provide stands behind.  Not recognised, so carried: both sides have
     {(1,10), the selector, (5,1)}. *)
  Definition dCore := mkCore [o 1 10; o 5 1; sel (1, 10) 5 (ov 1)]
    [(o 1 10, (ReducedN.Selector (1, 10) 5, cvs [ov 1]));
     (sel (1, 10) 5 (ov 1), (ReducedN.Orig 5, cvs [ov 1]))] (o 1 10).
  Definition dJ := Lift.lift tt dCore.
  Definition dRes := [o 1 10; o 5 1; sel (1, 10) 5 (ov 1)].

  Example d_rec : Lift.recN dCore 5 = false.
  Proof. reflexivity. Qed.
  Example d_core : coreOK dCore dRes = true.
  Proof. reflexivity. Qed.
  Example d_w : wOK dJ dRes [] = true.
  Proof. reflexivity. Qed.
  Example d_w_excl : wOK dJ [o 1 10; o 5 1] [] = false.
  Proof. reflexivity. Qed.
  Example d_enc : encOK dJ dCore dRes [] = true.
  Proof. reflexivity. Qed.
  Example d_dec : decOK dJ dRes = true.
  Proof. reflexivity. Qed.

  (* (e) Unmerged, name 1 is recognised and the lift is the embedded normal
     form, which has a resolution where the core has none: the lift is
     correct only on cores functional in name.  Merged first, the lift has
     none either. *)
  Example e_rec : Lift.recN eCore 1 = true.
  Proof. reflexivity. Qed.
  Example e_lift_nf : sameW (Lift.lift tt eCore)
    (embedW (Lifting.normalForm BadSource.Ibad)) = true.
  Proof. reflexivity. Qed.
  Example e_lift_all : sameW eJ (Lift.liftX (fun _ => false)
                                   (C.AsCalculus.merge eCore)) = true.
  Proof. reflexivity. Qed.
  Example e_w : wOK eJ [o 0 0; o 2 0] [(o 2 0, (ReducedN.Orig 1, o 0 0))] =
    false.
  Proof. reflexivity. Qed.
  Example e_nf_w :
    wOK (embedW (Lifting.normalForm BadSource.Ibad)) [o 0 0; o 2 0]
      [(o 2 0, (ReducedN.Orig 1, o 0 0))] = true.
  Proof. reflexivity. Qed.
  Example e_core_1 :
    coreOK eCore [o 0 0; o 2 0; sel (0, 0) 1 (pv 2 0 1)] = false.
  Proof. reflexivity. Qed.
  Example e_core_2 :
    coreOK eCore [o 0 0; o 2 0; sel (0, 0) 1 (pv 2 0 2)] = false.
  Proof. reflexivity. Qed.

  (* (g) Not a reduction output: (a) with a real package the reduction
     never makes.  Name 5 is still recognised. *)
  Definition gCore := C.MkInst
    (C.PackageSet.add (ReducedN.Orig 9, ReducedV.Provider 9 9 Vt.VTTop)
       (C.inst_real aCore))
    (C.inst_deps aCore) (C.inst_root aCore).

  Example g_rec : Lift.recN gCore 5 = true.
  Proof. reflexivity. Qed.
  Example g_w : wOK (Lift.lift tt gCore) aProvW aRho = true.
  Proof. reflexivity. Qed.
  Example g_core : coreOK gCore aProv = true.
  Proof. reflexivity. Qed.

  (* (h) Each side has one resolution, and they correspond. *)
  Definition hRes :=
    [o 1 10; o 2 20; o 3 4; sel (1, 10) 5 (pv 2 20 1); sel (7, 7) 3 (ov 4)].
  Definition hResW := [o 1 10; o 2 20; o 3 4; sel (7, 7) 3 (ov 4)].
  Definition hRho := [(o 2 20, (ReducedN.Orig 5, o 1 10))].

  Example h_rec_5 : Lift.recN hCore 5 = true.
  Proof. reflexivity. Qed.
  Example h_rec_3 : Lift.recN hCore 3 = false.
  Proof. reflexivity. Qed.
  Example h_core : coreOK hCore hRes = true.
  Proof. reflexivity. Qed.
  Example h_core_excl :
    coreOK hCore [o 1 10; o 2 20; sel (1, 10) 5 (pv 2 20 1)] = false.
  Proof. reflexivity. Qed.
  Example h_w : wOK hJ hResW hRho = true.
  Proof. reflexivity. Qed.
  Example h_w_excl : wOK hJ [o 1 10; o 2 20] hRho = false.
  Proof. reflexivity. Qed.
  Example h_enc : encOK hJ hCore hResW hRho = true.
  Proof. reflexivity. Qed.
  Example h_dec : decOK hJ hRes = true.
  Proof. reflexivity. Qed.
End VExamples.

(* encodeW_embedW needs the chosen packages to be real in I: with (5,1)
   chosen but not real, the normal form's choice for (1,10)'s selector at
   5 differs from the reduction's at I. *)
Module EncodeNeedsReal.
  Import NatCarry Vt.Reduction Codec.

  Definition I0 : Vt.Inst :=
    Vt.MkInst (Vt.PackageSet.ofList [(1, 10)])
      (Vt.Source.DependencyRel.ofList [((1, 10), (5, Vt.VSet.ofList [1; 2]))])
      (Vt.ProvidesRel.ofList [((2, 20), (5, Vt.VTVal 2))]) (1, 10).
  Definition S0 := Vt.PackageSet.ofList [(1, 10); (5, 1)].
  Definition sel1 : C.Package.t :=
    (ReducedN.Selector (1, 10) 5, ReducedV.Orig 1).

  Example at_I :
    C.PackageSet.mem sel1 (coreResolution I0 S0 Vt.ProviderRel.empty) =
    true.
  Proof. vm_compute; reflexivity. Qed.

  Example at_normal_form :
    C.PackageSet.mem sel1
      (encodeW' (embedW (Lifting.normalForm I0)) (embedSW S0)
         (embedRhoW Vt.ProviderRel.empty)) = false.
  Proof. vm_compute; reflexivity. Qed.
End EncodeNeedsReal.
