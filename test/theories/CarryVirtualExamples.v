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

  Definition wOK (J : Wide.Inst) (Sl : list C.Package.t) : bool :=
    let SS := Wide.PackageSet.ofList Sl in
    forallb (fun p => Wide.PackageSet.mem p (Wide.inst_real J)) Sl &&
    Wide.PackageSet.mem (Wide.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wide.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && Wide.VSet.mem (snd q) vs) Sl ||
        existsb (fun q =>
            Wide.ProvidesRel.exists_ (fun '((q', (n', v))) =>
                pkgEq q' q && nameEq n' n && Wide.memTopb v vs)
              (Wide.inst_prov J)) Sl)
      (Wide.Source.DependencyRel.elements (Wide.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  (* A W resolution's encoding is a core resolution, and a core
     resolution's decoding is a W resolution. *)
  Definition encOK (J : Wide.Inst) (I' : C.Inst) (Sl : list C.Package.t) :
      bool :=
    coreOK I' (C.PackageSet.elements (encodeW J (Wide.PackageSet.ofList Sl))).
  Definition decOK (J : Wide.Inst) (Sl : list C.Package.t) : bool :=
    wOK J (Wide.PackageSet.elements (decodeW J (C.PackageSet.ofList Sl))).

  (* (a) fig.virtual: each side has a resolution by providers alone, (2,1)
     for 4 and (6,1) for 5, and one by (3,1) for 4 and (5,1) itself, and
     they correspond through encodeW and decodeW; neither has one without
     name 4. *)
  Definition aProv :=
    [o 1 1; o 2 1; o 6 1; sel 4 [1] (pv 2 1 1); sel 5 [1] (pv 6 1 1)].
  Definition aDir :=
    [o 1 1; o 3 1; o 5 1; sel 4 [1] (pv 3 1 1); sel 5 [1] (ov 1)].
  Definition aProvW := [o 1 1; o 2 1; o 6 1].
  Definition aDirW := [o 1 1; o 3 1; o 5 1].

  Example a_rec : Lift.recN aCore 4 && Lift.recN aCore 5 = true.
  Proof. reflexivity. Qed.
  Example a_w_prov : wOK aJ aProvW = true.
  Proof. reflexivity. Qed.
  Example a_w_dir : wOK aJ aDirW = true.
  Proof. reflexivity. Qed.
  Example a_w_excl : wOK aJ [o 1 1; o 5 1] = false.
  Proof. reflexivity. Qed.
  Example a_core_prov : coreOK aCore aProv = true.
  Proof. reflexivity. Qed.
  Example a_core_dir : coreOK aCore aDir = true.
  Proof. reflexivity. Qed.
  Example a_core_excl :
    coreOK aCore [o 1 1; o 5 1; sel 5 [1] (ov 1)] = false.
  Proof. reflexivity. Qed.
  Example a_enc_prov : encOK aJ aCore aProvW = true.
  Proof. reflexivity. Qed.
  Example a_enc_dir : encOK aJ aCore aDirW = true.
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
  Example b_w : wOK bJ [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example b_w_excl : wOK bJ [o 1 10] = false.
  Proof. reflexivity. Qed.

  (* (c) A selector the reduction never makes: its versions offer no
     provider, and none of its packages is real.  Not recognised, so
     carried as it is: neither side has a resolution. *)
  Definition cCore := mkCore [o 1 10; o 5 1]
    [(o 1 10, (ReducedN.Selector 5 (vs [1]), cvs [ov 1]))] (o 1 10).
  Definition cJ := Lift.lift tt cCore.

  Example c_rec : Lift.recN cCore 5 = false.
  Proof. reflexivity. Qed.
  Example c_lift : sameW cJ (Lift.liftX (fun _ => false) cCore) = true.
  Proof. reflexivity. Qed.
  Example c_core : coreOK cCore [o 1 10; o 5 1] = false.
  Proof. reflexivity. Qed.
  Example c_w : wOK cJ [o 1 10; o 5 1] = false.
  Proof. reflexivity. Qed.

  (* (d) The selector of the root's dependency on 5 at 1 has only (5,1)
     itself, which no provide stands behind.  Not recognised, so carried:
     both sides have {(1,10), the selector, (5,1)}. *)
  Definition dCore := mkCore [o 1 10; o 5 1; sel 5 [1] (ov 1)]
    [(o 1 10, (ReducedN.Selector 5 (vs [1]), cvs [ov 1]));
     (sel 5 [1] (ov 1), (ReducedN.Orig 5, cvs [ov 1]))] (o 1 10).
  Definition dJ := Lift.lift tt dCore.
  Definition dRes := [o 1 10; o 5 1; sel 5 [1] (ov 1)].

  Example d_rec : Lift.recN dCore 5 = false.
  Proof. reflexivity. Qed.
  Example d_core : coreOK dCore dRes = true.
  Proof. reflexivity. Qed.
  Example d_w : wOK dJ dRes = true.
  Proof. reflexivity. Qed.
  Example d_w_excl : wOK dJ [o 1 10; o 5 1] = false.
  Proof. reflexivity. Qed.
  Example d_enc : encOK dJ dCore dRes = true.
  Proof. reflexivity. Qed.
  Example d_dec : decOK dJ dRes = true.
  Proof. reflexivity. Qed.

  (* (e) Not functional in name: each side has one resolution, by (2,0)
     at both of the root's dependencies on 1, and they correspond. *)
  Definition eCore := reduce Ie.
  Definition eRes :=
    [o 0 0; o 2 0; sel 1 [1] (pv 2 0 1); sel 1 [2] (pv 2 0 2)].

  Example e_rec : Lift.recN eCore 1 = true.
  Proof. reflexivity. Qed.
  Example e_core : coreOK eCore eRes = true.
  Proof. reflexivity. Qed.
  Example e_core_excl :
    coreOK eCore [o 0 0; o 2 0; sel 1 [1] (pv 2 0 1)] = false.
  Proof. reflexivity. Qed.
  Example e_w : wOK eJ [o 0 0; o 2 0] = true.
  Proof. reflexivity. Qed.
  Example e_enc : encOK eJ eCore [o 0 0; o 2 0] = true.
  Proof. reflexivity. Qed.
  Example e_dec : decOK eJ eRes = true.
  Proof. reflexivity. Qed.

  (* (f) A selector version its dependency does not allow: the selector of
     5 at {1} has (2,20)'s provide of 5 at 2.  Not recognised, since the
     lifted dependency on 5 at 1 would not be met by it. *)
  Definition fCore := mkCore [o 1 10; o 2 20; sel 5 [1] (pv 2 20 2)]
    [(o 1 10, (ReducedN.Selector 5 (vs [1]), cvs [pv 2 20 2]));
     (sel 5 [1] (pv 2 20 2), (ReducedN.Orig 2, cvs [ov 20]))] (o 1 10).
  Definition fRes := [o 1 10; o 2 20; sel 5 [1] (pv 2 20 2)].

  Example f_rec : Lift.recN fCore 5 = false.
  Proof. reflexivity. Qed.
  Example f_core : coreOK fCore fRes = true.
  Proof. reflexivity. Qed.
  Example f_w : wOK (Lift.lift tt fCore) fRes = true.
  Proof. reflexivity. Qed.

  (* (g) Not a reduction output: (a) with a real package the reduction
     never makes.  Name 5 is still recognised. *)
  Definition gCore := C.MkInst
    (C.PackageSet.add (ReducedN.Orig 9, ReducedV.Provider 9 9 Vt.VTTop)
       (C.inst_real aCore))
    (C.inst_deps aCore) (C.inst_root aCore).

  Example g_rec : Lift.recN gCore 5 = true.
  Proof. reflexivity. Qed.
  Example g_w : wOK (Lift.lift tt gCore) aProvW = true.
  Proof. reflexivity. Qed.
  Example g_core : coreOK gCore aProv = true.
  Proof. reflexivity. Qed.

  (* (h) Each side has one resolution, and they correspond. *)
  Definition hRes :=
    [o 1 10; o 2 20; o 3 4; sel 5 [1] (pv 2 20 1); sel 3 [4] (ov 4)].
  Definition hResW := [o 1 10; o 2 20; o 3 4; sel 3 [4] (ov 4)].

  Example h_rec_5 : Lift.recN hCore 5 = true.
  Proof. reflexivity. Qed.
  Example h_rec_3 : Lift.recN hCore 3 = false.
  Proof. reflexivity. Qed.
  Example h_core : coreOK hCore hRes = true.
  Proof. reflexivity. Qed.
  Example h_core_excl :
    coreOK hCore [o 1 10; o 2 20; sel 5 [1] (pv 2 20 1)] = false.
  Proof. reflexivity. Qed.
  Example h_w : wOK hJ hResW = true.
  Proof. reflexivity. Qed.
  Example h_w_excl : wOK hJ [o 1 10; o 2 20] = false.
  Proof. reflexivity. Qed.
  Example h_enc : encOK hJ hCore hResW = true.
  Proof. reflexivity. Qed.
  Example h_dec : decOK hJ hRes = true.
  Proof. reflexivity. Qed.
End VExamples.
