From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryPlacement.
Import ListNotations.

(* The lift on the reduction's output and on core instances it never
   produces, by membership booleans.  decodeW is not checked here:
   Wide.reachable tests W's package equality, whose eq_dec does not
   reduce. *)
Module PlcExamples.
  Import NatCarry P.Reduction Codec Examples.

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

  Fixpoint locEq (l l' : list ReducedN.t) : bool :=
    match l, l' with
    | [], [] => true
    | a :: t, b :: t' => nameEq a b && locEq t t'
    | _, _ => false
    end.
  Fixpoint suffixb (l' l : list ReducedN.t) : bool :=
    locEq l' l || match l with [] => false | _ :: t => suffixb l' t end.

  Definition meetsb (L : Wide.LayoutRel.t) (l la : list ReducedN.t)
      (n : ReducedN.t) (vs : Wide.VSet.t) (optional : bool) : bool :=
    match Wide.walk L l n with
    | Some (l', u) => suffixb l' la && Wide.VSet.mem u vs
    | None => optional
    end.

  Definition holdsb (J : Wide.Inst) (L : Wide.LayoutRel.t) (l : list ReducedN.t)
      (p : C.Package.t) : bool :=
    forallb (fun '(peer, optional) =>
      forallb (fun '((q, (n, vs))) =>
          negb (pkgEq q p) || meetsb L l (Wide.land peer l) n vs optional)
        (Wide.Source.DependencyRel.elements (Wide.rel J peer optional)))
      [(false, false); (true, false); (false, true); (true, true)].

  (* A layout of the lift, as a W resolution with its depth. *)
  Definition wOK (J : W.Inst)
      (Ll : list (list ReducedN.t * C.Package.t)) : bool :=
    let L := Wide.LayoutRel.ofList Ll in
    forallb (fun '((l, p)) =>
        Wide.PackageSet.mem p (Wide.inst_real (fst J)) &&
        Nat.ltb (length l) (snd J)) Ll &&
    forallb (fun '((l, p)) => forallb (fun '((l', p')) =>
        negb (locEq l l' && nameEq (fst p) (fst p')) ||
        verEq (snd p) (snd p')) Ll) Ll &&
    forallb (fun '((l, _)) => match l with [] => true | b :: l0 =>
        existsb (fun '((l1, p1)) => locEq l1 l0 && nameEq (fst p1) b) Ll
        end) Ll &&
    holdsb (fst J) L [] (Wide.inst_root (fst J)) &&
    forallb (fun '((l, p)) => holdsb (fst J) L (fst p :: l) p) Ll.

  Definition lay (Ll : list (list nat * (nat * nat))) := P.LayoutRel.ofList Ll.
  Definition enc (I : P.Inst) (d : nat) Ll :=
    C.PackageSet.elements (coreResolution I d (lay Ll)).
  Definition wlay (Ll : list (list nat * (nat * nat))) :=
    Wide.LayoutRel.elements (embedLayout (lay Ll)).
  (* A core resolution carried as it stands, with root r: its packages
     not under r's name at the top. *)
  Definition topAt (r : C.Package.t) (Sl : list C.Package.t) :=
    map (fun q => (@nil ReducedN.t, q))
      (filter (fun q => negb (nameEq (fst q) (fst r))) Sl).
  Definition top := topAt root0.
  Definition encW (J : W.Inst) Ll :=
    C.PackageSet.elements (encodeW J (Wide.LayoutRel.ofList Ll)).
  Definition sameC (Sl Sl' : list C.Package.t) :=
    C.PackageSet.equal (C.PackageSet.ofList Sl) (C.PackageSet.ofList Sl').

  (* (a) The lift's resolution has both at the top, and a second 2 under
     1 is excluded; the core's resolutions are their encodings. *)
  Definition layA : list (list nat * (nat * nat)) :=
    [([], (1, 10)); ([], (2, 20))].
  Definition layA' : list (list nat * (nat * nat)) :=
    [([], (1, 10)); ([], (2, 20)); ([1], (2, 20))].
  Example a_W : wOK liftA (wlay layA) = true.
  Proof. reflexivity. Qed.
  Example a_W_excl : wOK liftA (wlay layA') = false.
  Proof. reflexivity. Qed.
  Example a_enc : sameC (encW liftA (wlay layA)) (enc iA 2 layA) = true.
  Proof. reflexivity. Qed.
  Example a_core : coreOK coreA (enc iA 2 layA) = true.
  Proof. reflexivity. Qed.
  Example a_core_excl : coreOK coreA (enc iA 2 layA') = false.
  Proof. reflexivity. Qed.

  (* (b) No walk name and no Found or Bot version: the root needs (1,10)
     at the top directly.  Not recognised: the lift carries (1,10) at the
     top, gives the root the edge as it is, and marks name 1 with
     (Location nil 1, Bot), which has an edge no layout meets.  Both sides
     have exactly the resolution with (1,10). *)
  Definition coreB := mkCore [root0; occ [] 1 10]
    [(root0, (ReducedN.Location [] 1, cvs [ReducedV.Occupant 10]))] root0.
  Definition liftB := Lift.lift 1 coreB.
  Example b_recog : Lift.recogb ((0, 0), 1) coreB = false.
  Proof. reflexivity. Qed.
  Example b_marker :
    Wide.PackageSet.mem (Lift.marker 1) (Wide.inst_real (fst liftB)) = true.
  Proof. reflexivity. Qed.
  Example b_W : wOK liftB (top [occ [] 1 10]) = true.
  Proof. reflexivity. Qed.
  Example b_W_empty : wOK liftB [] = false.
  Proof. reflexivity. Qed.
  Example b_W_marker :
    wOK liftB ((@nil ReducedN.t, Lift.marker 1) :: top [occ [] 1 10]) = false.
  Proof. reflexivity. Qed.
  Example b_core : coreOK coreB [root0; occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example b_core_root : coreOK coreB [root0] = false.
  Proof. reflexivity. Qed.
  Example b_enc :
    sameC (encW liftB (top [occ [] 1 10])) [root0; occ [] 1 10] = true.
  Proof. reflexivity. Qed.

  (* (c) A walk edge the reduction never makes: (a)'s core, with 1's edge
     to the walk of 2 under it accepting only a 2 at 20 found there.  Not
     recognised: everything is carried.  The core accepts the encoding of
     (a)'s excluded layout and not that of (a)'s; so does the lift, with
     those packages at the top. *)
  Definition coreC := C.MkInst (C.inst_real coreA)
    (C.DependencyRel.add
       (occ [] 1 10, (ReducedN.Walk [1] 2, cvs [ReducedV.Found [1] 20]))
       (C.DependencyRel.remove
          (occ [] 1 10, (ReducedN.Walk [1] 2, cvs [ReducedV.Found [] 20]))
          (C.inst_deps coreA)))
    (C.inst_root coreA).
  Definition liftC := Lift.lift 2 coreC.
  Example c_recog : Lift.recogb ((0, 0), 2) coreC = false.
  Proof. reflexivity. Qed.
  Example c_core : coreOK coreC (enc iA 2 layA') = true.
  Proof. reflexivity. Qed.
  Example c_core_top : coreOK coreC (enc iA 2 layA) = false.
  Proof. reflexivity. Qed.
  Example c_W : wOK liftC (top (enc iA 2 layA')) = true.
  Proof. reflexivity. Qed.
  Example c_W_top : wOK liftC (top (enc iA 2 layA)) = false.
  Proof. reflexivity. Qed.
  Example c_enc :
    sameC (encW liftC (top (enc iA 2 layA'))) (enc iA 2 layA') = true.
  Proof. reflexivity. Qed.

  (* (e) (a)'s core with a package under a name its reduction does not
     use.  Recognised; the extra package is not in the lift, and decodeW
     drops it. *)
  Definition coreE := C.MkInst (C.PackageSet.add (occ [7] 7 7)
                                  (C.inst_real coreA))
    (C.DependencyRel.add (occ [7] 7 7, (ReducedN.Location [] 1, cvs []))
       (C.inst_deps coreA))
    (C.inst_root coreA).
  Definition liftE := Lift.lift 2 coreE.
  Example e_recog : Lift.recogb ((0, 0), 2) coreE = true.
  Proof. reflexivity. Qed.
  Example e_lift : sameW (fst liftE) (embedInstW iA) = true.
  Proof. reflexivity. Qed.
  Example e_core : coreOK coreE (enc iA 2 layA) = true.
  Proof. reflexivity. Qed.

  (* (f) The root and a top-level occupant with no edges, depth 1.
     Carried: both sides have two resolutions, with and without
     (1,10). *)
  Definition coreF := mkCore [root0; occ [] 1 10] [] root0.
  Definition liftF := Lift.lift 1 coreF.
  Example f_recog : Lift.recogb ((0, 0), 1) coreF = false.
  Proof. reflexivity. Qed.
  Example f_W : wOK liftF [] = true.
  Proof. reflexivity. Qed.
  Example f_W' : wOK liftF (top [occ [] 1 10]) = true.
  Proof. reflexivity. Qed.
  Example f_enc : sameC (encW liftF []) [root0] = true.
  Proof. reflexivity. Qed.
  Example f_enc' :
    sameC (encW liftF (top [occ [] 1 10])) [root0; occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example f_core : coreOK coreF [root0] = true.
  Proof. reflexivity. Qed.
  Example f_core' : coreOK coreF [root0; occ [] 1 10] = true.
  Proof. reflexivity. Qed.

  (* (g) Both sides have two resolutions, with and without root0, and
     the lift has no marker for 1, the root's name. *)
  Example g_no_marker :
    Wide.PackageSet.mem (Lift.marker 1) (Wide.inst_real (fst liftG)) = false.
  Proof. reflexivity. Qed.
  Example g_W : wOK liftG [] = true.
  Proof. reflexivity. Qed.
  Example g_W' : wOK liftG (topAt (occ [] 1 10) [root0]) = true.
  Proof. reflexivity. Qed.
  Example g_enc : sameC (encW liftG []) [occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example g_enc' :
    sameC (encW liftG (topAt (occ [] 1 10) [root0])) [occ [] 1 10; root0]
    = true.
  Proof. reflexivity. Qed.
  Example g_core : coreOK coreG [occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example g_core' : coreOK coreG [occ [] 1 10; root0] = true.
  Proof. reflexivity. Qed.

  (* (h) Root at (1,10), which needs a Root package at 0; that package
     needs 2 at 20.  Root 0 is not the root's name here, so root0 is
     carried like any package, and its edge is a peer edge.  The only
     resolution on either side has all three. *)
  Definition coreH := mkCore [root0; occ [] 1 10; occ [] 2 20]
    [(occ [] 1 10, (ReducedN.Root 0, cvs [ReducedV.Occupant 0]));
     (root0, (ReducedN.Location [] 2, cvs [ReducedV.Occupant 20]))]
    (occ [] 1 10).
  Definition liftH := Lift.lift 1 coreH.
  Definition rH := occ [] 1 10.
  Example h_recog : Lift.recogb ((0, 0), 1) coreH = false.
  Proof. reflexivity. Qed.
  Example h_W : wOK liftH (topAt rH [root0; occ [] 2 20]) = true.
  Proof. reflexivity. Qed.
  Example h_W_root0 : wOK liftH (topAt rH [root0]) = false.
  Proof. reflexivity. Qed.
  Example h_W_empty : wOK liftH [] = false.
  Proof. reflexivity. Qed.
  Example h_enc :
    sameC (encW liftH (topAt rH [root0; occ [] 2 20]))
      [rH; root0; occ [] 2 20] = true.
  Proof. reflexivity. Qed.
  Example h_core : coreOK coreH [rH; root0; occ [] 2 20] = true.
  Proof. reflexivity. Qed.
  Example h_core_root0 : coreOK coreH [rH; root0] = false.
  Proof. reflexivity. Qed.
  Example h_core_empty : coreOK coreH [rH] = false.
  Proof. reflexivity. Qed.

  (* (i) (b) with the root at (Root 0, 5) and nothing of the reduction's
     shape: carried, rooted at (Root 0, 5), which encodeW reads as
     itself. *)
  Definition r5 : C.Package.t := (ReducedN.Root 0, ReducedV.Occupant 5).
  Definition coreI := mkCore [r5; occ [] 1 10]
    [(r5, (ReducedN.Location [] 1, cvs [ReducedV.Occupant 10]))] r5.
  Definition liftI := Lift.lift 1 coreI.
  Example i_recog : Lift.recogb ((0, 0), 1) coreI = false.
  Proof. reflexivity. Qed.
  Example i_W : wOK liftI (topAt r5 [occ [] 1 10]) = true.
  Proof. reflexivity. Qed.
  Example i_W_empty : wOK liftI [] = false.
  Proof. reflexivity. Qed.
  Example i_enc :
    sameC (encW liftI (topAt r5 [occ [] 1 10])) [r5; occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example i_core : coreOK coreI [r5; occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example i_core_root : coreOK coreI [r5] = false.
  Proof. reflexivity. Qed.

  (* (j) A walk package as the root, needing (1,10) at the top, and an
     edge into the root's name that rejects its version, from a package
     no resolution can then hold. *)
  Definition rJ : C.Package.t :=
    (ReducedN.Walk [] 3, ReducedV.Found [] 4).
  Definition coreJ := mkCore [rJ; occ [] 1 10; occ [] 2 20]
    [(rJ, (ReducedN.Location [] 1, cvs [ReducedV.Occupant 10]));
     (occ [] 2 20, (ReducedN.Walk [] 3, cvs [ReducedV.Bot]))] rJ.
  Definition liftJ := Lift.lift 1 coreJ.
  Example j_W : wOK liftJ (topAt rJ [occ [] 1 10]) = true.
  Proof. reflexivity. Qed.
  Example j_W_2 : wOK liftJ (topAt rJ [occ [] 1 10; occ [] 2 20]) = false.
  Proof. reflexivity. Qed.
  Example j_enc :
    sameC (encW liftJ (topAt rJ [occ [] 1 10])) [rJ; occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example j_core : coreOK coreJ [rJ; occ [] 1 10] = true.
  Proof. reflexivity. Qed.
  Example j_core_2 : coreOK coreJ [rJ; occ [] 1 10; occ [] 2 20] = false.
  Proof. reflexivity. Qed.

  (* (o) (b), with the root also needing another ecosystem's name 7 at
     7.  Not recognised: (Orig 7, 7) is carried at the top like (1,10),
     and both sides have exactly the resolution with the two. *)
  Definition o7 : C.Package.t := (ReducedN.Orig 7, ReducedV.Occupant 7).
  Definition coreO := mkCore [root0; occ [] 1 10; o7]
    [(root0, (ReducedN.Location [] 1, cvs [ReducedV.Occupant 10]));
     (root0, (ReducedN.Orig 7, cvs [ReducedV.Occupant 7]))] root0.
  Definition liftO := Lift.lift 1 coreO.
  Example o_recog : Lift.recogb ((0, 0), 1) coreO = false.
  Proof. reflexivity. Qed.
  Example o_carried :
    Wide.PackageSet.mem o7 (Wide.inst_real (fst liftO)) = true.
  Proof. reflexivity. Qed.
  Example o_W : wOK liftO (top [occ [] 1 10; o7]) = true.
  Proof. reflexivity. Qed.
  Example o_W_no7 : wOK liftO (top [occ [] 1 10]) = false.
  Proof. reflexivity. Qed.
  Example o_enc :
    sameC (encW liftO (top [occ [] 1 10; o7])) [root0; occ [] 1 10; o7]
    = true.
  Proof. reflexivity. Qed.
  Example o_core : coreOK coreO [root0; occ [] 1 10; o7] = true.
  Proof. reflexivity. Qed.
  Example o_core_no7 : coreOK coreO [root0; occ [] 1 10] = false.
  Proof. reflexivity. Qed.
End PlcExamples.
