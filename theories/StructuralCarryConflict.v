From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Conflict CarryConflict.
Import ListNotations.

Module StructuralCarryConflict (N V : UsualOrderedType).
  Module S := CarryConflict N V.
  Import S.
  Import Cf.Reduction.

  (* A name the lift recognises: its absent package is real, has no edge,
     and is not the root, as at every name the reduction pads.  Any other
     name is carried as it is. *)
  Definition recog (I' : C.Inst) (n : N.t) : bool :=
    C.PackageSet.mem (n, Version.Bot) (C.inst_real I') &&
    negb (C.DependencyRel.exists_ (fun '(q, _) => botAt n q)
            (C.inst_deps I')) &&
    negb (botAt n (C.inst_root I')).

  Definition keepPkg (I' : C.Inst) (q : C.Package.t) : option W.Package.t :=
    match q with
    | (n, Version.Bot) => if recog I' n then None else Some (fromCore q)
    | _ => Some (fromCore q)
    end.

  Definition liftReal (I' : C.Inst) : W.PackageSet.t :=
    SOd'.filterMap (keepPkg I') (C.inst_real I').

  Module SOvw := SetOps VersionOT VersionOT C.VSet W.VSet.
  Definition toWVS (ws : C.VSet.t) : W.VSet.t := SOvw.map (fun w => w) ws.

  (* An edge that admits ⊥ at a recognised name is the reduction's
     conflict edge: the name is absent, or at an admitted version. *)
  Definition isConfE (I' : C.Inst) (m : N.t) (ws : C.VSet.t) : bool :=
    recog I' m && C.VSet.mem Version.Bot ws.

  Module SOcd := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.
  Module SOcg := SetOps C.DependencyElt W.ConflictElt C.DependencyRel
    W.ConflictRel.

  Definition tryDepW (I' : C.Inst) (e : C.DependencyElt.t) :
      option W.Source.DependencyElt.t :=
    let '(q, (m, ws)) := e in
    if isConfE I' m ws then None else Some (fromCore q, (m, toWVS ws)).

  Definition tryConfW (I' : C.Inst) (e : C.DependencyElt.t) :
      option W.ConflictElt.t :=
    let '(q, (m, ws)) := e in
    if isConfE I' m ws
    then Some (fromCore q,
               (m, W.VSet.diff (W.Source.versions (liftReal I') m)
                     (toWVS ws)))
    else None.

  (* The inert marker: an edge from an absent package that is not real.
     It tells encode not to pad a name whose ⊥ the core does not have;
     no resolution can contain its source. *)
  Definition marker (I' : C.Inst) (n : N.t) :
      option W.Source.DependencyElt.t :=
    if C.PackageSet.mem (n, Version.Bot) (C.inst_real I') then None
    else Some ((n, Version.Bot), (n, W.VSet.empty)).

  Module SOpm := SetOps C.Package W.Source.DependencyElt C.PackageSet
    W.Source.DependencyRel.
  Definition markers (I' : C.Inst) : W.Source.DependencyRel.t :=
    W.Source.DependencyRel.union
      (SOpm.filterMap (fun q => marker I' (fst q)) (C.inst_real I'))
      (SOcd.filterMap (fun '(_, (m, _)) => marker I' m) (C.inst_deps I')).

  Definition liftDeps (I' : C.Inst) : W.Source.DependencyRel.t :=
    W.Source.DependencyRel.union
      (SOcd.filterMap (tryDepW I') (C.inst_deps I')) (markers I').

  Definition liftConf (I' : C.Inst) : W.ConflictRel.t :=
    SOcg.filterMap (tryConfW I') (C.inst_deps I').

  Definition lift (_ : Cf.Package.t) (I' : C.Inst) : W.Inst :=
    W.MkInst (liftReal I') (liftDeps I') (liftConf I')
      (fromCore (C.inst_root I')).
End StructuralCarryConflict.

Module NatCarry := StructuralCarryConflict Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output and on core
   instances it never produces, with the resolutions on both sides and the
   codec between them. *)
Module Examples.
  Module L := NatCarry.
  Module S := L.S.
  Module Cf := S.Cf.
  Module R := NatCarry.S.Cf.Reduction.
  Module C := S.C.
  Module W := S.W.

  Definition o (n v : nat) : C.Package.t := (n, R.Version.Orig v).
  Definition b (n : nat) : C.Package.t := (n, R.Version.Bot).
  Definition O := R.Version.Orig.
  Definition B := R.Version.Bot.

  Definition verEq (v w : R.Version.t) : bool :=
    match R.Version.compare v w with Eq => true | _ => false end.

  (* Core's, Conflict's and W's resolution conditions as booleans, by
     membership alone, as in StructuralExamples.v. *)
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

  Definition hitsW (Sl : list W.Package.t) (n : nat) (vs : W.VSet.t) :=
    existsb (fun q => Nat.eqb n (fst q) && W.VSet.mem (snd q) vs) Sl.

  Definition wOK (J : W.Inst) (Sl : list W.Package.t) : bool :=
    let SS := W.PackageSet.ofList Sl in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    W.PackageSet.mem (W.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) || hitsW Sl n vs)
      (W.Source.DependencyRel.elements (W.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) || negb (hitsW Sl n vs))
      (W.ConflictRel.elements (W.inst_conf J)).

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.Source.DependencyRel.equal (W.inst_deps I) (W.inst_deps J) &&
    W.ConflictRel.equal (W.inst_conf I) (W.inst_conf J) &&
    (let '(n, v) := W.inst_root I in let '(m, u) := W.inst_root J in
     Nat.eqb n m && verEq v u).

  Definition mkCf Rl Dl Gl r : Cf.Inst :=
    Cf.MkInst (Cf.PackageSet.ofList Rl) (Cf.Source.DependencyRel.ofList Dl)
      (Cf.ConflictRel.ofList Gl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl Gl r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.Source.DependencyRel.ofList Dl)
      (W.ConflictRel.ofList Gl) r.

  Definition vs (l : list nat) := Cf.VSet.ofList l.
  Definition cvs (l : list R.Version.t) := C.VSet.ofList l.
  Definition wvs (l : list R.Version.t) := W.VSet.ofList l.

  (* The codec on lists. *)
  Definition enc (J : W.Inst) (Sl : list W.Package.t) :=
    C.PackageSet.elements (S.encodeW J (W.PackageSet.ofList Sl)).
  Definition dec (J : W.Inst) (Sl : list C.Package.t) :=
    W.PackageSet.elements (S.decodeW J (C.PackageSet.ofList Sl)).

  Definition mk (n : nat) := (b n, (n, wvs [])).

  (* (a) The reduction of a small instance: (2,20) needs 1 at 10 or 11 and
     conflicts with (1,11); (1,10) conflicts with 3 at 30, which is not
     real.  Every name is recognised, and the lift is the normal form read
     in W.  W's one resolution is {(2,20), (1,10)}; the core's adds ⊥3. *)
  Definition cfI := mkCf [(1, 10); (1, 11); (2, 20)]
    [((2, 20), (1, vs [10; 11]))]
    [((2, 20), (1, vs [11])); ((1, 10), (3, vs [30]))] (2, 20).
  Definition cfA := R.reduce cfI.
  Definition cfA_lift := L.lift (2, 20) cfA.
  Example cfA_round :
    sameW cfA_lift (S.embedW (R.Lifting.normalForm cfI)) = true.
  Proof. reflexivity. Qed.
  Example cfA_w : wOK cfA_lift [o 2 20; o 1 10] = true.
  Proof. reflexivity. Qed.
  Example cfA_w_conf : wOK cfA_lift [o 2 20; o 1 11] = false.
  Proof. reflexivity. Qed.
  Example cfA_core : coreOK cfA [o 2 20; o 1 10; b 3] = true.
  Proof. reflexivity. Qed.
  Example cfA_core_conf : coreOK cfA [o 2 20; o 1 11; b 3] = false.
  Proof. reflexivity. Qed.
  Example cfA_enc :
    enc cfA_lift [o 2 20; o 1 10] = [o 1 10; o 2 20; b 3].
  Proof. reflexivity. Qed.
  Example cfA_dec : dec cfA_lift [o 2 20; o 1 10; b 3] = [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  No name has its ⊥, so
     both are carried, each with its marker.  Both sides have
     {(1,10), (2,20)}, and encode adds nothing. *)
  Definition cfB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (2, cvs [O 20]))] (o 1 10).
  Example cfB_lift : sameW (L.lift (1, 10) cfB)
    (mkW [o 1 10; o 2 20] [(o 1 10, (2, wvs [O 20])); mk 1; mk 2] []
       (o 1 10)) = true.
  Proof. reflexivity. Qed.
  Example cfB_core : coreOK cfB [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfB_w : wOK (L.lift (1, 10) cfB) [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfB_enc : enc (L.lift (1, 10) cfB) [o 1 10; o 2 20] =
    [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (b') The first design's G1, not liftable there: (3,30) is optional.
     Carried, both sides have it optional. *)
  Definition cfG := mkCore [o 1 10; o 2 20; o 3 30]
    [(o 1 10, (2, cvs [O 20]))] (o 1 10).
  Example cfG_core : coreOK cfG [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfG_core_3 : coreOK cfG [o 1 10; o 2 20; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example cfG_w : wOK (L.lift (1, 10) cfG) [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfG_w_3 :
    wOK (L.lift (1, 10) cfG) [o 1 10; o 2 20; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example cfG_enc : enc (L.lift (1, 10) cfG) [o 1 10; o 2 20] =
    [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (c) ⊥ used as the reduction never does: (1,10) needs 2 at ⊥, and ⊥2
     is not real.  2 is carried, and so is the edge.  Neither side has a
     resolution. *)
  Definition cfC := mkCore [o 1 10; o 2 20]
    [(o 1 10, (2, cvs [B]))] (o 1 10).
  Example cfC_lift : sameW (L.lift (1, 10) cfC)
    (mkW [o 1 10; o 2 20] [(o 1 10, (2, wvs [B])); mk 1; mk 2] []
       (o 1 10)) = true.
  Proof. reflexivity. Qed.
  Example cfC_core : coreOK cfC [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example cfC_core_2 : coreOK cfC [o 1 10; o 2 20] = false.
  Proof. reflexivity. Qed.
  Example cfC_w : wOK (L.lift (1, 10) cfC) [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example cfC_w_2 : wOK (L.lift (1, 10) cfC) [o 1 10; o 2 20] = false.
  Proof. reflexivity. Qed.

  (* (d) An absent package with an edge: (1,1) needs 2 at ⊥, and ⊥2 needs
     (3,1).  2 is carried with its edge; 3 is recognised; 1 has no ⊥ and
     is carried.  Both sides have {(1,1), ⊥2, (3,1)}. *)
  Definition cfD := mkCore [o 1 1; b 2; o 3 1; b 3]
    [(o 1 1, (2, cvs [B])); (b 2, (3, cvs [O 1]))] (o 1 1).
  Example cfD_lift : sameW (L.lift (1, 1) cfD)
    (mkW [o 1 1; b 2; o 3 1]
       [(o 1 1, (2, wvs [B])); (b 2, (3, wvs [O 1])); mk 1] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example cfD_core : coreOK cfD [o 1 1; b 2; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example cfD_w : wOK (L.lift (1, 1) cfD) [o 1 1; b 2; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example cfD_w_no3 : wOK (L.lift (1, 1) cfD) [o 1 1; b 2] = false.
  Proof. reflexivity. Qed.
  Example cfD_enc : enc (L.lift (1, 1) cfD) [o 1 1; b 2; o 3 1] =
    [o 1 1; b 2; o 3 1].
  Proof. reflexivity. Qed.

  (* (u) A dead package of a name without ⊥: (2,1) needs a version of 2
     that does not exist.  Carried, no resolution of either side has it,
     and encode does not pad 2. *)
  Definition cfU := mkCore [o 1 1; o 2 1] [(o 2 1, (2, cvs [O 2]))] (o 1 1).
  Example cfU_core : coreOK cfU [o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfU_w : wOK (L.lift (1, 1) cfU) [o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfU_w_2 : wOK (L.lift (1, 1) cfU) [o 1 1; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example cfU_enc : enc (L.lift (1, 1) cfU) [o 1 1] = [o 1 1].
  Proof. reflexivity. Qed.

  (* (r) The core root is an absent package.  Its name is carried; both
     sides have {⊥2, (1,1)}. *)
  Definition cfR := mkCore [b 2; o 1 1] [(b 2, (1, cvs [O 1]))] (b 2).
  Example cfR_core : coreOK cfR [b 2; o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfR_w : wOK (L.lift (1, 1) cfR) [b 2; o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfR_enc : enc (L.lift (1, 1) cfR) [b 2; o 1 1] = [o 1 1; b 2].
  Proof. reflexivity. Qed.

  (* (qa), (qb) The first design's impossibility pair: ⊥2 is not real; in
     qa every resolution has (2,1), in qb none has.  Carried, 2 is never
     padded, so nothing has to decide which branch is dead.  4 is
     recognised and padded on both. *)
  Definition qEdges (dead : nat) :=
    [(o 1 1, (3, cvs [O 1; O 2])); (o 3 1, (2, cvs [O 1]));
     (o 2 1, (3, cvs [O 1])); (o 3 dead, (4, cvs [O 1]))].
  Definition qa := mkCore [o 1 1; o 2 1; o 3 1; o 3 2; b 4]
    (qEdges 2) (o 1 1).
  Definition qb := mkCore [o 1 1; o 2 1; o 3 1; o 3 2; b 4]
    (qEdges 1) (o 1 1).
  Example qa_core : coreOK qa [o 1 1; o 3 1; o 2 1; b 4] = true.
  Proof. reflexivity. Qed.
  Example qa_w : wOK (L.lift (1, 1) qa) [o 1 1; o 3 1; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example qa_w_32 : wOK (L.lift (1, 1) qa) [o 1 1; o 3 2] = false.
  Proof. reflexivity. Qed.
  Example qa_enc : enc (L.lift (1, 1) qa) [o 1 1; o 3 1; o 2 1] =
    [o 1 1; o 2 1; o 3 1; b 4].
  Proof. reflexivity. Qed.
  Example qb_core : coreOK qb [o 1 1; o 3 2; b 4] = true.
  Proof. reflexivity. Qed.
  Example qb_w : wOK (L.lift (1, 1) qb) [o 1 1; o 3 2] = true.
  Proof. reflexivity. Qed.
  Example qb_w_31 : wOK (L.lift (1, 1) qb) [o 1 1; o 3 1; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example qb_enc : enc (L.lift (1, 1) qb) [o 1 1; o 3 2] =
    [o 1 1; o 3 2; b 4].
  Proof. reflexivity. Qed.
  Example qb_dec : dec (L.lift (1, 1) qb) [o 1 1; o 3 2; b 4] =
    [o 1 1; o 3 2].
  Proof. reflexivity. Qed.
End Examples.
