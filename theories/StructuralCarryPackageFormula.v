From Stdlib Require Import Orders OrdersEx List Bool PeanoNat Lia.
From PackageCalculus Require Import Prelude Core PackageFormula
  CarryPackageFormula.
Import ListNotations.

Module StructuralCarryPackageFormula (N V : UsualOrderedType).
  Module S := CarryPackageFormula N V.
  Import S.
  Import PF.Reduction.

  (* By compare, not eq_dec, so that it computes on examples. *)
  Definition pkgEqb (a b : C.Package.t) : bool :=
    match C.Package.compare a b with Eq => true | _ => false end.

  Definition liftVq (R' : C.PackageSet.t) : N.t -> PF.VSet.t :=
    PF.Source.versions (Lifting.liftReal R').

  (* What a formula gives rise to does not depend on its depender. *)
  Definition p0 : C.Package.t := (Name.Disjunct nil, Version.Bot).
  Definition arisingOf (u : PF.Formula) : C.PackageSet.t := arisingPkgs p0 u.

  Definition unspineL (chis : list PF.Formula) : option PF.Formula :=
    match chis with c :: cs => Some (Lifting.unspine c cs) | nil => None end.

  Definition hasName (A : C.PackageSet.t) (n : Name.t) : bool :=
    C.PackageSet.exists_ (fun y => nameEqb (fst y) n) A.

  Definition ownEdges (y : C.Package.t) (D : C.DependencyRel.t) :
      C.DependencyRel.t :=
    C.DependencyRel.filter (fun e => pkgEqb (fst e) y) D.

  (* A disjunct package's edges are those the reduction gives its
     alternative. *)
  Definition ownOK (Vq : N.t -> PF.VSet.t) (D' : C.DependencyRel.t)
      (y : C.Package.t) : bool :=
    match y with
    | (Name.Disjunct chis, Version.Idx i) =>
        match nth_error chis i with
        | Some chi =>
            C.DependencyRel.equal (ownEdges y D') (ownEdges y (encode Vq y chi))
        | None => false
        end
    | _ => false
    end.

  Definition isIdx (w : Version.t) : bool :=
    match w with Version.Idx _ => true | _ => false end.

  (* Name m's absent package has the reduction's shape: real, with no edge,
     no Idx version of m beside it, and not the root. *)
  Definition botRec (I' : C.Inst) (m : N.t) : bool :=
    let b := (Name.Orig m, Version.Bot) in
    C.PackageSet.mem b (C.inst_real I') &&
    negb (C.DependencyRel.exists_ (fun e => pkgEqb (fst e) b)
            (C.inst_deps I')) &&
    negb (C.PackageSet.exists_ (fun y => nameEqb (fst y) (Name.Orig m) &&
                                         isIdx (snd y)) (C.inst_real I')) &&
    negb (pkgEqb (C.inst_root I') b).

  Definition idxSetEqb (n : Name.t) (ws : C.VSet.t) : bool :=
    match n with
    | Name.Disjunct chis => C.VSet.equal ws (idxSet (length chis))
    | Name.Orig _ => true
    end.

  (* The disjunct name chis, and every name nested in its label, have the
     reduction's shape in I': its label's encoding gives rise to it, every
     package that encoding gives rise to is real with the reduction's
     edges, every edge into those names admits exactly their alternatives,
     every name of the label has a recognisable absent package, and the
     root is none of them. *)
  Definition agree (I' : C.Inst) (chis : list PF.Formula) : bool :=
    match unspineL chis with
    | None => false
    | Some u =>
        let A := arisingOf u in
        C.PackageSet.mem (Name.Disjunct chis, Version.Idx 0) A &&
        C.PackageSet.for_all (fun y =>
            C.PackageSet.mem y (C.inst_real I') &&
            ownOK (liftVq (C.inst_real I')) (C.inst_deps I') y) A &&
        C.DependencyRel.for_all (fun '(_, (n, ws)) =>
            negb (hasName A n) || idxSetEqb n ws) (C.inst_deps I') &&
        NSet.for_all (botRec I') (fnames u) &&
        negb (hasName A (fst (C.inst_root I')))
    end.

  Definition isOrigName (q : C.Package.t) : bool :=
    match fst q with Name.Orig _ => true | Name.Disjunct _ => false end.

  (* Recognised disjunct names: those an original package's edge into an
     agreeing name gives rise to. *)
  Definition dnName (I' : C.Inst) (n : Name.t) : bool :=
    C.DependencyRel.exists_ (fun '(q, (n0, _)) =>
        match n0 with
        | Name.Disjunct chis =>
            isOrigName q && agree I' chis &&
            match unspineL chis with
            | Some u => hasName (arisingOf u) n
            | None => false
            end
        | Name.Orig _ => false
        end) (C.inst_deps I').

  Definition dropped (I' : C.Inst) (y : C.Package.t) : bool :=
    match fst y with
    | Name.Disjunct _ => dnName I' (fst y)
    | Name.Orig _ => false
    end.

  Module SOcw := SetOps VersionOT VersionOT C.VSet W.VSet.
  Definition toWVS (ws : C.VSet.t) : W.VSet.t := SOcw.map (fun w => w) ws.

  (* An edge into a recognised disjunct name reads its label; an edge that
     admits a recognised absent package says the name has no other
     version; every other edge is carried as it is. *)
  Definition liftFormula (I' : C.Inst) (h : C.Dependee.t) : W.Formula :=
    let '(n, ws) := h in
    match n with
    | Name.Orig m =>
        if C.VSet.mem Version.Bot ws && botRec I' m
        then embedF (PF.FNeg (PF.FAtom m
               (PF.VSet.diff (liftVq (C.inst_real I') m)
                  (Lifting.decodeVS ws))))
        else W.FAtom n (toWVS ws)
    | Name.Disjunct chis =>
        match dnName I' n, unspineL chis with
        | true, Some u => embedF u
        | _, _ => W.FAtom n (toWVS ws)
        end
    end.

  Module SOde := SetOps C.DependencyElt W.DependencyElt C.DependencyRel
    W.DependencyRel.
  Definition depsW (I' : C.Inst) : W.DependencyRel.t :=
    SOde.filterMap (fun '(q, h) =>
        if dropped I' q then None else Some (q, liftFormula I' h))
      (C.inst_deps I').

  Definition isBot (y : C.Package.t) : bool :=
    match y with (Name.Orig _, Version.Bot) => true | _ => false end.

  Module SOcp := SetOps C.Package W.Package C.PackageSet W.PackageSet.
  Definition realBase (I' : C.Inst) : W.PackageSet.t :=
    SOcp.filterMap (fun y =>
        if dropped I' y || isBot y then None else Some y) (C.inst_real I').

  Definition names0 (I' : C.Inst) : W.Source.NSet.t :=
    W.Reduction.instNames (realBase I') (depsW I').

  (* An absent package is recognised, and left to the encoding, when it
     has the reduction's shape and its name occurs in the lift. *)
  Definition botRecognised (I' : C.Inst) (m : N.t) : bool :=
    botRec I' m && W.Source.NSet.mem (Name.Orig m) (names0 I').

  Definition keptBots (I' : C.Inst) : W.PackageSet.t :=
    SOcp.filterMap (fun y =>
        match y with
        | (Name.Orig m, Version.Bot) =>
            if botRecognised I' m then None else Some y
        | _ => None
        end) (C.inst_real I').

  (* A name of the lift whose absent package I' lacks must not be padded
     by the encoding: the lift holds that absent package itself, with an
     edge nothing meets, so no resolution chooses it. *)
  Module SOnw := SetOps NameOT W.Package W.Source.NSet W.PackageSet.
  Definition placeholders (I' : C.Inst) : W.PackageSet.t :=
    SOnw.filterMap (fun n =>
        match n with
        | Name.Orig m =>
            if C.PackageSet.mem (Name.Orig m, Version.Bot) (C.inst_real I')
            then None else Some (Name.Orig m, Version.Bot)
        | Name.Disjunct _ => None
        end) (names0 I').

  Module SOpw := SetOps W.Package W.DependencyElt W.PackageSet
    W.DependencyRel.
  Definition placeholderDeps (I' : C.Inst) : W.DependencyRel.t :=
    SOpw.map (fun y => (y, W.FAtom (fst y) W.VSet.empty)) (placeholders I').

  Definition lift (_ : PF.Package.t) (I' : C.Inst) : W.Inst :=
    W.MkInst
      (W.PackageSet.union (realBase I')
         (W.PackageSet.union (keptBots I') (placeholders I')))
      (W.DependencyRel.union (depsW I') (placeholderDeps I'))
      (C.inst_root I').
End StructuralCarryPackageFormula.

Module NatCarry := StructuralCarryPackageFormula Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on the first design's pair. *)
Module Examples.
  Module L := NatCarry.
  Module S := L.S.
  Module PF := S.PF.
  Module W := S.W.
  Module R := PF.Reduction.
  Module C := R.Reduced.

  Definition o (n v : nat) : C.Package.t := (R.Name.Orig n, R.Version.Orig v).
  Definition bot (n : nat) : C.Package.t := (R.Name.Orig n, R.Version.Bot).
  Definition dj (chis : list PF.Formula) (i : nat) : C.Package.t :=
    (R.Name.Disjunct chis, R.Version.Idx i).

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : R.Version.t) : bool :=
    match R.Version.compare v w with Eq => true | _ => false end.

  (* Core's and W's resolution conditions as booleans, by membership
     alone, as in StructuralExamples.v. *)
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

  Definition wOK (J : W.Inst) (Sl : list W.Package.t) : bool :=
    let SS := W.PackageSet.ofList Sl in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    W.PackageSet.mem (W.inst_root J) SS &&
    forallb (fun '((p, psi)) =>
        negb (W.PackageSet.mem p SS) || W.satisfiesb SS psi)
      (W.DependencyRel.elements (W.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  Definition sameW (J K : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real J) (W.inst_real K) &&
    W.DependencyRel.equal (W.inst_deps J) (W.inst_deps K) &&
    match C.Package.compare (W.inst_root J) (W.inst_root K) with
    | Eq => true | _ => false
    end.

  Definition sameC (A B : C.PackageSet.t) : bool := C.PackageSet.equal A B.
  Definition sameWS (A B : W.PackageSet.t) : bool := W.PackageSet.equal A B.

  Definition mkPF Rl Dl r : PF.Inst :=
    PF.MkInst (PF.PackageSet.ofList Rl) (PF.DependencyRel.ofList Dl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.DependencyRel.ofList Dl) r.

  Definition cvs (l : list R.Version.t) := C.VSet.ofList l.
  Definition wvs (l : list R.Version.t) := W.VSet.ofList l.
  Definition at1 (n : nat) := PF.FAtom n (PF.VSet.singleton 1).
  Definition wat (n : R.Name.t) (l : list R.Version.t) := W.FAtom n (wvs l).
  (* The edge a placeholder absent package has. *)
  Definition ph (n : nat) : W.Package.t * W.Formula :=
    (bot n, wat (R.Name.Orig n) []).

  Definition cS (l : list C.Package.t) := C.PackageSet.ofList l.
  Definition wS (l : list W.Package.t) := W.PackageSet.ofList l.

  (* (a) A reduction: (1,1) needs 2 or 3, and not both, each at 1.  The
     lift is the embedded normal form: the negated conjunction becomes a
     disjunction of negations.  W's resolution {(1,1), (2,1)} encodes to
     the core's, which holds both witnesses and the absent 3, and that
     decodes back. *)
  Definition pfI : PF.Inst :=
    mkPF [(1, 1); (2, 1); (3, 1)]
      [((1, 1), PF.FDisj (at1 2) (at1 3));
       ((1, 1), PF.FNeg (PF.FConj (at1 2) (at1 3)))] (1, 1).
  Definition pfA := R.reduce pfI.
  Definition dA := [at1 2; at1 3].
  Definition nA := [PF.FNeg (at1 2); PF.FNeg (at1 3)].
  Definition liftA := L.lift (1, 1) pfA.
  Example pfA_lift :
    sameW liftA (S.embedW (R.Lifting.normalForm pfI)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_w : wOK liftA [o 1 1; o 2 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_w_both : wOK liftA [o 1 1; o 2 1; o 3 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_w_none : wOK liftA [o 1 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_core :
    coreOK pfA [o 1 1; o 2 1; dj dA 0; dj nA 1; bot 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_encode : sameC (S.encodeW liftA (wS [o 1 1; o 2 1]))
    (cS [o 1 1; o 2 1; dj dA 0; dj nA 1; bot 3]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_decode : sameWS
    (S.decodeW liftA (cS [o 1 1; o 2 1; dj dA 0; dj nA 1; bot 3]))
    (wS [o 1 1; o 2 1]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfA_core_both :
    coreOK pfA [o 1 1; o 2 1; o 3 1; dj dA 0; dj nA 0] = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  Neither name has an
     absent package, so the lift holds a placeholder for each, which no
     resolution chooses.  Both sides have {(1,10), (2,20)}, and the
     encoding pads nothing. *)
  Definition pfB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (R.Name.Orig 2, cvs [R.Version.Orig 20]))] (o 1 10).
  Definition liftB := L.lift (1, 10) pfB.
  Example pfB_lift : sameW liftB
    (mkW [o 1 10; o 2 20; bot 1; bot 2]
       [(o 1 10, wat (R.Name.Orig 2) [R.Version.Orig 20]); ph 1; ph 2]
       (o 1 10)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_core : coreOK pfB [o 1 10; o 2 20] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_core_no2 : coreOK pfB [o 1 10] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_w : wOK liftB [o 1 10; o 2 20] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_w_no2 : wOK liftB [o 1 10] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_w_ph : wOK liftB [o 1 10; o 2 20; bot 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfB_encode :
    sameC (S.encodeW liftB (wS [o 1 10; o 2 20])) (cS [o 1 10; o 2 20])
    = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (c) Conflict Class's case (c) here: the root needs (a)'s disjunct name
     with no version, and its alternatives are as the reduction makes
     them.  An edge into the name admits none of its alternatives, so the
     name is carried, and the root's edge with it.  Neither side has a
     resolution. *)
  Definition pfC := mkCore
    [o 1 1; o 2 1; o 3 1; dj dA 0; dj dA 1; bot 2; bot 3]
    [(o 1 1, (R.Name.Disjunct dA, C.VSet.empty));
     (dj dA 0, (R.Name.Orig 2, cvs [R.Version.Orig 1]));
     (dj dA 1, (R.Name.Orig 3, cvs [R.Version.Orig 1]))] (o 1 1).
  Definition liftC := L.lift (1, 1) pfC.
  Example pfC_lift : sameW liftC
    (mkW [o 1 1; o 2 1; o 3 1; dj dA 0; dj dA 1; bot 1]
       [(o 1 1, wat (R.Name.Disjunct dA) []);
        (dj dA 0, wat (R.Name.Orig 2) [R.Version.Orig 1]);
        (dj dA 1, wat (R.Name.Orig 3) [R.Version.Orig 1]); ph 1]
       (o 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfC_core : coreOK pfC [o 1 1; dj dA 0; o 2 1; bot 3] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfC_w : wOK liftC [o 1 1; dj dA 0; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (d) A label the core does not follow: alternative 0 of (a)'s name
     needs 5 at 1, not 2.  The first design found it not liftable.  Here
     the name is carried; both sides choose alternative 0 with (5,1), and
     the encoding pads the absent 2 and 3. *)
  Definition pfD := mkCore
    [o 1 1; o 2 1; o 3 1; o 5 1; dj dA 0; dj dA 1; bot 2; bot 3; bot 5]
    [(o 1 1, (R.Name.Disjunct dA, cvs [R.Version.Idx 0; R.Version.Idx 1]));
     (dj dA 0, (R.Name.Orig 5, cvs [R.Version.Orig 1]));
     (dj dA 1, (R.Name.Orig 3, cvs [R.Version.Orig 1]))] (o 1 1).
  Definition liftD := L.lift (1, 1) pfD.
  Example pfD_lift : sameW liftD
    (mkW [o 1 1; o 2 1; o 3 1; o 5 1; dj dA 0; dj dA 1; bot 1]
       [(o 1 1, wat (R.Name.Disjunct dA) [R.Version.Idx 0; R.Version.Idx 1]);
        (dj dA 0, wat (R.Name.Orig 5) [R.Version.Orig 1]);
        (dj dA 1, wat (R.Name.Orig 3) [R.Version.Orig 1]); ph 1]
       (o 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_core :
    coreOK pfD [o 1 1; dj dA 0; o 5 1; bot 2; bot 3] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_w : wOK liftD [o 1 1; dj dA 0; o 5 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_w_2 : wOK liftD [o 1 1; dj dA 0; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_encode : sameC (S.encodeW liftD (wS [o 1 1; dj dA 0; o 5 1]))
    (cS [o 1 1; dj dA 0; o 5 1; bot 2; bot 3]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pfD_decode : sameWS
    (S.decodeW liftD (cS [o 1 1; dj dA 0; o 5 1; bot 2; bot 3]))
    (wS [o 1 1; dj dA 0; o 5 1]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (pA), (pB) The first design's pair.  The root (1,1) needs 5 at 1 or
     2; (5,1) needs (2,1) and (5,2) needs (3,1); in pA it is (3,1) that
     needs (4,1), which is not real, and in pB (2,1).  Only 4 has an
     absent package.  The lift recognises it, and holds a placeholder for
     each of 1, 2, 3 and 5, so the encoding pads 4 alone.  It never
     decides which branch is dead: W's own semantics do. *)
  Definition pEdges (dead : nat) :=
    [(o 1 1, (R.Name.Orig 5, cvs [R.Version.Orig 1; R.Version.Orig 2]));
     (o 5 1, (R.Name.Orig 2, cvs [R.Version.Orig 1]));
     (o 5 2, (R.Name.Orig 3, cvs [R.Version.Orig 1]));
     (o dead 1, (R.Name.Orig 4, cvs [R.Version.Orig 1]))].
  Definition pA := mkCore [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 4]
    (pEdges 3) (o 1 1).
  Definition pB := mkCore [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 4]
    (pEdges 2) (o 1 1).
  Definition wEdges (dead : nat) :=
    [(o 1 1, wat (R.Name.Orig 5) [R.Version.Orig 1; R.Version.Orig 2]);
     (o 5 1, wat (R.Name.Orig 2) [R.Version.Orig 1]);
     (o 5 2, wat (R.Name.Orig 3) [R.Version.Orig 1]);
     (o dead 1, wat (R.Name.Orig 4) [R.Version.Orig 1]);
     ph 1; ph 2; ph 3; ph 5].
  Definition liftPA := L.lift (1, 1) pA.
  Definition liftPB := L.lift (1, 1) pB.
  Example pA_lift : sameW liftPA
    (mkW [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 1; bot 2; bot 3; bot 5]
       (wEdges 3) (o 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_lift : sameW liftPB
    (mkW [o 1 1; o 5 1; o 5 2; o 2 1; o 3 1; bot 1; bot 2; bot 3; bot 5]
       (wEdges 2) (o 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_core : coreOK pA [o 1 1; o 5 1; o 2 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_core_3 : coreOK pA [o 1 1; o 5 2; o 3 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_core : coreOK pB [o 1 1; o 5 2; o 3 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_core_2 : coreOK pB [o 1 1; o 5 1; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_w : wOK liftPA [o 1 1; o 5 1; o 2 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_w_3 : wOK liftPA [o 1 1; o 5 2; o 3 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_w : wOK liftPB [o 1 1; o 5 2; o 3 1] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_w_2 : wOK liftPB [o 1 1; o 5 1; o 2 1] = false.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_encode :
    sameC (S.encodeW liftPA (wS [o 1 1; o 5 1; o 2 1]))
      (cS [o 1 1; o 5 1; o 2 1; bot 4]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_encode_core :
    coreOK pA [o 1 1; o 5 1; o 2 1; bot 4] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_encode :
    sameC (S.encodeW liftPB (wS [o 1 1; o 5 2; o 3 1]))
      (cS [o 1 1; o 5 2; o 3 1; bot 4]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pB_encode_core :
    coreOK pB [o 1 1; o 5 2; o 3 1; bot 4] = true.
  Proof. vm_compute; reflexivity. Qed.
  Example pA_decode :
    sameWS (S.decodeW liftPA (cS [o 1 1; o 5 1; o 2 1; bot 4]))
      (wS [o 1 1; o 5 1; o 2 1]) = true.
  Proof. vm_compute; reflexivity. Qed.
End Examples.
