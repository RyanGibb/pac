From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Concurrent PeerDependency
  CarryPeerDependency.
Import ListNotations.

Module StructuralCarryPeerDependency (N V G : UsualOrderedType).
  Module S := CarryPeerDependency N V G.
  Import S.
  Import PD.Reduction.

  (* Carrying: a core package read by rd, an edge as itself.  Every edge
     goes to a core name, so none is recognised. *)
  Module SOvw := SetOps PD.Concurrent.Reduction.VersionOT VW C.VSet W.VSet.
  Definition carryVS (ws : C.VSet.t) : W.VSet.t := SOvw.map inr ws.

  Definition carryDep (rd : C.Package.t -> W.Package.t)
      (e : C.DependencyElt.t) : W.Source.DependencyElt.t :=
    (rd (fst e), (inr (fst (snd e)), carryVS (snd (snd e)))).

  Module SOcd := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.

  Definition carryWith (rd : C.Package.t -> W.Package.t) (I' : C.Inst) :
      W.Inst :=
    W.MkInst (SOcw.map rd (C.inst_real I'))
      (SOcd.map (carryDep rd) (C.inst_deps I')) W.PeerDependencyRel.empty
      granW (rd (C.inst_root I')).

  Definition carryAll (I' : C.Inst) : W.Inst := carryWith fromCore I'.

  Definition pkgEqb (p q : C.Package.t) : bool :=
    match C.Package.compare p q with Eq => true | _ => false end.

  Definition instEqb (A B : C.Inst) : bool :=
    C.PackageSet.equal (C.inst_real A) (C.inst_real B) &&
    C.DependencyRel.equal (C.inst_deps A) (C.inst_deps B) &&
    pkgEqb (C.inst_root A) (C.inst_root B).

  (* The lift recognises the core instance when it is the reduction of
     lift_0 of it, and then is that instance read in the wider names;
     otherwise it carries every package and edge as itself. *)
  Definition lift (x : PD.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    let J := Lifting.lift (fst x) (snd x) I' in
    if instEqb (reduce J) I' then embedW J else carryAll I'.

  Definition StructuralHyp (_ : PD.AsLift.LiftInput) (_ : C.Inst) : Prop :=
    True.
End StructuralCarryPeerDependency.

Module NatSC := StructuralCarryPeerDependency Nat_as_OT Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on the first design's pair. *)
Module Examples.
  Module SC := NatSC.
  Module S := NatSC.S.
  Module PD := S.PD.
  Module R := NatSC.S.PD.Reduction.
  Module C := R.Reduced.
  Module W := S.W.

  Definition g (v : nat) : nat := v.
  Definition gr (n v : nat) : C.Package.t :=
    (R.Name.Granular n (g v), R.Version.Orig v).
  Definition it (n v m u : nat) : C.Package.t :=
    (R.Name.Intermediate n v m, R.Version.Orig u).

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) ||
        match R.Version.compare (snd p) (snd q) with Eq => true | _ => false
        end) Sl) Sl.

  (* Peer Dependency's conditions in the wider names, likewise. *)
  Definition wpEq (p q : W.Package.t) : bool :=
    match W.Package.compare p q with Eq => true | _ => false end.
  Definition wnEq (a b : S.NW.t) : bool :=
    match S.NW.compare a b with Eq => true | _ => false end.
  Definition wvEq (a b : S.VW.t) : bool :=
    match S.VW.compare a b with Eq => true | _ => false end.
  Definition wgEq (a b : S.GW.t) : bool :=
    match S.GW.compare a b with Eq => true | _ => false end.
  Definition inW (p : W.Package.t) (l : list W.Package.t) : bool :=
    existsb (wpEq p) l.
  Definition inPiW (e : W.Package.t * W.Package.t)
      (l : list (W.Package.t * W.Package.t)) : bool :=
    existsb (fun f => wpEq (fst e) (fst f) && wpEq (snd e) (snd f)) l.

  Definition wOK (J : W.Inst) (Sl : list W.Package.t)
      (pil : list (W.Package.t * W.Package.t)) : bool :=
    let gJ := W.inst_gran J in
    let Dl := W.Source.DependencyRel.elements (W.inst_deps J) in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    inW (W.inst_root J) Sl &&
    forallb (fun '((p, (n, vs))) =>
        negb (inW p Sl) ||
        existsb (fun q => wnEq n (fst q) && W.VSet.mem (snd q) vs &&
                          inPiW (q, p) pil) Sl) Dl &&
    forallb (fun '((q, p)) => forallb (fun '((q', p')) =>
        negb (wnEq (fst q) (fst q') && wpEq p p') ||
        wvEq (snd q) (snd q')) pil) pil &&
    forallb (fun p => forallb (fun q =>
        negb (wnEq (fst p) (fst q)) || wvEq (snd p) (snd q) ||
        negb (wgEq (gJ (snd p)) (gJ (snd q)))) Sl) Sl &&
    forallb (fun '((q, p)) => inW q Sl && inW p Sl) pil &&
    forallb (fun '((p, (n, vs))) =>
        negb (inW p Sl) ||
        forallb (fun '((p', q)) =>
          negb (wpEq p' p) ||
          forallb (fun '((q', (n', us))) =>
             negb (wpEq q' q && wnEq n' n) ||
             forallb (fun '((mv, q'')) =>
                negb (wnEq (fst mv) n && wpEq q'' q &&
                      W.VSet.mem (snd mv) us) ||
                W.VSet.mem (snd mv) vs) pil) Dl) pil)
      (W.PeerDependencyRel.elements (W.inst_peers J)).

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.Source.DependencyRel.equal (W.inst_deps I) (W.inst_deps J) &&
    W.PeerDependencyRel.equal (W.inst_peers I) (W.inst_peers J) &&
    wpEq (W.inst_root I) (W.inst_root J).

  Definition vs (l : list nat) := PD.VSet.ofList l.
  Definition cvs (l : list nat) :=
    C.VSet.ofList (map R.Version.Orig l).

  Definition mkPD Rl Dl Pl r : PD.Inst :=
    PD.MkInst (PD.PackageSet.ofList Rl) (PD.Source.DependencyRel.ofList Dl)
      (PD.PeerDependencyRel.ofList Pl) g r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition lift r I' := SC.lift (g, r) I'.

  (* A core resolution and the lift's, through decode; and back, through
     encode. *)
  Definition decOK (J : W.Inst) (Sl : list C.Package.t) : bool :=
    wOK J (W.PackageSet.elements (S.decodeSetW J (C.PackageSet.ofList Sl)))
      (W.ParentRel.elements (S.decodeParW J (C.PackageSet.ofList Sl))).
  Definition encOK (I' : C.Inst) (J : W.Inst) (Sl : list W.Package.t)
      (pil : list (W.Package.t * W.Package.t)) : bool :=
    coreOK I' (C.PackageSet.elements
      (S.encodeW J (W.PackageSet.ofList Sl) (W.ParentRel.ofList pil))).

  (* (a) The reduction of a small instance: (1,1) needs 2 at {1,2} and 3 at
     {1,2}, and (2,1) peers on 3 at {1}.  The lift is the instance, read in
     the wider names.  Its resolution with (2,1) and (3,1) and the core's
     with their intermediates correspond; with (3,2) in place of (3,1),
     neither side has one. *)
  Definition pdA := mkPD [(1, 1); (2, 1); (2, 2); (3, 1); (3, 2)]
    [((1, 1), (2, vs [1; 2])); ((1, 1), (3, vs [1; 2]))]
    [((2, 1), (3, vs [1]))] (1, 1).
  Definition coreA := R.reduce pdA.
  Definition e := S.embedPkgW g.
  Example a_lift : sameW (lift (1, 1) coreA) (S.embedW pdA) = true.
  Proof. reflexivity. Qed.
  Example a_core :
    coreOK coreA [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1] = true.
  Proof. reflexivity. Qed.
  Example a_dec : decOK (lift (1, 1) coreA)
    [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1] = true.
  Proof. reflexivity. Qed.
  Example a_w : wOK (lift (1, 1) coreA) [e (1, 1); e (2, 1); e (3, 1)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example a_enc : encOK coreA (lift (1, 1) coreA)
    [e (1, 1); e (2, 1); e (3, 1)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example a_core_peer :
    coreOK coreA [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 2; gr 3 2] = false.
  Proof. reflexivity. Qed.
  Example a_w_peer : wOK (lift (1, 1) coreA) [e (1, 1); e (2, 1); e (3, 2)]
    [(e (2, 1), e (1, 1)); (e (3, 2), e (1, 1))] = false.
  Proof. reflexivity. Qed.

  (* (b) No intermediate, no edge: the reduction of the instance with the
     two packages and no dependency, so it is recognised. *)
  Definition coreB := mkCore [gr 1 1; gr 2 1] [] (gr 1 1).
  Example b_lift : sameW (lift (1, 1) coreB)
    (S.embedW (mkPD [(1, 1); (2, 1)] [] [] (1, 1))) = true.
  Proof. reflexivity. Qed.
  Example b_dec : decOK (lift (1, 1) coreB) [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.

  (* (K) No intermediate, and an edge the reduction never makes: (1,1)
     needs 2 at 1 directly.  The first statements could not carry it.  Now
     the lift carries it: the edge is a dependency on the core name, whose
     parent decode reads off the chosen package.  Both sides have
     {(1,1), (2,1)}, and neither has the root alone. *)
  Definition coreK :=
    mkCore [gr 1 1; gr 2 1] [(gr 1 1, (R.Name.Granular 2 1, cvs [1]))]
      (gr 1 1).
  Example K_lift : sameW (lift (1, 1) coreK) (SC.carryAll coreK) = true.
  Proof. reflexivity. Qed.
  Example K_core : coreOK coreK [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.
  Example K_core_root : coreOK coreK [gr 1 1] = false.
  Proof. reflexivity. Qed.
  Example K_dec : decOK (lift (1, 1) coreK) [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.
  Example K_w_root :
    wOK (lift (1, 1) coreK) [S.fromCore (gr 1 1)] [] = false.
  Proof. reflexivity. Qed.

  (* (K2) One package needs two granularity classes of one name: 2 at 1
     and 2 at 2 (the granularity is the identity).  Carried, they are two
     names in W, each with its own child. *)
  Definition coreK2 :=
    mkCore [gr 1 1; gr 2 1; gr 2 2]
      [(gr 1 1, (R.Name.Granular 2 1, cvs [1]));
       (gr 1 1, (R.Name.Granular 2 2, cvs [2]))] (gr 1 1).
  Example K2_core : coreOK coreK2 [gr 1 1; gr 2 1; gr 2 2] = true.
  Proof. reflexivity. Qed.
  Example K2_dec : decOK (lift (1, 1) coreK2) [gr 1 1; gr 2 1; gr 2 2] =
    true.
  Proof. reflexivity. Qed.
  Example K2_core_one : coreOK coreK2 [gr 1 1; gr 2 1] = false.
  Proof. reflexivity. Qed.

  (* (c) An intermediate the reduction never makes: (1,1) needs 2 at
     {1,2}, and the intermediate for 2 at 2 needs (9,9), which is not
     real.  Carried; both sides take 2 at 1 only. *)
  Definition coreC :=
    mkCore [gr 1 1; it 1 1 2 1; it 1 1 2 2; gr 2 1; gr 2 2]
      [(gr 1 1, (R.Name.Intermediate 1 1 2, cvs [1; 2]));
       (it 1 1 2 1, (R.Name.Granular 2 1, cvs [1]));
       (it 1 1 2 2, (R.Name.Granular 9 9, cvs [9]))] (gr 1 1).
  Example c_lift : sameW (lift (1, 1) coreC) (SC.carryAll coreC) = true.
  Proof. reflexivity. Qed.
  Example c_dec : decOK (lift (1, 1) coreC) [gr 1 1; it 1 1 2 1; gr 2 1] =
    true.
  Proof. reflexivity. Qed.
  Example c_core_2 : coreOK coreC [gr 1 1; it 1 1 2 2; gr 2 2] = false.
  Proof. reflexivity. Qed.
  Example c_w_2 : wOK (lift (1, 1) coreC)
    [S.fromCore (gr 1 1); S.fromCore (it 1 1 2 2); S.fromCore (gr 2 2)]
    [(S.fromCore (it 1 1 2 2), S.fromCore (gr 1 1));
     (S.fromCore (gr 2 2), S.fromCore (it 1 1 2 2))] = false.
  Proof. reflexivity. Qed.

  (* (pA), (pB) The first design's pair: a peer edge that one parent has
     and another lacks, the other parent dead.  Carried, so which parent
     is dead is never decided: pA's resolution is a resolution of its lift
     and pB's of its lift. *)
  Definition pReal := [gr 1 1; it 1 1 2 1; it 1 1 2 2; gr 2 1; gr 2 2;
    it 2 1 5 1; it 2 1 6 1; it 2 1 6 2; it 2 2 5 1; it 2 2 6 1; it 2 2 6 2;
    gr 5 1; gr 6 1; gr 6 2].
  Definition pEdges (dead : nat) :=
    [(gr 1 1, (R.Name.Intermediate 1 1 2, cvs [1; 2]));
     (it 1 1 2 1, (R.Name.Granular 2 1, cvs [1]));
     (it 1 1 2 2, (R.Name.Granular 2 2, cvs [2]));
     (gr 2 1, (R.Name.Intermediate 2 1 5, cvs [1]));
     (gr 2 1, (R.Name.Intermediate 2 1 6, cvs [1; 2]));
     (gr 2 2, (R.Name.Intermediate 2 2 5, cvs [1]));
     (gr 2 2, (R.Name.Intermediate 2 2 6, cvs [1; 2]));
     (it 2 1 5 1, (R.Name.Granular 5 1, cvs [1]));
     (it 2 1 6 1, (R.Name.Granular 6 1, cvs [1]));
     (it 2 1 6 2, (R.Name.Granular 6 2, cvs [2]));
     (it 2 2 5 1, (R.Name.Granular 5 1, cvs [1]));
     (it 2 2 6 1, (R.Name.Granular 6 1, cvs [1]));
     (it 2 2 6 2, (R.Name.Granular 6 2, cvs [2]));
     (it 2 1 5 1, (R.Name.Intermediate 2 1 6, cvs [1]));
     (gr 2 dead, (R.Name.Intermediate 2 dead 7, cvs [1]))].
  Definition pA := mkCore pReal (pEdges 2) (gr 1 1).
  Definition pB := mkCore pReal (pEdges 1) (gr 1 1).
  Definition resA :=
    [gr 1 1; it 1 1 2 1; gr 2 1; it 2 1 5 1; gr 5 1; it 2 1 6 1; gr 6 1].
  Definition resB :=
    [gr 1 1; it 1 1 2 2; gr 2 2; it 2 2 5 1; gr 5 1; it 2 2 6 2; gr 6 2].
  Example pA_lift : sameW (lift (1, 1) pA) (SC.carryAll pA) = true.
  Proof. reflexivity. Qed.
  Example pB_lift : sameW (lift (1, 1) pB) (SC.carryAll pB) = true.
  Proof. reflexivity. Qed.
  Example pA_core : coreOK pA resA = true.
  Proof. reflexivity. Qed.
  Example pA_dec : decOK (lift (1, 1) pA) resA = true.
  Proof. reflexivity. Qed.
  Example pB_core : coreOK pB resB = true.
  Proof. reflexivity. Qed.
  Example pB_dec : decOK (lift (1, 1) pB) resB = true.
  Proof. reflexivity. Qed.
  Example pA_core_B : coreOK pA resB = false.
  Proof. reflexivity. Qed.
  Example pA_w_B : wOK (lift (1, 1) pA)
    (W.PackageSet.elements (S.decodeSetW (lift (1, 1) pA)
       (C.PackageSet.ofList resB)))
    (W.ParentRel.elements (S.decodeParW (lift (1, 1) pA)
       (C.PackageSet.ofList resB))) = false.
  Proof. reflexivity. Qed.
End Examples.
