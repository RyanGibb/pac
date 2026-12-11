From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryPeerDependency.
Import ListNotations.

(* The lift on the reduction's output and on core instances it never
   produces, with the resolutions on both sides, through decode and
   encode. *)
Module PDExamples.
  Module SC := NatCarry.Lift.
  Module S := NatCarry.Codec.
  Module PD := NatCarry.PD.
  Module R := PD.Reduction.
  Module C := R.Reduced.
  Module W := S.Wide.

  Definition g (v : nat) : nat := v.
  Definition gr (n v : nat) : C.Package.t :=
    (R.ReducedN.Granular n (g v), R.ReducedV.Orig v).
  Definition it (n v m u : nat) : C.Package.t :=
    (R.ReducedN.Intermediate n v m, R.ReducedV.Orig u).

  Definition nameEq (n m : R.ReducedN.t) : bool :=
    match R.ReducedN.compare n m with Eq => true | _ => false end.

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
        match R.ReducedV.compare (snd p) (snd q) with Eq => true | _ => false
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
    C.VSet.ofList (map R.ReducedV.Orig l).

  Definition mkPD Rl Dl Pl r : PD.Inst :=
    PD.MkInst (PD.PackageSet.ofList Rl) (PD.Source.DependencyRel.ofList Dl)
      (PD.PeerDependencyRel.ofList Pl) g r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition lift I' := SC.lift g I'.

  (* A core resolution and the lift's, through decode; and back, through
     encode. *)
  Definition decOK (J : W.Inst) (Sl : list C.Package.t) : bool :=
    wOK J (W.PackageSet.elements (S.decodeSetW J (C.PackageSet.ofList Sl)))
      (W.ParentRel.elements (S.decodeParW J (C.PackageSet.ofList Sl))).
  Definition encOK (I' : C.Inst) (J : W.Inst) (Sl : list W.Package.t)
      (pil : list (W.Package.t * W.Package.t)) : bool :=
    coreOK I' (C.PackageSet.elements
      (S.encodeW' J (W.PackageSet.ofList Sl) (W.ParentRel.ofList pil))).

  (* (a) The reduction of a small instance: (1,1) needs 2 at {1,2} and 3 at
     {1,2}, and (2,1) peers on 3 at {1}.  The lift is the instance, read in
     the wider names.  Its resolution with (2,1) and (3,1) and the core's
     with their intermediates correspond; with (3,2) in place of (3,1),
     neither side has one. *)
  Definition pdA := mkPD [(1, 1); (2, 1); (2, 2); (3, 1); (3, 2)]
    [((1, 1), (2, vs [1; 2])); ((1, 1), (3, vs [1; 2]))]
    [((2, 1), (3, vs [1]))] (1, 1).
  Definition coreA := R.reduce pdA.
  Definition e := S.embedPkgW.
  Example a_lift : sameW (lift coreA) (S.embedW pdA) = true.
  Proof. reflexivity. Qed.
  Example a_core :
    coreOK coreA [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1] = true.
  Proof. reflexivity. Qed.
  Example a_dec : decOK (lift coreA)
    [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1] = true.
  Proof. reflexivity. Qed.
  Example a_w : wOK (lift coreA) [e (1, 1); e (2, 1); e (3, 1)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example a_enc : encOK coreA (lift coreA)
    [e (1, 1); e (2, 1); e (3, 1)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example a_core_peer :
    coreOK coreA [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 2; gr 3 2] = false.
  Proof. reflexivity. Qed.
  Example a_w_peer : wOK (lift coreA) [e (1, 1); e (2, 1); e (3, 2)]
    [(e (2, 1), e (1, 1)); (e (3, 2), e (1, 1))] = false.
  Proof. reflexivity. Qed.

  (* (b) No intermediate, no edge: the reduction of the instance with the
     two packages and no dependency, so it is recognised. *)
  Definition coreB := mkCore [gr 1 1; gr 2 1] [] (gr 1 1).
  Example b_dec : decOK (lift coreB) [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.

  (* (K) No intermediate, and an edge the reduction never makes: (1,1)
     needs 2 at 1 directly.  Name 1 stays recognised; the edge is carried
     as a dependency on the core name, whose parent decode reads off the
     chosen package.  Both sides have {(1,1), (2,1)}, and neither has the
     root alone. *)
  Definition coreK :=
    mkCore [gr 1 1; gr 2 1] [(gr 1 1, (R.ReducedN.Granular 2 1, cvs [1]))]
      (gr 1 1).
  Example K_core : coreOK coreK [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.
  Example K_core_root : coreOK coreK [gr 1 1] = false.
  Proof. reflexivity. Qed.
  Example K_dec : decOK (lift coreK) [gr 1 1; gr 2 1] = true.
  Proof. reflexivity. Qed.
  Example K_w_root :
    wOK (lift coreK) [e (1, 1)] [] = false.
  Proof. reflexivity. Qed.

  (* (K2) One package needs two granularity classes of one name: 2 at 1
     and 2 at 2 (the granularity is the identity).  Carried, they are two
     names in W, each with its own child. *)
  Definition coreK2 :=
    mkCore [gr 1 1; gr 2 1; gr 2 2]
      [(gr 1 1, (R.ReducedN.Granular 2 1, cvs [1]));
       (gr 1 1, (R.ReducedN.Granular 2 2, cvs [2]))] (gr 1 1).
  Example K2_core : coreOK coreK2 [gr 1 1; gr 2 1; gr 2 2] = true.
  Proof. reflexivity. Qed.
  Example K2_dec : decOK (lift coreK2) [gr 1 1; gr 2 1; gr 2 2] =
    true.
  Proof. reflexivity. Qed.
  Example K2_core_one : coreOK coreK2 [gr 1 1; gr 2 1] = false.
  Proof. reflexivity. Qed.

  (* (c) An intermediate the reduction never makes: (1,1) needs 2 at
     {1,2}, and the intermediate for 2 at 2 needs (9,9), which is not
     real.  The dependency is carried; both sides take 2 at 1 only. *)
  Definition coreC :=
    mkCore [gr 1 1; it 1 1 2 1; it 1 1 2 2; gr 2 1; gr 2 2]
      [(gr 1 1, (R.ReducedN.Intermediate 1 1 2, cvs [1; 2]));
       (it 1 1 2 1, (R.ReducedN.Granular 2 1, cvs [1]));
       (it 1 1 2 2, (R.ReducedN.Granular 9 9, cvs [9]))] (gr 1 1).
  Example c_dec : decOK (lift coreC) [gr 1 1; it 1 1 2 1; gr 2 1] =
    true.
  Proof. reflexivity. Qed.
  Example c_core_2 : coreOK coreC [gr 1 1; it 1 1 2 2; gr 2 2] = false.
  Proof. reflexivity. Qed.
  Example c_w_2 : wOK (lift coreC)
    [e (1, 1); S.fromCore (it 1 1 2 2); S.fromCore (gr 2 2)]
    [(S.fromCore (it 1 1 2 2), e (1, 1));
     (S.fromCore (gr 2 2), S.fromCore (it 1 1 2 2))] = false.
  Proof. reflexivity. Qed.

  (* (pA), (pB) A peer edge that one parent has and another lacks, the
     other parent dead.  pA's resolution is a resolution of its lift, and
     pB's of its lift. *)
  Definition pReal := [gr 1 1; it 1 1 2 1; it 1 1 2 2; gr 2 1; gr 2 2;
    it 2 1 5 1; it 2 1 6 1; it 2 1 6 2; it 2 2 5 1; it 2 2 6 1; it 2 2 6 2;
    gr 5 1; gr 6 1; gr 6 2].
  Definition pEdges (dead : nat) :=
    [(gr 1 1, (R.ReducedN.Intermediate 1 1 2, cvs [1; 2]));
     (it 1 1 2 1, (R.ReducedN.Granular 2 1, cvs [1]));
     (it 1 1 2 2, (R.ReducedN.Granular 2 2, cvs [2]));
     (gr 2 1, (R.ReducedN.Intermediate 2 1 5, cvs [1]));
     (gr 2 1, (R.ReducedN.Intermediate 2 1 6, cvs [1; 2]));
     (gr 2 2, (R.ReducedN.Intermediate 2 2 5, cvs [1]));
     (gr 2 2, (R.ReducedN.Intermediate 2 2 6, cvs [1; 2]));
     (it 2 1 5 1, (R.ReducedN.Granular 5 1, cvs [1]));
     (it 2 1 6 1, (R.ReducedN.Granular 6 1, cvs [1]));
     (it 2 1 6 2, (R.ReducedN.Granular 6 2, cvs [2]));
     (it 2 2 5 1, (R.ReducedN.Granular 5 1, cvs [1]));
     (it 2 2 6 1, (R.ReducedN.Granular 6 1, cvs [1]));
     (it 2 2 6 2, (R.ReducedN.Granular 6 2, cvs [2]));
     (it 2 1 5 1, (R.ReducedN.Intermediate 2 1 6, cvs [1]));
     (gr 2 dead, (R.ReducedN.Intermediate 2 dead 7, cvs [1]))].
  Definition pA := mkCore pReal (pEdges 2) (gr 1 1).
  Definition pB := mkCore pReal (pEdges 1) (gr 1 1).
  Definition resA :=
    [gr 1 1; it 1 1 2 1; gr 2 1; it 2 1 5 1; gr 5 1; it 2 1 6 1; gr 6 1].
  Definition resB :=
    [gr 1 1; it 1 1 2 2; gr 2 2; it 2 2 5 1; gr 5 1; it 2 2 6 2; gr 6 2].
  Example pA_core : coreOK pA resA = true.
  Proof. reflexivity. Qed.
  Example pA_dec : decOK (lift pA) resA = true.
  Proof. reflexivity. Qed.
  Example pB_core : coreOK pB resB = true.
  Proof. reflexivity. Qed.
  Example pB_dec : decOK (lift pB) resB = true.
  Proof. reflexivity. Qed.
  Example pA_core_B : coreOK pA resB = false.
  Proof. reflexivity. Qed.
  Example pA_w_B : wOK (lift pA)
    (W.PackageSet.elements (S.decodeSetW (lift pA)
       (C.PackageSet.ofList resB)))
    (W.ParentRel.elements (S.decodeParW (lift pA)
       (C.PackageSet.ofList resB))) = false.
  Proof. reflexivity. Qed.

  (* (F) The reduction of (a) with one foreign edge, from (1,1) to (9,9).
     The lift carries only that edge and (9,9). *)
  Definition coreF :=
    C.MkInst (C.PackageSet.add (gr 9 9) (C.inst_real coreA))
      (C.DependencyRel.add (gr 1 1, (R.ReducedN.Granular 9 9, cvs [9]))
         (C.inst_deps coreA)) (gr 1 1).
  Definition liftF : W.Inst :=
    let J := S.embedW pdA in
    W.MkInst (W.PackageSet.add (S.fromCore (gr 9 9)) (W.inst_real J))
      (W.Source.DependencyRel.add
         (e (1, 1), (S.NW.Carried (R.ReducedN.Granular 9 9),
                     SC.carryVS (cvs [9])))
         (W.inst_deps J))
      (W.inst_peers J) (S.granW g) (W.inst_root J).
  Example F_lift : sameW (lift coreF) liftF = true.
  Proof. reflexivity. Qed.
  Definition resF :=
    [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1; gr 9 9].
  Example F_core : coreOK coreF resF = true.
  Proof. reflexivity. Qed.
  Example F_dec : decOK (lift coreF) resF = true.
  Proof. reflexivity. Qed.
  Example F_w : wOK (lift coreF)
    [e (1, 1); e (2, 1); e (3, 1); S.fromCore (gr 9 9)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1));
     (S.fromCore (gr 9 9), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example F_enc : encOK coreF (lift coreF)
    [e (1, 1); e (2, 1); e (3, 1); S.fromCore (gr 9 9)]
    [(e (2, 1), e (1, 1)); (e (3, 1), e (1, 1));
     (S.fromCore (gr 9 9), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example F_core_peer : coreOK coreF
    [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 2; gr 3 2; gr 9 9] = false.
  Proof. reflexivity. Qed.
  Example F_w_peer : wOK (lift coreF)
    [e (1, 1); e (2, 1); e (3, 2); S.fromCore (gr 9 9)]
    [(e (2, 1), e (1, 1)); (e (3, 2), e (1, 1));
     (S.fromCore (gr 9 9), e (1, 1))] = false.
  Proof. reflexivity. Qed.

  (* (M) Two parents, (1,1) and (4,1), need 2 at {1} and 3, and (2,1)
     peers on 3 at {1}.  Each parent also has an intermediate of 2 at 3,
     which its dependency on 2 does not admit, with a peer edge on 3: at
     {1} for (1,1) and at {1,2} for (4,1).  No parent takes 2 at 3, so
     both are recognised, and (2,3) gets two peer dependencies on 3; the
     core stays functional in name.  Merged, (2,3) has one, at {1}, and a
     resolution still decodes to one of the merged lift. *)
  Definition pdM := mkPD [(1, 1); (4, 1); (2, 1); (3, 1); (3, 2)]
    [((1, 1), (2, vs [1])); ((1, 1), (3, vs [1; 2]));
     ((4, 1), (2, vs [1])); ((4, 1), (3, vs [1; 2]))]
    [((2, 1), (3, vs [1]))] (1, 1).
  Definition coreM :=
    let I' := R.reduce pdM in
    C.MkInst
      (C.PackageSet.add (it 1 1 2 3)
         (C.PackageSet.add (it 4 1 2 3) (C.inst_real I')))
      (C.DependencyRel.add
       (it 1 1 2 3, (R.ReducedN.Intermediate 1 1 3, cvs [1]))
         (C.DependencyRel.add
            (it 4 1 2 3, (R.ReducedN.Intermediate 4 1 3, cvs [1; 2]))
            (C.inst_deps I')))
      (C.inst_root I').
  Example M_lift :
    W.PeerDependencyRel.equal (W.inst_peers (lift coreM))
      (W.PeerDependencyRel.ofList
         [(e (2, 1), (S.NW.Orig 3, SC.recVS (cvs [1])));
          (e (2, 3), (S.NW.Orig 3, SC.recVS (cvs [1])));
          (e (2, 3), (S.NW.Orig 3, SC.recVS (cvs [1; 2])))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example M_merged :
    W.PeerDependencyRel.equal (W.inst_peers (W.Merge.merge (lift coreM)))
      (W.PeerDependencyRel.ofList
         [(e (2, 1), (S.NW.Orig 3, SC.recVS (cvs [1])));
          (e (2, 3), (S.NW.Orig 3, SC.recVS (cvs [1])))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Definition resM := [gr 1 1; it 1 1 2 1; gr 2 1; it 1 1 3 1; gr 3 1].
  Example M_core : coreOK coreM resM = true.
  Proof. vm_compute; reflexivity. Qed.
  Example M_dec : decOK (W.Merge.merge (lift coreM)) resM = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (O) Another ecosystem's name, entering through Orig: (1,1) needs
     Orig 5 at 3 or 4.  The lift carries the name and its edge; both
     sides take one version of it, never both. *)
  Definition o5 (v : nat) : C.Package.t :=
    (R.ReducedN.Orig 5, R.ReducedV.Orig v).
  Definition coreO :=
    mkCore [gr 1 1; o5 3; o5 4] [(gr 1 1, (R.ReducedN.Orig 5, cvs [3; 4]))]
      (gr 1 1).
  Example O_core : coreOK coreO [gr 1 1; o5 3] = true.
  Proof. reflexivity. Qed.
  Example O_core_both : coreOK coreO [gr 1 1; o5 3; o5 4] = false.
  Proof. reflexivity. Qed.
  Example O_dec : decOK (lift coreO) [gr 1 1; o5 3] = true.
  Proof. reflexivity. Qed.
  Example O_w : wOK (lift coreO) [e (1, 1); S.fromCore (o5 3)]
    [(S.fromCore (o5 3), e (1, 1))] = true.
  Proof. reflexivity. Qed.
  Example O_w_both :
    wOK (lift coreO) [e (1, 1); S.fromCore (o5 3); S.fromCore (o5 4)]
      [(S.fromCore (o5 3), e (1, 1)); (S.fromCore (o5 4), e (1, 1))]
    = false.
  Proof. reflexivity. Qed.
  Example O_enc : encOK coreO (lift coreO) [e (1, 1); S.fromCore (o5 3)]
    [(S.fromCore (o5 3), e (1, 1))] = true.
  Proof. reflexivity. Qed.
End PDExamples.
