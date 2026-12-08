From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Concurrent CarryConcurrent.
Import ListNotations.

Module StructuralCarryConcurrent (N V G : UsualOrderedType).
  Module S := CarryConcurrent N V G.
  Import S.
  Import S.CN.Reduction.
  Module KEqb := UOTEqb NameOT.
  Module WEqb := UOTEqb VersionOT.

  (* Equality of core packages by components: PairUOT's eq_dec rewrites
     with an opaque proof, and would not reduce under reflexivity. *)
  Definition qeqb (p q : C.Package.t) : bool :=
    KEqb.eqb (fst p) (fst q) && WEqb.eqb (snd p) (snd q).

  (* The slot an edge from q takes for an original name: a granular name at
     its granularity, or q's own intermediate.  A Concurrent package has
     one parent version per name, so an original name is read as original
     only where each source fills one slot for it. *)
  Definition slotOf (q : C.Package.t) (k : Name.t) :
      option (N.t * option G.t) :=
    match k with
    | Name.Granular m w => Some (m, Some w)
    | Name.Intermediate n v m =>
        match q with
        | (Name.Granular n' _, Version.Orig v') =>
            if NEqb.eqb n n' && VEqb.eqb v v' then Some (m, None) else None
        | _ => None
        end
    end.

  Definition slotEqb (a b : option G.t) : bool :=
    match a, b with
    | Some w, Some w' => granEqb w w'
    | None, None => true
    | _, _ => false
    end.

  (* An original name m is read as original when no real granular package
     of m has a granularity as version, and every source fills one slot
     for m. *)
  Definition recName (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (m : N.t) : bool :=
    C.PackageSet.for_all (fun q =>
        match q with
        | (Name.Granular m' _, Version.Gran _) => negb (NEqb.eqb m' m)
        | _ => true
        end) R' &&
    C.DependencyRel.for_all (fun e1 => C.DependencyRel.for_all (fun e2 =>
        negb (qeqb (fst e1) (fst e2)) ||
        match slotOf (fst e1) (fst (snd e1)),
              slotOf (fst e2) (fst (snd e2)) with
        | Some (m1, s1), Some (m2, s2) =>
            negb (NEqb.eqb m1 m && NEqb.eqb m2 m) || slotEqb s1 s2
        | _, _ => true
        end) D') D'.

  Definition intoInt (n : N.t) (v : V.t) (m : N.t) (e : C.DependencyElt.t) :
      bool :=
    KEqb.eqb (fst (snd e)) (Name.Intermediate n v m).

  Definition fromIntAt (n : N.t) (v : V.t) (m : N.t) (w : G.t)
      (e : C.DependencyElt.t) : bool :=
    qeqb (fst e) (Name.Intermediate n v m, Version.Gran w).

  Definition ownSrc (n : N.t) (v : V.t) (q : C.Package.t) : bool :=
    match q with
    | (Name.Granular n' _, Version.Orig v') => NEqb.eqb n n' && VEqb.eqb v v'
    | _ => false
    end.

  (* The intermediate at w can meet every edge into its name. *)
  Definition admW (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (n : N.t) (v : V.t) (m : N.t) (w : G.t) : bool :=
    C.PackageSet.mem (Name.Intermediate n v m, Version.Gran w) R' &&
    C.DependencyRel.for_all (fun e =>
        negb (intoInt n v m e) || C.VSet.mem (Version.Gran w) (snd (snd e)))
      D'.

  Module SOvw := SetOps VersionOT VW C.VSet W.VSet.
  Module SOtw := SetOps C.DependencyElt VW C.DependencyRel W.VSet.

  Definition origsAt (w : G.t) (ws : C.VSet.t) : W.VSet.t :=
    SOvw.filterMap (fun y =>
        match y with
        | Version.Orig u => Some (inl (u, w))
        | Version.Gran _ => None
        end) ws.

  Definition carriedVS (ws : C.VSet.t) : W.VSet.t := SOvw.map inr ws.

  (* The versions the intermediates of (n, v, m) carry: u at w, when the
     intermediate at w is admissible and every edge from it admits u. *)
  Definition fanVS (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (n : N.t) (v : V.t) (m : N.t) : W.VSet.t :=
    W.VSet.filter (fun y =>
        match y with
        | inl (u, w) =>
            admW R' D' n v m w &&
            C.DependencyRel.for_all (fun e =>
                negb (fromIntAt n v m w e) ||
                C.VSet.mem (Version.Orig u) (snd (snd e))) D'
        | inr _ => false
        end)
      (SOtw.unionMap (fun e =>
          match fst e with
          | (Name.Intermediate n' v' m', Version.Gran w) =>
              if NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
              then origsAt w (snd (snd e)) else W.VSet.empty
          | _ => W.VSet.empty
          end) D').

  (* The intermediates of (n, v, m) are read as the reduction's: n and m
     are read as original; every edge into them is from one package of
     (n, v); none has an original version; each admissible one has edges,
     all to its granular name of m; none is the root; and the versions
     they carry have two granularities, so the dependency is split. *)
  Definition recInt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (n : N.t) (v : V.t) (m : N.t) : bool :=
    recName R' D' n && recName R' D' m &&
    C.DependencyRel.exists_ (intoInt n v m) D' &&
    C.DependencyRel.for_all (fun e1 => C.DependencyRel.for_all (fun e2 =>
        negb (intoInt n v m e1 && intoInt n v m e2) ||
        (qeqb (fst e1) (fst e2) && ownSrc n v (fst e1))) D') D' &&
    C.PackageSet.for_all (fun q =>
        match q with
        | (Name.Intermediate n' v' m', Version.Orig _) =>
            negb (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m')
        | (Name.Intermediate n' v' m', Version.Gran w) =>
            negb (NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m' &&
                  admW R' D' n v m w) ||
            (C.DependencyRel.exists_ (fromIntAt n v m w) D' &&
             C.DependencyRel.for_all (fun e =>
                 negb (fromIntAt n v m w e) ||
                 KEqb.eqb (fst (snd e)) (Name.Granular m w)) D')
        | _ => true
        end) R' &&
    negb (KEqb.eqb (fst r') (Name.Intermediate n v m)) &&
    W.Reduction.isSplitb granW (fanVS R' D' n v m).

  Definition readPkg (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (q : C.Package.t) : W.Package.t :=
    match q with
    | (Name.Granular n w, Version.Orig v) =>
        if recName R' D' n then origW n v w else fromCore q
    | _ => fromCore q
    end.

  Definition isRecInt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (q : C.Package.t) : bool :=
    match fst q with
    | Name.Intermediate n v m => recInt R' D' r' n v m
    | Name.Granular _ _ => false
    end.

  Definition readOpt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (q : C.Package.t) : option W.Package.t :=
    if isRecInt R' D' r' q then None else Some (readPkg R' D' q).

  Definition tgtW (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (k : Name.t) (ws : C.VSet.t) : NW.t * W.VSet.t :=
    match k with
    | Name.Granular m w =>
        if recName R' D' m then (inl m, origsAt w ws)
        else (inr k, carriedVS ws)
    | Name.Intermediate n v m =>
        if recInt R' D' r' n v m then (inl m, fanVS R' D' n v m)
        else if C.VSet.is_empty ws then (inl m, W.VSet.empty)
        else (inr k, carriedVS ws)
    end.

  Definition liftDep (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (e : C.DependencyElt.t) :
      option W.Source.DependencyElt.t :=
    if isRecInt R' D' r' (fst e) then None
    else Some (readPkg R' D' (fst e),
               tgtW R' D' r' (fst (snd e)) (snd (snd e))).

  Module SOdw := SetOps C.DependencyElt W.Source.DependencyElt C.DependencyRel
    W.Source.DependencyRel.

  Definition liftAt (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) : W.Inst :=
    W.MkInst (SOcw.filterMap (readOpt R' D' r') R')
      (SOdw.filterMap (liftDep R' D' r') D') granW (readPkg R' D' r').

  (* The input is not needed: the root is the core root, read. *)
  Definition lift (_ : CN.AsLift.LiftInput) (I' : C.Inst) : W.Inst :=
    liftAt (C.inst_real I') (C.inst_deps I') (C.inst_root I').
End StructuralCarryConcurrent.

Module NatCarry := StructuralCarryConcurrent Nat_as_OT Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on the first design's instance outside its
   StructuralHyp. *)
Module Examples.
  Module T := NatCarry.
  Module S := T.S.
  Module CN := S.CN.
  Module R := CN.Reduction.
  Module C := R.Reduced.
  Module W := S.W.

  Definition g (v : nat) : nat := v / 10.

  Definition e (n v : nat) : C.Package.t := R.embedPkg g (n, v).
  Definition i (n v m w : nat) : C.Package.t :=
    (R.Name.Intermediate n v m, R.Version.Gran w).
  Definition gn (m w : nat) : R.Name.t := R.Name.Granular m w.
  Definition orv (l : list nat) : C.VSet.t :=
    C.VSet.ofList (map R.Version.Orig l).
  Definition grv (l : list nat) : C.VSet.t :=
    C.VSet.ofList (map R.Version.Gran l).
  Definition sv (l : list nat) : CN.VSet.t := CN.VSet.ofList l.

  (* W packages and version sets. *)
  Definition o (n v w : nat) : W.Package.t := S.origW n v w.
  Definition cr (q : C.Package.t) : W.Package.t := S.fromCore q.
  Definition ov (l : list (nat * nat)) : W.VSet.t :=
    W.VSet.ofList (map inl l).
  Definition cv (l : list R.Version.t) : W.VSet.t := W.VSet.ofList (map inr l).

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : R.Version.t) : bool :=
    match R.Version.compare v w with Eq => true | _ => false end.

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

  Definition wNameEq (n m : S.NW.t) : bool :=
    match S.NW.compare n m with Eq => true | _ => false end.
  Definition wVerEq (v w : S.VW.t) : bool :=
    match S.VW.compare v w with Eq => true | _ => false end.
  Definition wPkgEq (p q : W.Package.t) : bool :=
    wNameEq (fst p) (fst q) && wVerEq (snd p) (snd q).
  Definition granEq (a b : S.GW.t) : bool :=
    match S.GW.compare a b with Eq => true | _ => false end.

  (* Concurrent's resolution conditions on W, by membership alone. *)
  Definition wOK (J : W.Inst) (Sl : list W.Package.t)
      (Pl : list (W.Package.t * W.Package.t)) : bool :=
    let SS := W.PackageSet.ofList Sl in
    let PP := W.ParentRel.ofList Pl in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    W.PackageSet.mem (W.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) ||
        existsb (fun q => wNameEq n (fst q) && W.VSet.mem (snd q) vs &&
                  W.ParentRel.mem (q, p) PP) Sl)
      (W.Source.DependencyRel.elements (W.inst_deps J)) &&
    forallb (fun c => forallb (fun c' =>
        negb (wNameEq (fst (fst c)) (fst (fst c')) && wPkgEq (snd c) (snd c'))
        || wVerEq (snd (fst c)) (snd (fst c'))) Pl) Pl &&
    forallb (fun p => forallb (fun q =>
        negb (wNameEq (fst p) (fst q)) || wVerEq (snd p) (snd q) ||
        negb (granEq (W.inst_gran J (snd p)) (W.inst_gran J (snd q))))
      Sl) Sl &&
    forallb (fun c => W.PackageSet.mem (fst c) SS &&
                      W.PackageSet.mem (snd c) SS) Pl.

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.Source.DependencyRel.equal (W.inst_deps I) (W.inst_deps J) &&
    wPkgEq (W.inst_root I) (W.inst_root J).

  Definition mkConc Rl Dl r : CN.Inst :=
    CN.MkInst (CN.PackageSet.ofList Rl) (CN.Source.DependencyRel.ofList Dl)
      g r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.Source.DependencyRel.ofList Dl)
      S.granW r.

  Definition encodeL (J : W.Inst) Sl Pl : list C.Package.t :=
    C.PackageSet.elements
      (S.encodeW J (W.PackageSet.ofList Sl) (W.ParentRel.ofList Pl)).
  Definition decodeOK (J : W.Inst) (Sl' : list C.Package.t) Sl Pl : bool :=
    W.PackageSet.equal (S.decodeSetW J (C.PackageSet.ofList Sl'))
      (W.PackageSet.ofList Sl) &&
    W.ParentRel.equal (S.decodeParW J (C.PackageSet.ofList Sl'))
      (W.ParentRel.ofList Pl).

  Definition L (I' : C.Inst) : W.Inst := T.lift (g, (0, 0)) I'.

  (* (a) A reduction: (1,10) needs 2 at 10 or 20, of two granularities,
     so through intermediates.  The lift is the embedding.  Each side has
     a resolution per branch; the cross one is excluded on both. *)
  Definition Ia := mkConc [(1, 10); (2, 10); (2, 20)]
    [((1, 10), (2, sv [10; 20]))] (1, 10).
  Definition A := R.reduce Ia.
  Example a_lift : sameW (L A) (S.embedW Ia) = true.
  Proof. reflexivity. Qed.
  Example a_w_10 :
    wOK (L A) [o 1 10 1; o 2 10 1] [(o 2 10 1, o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example a_w_both : wOK (L A) [o 1 10 1; o 2 10 1; o 2 20 2]
    [(o 2 10 1, o 1 10 1); (o 2 20 2, o 1 10 1)] = false.
  Proof. reflexivity. Qed.
  Example a_core_10 : coreOK A [e 1 10; i 1 10 2 1; e 2 10] = true.
  Proof. reflexivity. Qed.
  Example a_core_cross : coreOK A [e 1 10; i 1 10 2 1; e 2 20] = false.
  Proof. reflexivity. Qed.
  Example a_encode : encodeL (L A) [o 1 10 1; o 2 10 1]
    [(o 2 10 1, o 1 10 1)] = C.PackageSet.elements
      (C.PackageSet.ofList [e 1 10; i 1 10 2 1; e 2 10]).
  Proof. reflexivity. Qed.
  Example a_decode : decodeOK (L A) [e 1 10; i 1 10 2 1; e 2 10]
    [o 1 10 1; o 2 10 1] [(o 2 10 1, o 1 10 1)] = true.
  Proof. reflexivity. Qed.

  (* (b) No intermediate: (1,10) needs granular name (2, 2) at 20 or 30.
     Both names are read as original; 30 keeps granularity 2 in W.  Both
     sides have {(1,10), (2,20)}. *)
  Definition B := mkCore [e 1 10; e 2 20]
    [(e 1 10, (gn 2 2, orv [20; 30]))] (e 1 10).
  Example b_lift : sameW (L B)
    (mkW [o 1 10 1; o 2 20 2]
       [(o 1 10 1, (inl 2, ov [(20, 2); (30, 2)]))] (o 1 10 1)) = true.
  Proof. reflexivity. Qed.
  Example b_core : coreOK B [e 1 10; e 2 20] = true.
  Proof. reflexivity. Qed.
  Example b_w : wOK (L B) [o 1 10 1; o 2 20 2] [(o 2 20 2, o 1 10 1)]
    = true.
  Proof. reflexivity. Qed.
  Example b_decode : decodeOK (L B) [e 1 10; e 2 20]
    [o 1 10 1; o 2 20 2] [(o 2 20 2, o 1 10 1)] = true.
  Proof. reflexivity. Qed.

  (* (c) An intermediate with an extra edge: the one at granularity 1
     also admits only 11.  The intermediates are still read as the
     reduction's, and carry 11 at 1 and 20 at 2.  The core has
     {(1,10), i1, (2,11)}, not {(1,10), i1, (2,10)}; W the same. *)
  Definition Cc := mkCore
    [e 1 10; i 1 10 2 1; i 1 10 2 2; e 2 10; e 2 11; e 2 20]
    [(e 1 10, (R.Name.Intermediate 1 10 2, grv [1; 2]));
     (i 1 10 2 1, (gn 2 1, orv [10; 11]));
     (i 1 10 2 1, (gn 2 1, orv [11]));
     (i 1 10 2 2, (gn 2 2, orv [20]))] (e 1 10).
  Example c_lift : sameW (L Cc)
    (mkW [o 1 10 1; o 2 10 1; o 2 11 1; o 2 20 2]
       [(o 1 10 1, (inl 2, ov [(11, 1); (20, 2)]))] (o 1 10 1)) = true.
  Proof. reflexivity. Qed.
  Example c_core_11 : coreOK Cc [e 1 10; i 1 10 2 1; e 2 11] = true.
  Proof. reflexivity. Qed.
  Example c_core_10 : coreOK Cc [e 1 10; i 1 10 2 1; e 2 10] = false.
  Proof. reflexivity. Qed.
  Example c_w_11 :
    wOK (L Cc) [o 1 10 1; o 2 11 1] [(o 2 11 1, o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example c_w_10 :
    wOK (L Cc) [o 1 10 1; o 2 10 1] [(o 2 10 1, o 1 10 1)] = false.
  Proof. reflexivity. Qed.
  Example c_encode : encodeL (L Cc) [o 1 10 1; o 2 11 1]
    [(o 2 11 1, o 1 10 1)] = C.PackageSet.elements
      (C.PackageSet.ofList [e 1 10; i 1 10 2 1; e 2 11]).
  Proof. reflexivity. Qed.

  (* (d) Intermediates the reduction never makes: the one at
     granularity 2 has no edge, so choosing it needs no version of 2.
     They are carried, with the root's edge into them and their edges.
     The core has {(1,10), i2}; so does W, read back. *)
  Definition Dd := mkCore [e 1 10; i 1 10 2 1; i 1 10 2 2; e 2 10]
    [(e 1 10, (R.Name.Intermediate 1 10 2, grv [1; 2]));
     (i 1 10 2 1, (gn 2 1, orv [10]))] (e 1 10).
  Example d_lift : sameW (L Dd)
    (mkW [o 1 10 1; cr (i 1 10 2 1); cr (i 1 10 2 2); o 2 10 1]
       [(o 1 10 1, (inr (R.Name.Intermediate 1 10 2),
                    cv [R.Version.Gran 1; R.Version.Gran 2]));
        (cr (i 1 10 2 1), (inl 2, ov [(10, 1)]))] (o 1 10 1)) = true.
  Proof. reflexivity. Qed.
  Example d_core : coreOK Dd [e 1 10; i 1 10 2 2] = true.
  Proof. reflexivity. Qed.
  Example d_w : wOK (L Dd) [o 1 10 1; cr (i 1 10 2 2)]
    [(cr (i 1 10 2 2), o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example d_decode : decodeOK (L Dd) [e 1 10; i 1 10 2 2]
    [o 1 10 1; cr (i 1 10 2 2)] [(cr (i 1 10 2 2), o 1 10 1)] = true.
  Proof. reflexivity. Qed.

  (* (h) The first design's instance outside its StructuralHyp: (1,10)
     needs name 2 at two granularities.  It fills two slots for 2, so 2
     is carried, as two names; 1 is still read as original.  Both sides
     have {(1,10), (2,10), (2,20)}. *)
  Definition H := mkCore [e 1 10; e 2 10; e 2 20]
    [(e 1 10, (gn 2 1, orv [10])); (e 1 10, (gn 2 2, orv [20]))] (e 1 10).
  Example h_lift : sameW (L H)
    (mkW [o 1 10 1; cr (e 2 10); cr (e 2 20)]
       [(o 1 10 1, (inr (gn 2 1), cv [R.Version.Orig 10]));
        (o 1 10 1, (inr (gn 2 2), cv [R.Version.Orig 20]))] (o 1 10 1))
    = true.
  Proof. reflexivity. Qed.
  Example h_core : coreOK H [e 1 10; e 2 10; e 2 20] = true.
  Proof. reflexivity. Qed.
  Example h_w : wOK (L H) [o 1 10 1; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10 1); (cr (e 2 20), o 1 10 1)] = true.
  Proof. reflexivity. Qed.
  Example h_encode : encodeL (L H) [o 1 10 1; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10 1); (cr (e 2 20), o 1 10 1)] =
    C.PackageSet.elements (C.PackageSet.ofList [e 1 10; e 2 10; e 2 20]).
  Proof. reflexivity. Qed.
  Example h_decode : decodeOK (L H) [e 1 10; e 2 10; e 2 20]
    [o 1 10 1; cr (e 2 10); cr (e 2 20)]
    [(cr (e 2 10), o 1 10 1); (cr (e 2 20), o 1 10 1)] = true.
  Proof. reflexivity. Qed.
End Examples.
