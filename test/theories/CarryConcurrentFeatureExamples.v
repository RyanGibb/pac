From Stdlib Require Import List Bool PeanoNat.
From PackageCalculus Require Import CarryConcurrentFeature.
Import ListNotations.

(* The lift on reductions, on core instances with no intermediate, and on
   ones that use intermediates or originals in ways the reduction never
   does; with the resolutions on both sides, by membership alone. *)
Module CFExamples.
  Module L := NatCarry.Lift.
  Module S := NatCarry.Codec.
  Module CF := NatCarry.CF.
  Module R := CF.Reduction.
  Module C := R.Reduced.
  Module Ft := CF.Feature.
  Module W := S.Wide.
  Module WF := W.Feature.

  Definition g0 (_ : nat) : nat := 0.
  Definition o (n v : nat) : C.Package.t := (R.ReducedN.GranularOrig n 0, v).
  Definition fp (n : nat) (f : bool) (v : nat) : C.Package.t :=
    (R.ReducedN.GranularFeaturePackage n f 0, v).
  Definition it (n v m u : nat) : C.Package.t :=
    (R.ReducedN.Intermediate n v m, u).
  Definition itF (n v m : nat) (f : bool) (u : nat) : C.Package.t :=
    (R.ReducedN.IntermediateF n v m f, u).
  Definition cvs (l : list nat) : C.VSet.t := C.VSet.ofList l.
  Definition vs (l : list nat) : CF.VSet.t := CF.VSet.ofList l.
  Definition fs (l : list bool) : Ft.FSet.t := Ft.FSet.ofList l.
  Definition wo (n v : nat) : W.Package.t := (S.NW.Orig n, S.VW.Orig v).
  Definition wc (q : C.Package.t) : W.Package.t :=
    (S.NW.Carried (fst q), S.VW.Carried (snd q)).

  Definition nameEq (n m : R.ReducedN.t) : bool :=
    match R.ReducedN.compare n m with Eq => true | _ => false end.

  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, ws))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) ws) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || Nat.eqb (snd p) (snd q)) Sl) Sl.

  (* W's resolution conditions, likewise, on sets. *)
  Definition peq (p q : W.Package.t) : bool :=
    match W.Package.compare p q with Eq => true | _ => false end.
  Definition nweq (a b : S.NW.t) : bool :=
    match S.NW.compare a b with Eq => true | _ => false end.
  Definition vweq (a b : S.VW.t) : bool :=
    match S.VW.compare a b with Eq => true | _ => false end.
  Definition gweq (a b : S.GW.t) : bool :=
    match S.GW.compare a b with Eq => true | _ => false end.

  Definition wOK (J : W.Inst) (x : W.AsReduction.Resolution) : bool :=
    let Sl := WF.FeaturedSet.elements (fst x) in
    let Pl := W.ParentRel.elements (snd x) in
    let inS p := existsb (fun '(q, _) => peq p q) Sl in
    let chosen p a vs0 fs0 :=
      existsb (fun y =>
        existsb (fun '(q, fl) => peq q (a, y) && WF.FSet.subset fs0 fl) Sl &&
        existsb (fun '(c, d) => peq c (a, y) && peq d p) Pl)
        (W.VSet.elements vs0) in
    forallb (fun '(p, _) => W.PackageSet.mem p (W.inst_real J)) Sl &&
    WF.FeaturedSet.mem (W.inst_root J, WF.FSet.empty) (fst x) &&
    forallb (fun '(p, _) => forallb (fun '((p', (a, (vs0, fs0)))) =>
        negb (peq p p') || chosen p a vs0 fs0)
      (WF.ParameterisedDependencyRel.elements (W.inst_depsF J))) Sl &&
    forallb (fun '(p, fl) => forallb (fun f =>
        forallb (fun '(((p', f'), (a, (vs0, fs0)))) =>
          negb (peq p p' && Bool.eqb f f') || chosen p a vs0 fs0)
        (WF.AdditionalDependencyRel.elements (W.inst_depsA J)))
        (WF.FSet.elements fl)) Sl &&
    forallb (fun '(c, d) => forallb (fun '(c', d') =>
        negb (nweq (fst c) (fst c') && peq d d') || vweq (snd c) (snd c'))
      Pl) Pl &&
    forallb (fun '(p, _) => forallb (fun '(q, _) =>
        negb (nweq (fst p) (fst q)) || vweq (snd p) (snd q) ||
        negb (gweq (W.inst_gran J (snd p)) (W.inst_gran J (snd q)))) Sl) Sl
    && forallb (fun '(p, fl) => forallb (fun '(q, fl') =>
        negb (peq p q) || WF.FSet.equal fl fl') Sl) Sl &&
    forallb (fun '(p, fl) => forallb (fun f =>
        WF.SupportRel.mem (p, f) (W.inst_support J)) (WF.FSet.elements fl))
      Sl &&
    forallb (fun '(c, d) => inS c && inS d) Pl.

  Definition mkW (Sl : list (W.Package.t * list bool))
      (Pl : list (W.Package.t * W.Package.t)) : W.AsReduction.Resolution :=
    (WF.FeaturedSet.ofList (map (fun '(p, fl) => (p, WF.FSet.ofList fl)) Sl),
     W.ParentRel.ofList Pl).

  (* A core resolution and the W resolution that corresponds to it. *)
  Definition agree (J : W.Inst) (I' : C.Inst) (Sl : list C.Package.t)
      (y : W.AsReduction.Resolution) : bool :=
    coreOK I' Sl && wOK J y.

  Definition sameW (J K : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real J) (W.inst_real K) &&
    WF.SupportRel.equal (W.inst_support J) (W.inst_support K) &&
    WF.ParameterisedDependencyRel.equal (W.inst_depsF J) (W.inst_depsF K) &&
    WF.AdditionalDependencyRel.equal (W.inst_depsA J) (W.inst_depsA K) &&
    peq (W.inst_root J) (W.inst_root K).

  Definition mkCF Rl Supl Dfl Dal (g : nat -> nat) r : CF.Inst :=
    CF.MkInst (CF.PackageSet.ofList Rl) (Ft.SupportRel.ofList Supl)
      (Ft.ParameterisedDependencyRel.ofList Dfl)
      (Ft.AdditionalDependencyRel.ofList Dal) g r.

  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  Definition lift0 := L.lift g0.

  (* (a) A reduction: (1,1) needs 2 at 1 with feature true; (2,1)
     supports true, and with it needs 3 at 1.  Everything is recognised:
     the lift is the embedded instance. *)
  Definition Ia := mkCF [(1, 1); (2, 1); (3, 1)] [((2, 1), true)]
    [((1, 1), (2, (vs [1], fs [true])))]
    [(((2, 1), true), (3, (vs [1], fs [])))] g0 (1, 1).
  Definition ca := R.reduce Ia.
  Example a_lift : sameW (lift0 ca) (S.embedW Ia) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_agree : agree (lift0 ca) ca
    [o 1 1; it 1 1 2 1; itF 1 1 2 true 1; o 2 1; fp 2 true 1; it 2 1 3 1;
     o 3 1]
    (mkW [(wo 1 1, []); (wo 2 1, [true]); (wo 3 1, [])]
       [(wo 2 1, wo 1 1); (wo 3 1, wo 2 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.
  (* Without the feature, neither side has a resolution with (2,1). *)
  Example a_nofeat :
    coreOK ca [o 1 1; it 1 1 2 1; itF 1 1 2 true 1; o 2 1] = false /\
    wOK (lift0 ca) (mkW [(wo 1 1, []); (wo 2 1, [])] [(wo 2 1, wo 1 1)])
      = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (b) No intermediate: two originals, no edge.  Both are recognised,
     and both sides have {(1,1)} and {(1,1), (2,1)}. *)
  Definition cb := mkCore [o 1 1; o 2 1] [] (o 1 1).
  Example b_lift : sameW (lift0 cb) (S.embedW (mkCF [(1, 1); (2, 1)] [] []
    [] g0 (1, 1))) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b_agree : agree (lift0 cb) cb [o 1 1] (mkW [(wo 1 1, [])] []) &&
    agree (lift0 cb) cb [o 1 1; o 2 1] (mkW [(wo 1 1, []); (wo 2 1, [])] [])
    = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (b') An edge from (1,1) straight to 2, which no intermediate carries.
     Name 1 is carried, with the edge as a dependency on the original 2;
     name 2 stays recognised.  {(1,1), (2,1)} is a resolution on both
     sides, and (1,1) alone on neither. *)
  Definition cb' := mkCore [o 1 1; o 2 1]
    [(o 1 1, (R.ReducedN.GranularOrig 2 0, cvs [1]))] (o 1 1).
  Example b'_agree : agree (lift0 cb') cb' [o 1 1; o 2 1]
    (mkW [(wc (o 1 1), []); (wo 2 1, [])] [(wo 2 1, wc (o 1 1))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b'_alone : coreOK cb' [o 1 1] = false /\
    wOK (lift0 cb') (mkW [(wc (o 1 1), [])] []) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (c) A missing intermediate: (1,1) needs 2 at 1 or 2, but only
     version 2's intermediate is real.  The family is carried: the
     intermediate stays a package, the edges stay dependencies, and both
     sides take (2,2). *)
  Definition cc := mkCore [o 1 1; it 1 1 2 2; o 2 1; o 2 2]
    [(o 1 1, (R.ReducedN.Intermediate 1 1 2, cvs [1; 2]));
     (it 1 1 2 2, (R.ReducedN.GranularOrig 2 0, cvs [2]))] (o 1 1).
  Example c_lift :
    W.PackageSet.mem (wc (it 1 1 2 2)) (W.inst_real (lift0 cc)) &&
    W.PackageSet.mem (wo 1 1) (W.inst_real (lift0 cc)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_agree : agree (lift0 cc) cc [o 1 1; it 1 1 2 2; o 2 2]
    (mkW [(wo 1 1, []); (wc (it 1 1 2 2), []); (wo 2 2, [])]
       [(wc (it 1 1 2 2), wo 1 1); (wo 2 2, wc (it 1 1 2 2))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_not21 :
    coreOK cc [o 1 1; it 1 1 2 1; o 2 1] = false /\
    wOK (lift0 cc) (mkW [(wo 1 1, []); (wc (it 1 1 2 1), []); (wo 2 1, [])]
      [(wc (it 1 1 2 1), wo 1 1); (wo 2 1, wc (it 1 1 2 1))]) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (d) A reduction whose root supports a feature, which Round-Trip does
     not cover.  The root's own feature package is carried, with its
     support edge as a dependency on the root: both sides take it or
     not, and the root never has a feature. *)
  Definition Id := mkCF [(1, 1)] [((1, 1), true)] [] [] g0 (1, 1).
  Definition cd := R.reduce Id.
  Example d_lift :
    W.PackageSet.mem (wc (fp 1 true 1)) (W.inst_real (lift0 cd)) &&
    W.PackageSet.mem (wo 1 1) (W.inst_real (lift0 cd)) &&
    negb (WF.SupportRel.mem (wo 1 1, true) (W.inst_support (lift0 cd)))
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_agree :
    agree (lift0 cd) cd [o 1 1] (mkW [(wo 1 1, [])] []) &&
    agree (lift0 cd) cd [o 1 1; fp 1 true 1]
      (mkW [(wo 1 1, []); (wc (fp 1 true 1), [])]
         [(wo 1 1, wc (fp 1 true 1))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_nofeat :
    wOK (lift0 cd) (mkW [(wo 1 1, [true])] []) = false.
  Proof. vm_compute; reflexivity. Qed.

  (* (e) A package reaching two granules of one name, at g = identity: a
     carried package (5 at granule 7) needs 2 at 1 and 2 at 2, whose
     granules differ.  The core allows both versions; W would make one
     parent choose one version of 2.  So name 2 is carried, and both
     sides take both. *)
  Definition g1 (v : nat) : nat := v.
  Definition ce := mkCore
    [(R.ReducedN.GranularOrig 5 7, 1); (R.ReducedN.GranularOrig 2 1, 1);
     (R.ReducedN.GranularOrig 2 2, 2)]
    [((R.ReducedN.GranularOrig 5 7, 1), (R.ReducedN.GranularOrig 2 1, cvs [1]));
     ((R.ReducedN.GranularOrig 5 7, 1), (R.ReducedN.GranularOrig 2 2, cvs [2]))]
    (R.ReducedN.GranularOrig 5 7, 1).
  Definition q5 : C.Package.t := (R.ReducedN.GranularOrig 5 7, 1).
  Definition q21 : C.Package.t := (R.ReducedN.GranularOrig 2 1, 1).
  Definition q22 : C.Package.t := (R.ReducedN.GranularOrig 2 2, 2).
  Example e_agree : agree (L.lift g1 ce) ce [q5; q21; q22]
    (mkW [(wc q5, []); (wc q21, []); (wc q22, [])]
       [(wc q21, wc q5); (wc q22, wc q5)]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (p), (q) Two instances that differ only in which branch is dead: a
     reduction with an added edge from (1,1) straight to (4,1).  (1,1)
     needs 2 at 1 or 2, and (2,1) needs 4 at 1.  In p, (2,2) needs 9,
     which is not real, so the core takes (2,1) and (4,1).  In q it is
     (4,1) that needs 9, so the core has no resolution.  Name 1 is
     carried, with the added edge, so W decides the dead branch itself: p
     has its resolution on both sides, q none on either. *)
  Definition dir := (o 1 1, (R.ReducedN.GranularOrig 4 0, cvs [1])).
  Definition Jpq (dead : nat * nat) := mkCF [(1, 1); (2, 1); (2, 2); (4, 1)]
    [] [((1, 1), (2, (vs [1; 2], fs []))); ((2, 1), (4, (vs [1], fs [])));
        (dead, (9, (vs [1], fs [])))] [] g0 (1, 1).
  Definition withDir (J : CF.Inst) : C.Inst :=
    C.MkInst (R.reduceReal J) (C.DependencyRel.add dir (R.reduceDeps J))
      (R.embedOrigPkg g0 (1, 1)).
  Definition cp := withDir (Jpq (2, 2)).
  Definition cq := withDir (Jpq (4, 1)).
  Example p_agree : agree (lift0 cp) cp
    [o 1 1; it 1 1 2 1; o 2 1; it 2 1 4 1; o 4 1]
    (mkW [(wc (o 1 1), []); (wc (it 1 1 2 1), []); (wo 2 1, []);
          (wo 4 1, [])]
       [(wc (it 1 1 2 1), wc (o 1 1)); (wo 4 1, wc (o 1 1));
        (wo 2 1, wc (it 1 1 2 1)); (wo 4 1, wo 2 1)]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example q_none :
    coreOK cq [o 1 1; it 1 1 2 2; o 2 2] = false /\
    wOK (lift0 cq) (mkW [(wc (o 1 1), []); (wc (it 1 1 2 2), []);
                         (wo 2 2, [])]
       [(wc (it 1 1 2 2), wc (o 1 1)); (wo 2 2, wc (it 1 1 2 2))]) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  (* (m) A core functional in name whose lift is not: (1,1), carried, needs
     2 at {1, 2} and feature true of 2 at {1}, two names in the core and
     one in W.  Merged, one dependency needs 2 at {1} with feature true,
     and a core resolution decodes, through the lift's codec, to one of the
     merged lift. *)
  Definition cm := mkCore [o 1 1; o 2 1; o 2 2; fp 2 true 1]
    [(o 1 1, (R.ReducedN.GranularOrig 2 0, cvs [1; 2]));
     (o 1 1, (R.ReducedN.GranularFeaturePackage 2 true 0, cvs [1]));
     (fp 2 true 1, (R.ReducedN.GranularOrig 2 0, cvs [1]))] (o 1 1).
  Definition wvs (l : list nat) : W.VSet.t :=
    W.VSet.ofList (map (fun u => S.VW.Orig u) l).
  Example m_lift : WF.ParameterisedDependencyRel.equal
    (W.inst_depsF (lift0 cm))
    (WF.ParameterisedDependencyRel.ofList
       [(wc (o 1 1), (S.NW.Orig 2, (wvs [1; 2], WF.FSet.empty)));
        (wc (o 1 1), (S.NW.Orig 2, (wvs [1], WF.FSet.ofList [true])))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example m_merged : WF.ParameterisedDependencyRel.equal
    (W.inst_depsF (W.Merge.merge (lift0 cm)))
    (WF.ParameterisedDependencyRel.ofList
       [(wc (o 1 1), (S.NW.Orig 2, (wvs [1], WF.FSet.ofList [true])))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example m_agree : agree (W.Merge.merge (lift0 cm)) cm
    [o 1 1; o 2 1; fp 2 true 1]
    (S.decodeW (lift0 cm) (C.PackageSet.ofList [o 1 1; o 2 1; fp 2 true 1]))
    = true.
  Proof. vm_compute; reflexivity. Qed.
  (* (u) Encode at the merged lift differs from encode at the lift, and
     both are correct.  The feature true of (1,1) has two additional
     dependencies on 2: at {1, 2} with no feature, and at {1} with true;
     merged, one at {1} with true.  With true not chosen and (2,1) taken
     without it, the first is active at the lift, so its encode adds the
     intermediate (1,1,2) at 1; the merged one is not, so its encode does
     not.  No chosen package needs that intermediate. *)
  Definition itA (n v : nat) (f : bool) (m : nat) (f' : bool) (u : nat) :
      C.Package.t := (R.ReducedN.IntermediateA n v f m f', u).
  Definition cu := mkCore
    [o 0 1; o 1 1; fp 1 true 1; o 2 1; o 2 2; fp 2 true 1; it 1 1 2 1;
     it 1 1 2 2; itA 1 1 true 2 true 1]
    [(fp 1 true 1, (R.ReducedN.GranularOrig 1 0, cvs [1]));
     (fp 1 true 1, (R.ReducedN.Intermediate 1 1 2, cvs [1; 2]));
     (fp 1 true 1, (R.ReducedN.IntermediateA 1 1 true 2 true, cvs [1]));
     (it 1 1 2 1, (R.ReducedN.GranularOrig 2 0, cvs [1]));
     (it 1 1 2 2, (R.ReducedN.GranularOrig 2 0, cvs [2]));
     (itA 1 1 true 2 true 1,
      (R.ReducedN.GranularFeaturePackage 2 true 0, cvs [1]));
     (itA 1 1 true 2 true 1, (R.ReducedN.Intermediate 1 1 2, cvs [1]));
     (fp 2 true 1, (R.ReducedN.GranularOrig 2 0, cvs [1]))] (o 0 1).
  Definition yu := mkW [(wo 0 1, []); (wo 1 1, []); (wo 2 1, [])]
    [(wo 2 1, wo 1 1)].
  Example u_merged : WF.AdditionalDependencyRel.equal
    (W.inst_depsA (W.Merge.merge (lift0 cu)))
    (WF.AdditionalDependencyRel.ofList
       [((wo 1 1, true), (S.NW.Orig 2, (wvs [1], WF.FSet.ofList [true])))])
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example u_encode :
    wOK (W.Merge.merge (lift0 cu)) yu &&
    C.PackageSet.equal (S.encodeW (lift0 cu) yu)
      (C.PackageSet.ofList [o 0 1; o 1 1; o 2 1; it 1 1 2 1]) &&
    C.PackageSet.equal (S.encodeW (W.Merge.merge (lift0 cu)) yu)
      (C.PackageSet.ofList [o 0 1; o 1 1; o 2 1]) &&
    coreOK cu [o 0 1; o 1 1; o 2 1; it 1 1 2 1] &&
    coreOK cu [o 0 1; o 1 1; o 2 1] = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (o) A name another ecosystem brings into the core, Orig 7.  The lift
     carries it, and (1,1)'s edge into it, as it carries any name it does
     not recognise; name 1 stays recognised.  Both sides take
     {(1,1), (Orig 7, 3)}, the codec maps each to the other, and (1,1)
     alone is a resolution on neither side. *)
  Definition q7 : C.Package.t := (R.ReducedN.Orig 7, 3).
  Definition co := mkCore [o 1 1; q7] [(o 1 1, (R.ReducedN.Orig 7, cvs [3]))]
    (o 1 1).
  Definition yo := mkW [(wo 1 1, []); (wc q7, [])] [(wc q7, wo 1 1)].
  Example o_lift : sameW (lift0 co)
    (W.MkInst (W.PackageSet.ofList [wo 1 1; wc q7]) WF.SupportRel.empty
       (WF.ParameterisedDependencyRel.ofList
          [(wo 1 1, (S.NW.Carried (R.ReducedN.Orig 7),
                     (W.VSet.ofList [S.VW.Carried 3], WF.FSet.empty)))])
       WF.AdditionalDependencyRel.empty (S.granW g0) (wo 1 1)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_agree : agree (lift0 co) co [o 1 1; q7] yo = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_codec :
    C.PackageSet.equal (S.encodeW (lift0 co) yo)
      (C.PackageSet.ofList [o 1 1; q7]) &&
    WF.FeaturedSet.equal
      (fst (S.decodeW (lift0 co) (C.PackageSet.ofList [o 1 1; q7]))) (fst yo)
    && W.ParentRel.equal
      (snd (S.decodeW (lift0 co) (C.PackageSet.ofList [o 1 1; q7]))) (snd yo)
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example o_alone : coreOK co [o 1 1] = false /\
    wOK (lift0 co) (mkW [(wo 1 1, [])] []) = false.
  Proof. split; vm_compute; reflexivity. Qed.
End CFExamples.
