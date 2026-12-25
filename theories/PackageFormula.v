From Stdlib Require Import MSets List Lia.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures Crossing.

Create HintDb cmp_pkgf.
Create Rewrite HintDb cmp_pkgf.

(* Each spine-fused fixpoint family is four functions, so its lemmas are
   four-way conjunctions; repeat split would run past the conjunction and
   into the products and conjunctions of the conjuncts themselves. *)
Ltac split4 := split; [| split; [| split]].

Module Type AbsentNames (N : UsualOrderedType).
  Parameter hasAbsent : N.t -> bool.
End AbsentNames.

Module FormulaCalculus (N V : UsualOrderedType) (AbsentNames : AbsentNames N).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Inductive Formula : Type :=
  | FAtom (n : N.t) (vs : VSet.t)
  | FConj (psiL psiR : Formula)
  | FDisj (psiL psiR : Formula)
  | FNeg (psi : Formula).

  Fixpoint Satisfies (S : PackageSet.t) (psi : Formula) : Prop :=
    match psi with
    | FAtom n vs => exists v, VSet.In v vs /\ PackageSet.In (n, v) S
    | FConj psiL psiR => Satisfies S psiL /\ Satisfies S psiR
    | FDisj psiL psiR => Satisfies S psiL \/ Satisfies S psiR
    | FNeg psi' => ~ Satisfies S psi'
    end.

  Fixpoint satisfiesb (S : PackageSet.t) (psi : Formula) : bool :=
    match psi with
    | FAtom m vs => VSet.exists_ (fun v => PackageSet.mem (m, v) S) vs
    | FConj psiL psiR => andb (satisfiesb S psiL) (satisfiesb S psiR)
    | FDisj psiL psiR => orb (satisfiesb S psiL) (satisfiesb S psiR)
    | FNeg psi' => negb (satisfiesb S psi')
    end.

  Lemma satisfiesb_iff : forall S psi,
      satisfiesb S psi = true <-> Satisfies S psi.
  Proof.
    intros S psi;
      induction psi
        as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
      simpl.
    - rewrite VSet.exists_spec'.
      split; intros [v [Hv Hm]]; exists v; split; try assumption;
        apply PackageSet.mem_spec; assumption.
    - rewrite Bool.andb_true_iff, IHa, IHb; reflexivity.
    - rewrite Bool.orb_true_iff, IHa, IHb; reflexivity.
    - rewrite Bool.negb_true_iff; split.
      + intros E Hs; apply IHa in Hs; congruence.
      + intro Hn; destruct (satisfiesb S psi') eqn:E; [| reflexivity].
        exfalso; apply Hn, IHa; reflexivity.
  Qed.

  Lemma satisfiesb_false_iff : forall S psi,
      satisfiesb S psi = false <-> ~ Satisfies S psi.
  Proof.
    intros S psi; split.
    - intros E Hs; apply satisfiesb_iff in Hs; congruence.
    - intro Hn; destruct (satisfiesb S psi) eqn:E; [| reflexivity].
      exfalso; apply Hn, satisfiesb_iff; exact E.
  Qed.

  Lemma satisfies_double_neg : forall S psi,
      ~ ~ Satisfies S psi -> Satisfies S psi.
  Proof.
    intros S psi Hnn; destruct (satisfiesb S psi) eqn:E.
    - apply satisfiesb_iff; exact E.
    - exfalso; apply Hnn, satisfiesb_false_iff; exact E.
  Qed.

  Module NFacts := UOTCompareFacts N.
  Module VSetFacts := UOTCompareFacts VSet.AsUOT.
  #[local] Hint Rewrite NFacts.compare_eq_iff : cmp_pkgf.
  #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_pkgf.
  #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_pkgf.

  Module PackageFormulaComp <: ComparableType.
    Definition t := Formula.
    Definition rank (psi : Formula) : nat :=
      match psi with
      | FAtom _ _ => 0 | FConj _ _ => 1 | FDisj _ _ => 2 | FNeg _ => 3
      end.

    Fixpoint compare (x y : Formula) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq =>
          match x, y with
          | FAtom n1 vs1, FAtom n2 vs2 =>
              lex (N.compare n1 n2) (VSet.AsUOT.compare vs1 vs2)
          | FConj a1 b1, FConj a2 b2 => lex (compare a1 a2) (compare b1 b2)
          | FDisj a1 b1, FDisj a2 b2 => lex (compare a1 a2) (compare b1 b2)
          | FNeg a1, FNeg a2 => compare a1 a2
          | _, _ => Eq
          end
      | c => c
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof.
      intros x;
        induction x
          as [n1 vs1 | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
        intros y; destruct y as [n2 vs2 | a2 b2 | a2 b2 | a2]; simpl;
        try (split; intro H; congruence).
      - rewrite lex_eq_iff, NFacts.compare_eq_iff, VSetFacts.compare_eq_iff;
          split; intro H; [destruct H; congruence | injection H as -> ->; auto].
      - rewrite lex_eq_iff, IHa, IHb;
          split; intro H; [destruct H; congruence | injection H as -> ->; auto].
      - rewrite lex_eq_iff, IHa, IHb;
          split; intro H; [destruct H; congruence | injection H as -> ->; auto].
      - rewrite IHa; split; intro H; congruence.
    Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof.
      intros x;
        induction x
          as [n1 vs1 | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
        intros y; destruct y as [n2 vs2 | a2 b2 | a2 b2 | a2]; simpl;
        try reflexivity.
      - rewrite lex_opp, NFacts.compare_antisym, VSetFacts.compare_antisym;
          reflexivity.
      - rewrite lex_opp, IHa, IHb; reflexivity.
      - rewrite lex_opp, IHa, IHb; reflexivity.
      - apply IHa.
    Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof.
      intros x;
        induction x as [n1 vs1 | a1 IHa b1 IHb | a1 IHa b1 IHb | a1 IHa];
        intros y z; destruct y as [n2 vs2 | a2 b2 | a2 b2 | a2],
          z as [n3 vs3 | a3 b3 | a3 b3 | a3]; simpl; intros H1 H2;
        try congruence.
      - exact (lex_lt_trans NFacts.compare_eq_iff
          (NFacts.compare_lt_trans _ _ _)
                 (VSetFacts.compare_lt_trans _ _ _) H1 H2).
      - exact (lex_lt_trans compare_eq_iff (IHa _ _) (IHb _ _) H1 H2).
      - exact (lex_lt_trans compare_eq_iff (IHa _ _) (IHb _ _) H1 H2).
      - exact (IHa _ _ H1 H2).
    Qed.
  End PackageFormulaComp.
  Module PackageFormulaOT := UOTFromCompare PackageFormulaComp.

  Module Dependee := PackageFormulaOT.
  Module DependencyElt := PairUOT Package Dependee.
  Module DependencyRel := FSetUOT DependencyElt.
  Module PackageFormulaSet := FSetUOT PackageFormulaOT.

  Module SOfd :=
    SetOps PackageFormulaOT DependencyElt PackageFormulaSet DependencyRel.
  Definition depEdges (q : Package.t) (psis : PackageFormulaSet.t) :
      DependencyRel.t :=
    SOfd.map (fun psi => (q, psi)) psis.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : DependencyRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_formula_closure :
        forall p, PackageSet.In p S ->
        forall psi : Formula, DependencyRel.In (p, psi) (inst_deps I) ->
          Satisfies S psi
    ; res_version_unique : Source.VersionUnique S }.

  Module Reduction.
    Module DependeeFacts := UOTCompareFacts Source.Dependee.
    Module SpineComp := ListComp PackageFormulaComp.
    Module SpineOT := UOTFromCompare SpineComp.
    Module SpineFacts := UOTCompareFacts SpineOT.
    #[local] Hint Rewrite DependeeFacts.compare_eq_iff
      SpineFacts.compare_eq_iff : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by DependeeFacts.compare_antisym : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by SpineFacts.compare_antisym : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by DependeeFacts.compare_lt_trans : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by SpineFacts.compare_lt_trans : cmp_pkgf.

    Module ReducedN.
      Inductive name : Type :=
      | Orig (m : N.t)
      | Disjunct (chis : list Formula).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, Disjunct _ => Lt
        | Disjunct _, Orig _ => Gt
        | Disjunct chis1, Disjunct chis2 => SpineOT.compare chis1 chis2
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_pkgf. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_pkgf. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_pkgf. Qed.
    End ReducedN.

    Module VFacts := UOTCompareFacts V.
    Module NatFacts := UOTCompareFacts Nat_as_OT.
    #[local] Hint Rewrite VFacts.compare_eq_iff
      NatFacts.compare_eq_iff : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by NatFacts.compare_antisym : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_pkgf.
    #[local] Hint Extern 1 => cmp_by NatFacts.compare_lt_trans : cmp_pkgf.

    Module ReducedV.
      Inductive version : Type :=
      | Orig (v : V.t)
      | Idx (i : nat)
      | Bot.
      Definition t := version.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig v1, Orig v2 => V.compare v1 v2
        | Orig _, _ => Lt
        | Idx _, Orig _ => Gt
        | Idx i, Idx j => Nat.compare i j
        | Idx _, Bot => Lt
        | Bot, Bot => Eq
        | Bot, _ => Gt
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_pkgf. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_pkgf. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_pkgf. Qed.
    End ReducedV.

    Module ReducedN_OT := UOTFromCompare ReducedN.
    Module ReducedV_OT := UOTFromCompare ReducedV.
    Module Reduced := Core ReducedN_OT ReducedV_OT.
    Module NSet := Source.NSet.

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
      let '(m, v) := p in (ReducedN.Orig m, ReducedV.Orig v).

    Module SOvv := SetOps V ReducedV_OT VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvv.map ReducedV.Orig vs.

    Fixpoint spine (psi : Formula) : list Formula :=
      match psi with
      | FDisj psiL psiR => psiL :: spine psiR
      | _ => psi :: nil
      end.

    Fixpoint negSpine (psi : Formula) : list Formula :=
      match psi with
      | FConj psiL psiR => FNeg psiL :: negSpine psiR
      | _ => FNeg psi :: nil
      end.

    Definition idxSet (k : nat) : Reduced.VSet.t :=
      Reduced.VSet.ofList (List.map ReducedV.Idx (List.seq 0 k)).

    Definition idxPkgs (n : ReducedN.t) (k : nat) : Reduced.PackageSet.t :=
      Reduced.PackageSet.ofList
        (List.map (fun i => (n, ReducedV.Idx i)) (List.seq 0 k)).

    Definition absentVS (m : N.t) (vs : Reduced.VSet.t) : Reduced.VSet.t :=
      if AbsentNames.hasAbsent m then Reduced.VSet.add ReducedV.Bot vs else vs.

    Definition complementVS (Vq : N.t -> VSet.t) (m : N.t) (vs : VSet.t)
      : Reduced.VSet.t :=
      absentVS m (embedVS (VSet.diff (Vq m) vs)).

    (* A De Morgan case would recurse on a rewritten term, demanding
       well-founded recursion on a measure under which negation strictly
       decreases; fusing one unfolding step keeps this pair structural.
       The spine walkers carry the position of the alternative they are
       encoding, and repeat their sibling's non-spine cases for the same
       reason: calling the sibling on the matched term itself would leave
       the guard condition. *)
    Fixpoint encode (Vq : N.t -> VSet.t) (p : Reduced.Package.t) (psi : Formula)
      : Reduced.DependencyRel.t :=
      match psi with
      | FAtom n vs =>
          Reduced.DependencyRel.singleton (p, (ReducedN.Orig n, embedVS vs))
      | FConj psiL psiR =>
          Reduced.DependencyRel.union (encode Vq p psiL) (encode Vq p psiR)
      | FDisj psiL psiR =>
          let n := ReducedN.Disjunct (psiL :: spine psiR) in
          Reduced.DependencyRel.add
            (p, (n, idxSet (List.length (psiL :: spine psiR))))
            (Reduced.DependencyRel.union (encode Vq (n, ReducedV.Idx 0) psiL)
               (encodeDisj Vq n 1 psiR))
      | FNeg psi' => encodeNNFneg Vq p psi'
      end
    with encodeDisj (Vq : N.t -> VSet.t) (n : ReducedN.t) (i : nat)
      (psi : Formula)
      : Reduced.DependencyRel.t :=
      match psi with
      | FAtom n' vs =>
          Reduced.DependencyRel.singleton
            ((n, ReducedV.Idx i), (ReducedN.Orig n', embedVS vs))
      | FConj psiL psiR =>
          Reduced.DependencyRel.union (encode Vq (n, ReducedV.Idx i) psiL)
            (encode Vq (n, ReducedV.Idx i) psiR)
      | FDisj psiL psiR =>
          Reduced.DependencyRel.union (encode Vq (n, ReducedV.Idx i) psiL)
            (encodeDisj Vq n (S i) psiR)
      | FNeg psi' => encodeNNFneg Vq (n, ReducedV.Idx i) psi'
      end
    with encodeNNFneg (Vq : N.t -> VSet.t) (p : Reduced.Package.t)
      (psi : Formula)
      : Reduced.DependencyRel.t :=
      match psi with
      | FAtom n vs =>
          Reduced.DependencyRel.singleton
            (p, (ReducedN.Orig n, complementVS Vq n vs))
      | FConj psiL psiR =>
          let n := ReducedN.Disjunct (FNeg psiL :: negSpine psiR) in
          Reduced.DependencyRel.add
            (p, (n, idxSet (List.length (FNeg psiL :: negSpine psiR))))
            (Reduced.DependencyRel.union
              (encodeNNFneg Vq (n, ReducedV.Idx 0) psiL)
               (encodeConjNeg Vq n 1 psiR))
      | FDisj psiL psiR =>
          Reduced.DependencyRel.union (encodeNNFneg Vq p psiL)
            (encodeNNFneg Vq p psiR)
      | FNeg psi' => encode Vq p psi'
      end
    with encodeConjNeg (Vq : N.t -> VSet.t) (n : ReducedN.t) (i : nat)
        (psi : Formula) : Reduced.DependencyRel.t :=
      match psi with
      | FAtom n' vs =>
          Reduced.DependencyRel.singleton ((n, ReducedV.Idx i), (ReducedN.Orig n', complementVS Vq n' vs))
      | FConj psiL psiR =>
          Reduced.DependencyRel.union (encodeNNFneg Vq (n, ReducedV.Idx i) psiL)
            (encodeConjNeg Vq n (S i) psiR)
      | FDisj psiL psiR =>
          Reduced.DependencyRel.union (encodeNNFneg Vq (n, ReducedV.Idx i) psiL)
            (encodeNNFneg Vq (n, ReducedV.Idx i) psiR)
      | FNeg psi' => encode Vq (n, ReducedV.Idx i) psi'
      end.

    Fixpoint arisingPkgs (p : Reduced.Package.t) (psi : Formula) :
        Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          Reduced.PackageSet.union (arisingPkgs p psiL) (arisingPkgs p psiR)
      | FDisj psiL psiR =>
          let n := ReducedN.Disjunct (psiL :: spine psiR) in
          Reduced.PackageSet.union
            (idxPkgs n (List.length (psiL :: spine psiR)))
            (Reduced.PackageSet.union (arisingPkgs (n, ReducedV.Idx 0) psiL)
               (arisingDisj n 1 psiR))
      | FNeg psi' => arisingNeg p psi'
      end
    with arisingDisj (n : ReducedN.t) (i : nat) (psi : Formula) :
      Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          Reduced.PackageSet.union (arisingPkgs (n, ReducedV.Idx i) psiL)
            (arisingPkgs (n, ReducedV.Idx i) psiR)
      | FDisj psiL psiR =>
          Reduced.PackageSet.union (arisingPkgs (n, ReducedV.Idx i) psiL)
            (arisingDisj n (S i) psiR)
      | FNeg psi' => arisingNeg (n, ReducedV.Idx i) psi'
      end
    with arisingNeg (p : Reduced.Package.t) (psi : Formula) :
      Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          let n := ReducedN.Disjunct (FNeg psiL :: negSpine psiR) in
          Reduced.PackageSet.union
            (idxPkgs n (List.length (FNeg psiL :: negSpine psiR)))
            (Reduced.PackageSet.union (arisingNeg (n, ReducedV.Idx 0) psiL)
               (arisingConjNeg n 1 psiR))
      | FDisj psiL psiR =>
          Reduced.PackageSet.union (arisingNeg p psiL) (arisingNeg p psiR)
      | FNeg psi' => arisingPkgs p psi'
      end
    with arisingConjNeg (n : ReducedN.t) (i : nat) (psi : Formula) :
      Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          Reduced.PackageSet.union (arisingNeg (n, ReducedV.Idx i) psiL)
            (arisingConjNeg n (S i) psiR)
      | FDisj psiL psiR =>
          Reduced.PackageSet.union (arisingNeg (n, ReducedV.Idx i) psiL)
            (arisingNeg (n, ReducedV.Idx i) psiR)
      | FNeg psi' => arisingPkgs (n, ReducedV.Idx i) psi'
      end.

    Fixpoint fnames (psi : Formula) : NSet.t :=
      match psi with
      | FAtom m _ => NSet.singleton m
      | FConj psiL psiR => NSet.union (fnames psiL) (fnames psiR)
      | FDisj psiL psiR => NSet.union (fnames psiL) (fnames psiR)
      | FNeg psi' => fnames psi'
      end.

    Module SOen := SetOps DependencyElt N DependencyRel NSet.
    Definition depNames (D : DependencyRel.t) : NSet.t :=
      SOen.unionMap (fun '(_, psi) => fnames psi) D.

    Module SOpn := SetOps Package N PackageSet NSet.
    Definition instNames (R : PackageSet.t) (D : DependencyRel.t) : NSet.t :=
      NSet.union (SOpn.map fst R) (depNames D).

    Module SOnt := SetOps N Reduced.Package NSet Reduced.PackageSet.
    Definition absentPkgs (ns : NSet.t) : Reduced.PackageSet.t :=
      SOnt.filterMap (fun n =>
          if AbsentNames.hasAbsent n then Some (ReducedN.Orig n, ReducedV.Bot)
            else None) ns.

    Module SOpt := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Module SOet :=
      SetOps DependencyElt Reduced.Package DependencyRel Reduced.PackageSet.
    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (SOpt.map embedPkg (inst_real I))
        (Reduced.PackageSet.union
           (SOet.unionMap (fun '(p, psi) => arisingPkgs (embedPkg p) psi)
              (inst_deps I))
           (absentPkgs (instNames (inst_real I) (inst_deps I)))).

    Module SOed :=
      SetOps DependencyElt Reduced.DependencyElt DependencyRel
      Reduced.DependencyRel.
    Definition reduceDepsBy (Vq : N.t -> VSet.t) (D : DependencyRel.t) :
        Reduced.DependencyRel.t :=
      SOed.unionMap (fun '(p, psi) => encode Vq (embedPkg p) psi) D.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      reduceDepsBy (Source.versions (inst_real I)) (inst_deps I).

    Lemma mem_idxSet : forall k v,
        Reduced.VSet.In v (idxSet k) <-> exists i, i < k /\ v = ReducedV.Idx i.
    Proof.
      intros k v; unfold idxSet;
        rewrite Reduced.VSet.mem_ofList, in_map_iff.
      split.
      - intros [i [<- Hi]]; apply in_seq in Hi.
        exists i; split; [lia | reflexivity].
      - intros [i [Hi ->]]; exists i; split; [reflexivity |].
        apply in_seq; lia.
    Qed.

    Lemma mem_idxPkgs : forall n k p,
        Reduced.PackageSet.In p (idxPkgs n k) <->
        exists i, i < k /\ p = (n, ReducedV.Idx i).
    Proof.
      intros n k p; unfold idxPkgs;
        rewrite Reduced.PackageSet.mem_ofList, in_map_iff.
      split.
      - intros [i [<- Hi]]; apply in_seq in Hi.
        exists i; split; [lia | reflexivity].
      - intros [i [Hi ->]]; exists i; split; [reflexivity |].
        apply in_seq; lia.
    Qed.

    Lemma mem_complementVS : forall Vq m vs (v : ReducedV.t),
        Reduced.VSet.In v (complementVS Vq m vs) <->
        (v = ReducedV.Bot /\ AbsentNames.hasAbsent m = true) \/
        exists u, VSet.In u (Vq m) /\ ~ VSet.In u vs /\ v = ReducedV.Orig u.
    Proof.
      intros Vq m vs v.
      assert (Hd : Reduced.VSet.In v (embedVS (VSet.diff (Vq m) vs)) <->
                   exists u, VSet.In u (Vq m) /\ ~ VSet.In u vs /\
                             v = ReducedV.Orig u).
      { unfold embedVS; rewrite SOvv.mem_map; split.
        - intros [u [Hu ->]]; apply VSet.diff_spec in Hu.
          destruct Hu as [Hu Hnv]; exists u; auto.
        - intros [u [Hu [Hnv ->]]]; exists u; split; [| reflexivity].
          apply VSet.diff_spec; split; assumption. }
      unfold complementVS, absentVS; destruct (AbsentNames.hasAbsent m).
      - rewrite SOvv.add_in, Hd; split; intros [H | H];
          [left; split; [exact H | reflexivity] | right; exact H
          | left; exact (proj1 H) | right; exact H].
      - rewrite Hd; split; [intro H; right; exact H |].
        intros [[_ E] | H]; [discriminate E | exact H].
    Qed.

    Lemma mem_depNames : forall D (n : N.t),
        NSet.In n (depNames D) <->
        exists p psi, DependencyRel.In (p, psi) D /\ NSet.In n (fnames psi).
    Proof.
      intros D n; unfold depNames; rewrite SOen.mem_unionMap.
      split.
      - intros [[q psi] [He Hn]]; exists q, psi; split; [exact He | exact Hn].
      - intros [q [psi [Hq Hn]]]; exists (q, psi); split; [exact Hq | exact Hn].
    Qed.

    Lemma mem_instNames : forall R D (n : N.t),
        NSet.In n (instNames R D) <->
        (exists u, PackageSet.In (n, u) R) \/ NSet.In n (depNames D).
    Proof.
      intros R D n; unfold instNames.
      rewrite NSet.union_spec, SOpn.mem_map.
      split.
      - intros [[[m v] [HR Hm]] | H]; [simpl in Hm; subst | right; exact H].
        left; exists v; exact HR.
      - intros [[v HR] | H]; [| right; exact H].
        left; exists (n, v); split; [exact HR | reflexivity].
    Qed.

    Lemma mem_absentPkgs : forall ns (p : Reduced.Package.t),
        Reduced.PackageSet.In p (absentPkgs ns) <->
        exists n, NSet.In n ns /\ AbsentNames.hasAbsent n = true /\
                  p = (ReducedN.Orig n, ReducedV.Bot).
    Proof.
      intros ns p; unfold absentPkgs; rewrite SOnt.mem_filterMap; split.
      - intros [n [Hn Hf]]; destruct (AbsentNames.hasAbsent n) eqn:Ha;
          [| discriminate Hf].
        injection Hf as <-; exists n; auto.
      - intros [n [Hn [Ha ->]]]; exists n; split; [exact Hn |].
        rewrite Ha; reflexivity.
    Qed.

    Lemma mem_reduceReal : forall I (p' : Reduced.Package.t),
        Reduced.PackageSet.In p' (reduceReal I) <->
        (exists p, PackageSet.In p (inst_real I) /\ p' = embedPkg p) \/
        (exists p psi, DependencyRel.In (p, psi) (inst_deps I) /\
                     Reduced.PackageSet.In p' (arisingPkgs (embedPkg p) psi)) \/
        (exists n, NSet.In n (instNames (inst_real I) (inst_deps I)) /\
          AbsentNames.hasAbsent n = true /\
                   p' = (ReducedN.Orig n, ReducedV.Bot)).
    Proof.
      intros I p'; unfold reduceReal.
      rewrite !Reduced.PackageSet.union_spec, SOpt.mem_map, SOet.mem_unionMap,
        mem_absentPkgs.
      split.
      - intros [H | [[[q psi] [He Hp']] | H]];
          [left; exact H | | right; right; exact H].
        right; left; exists q, psi; split; [exact He | exact Hp'].
      - intros [H | [[q [psi [Hd Hp']]] | H]];
          [left; exact H | | right; right; exact H].
        right; left; exists (q, psi); split; [exact Hd | exact Hp'].
    Qed.

    Lemma mem_reduceDepsBy : forall Vq D (d : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In d (reduceDepsBy Vq D) <->
        exists p psi, DependencyRel.In (p, psi) D /\
                    Reduced.DependencyRel.In d (encode Vq (embedPkg p) psi).
    Proof.
      intros Vq D d; unfold reduceDepsBy; rewrite SOed.mem_unionMap.
      split.
      - intros [[q psi] [He Hd]]; exists q, psi; split; [exact He | exact Hd].
      - intros [q [psi [Hq Hd]]]; exists (q, psi); split; [exact Hq | exact Hd].
    Qed.

    Lemma mem_reduceDeps : forall I (d : Reduced.DependencyElt.t),
        Reduced.DependencyRel.In d (reduceDeps I) <->
        exists p psi, DependencyRel.In (p, psi) (inst_deps I) /\
                    Reduced.DependencyRel.In d
                      (encode (Source.versions (inst_real I)) (embedPkg p) psi).
    Proof. intros I d; apply mem_reduceDepsBy. Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedPkg (inst_root I)).

    Definition tryInvPkg (p' : Reduced.Package.t) : option Package.t :=
      match p' with
      | (ReducedN.Orig m, ReducedV.Orig v) => Some (m, v)
      | _ => None
      end.

    Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
    Proof. intros [m v]; reflexivity. Qed.

    Lemma tryInvPkg_some : forall (p' : Reduced.Package.t) (p : Package.t),
        tryInvPkg p' = Some p -> embedPkg p = p'.
    Proof.
      intros [n' v'] p H; destruct n', v'; cbn [tryInvPkg] in H;
        try discriminate.
      injection H as <-; reflexivity.
    Qed.

    Module SOtp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
    Lemma embedPkg_injective : forall p q : Package.t,
        embedPkg p = embedPkg q -> p = q.
    Proof. exact (SOtp.emb_injective tryInvPkg embedPkg tryInvPkg_embed). Qed.
    Definition packageFormulaResolution (S : Reduced.PackageSet.t) :
        PackageSet.t :=
      SOtp.filterMap tryInvPkg S.

    Lemma mem_packageFormulaResolution :
        forall (S : Reduced.PackageSet.t) (p : Package.t),
        PackageSet.In p (packageFormulaResolution S) <->
          Reduced.PackageSet.In (embedPkg p) S.
    Proof.
      unfold packageFormulaResolution.
      exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Definition SyntheticName (n : ReducedN.t) : Prop :=
      exists chis, n = ReducedN.Disjunct chis.

    Lemma arisingPkgs_name_classify_aux : forall psi : Formula,
        (forall (p : Reduced.Package.t) (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (arisingPkgs p psi) ->
              SyntheticName n) /\
        (forall (p : Reduced.Package.t) (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (arisingNeg p psi) ->
              SyntheticName n) /\
        (forall (n' : ReducedN.t) (i : nat) (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (arisingDisj n' i psi) ->
              SyntheticName n) /\
        (forall (n' : ReducedN.t) (i : nat) (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (arisingConjNeg n' i psi) ->
              SyntheticName n).
    Proof.
      unfold SyntheticName;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
      - split4; intros; exfalso; eapply SOpt.empty_in; eassumption.
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros p n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ _ H) | exact (IHb1 _ _ _ H)].
        + intros p n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [apply mem_idxPkgs in H; destruct H as [j [_ E]];
             injection E as -> _; eauto |].
          apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ _ H) | exact (IHb4 _ _ _ _ H)].
        + intros n' i n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ _ H) | exact (IHb1 _ _ _ H)].
        + intros n' i n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ _ H) | exact (IHb4 _ _ _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros p n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [apply mem_idxPkgs in H; destruct H as [j [_ E]];
             injection E as -> _; eauto |].
          apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ _ H) | exact (IHb3 _ _ _ _ H)].
        + intros p n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ _ H) | exact (IHb2 _ _ _ H)].
        + intros n' i n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ _ H) | exact (IHb3 _ _ _ _ H)].
        + intros n' i n v H; simpl in H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ _ H) | exact (IHb2 _ _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
        + intros p n v H; exact (IHa2 _ _ _ H).
        + intros p n v H; exact (IHa1 _ _ _ H).
        + intros n' i n v H; exact (IHa2 _ _ _ H).
        + intros n' i n v H; exact (IHa1 _ _ _ H).
    Qed.

    Lemma arisingPkgs_not_orig :
        forall (p : Reduced.Package.t) (psi : Formula) m v,
        ~ Reduced.PackageSet.In (ReducedN.Orig m, v) (arisingPkgs p psi).
    Proof.
      intros p psi m v H.
      destruct (proj1 (arisingPkgs_name_classify_aux psi) _ _ _ H) as [chis E];
        discriminate.
    Qed.

    Lemma embedPkg_mem_reduceReal : forall (p : Package.t) I,
        Reduced.PackageSet.In (embedPkg p) (reduceReal I) ->
          PackageSet.In p (inst_real I).
    Proof.
      intros [n' v] I H; apply mem_reduceReal in H.
      destruct H as [[q [HqR Hq]] | [[q [psi [_ Hp']]] | [n [_ [_ Hp']]]]].
      - apply embedPkg_injective in Hq as ->; exact HqR.
      - exfalso; exact (arisingPkgs_not_orig _ _ _ _ Hp').
      - discriminate Hp'.
    Qed.

    Definition AgreesOn (S : Reduced.PackageSet.t) (S_Psi : PackageSet.t) :
        Prop :=
      forall m v,
        (AbsentNames.hasAbsent m = true \/
         exists u, Reduced.PackageSet.In (ReducedN.Orig m, ReducedV.Orig u)
           S) ->
        (PackageSet.In (m, v) S_Psi <->
         Reduced.PackageSet.In (ReducedN.Orig m, ReducedV.Orig v) S).

    Lemma agreesOn_resolution : forall S,
        AgreesOn S (packageFormulaResolution S).
    Proof.
      intros S m v _; rewrite mem_packageFormulaResolution; reflexivity.
    Qed.

    Lemma encode_satisfies :
        forall (R : Reduced.PackageSet.t) (D : Reduced.DependencyRel.t)
                                    (r : Reduced.Package.t)
                                      (S : Reduced.PackageSet.t) S_Psi,
        Reduced.IsResolution (Reduced.MkInst R D r) S -> AgreesOn S S_Psi ->
        forall (Vq : N.t -> VSet.t) (q : Reduced.Package.t) (psi : Formula),
          (forall d, Reduced.DependencyRel.In d (encode Vq q psi) ->
            Reduced.DependencyRel.In d D) ->
          Reduced.PackageSet.In q S ->
          Satisfies S_Psi psi.
    Proof.
      intros R D r S S_Psi Hres HM Vq; destruct Hres as [Hsub Hroot Hdep Huniq].
      cut (forall psi : Formula,
        (forall q : Reduced.Package.t,
            (forall d, Reduced.DependencyRel.In d (encode Vq q psi) ->
              Reduced.DependencyRel.In d D) ->
            Reduced.PackageSet.In q S -> Satisfies S_Psi psi) /\
        (forall q : Reduced.Package.t,
            (forall d, Reduced.DependencyRel.In d (encodeNNFneg Vq q psi) ->
               Reduced.DependencyRel.In d D) ->
            Reduced.PackageSet.In q S -> ~ Satisfies S_Psi psi) /\
        (forall (n : ReducedN.t) (i0 i : nat),
            (forall d, Reduced.DependencyRel.In d (encodeDisj Vq n i0 psi) ->
               Reduced.DependencyRel.In d D) ->
            Reduced.PackageSet.In (n, ReducedV.Idx i) S ->
            i0 <= i -> i < i0 + List.length (spine psi) ->
            Satisfies S_Psi psi) /\
        (forall (n : ReducedN.t) (i0 i : nat),
            (forall d,
                Reduced.DependencyRel.In d (encodeConjNeg Vq n i0 psi) ->
                  Reduced.DependencyRel.In d D) ->
            Reduced.PackageSet.In (n, ReducedV.Idx i) S ->
            i0 <= i -> i < i0 + List.length (negSpine psi) ->
            ~ Satisfies S_Psi psi)).
      { intros H q psi; exact (proj1 (H psi) q). }
      assert (Hpos : forall (q : Reduced.Package.t) m vs,
                 Reduced.DependencyRel.In (q, (ReducedN.Orig m, embedVS vs))
                   D ->
                 Reduced.PackageSet.In q S ->
                 Satisfies S_Psi (FAtom m vs)).
      { intros q m vs Hd HqS.
        destruct (Hdep q HqS _ _ Hd) as [w [Hw HwS]].
        unfold embedVS in Hw; apply SOvv.mem_map in Hw;
          destruct Hw as [v [Hv ->]].
        exists v; split; [exact Hv |].
        apply (HM m v); [right; exists v; exact HwS | exact HwS]. }
      assert (Hneg : forall (q : Reduced.Package.t) m vs,
                 Reduced.DependencyRel.In
                   (q, (ReducedN.Orig m, complementVS Vq m vs)) D ->
                 Reduced.PackageSet.In q S ->
                 ~ Satisfies S_Psi (FAtom m vs)).
      { intros q m vs Hd HqS.
        destruct (Hdep q HqS _ _ Hd) as [w [Hw HwS]].
        intros [v [Hv HvM]].
        apply mem_complementVS in Hw.
        destruct Hw as [[-> Ha] | [u [_ [Hnv ->]]]].
        - apply (HM m v (or_introl Ha)) in HvM.
          assert (E := Huniq _ _ _ HwS HvM); discriminate E.
        - apply (HM m v (or_intror (ex_intro _ u HwS))) in HvM.
          assert (E := Huniq _ _ _ HwS HvM); injection E as ->.
          exact (Hnv Hv). }
      induction psi
        as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
      - split4.
        + intros q Henc HqS; apply (Hpos q); [| exact HqS].
          apply Henc; simpl; apply SOed.singleton_in; reflexivity.
        + intros q Henc HqS; apply (Hneg q m vs); [| exact HqS].
          apply Henc; simpl; apply SOed.singleton_in; reflexivity.
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt.
          assert (i = i0) as -> by lia.
          apply (Hpos (n, ReducedV.Idx i0)); [| exact HiS].
          apply Henc; simpl; apply SOed.singleton_in; reflexivity.
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt.
          assert (i = i0) as -> by lia.
          apply (Hneg (n, ReducedV.Idx i0) m vs); [| exact HiS].
          apply Henc; simpl; apply SOed.singleton_in; reflexivity.
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros q Henc HqS; simpl; split.
          * apply (IHa1 q); [| exact HqS].
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          * apply (IHb1 q); [| exact HqS].
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; right; exact Hd.
        + intros q Henc HqS; simpl.
          set (n := ReducedN.Disjunct (FNeg psiL :: negSpine psiR)).
          assert (Hd : Reduced.DependencyRel.In
                    (q, (n, idxSet
                           (List.length (FNeg psiL :: negSpine psiR)))) D).
          { apply Henc; simpl; apply SOed.add_in; left; reflexivity. }
          destruct (Hdep q HqS _ _ Hd) as [w [Hw HwS]].
          apply mem_idxSet in Hw; destruct Hw as [i [Hi ->]].
          simpl in Hi; intros [HsatA HsatB].
          destruct i as [| i'].
          * refine (IHa2 (n, ReducedV.Idx 0) _ HwS HsatA).
            intros d Hd'; apply Henc; simpl; apply SOed.add_in; right;
              apply Reduced.DependencyRel.union_spec; left; exact Hd'.
          * refine (IHb4 n 1 (Datatypes.S i') _ HwS _ _ HsatB); [| lia | simpl; lia].
            intros d Hd'; apply Henc; simpl; apply SOed.add_in; right;
              apply Reduced.DependencyRel.union_spec; right; exact Hd'.
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt.
          assert (i = i0) as -> by lia; simpl; split.
          * apply (IHa1 (n, ReducedV.Idx i0)); [| exact HiS].
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          * apply (IHb1 (n, ReducedV.Idx i0)); [| exact HiS].
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; right; exact Hd.
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt; simpl.
          intros [HsatA HsatB].
          destruct (Nat_as_OT.eq_dec i i0) as [-> | Hne].
          * refine (IHa2 (n, ReducedV.Idx i0) _ HiS HsatA).
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          * refine (IHb4 n (Datatypes.S i0) i _ HiS _ _ HsatB); [| lia | lia].
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; right; exact Hd.
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros q Henc HqS; simpl.
          set (n := ReducedN.Disjunct (psiL :: spine psiR)).
          assert (Hd : Reduced.DependencyRel.In
                    (q, (n, idxSet (List.length (psiL :: spine psiR)))) D).
          { apply Henc; simpl; apply SOed.add_in; left; reflexivity. }
          destruct (Hdep q HqS _ _ Hd) as [w [Hw HwS]].
          apply mem_idxSet in Hw; destruct Hw as [i [Hi ->]].
          simpl in Hi; destruct i as [| i'].
          * left; apply (IHa1 (n, ReducedV.Idx 0)); [| exact HwS].
            intros d Hd'; apply Henc; simpl; apply SOed.add_in; right;
              apply Reduced.DependencyRel.union_spec; left; exact Hd'.
          * right; refine (IHb3 n 1 (Datatypes.S i') _ HwS _ _); [| lia | simpl; lia].
            intros d Hd'; apply Henc; simpl; apply SOed.add_in; right;
              apply Reduced.DependencyRel.union_spec; right; exact Hd'.
        + intros q Henc HqS; simpl; intros [HsatA | HsatB].
          * refine (IHa2 q _ HqS HsatA).
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          * refine (IHb2 q _ HqS HsatB).
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; right; exact Hd.
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt; simpl.
          destruct (Nat_as_OT.eq_dec i i0) as [-> | Hne].
          * left; apply (IHa1 (n, ReducedV.Idx i0)); [| exact HiS].
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          * right; refine (IHb3 n (Datatypes.S i0) i _ HiS _ _); [| lia | lia].
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; right; exact Hd.
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt.
          assert (i = i0) as -> by lia; simpl; intros [HsatA | HsatB].
          * refine (IHa2 (n, ReducedV.Idx i0) _ HiS HsatA).
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          * refine (IHb2 (n, ReducedV.Idx i0) _ HiS HsatB).
            intros d Hd; apply Henc; simpl;
              apply Reduced.DependencyRel.union_spec; right; exact Hd.
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
        + intros q Henc HqS; exact (IHa2 q Henc HqS).
        + intros q Henc HqS; simpl; intro Hn; exact (Hn (IHa1 q Henc HqS)).
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt.
          assert (i = i0) as -> by lia.
          exact (IHa2 (n, ReducedV.Idx i0) Henc HiS).
        + intros n i0 i Henc HiS Hle Hlt; simpl in Hlt.
          assert (i = i0) as -> by lia; simpl; intro Hn.
          exact (Hn (IHa1 (n, ReducedV.Idx i0) Henc HiS)).
    Qed.

    Theorem package_formula_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (packageFormulaResolution S).
    Proof.
      intros I S Hres.
      assert (H := Hres); destruct H as [Hsub Hroot Hdep Huniq].
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      constructor.
      - intros p Hp; apply mem_packageFormulaResolution in Hp.
        exact (embedPkg_mem_reduceReal p I (Hsub _ Hp)).
      - apply mem_packageFormulaResolution; exact Hroot.
      - intros p Hp psi Hdf.
        apply mem_packageFormulaResolution in Hp.
        apply (encode_satisfies _ _ _ _ _ Hres (agreesOn_resolution S)
                 (Source.versions (inst_real I)) (embedPkg p) psi);
          [| exact Hp].
        intros d Hd; apply mem_reduceDeps;
          exists p, psi; split; [exact Hdf | exact Hd].
      - intros m v v' Hv Hv'.
        apply mem_packageFormulaResolution in Hv, Hv'.
        unfold embedPkg in Hv, Hv'; simpl in Hv, Hv'.
        assert (E := Huniq _ _ _ Hv Hv').
        injection E as E; exact E.
    Qed.

    Lemma package_formula_soundness_agree :
      forall I (S : Reduced.PackageSet.t) S_Psi,
        Reduced.IsResolution (reduce I) S ->
        AgreesOn S S_Psi ->
        forall p psi, PackageSet.In p (packageFormulaResolution S) ->
          DependencyRel.In (p, psi) (inst_deps I) -> Satisfies S_Psi psi.
    Proof.
      intros I S S_Psi Hres HM p psi Hp Hdf.
      apply mem_packageFormulaResolution in Hp.
      apply (encode_satisfies _ _ _ _ _ Hres HM (Source.versions (inst_real I))
               (embedPkg p) psi); [| exact Hp].
      intros d Hd; apply mem_reduceDeps; exists p, psi.
      split; [exact Hdf | exact Hd].
    Qed.

    Fixpoint firstSatIdx (S : PackageSet.t) (chis : list Formula) : nat :=
      match chis with
      | nil => 0
      | _ :: nil => 0
      | chi :: chis' =>
          if satisfiesb S chi then 0 else Datatypes.S (firstSatIdx S chis')
      end.

    Fixpoint witnessSet (S : PackageSet.t) (psi : Formula) :
        Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          Reduced.PackageSet.union (witnessSet S psiL) (witnessSet S psiR)
      | FDisj psiL psiR =>
          Reduced.PackageSet.add
            (ReducedN.Disjunct (psiL :: spine psiR),
             ReducedV.Idx (firstSatIdx S (psiL :: spine psiR)))
            (if satisfiesb S psiL then witnessSet S psiL else takenDisj S psiR)
      | FNeg psi' => witnessSetNeg S psi'
      end
    with takenDisj (S : PackageSet.t) (psi : Formula) : Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          Reduced.PackageSet.union (witnessSet S psiL) (witnessSet S psiR)
      | FDisj psiL psiR =>
          if satisfiesb S psiL then witnessSet S psiL else takenDisj S psiR
      | FNeg psi' => witnessSetNeg S psi'
      end
    with witnessSetNeg (S : PackageSet.t) (psi : Formula) :
      Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          Reduced.PackageSet.add
            (ReducedN.Disjunct (FNeg psiL :: negSpine psiR),
             ReducedV.Idx (firstSatIdx S (FNeg psiL :: negSpine psiR)))
            (if satisfiesb S psiL then takenConjNeg S psiR
             else witnessSetNeg S psiL)
      | FDisj psiL psiR =>
          Reduced.PackageSet.union (witnessSetNeg S psiL) (witnessSetNeg S psiR)
      | FNeg psi' => witnessSet S psi'
      end
    with takenConjNeg (S : PackageSet.t) (psi : Formula) :
      Reduced.PackageSet.t :=
      match psi with
      | FAtom _ _ => Reduced.PackageSet.empty
      | FConj psiL psiR =>
          if satisfiesb S psiL then takenConjNeg S psiR
          else witnessSetNeg S psiL
      | FDisj psiL psiR =>
          Reduced.PackageSet.union (witnessSetNeg S psiL) (witnessSetNeg S psiR)
      | FNeg psi' => witnessSet S psi'
      end.

    Lemma witnessSet_disj_eq : forall S psiL psiR,
        witnessSet S (FDisj psiL psiR) =
        Reduced.PackageSet.add
          (ReducedN.Disjunct (psiL :: spine psiR),
           ReducedV.Idx (firstSatIdx S (psiL :: spine psiR)))
          (takenDisj S (FDisj psiL psiR)).
    Proof. reflexivity. Qed.

    Lemma witnessSetNeg_conj_eq : forall S psiL psiR,
        witnessSetNeg S (FConj psiL psiR) =
        Reduced.PackageSet.add
          (ReducedN.Disjunct (FNeg psiL :: negSpine psiR),
           ReducedV.Idx (firstSatIdx S (FNeg psiL :: negSpine psiR)))
          (takenConjNeg S (FConj psiL psiR)).
    Proof. reflexivity. Qed.

    Lemma takenDisj_disj_eq : forall S psiL psiR,
        takenDisj S (FDisj psiL psiR) =
        (if satisfiesb S psiL then witnessSet S psiL else takenDisj S psiR).
    Proof. reflexivity. Qed.

    Lemma takenConjNeg_conj_eq : forall S psiL psiR,
        takenConjNeg S (FConj psiL psiR) =
        (if satisfiesb S psiL then takenConjNeg S psiR
         else witnessSetNeg S psiL).
    Proof. reflexivity. Qed.

    Lemma firstSatIdx_lt : forall S chis,
        chis <> nil -> firstSatIdx S chis < List.length chis.
    Proof.
      intros S chis; induction chis as [| chi chis IH]; intro Hne.
      - contradiction Hne; reflexivity.
      - destruct chis as [| chi' chis']; [simpl; lia |].
        change (firstSatIdx S (chi :: chi' :: chis'))
          with (if satisfiesb S chi then 0
                else Datatypes.S (firstSatIdx S (chi' :: chis'))).
        assert (Hlt : firstSatIdx S (chi' :: chis') <
                        List.length (chi' :: chis'))
          by (apply IH; discriminate).
        destruct (satisfiesb S chi); simpl List.length in *; lia.
    Qed.

    Lemma spine_nonnil : forall psi, spine psi <> nil.
    Proof. intro psi; destruct psi; simpl; discriminate. Qed.

    Lemma negSpine_nonnil : forall psi, negSpine psi <> nil.
    Proof. intro psi; destruct psi; simpl; discriminate. Qed.

    Lemma firstSatIdx_cons : forall S chi chis,
        chis <> nil ->
        firstSatIdx S (chi :: chis) =
        (if satisfiesb S chi then 0 else Datatypes.S (firstSatIdx S chis)).
    Proof.
      intros S chi [| chi' chis'] Hne;
        [contradiction Hne; reflexivity | reflexivity].
    Qed.

    Lemma takenDisj_firstSat : forall S psi,
        Satisfies S psi ->
        exists chi,
          List.nth_error (spine psi) (firstSatIdx S (spine psi)) =
            Some chi /\
          Satisfies S chi /\
          Reduced.PackageSet.Subset (witnessSet S chi) (takenDisj S psi).
    Proof.
      intros S psi;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
        intro Hsat;
        try (eexists; split; [reflexivity |]; split;
             [exact Hsat | intros p Hp; exact Hp]).
      cbn [spine];
        rewrite (firstSatIdx_cons S psiL (spine psiR)
            (spine_nonnil psiR)).
      destruct (satisfiesb S psiL) eqn:Ea.
      - exists psiL; split; [reflexivity |]; split;
          [apply satisfiesb_iff; exact Ea |].
        intros p Hp; simpl; rewrite Ea; exact Hp.
      - assert (Hb : Satisfies S psiR).
        { destruct Hsat as [Ha | Hb]; [| exact Hb].
          exfalso; exact (proj1 (satisfiesb_false_iff S psiL) Ea Ha). }
        destruct (IHb Hb) as [chi [Hg [Hsg Hsub]]].
        exists chi; split; [exact Hg |]; split; [exact Hsg |].
        intros p Hp; simpl; rewrite Ea; exact (Hsub p Hp).
    Qed.

    Lemma takenConjNeg_firstSat : forall S psi,
        ~ Satisfies S psi ->
        exists chi,
          List.nth_error (negSpine psi) (firstSatIdx S (negSpine psi)) =
            Some chi /\
          Satisfies S chi /\
          Reduced.PackageSet.Subset (witnessSet S chi) (takenConjNeg S psi).
    Proof.
      intros S psi;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
        intro Hsat;
        try (eexists; split; [reflexivity |]; split;
             [exact Hsat | intros p Hp; exact Hp]).
      cbn [negSpine];
        rewrite (firstSatIdx_cons S (FNeg psiL) (negSpine psiR)
                   (negSpine_nonnil psiR)).
      destruct (satisfiesb S psiL) eqn:Ea.
      - assert (Hb : ~ Satisfies S psiR).
        { intro Hb; apply Hsat; split;
            [apply satisfiesb_iff; exact Ea | exact Hb]. }
        destruct (IHb Hb) as [chi [Hg [Hsg Hsub]]].
        exists chi; split;
          [change (satisfiesb S (FNeg psiL)) with (negb (satisfiesb S psiL));
           rewrite Ea; exact Hg |]; split; [exact Hsg |].
        intros p Hp; simpl; rewrite Ea; exact (Hsub p Hp).
      - exists (FNeg psiL); split;
          [change (satisfiesb S (FNeg psiL)) with (negb (satisfiesb S psiL));
           rewrite Ea; reflexivity |]; split;
          [apply satisfiesb_false_iff; exact Ea |].
        intros p Hp; simpl; rewrite Ea; exact Hp.
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t)
      : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (SOpt.map embedPkg S)
        (Reduced.PackageSet.union
           (SOet.unionMap (fun '(p, psi) =>
                if PackageSet.mem p S then witnessSet S psi else
                  Reduced.PackageSet.empty)
              (inst_deps I))
           (absentPkgs
              (Source.absentIn S (instNames (inst_real I) (inst_deps I))))).

    Lemma witnessSet_subset_arisingPkgs_aux : forall S psi,
        (forall p : Reduced.Package.t,
            Reduced.PackageSet.Subset (witnessSet S psi) (arisingPkgs p psi)) /\
        (forall p : Reduced.Package.t,
            Reduced.PackageSet.Subset (witnessSetNeg S psi)
              (arisingNeg p psi)) /\
        (forall (n : ReducedN.t) (i : nat),
            Reduced.PackageSet.Subset (takenDisj S psi)
              (arisingDisj n i psi)) /\
        (forall (n : ReducedN.t) (i : nat),
            Reduced.PackageSet.Subset (takenConjNeg S psi)
              (arisingConjNeg n i psi)).
    Proof.
      intros S psi;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
      - split4; intros; intros q H; exfalso; exact (SOpt.empty_in _ H).
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros p q; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H;
              apply Reduced.PackageSet.union_spec;
            destruct H as [H | H];
            [left; exact (IHa1 p _ H) | right; exact (IHb1 p _ H)].
        + intros p q; rewrite witnessSetNeg_conj_eq; intro H;
            apply SOpt.add_in in H; simpl arisingNeg;
            apply Reduced.PackageSet.union_spec.
          destruct H as [-> | H].
          * left; apply mem_idxPkgs;
              exists (firstSatIdx S (FNeg psiL :: negSpine psiR));
              split; [apply firstSatIdx_lt; discriminate | reflexivity].
          * right; revert H; rewrite takenConjNeg_conj_eq;
              destruct (satisfiesb S psiL); intro H;
              apply Reduced.PackageSet.union_spec;
              [right; exact (IHb4 _ _ _ H) | left; exact (IHa2 _ _ H)].
        + intros n i q; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H;
              apply Reduced.PackageSet.union_spec;
            destruct H as [H | H];
            [left; exact (IHa1 _ _ H) | right; exact (IHb1 _ _ H)].
        + intros n i q; rewrite takenConjNeg_conj_eq; simpl arisingConjNeg;
            destruct (satisfiesb S psiL); intro H;
            apply Reduced.PackageSet.union_spec;
            [right; exact (IHb4 _ _ _ H) | left; exact (IHa2 _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros p q; rewrite witnessSet_disj_eq; intro H;
            apply SOpt.add_in in H; simpl arisingPkgs;
            apply Reduced.PackageSet.union_spec.
          destruct H as [-> | H].
          * left; apply mem_idxPkgs;
              exists (firstSatIdx S (psiL :: spine psiR));
              split; [apply firstSatIdx_lt; discriminate | reflexivity].
          * right; revert H; rewrite takenDisj_disj_eq;
              destruct (satisfiesb S psiL); intro H;
              apply Reduced.PackageSet.union_spec;
              [left; exact (IHa1 _ _ H) | right; exact (IHb3 _ _ _ H)].
        + intros p q; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H;
              apply Reduced.PackageSet.union_spec;
            destruct H as [H | H];
            [left; exact (IHa2 p _ H) | right; exact (IHb2 p _ H)].
        + intros n i q; rewrite takenDisj_disj_eq; simpl arisingDisj;
            destruct (satisfiesb S psiL); intro H;
            apply Reduced.PackageSet.union_spec;
            [left; exact (IHa1 _ _ H) | right; exact (IHb3 _ _ _ H)].
        + intros n i q; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H;
              apply Reduced.PackageSet.union_spec;
            destruct H as [H | H];
            [left; exact (IHa2 _ _ H) | right; exact (IHb2 _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
        + intros p q; exact (IHa2 p q).
        + intros p q; exact (IHa1 p q).
        + intros n i q; exact (IHa2 _ q).
        + intros n i q; exact (IHa1 _ q).
    Qed.

    Lemma witnessSet_subset_arisingPkgs : forall S (p : Reduced.Package.t) psi,
        Reduced.PackageSet.Subset (witnessSet S psi) (arisingPkgs p psi).
    Proof.
      intros S p psi;
        exact (proj1 (witnessSet_subset_arisingPkgs_aux S psi) p).
    Qed.

    Lemma witnessSet_disjunct_det_aux : forall S psi,
        (forall chis v,
            Reduced.PackageSet.In (ReducedN.Disjunct chis, v)
              (witnessSet S psi) ->
            v = ReducedV.Idx (firstSatIdx S chis)) /\
        (forall chis v,
            Reduced.PackageSet.In (ReducedN.Disjunct chis, v)
              (witnessSetNeg S psi) ->
            v = ReducedV.Idx (firstSatIdx S chis)) /\
        (forall chis v,
            Reduced.PackageSet.In (ReducedN.Disjunct chis, v)
              (takenDisj S psi) ->
            v = ReducedV.Idx (firstSatIdx S chis)) /\
        (forall chis v,
            Reduced.PackageSet.In (ReducedN.Disjunct chis, v)
              (takenConjNeg S psi) ->
            v = ReducedV.Idx (firstSatIdx S chis)).
    Proof.
      intros S psi;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
      - split4; intros chis v; simpl; intro H;
          exfalso; exact (SOpt.empty_in _ H).
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros chis v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ H) | exact (IHb1 _ _ H)].
        + intros chis v; rewrite witnessSetNeg_conj_eq; intro H;
            apply SOpt.add_in in H; destruct H as [H | H];
            [injection H as -> ->; reflexivity |].
          revert H; rewrite takenConjNeg_conj_eq; destruct (satisfiesb S psiL);
            intro H; [exact (IHb4 _ _ H) | exact (IHa2 _ _ H)].
        + intros chis v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ H) | exact (IHb1 _ _ H)].
        + intros chis v; rewrite takenConjNeg_conj_eq;
            destruct (satisfiesb S psiL);
            intro H; [exact (IHb4 _ _ H) | exact (IHa2 _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros chis v; rewrite witnessSet_disj_eq; intro H;
            apply SOpt.add_in in H; destruct H as [H | H];
            [injection H as -> ->; reflexivity |].
          revert H; rewrite takenDisj_disj_eq; destruct (satisfiesb S psiL);
            intro H; [exact (IHa1 _ _ H) | exact (IHb3 _ _ H)].
        + intros chis v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ H) | exact (IHb2 _ _ H)].
        + intros chis v; rewrite takenDisj_disj_eq;
            destruct (satisfiesb S psiL);
            intro H; [exact (IHa1 _ _ H) | exact (IHb3 _ _ H)].
        + intros chis v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ H) | exact (IHb2 _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4;
          intros chis v; [exact (IHa2 chis v) | exact (IHa1 chis v)
                       | exact (IHa2 chis v) | exact (IHa1 chis v)].
    Qed.

    Lemma witnessSet_disjunct_det : forall S psi chis v,
        Reduced.PackageSet.In (ReducedN.Disjunct chis, v) (witnessSet S psi) ->
        v = ReducedV.Idx (firstSatIdx S chis).
    Proof.
      intros S psi; exact (proj1 (witnessSet_disjunct_det_aux S psi)).
    Qed.

    Lemma witnessSet_name_classify_aux : forall S psi,
        (forall (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (witnessSet S psi) ->
              SyntheticName n) /\
        (forall (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (witnessSetNeg S psi) ->
              SyntheticName n) /\
        (forall (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (takenDisj S psi) ->
              SyntheticName n) /\
        (forall (n : ReducedN.t) (v : ReducedV.t),
            Reduced.PackageSet.In (n, v) (takenConjNeg S psi) ->
              SyntheticName n).
    Proof.
      unfold SyntheticName; intros S psi;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
      - split4; intros n v; simpl; intro H;
          exfalso; exact (SOpt.empty_in _ H).
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros n v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ H) | exact (IHb1 _ _ H)].
        + intros n v; rewrite witnessSetNeg_conj_eq; intro H;
            apply SOpt.add_in in H; destruct H as [H | H];
            [injection H as -> _; eauto |].
          revert H; rewrite takenConjNeg_conj_eq; destruct (satisfiesb S psiL);
            intro H; [exact (IHb4 _ _ H) | exact (IHa2 _ _ H)].
        + intros n v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa1 _ _ H) | exact (IHb1 _ _ H)].
        + intros n v; rewrite takenConjNeg_conj_eq;
            destruct (satisfiesb S psiL);
            intro H; [exact (IHb4 _ _ H) | exact (IHa2 _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros n v; rewrite witnessSet_disj_eq; intro H;
            apply SOpt.add_in in H; destruct H as [H | H];
            [injection H as -> _; eauto |].
          revert H; rewrite takenDisj_disj_eq; destruct (satisfiesb S psiL);
            intro H; [exact (IHa1 _ _ H) | exact (IHb3 _ _ H)].
        + intros n v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ H) | exact (IHb2 _ _ H)].
        + intros n v; rewrite takenDisj_disj_eq; destruct (satisfiesb S psiL);
            intro H; [exact (IHa1 _ _ H) | exact (IHb3 _ _ H)].
        + intros n v; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [exact (IHa2 _ _ H) | exact (IHb2 _ _ H)].
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4; intros n v;
          [exact (IHa2 n v) | exact (IHa1 n v)
          | exact (IHa2 n v) | exact (IHa1 n v)].
    Qed.

    Lemma witnessSet_not_orig : forall S psi m v,
        ~ Reduced.PackageSet.In (ReducedN.Orig m, v) (witnessSet S psi).
    Proof.
      intros S psi m v H.
      destruct (proj1 (witnessSet_name_classify_aux S psi) _ _ H) as [chis E];
        discriminate.
    Qed.

    Lemma mem_coreResolution : forall S I (p' : Reduced.Package.t),
        Reduced.PackageSet.In p' (coreResolution I S) <->
        (exists p, PackageSet.In p S /\ p' = embedPkg p) \/
        (exists p psi, DependencyRel.In (p, psi) (inst_deps I) /\
                     PackageSet.In p S /\
                     Reduced.PackageSet.In p' (witnessSet S psi)) \/
        (exists n, NSet.In n (instNames (inst_real I) (inst_deps I)) /\
          AbsentNames.hasAbsent n = true /\
                   (forall u, ~ PackageSet.In (n, u) S) /\
                   p' = (ReducedN.Orig n, ReducedV.Bot)).
    Proof.
      intros S I p'; unfold coreResolution.
      rewrite !Reduced.PackageSet.union_spec, SOpt.mem_map, SOet.mem_unionMap,
        mem_absentPkgs.
      split.
      - intros [H | [[[q psi] [He Hp']] | [n [Hn [Ha ->]]]]];
          [left; exact H | |].
        + right; left; cbn beta iota in Hp'.
          destruct (PackageSet.mem q S) eqn:E;
            [| exfalso; exact (SOpt.empty_in _ Hp')].
          exists q, psi; split; [exact He |];
            split; [apply PackageSet.mem_spec; exact E | exact Hp'].
        + right; right; apply Source.mem_absentIn in Hn;
            destruct Hn as [Hn Hnone].
          exists n; auto.
      - intros [H | [[q [psi [Hd [HqS Hp']]]] | [n [Hn [Ha [Hnone ->]]]]]];
          [left; exact H | |].
        + right; left; exists (q, psi); split; [exact Hd |].
          apply PackageSet.mem_spec in HqS; cbn beta iota;
            rewrite HqS; exact Hp'.
        + right; right; exists n; split; [| split; [exact Ha | reflexivity]].
          apply Source.mem_absentIn; auto.
    Qed.

    Theorem package_formula_retraction : forall I S,
        packageFormulaResolution (coreResolution I S) = S.
    Proof.
      intros I S; apply PackageSet.ext; intro p.
      rewrite mem_packageFormulaResolution, mem_coreResolution.
      split.
      - intros [[q [Hq E]] | [[q [psi [_ [_ Hw]]]] | [n [_ [_ E]]]]].
        + apply embedPkg_injective in E; subst q; exact Hq.
        + destruct p as [m v]; exfalso.
          exact (witnessSet_not_orig _ _ _ _ Hw).
        + destruct p as [m v]; discriminate (proj2 E).
      - intro Hp; left; exists p; split; [exact Hp | reflexivity].
    Qed.

    Lemma witnessSet_subset_coreResolution : forall S I p psi,
        DependencyRel.In (p, psi) (inst_deps I) -> PackageSet.In p S ->
        Reduced.PackageSet.Subset (witnessSet S psi) (coreResolution I S).
    Proof.
      intros S I p psi Hd HpS q Hq; apply mem_coreResolution; right; left.
      exists p, psi; auto.
    Qed.

    Ltac pick_alt H nav :=
      let g0 := fresh "g0" in let Hg0 := fresh "Hg0" in
      let Hs0 := fresh "Hs0" in let Hu0 := fresh "Hu0" in
      destruct H as [g0 [Hg0 [Hs0 Hu0]]];
      exists g0; split; [exact Hg0 |]; split; [exact Hs0 |];
      let y0 := fresh "y0" in let Hy0 := fresh "Hy0" in
      intros y0 Hy0; nav; exact (Hu0 y0 Hy0).

    Lemma witnessSet_disj_mono_aux : forall S psi,
        (Satisfies S psi ->
         forall chis i,
           Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
             (witnessSet S psi) ->
           exists chi, List.nth_error chis i = Some chi /\ Satisfies S chi /\
             Reduced.PackageSet.Subset (witnessSet S chi) (witnessSet S psi)) /\
        (~ Satisfies S psi ->
         forall chis i,
           Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
             (witnessSetNeg S psi) ->
           exists chi, List.nth_error chis i = Some chi /\ Satisfies S chi /\
             Reduced.PackageSet.Subset (witnessSet S chi)
               (witnessSetNeg S psi)) /\
        (Satisfies S psi ->
         forall chis i,
           Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
             (takenDisj S psi) ->
           exists chi, List.nth_error chis i = Some chi /\ Satisfies S chi /\
             Reduced.PackageSet.Subset (witnessSet S chi) (takenDisj S psi)) /\
        (~ Satisfies S psi ->
         forall chis i,
           Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
             (takenConjNeg S psi) ->
           exists chi, List.nth_error chis i = Some chi /\ Satisfies S chi /\
             Reduced.PackageSet.Subset (witnessSet S chi) (takenConjNeg S psi)).
    Proof.
      intros S psi;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
      - split4; intros Hyp chis i; simpl; intro H;
          exfalso; exact (SOpt.empty_in _ H).
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros Hyp chis i; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [pick_alt (IHa1 (proj1 Hyp) _ _ H)
               ltac:(apply Reduced.PackageSet.union_spec; left)
            | pick_alt (IHb1 (proj2 Hyp) _ _ H)
                ltac:(apply Reduced.PackageSet.union_spec; right)].
        + intros Hyp chis i; rewrite witnessSetNeg_conj_eq; intro H;
            apply SOpt.add_in in H; destruct H as [H | H].
          * injection H as -> ->;
              pick_alt (takenConjNeg_firstSat S (FConj psiL psiR) Hyp)
                ltac:(apply SOpt.add_in; right).
          * revert H; rewrite takenConjNeg_conj_eq;
              destruct (satisfiesb S psiL) eqn:Ea; intro H.
            -- assert (Hb : ~ Satisfies S psiR).
               { intro Hb; apply Hyp; split;
                   [apply satisfiesb_iff; exact Ea | exact Hb]. }
               pick_alt (IHb4 Hb _ _ H) ltac:(apply SOpt.add_in; right).
            -- pick_alt (IHa2 (proj1 (satisfiesb_false_iff S psiL) Ea) _ _ H)
                 ltac:(apply SOpt.add_in; right).
        + intros Hyp chis i; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
            [pick_alt (IHa1 (proj1 Hyp) _ _ H)
               ltac:(apply Reduced.PackageSet.union_spec; left)
            | pick_alt (IHb1 (proj2 Hyp) _ _ H)
                ltac:(apply Reduced.PackageSet.union_spec; right)].
        + intros Hyp chis i; rewrite takenConjNeg_conj_eq;
            destruct (satisfiesb S psiL) eqn:Ea; intro H.
          * assert (Hb : ~ Satisfies S psiR).
            { intro Hb; apply Hyp; split;
                [apply satisfiesb_iff; exact Ea | exact Hb]. }
            pick_alt (IHb4 Hb _ _ H) ltac:(idtac).
          * pick_alt (IHa2 (proj1 (satisfiesb_false_iff S psiL) Ea) _ _ H)
              ltac:(idtac).
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros Hyp chis i; rewrite witnessSet_disj_eq; intro H;
            apply SOpt.add_in in H; destruct H as [H | H].
          * injection H as -> ->;
              pick_alt (takenDisj_firstSat S (FDisj psiL psiR) Hyp)
                ltac:(apply SOpt.add_in; right).
          * revert H; rewrite takenDisj_disj_eq;
              destruct (satisfiesb S psiL) eqn:Ea; intro H.
            -- pick_alt (IHa1 (proj1 (satisfiesb_iff S psiL) Ea) _ _ H)
                 ltac:(apply SOpt.add_in; right).
            -- assert (Hb : Satisfies S psiR).
               { destruct Hyp as [Ha | Hb]; [| exact Hb].
                 exfalso; exact (proj1 (satisfiesb_false_iff S psiL) Ea Ha). }
               pick_alt (IHb3 Hb _ _ H) ltac:(apply SOpt.add_in; right).
        + intros Hyp chis i; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H].
          * pick_alt (IHa2 (fun Ha => Hyp (or_introl Ha)) _ _ H)
              ltac:(apply Reduced.PackageSet.union_spec; left).
          * pick_alt (IHb2 (fun Hb => Hyp (or_intror Hb)) _ _ H)
              ltac:(apply Reduced.PackageSet.union_spec; right).
        + intros Hyp chis i; rewrite takenDisj_disj_eq;
            destruct (satisfiesb S psiL) eqn:Ea; intro H.
          * pick_alt (IHa1 (proj1 (satisfiesb_iff S psiL) Ea) _ _ H)
              ltac:(idtac).
          * assert (Hb : Satisfies S psiR).
            { destruct Hyp as [Ha | Hb]; [| exact Hb].
              exfalso; exact (proj1 (satisfiesb_false_iff S psiL) Ea Ha). }
            pick_alt (IHb3 Hb _ _ H) ltac:(idtac).
        + intros Hyp chis i; simpl; intro H;
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H].
          * pick_alt (IHa2 (fun Ha => Hyp (or_introl Ha)) _ _ H)
              ltac:(apply Reduced.PackageSet.union_spec; left).
          * pick_alt (IHb2 (fun Hb => Hyp (or_intror Hb)) _ _ H)
              ltac:(apply Reduced.PackageSet.union_spec; right).
      - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4; intros Hyp chis i.
        + exact (IHa2 Hyp chis i).
        + exact (IHa1 (satisfies_double_neg S psi' Hyp) chis i).
        + exact (IHa2 Hyp chis i).
        + exact (IHa1 (satisfies_double_neg S psi' Hyp) chis i).
    Qed.

    Lemma coreResolution_disj : forall S I chis i,
        (forall p, PackageSet.In p S ->
         forall psi, DependencyRel.In (p, psi) (inst_deps I) ->
           Satisfies S psi) ->
        Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
          (coreResolution I S) ->
        exists chi, List.nth_error chis i = Some chi /\ Satisfies S chi /\
          Reduced.PackageSet.Subset (witnessSet S chi) (coreResolution I S).
    Proof.
      intros S I chis i Hclo H; apply mem_coreResolution in H.
      destruct H
        as [[p [_ Hp]] | [[p [psi [Hd [HpS Hw]]]] | [n [_ [_ [_ Hn]]]]]].
      - destruct p as [n v]; unfold embedPkg in Hp; discriminate.
      - assert (Hsat : Satisfies S psi) by exact (Hclo p HpS psi Hd).
        destruct (proj1 (witnessSet_disj_mono_aux S psi) Hsat chis i Hw)
          as [chi [Hchi [Hschi Hsubchi]]].
        exists chi; split; [exact Hchi |]; split; [exact Hschi |].
        intros q Hq;
          apply (witnessSet_subset_coreResolution S I p psi Hd HpS), Hsubchi;
          exact Hq.
      - discriminate Hn.
    Qed.

    Lemma encode_dep_closure_aux :
      forall (S_Psi : PackageSet.t) (Vq : N.t -> VSet.t) (ns : NSet.t)
        (S : Reduced.PackageSet.t),
        (forall p, PackageSet.In p S_Psi ->
          Reduced.PackageSet.In (embedPkg p) S) ->
        (forall m u, PackageSet.In (m, u) S_Psi -> VSet.In u (Vq m)) ->
        (forall m, NSet.In m ns -> AbsentNames.hasAbsent m = true ->
           (forall u, ~ PackageSet.In (m, u) S_Psi) ->
           Reduced.PackageSet.In (ReducedN.Orig m, ReducedV.Bot) S) ->
        (forall m, NSet.In m ns -> AbsentNames.hasAbsent m = false ->
           exists u, PackageSet.In (m, u) S_Psi) ->
        (forall chis i,
          Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i) S ->
           exists chi, List.nth_error chis i = Some chi /\
             Satisfies S_Psi chi /\
             Reduced.PackageSet.Subset (witnessSet S_Psi chi) S) ->
        forall psi : Formula,
          NSet.Subset (fnames psi) ns ->
          (forall q0 : Reduced.Package.t,
              ~ Reduced.PackageSet.In q0 S \/
              (Satisfies S_Psi psi /\
                 Reduced.PackageSet.Subset (witnessSet S_Psi psi) S) ->
              forall (q : Reduced.Package.t) (n : ReducedN_OT.t)
                (vs : Reduced.VSet.t),
                Reduced.DependencyRel.In (q, (n, vs)) (encode Vq q0 psi) ->
                Reduced.PackageSet.In q S ->
                exists v, Reduced.VSet.In v vs /\
                  Reduced.PackageSet.In (n, v) S) /\
          (forall q0 : Reduced.Package.t,
              ~ Reduced.PackageSet.In q0 S \/
              (~ Satisfies S_Psi psi /\
               Reduced.PackageSet.Subset (witnessSetNeg S_Psi psi) S) ->
              forall (q : Reduced.Package.t) (n : ReducedN_OT.t)
                (vs : Reduced.VSet.t),
                Reduced.DependencyRel.In (q, (n, vs))
                  (encodeNNFneg Vq q0 psi) ->
                Reduced.PackageSet.In q S ->
                exists v, Reduced.VSet.In v vs /\
                  Reduced.PackageSet.In (n, v) S) /\
          (forall (n' : ReducedN.t) (i0 : nat),
              (forall k chi, List.nth_error (spine psi) k = Some chi ->
                 ~ Reduced.PackageSet.In (n', ReducedV.Idx (i0 + k)) S \/
                 (Satisfies S_Psi chi /\
                  Reduced.PackageSet.Subset (witnessSet S_Psi chi) S)) ->
              forall (q : Reduced.Package.t) (n : ReducedN_OT.t)
                (vs : Reduced.VSet.t),
                Reduced.DependencyRel.In (q, (n, vs))
                  (encodeDisj Vq n' i0 psi) ->
                Reduced.PackageSet.In q S ->
                exists v, Reduced.VSet.In v vs /\
                  Reduced.PackageSet.In (n, v) S) /\
          (forall (n' : ReducedN.t) (i0 : nat),
              (forall k chi, List.nth_error (negSpine psi) k = Some chi ->
                 ~ Reduced.PackageSet.In (n', ReducedV.Idx (i0 + k)) S \/
                 (Satisfies S_Psi chi /\
                  Reduced.PackageSet.Subset (witnessSet S_Psi chi) S)) ->
              forall (q : Reduced.Package.t) (n : ReducedN_OT.t)
                (vs : Reduced.VSet.t),
                Reduced.DependencyRel.In (q, (n, vs))
                  (encodeConjNeg Vq n' i0 psi) ->
                Reduced.PackageSet.In q S ->
                exists v, Reduced.VSet.In v vs /\
                  Reduced.PackageSet.In (n, v) S).
    Proof.
      intros S_Psi Vq ns S Hemb HVq Hbot Htot Hdisj psi.
      assert (Hneg : forall m vs,
                 NSet.In m ns ->
                 ~ Satisfies S_Psi (FAtom m vs) ->
                 exists v, Reduced.VSet.In v (complementVS Vq m vs) /\
                           Reduced.PackageSet.In (ReducedN.Orig m, v) S).
      { intros m vs Hm Hns.
        destruct (Source.hasNameb S_Psi m) eqn:E.
        - apply Source.hasNameb_true in E; destruct E as [u Hu].
          exists (ReducedV.Orig u); split; [| exact (Hemb (m, u) Hu)].
          apply mem_complementVS; right; exists u.
          split; [exact (HVq m u Hu) | split; [| reflexivity]].
          intro Huv; apply Hns; exists u; auto.
        - assert (Hnone := proj1 (Source.hasNameb_false S_Psi m) E).
          destruct (AbsentNames.hasAbsent m) eqn:Ha.
          + exists ReducedV.Bot; split;
              [apply mem_complementVS; left; split; [reflexivity | exact Ha] |].
            exact (Hbot m Hm Ha Hnone).
          + destruct (Htot m Hm Ha) as [u Hu]; destruct (Hnone u Hu). }
      induction psi
        as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
        intro Hsub.
      - assert (Hm : NSet.In m ns)
          by (apply Hsub; simpl; apply NSet.singleton_spec; reflexivity).
        split4.
        + intros q0 Hwit q n vs' Henc Hqw.
          apply SOed.singleton_in in Henc; injection Henc as -> -> ->.
          destruct Hwit as [Hq0 | [Hsat _]]; [exfalso; exact (Hq0 Hqw) |].
          destruct Hsat as [u [Hu HuS]].
          exists (ReducedV.Orig u); split;
            [unfold embedVS; apply SOvv.mem_map;
             exists u; split; [exact Hu | reflexivity]
            | exact (Hemb (m, u) HuS)].
        + intros q0 Hwit q n vs' Henc Hqw.
          apply SOed.singleton_in in Henc; injection Henc as -> -> ->.
          destruct Hwit as [Hq0 | [Hns _]]; [exfalso; exact (Hq0 Hqw) |].
          exact (Hneg m vs Hm Hns).
        + intros n' i0 Hspine q n vs' Henc Hqw.
          assert (Hwit := Hspine 0 (FAtom m vs) eq_refl);
            replace (i0 + 0) with i0 in Hwit by lia.
          apply SOed.singleton_in in Henc; injection Henc as -> -> ->.
          destruct Hwit as [Hq0 | [Hsat _]]; [exfalso; exact (Hq0 Hqw) |].
          destruct Hsat as [u [Hu HuS]].
          exists (ReducedV.Orig u); split;
            [unfold embedVS; apply SOvv.mem_map;
             exists u; split; [exact Hu | reflexivity]
            | exact (Hemb (m, u) HuS)].
        + intros n' i0 Hspine q n vs' Henc Hqw.
          assert (Hwit := Hspine 0 (FNeg (FAtom m vs)) eq_refl);
            replace (i0 + 0) with i0 in Hwit by lia.
          apply SOed.singleton_in in Henc; injection Henc as -> -> ->.
          destruct Hwit as [Hq0 | [Hns _]]; [exfalso; exact (Hq0 Hqw) |].
          exact (Hneg m vs Hm Hns).
      - assert (Hsa : NSet.Subset (fnames psiL) ns)
          by (intros n Hn; apply Hsub; simpl; apply NSet.union_spec; left; exact Hn).
        assert (Hsb : NSet.Subset (fnames psiR) ns)
          by (intros n Hn; apply Hsub; simpl; apply NSet.union_spec; right; exact Hn).
        destruct (IHa Hsa) as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct (IHb Hsb) as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros q0 Hwit q n vs Henc Hqw.
          apply Reduced.DependencyRel.union_spec in Henc;
            destruct Henc as [He | He].
          * refine (IHa1 q0 _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hsat Hsub']];
              [left; exact Hq0 | right; split; [exact (proj1 Hsat) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                left; exact Hp'.
          * refine (IHb1 q0 _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hsat Hsub']];
              [left; exact Hq0 | right; split; [exact (proj2 Hsat) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                right; exact Hp'.
        + intros q0 Hwit q n vs Henc Hqw.
          apply SOed.add_in in Henc; destruct Henc as [He | He].
          * injection He as -> -> ->.
            destruct Hwit as [Hq0 | [_ Hsub']]; [exfalso; exact (Hq0 Hqw) |].
            exists (ReducedV.Idx
                      (firstSatIdx S_Psi (FNeg psiL :: negSpine psiR)));
                        split.
            -- apply mem_idxSet;
                 exists (firstSatIdx S_Psi (FNeg psiL :: negSpine psiR));
                   split;
                 [apply firstSatIdx_lt; discriminate | reflexivity].
            -- apply Hsub'; rewrite witnessSetNeg_conj_eq;
                 apply SOpt.add_in; left; reflexivity.
          * apply Reduced.DependencyRel.union_spec in He;
              destruct He as [He | He].
            -- refine (IHa2 (ReducedN.Disjunct (FNeg psiL :: negSpine psiR),
                             ReducedV.Idx 0) _ q n vs He Hqw).
               destruct (Reduced.PackageSet.mem
                           (ReducedN.Disjunct (FNeg psiL :: negSpine psiR),
                            ReducedV.Idx 0) S) eqn:EM.
               ++ apply Reduced.PackageSet.mem_spec in EM.
                  destruct (Hdisj _ _ EM) as [chi [Hg [Hsg Hsub']]].
                  cbn [List.nth_error] in Hg; injection Hg as <-.
                  right; split; [exact Hsg | exact Hsub'].
               ++ left; intro Hin; apply Reduced.PackageSet.mem_spec in Hin;
                    discriminate (eq_trans (eq_sym Hin) EM).
            -- refine (IHb4 (ReducedN.Disjunct (FNeg psiL :: negSpine psiR)) 1
                         _ q n vs He Hqw).
               intros k chi Hg.
               assert (Hg' : List.nth_error (FNeg psiL :: negSpine psiR)
                               (1 + k) = Some chi) by exact Hg.
               destruct (Reduced.PackageSet.mem
                           (ReducedN.Disjunct (FNeg psiL :: negSpine psiR),
                            ReducedV.Idx (1 + k)) S) eqn:EM.
               ++ apply Reduced.PackageSet.mem_spec in EM.
                  destruct (Hdisj _ _ EM) as [chi' [Hg2 [Hsg Hsub']]].
                  rewrite Hg' in Hg2; injection Hg2 as <-.
                  right; split; [exact Hsg | exact Hsub'].
               ++ left; intro Hin; apply Reduced.PackageSet.mem_spec in Hin;
                    discriminate (eq_trans (eq_sym Hin) EM).
        + intros n' i0 Hspine q n vs Henc Hqw.
          assert (Hwit := Hspine 0 (FConj psiL psiR) eq_refl);
            replace (i0 + 0) with i0 in Hwit by lia.
          apply Reduced.DependencyRel.union_spec in Henc;
            destruct Henc as [He | He].
          * refine (IHa1 (n', ReducedV.Idx i0) _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hsat Hsub']];
              [left; exact Hq0 | right; split; [exact (proj1 Hsat) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                left; exact Hp'.
          * refine (IHb1 (n', ReducedV.Idx i0) _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hsat Hsub']];
              [left; exact Hq0 | right; split; [exact (proj2 Hsat) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                right; exact Hp'.
        + intros n' i0 Hspine q n vs Henc Hqw.
          apply Reduced.DependencyRel.union_spec in Henc;
            destruct Henc as [He | He].
          * refine (IHa2 (n', ReducedV.Idx i0) _ q n vs He Hqw).
            assert (Hwit := Hspine 0 (FNeg psiL) eq_refl);
              replace (i0 + 0) with i0 in Hwit by lia.
            exact Hwit.
          * refine (IHb4 n' (Datatypes.S i0) _ q n vs He Hqw).
            intros k chi Hg.
            assert (H := Hspine (Datatypes.S k) chi Hg).
            replace (Datatypes.S i0 + k) with (i0 + Datatypes.S k) by lia.
            exact H.
      - assert (Hsa : NSet.Subset (fnames psiL) ns)
          by (intros n Hn; apply Hsub; simpl; apply NSet.union_spec; left; exact Hn).
        assert (Hsb : NSet.Subset (fnames psiR) ns)
          by (intros n Hn; apply Hsub; simpl; apply NSet.union_spec; right; exact Hn).
        destruct (IHa Hsa) as (IHa1 & IHa2 & IHa3 & IHa4);
          destruct (IHb Hsb) as (IHb1 & IHb2 & IHb3 & IHb4); split4.
        + intros q0 Hwit q n vs Henc Hqw.
          apply SOed.add_in in Henc; destruct Henc as [He | He].
          * injection He as -> -> ->.
            destruct Hwit as [Hq0 | [_ Hsub']]; [exfalso; exact (Hq0 Hqw) |].
            exists (ReducedV.Idx (firstSatIdx S_Psi (psiL :: spine psiR)));
              split.
            -- apply mem_idxSet;
                 exists (firstSatIdx S_Psi (psiL :: spine psiR)); split;
                 [apply firstSatIdx_lt; discriminate | reflexivity].
            -- apply Hsub'; rewrite witnessSet_disj_eq;
                 apply SOpt.add_in; left; reflexivity.
          * apply Reduced.DependencyRel.union_spec in He;
              destruct He as [He | He].
            -- refine (IHa1 (ReducedN.Disjunct (psiL :: spine psiR),
                             ReducedV.Idx 0) _ q n vs He Hqw).
               destruct (Reduced.PackageSet.mem
                 (ReducedN.Disjunct (psiL :: spine psiR),
                                       ReducedV.Idx 0) S) eqn:EM.
               ++ apply Reduced.PackageSet.mem_spec in EM.
                  destruct (Hdisj _ _ EM) as [chi [Hg [Hsg Hsub']]].
                  cbn [List.nth_error] in Hg; injection Hg as <-.
                  right; split; [exact Hsg | exact Hsub'].
               ++ left; intro Hin; apply Reduced.PackageSet.mem_spec in Hin;
                    discriminate (eq_trans (eq_sym Hin) EM).
            -- refine (IHb3 (ReducedN.Disjunct (psiL :: spine psiR)) 1
                         _ q n vs He Hqw).
               intros k chi Hg.
               assert (Hg' : List.nth_error (psiL :: spine psiR) (1 + k)
                             = Some chi) by exact Hg.
               destruct (Reduced.PackageSet.mem
                 (ReducedN.Disjunct (psiL :: spine psiR),
                                       ReducedV.Idx (1 + k)) S) eqn:EM.
               ++ apply Reduced.PackageSet.mem_spec in EM.
                  destruct (Hdisj _ _ EM) as [chi' [Hg2 [Hsg Hsub']]].
                  rewrite Hg' in Hg2; injection Hg2 as <-.
                  right; split; [exact Hsg | exact Hsub'].
               ++ left; intro Hin; apply Reduced.PackageSet.mem_spec in Hin;
                    discriminate (eq_trans (eq_sym Hin) EM).
        + intros q0 Hwit q n vs Henc Hqw.
          apply Reduced.DependencyRel.union_spec in Henc;
            destruct Henc as [He | He].
          * refine (IHa2 q0 _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hns Hsub']];
              [left; exact Hq0
              | right; split; [intro Ha; exact (Hns (or_introl Ha)) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                left; exact Hp'.
          * refine (IHb2 q0 _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hns Hsub']];
              [left; exact Hq0
              | right; split; [intro Hb; exact (Hns (or_intror Hb)) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                right; exact Hp'.
        + intros n' i0 Hspine q n vs Henc Hqw.
          apply Reduced.DependencyRel.union_spec in Henc;
            destruct Henc as [He | He].
          * refine (IHa1 (n', ReducedV.Idx i0) _ q n vs He Hqw).
            assert (Hwit := Hspine 0 psiL eq_refl);
              replace (i0 + 0) with i0 in Hwit by lia.
            exact Hwit.
          * refine (IHb3 n' (Datatypes.S i0) _ q n vs He Hqw).
            intros k chi Hg.
            assert (H := Hspine (Datatypes.S k) chi Hg).
            replace (Datatypes.S i0 + k) with (i0 + Datatypes.S k) by lia.
            exact H.
        + intros n' i0 Hspine q n vs Henc Hqw.
          assert (Hwit := Hspine 0 (FNeg (FDisj psiL psiR)) eq_refl);
            replace (i0 + 0) with i0 in Hwit by lia.
          apply Reduced.DependencyRel.union_spec in Henc;
            destruct Henc as [He | He].
          * refine (IHa2 (n', ReducedV.Idx i0) _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hns Hsub']];
              [left; exact Hq0
              | right; split; [intro Ha; exact (Hns (or_introl Ha)) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                left; exact Hp'.
          * refine (IHb2 (n', ReducedV.Idx i0) _ q n vs He Hqw).
            destruct Hwit as [Hq0 | [Hns Hsub']];
              [left; exact Hq0
              | right; split; [intro Hb; exact (Hns (or_intror Hb)) |]];
              intros p' Hp'; apply Hsub', Reduced.PackageSet.union_spec;
                right; exact Hp'.
      - destruct (IHa Hsub) as (IHa1 & IHa2 & IHa3 & IHa4); split4.
        + intros q0 Hwit q n vs Henc Hqw.
          exact (IHa2 q0 Hwit q n vs Henc Hqw).
        + intros q0 Hwit q n vs Henc Hqw.
          destruct Hwit as [Hq0 | [Hnn Hsub']];
            [exact (IHa1 q0 (or_introl Hq0) q n vs Henc Hqw)
            | exact (IHa1 q0
                       (or_intror
                          (conj (satisfies_double_neg S_Psi psi' Hnn) Hsub'))
                       q n vs Henc Hqw)].
        + intros n' i0 Hspine q n vs Henc Hqw.
          assert (Hwit := Hspine 0 (FNeg psi') eq_refl);
            replace (i0 + 0) with i0 in Hwit by lia.
          exact (IHa2 (n', ReducedV.Idx i0) Hwit q n vs Henc Hqw).
        + intros n' i0 Hspine q n vs Henc Hqw.
          assert (Hwit := Hspine 0 (FNeg (FNeg psi')) eq_refl);
            replace (i0 + 0) with i0 in Hwit by lia.
          destruct Hwit as [Hq0 | [Hnn Hsub']];
            [exact (IHa1 (n', ReducedV.Idx i0) (or_introl Hq0) q n vs Henc Hqw)
            | exact (IHa1 (n', ReducedV.Idx i0)
                       (or_intror
                          (conj (satisfies_double_neg S_Psi psi' Hnn) Hsub'))
                       q n vs Henc Hqw)].
    Qed.

    Theorem formula_calculus_completeness :
      forall I (S : PackageSet.t),
        IsResolution I S ->
        (forall m, NSet.In m (depNames (inst_deps I)) ->
           AbsentNames.hasAbsent m = false ->
           exists u, PackageSet.In (m, u) S) ->
        Reduced.IsResolution (reduce I) (coreResolution I S).
    Proof.
      intros [R D r] S Hres Htot; destruct Hres as [Hsub Hroot Hclo Huniq].
      unfold reduce; cbn [inst_real inst_deps inst_root] in *.
      set (I := MkInst R D r).
      assert (Hemb : forall p, PackageSet.In p S ->
          Reduced.PackageSet.In (embedPkg p) (coreResolution I S)).
      { intros p Hp; apply mem_coreResolution; left.
        exists p; split; [exact Hp | reflexivity]. }
      assert (HVq : forall m u, PackageSet.In (m, u) S ->
          VSet.In u (Source.versions R m)).
      { intros m u Hu; apply Source.mem_versions; apply Hsub; exact Hu. }
      assert (Hbot : forall m, NSet.In m (depNames D) ->
          AbsentNames.hasAbsent m = true ->
            (forall u, ~ PackageSet.In (m, u) S) ->
          Reduced.PackageSet.In (ReducedN.Orig m, ReducedV.Bot)
            (coreResolution I S)).
      { intros m Hm Ha Hnone; apply mem_coreResolution; right; right.
        exists m; split; [apply mem_instNames; right; exact Hm |]; auto. }
      assert (Horig : forall m v,
          Reduced.PackageSet.In (ReducedN.Orig m, ReducedV.Orig v)
            (coreResolution I S) ->
          PackageSet.In (m, v) S).
      { intros m v Hv; apply mem_coreResolution in Hv.
        destruct Hv as [[[n v'] [Hp Hpe]] | [[p [psi [_ [_ Hw]]]]
                       | [n [_ [_ [_ Hn]]]]]].
        - unfold embedPkg in Hpe; injection Hpe as -> ->; exact Hp.
        - exfalso; exact (witnessSet_not_orig _ _ _ _ Hw).
        - discriminate Hn. }
      assert (Hdisj := fun chis i => coreResolution_disj S I chis i Hclo).
      constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p' Hp'; apply mem_coreResolution in Hp'.
        apply mem_reduceReal.
        destruct Hp' as [[p [Hp ->]] | [[p [psi [Hd [_ Hw]]]]
                       | [n [Hn [Ha [_ ->]]]]]].
        + left; exists p; split; [apply Hsub; exact Hp | reflexivity].
        + right; left; exists p, psi; split; [exact Hd |].
          exact (witnessSet_subset_arisingPkgs S (embedPkg p) psi _ Hw).
        + right; right; exists n; auto.
      - exact (Hemb r Hroot).
      - intros q Hq m vs Hd.
        apply mem_reduceDeps in Hd; destruct Hd as [p [psi [Hppsi Henc]]].
        assert (Hfn : NSet.Subset (fnames psi) (depNames D)).
        { intros n Hn; apply mem_depNames; exists p, psi; auto. }
        refine (proj1 (encode_dep_closure_aux S (Source.versions R) (depNames D)
                         _ Hemb HVq Hbot Htot Hdisj psi Hfn)
                  (embedPkg p) _ q m vs Henc Hq).
        destruct (PackageSet.mem p S) eqn:Ep.
        + apply PackageSet.mem_spec in Ep.
          right; split; [exact (Hclo p Ep psi Hppsi) |].
          exact (witnessSet_subset_coreResolution S I p psi Hppsi Ep).
        + left; intro Hin; destruct p as [n v].
          apply Horig, PackageSet.mem_spec in Hin; congruence.
      - intros n v v' Hv Hv'.
        apply mem_coreResolution in Hv, Hv'.
        destruct Hv as [[[n1 w1] [Hp1 He1]] | [[p1 [psi1 [Hd1 [Hp1 Hw1]]]]
                       | [m1 [_ [_ [Hn1 He1]]]]]];
          destruct Hv' as [[[n2 w2] [Hp2 He2]] | [[p2 [psi2 [Hd2 [Hp2 Hw2]]]]
                          | [m2 [_ [_ [Hn2 He2]]]]]];
          unfold embedPkg in *.
        + injection He1 as -> ->; injection He2 as -> ->.
          f_equal; exact (Huniq _ _ _ Hp1 Hp2).
        + injection He1 as -> ->.
          exfalso; exact (witnessSet_not_orig _ _ _ _ Hw2).
        + injection He1 as -> ->; injection He2 as -> ->.
          exfalso; exact (Hn2 _ Hp1).
        + injection He2 as -> ->.
          exfalso; exact (witnessSet_not_orig _ _ _ _ Hw1).
        + destruct n as [n0 | chis].
          * exfalso; exact (witnessSet_not_orig _ _ _ _ Hw1).
          * rewrite (witnessSet_disjunct_det _ _ _ _ Hw1),
              (witnessSet_disjunct_det _ _ _ _ Hw2); reflexivity.
        + injection He2 as -> ->.
          exfalso; exact (witnessSet_not_orig _ _ _ _ Hw1).
        + injection He1 as -> ->; injection He2 as -> ->.
          exfalso; exact (Hn1 _ Hp2).
        + injection He1 as -> ->.
          exfalso; exact (witnessSet_not_orig _ _ _ _ Hw2).
        + injection He1 as -> ->; injection He2 as _ ->; reflexivity.
    Qed.

    Module Locality.
      Definition disjAlt (chis : list Formula) (i : ReducedV.t) :
          option Formula :=
        match i with
        | ReducedV.Idx i => List.nth_error chis i
        | _ => None
        end.

      Lemma encode_depender_orig_aux : forall Vq psi,
          (forall (q : Reduced.Package.t) m (v : ReducedV.t)
            (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In ((ReducedN.Orig m, v), d)
                (encode Vq q psi) ->
              q = (ReducedN.Orig m, v)) /\
          (forall (q : Reduced.Package.t) m (v : ReducedV.t)
            (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In ((ReducedN.Orig m, v), d)
                (encodeNNFneg Vq q psi) ->
              q = (ReducedN.Orig m, v)) /\
          (forall (n : ReducedN.t) (i0 : nat) m (v : ReducedV.t)
            (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In ((ReducedN.Orig m, v), d)
                (encodeDisj Vq n i0 psi) ->
              n = ReducedN.Orig m) /\
          (forall (n : ReducedN.t) (i0 : nat) m (v : ReducedV.t)
            (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In ((ReducedN.Orig m, v), d)
                (encodeConjNeg Vq n i0 psi) ->
              n = ReducedN.Orig m).
      Proof.
        intros Vq psi;
          induction psi
            as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4.
          + intros q m w d H; apply SOed.singleton_in in H; congruence.
          + intros q m w d H; apply SOed.singleton_in in H; congruence.
          + intros n i0 m w d H; apply SOed.singleton_in in H; congruence.
          + intros n i0 m w d H; apply SOed.singleton_in in H; congruence.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q m w d H; simpl in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [exact (IHa1 _ _ _ _ H) | exact (IHb1 _ _ _ _ H)].
          + intros q m w d H; simpl in H.
            apply SOed.add_in in H; destruct H as [H | H]; [congruence |].
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := IHa2 _ _ _ _ H) | assert (E := IHb4 _ _ _ _ _ H)];
              discriminate E.
          + intros n i0 m w d H; simpl in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := IHa1 _ _ _ _ H) | assert (E := IHb1 _ _ _ _ H)];
              injection E as E _; exact E.
          + intros n i0 m w d H; simpl in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := IHa2 _ _ _ _ H); injection E as E _; exact E
              | exact (IHb4 _ _ _ _ _ H)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q m w d H; simpl in H.
            apply SOed.add_in in H; destruct H as [H | H]; [congruence |].
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := IHa1 _ _ _ _ H) | assert (E := IHb3 _ _ _ _ _ H)];
              discriminate E.
          + intros q m w d H; simpl in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [exact (IHa2 _ _ _ _ H) | exact (IHb2 _ _ _ _ H)].
          + intros n i0 m w d H; simpl in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := IHa1 _ _ _ _ H); injection E as E _; exact E
              | exact (IHb3 _ _ _ _ _ H)].
          + intros n i0 m w d H; simpl in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := IHa2 _ _ _ _ H) | assert (E := IHb2 _ _ _ _ H)];
              injection E as E _; exact E.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros q m w d H; exact (IHa2 _ _ _ _ H).
          + intros q m w d H; exact (IHa1 _ _ _ _ H).
          + intros n i0 m w d H; assert (E := IHa2 _ _ _ _ H);
              injection E as E _; exact E.
          + intros n i0 m w d H; assert (E := IHa1 _ _ _ _ H);
              injection E as E _; exact E.
      Qed.

      Lemma encode_dependee_orig_aux : forall Vq psi,
          (forall (q q' : Reduced.Package.t) m (vs : Reduced.VSet.t),
              Reduced.DependencyRel.In (q', (ReducedN.Orig m, vs))
                (encode Vq q psi) ->
              NSet.In m (fnames psi)) /\
          (forall (q q' : Reduced.Package.t) m (vs : Reduced.VSet.t),
              Reduced.DependencyRel.In (q', (ReducedN.Orig m, vs))
                (encodeNNFneg Vq q psi) ->
              NSet.In m (fnames psi)) /\
          (forall (n : ReducedN.t) (i0 : nat) (q' : Reduced.Package.t) m
            (vs : Reduced.VSet.t),
              Reduced.DependencyRel.In (q', (ReducedN.Orig m, vs))
                (encodeDisj Vq n i0 psi) ->
              NSet.In m (fnames psi)) /\
          (forall (n : ReducedN.t) (i0 : nat) (q' : Reduced.Package.t) m
            (vs : Reduced.VSet.t),
              Reduced.DependencyRel.In (q', (ReducedN.Orig m, vs))
                (encodeConjNeg Vq n i0 psi) ->
              NSet.In m (fnames psi)).
      Proof.
        intros Vq psi;
          induction psi
            as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4; intros; apply SOed.singleton_in in H; injection H as _ <- _;
            simpl; apply NSet.singleton_spec; reflexivity.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q q' m vs H; simpl in H; simpl.
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H) | right; exact (IHb1 _ _ _ _ H)].
          + intros q q' m vs H; simpl in H; simpl.
            apply SOed.add_in in H; destruct H as [H | H]; [discriminate |].
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H) | right; exact (IHb4 _ _ _ _ _ H)].
          + intros n i0 q' m vs H; simpl in H; simpl.
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H) | right; exact (IHb1 _ _ _ _ H)].
          + intros n i0 q' m vs H; simpl in H; simpl.
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H) | right; exact (IHb4 _ _ _ _ _ H)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q q' m vs H; simpl in H; simpl.
            apply SOed.add_in in H; destruct H as [H | H]; [discriminate |].
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H) | right; exact (IHb3 _ _ _ _ _ H)].
          + intros q q' m vs H; simpl in H; simpl.
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H) | right; exact (IHb2 _ _ _ _ H)].
          + intros n i0 q' m vs H; simpl in H; simpl.
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H) | right; exact (IHb3 _ _ _ _ _ H)].
          + intros n i0 q' m vs H; simpl in H; simpl.
            apply Reduced.DependencyRel.union_spec in H; apply NSet.union_spec;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H) | right; exact (IHb2 _ _ _ _ H)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros q q' m vs H; exact (IHa2 _ _ _ _ H).
          + intros q q' m vs H; exact (IHa1 _ _ _ _ H).
          + intros n i0 q' m vs H; exact (IHa2 _ _ _ _ H).
          + intros n i0 q' m vs H; exact (IHa1 _ _ _ _ H).
      Qed.

      Lemma encode_agree_aux : forall Vq Vq' psi,
          (forall m, NSet.In m (fnames psi) -> Vq m = Vq' m) ->
          (forall p, encode Vq p psi = encode Vq' p psi) /\
          (forall p, encodeNNFneg Vq p psi = encodeNNFneg Vq' p psi) /\
          (forall n i, encodeDisj Vq n i psi = encodeDisj Vq' n i psi) /\
          (forall n i, encodeConjNeg Vq n i psi = encodeConjNeg Vq' n i psi).
      Proof.
        intros Vq Vq' psi;
          induction psi
            as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
            intro Hag.
        - assert (E : Vq m = Vq' m)
            by (apply Hag; simpl; apply NSet.singleton_spec; reflexivity).
          split4; intros; simpl; unfold complementVS; try rewrite E; reflexivity.
        - assert (Ha : forall m, NSet.In m (fnames psiL) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; left;
                exact Hm).
          assert (Hb : forall m, NSet.In m (fnames psiR) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; right;
                exact Hm).
          destruct (IHa Ha) as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct (IHb Hb) as (IHb1 & IHb2 & IHb3 & IHb4); split4;
            intros; simpl.
          + rewrite IHa1, IHb1; reflexivity.
          + rewrite IHa2, IHb4; reflexivity.
          + rewrite IHa1, IHb1; reflexivity.
          + rewrite IHa2, IHb4; reflexivity.
        - assert (Ha : forall m, NSet.In m (fnames psiL) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; left;
                exact Hm).
          assert (Hb : forall m, NSet.In m (fnames psiR) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; right;
                exact Hm).
          destruct (IHa Ha) as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct (IHb Hb) as (IHb1 & IHb2 & IHb3 & IHb4); split4;
            intros; simpl.
          + rewrite IHa1, IHb3; reflexivity.
          + rewrite IHa2, IHb2; reflexivity.
          + rewrite IHa1, IHb3; reflexivity.
          + rewrite IHa2, IHb2; reflexivity.
        - destruct (IHa Hag) as (IHa1 & IHa2 & IHa3 & IHa4); split4;
            intros; simpl; [apply IHa2 | apply IHa1 | apply IHa2 | apply IHa1].
      Qed.

      Lemma reduceDepsBy_agree : forall Vq Vq' D,
          (forall m, NSet.In m (depNames D) -> Vq m = Vq' m) ->
          reduceDepsBy Vq D = reduceDepsBy Vq' D.
      Proof.
        intros Vq Vq' D Hag; apply Reduced.DependencyRel.ext; intro d.
        rewrite !mem_reduceDepsBy.
        split; intros [p [psi [Hd He]]]; exists p, psi; split; try exact Hd;
          assert (Hf : forall m, NSet.In m (fnames psi) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag, mem_depNames; exists p, psi; auto);
          [rewrite <- (proj1 (encode_agree_aux Vq Vq' psi Hf))
          | rewrite (proj1 (encode_agree_aux Vq Vq' psi Hf))]; exact He.
      Qed.

      Fixpoint negNames (psi : Formula) : NSet.t :=
        match psi with
        | FAtom _ _ => NSet.empty
        | FConj psiL psiR => NSet.union (negNames psiL) (negNames psiR)
        | FDisj psiL psiR => NSet.union (negNames psiL) (negNames psiR)
        | FNeg psi' => fnames psi'
        end.

      Lemma encode_agreeNeg_aux : forall Vq Vq' psi,
          (forall m, NSet.In m (negNames psi) -> Vq m = Vq' m) ->
          (forall p, encode Vq p psi = encode Vq' p psi) /\
          (forall n i, encodeDisj Vq n i psi = encodeDisj Vq' n i psi).
      Proof.
        intros Vq Vq' psi;
          induction psi
            as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
            intro Hag.
        - split; intros; reflexivity.
        - assert (Ha : forall m, NSet.In m (negNames psiL) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; left;
                exact Hm).
          assert (Hb : forall m, NSet.In m (negNames psiR) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; right;
                exact Hm).
          destruct (IHa Ha) as [IHa1 _]; destruct (IHb Hb) as [IHb1 _];
            split; intros; simpl; rewrite IHa1, IHb1; reflexivity.
        - assert (Ha : forall m, NSet.In m (negNames psiL) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; left;
                exact Hm).
          assert (Hb : forall m, NSet.In m (negNames psiR) -> Vq m = Vq' m)
            by (intros m Hm; apply Hag; simpl; apply NSet.union_spec; right;
                exact Hm).
          destruct (IHa Ha) as [IHa1 _]; destruct (IHb Hb) as [_ IHb2];
            split; intros; simpl; rewrite IHa1, IHb2; reflexivity.
        - destruct (encode_agree_aux Vq Vq' psi' Hag) as (_ & Hn & _ & _);
            split; intros; simpl; apply Hn.
      Qed.

      Lemma reduceDepsBy_agreeNeg : forall Vq Vq' D,
          (forall p psi m, DependencyRel.In (p, psi) D ->
            NSet.In m (negNames psi) ->
                         Vq m = Vq' m) ->
          reduceDepsBy Vq D = reduceDepsBy Vq' D.
      Proof.
        intros Vq Vq' D Hag; apply Reduced.DependencyRel.ext; intro d.
        rewrite !mem_reduceDepsBy.
        split; intros [p [psi [Hd He]]]; exists p, psi; split; try exact Hd;
          destruct (encode_agreeNeg_aux Vq Vq' psi (fun m => Hag p psi m Hd))
            as [E _]; [rewrite <- E | rewrite E]; exact He.
      Qed.

      Module PackageSetFibred := FibredRel N V Package PackageSet.
      Module DependencyRelFibred :=
        FibredRel Package Dependee DependencyElt DependencyRel.

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := DependencyRel.empty
         ; inst_root := inst_root I |}.

      Definition syntheticPkgs (n : ReducedN.t) : Reduced.PackageSet.t :=
        match n with
        | ReducedN.Orig _ => Reduced.PackageSet.empty
        | ReducedN.Disjunct chis =>
          idxPkgs (ReducedN.Disjunct chis) (List.length chis)
        end.

      Lemma arisingPkgs_synthetic_aux : forall psi : Formula,
          (forall (p : Reduced.Package.t) n v,
              Reduced.PackageSet.In (n, v) (arisingPkgs p psi) ->
              Reduced.PackageSet.In (n, v) (syntheticPkgs n)) /\
          (forall (p : Reduced.Package.t) n v,
              Reduced.PackageSet.In (n, v) (arisingNeg p psi) ->
              Reduced.PackageSet.In (n, v) (syntheticPkgs n)) /\
          (forall (n : ReducedN.t) (i : nat) n' v,
              Reduced.PackageSet.In (n', v) (arisingDisj n i psi) ->
              Reduced.PackageSet.In (n', v) (syntheticPkgs n')) /\
          (forall (n : ReducedN.t) (i : nat) n' v,
              Reduced.PackageSet.In (n', v) (arisingConjNeg n i psi) ->
              Reduced.PackageSet.In (n', v) (syntheticPkgs n')).
      Proof.
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4; intros; exfalso; eapply SOpt.empty_in; eassumption.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p n v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [exact (IHa1 _ _ _ H) | exact (IHb1 _ _ _ H)].
          + intros p n v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H].
            * apply mem_idxPkgs in H; destruct H as [i [Hi [= -> ->]]];
                cbn [fst syntheticPkgs]; apply mem_idxPkgs; exists i;
                split; [exact Hi | reflexivity].
            * apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
                [exact (IHa2 _ _ _ H) | exact (IHb4 _ _ _ _ H)].
          + intros n i n' v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [exact (IHa1 _ _ _ H) | exact (IHb1 _ _ _ H)].
          + intros n i n' v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [exact (IHa2 _ _ _ H) | exact (IHb4 _ _ _ _ H)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p n v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H].
            * apply mem_idxPkgs in H; destruct H as [i [Hi [= -> ->]]];
                cbn [fst syntheticPkgs]; apply mem_idxPkgs; exists i;
                split; [exact Hi | reflexivity].
            * apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
                [exact (IHa1 _ _ _ H) | exact (IHb3 _ _ _ _ H)].
          + intros p n v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [exact (IHa2 _ _ _ H) | exact (IHb2 _ _ _ H)].
          + intros n i n' v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [exact (IHa1 _ _ _ H) | exact (IHb3 _ _ _ _ H)].
          + intros n i n' v H; simpl in H;
              apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [exact (IHa2 _ _ _ H) | exact (IHb2 _ _ _ H)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros p n v H; simpl in H; exact (IHa2 _ _ _ H).
          + intros p n v H; simpl in H; exact (IHa1 _ _ _ H).
          + intros n i n' v H; simpl in H; exact (IHa2 _ _ _ H).
          + intros n i n' v H; simpl in H; exact (IHa1 _ _ _ H).
      Qed.

      Lemma encode_dependee_synthetic_aux : forall Vq (psi : Formula),
          (forall (p q : Reduced.Package.t) m vs,
              Reduced.DependencyRel.In (q, (m, vs)) (encode Vq p psi) ->
              Reduced.PackageSet.Subset (syntheticPkgs m)
                (arisingPkgs p psi)) /\
          (forall (p q : Reduced.Package.t) m vs,
              Reduced.DependencyRel.In (q, (m, vs)) (encodeNNFneg Vq p psi) ->
              Reduced.PackageSet.Subset (syntheticPkgs m)
                (arisingNeg p psi)) /\
          (forall (n : ReducedN.t) (i : nat) (q : Reduced.Package.t) m vs,
              Reduced.DependencyRel.In (q, (m, vs)) (encodeDisj Vq n i psi) ->
              Reduced.PackageSet.Subset (syntheticPkgs m)
                (arisingDisj n i psi)) /\
          (forall (n : ReducedN.t) (i : nat) (q : Reduced.Package.t) m vs,
              Reduced.DependencyRel.In (q, (m, vs))
                (encodeConjNeg Vq n i psi) ->
              Reduced.PackageSet.Subset (syntheticPkgs m)
                (arisingConjNeg n i psi)).
      Proof.
        intros Vq psi;
          induction psi
            as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4; intros; apply SOed.singleton_in in H;
            injection H as -> -> ->;
            cbn [fst snd syntheticPkgs]; apply Reduced.PackageSet.empty_subset.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p q m vs H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              intros z Hz; apply Reduced.PackageSet.union_spec;
                destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H z Hz)
              | right; exact (IHb1 _ _ _ _ H z Hz)].
          + intros p q m vs H; simpl in H; rewrite SOed.add_in in H;
              destruct H as [[= -> -> ->] | H].
            * intros z Hz; cbn [fst snd syntheticPkgs] in Hz;
                apply Reduced.PackageSet.union_spec; left; exact Hz.
            * apply Reduced.DependencyRel.union_spec in H; intros z Hz;
                apply Reduced.PackageSet.union_spec; right;
                apply Reduced.PackageSet.union_spec; destruct H as [H | H];
                [left; exact (IHa2 _ _ _ _ H z Hz)
                | right; exact (IHb4 _ _ _ _ _ H z Hz)].
          + intros n i q m vs H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              intros z Hz; apply Reduced.PackageSet.union_spec;
                destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H z Hz)
              | right; exact (IHb1 _ _ _ _ H z Hz)].
          + intros n i q m vs H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              intros z Hz; apply Reduced.PackageSet.union_spec;
                destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H z Hz)
              | right; exact (IHb4 _ _ _ _ _ H z Hz)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p q m vs H; simpl in H; rewrite SOed.add_in in H;
              destruct H as [[= -> -> ->] | H].
            * intros z Hz; cbn [fst snd syntheticPkgs] in Hz;
                apply Reduced.PackageSet.union_spec; left; exact Hz.
            * apply Reduced.DependencyRel.union_spec in H; intros z Hz;
                apply Reduced.PackageSet.union_spec; right;
                apply Reduced.PackageSet.union_spec; destruct H as [H | H];
                [left; exact (IHa1 _ _ _ _ H z Hz)
                | right; exact (IHb3 _ _ _ _ _ H z Hz)].
          + intros p q m vs H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              intros z Hz; apply Reduced.PackageSet.union_spec;
                destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H z Hz)
              | right; exact (IHb2 _ _ _ _ H z Hz)].
          + intros n i q m vs H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              intros z Hz; apply Reduced.PackageSet.union_spec;
                destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H z Hz)
              | right; exact (IHb3 _ _ _ _ _ H z Hz)].
          + intros n i q m vs H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              intros z Hz; apply Reduced.PackageSet.union_spec;
                destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H z Hz)
              | right; exact (IHb2 _ _ _ _ H z Hz)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros p q m vs H; simpl in H; exact (IHa2 _ _ _ _ H).
          + intros p q m vs H; simpl in H; exact (IHa1 _ _ _ _ H).
          + intros n i q m vs H; simpl in H; exact (IHa2 _ _ _ _ H).
          + intros n i q m vs H; simpl in H; exact (IHa1 _ _ _ _ H).
      Qed.

      Lemma reachable_instNames : forall I (n : N.t),
          (exists q vs,
            Reduced.DependencyRel.In (q, (ReducedN.Orig n, vs))
              (reduceDeps I)) ->
          NSet.In n (instNames (inst_real I) (inst_deps I)).
      Proof.
        intros [R D r] n [p [vs Hd]]; apply mem_reduceDeps in Hd;
          cbn [inst_real inst_deps] in *.
        destruct Hd as [q [psi [Hq He]]].
        apply mem_instNames; right; apply mem_depNames; exists q, psi.
        split; [exact Hq |].
        exact (proj1
            (encode_dependee_orig_aux (Source.versions R) psi) _ _ _ _ He).
      Qed.

      Lemma versions_reduceReal_bot : forall I (n : N.t),
          Reduced.VSet.add ReducedV.Bot
            (Reduced.versions (reduceReal I) (ReducedN.Orig n)) =
          Reduced.VSet.add ReducedV.Bot
            (embedVS (Source.versions (inst_real I) n)).
      Proof.
        intros [R D r] n; apply Reduced.VSet.ext; intro w.
        rewrite !SOvv.add_in, Reduced.mem_versions, mem_reduceReal;
          cbn [inst_real inst_deps].
        unfold embedVS; rewrite SOvv.mem_map.
        split.
        - intros [-> | [[[m u] [HR Hq]] | [[p [psi [_ Hw]]]
                                           | [m [_ [_ Hp']]]]]];
            [left; reflexivity | | |].
          + unfold embedPkg in Hq; injection Hq as -> ->.
            right; exists u; split; [apply Source.mem_versions; exact HR |].
            reflexivity.
          + exfalso; exact (arisingPkgs_not_orig _ _ _ _ Hw).
          + injection Hp' as -> ->; left; reflexivity.
        - intros [-> | [v [Hv ->]]]; [left; reflexivity |].
          right; left; exists (n, v); split; [| reflexivity].
          apply Source.mem_versions; exact Hv.
      Qed.

      Theorem versions_lookupOrig :
        forall I (n_r : N.t) (v_r : V.t) (n : N.t),
          PackageSet.In (n_r, v_r) (inst_real I) ->
          (exists q vs,
            Reduced.DependencyRel.In (q, (ReducedN.Orig n, vs))
              (reduceDeps I)) \/
          n = n_r ->
          AbsentNames.hasAbsent n = true ->
          Reduced.versions (reduceReal I) (ReducedN.Orig n) =
          Reduced.VSet.add ReducedV.Bot
            (Reduced.versions (reduceReal (nameSubInst I n)) (ReducedN.Orig n)).
      Proof.
        intros [R D r] m u n Hr Hreach Ha.
        rewrite versions_reduceReal_bot.
        assert (Hm : NSet.In n (instNames R D)).
        { destruct Hreach as [Hreach | ->];
            [exact (reachable_instNames (MkInst R D r) n Hreach) |].
          apply mem_instNames; left; exists u; exact Hr. }
        apply Reduced.VSet.ext; intro w.
        rewrite Reduced.mem_versions, mem_reduceReal, SOvv.add_in.
        cbn [nameSubInst inst_real inst_deps].
        unfold embedVS; rewrite SOvv.mem_map.
        split.
        - intros [[[m' u'] [HR Hq]] | [[p [psi [_ Hw]]] | [m' [_ [_ Hp']]]]].
          + unfold embedPkg in Hq; injection Hq as -> ->.
            right; exists u'; split; [| reflexivity].
            apply Source.mem_versions, PackageSetFibred.mem_tailFibre; auto.
          + exfalso; exact (arisingPkgs_not_orig _ _ _ _ Hw).
          + injection Hp' as -> ->; left; reflexivity.
        - intros [-> | [v [Hv ->]]].
          + right; right; exists n; auto.
          + apply Source.mem_versions, PackageSetFibred.mem_tailFibre in Hv.
            destruct Hv as [Hv _].
            left; exists (n, v); split; [exact Hv | reflexivity].
      Qed.

      Theorem versions_lookupOrigPresent : forall I (n : N.t),
          AbsentNames.hasAbsent n = false ->
          Reduced.versions (reduceReal I) (ReducedN.Orig n) =
          embedVS
            (Source.versions (PackageSetFibred.tailFibre (inst_real I) n) n).
      Proof.
        intros [R D r] n Ha; apply Reduced.VSet.ext; intro w.
        rewrite Reduced.mem_versions, mem_reduceReal;
          cbn [inst_real inst_deps].
        unfold embedVS; rewrite SOvv.mem_map.
        split.
        - intros [[[m u] [HR Hq]] | [[p [psi [_ Hw]]] | [m [_ [Hn Hp']]]]].
          + unfold embedPkg in Hq; injection Hq as -> ->.
            exists u; split; [| reflexivity].
            apply Source.mem_versions, PackageSetFibred.mem_tailFibre; auto.
          + exfalso; exact (arisingPkgs_not_orig _ _ _ _ Hw).
          + injection Hp' as -> _; rewrite Ha in Hn; discriminate Hn.
        - intros [v [Hv ->]].
          apply Source.mem_versions, PackageSetFibred.mem_tailFibre in Hv.
          destruct Hv as [Hv _].
          left; exists (n, v); split; [exact Hv | reflexivity].
      Qed.

      Fixpoint ownNegNames (psi : Formula) : NSet.t :=
        match psi with
        | FAtom _ _ => NSet.empty
        | FConj psiL psiR => NSet.union (ownNegNames psiL) (ownNegNames psiR)
        | FDisj _ _ => NSet.empty
        | FNeg psi' => ownNegNamesNeg psi'
        end
      with ownNegNamesNeg (psi : Formula) : NSet.t :=
        match psi with
        | FAtom m _ => NSet.singleton m
        | FConj _ _ => NSet.empty
        | FDisj psiL psiR =>
            NSet.union (ownNegNamesNeg psiL) (ownNegNamesNeg psiR)
        | FNeg psi' => ownNegNames psi'
        end.

      Definition ownNegDepNames (D : DependencyRel.t) : NSet.t :=
        SOen.unionMap (fun '(_, psi) => ownNegNames psi) D.

      Lemma mem_ownNegDepNames : forall D (m : N.t),
          NSet.In m (ownNegDepNames D) <->
          exists p psi, DependencyRel.In (p, psi) D /\
            NSet.In m (ownNegNames psi).
      Proof.
        intros D m; unfold ownNegDepNames; rewrite SOen.mem_unionMap.
        split.
        - intros [[q psi] [He Hn]]; exists q, psi; split; [exact He | exact Hn].
        - intros [q [psi [Hq Hn]]]; exists (q, psi); split;
            [exact Hq | exact Hn].
      Qed.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real :=
             Source.namePreimage (inst_real I)
               (ownNegDepNames (DependencyRelFibred.tailFibre (inst_deps I) p))
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_root := inst_root I |}.

      Lemma encode_agreeOwn_aux : forall Vq Vq' psi,
          ((forall m, NSet.In m (ownNegNames psi) -> Vq m = Vq' m) ->
           forall (q : Reduced.Package.t) n (v : ReducedV.t)
             (d : Reduced.Dependee.t),
             Reduced.DependencyRel.In ((ReducedN.Orig n, v), d)
               (encode Vq q psi) ->
             Reduced.DependencyRel.In ((ReducedN.Orig n, v), d)
               (encode Vq' q psi)) /\
          ((forall m, NSet.In m (ownNegNamesNeg psi) -> Vq m = Vq' m) ->
           forall (q : Reduced.Package.t) n (v : ReducedV.t)
             (d : Reduced.Dependee.t),
             Reduced.DependencyRel.In ((ReducedN.Orig n, v), d)
               (encodeNNFneg Vq q psi) ->
             Reduced.DependencyRel.In ((ReducedN.Orig n, v), d)
               (encodeNNFneg Vq' q psi)).
      Proof.
        intros Vq Vq' psi;
          induction psi
            as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split; intros Hag q n w d H; simpl in H |- *; [exact H |].
          assert (E : Vq o = Vq' o)
            by (apply Hag; simpl; apply NSet.singleton_spec; reflexivity).
          unfold complementVS in H |- *; rewrite <- E; exact H.
        - destruct IHa as [IHa1 IHa2]; destruct IHb as [IHb1 IHb2]; split;
            intros Hag q n w d H; simpl in H |- *.
          + apply Reduced.DependencyRel.union_spec in H;
              apply Reduced.DependencyRel.union_spec.
            destruct H as [H | H]; [left | right];
              [refine (IHa1 _ _ _ _ _ H) | refine (IHb1 _ _ _ _ _ H)];
              intros m Hm; apply Hag; simpl; apply NSet.union_spec; tauto.
          + apply SOed.add_in in H; apply SOed.add_in.
            destruct H as [H | H]; [left; exact H | exfalso].
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := proj1 (proj2 (encode_depender_orig_aux Vq psiL))
                              _ _ _ _ H)
              | assert (E := proj2 (proj2 (proj2
                               (encode_depender_orig_aux Vq psiR)))
                              _ _ _ _ _ H)];
              discriminate E.
        - destruct IHa as [IHa1 IHa2]; destruct IHb as [IHb1 IHb2]; split;
            intros Hag q n w d H; simpl in H |- *.
          + apply SOed.add_in in H; apply SOed.add_in.
            destruct H as [H | H]; [left; exact H | exfalso].
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [assert (E := proj1 (encode_depender_orig_aux Vq psiL)
                              _ _ _ _ H)
              | assert (E := proj1 (proj2 (proj2
                               (encode_depender_orig_aux Vq psiR)))
                              _ _ _ _ _ H)];
              discriminate E.
          + apply Reduced.DependencyRel.union_spec in H;
              apply Reduced.DependencyRel.union_spec.
            destruct H as [H | H]; [left | right];
              [refine (IHa2 _ _ _ _ _ H) | refine (IHb2 _ _ _ _ _ H)];
              intros m Hm; apply Hag; simpl; apply NSet.union_spec; tauto.
        - destruct IHa as [IHa1 IHa2]; split; intros Hag q n w d H;
            simpl in H |- *;
            [exact (IHa2 Hag _ _ _ _ H) | exact (IHa1 Hag _ _ _ _ H)].
      Qed.

      Lemma dependees_origAgree : forall Vq Vq' D n (v : ReducedV.t),
          (forall p psi m, DependencyRel.In (p, psi) D ->
                           NSet.In m (ownNegNames psi) -> Vq m = Vq' m) ->
          Reduced.dependees (reduceDepsBy Vq D) (ReducedN.Orig n, v) =
          Reduced.dependees (reduceDepsBy Vq' D) (ReducedN.Orig n, v).
      Proof.
        intros Vq Vq' D n v Hag; apply Reduced.dependees_ext; intro h.
        rewrite !mem_reduceDepsBy.
        split; intros [p [psi [Hd He]]]; exists p, psi; split; try exact Hd.
        - exact (proj1 (encode_agreeOwn_aux Vq Vq' psi)
                   (fun m Hm => Hag p psi m Hd Hm) _ _ _ _ He).
        - exact (proj1 (encode_agreeOwn_aux Vq' Vq psi)
                   (fun m Hm => eq_sym (Hag p psi m Hd Hm)) _ _ _ _ He).
      Qed.

      Lemma dependees_tailFibreBy : forall Vq D n v,
          Reduced.dependees (reduceDepsBy Vq D)
            (ReducedN.Orig n, ReducedV.Orig v) =
          Reduced.dependees
            (reduceDepsBy Vq (DependencyRelFibred.tailFibre D (n, v)))
            (ReducedN.Orig n, ReducedV.Orig v).
      Proof.
        intros Vq D n v; apply Reduced.dependees_ext; intro h.
        rewrite !mem_reduceDepsBy.
        split.
        - intros [p [psi [Hd He]]].
          assert (E := proj1 (encode_depender_orig_aux Vq psi) _ _ _ _ He).
          destruct p as [m v']; unfold embedPkg in E; injection E as -> ->.
          exists (n, v), psi; split; [| exact He].
          apply DependencyRelFibred.mem_tailFibre; auto.
        - intros [p [psi [Hd He]]].
          apply DependencyRelFibred.mem_tailFibre in Hd; destruct Hd as [HD ->].
          exists (n, v), psi; split; [exact HD | exact He].
      Qed.

      Theorem dependees_lookupOrigBy : forall I Vq n v,
          (forall m,
             NSet.In m (ownNegDepNames
               (DependencyRelFibred.tailFibre (inst_deps I) (n, v))) ->
             Vq m = Source.versions (inst_real I) m) ->
          Reduced.dependees (reduceDeps I) (ReducedN.Orig n, ReducedV.Orig v) =
          Reduced.dependees
            (reduceDepsBy Vq
               (DependencyRelFibred.tailFibre (inst_deps I) (n, v)))
            (ReducedN.Orig n, ReducedV.Orig v).
      Proof.
        intros I Vq n v HVq; unfold reduceDeps.
        rewrite dependees_tailFibreBy; apply dependees_origAgree.
        intros p psi m Hpf Hm; symmetry; apply HVq.
        apply mem_ownNegDepNames; exists p, psi; auto.
      Qed.

      Theorem dependees_lookupOrig : forall I n v,
          Reduced.dependees (reduceDeps I) (ReducedN.Orig n, ReducedV.Orig v) =
          Reduced.dependees (reduceDeps (pkgSubInst I (n, v)))
            (ReducedN.Orig n, ReducedV.Orig v).
      Proof.
        intros [R D r] n v; rewrite (dependees_lookupOrigBy (MkInst R D r)
          (Source.versions (Source.namePreimage R
             (ownNegDepNames (DependencyRelFibred.tailFibre D (n, v)))))).
        - reflexivity.
        - intros m Hn; apply Source.versions_namePreimage; exact Hn.
      Qed.

      Theorem dependees_lookupAbsent : forall I n,
          Reduced.dependees (reduceDeps I) (ReducedN.Orig n, ReducedV.Bot) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n; apply Reduced.dependees_empty_iff; intros h H.
        apply mem_reduceDeps in H.
        destruct H as [[n' v] [psi [_ He]]].
        assert (E := proj1 (encode_depender_orig_aux
                              (Source.versions (inst_real I)) psi)
                       _ _ _ _ He).
        unfold embedPkg in E; discriminate.
      Qed.

      Theorem versions_lookupDisjunct : forall I (chis : list Formula),
          (exists q vs,
              Reduced.DependencyRel.In (q, (ReducedN.Disjunct chis, vs))
                (reduceDeps I)) ->
          Reduced.versions (reduceReal I) (ReducedN.Disjunct chis) =
          idxSet (List.length chis).
      Proof.
        intros I chis [p [vs Hd]].
        apply mem_reduceDeps in Hd; destruct Hd as [q [psi [HD He]]].
        pose proof (proj1
          (encode_dependee_synthetic_aux (Source.versions (inst_real I)) psi)
                      (embedPkg q) p (ReducedN.Disjunct chis) vs He) as Hsub.
        cbn [fst snd] in Hsub.
        apply Reduced.VSet.ext; intro w.
        rewrite Reduced.mem_versions, mem_idxSet, mem_reduceReal.
        split.
        - intros [[[m u] [_ Hq]] | [[q1 [psi1 [_ Hw]]] | [n [_ [_ Hp']]]]].
          + unfold embedPkg in Hq; discriminate Hq.
          + pose proof (proj1 (arisingPkgs_synthetic_aux psi1) _ _ _ Hw) as Hg.
            cbn [fst syntheticPkgs] in Hg; apply mem_idxPkgs in Hg.
            destruct Hg as [i [Hi Hq]]; exists i;
              split; [exact Hi | congruence].
          + discriminate Hp'.
        - intros [i [Hi ->]]; right; left; exists q, psi; split; [exact HD |].
          apply Hsub; cbn [syntheticPkgs]; apply mem_idxPkgs;
            exists i; split; [exact Hi | reflexivity].
      Qed.

      Lemma encodeDisj_alt :
        forall Vq (psi : Formula) (n : ReducedN.t) (i0 j : nat)
                                    (chi : Formula) (d : Reduced.Dependee.t),
          List.nth_error (spine psi) j = Some chi ->
          Reduced.DependencyRel.In ((n, ReducedV.Idx (i0 + j)), d)
            (encode Vq (n, ReducedV.Idx (i0 + j)) chi) ->
          Reduced.DependencyRel.In ((n, ReducedV.Idx (i0 + j)), d)
            (encodeDisj Vq n i0 psi).
      Proof.
        intros Vq psi;
          induction psi
            as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
          intros n i0 j chi d Hg Hd; simpl in Hg.
        - destruct j as [| j]; [| destruct j; discriminate].
          injection Hg as <-; replace (i0 + 0) with i0 in * by lia; exact Hd.
        - destruct j as [| j]; [| destruct j; discriminate].
          injection Hg as <-; replace (i0 + 0) with i0 in * by lia; exact Hd.
        - destruct j as [| j].
          + injection Hg as <-; replace (i0 + 0) with i0 in * by lia;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          + apply Reduced.DependencyRel.union_spec; right;
              replace (i0 + S j) with (S i0 + j) in * by lia;
              exact (IHb n (S i0) j chi d Hg Hd).
        - destruct j as [| j]; [| destruct j; discriminate].
          injection Hg as <-; replace (i0 + 0) with i0 in * by lia; exact Hd.
      Qed.

      Lemma encodeConjNeg_alt : forall Vq (psi : Formula) (n : ReducedN.t)
                                       (i0 j : nat) (chi : Formula)
                                       (d : Reduced.Dependee.t),
          List.nth_error (negSpine psi) j = Some chi ->
          Reduced.DependencyRel.In ((n, ReducedV.Idx (i0 + j)), d)
            (encode Vq (n, ReducedV.Idx (i0 + j)) chi) ->
          Reduced.DependencyRel.In ((n, ReducedV.Idx (i0 + j)), d)
            (encodeConjNeg Vq n i0 psi).
      Proof.
        intros Vq psi;
          induction psi
            as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
          intros n i0 j chi d Hg Hd; simpl in Hg.
        - destruct j as [| j]; [| destruct j; discriminate].
          injection Hg as <-; replace (i0 + 0) with i0 in * by lia; exact Hd.
        - destruct j as [| j].
          + injection Hg as <-; replace (i0 + 0) with i0 in * by lia;
              apply Reduced.DependencyRel.union_spec; left; exact Hd.
          + apply Reduced.DependencyRel.union_spec; right;
              replace (i0 + S j) with (S i0 + j) in * by lia;
              exact (IHb n (S i0) j chi d Hg Hd).
        - destruct j as [| j]; [| destruct j; discriminate].
          injection Hg as <-; replace (i0 + 0) with i0 in * by lia; exact Hd.
        - destruct j as [| j]; [| destruct j; discriminate].
          injection Hg as <-; replace (i0 + 0) with i0 in * by lia; exact Hd.
      Qed.

      Lemma arisingPkgs_alt_aux : forall Vq (psi : Formula),
          (forall (p : Reduced.Package.t) (chis : list Formula) (i : nat)
            (chi : Formula)
                  (d : Reduced.Dependee.t),
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
                (arisingPkgs p psi) ->
              List.nth_error chis i = Some chi ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encode Vq (ReducedN.Disjunct chis, ReducedV.Idx i) chi) ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encode Vq p psi)) /\
          (forall (p : Reduced.Package.t) (chis : list Formula) (i : nat)
            (chi : Formula)
                  (d : Reduced.Dependee.t),
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
                (arisingNeg p psi) ->
              List.nth_error chis i = Some chi ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encode Vq (ReducedN.Disjunct chis, ReducedV.Idx i) chi) ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encodeNNFneg Vq p psi)) /\
          (forall (n : ReducedN.t) (i0 : nat) (chis : list Formula) (i : nat)
                  (chi : Formula) (d : Reduced.Dependee.t),
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
                (arisingDisj n i0 psi) ->
              List.nth_error chis i = Some chi ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encode Vq (ReducedN.Disjunct chis, ReducedV.Idx i) chi) ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encodeDisj Vq n i0 psi)) /\
          (forall (n : ReducedN.t) (i0 : nat) (chis : list Formula) (i : nat)
                  (chi : Formula) (d : Reduced.Dependee.t),
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
                (arisingConjNeg n i0 psi) ->
              List.nth_error chis i = Some chi ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encode Vq (ReducedN.Disjunct chis, ReducedV.Idx i) chi) ->
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encodeConjNeg Vq n i0 psi)).
      Proof.
        intros Vq psi;
          induction psi
            as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4; intros; exfalso; eapply SOpt.empty_in; eassumption.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p chis i chi d H Hg Hd; simpl in H; simpl;
              apply Reduced.PackageSet.union_spec in H;
                apply Reduced.DependencyRel.union_spec;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ _ H Hg Hd)
              | right; exact (IHb1 _ _ _ _ _ H Hg Hd)].
          + intros p chis i chi d H Hg Hd; simpl in H; simpl.
            apply Reduced.PackageSet.union_spec in H; apply SOed.add_in;
              destruct H as [H | H];
                [| right; apply Reduced.DependencyRel.union_spec].
            * apply mem_idxPkgs in H; destruct H as [j [_ H]];
                injection H as H1 H2; subst chis; subst i; right;
                apply Reduced.DependencyRel.union_spec; destruct j as [| j];
                simpl in Hg; [left | right].
              -- injection Hg as <-; exact Hd.
              -- exact (encodeConjNeg_alt Vq psiR
                          (ReducedN.Disjunct (FNeg psiL :: negSpine psiR))
                          1 j chi d Hg Hd).
            * apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
                [left; exact (IHa2 _ _ _ _ _ H Hg Hd)
                | right; exact (IHb4 _ _ _ _ _ _ H Hg Hd)].
          + intros n i0 chis i chi d H Hg Hd; simpl in H; simpl;
              apply Reduced.PackageSet.union_spec in H;
                apply Reduced.DependencyRel.union_spec;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ _ H Hg Hd)
              | right; exact (IHb1 _ _ _ _ _ H Hg Hd)].
          + intros n i0 chis i chi d H Hg Hd; simpl in H; simpl;
              apply Reduced.PackageSet.union_spec in H;
                apply Reduced.DependencyRel.union_spec;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ _ H Hg Hd)
              | right; exact (IHb4 _ _ _ _ _ _ H Hg Hd)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p chis i chi d H Hg Hd; simpl in H; simpl.
            apply Reduced.PackageSet.union_spec in H; apply SOed.add_in;
              destruct H as [H | H];
                [| right; apply Reduced.DependencyRel.union_spec].
            * apply mem_idxPkgs in H; destruct H as [j [_ H]];
                injection H as H1 H2; subst chis; subst i; right;
                apply Reduced.DependencyRel.union_spec; destruct j as [| j];
                simpl in Hg; [left | right].
              -- injection Hg as <-; exact Hd.
              -- exact (encodeDisj_alt Vq psiR
                          (ReducedN.Disjunct (psiL :: spine psiR))
                          1 j chi d Hg Hd).
            * apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
                [left; exact (IHa1 _ _ _ _ _ H Hg Hd)
                | right; exact (IHb3 _ _ _ _ _ _ H Hg Hd)].
          + intros p chis i chi d H Hg Hd; simpl in H; simpl;
              apply Reduced.PackageSet.union_spec in H;
                apply Reduced.DependencyRel.union_spec;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ _ H Hg Hd)
              | right; exact (IHb2 _ _ _ _ _ H Hg Hd)].
          + intros n i0 chis i chi d H Hg Hd; simpl in H; simpl;
              apply Reduced.PackageSet.union_spec in H;
                apply Reduced.DependencyRel.union_spec;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ _ H Hg Hd)
              | right; exact (IHb3 _ _ _ _ _ _ H Hg Hd)].
          + intros n i0 chis i chi d H Hg Hd; simpl in H; simpl;
              apply Reduced.PackageSet.union_spec in H;
                apply Reduced.DependencyRel.union_spec;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ _ H Hg Hd)
              | right; exact (IHb2 _ _ _ _ _ H Hg Hd)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros p chis i chi d H Hg Hd; exact (IHa2 _ _ _ _ _ H Hg Hd).
          + intros p chis i chi d H Hg Hd; exact (IHa1 _ _ _ _ _ H Hg Hd).
          + intros n i0 chis i chi d H Hg Hd; exact (IHa2 _ _ _ _ _ H Hg Hd).
          + intros n i0 chis i chi d H Hg Hd; exact (IHa1 _ _ _ _ _ H Hg Hd).
      Qed.

      Lemma encode_alt_aux : forall Vq (psi : Formula),
          (forall (q : Reduced.Package.t) (chis : list Formula) (i : nat)
                  (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encode Vq q psi) ->
              q = (ReducedN.Disjunct chis, ReducedV.Idx i) \/
              (exists chi, List.nth_error chis i = Some chi /\
                         Reduced.DependencyRel.In
                           ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                           (encode Vq
                              (ReducedN.Disjunct chis, ReducedV.Idx i) chi))) /\
          (forall (q : Reduced.Package.t) (chis : list Formula) (i : nat)
                  (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encodeNNFneg Vq q psi) ->
              q = (ReducedN.Disjunct chis, ReducedV.Idx i) \/
              (exists chi, List.nth_error chis i = Some chi /\
                         Reduced.DependencyRel.In
                           ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                           (encode Vq
                              (ReducedN.Disjunct chis, ReducedV.Idx i) chi))) /\
          (forall (n : ReducedN.t) (i0 : nat) (chis : list Formula) (i : nat)
                  (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encodeDisj Vq n i0 psi) ->
              (n = ReducedN.Disjunct chis /\
               exists j chi, i = i0 + j /\
                           List.nth_error (spine psi) j = Some chi /\
                           Reduced.DependencyRel.In
                             ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                             (encode Vq
                                (ReducedN.Disjunct chis, ReducedV.Idx i) chi))
              \/
              (exists chi, List.nth_error chis i = Some chi /\
                         Reduced.DependencyRel.In
                           ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                           (encode Vq
                              (ReducedN.Disjunct chis, ReducedV.Idx i) chi))) /\
          (forall (n : ReducedN.t) (i0 : nat) (chis : list Formula) (i : nat)
                  (d : Reduced.Dependee.t),
              Reduced.DependencyRel.In
                ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                (encodeConjNeg Vq n i0 psi) ->
              (n = ReducedN.Disjunct chis /\
               exists j chi, i = i0 + j /\
                           List.nth_error (negSpine psi) j = Some chi /\
                           Reduced.DependencyRel.In
                             ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                             (encode Vq
                                (ReducedN.Disjunct chis, ReducedV.Idx i) chi))
              \/
              (exists chi, List.nth_error chis i = Some chi /\
                         Reduced.DependencyRel.In
                           ((ReducedN.Disjunct chis, ReducedV.Idx i), d)
                           (encode Vq
                              (ReducedN.Disjunct chis, ReducedV.Idx i) chi))).
      Proof.
        intros Vq psi;
          induction psi
            as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4.
          + intros q chis i d H; apply SOed.singleton_in in H;
              left; congruence.
          + intros q chis i d H; apply SOed.singleton_in in H;
              left; congruence.
          + intros n i0 chis i d H; apply SOed.singleton_in in H;
              injection H as H1 H2 H3; left; split; [congruence |].
            exists 0, (FAtom m vs); subst i;
              split; [lia | split; [reflexivity |]].
            apply SOed.singleton_in; subst d; reflexivity.
          + intros n i0 chis i d H; apply SOed.singleton_in in H;
              injection H as H1 H2 H3; left; split; [congruence |].
            exists 0, (FNeg (FAtom m vs)); subst i;
              split; [lia | split; [reflexivity |]].
            simpl; apply SOed.singleton_in; subst d; reflexivity.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q chis i d H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              destruct H as [H | H];
              [exact (IHa1 _ _ _ _ H) | exact (IHb1 _ _ _ _ H)].
          + intros q chis i d H; simpl in H; apply SOed.add_in in H;
              destruct H as [H | H]; [left; congruence |].
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H].
            * destruct (IHa2 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; right; exists (FNeg psiL);
                subst chis; subst i; split; [reflexivity | exact H].
            * destruct (IHb4 _ _ _ _ _ H)
                as [[Eq [j [chi [Hk [Hg Hin]]]]] | Hex];
                [| right; exact Hex].
              injection Eq as Eq; right; exists chi; subst chis; subst i;
                split; [| exact Hin].
              simpl; exact Hg.
          + intros n i0 chis i d H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
                destruct H as [H | H].
            * destruct (IHa1 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; subst n; left;
                split; [reflexivity |].
              exists 0, (FConj psiL psiR); subst i;
                split; [lia | split; [reflexivity |]].
              simpl; apply Reduced.DependencyRel.union_spec; left;
                exact H.
            * destruct (IHb1 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; subst n; left;
                split; [reflexivity |].
              exists 0, (FConj psiL psiR); subst i;
                split; [lia | split; [reflexivity |]].
              simpl; apply Reduced.DependencyRel.union_spec; right;
                exact H.
          + intros n i0 chis i d H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
                destruct H as [H | H].
            * destruct (IHa2 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; subst n; left;
                split; [reflexivity |].
              exists 0, (FNeg psiL); subst i;
                split; [lia | split; [reflexivity |]].
              exact H.
            * destruct (IHb4 _ _ _ _ _ H)
                as [[Eq [j [chi [Hk [Hg Hin]]]]] | Hex];
                [| right; exact Hex].
              left; split; [exact Eq |]; exists (S j), chi;
                split; [lia | split; [exact Hg | exact Hin]].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q chis i d H; simpl in H; apply SOed.add_in in H;
              destruct H as [H | H]; [left; congruence |].
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H].
            * destruct (IHa1 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; right; exists psiL;
                subst chis; subst i; split; [reflexivity | exact H].
            * destruct (IHb3 _ _ _ _ _ H)
                as [[Eq [j [chi [Hk [Hg Hin]]]]] | Hex];
                [| right; exact Hex].
              injection Eq as Eq; right; exists chi; subst chis; subst i;
                split; [| exact Hin].
              simpl; exact Hg.
          + intros q chis i d H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
              destruct H as [H | H];
              [exact (IHa2 _ _ _ _ H) | exact (IHb2 _ _ _ _ H)].
          + intros n i0 chis i d H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
                destruct H as [H | H].
            * destruct (IHa1 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; subst n; left;
                split; [reflexivity |].
              exists 0, psiL; subst i; split; [lia | split; [reflexivity |]].
              exact H.
            * destruct (IHb3 _ _ _ _ _ H)
                as [[Eq [j [chi [Hk [Hg Hin]]]]] | Hex];
                [| right; exact Hex].
              left; split; [exact Eq |]; exists (S j), chi;
                split; [lia | split; [exact Hg | exact Hin]].
          + intros n i0 chis i d H; simpl in H;
              apply Reduced.DependencyRel.union_spec in H;
                destruct H as [H | H].
            * destruct (IHa2 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; subst n; left;
                split; [reflexivity |].
              exists 0, (FNeg (FDisj psiL psiR)); subst i;
                split; [lia | split; [reflexivity |]].
              simpl; apply Reduced.DependencyRel.union_spec; left;
                exact H.
            * destruct (IHb2 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
              injection Eq as Eq1 Eq2; subst n; left;
                split; [reflexivity |].
              exists 0, (FNeg (FDisj psiL psiR)); subst i;
                split; [lia | split; [reflexivity |]].
              simpl; apply Reduced.DependencyRel.union_spec; right;
                exact H.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros q chis i d H; exact (IHa2 _ _ _ _ H).
          + intros q chis i d H; exact (IHa1 _ _ _ _ H).
          + intros n i0 chis i d H; simpl in H.
            destruct (IHa2 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
            injection Eq as Eq1 Eq2; subst n; left;
              split; [reflexivity |].
            exists 0, (FNeg psi'); subst i;
              split; [lia | split; [reflexivity |]].
            exact H.
          + intros n i0 chis i d H; simpl in H.
            destruct (IHa1 _ _ _ _ H) as [Eq | Hex]; [| right; exact Hex].
            injection Eq as Eq1 Eq2; subst n; left;
              split; [reflexivity |].
            exists 0, (FNeg (FNeg psi')); subst i;
              split; [lia | split; [reflexivity |]].
            exact H.
      Qed.

      Lemma negNames_fnames : forall psi m,
          NSet.In m (negNames psi) -> NSet.In m (fnames psi).
      Proof.
        induction psi
          as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
          intros m Hm; cbn [negNames fnames] in *.
        - destruct (NSet.empty_spec Hm).
        - apply NSet.union_spec in Hm; apply NSet.union_spec.
          destruct Hm as [Hm | Hm];
            [left; exact (IHa _ Hm) | right; exact (IHb _ Hm)].
        - apply NSet.union_spec in Hm; apply NSet.union_spec.
          destruct Hm as [Hm | Hm];
            [left; exact (IHa _ Hm) | right; exact (IHb _ Hm)].
        - exact Hm.
      Qed.

      Lemma spine_negNames : forall psiR chi m,
          List.In chi (spine psiR) -> NSet.In m (negNames chi) ->
          NSet.In m (negNames psiR).
      Proof.
        induction psiR
          as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
          intros chi m Hg Hm; cbn [spine] in Hg;
          try (destruct Hg as [<- | []]; exact Hm).
        destruct Hg as [<- | Hg]; cbn [negNames]; apply NSet.union_spec;
          [left; exact Hm | right; exact (IHb _ _ Hg Hm)].
      Qed.

      Lemma negSpine_negNames : forall psiR chi m,
          List.In chi (negSpine psiR) -> NSet.In m (negNames chi) ->
          NSet.In m (fnames psiR).
      Proof.
        induction psiR
          as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
          intros chi m Hg Hm; cbn [negSpine] in Hg;
          try (destruct Hg as [<- | []]; exact Hm).
        destruct Hg as [<- | Hg]; cbn [fnames]; apply NSet.union_spec;
          [left; exact Hm | right; exact (IHb _ _ Hg Hm)].
      Qed.

      Lemma arisingPkgs_negNames_aux : forall psi : Formula,
          (forall (p : Reduced.Package.t) chis i chi m,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, i)
                (arisingPkgs p psi) ->
              List.In chi chis -> NSet.In m (negNames chi) ->
              NSet.In m (negNames psi)) /\
          (forall (p : Reduced.Package.t) chis i chi m,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, i)
                (arisingNeg p psi) ->
              List.In chi chis -> NSet.In m (negNames chi) ->
              NSet.In m (fnames psi)) /\
          (forall (n : ReducedN.t) (i : nat) chis i' chi m,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, i')
                (arisingDisj n i psi) ->
              List.In chi chis -> NSet.In m (negNames chi) ->
              NSet.In m (negNames psi)) /\
          (forall (n : ReducedN.t) (i : nat) chis i' chi m,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, i')
                (arisingConjNeg n i psi) ->
              List.In chi chis -> NSet.In m (negNames chi) ->
              NSet.In m (fnames psi)).
      Proof.
        induction psi
          as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4; intros; exfalso; eapply SOpt.empty_in; eassumption.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p chis v chi m H Hg Hm; simpl in H; cbn [negNames].
            apply NSet.union_spec; apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ _ H Hg Hm)
              | right; exact (IHb1 _ _ _ _ _ H Hg Hm)].
          + intros p chis v chi m H Hg Hm; simpl in H; cbn [fnames].
            apply NSet.union_spec.
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
              [| apply Reduced.PackageSet.union_spec in H;
                destruct H as [H | H]].
            * apply mem_idxPkgs in H; destruct H as [k [_ E]].
              injection E as -> _; destruct Hg as [<- | Hg];
                [left; exact Hm
                | right; exact (negSpine_negNames _ _ _ Hg Hm)].
            * left; exact (IHa2 _ _ _ _ _ H Hg Hm).
            * right; exact (IHb4 _ _ _ _ _ _ H Hg Hm).
          + intros n i chis v chi m H Hg Hm; simpl in H; cbn [negNames].
            apply NSet.union_spec; apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ _ H Hg Hm)
              | right; exact (IHb1 _ _ _ _ _ H Hg Hm)].
          + intros n i chis v chi m H Hg Hm; simpl in H; cbn [fnames].
            apply NSet.union_spec; apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ _ H Hg Hm)
              | right; exact (IHb4 _ _ _ _ _ _ H Hg Hm)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros p chis v chi m H Hg Hm; simpl in H; cbn [negNames].
            apply NSet.union_spec.
            apply Reduced.PackageSet.union_spec in H; destruct H as [H | H];
              [| apply Reduced.PackageSet.union_spec in H;
                destruct H as [H | H]].
            * apply mem_idxPkgs in H; destruct H as [k [_ E]].
              injection E as -> _; destruct Hg as [<- | Hg];
                [left; exact Hm
                | right; exact (spine_negNames _ _ _ Hg Hm)].
            * left; exact (IHa1 _ _ _ _ _ H Hg Hm).
            * right; exact (IHb3 _ _ _ _ _ _ H Hg Hm).
          + intros p chis v chi m H Hg Hm; simpl in H; cbn [fnames].
            apply NSet.union_spec; apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ _ H Hg Hm)
              | right; exact (IHb2 _ _ _ _ _ H Hg Hm)].
          + intros n i chis v chi m H Hg Hm; simpl in H; cbn [negNames].
            apply NSet.union_spec; apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ _ H Hg Hm)
              | right; exact (IHb3 _ _ _ _ _ _ H Hg Hm)].
          + intros n i chis v chi m H Hg Hm; simpl in H; cbn [fnames].
            apply NSet.union_spec; apply Reduced.PackageSet.union_spec in H;
              destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ _ H Hg Hm)
              | right; exact (IHb2 _ _ _ _ _ H Hg Hm)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros p chis v chi m H Hg Hm; simpl in H.
            exact (IHa2 _ _ _ _ _ H Hg Hm).
          + intros p chis v chi m H Hg Hm; simpl in H.
            exact (negNames_fnames _ _ (IHa1 _ _ _ _ _ H Hg Hm)).
          + intros n i chis v chi m H Hg Hm; simpl in H.
            exact (IHa2 _ _ _ _ _ H Hg Hm).
          + intros n i chis v chi m H Hg Hm; simpl in H.
            exact (negNames_fnames _ _ (IHa1 _ _ _ _ _ H Hg Hm)).
      Qed.

      Lemma dependees_disjunctBy : forall Vq D chis i,
          (exists p psi, DependencyRel.In (p, psi) D /\
             Reduced.PackageSet.In (ReducedN.Disjunct chis, i)
               (arisingPkgs (embedPkg p) psi)) ->
          Reduced.dependees (reduceDepsBy Vq D) (ReducedN.Disjunct chis, i) =
          match disjAlt chis i with
          | Some chi =>
              Reduced.dependees (encode Vq (ReducedN.Disjunct chis, i) chi)
                (ReducedN.Disjunct chis, i)
          | None => Reduced.DependeeSet.empty
          end.
      Proof.
        intros Vq D chis i [p [psi [HD Hw]]].
        pose proof (proj1 (arisingPkgs_synthetic_aux psi) _ _ _ Hw) as Hgd.
        cbn [fst syntheticPkgs] in Hgd; apply mem_idxPkgs in Hgd.
        destruct Hgd as [k [Hk Hi]].
        assert (Hv : i = ReducedV.Idx k) by congruence; subst i.
        cbn [disjAlt].
        destruct (List.nth_error chis k) as [chi |] eqn:E;
          [| apply List.nth_error_None in E; lia].
        apply Reduced.dependees_ext; intro h; rewrite mem_reduceDepsBy.
        split.
        - intros [q [psi' [_ He]]].
          destruct (proj1 (encode_alt_aux Vq psi') _ _ _ _ He)
            as [Eq | [chi' [Hg' Hin]]].
          + destruct q as [m u]; unfold embedPkg in Eq; simpl in Eq;
              discriminate.
          + rewrite E in Hg'; injection Hg' as <-; exact Hin.
        - intro Hin; exists p, psi; split; [exact HD |].
          exact (proj1 (arisingPkgs_alt_aux Vq psi) _ _ _ _ _ Hw E Hin).
      Qed.

      Lemma dependees_disjunctAgree : forall Vq Vq' D D' chis i,
          (exists p psi, DependencyRel.In (p, psi) D /\
             Reduced.PackageSet.In (ReducedN.Disjunct chis, i)
               (arisingPkgs (embedPkg p) psi)) ->
          (exists p psi, DependencyRel.In (p, psi) D' /\
             Reduced.PackageSet.In (ReducedN.Disjunct chis, i)
               (arisingPkgs (embedPkg p) psi)) ->
          (forall chi m, disjAlt chis i = Some chi ->
             NSet.In m (negNames chi) -> Vq m = Vq' m) ->
          Reduced.dependees (reduceDepsBy Vq D) (ReducedN.Disjunct chis, i) =
          Reduced.dependees (reduceDepsBy Vq' D')
            (ReducedN.Disjunct chis, i).
      Proof.
        intros Vq Vq' D D' chis i HD HD' Hag.
        rewrite (dependees_disjunctBy Vq D chis i HD),
          (dependees_disjunctBy Vq' D' chis i HD').
        destruct (disjAlt chis i) as [chi |] eqn:Eg; [| reflexivity].
        rewrite (proj1 (encode_agreeNeg_aux Vq Vq' chi
                          (fun m Hm => Hag chi m eq_refl Hm))).
        reflexivity.
      Qed.

      Theorem dependees_lookupDisjunctBy : forall I R' D' Vq chis i,
          DependencyRel.Subset D' (inst_deps I) ->
          Reduced.PackageSet.In (ReducedN.Disjunct chis, i)
            (reduceReal {| inst_real := R'; inst_deps := D'
                         ; inst_root := inst_root I |}) ->
          (forall p psi m, DependencyRel.In (p, psi) D' ->
            NSet.In m (negNames psi) ->
                         Vq m = Source.versions (inst_real I) m) ->
          Reduced.dependees (reduceDeps I) (ReducedN.Disjunct chis, i) =
          Reduced.dependees (reduceDepsBy Vq D') (ReducedN.Disjunct chis, i).
      Proof.
        intros [R D r] R' D' Vq chis i Hsub Hin HVq.
        apply mem_reduceReal in Hin; cbn [inst_real inst_deps] in *.
        destruct Hin as [[[n v] [_ Hq]] | [[p [psi [HD Hw]]]
                        | [n [_ [_ Hp']]]]];
          [unfold embedPkg in Hq; discriminate Hq | | discriminate Hp'].
        unfold reduceDeps; cbn [inst_real inst_deps].
        rewrite (dependees_disjunctBy (Source.versions R) D chis i)
          by (exists p, psi; split; [exact (Hsub _ HD) | exact Hw]).
        rewrite (dependees_disjunctBy Vq D' chis i)
          by (exists p, psi; split; [exact HD | exact Hw]).
        destruct (disjAlt chis i) as [chi |] eqn:Eg; [| reflexivity].
        assert (Hg : List.In chi chis).
        { destruct i as [v | k |]; cbn [disjAlt] in Eg; try discriminate.
          exact (nth_error_In _ _ Eg). }
        rewrite (proj1 (encode_agreeNeg_aux (Source.versions R) Vq chi
                          (fun m Hm =>
                             eq_sym (HVq p psi m HD
                                       (proj1 (arisingPkgs_negNames_aux psi)
                                          _ _ _ _ _ Hw Hg Hm))))).
        reflexivity.
      Qed.

      Lemma idxPkgs_idx : forall chis chis' j k,
          Reduced.PackageSet.In (ReducedN.Disjunct chis, j)
            (idxPkgs (ReducedN.Disjunct chis') (List.length chis')) ->
          k < List.length chis ->
          Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx k)
            (idxPkgs (ReducedN.Disjunct chis') (List.length chis')).
      Proof.
        intros chis chis' j k H Hk; apply mem_idxPkgs in H.
        destruct H as [i [_ E]]; injection E as Ec _; subst chis'.
        apply mem_idxPkgs; exists k; split; [exact Hk | reflexivity].
      Qed.

      Lemma arisingPkgs_idx_aux : forall psi : Formula,
          (forall (p : Reduced.Package.t) chis j k,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, j)
                (arisingPkgs p psi) ->
              k < List.length chis ->
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx k)
                (arisingPkgs p psi)) /\
          (forall (p : Reduced.Package.t) chis j k,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, j)
                (arisingNeg p psi) ->
              k < List.length chis ->
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx k)
                (arisingNeg p psi)) /\
          (forall (n : ReducedN.t) (i : nat) chis j k,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, j)
                (arisingDisj n i psi) ->
              k < List.length chis ->
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx k)
                (arisingDisj n i psi)) /\
          (forall (n : ReducedN.t) (i : nat) chis j k,
              Reduced.PackageSet.In (ReducedN.Disjunct chis, j)
                (arisingConjNeg n i psi) ->
              k < List.length chis ->
              Reduced.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx k)
                (arisingConjNeg n i psi)).
      Proof.
        induction psi
          as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4; intros; exfalso; eapply SOpt.empty_in; eassumption.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q chis j k H Hk; cbn [arisingPkgs] in H |- *.
            rewrite Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H Hk)
              | right; exact (IHb1 _ _ _ _ H Hk)].
          + intros q chis j k H Hk; cbn [arisingNeg] in H |- *.
            rewrite !Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | [H | H]];
              [left; exact (idxPkgs_idx _ _ _ _ H Hk)
              | right; left; exact (IHa2 _ _ _ _ H Hk)
              | right; right; exact (IHb4 _ _ _ _ _ H Hk)].
          + intros n i chis j k H Hk; cbn [arisingDisj] in H |- *.
            rewrite Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H Hk)
              | right; exact (IHb1 _ _ _ _ H Hk)].
          + intros n i chis j k H Hk; cbn [arisingConjNeg] in H |- *.
            rewrite Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H Hk)
              | right; exact (IHb4 _ _ _ _ _ H Hk)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros q chis j k H Hk; cbn [arisingPkgs] in H |- *.
            rewrite !Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | [H | H]];
              [left; exact (idxPkgs_idx _ _ _ _ H Hk)
              | right; left; exact (IHa1 _ _ _ _ H Hk)
              | right; right; exact (IHb3 _ _ _ _ _ H Hk)].
          + intros q chis j k H Hk; cbn [arisingNeg] in H |- *.
            rewrite Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H Hk)
              | right; exact (IHb2 _ _ _ _ H Hk)].
          + intros n i chis j k H Hk; cbn [arisingDisj] in H |- *.
            rewrite Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | H];
              [left; exact (IHa1 _ _ _ _ H Hk)
              | right; exact (IHb3 _ _ _ _ _ H Hk)].
          + intros n i chis j k H Hk; cbn [arisingConjNeg] in H |- *.
            rewrite Reduced.PackageSet.union_spec in H |- *.
            destruct H as [H | H];
              [left; exact (IHa2 _ _ _ _ H Hk)
              | right; exact (IHb2 _ _ _ _ H Hk)].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + intros q chis j k H Hk; exact (IHa2 _ _ _ _ H Hk).
          + intros q chis j k H Hk; exact (IHa1 _ _ _ _ H Hk).
          + intros n i chis j k H Hk; exact (IHa2 _ _ _ _ H Hk).
          + intros n i chis j k H Hk; exact (IHa1 _ _ _ _ H Hk).
      Qed.

      Lemma dependees_disjunctNone : forall Vq D chis i,
          List.nth_error chis i = None ->
          Reduced.dependees (reduceDepsBy Vq D)
            (ReducedN.Disjunct chis, ReducedV.Idx i) =
          Reduced.DependeeSet.empty.
      Proof.
        intros Vq D chis i E; apply Reduced.dependees_empty_iff; intros h H.
        apply mem_reduceDepsBy in H; destruct H as [[m u] [psi [_ He]]].
        destruct (proj1 (encode_alt_aux Vq psi) _ _ _ _ He)
          as [Eq | [chi [Hg _]]].
        - unfold embedPkg in Eq; simpl in Eq; discriminate.
        - rewrite E in Hg; discriminate Hg.
      Qed.

      Theorem dependees_lookupDisjunct : forall I p psi chis j i,
          DependencyRel.In (p, psi) (inst_deps I) ->
          Reduced.PackageSet.In (ReducedN.Disjunct chis, j)
            (arisingPkgs (embedPkg p) psi) ->
          Reduced.dependees (reduceDeps I)
            (ReducedN.Disjunct chis, ReducedV.Idx i) =
          Reduced.dependees
            (reduceDeps
               {| inst_real := Source.namePreimage (inst_real I) (negNames psi)
                ; inst_deps := DependencyRel.singleton (p, psi)
                ; inst_root := inst_root I |})
            (ReducedN.Disjunct chis, ReducedV.Idx i).
      Proof.
        intros I p psi chis j i HD Hw.
        destruct (List.nth_error chis i) as [chi |] eqn:E.
        - assert (Hi : i < List.length chis)
            by (apply List.nth_error_Some; rewrite E; discriminate).
          refine (eq_trans (dependees_lookupDisjunctBy I
                     (Source.namePreimage (inst_real I) (negNames psi))
                     (DependencyRel.singleton (p, psi))
                     (Source.versions
                        (Source.namePreimage (inst_real I) (negNames psi)))
                     chis (ReducedV.Idx i) _ _ _) _).
          + intros e He; apply DependencyRel.singleton_spec in He; subst e;
              exact HD.
          + apply mem_reduceReal; right; left; exists p, psi; split;
              [apply DependencyRel.singleton_spec; reflexivity |].
            exact (proj1 (arisingPkgs_idx_aux psi) _ _ _ _ Hw Hi).
          + intros p' psi' m He Hm; apply DependencyRel.singleton_spec in He.
            injection He as -> ->.
            apply Source.versions_namePreimage; exact Hm.
          + reflexivity.
        - unfold reduceDeps; rewrite !dependees_disjunctNone by exact E.
          reflexivity.
      Qed.

      Lemma versions_reduceReal_orig : forall I (n : N.t) w,
          AbsentNames.hasAbsent n = true ->
          Reduced.PackageSet.In (ReducedN.Orig n, w) (reduceReal I) ->
          Reduced.versions (reduceReal I) (ReducedN.Orig n) =
          Reduced.VSet.add ReducedV.Bot
            (embedVS (Source.versions (inst_real I) n)).
      Proof.
        intros I n w Ha Hw; rewrite <- versions_reduceReal_bot.
        apply Reduced.VSet.ext; intro u; rewrite SOvv.add_in.
        split; [intro H; right; exact H |].
        intros [-> | H]; [| exact H].
        apply Reduced.mem_versions, mem_reduceReal; right; right.
        exists n; split; [| split; [exact Ha | reflexivity]].
        apply mem_reduceReal in Hw.
        destruct Hw as [[[m u'] [HR E]] | [[p [psi [_ Hw]]]
                       | [m [Hm [_ E]]]]].
        - unfold embedPkg in E; injection E as -> _.
          apply mem_instNames; left; exists u'; exact HR.
        - exfalso; exact (arisingPkgs_not_orig _ _ _ _ Hw).
        - injection E as -> _; exact Hm.
      Qed.

      Lemma versions_reduceReal_disjunct : forall I chis w,
          Reduced.PackageSet.In (ReducedN.Disjunct chis, w) (reduceReal I) ->
          Reduced.versions (reduceReal I) (ReducedN.Disjunct chis) =
          idxSet (List.length chis).
      Proof.
        intros I chis w Hw; apply mem_reduceReal in Hw.
        destruct Hw as [[[m u] [_ E]] | [[p [psi [HD Hw]]] | [n [_ [_ E]]]]];
          [unfold embedPkg in E; discriminate E | | discriminate E].
        apply Reduced.VSet.ext; intro u.
        rewrite Reduced.mem_versions, mem_idxSet, mem_reduceReal.
        split.
        - intros [[[m u'] [_ Hq]] | [[q [psi' [_ Hw']]] | [n [_ [_ Hp']]]]].
          + unfold embedPkg in Hq; discriminate Hq.
          + pose proof (proj1 (arisingPkgs_synthetic_aux psi') _ _ _ Hw')
              as Hg.
            cbn [syntheticPkgs] in Hg; apply mem_idxPkgs in Hg.
            destruct Hg as [i [Hi Hq]]; exists i;
              split; [exact Hi | congruence].
          + discriminate Hp'.
        - intros [i [Hi ->]]; right; left; exists p, psi; split; [exact HD |].
          exact (proj1 (arisingPkgs_idx_aux psi) _ _ _ _ Hw Hi).
      Qed.

    End Locality.

    Module Lifting.
      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        SOtp.filterMap tryInvPkg R'.

      Lemma mem_liftReal : forall R' (p : Package.t),
          PackageSet.In p (liftReal R') <->
          Reduced.PackageSet.In (embedPkg p) R'.
      Proof.
        unfold liftReal.
        exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
                 tryInvPkg_some).
      Qed.

      Fixpoint unspine (chi : Formula) (chis : list Formula) : Formula :=
        match chis with
        | nil => chi
        | chi' :: chis' => FDisj chi (unspine chi' chis')
        end.

      Module SOvr := SetOps ReducedV_OT V Reduced.VSet VSet.
      Definition decodeVS (ws : Reduced.VSet.t) : VSet.t :=
        SOvr.filterMap (fun w =>
          match w with ReducedV.Orig v => Some v | _ => None end) ws.

      Definition liftDependee (Vq : N.t -> VSet.t) (h : Reduced.Dependee.t) :
          option Formula :=
        match h with
        | (ReducedN.Orig m, ws) =>
            Some (if Reduced.VSet.mem ReducedV.Bot ws
                  then FNeg (FAtom m (VSet.diff (Vq m) (decodeVS ws)))
                  else FAtom m (decodeVS ws))
        | (ReducedN.Disjunct (chi :: chis), _) => Some (unspine chi chis)
        | (ReducedN.Disjunct nil, _) => None
        end.

      Module SOdl :=
        SetOps Reduced.DependencyElt DependencyElt Reduced.DependencyRel
        DependencyRel.
      Definition liftAtoms (R' : Reduced.PackageSet.t)
          (D' : Reduced.DependencyRel.t) : DependencyRel.t :=
        let Vq := Source.versions (liftReal R') in
        SOdl.filterMap (fun '(q', h) =>
            match tryInvPkg q', liftDependee Vq h with
            | Some q, Some a => Some (q, a)
            | _, _ => None
            end) D'.

      Fixpoint atoms (Vq : N.t -> VSet.t) (psi : Formula) :
          PackageFormulaSet.t :=
        match psi with
        | FAtom n vs => PackageFormulaSet.singleton (FAtom n vs)
        | FConj psiL psiR =>
            PackageFormulaSet.union (atoms Vq psiL) (atoms Vq psiR)
        | FDisj psiL psiR => PackageFormulaSet.singleton (FDisj psiL psiR)
        | FNeg psi' => atomsNeg Vq psi'
        end
      with atomsNeg (Vq : N.t -> VSet.t) (psi : Formula) :
          PackageFormulaSet.t :=
        match psi with
        | FAtom n vs =>
            PackageFormulaSet.singleton
              (if AbsentNames.hasAbsent n
               then FNeg (FAtom n (VSet.inter (Vq n) vs))
               else FAtom n (VSet.diff (Vq n) vs))
        | FConj psiL psiR =>
            PackageFormulaSet.singleton (unspine (FNeg psiL) (negSpine psiR))
        | FDisj psiL psiR =>
            PackageFormulaSet.union (atomsNeg Vq psiL) (atomsNeg Vq psiR)
        | FNeg psi' => atoms Vq psi'
        end.

      Module SOda := SetOps DependencyElt DependencyElt DependencyRel
        DependencyRel.
      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps :=
             SOda.unionMap (fun '(p, psi) =>
               depEdges p (atoms (Source.versions (inst_real I)) psi))
               (inst_deps I)
         ; inst_root := inst_root I |}.

      Theorem liftReal_reduceReal : forall I,
          liftReal (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intro p; rewrite mem_liftReal.
        split; [apply embedPkg_mem_reduceReal |].
        intro Hp; apply mem_reduceReal; left; exists p; auto.
      Qed.

      Lemma unspine_spine : forall psiR psiL,
          unspine psiL (spine psiR) = FDisj psiL psiR.
      Proof.
        intro psiR; induction psiR as [m vs | a _ b _ | a _ b IHb | a _];
          intro psiL; cbn [spine unspine]; try reflexivity.
        rewrite IHb; reflexivity.
      Qed.

      Lemma mem_decodeVS : forall ws u,
          VSet.In u (decodeVS ws) <-> Reduced.VSet.In (ReducedV.Orig u) ws.
      Proof.
        intros ws u; unfold decodeVS; rewrite SOvr.mem_filterMap; split.
        - intros [w [Hw E]]; destruct w; try discriminate E.
          injection E as ->; exact Hw.
        - intro H; exists (ReducedV.Orig u); split; [exact H | reflexivity].
      Qed.

      Lemma liftDependee_embedVS : forall Vq m vs,
          liftDependee Vq (ReducedN.Orig m, embedVS vs) = Some (FAtom m vs).
      Proof.
        intros Vq m vs; cbn [liftDependee].
        replace (Reduced.VSet.mem ReducedV.Bot (embedVS vs)) with false.
        - f_equal; f_equal; apply VSet.ext; intro u.
          rewrite mem_decodeVS; unfold embedVS; rewrite SOvv.mem_map; split.
          + intros [x [Hx E]]; injection E as ->; exact Hx.
          + intro Hu; exists u; auto.
        - symmetry; apply Bool.not_true_iff_false; intro H.
          apply Reduced.VSet.mem_spec in H; unfold embedVS in H.
          apply SOvv.mem_map in H; destruct H as [x [_ E]]; discriminate E.
      Qed.

      Lemma liftDependee_complementVS : forall Vq m vs,
          liftDependee Vq (ReducedN.Orig m, complementVS Vq m vs) =
          Some (if AbsentNames.hasAbsent m
                then FNeg (FAtom m (VSet.inter (Vq m) vs))
                else FAtom m (VSet.diff (Vq m) vs)).
      Proof.
        intros Vq m vs; cbn [liftDependee].
        assert (Hd : decodeVS (complementVS Vq m vs) = VSet.diff (Vq m) vs).
        { apply VSet.ext; intro u; rewrite mem_decodeVS, mem_complementVS,
            VSet.diff_spec; split.
          - intros [[E _] | [u' [Hu [Hn E]]]]; [discriminate E |].
            injection E as ->; auto.
          - intros [Hu Hn]; right; exists u; auto. }
        replace (Reduced.VSet.mem ReducedV.Bot (complementVS Vq m vs))
          with (AbsentNames.hasAbsent m).
        - rewrite Hd; destruct (AbsentNames.hasAbsent m); [| reflexivity].
          f_equal; f_equal; f_equal; apply VSet.ext; intro u.
          rewrite VSet.diff_spec, VSet.diff_spec, VSet.inter_spec.
          destruct (VSet.mem u vs) eqn:Hm;
            [apply VSet.mem_spec in Hm | apply Bool.not_true_iff_false in Hm;
                                         rewrite VSet.mem_spec in Hm];
            tauto.
        - destruct (AbsentNames.hasAbsent m) eqn:Ha; symmetry.
          + apply Reduced.VSet.mem_spec, mem_complementVS; left; auto.
          + apply Bool.not_true_iff_false; intro H.
            apply Reduced.VSet.mem_spec, mem_complementVS in H.
            destruct H as [[_ E] | [u [_ [_ E]]]]; congruence.
      Qed.

      Lemma liftDependee_atoms_aux : forall Vq psi,
          (forall m v h,
              Reduced.DependencyRel.In ((ReducedN.Orig m, ReducedV.Orig v), h)
                (encode Vq (ReducedN.Orig m, ReducedV.Orig v) psi) ->
              exists a, liftDependee Vq h = Some a /\
                        PackageFormulaSet.In a (atoms Vq psi)) /\
          (forall m v h,
              Reduced.DependencyRel.In ((ReducedN.Orig m, ReducedV.Orig v), h)
                (encodeNNFneg Vq (ReducedN.Orig m, ReducedV.Orig v) psi) ->
              exists a, liftDependee Vq h = Some a /\
                        PackageFormulaSet.In a (atomsNeg Vq psi)) /\
          (forall m v a, PackageFormulaSet.In a (atoms Vq psi) ->
              exists h, Reduced.DependencyRel.In
                          ((ReducedN.Orig m, ReducedV.Orig v), h)
                          (encode Vq (ReducedN.Orig m, ReducedV.Orig v) psi) /\
                        liftDependee Vq h = Some a) /\
          (forall m v a, PackageFormulaSet.In a (atomsNeg Vq psi) ->
              exists h, Reduced.DependencyRel.In
                          ((ReducedN.Orig m, ReducedV.Orig v), h)
                          (encodeNNFneg Vq (ReducedN.Orig m, ReducedV.Orig v)
                           psi) /\
                        liftDependee Vq h = Some a).
      Proof.
        intros Vq psi.
        induction psi
          as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa].
        - split4.
          + intros m v h H; apply SOed.singleton_in in H; injection H as ->.
            exists (FAtom o vs); split; [apply liftDependee_embedVS |].
            apply PackageFormulaSet.singleton_spec; reflexivity.
          + intros m v h H; apply SOed.singleton_in in H; injection H as ->.
            eexists; split; [apply liftDependee_complementVS |].
            apply PackageFormulaSet.singleton_spec; reflexivity.
          + intros m v a Ha; apply PackageFormulaSet.singleton_spec in Ha.
            subst a; exists (ReducedN.Orig o, embedVS vs); split;
              [apply SOed.singleton_in; reflexivity
              | apply liftDependee_embedVS].
          + intros m v a Ha; apply PackageFormulaSet.singleton_spec in Ha.
            subst a; exists (ReducedN.Orig o, complementVS Vq o vs); split;
              [apply SOed.singleton_in; reflexivity
              | apply liftDependee_complementVS].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros m v h H; cbn [encode] in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [destruct (IHa1 _ _ _ H) as [a [Ha Hin]]
              | destruct (IHb1 _ _ _ H) as [a [Ha Hin]]];
              exists a; split; try exact Ha; cbn [atoms];
              apply PackageFormulaSet.union_spec; auto.
          + intros m v h H; cbn [encodeNNFneg] in H.
            apply SOed.add_in in H; destruct H as [E | H].
            * injection E as ->; eexists; split; [reflexivity |].
              apply PackageFormulaSet.singleton_spec; reflexivity.
            * exfalso; apply Reduced.DependencyRel.union_spec in H.
              destruct H as [H | H];
                [assert (E := proj1 (proj2
                   (Locality.encode_depender_orig_aux Vq psiL)) _ _ _ _ H)
                | assert (E := proj2 (proj2 (proj2
                   (Locality.encode_depender_orig_aux Vq psiR))) _ _ _ _ _ H)];
                discriminate E.
          + intros m v a Ha; cbn [atoms] in Ha.
            apply PackageFormulaSet.union_spec in Ha; destruct Ha as [Ha | Ha];
              [destruct (IHa3 m v a Ha) as [h [H Hh]]
              | destruct (IHb3 m v a Ha) as [h [H Hh]]];
              exists h; split; try exact Hh; cbn [encode];
              apply Reduced.DependencyRel.union_spec; auto.
          + intros m v a Ha; cbn [atomsNeg] in Ha.
            apply PackageFormulaSet.singleton_spec in Ha; subst a.
            eexists; split; [cbn [encodeNNFneg]; apply SOed.add_in; left;
                             reflexivity | reflexivity].
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4);
            destruct IHb as (IHb1 & IHb2 & IHb3 & IHb4); split4.
          + intros m v h H; cbn [encode] in H.
            apply SOed.add_in in H; destruct H as [E | H].
            * injection E as ->; eexists; split;
                [cbn [liftDependee]; rewrite unspine_spine; reflexivity |].
              apply PackageFormulaSet.singleton_spec; reflexivity.
            * exfalso; apply Reduced.DependencyRel.union_spec in H.
              destruct H as [H | H];
                [assert (E := proj1
                   (Locality.encode_depender_orig_aux Vq psiL) _ _ _ _ H)
                | assert (E := proj1 (proj2 (proj2
                   (Locality.encode_depender_orig_aux Vq psiR))) _ _ _ _ _ H)];
                discriminate E.
          + intros m v h H; cbn [encodeNNFneg] in H.
            apply Reduced.DependencyRel.union_spec in H; destruct H as [H | H];
              [destruct (IHa2 _ _ _ H) as [a [Ha Hin]]
              | destruct (IHb2 _ _ _ H) as [a [Ha Hin]]];
              exists a; split; try exact Ha; cbn [atomsNeg];
              apply PackageFormulaSet.union_spec; auto.
          + intros m v a Ha; cbn [atoms] in Ha.
            apply PackageFormulaSet.singleton_spec in Ha; subst a.
            eexists; split; [cbn [encode]; apply SOed.add_in; left; reflexivity
                            |].
            cbn [liftDependee]; rewrite unspine_spine; reflexivity.
          + intros m v a Ha; cbn [atomsNeg] in Ha.
            apply PackageFormulaSet.union_spec in Ha; destruct Ha as [Ha | Ha];
              [destruct (IHa4 m v a Ha) as [h [H Hh]]
              | destruct (IHb4 m v a Ha) as [h [H Hh]]];
              exists h; split; try exact Hh; cbn [encodeNNFneg];
              apply Reduced.DependencyRel.union_spec; auto.
        - destruct IHa as (IHa1 & IHa2 & IHa3 & IHa4); split4.
          + exact IHa2.
          + exact IHa1.
          + exact IHa4.
          + exact IHa3.
      Qed.

      Theorem liftAtoms_reduceDeps : forall I,
          liftAtoms (reduceReal I) (reduceDeps I) =
          SOda.unionMap (fun '(p, psi) =>
              depEdges p (atoms (Source.versions (inst_real I)) psi))
            (inst_deps I).
      Proof.
        intros [R D r]; apply DependencyRel.ext; intros [p a].
        unfold liftAtoms; rewrite liftReal_reduceReal; cbv zeta;
          cbn [inst_real inst_deps].
        rewrite SOdl.mem_filterMap, SOda.mem_unionMap.
        split.
        - intros [[q' h] [He Hf]].
          destruct (tryInvPkg q') as [q |] eqn:Hq; [| discriminate Hf].
          destruct (liftDependee (Source.versions R) h) as [a' |] eqn:Hh;
            [| discriminate Hf].
          injection Hf as -> ->; apply tryInvPkg_some in Hq; subst q'.
          apply mem_reduceDeps in He; destruct He as [p0 [psi [Hd He]]].
          cbn [inst_real inst_deps] in Hd, He.
          destruct p as [m v]; cbn [embedPkg] in He.
          assert (E := proj1 (Locality.encode_depender_orig_aux _ psi)
                         _ _ _ _ He).
          destruct p0 as [m0 v0]; cbn [embedPkg] in E; injection E as -> ->.
          destruct (proj1 (liftDependee_atoms_aux _ psi) _ _ _ He)
            as [b [Hb Hin]].
          rewrite Hh in Hb; injection Hb as <-.
          exists ((m, v), psi); split; [exact Hd |].
          unfold depEdges; apply SOfd.mem_map; exists a; auto.
        - intros [[p0 psi] [Hd Hin]]; unfold depEdges in Hin.
          apply SOfd.mem_map in Hin; destruct Hin as [a' [Ha E]].
          injection E as <- <-; destruct p as [m v].
          destruct (proj1 (proj2 (proj2 (liftDependee_atoms_aux _ psi)))
                      m v a Ha) as [h [He Hh]].
          exists (embedPkg (m, v), h); split.
          + apply mem_reduceDeps; exists (m, v), psi; split; [exact Hd |].
            exact He.
          + cbn beta iota; rewrite tryInvPkg_embed, Hh; reflexivity.
      Qed.

      Lemma sat_unspine_negSpine : forall S psiR chi,
          Satisfies S (unspine chi (negSpine psiR)) <->
          Satisfies S chi \/ ~ Satisfies S psiR.
      Proof.
        intros S psiR; induction psiR as [m vs | a _ b IHb | a _ b _ | a _];
          intro chi; cbn [negSpine unspine Satisfies]; try reflexivity.
        rewrite IHb; cbn [Satisfies].
        destruct (satisfiesb S a) eqn:Ea;
          [apply satisfiesb_iff in Ea | apply satisfiesb_false_iff in Ea];
          tauto.
      Qed.

      Lemma atoms_ext : forall Vq Vq' psi,
          (forall n, Vq n = Vq' n) ->
          atoms Vq psi = atoms Vq' psi /\ atomsNeg Vq psi = atomsNeg Vq' psi.
      Proof.
        intros Vq Vq' psi E;
          induction psi as [m vs | a IHa b IHb | a IHa b IHb | a IHa];
          cbn [atoms atomsNeg].
        - rewrite E; split; reflexivity.
        - rewrite (proj1 IHa), (proj1 IHb); split; reflexivity.
        - rewrite (proj2 IHa), (proj2 IHb); split; reflexivity.
        - split; [exact (proj2 IHa) | exact (proj1 IHa)].
      Qed.

      Lemma forall_singleton : forall (P : Formula -> Prop) b,
          (forall a, PackageFormulaSet.In a (PackageFormulaSet.singleton b) ->
             P a) <-> P b.
      Proof.
        intros P b; split.
        - intro H; apply H, PackageFormulaSet.singleton_spec; reflexivity.
        - intros H a Ha; apply PackageFormulaSet.singleton_spec in Ha; subst a;
            exact H.
      Qed.

      Theorem satisfies_iff_atoms : forall R S psi,
          PackageSet.Subset S R ->
          (forall m, NSet.In m (fnames psi) ->
             AbsentNames.hasAbsent m = false ->
             exists u, forall u', PackageSet.In (m, u') S <-> u' = u) ->
          Satisfies S psi <->
          (forall a, PackageFormulaSet.In a (atoms (Source.versions R) psi) ->
             Satisfies S a).
      Proof.
        intros R S psi Hsub.
        cut ((forall m, NSet.In m (fnames psi) ->
                AbsentNames.hasAbsent m = false ->
                exists u, forall u', PackageSet.In (m, u') S <-> u' = u) ->
             (Satisfies S psi <->
              (forall a, PackageFormulaSet.In a
                           (atoms (Source.versions R) psi) -> Satisfies S a)) /\
             (~ Satisfies S psi <->
              (forall a, PackageFormulaSet.In a
                           (atomsNeg (Source.versions R) psi) ->
                         Satisfies S a)));
          [intros H Ht; exact (proj1 (H Ht)) |].
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa];
          intro Ht; cbn [atoms atomsNeg Satisfies].
        - rewrite !(forall_singleton (Satisfies S)); split; [reflexivity |].
          destruct (AbsentNames.hasAbsent m) eqn:Ha; cbn [Satisfies].
          + split; intros Hn [v [Hv HS]]; apply Hn; exists v;
              [rewrite VSet.inter_spec in Hv; tauto |].
            split; [| exact HS]; apply VSet.inter_spec; split; [| exact Hv].
            apply Source.mem_versions, Hsub; exact HS.
          + destruct (Ht m (proj2 (NSet.singleton_spec m m) eq_refl) Ha)
              as [u Hu].
            assert (HuS := proj2 (Hu u) eq_refl).
            split.
            * intro Hn; exists u; split; [| exact HuS].
              apply VSet.diff_spec; split;
                [apply Source.mem_versions, Hsub; exact HuS |].
              intro Hv; apply Hn; exists u; auto.
            * intros [w [Hw HwS]] [v [Hv HvS]].
              apply VSet.diff_spec in Hw; destruct Hw as [_ Hw]; apply Hw.
              rewrite (proj1 (Hu w) HwS), <- (proj1 (Hu v) HvS); exact Hv.
        - assert (Hta : forall m, NSet.In m (fnames psiL) ->
                    AbsentNames.hasAbsent m = false ->
                    exists u, forall u', PackageSet.In (m, u') S <-> u' = u)
            by (intros m Hm; apply Ht; cbn [fnames];
                apply NSet.union_spec; auto).
          assert (Htb : forall m, NSet.In m (fnames psiR) ->
                    AbsentNames.hasAbsent m = false ->
                    exists u, forall u', PackageSet.In (m, u') S <-> u' = u)
            by (intros m Hm; apply Ht; cbn [fnames];
                apply NSet.union_spec; auto).
          destruct (IHa Hta) as [IHa1 _]; destruct (IHb Htb) as [IHb1 _].
          rewrite IHa1, IHb1; split.
          + split.
            * intros [HL HR] a Ha; apply PackageFormulaSet.union_spec in Ha;
                destruct Ha as [Ha | Ha]; auto.
            * intro H; split; intros a Ha;
                apply H, PackageFormulaSet.union_spec; auto.
          + rewrite <- IHa1, <- IHb1; split.
            * intros Hn a Ha; apply PackageFormulaSet.singleton_spec in Ha;
                subst a; apply sat_unspine_negSpine; cbn [Satisfies].
              destruct (satisfiesb S psiL) eqn:Ea;
                [apply satisfiesb_iff in Ea | apply satisfiesb_false_iff in Ea];
                tauto.
            * intros H [HL HR].
              assert (Hu := H _ (proj2 (PackageFormulaSet.singleton_spec _ _)
                                  eq_refl)).
              apply sat_unspine_negSpine in Hu; cbn [Satisfies] in Hu; tauto.
        - assert (Hta : forall m, NSet.In m (fnames psiL) ->
                    AbsentNames.hasAbsent m = false ->
                    exists u, forall u', PackageSet.In (m, u') S <-> u' = u)
            by (intros m Hm; apply Ht; cbn [fnames];
                apply NSet.union_spec; auto).
          assert (Htb : forall m, NSet.In m (fnames psiR) ->
                    AbsentNames.hasAbsent m = false ->
                    exists u, forall u', PackageSet.In (m, u') S <-> u' = u)
            by (intros m Hm; apply Ht; cbn [fnames];
                apply NSet.union_spec; auto).
          destruct (IHa Hta) as [_ IHa2]; destruct (IHb Htb) as [_ IHb2].
          split.
          + rewrite (forall_singleton (Satisfies S)); reflexivity.
          + split.
            * intros Hn a Ha; apply PackageFormulaSet.union_spec in Ha;
                destruct Ha as [Ha | Ha];
                [apply (proj1 IHa2) | apply (proj1 IHb2)]; auto.
            * intros H [HL | HR];
                [revert HL; apply (proj2 IHa2) | revert HR; apply (proj2 IHb2)];
                intros a Ha; apply H, PackageFormulaSet.union_spec; auto.
        - destruct (IHa Ht) as [IHa1 IHa2]; split; [exact IHa2 |].
          rewrite <- IHa1; split; [apply satisfies_double_neg |].
          intros H Hn; exact (Hn H).
      Qed.

      Theorem package_formula_lift_resolutions : forall I S,
          (forall m, NSet.In m (depNames (inst_deps I)) ->
             AbsentNames.hasAbsent m = false ->
             exists u, PackageSet.In (m, u) S) ->
          IsResolution (normalForm I) S <-> IsResolution I S.
      Proof.
        intros [R D r] S Htot; unfold normalForm;
          cbn [inst_real inst_deps inst_root] in *.
        assert (Ht : forall p psi, DependencyRel.In (p, psi) D ->
                  Source.VersionUnique S ->
                  forall m, NSet.In m (fnames psi) ->
                  AbsentNames.hasAbsent m = false ->
                  exists u, forall u', PackageSet.In (m, u') S <-> u' = u).
        { intros p psi Hd Huniq m Hm Ha.
          assert (Hn : NSet.In m (depNames D))
            by (apply mem_depNames; exists p, psi; auto).
          destruct (Htot m Hn Ha) as [u Hu]; exists u; intro u'; split;
            [intro H; exact (Huniq m u' u H Hu) | intros ->; exact Hu]. }
        split; intros [Hsub Hroot Hclo Huniq]; constructor;
          cbn [inst_real inst_deps inst_root] in *; try assumption.
        - intros p Hp psi Hd.
          apply (proj2 (satisfies_iff_atoms R S psi Hsub
                          (Ht p psi Hd Huniq))).
          intros a Ha; apply (Hclo p Hp a), SOda.mem_unionMap.
          exists (p, psi); split; [exact Hd | cbn beta iota].
          unfold depEdges; apply SOfd.mem_map; exists a; auto.
        - intros p Hp a Ha; apply SOda.mem_unionMap in Ha.
          destruct Ha as [[q psi] [Hd Ha]]; cbn beta iota in Ha.
          unfold depEdges in Ha; apply SOfd.mem_map in Ha.
          destruct Ha as [b [Hb E]]; injection E as -> ->.
          exact (proj1 (satisfies_iff_atoms R S psi Hsub (Ht q psi Hd Huniq))
                   (Hclo q Hp psi Hd) b Hb).
      Qed.

      Lemma atoms_atoms : forall Vq psi,
          (forall a, PackageFormulaSet.In a (atoms Vq psi) ->
             atoms Vq a = PackageFormulaSet.singleton a) /\
          (forall a, PackageFormulaSet.In a (atomsNeg Vq psi) ->
             atoms Vq a = PackageFormulaSet.singleton a).
      Proof.
        intros Vq psi.
        induction psi as [m vs | psiL [IHL1 IHL2] psiR [IHR1 IHR2]
                         | psiL [IHL1 IHL2] psiR [IHR1 IHR2] | psi [IH1 IH2]];
          cbn [atoms atomsNeg]; split; intros a Ha;
          rewrite ?PackageFormulaSet.union_spec,
            ?PackageFormulaSet.singleton_spec in Ha.
        - hnf in Ha; subst a; reflexivity.
        - hnf in Ha; subst a.
          destruct (AbsentNames.hasAbsent m) eqn:Hm; cbn [atoms atomsNeg];
            [rewrite Hm | reflexivity].
          do 3 f_equal; apply VSet.ext; intro v.
          rewrite !VSet.inter_spec; tauto.
        - destruct Ha as [Ha | Ha]; [apply IHL1 | apply IHR1]; exact Ha.
        - hnf in Ha; subst a; destruct psiR; reflexivity.
        - hnf in Ha; subst a; reflexivity.
        - destruct Ha as [Ha | Ha]; [apply IHL2 | apply IHR2]; exact Ha.
        - apply IH2; exact Ha.
        - apply IH1; exact Ha.
      Qed.

      Theorem package_formula_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intros [R D r]; unfold normalForm;
          cbn [inst_real inst_deps inst_root]; f_equal.
        set (D' := SOda.unionMap _ D).
        assert (Hfix : forall p a, DependencyRel.In (p, a) D' ->
                  atoms (Source.versions R) a = PackageFormulaSet.singleton a).
        { intros p a H; subst D'; apply SOda.mem_unionMap in H.
          destruct H as [[p1 psi] [_ H]]; cbn beta iota in H.
          unfold depEdges in H; apply SOfd.mem_map in H.
          destruct H as [a1 [Ha1 E]]; injection E as _ E; subst a1.
          exact (proj1 (atoms_atoms _ psi) a Ha1). }
        apply DependencyRel.ext; intros [p a].
        rewrite SOda.mem_unionMap; split.
        - intros [[p0 a0] [H Hin]]; cbn beta iota in Hin.
          rewrite (Hfix p0 a0 H) in Hin; unfold depEdges in Hin.
          apply SOfd.mem_map in Hin; destruct Hin as [a1 [Ha1 E]].
          apply PackageFormulaSet.singleton_spec in Ha1; hnf in Ha1; subst a1.
          injection E as E1 E2; subst; exact H.
        - intro H; exists (p, a); split; [exact H | cbn beta iota].
          rewrite (Hfix p a H); unfold depEdges; apply SOfd.mem_map.
          exists a; split; [apply PackageFormulaSet.singleton_spec |];
            reflexivity.
      Qed.
    End Lifting.
  End Reduction.
End FormulaCalculus.

Module AllAbsent (N : UsualOrderedType) <: AbsentNames N.
  Definition hasAbsent (_ : N.t) : bool := true.
End AllAbsent.

Module PackageFormula (N V : UsualOrderedType).
  Module Absent := AllAbsent N.
  Include FormulaCalculus N V Absent.

  Theorem package_formula_completeness :
    forall I (S : PackageSet.t),
      IsResolution I S ->
      Reduction.Reduced.IsResolution (Reduction.reduce I)
        (Reduction.coreResolution I S).
  Proof.
    intros I S Hres.
    apply (Reduction.formula_calculus_completeness I S Hres).
    intros m _ Ha; discriminate Ha.
  Qed.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := PackageSet.t.
    Definition IsResolution := IsResolution.
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) := Reduction.packageFormulaResolution.
    Definition encode := Reduction.coreResolution.
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.package_formula_soundness I S.
    Definition completeness I S (_ : CompletenessHyp I) :=
      package_formula_completeness I S.
  End AsReduction.

  Module AsRepresentative <: Crossing.Representative Reduction.ReducedN_OT
      Reduction.ReducedV_OT Reduction.Reduced AsReduction.
    Definition Package := Package.t.
    Definition dom (S : PackageSet.t) (p : Package.t) : Prop :=
      PackageSet.In p S.
    Definition rep (_ : Inst) : Package.t -> Reduction.Reduced.Package.t :=
      Reduction.embedPkg.

    Lemma decoded : forall I S p,
        Reduction.Reduced.IsResolution (AsReduction.reduce I) S ->
        dom (AsReduction.decode I S) p <->
        Reduction.Reduced.PackageSet.In (rep I p) S.
    Proof. intros I S p _; apply Reduction.mem_packageFormulaResolution. Qed.

    Lemma encoded : forall I S_Psi p,
        AsReduction.IsResolution I S_Psi ->
        dom S_Psi p <->
        Reduction.Reduced.PackageSet.In (rep I p)
          (AsReduction.encode I S_Psi).
    Proof.
      intros I S_Psi p _; unfold rep, AsReduction.encode.
      rewrite <- Reduction.mem_packageFormulaResolution,
        Reduction.package_formula_retraction.
      reflexivity.
    Qed.
  End AsRepresentative.
End PackageFormula.
