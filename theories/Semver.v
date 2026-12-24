From Stdlib Require Import MSets List Bool.
From PackageCalculus Require Import Prelude VersionFormula.

Module Type SemverMatch (V : UsualOrderedType).
  Parameter isPre : V.t -> bool.
  Parameter sameCore : V.t -> V.t -> bool.
End SemverMatch.

(* The version set is a parameter rather than built here because module
   application is generative: an ecosystem evaluates ranges into the same
   set instance its calculus already uses. *)
Module Semver (V : UsualOrderedType) (VSet : SetsOn V)
  (SemverMatch : SemverMatch V).
  Module VSetSpecs := SetSpecs V VSet.
  Module VCompareFacts := UOTCompareFacts V.

  Inductive Comparator : Type :=
  | CAny
  | COp (omega : CmpOp) (c : V.t).

  Definition CompSet := list Comparator.
  Definition Range := list CompSet.

  Definition compMatch (ct : Comparator) (v : V.t) : bool :=
    match ct with
    | CAny => true
    | COp omega c => cmpOpEvalBy V.compare omega v c
    end.

  Definition csPermits (cs : CompSet) (v : V.t) : bool :=
    orb (negb (SemverMatch.isPre v))
      (existsb (fun ct =>
           match ct with
           | CAny => false
           | COp _ c => andb (SemverMatch.isPre c) (SemverMatch.sameCore v c)
           end) cs).

  Definition csHolds (cs : CompSet) (v : V.t) : bool :=
    andb (forallb (fun ct => compMatch ct v) cs) (csPermits cs v).

  Definition rgHolds (rg : Range) (v : V.t) : bool :=
    existsb (fun cs => csHolds cs v) rg.

  Definition rangeEval (rg : Range) (vs : VSet.t) : VSet.t :=
    VSet.filter (rgHolds rg) vs.

  Lemma mem_rangeEval : forall rg vs v,
      VSet.In v (rangeEval rg vs) <-> VSet.In v vs /\ rgHolds rg v = true.
  Proof. intros rg vs v; apply VSetSpecs.filter_spec'. Qed.

  (* An ecosystem that keys its dependencies on the requirement itself
     carries a range inside a set element, which wants an order on the
     syntax; the two list layers take theirs from ListComp. *)
  Module ComparatorComp <: ComparableType.
    Definition t := Comparator.
    Definition rank (ct : t) : nat :=
      match ct with CAny => 0 | COp _ _ => 1 end.

    Definition compare (x y : t) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq =>
          match x, y with
          | COp o1 c1, COp o2 c2 =>
              lex (ComparisonOperatorComp.compare o1 o2) (V.compare c1 c2)
          | _, _ => Eq
          end
      | c => c
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof.
      intros x y; destruct x as [| o1 c1], y as [| o2 c2]; cbn;
        try (split; intro H; congruence).
      rewrite lex_eq_iff, ComparisonOperatorComp.compare_eq_iff,
        VCompareFacts.compare_eq_iff.
      split;
        [intros [-> ->]; reflexivity | intro H; injection H as -> ->; auto].
    Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof.
      intros x y; destruct x as [| o1 c1], y as [| o2 c2]; cbn;
        try reflexivity.
      rewrite lex_opp, ComparisonOperatorComp.compare_antisym,
        VCompareFacts.compare_antisym;
        reflexivity.
    Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof.
      intros x y z; destruct x as [| o1 c1], y as [| o2 c2], z as [| o3 c3];
        cbn; intros H1 H2; try congruence.
      exact (lex_lt_trans ComparisonOperatorComp.compare_eq_iff
               (ComparisonOperatorComp.compare_lt_trans _ _ _)
                 (VCompareFacts.compare_lt_trans _ _ _)
               H1 H2).
    Qed.
  End ComparatorComp.
  Module ComparatorSetComp := ListComp ComparatorComp.
  Module RangeComp := ListComp ComparatorSetComp.
  Module RangeOT := UOTFromCompare RangeComp.
End Semver.
