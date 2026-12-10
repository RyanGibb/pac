From Stdlib Require Import MSetList Lia.

(* enum is data, not an "exists a listing" fact (Stdlib's Finite): witnesses
   iterate it, so it must survive extraction. *)
Module Type FiniteUsualOrderedType.
  Include UsualOrderedType.
  Parameter enum : list t.
  Axiom enum_complete : forall x : t, List.In x enum.
End FiniteUsualOrderedType.

(* Variable Formula's values are non-empty: y0 is the fixed value its
   assignment and normal form fall back on. *)
Module Type InhabitedUsualOrderedType.
  Include UsualOrderedType.
  Parameter y0 : t.
End InhabitedUsualOrderedType.

Definition lex (c d : comparison) : comparison :=
  match c with Eq => d | _ => c end.

Lemma lex_eq_iff : forall c d, lex c d = Eq <-> c = Eq /\ d = Eq.
Proof. destruct c; simpl; intuition congruence. Qed.

Lemma lex_opp : forall c d, CompOpp (lex c d) = lex (CompOpp c) (CompOpp d).
Proof. destruct c; reflexivity. Qed.

(* Transitivity for a lexicographic pair needs the left comparator's eq law to
   transport the tie, but only needs transitivity at the three points actually
   reached, which is the shape an induction hypothesis comes in. Everything
   but the laws and the two premises is implicit so recursive uses stay one
   appeal. *)
Lemma lex_lt_trans {A B : Type} {ca : A -> A -> comparison}
    {cb : B -> B -> comparison} {a a' a'' : A} {b b' b'' : B} :
  (forall x y, ca x y = Eq <-> x = y) ->
  (ca a a' = Lt -> ca a' a'' = Lt -> ca a a'' = Lt) ->
  (cb b b' = Lt -> cb b' b'' = Lt -> cb b b'' = Lt) ->
  lex (ca a a') (cb b b') = Lt ->
  lex (ca a' a'') (cb b' b'') = Lt ->
  lex (ca a a'') (cb b b'') = Lt.
Proof.
  intros Heq Hta Htb H1 H2.
  destruct (ca a a') eqn:E1; simpl in H1; try discriminate.
  - apply Heq in E1 as ->.
    destruct (ca a' a'') eqn:E2; simpl in H2; try discriminate; simpl;
      [exact (Htb H1 H2) | reflexivity].
  - destruct (ca a' a'') eqn:E2; simpl in H2; try discriminate.
    + apply Heq in E2 as <-; rewrite E1; reflexivity.
    + rewrite (Hta eq_refl eq_refl); reflexivity.
Qed.

Module Type ComparableType.
  Parameter t : Type.
  Parameter compare : t -> t -> comparison.
  Axiom compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
  Axiom compare_antisym : forall x y, compare y x = CompOpp (compare x y).
  Axiom compare_lt_trans : forall x y z,
      compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
End ComparableType.

Module UOTFromCompare (X : ComparableType) <: UsualOrderedType.
  Definition t := X.t.
  Definition eq := @Logic.eq t.
  Definition eq_equiv := @eq_equivalence t.
  Definition lt (x y : t) : Prop := X.compare x y = Lt.

  Lemma compare_refl : forall x, X.compare x x = Eq.
  Proof. intro x; apply X.compare_eq_iff; reflexivity. Qed.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    split.
    - intros x H; unfold lt in H; rewrite compare_refl in H; discriminate.
    - intros x y z; unfold lt; apply X.compare_lt_trans.
  Qed.

  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x x' -> y y' ->; reflexivity. Qed.

  Definition compare := X.compare.

  Lemma compare_spec : forall x y, CompSpec eq lt x y (compare x y).
  Proof.
    intros x y; unfold compare, eq, lt.
    destruct (X.compare x y) eqn:E.
    - constructor; apply X.compare_eq_iff; exact E.
    - constructor; exact E.
    - constructor; rewrite X.compare_antisym, E; reflexivity.
  Qed.

  Definition eq_dec : forall x y : t, {x = y} + {x <> y}.
  Proof.
    intros x y; destruct (X.compare x y) eqn:E.
    - left; apply X.compare_eq_iff; exact E.
    - right; intro H; subst; rewrite compare_refl in E; discriminate.
    - right; intro H; subst; rewrite compare_refl in E; discriminate.
  (* Defined, not Qed: eq_dec feeds if-then-else, so it must stay reducible *)
  Defined.
End UOTFromCompare.

(* Three of OrderedTypeFacts' facts, restated with plain Logic.eq so that
   subst works on the results. *)
Module UOTCompareFacts (X : UsualOrderedType).
  Module Facts := OrderedTypeFacts X.

  Lemma compare_eq_iff : forall a b, X.compare a b = Eq <-> a = b.
  Proof. intros a b; exact (Facts.compare_eq_iff a b). Qed.

  Lemma compare_antisym : forall a b, X.compare b a = CompOpp (X.compare a b).
  Proof. intros a b; exact (Facts.compare_antisym a b). Qed.

  Lemma compare_lt_trans : forall a b c,
      X.compare a b = Lt -> X.compare b c = Lt -> X.compare a c = Lt.
  Proof.
    intros a b c A B; apply Facts.compare_lt_iff in A, B;
      apply Facts.compare_lt_iff.
    eapply StrictOrder_Transitive; eassumption.
  Qed.
End UOTCompareFacts.

(* Discharging a goal by a UOTCompareFacts instance of a functor-built
   comparator needs delta to see through the instance's statement, which only
   full elaboration does: Hint Resolve's simple apply and eassumption both
   fail. So transitivity, whose middle element resolution would anyway have to
   guess, takes both premises from the context and lets the application
   typecheck. Antisymmetry is a plain apply. *)
Ltac cmp_by t :=
  first [ match goal with
          | A : _ = Lt, B : _ = Lt |- _ => exact (t _ _ _ A B)
          end
        | apply t ].

(* solve would report only "No applicable tactic"; the constructor pair that
   went wrong is legible only from the goal itself. *)
Ltac cmp_stuck := match goal with |- ?G => fail 2 "no delegate for" G end.

(* Every synthetic name/version inductive proves the three ComparableType laws
   by the same case bash over constructor pairs: off-diagonal pairs are settled
   by constructor disjointness, diagonal pairs delegate to a UOTCompareFacts
   instance registered in db: compare_eq_iff as a rewrite rule, the other two
   as cmp_by hints. The database is an argument rather than one fixed name so
   that a file only ever searches the delegates it registered; a shared
   database would grow with every Require and make the proofs order-dependent.
   cbn rather than simpl because a rank-indexed compare stays stuck under
   simpl, while cbn still declines to unfold the delegates. *)
Tactic Notation "cmp_eq_iff" ident(db) :=
  intros x y; destruct x, y; cbn;
  first [ solve [split; intro H; congruence]
        | solve [autorewrite with db; split; intro H; congruence]
        | cmp_stuck ].

Tactic Notation "cmp_antisym" ident(db) :=
  intros x y; destruct x, y; cbn;
  first [ reflexivity | solve [auto with db] | cmp_stuck ].

Tactic Notation "cmp_lt_trans" ident(db) :=
  intros x y z; destruct x, y, z; cbn; intros H1 H2;
  first [ solve [congruence] | solve [auto with db] | cmp_stuck ].

(* A test of a value against itself: eq_dec is Defined, so the branch it
   takes is computable, but only once the reflexive case is ruled in. *)
Lemma dec_refl : forall (T : Type) (d : forall a b : T, {a = b} + {a <> b})
    (a : T) (A : Type) (x y : A),
    (if d a a then x else y) = x.
Proof.
  intros T d a A x y; destruct (d a a) as [_ | NE];
    [reflexivity | contradiction NE; reflexivity].
Qed.

(* A guard inside a pattern-matching comprehension body is only exposed
   once the element is destructed, too late for mem_filterMap_if. *)
Lemma if_some_iff : forall (A : Type) (b : bool) (x y : A),
    (if b then Some x else None) = Some y <-> b = true /\ x = y.
Proof. intros A [|] x y; cbn; intuition congruence. Qed.

(* Deciding equality inside a set-comprehension guard means an if-then-else on
   eq_dec, whose two branches then have to be re-derived at every proof that
   reads the guard back; this packages the test with its three laws. *)
Module UOTEqb (X : UsualOrderedType).
  Definition eqb (a b : X.t) : bool := if X.eq_dec a b then true else false.

  Lemma eqb_true_iff : forall a b, eqb a b = true <-> a = b.
  Proof.
    intros a b; unfold eqb; destruct (X.eq_dec a b) as [E | NE];
      split; intro H; solve [exact E | reflexivity | discriminate
                            | contradiction NE].
  Qed.

  Lemma eqb_refl : forall a, eqb a a = true.
  Proof. intro a; apply eqb_true_iff; reflexivity. Qed.

  Lemma eqb_false_iff : forall a b, eqb a b = false <-> a <> b.
  Proof.
    intros a b; unfold eqb; destruct (X.eq_dec a b) as [E | NE];
      split; intro H;
      [discriminate | contradiction (H E) | exact NE | reflexivity].
  Qed.
End UOTEqb.

Module BoolComp <: ComparableType.
  Definition t := bool.
  Definition compare (a b : bool) : comparison :=
    match a, b with
    | false, false => Eq | false, true => Lt
    | true, false => Gt | true, true => Eq
    end.
  Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
  Proof. intros [|] [|]; simpl; split; intro; congruence. Qed.
  Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
  Proof. intros [|] [|]; reflexivity. Qed.
  Lemma compare_lt_trans : forall x y z,
      compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
  Proof. intros [|] [|] [|]; simpl; congruence. Qed.
End BoolComp.
Module BoolOT := UOTFromCompare BoolComp.

(* Syntax whose shape is a list (a conjunction, a disjunction of those)
   needs an order as soon as it is carried inside a set element. Ordering
   head-first with nil least keeps each of the three laws one appeal to
   the element's own. *)
Module ListComp (A : ComparableType) <: ComparableType.
  Definition t : Type := list A.t.

  Fixpoint compare (x y : t) : comparison :=
    match x, y with
    | nil, nil => Eq
    | nil, _ :: _ => Lt
    | _ :: _, nil => Gt
    | a :: x', b :: y' => lex (A.compare a b) (compare x' y')
    end.

  Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
  Proof.
    intro x; induction x as [| a x IH]; intros y; destruct y as [| b y];
      simpl; try (split; intro H; congruence).
    rewrite lex_eq_iff, A.compare_eq_iff, IH.
    split;
      [intros [-> ->]; reflexivity | intro H; injection H as -> ->; auto].
  Qed.

  Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
  Proof.
    intro x; induction x as [| a x IH]; intros y; destruct y as [| b y];
      simpl; try reflexivity.
    rewrite lex_opp, A.compare_antisym, IH; reflexivity.
  Qed.

  Lemma compare_lt_trans : forall x y z,
      compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
  Proof.
    intro x; induction x as [| a x IH]; intros y z;
      destruct y as [| b y], z as [| c z]; simpl; intros H1 H2;
      try congruence.
    exact (lex_lt_trans A.compare_eq_iff (A.compare_lt_trans a b c)
             (IH y z) H1 H2).
  Qed.
End ListComp.

(* ListComp over an element that is already a UOT, whose laws are stated
   through compare_spec and so have to be restated for ComparableType. *)
Module ListUOT (X : UsualOrderedType) <: UsualOrderedType.
  Module XFacts := UOTCompareFacts X.
  Module XComp <: ComparableType.
    Definition t := X.t.
    Definition compare := X.compare.
    Definition compare_eq_iff := XFacts.compare_eq_iff.
    Definition compare_antisym := XFacts.compare_antisym.
    Definition compare_lt_trans := XFacts.compare_lt_trans.
  End XComp.
  Module XListComp := ListComp XComp.
  Include UOTFromCompare XListComp.
End ListUOT.

(* Stdlib's pair-ordered-type functors build setoid eq; none preserves
   UsualOrderedType. *)
Module PairUOT (A B : UsualOrderedType) <: UsualOrderedType.
  Definition t : Type := (A.t * B.t)%type.
  Definition eq := @Logic.eq t.
  Definition eq_equiv : Equivalence eq := eq_equivalence.

  Definition lt '((a1, b1) : t) '((a2, b2) : t) : Prop :=
    A.lt a1 a2 \/ (a1 = a2 /\ B.lt b1 b2).

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
    split.
    - intros [a b] [H | [_ H]]; simpl in H.
      + exact (StrictOrder_Irreflexive a H).
      + exact (StrictOrder_Irreflexive b H).
    - intros [a1 b1] [a2 b2] [a3 b3] H12 H23.
      destruct H12 as [H12 | [E12 H12]]; destruct H23 as [H23 | [E23 H23]];
        simpl in *; subst.
      + left; exact (StrictOrder_Transitive _ _ _ H12 H23).
      + left; exact H12.
      + left; exact H23.
      + right; split;
          [reflexivity | exact (StrictOrder_Transitive _ _ _ H12 H23)].
  Qed.

  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x x' -> y y' ->; reflexivity. Qed.

  Definition compare (x y : t) : comparison :=
    match A.compare (fst x) (fst y) with
    | Eq => B.compare (snd x) (snd y)
    | c => c
    end.

  Lemma compare_spec : forall x y, CompSpec eq lt x y (compare x y).
  Proof.
    intros [a1 b1] [a2 b2]; unfold compare; simpl.
    destruct (A.compare_spec a1 a2) as [E | L | G].
    - (* A.eq is Logic.eq for UsualOrderedType *)
      destruct (B.compare_spec b1 b2) as [E' | L' | G'].
      + constructor; unfold eq; congruence.
      + constructor; right; simpl; auto.
      + constructor; right; simpl; auto.
    - constructor; left; exact L.
    - constructor; left; exact G.
  Qed.

  Definition eq_dec : forall x y : t, {x = y} + {x <> y}.
  Proof.
    intros [a1 b1] [a2 b2].
    destruct (A.eq_dec a1 a2) as [Ha | Hn].
    - destruct (B.eq_dec b1 b2) as [Hb | Hn].
      + left; congruence.
      + right; intro H; apply Hn; congruence.
    - right; intro H; apply Hn; congruence.
  (* No rewriting by Ha or Hb: their proofs may be opaque, and the
     decision must still reduce. *)
  Defined.
End PairUOT.

Module TripleUOT (A B C : UsualOrderedType) <: UsualOrderedType.
  Module Tail := PairUOT B C.
  Include PairUOT A Tail.
End TripleUOT.

Module SumUOT (A B : UsualOrderedType) <: UsualOrderedType.
  Module AFacts := UOTCompareFacts A.
  Module BFacts := UOTCompareFacts B.
  Module SumComp <: ComparableType.
    Definition t : Type := (A.t + B.t)%type.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | inl a, inl a' => A.compare a a'
      | inl _, inr _ => Lt
      | inr _, inl _ => Gt
      | inr b, inr b' => B.compare b b'
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof.
      intros [a | b] [a' | b']; cbn; try (split; intro H; congruence).
      - rewrite AFacts.compare_eq_iff; split; congruence.
      - rewrite BFacts.compare_eq_iff; split; congruence.
    Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof.
      intros [a | b] [a' | b']; cbn; try reflexivity;
        [apply AFacts.compare_antisym | apply BFacts.compare_antisym].
    Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof.
      intros [a | b] [a' | b'] [a'' | b'']; cbn; intros H1 H2;
        try congruence;
        [exact (AFacts.compare_lt_trans _ _ _ H1 H2)
        | exact (BFacts.compare_lt_trans _ _ _ H1 H2)].
    Qed.
  End SumComp.
  Include UOTFromCompare SumComp.
End SumUOT.

(* A sum whose sides are named: what a lift reads as original, and what it
   carries. *)
Module TaggedUOT (A B : UsualOrderedType) <: UsualOrderedType.
  Module AFacts := UOTCompareFacts A.
  Module BFacts := UOTCompareFacts B.
  Inductive tagged : Type := Orig (a : A.t) | Carried (b : B.t).
  Module TaggedComp <: ComparableType.
    Definition t : Type := tagged.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | Orig a, Orig a' => A.compare a a'
      | Orig _, Carried _ => Lt
      | Carried _, Orig _ => Gt
      | Carried b, Carried b' => B.compare b b'
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof.
      intros [a | b] [a' | b']; cbn; try (split; intro H; congruence).
      - rewrite AFacts.compare_eq_iff; split; congruence.
      - rewrite BFacts.compare_eq_iff; split; congruence.
    Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof.
      intros [a | b] [a' | b']; cbn; try reflexivity;
        [apply AFacts.compare_antisym | apply BFacts.compare_antisym].
    Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof.
      intros [a | b] [a' | b'] [a'' | b'']; cbn; intros H1 H2;
        try congruence;
        [exact (AFacts.compare_lt_trans _ _ _ H1 H2)
        | exact (BFacts.compare_lt_trans _ _ _ H1 H2)].
    Qed.
  End TaggedComp.
  Include UOTFromCompare TaggedComp.
End TaggedUOT.

Module UnitComp <: ComparableType.
  Definition t := unit.
  Definition compare (_ _ : t) : comparison := Eq.
  Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
  Proof. intros [] []; split; reflexivity. Qed.
  Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
  Proof. reflexivity. Qed.
  Lemma compare_lt_trans : forall x y z,
      compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
  Proof. discriminate. Qed.
End UnitComp.
Module UnitOT := UOTFromCompare UnitComp.

(* MSets makes the filter/exists_/for_all specs conditional on the
   predicate respecting E.eq; with eq Leibniz that condition is vacuous, so it is
   discharged once here rather than re-proved inline at every call site. *)
Module SetSpecs (E : UsualOrderedType) (S : SetsOn E).
  Lemma compat : forall f : E.t -> bool, Proper (E.eq ==> Logic.eq) f.
  Proof. intros f x y Heq; rewrite Heq; reflexivity. Qed.

  Lemma filter_spec' : forall (f : E.t -> bool) (s : S.t) (x : E.t),
      S.In x (S.filter f s) <-> S.In x s /\ f x = true.
  Proof. intros f s x; apply S.filter_spec, compat. Qed.

  Lemma exists_spec' : forall (f : E.t -> bool) (s : S.t),
      S.exists_ f s = true <-> exists x : E.t, S.In x s /\ f x = true.
  Proof. intros f s; apply S.exists_spec, compat. Qed.

  Lemma for_all_spec' : forall (f : E.t -> bool) (s : S.t),
      S.for_all f s = true <-> forall x : E.t, S.In x s -> f x = true.
  Proof. intros f s; apply S.for_all_spec, compat. Qed.

  Lemma exists_restrict : forall (f : E.t -> bool) (s s' : S.t),
      S.Subset s' s -> (forall x, S.In x s -> f x = true -> S.In x s') ->
      S.exists_ f s' = S.exists_ f s.
  Proof.
    intros f s s' Hsub Hkeep.
    destruct (S.exists_ f s') eqn:H'; destruct (S.exists_ f s) eqn:H;
      try reflexivity; exfalso.
    - rewrite exists_spec' in H'; destruct H' as [x [Hx Hf]].
      assert (S.exists_ f s = true) as C.
      { apply exists_spec'; exists x; split; [exact (Hsub _ Hx) | exact Hf]. }
      rewrite C in H; discriminate.
    - rewrite exists_spec' in H; destruct H as [x [Hx Hf]].
      assert (S.exists_ f s' = true) as C.
      { apply exists_spec'; exists x;
          split; [exact (Hkeep _ Hx Hf) | exact Hf]. }
      rewrite C in H'; discriminate.
  Qed.
End SetSpecs.

Module GranularityFibre (N V G : UsualOrderedType)
    (P : UsualOrderedType with Definition t := (N.t * V.t)%type) (S : SetsOn P).
  Definition granFibre (g : V.t -> G.t) (R : S.t) (n : N.t) (w : G.t) : S.t :=
    S.filter (fun '(m, v) =>
        if N.eq_dec m n then if G.eq_dec (g v) w then true else false
        else false) R.

  Lemma mem_granFibre : forall g R (n m : N.t) (w : G.t) (u : V.t),
      S.In (m, u) (granFibre g R n w) <-> S.In (m, u) R /\ m = n /\ g u = w.
  Proof.
    intros g R n m w u; unfold granFibre.
    rewrite S.filter_spec by (intros x y Heq; rewrite Heq; reflexivity).
    cbn beta iota.
    destruct (N.eq_dec m n) as [-> | NE]; [destruct (G.eq_dec (g u) w) |];
      intuition congruence.
  Qed.
End GranularityFibre.

(* Building a sorted-list set by repeated add is quadratic, since every add
   walks the list. union is a linear merge of two sorted lists, so pairing
   off a list of sets and repeating until one remains is a merge sort over
   proved primitives, O(n log n) with dedup falling out of the merge, and
   never needs the representation or a Sorted proof, which keeps it usable
   through the abstract SetsOn interface. The fuel is the input's length,
   which each round halves, so the fold branch is never reached; it still
   meets the spec so that the proof need not argue about reachability. *)
Module SetBuild (B : UsualOrderedType) (SB : SetsOn B).
  Fixpoint pairUp (l : list SB.t) : list SB.t :=
    match l with
    | a :: b :: l' => SB.union a b :: pairUp l'
    | _ => l
    end.

  Fixpoint unionsFuel (fuel : nat) (l : list SB.t) : SB.t :=
    match l with
    | nil => SB.empty
    | s :: nil => s
    | _ => match fuel with
           | O => List.fold_left SB.union l SB.empty
           | S k => unionsFuel k (pairUp l)
           end
    end.

  Definition unions (l : list SB.t) : SB.t := unionsFuel (List.length l) l.

  Definition ofList (l : list B.t) : SB.t := unions (List.map SB.singleton l).

  Lemma in_pairUp : forall (n : nat) (l : list SB.t) (y : B.t),
      List.length l <= n ->
      ((exists s, List.In s (pairUp l) /\ SB.In y s) <->
       (exists s, List.In s l /\ SB.In y s)).
  Proof.
    induction n as [| n IH]; intros [| a [| b l]] y Hlen; simpl in Hlen;
      cbn [pairUp]; try reflexivity; [inversion Hlen |].
    assert (List.length l <= n) as Hl by lia.
    split.
    - intros [s [[<- | Hs] Hy]].
      + apply SB.union_spec in Hy; destruct Hy as [Hy | Hy];
          [exists a; split; [left; reflexivity | exact Hy]
          | exists b; split; [right; left; reflexivity | exact Hy]].
      + destruct (proj1 (IH l y Hl) (ex_intro _ s (conj Hs Hy)))
          as [s' [Hs' Hy']].
        exists s'; split; [right; right; exact Hs' | exact Hy'].
    - intros [s [[<- | [<- | Hs]] Hy]].
      + exists (SB.union a b); split;
          [left; reflexivity | apply SB.union_spec; left; exact Hy].
      + exists (SB.union a b); split;
          [left; reflexivity | apply SB.union_spec; right; exact Hy].
      + destruct (proj2 (IH l y Hl) (ex_intro _ s (conj Hs Hy)))
          as [s' [Hs' Hy']].
        exists s'; split; [right; exact Hs' | exact Hy'].
  Qed.

  Lemma in_fold_union : forall (l : list SB.t) (i : SB.t) (y : B.t),
      SB.In y (List.fold_left SB.union l i) <->
      SB.In y i \/ exists s, List.In s l /\ SB.In y s.
  Proof.
    induction l as [| s l IH]; intros i y; simpl.
    - split; [tauto | intros [H | [s [[] _]]]; exact H].
    - rewrite IH, SB.union_spec; split.
      + intros [[Hi | Hs] | [s' [Hs' Hy]]];
          [left; exact Hi | right; exists s; auto | right; exists s'; auto].
      + intros [Hi | [s' [[<- | Hs'] Hy]]];
          [left; left; exact Hi | left; right; exact Hy
          | right; exists s'; auto].
  Qed.

  Lemma mem_unionsFuel : forall (fuel : nat) (l : list SB.t) (y : B.t),
      SB.In y (unionsFuel fuel l) <-> exists s, List.In s l /\ SB.In y s.
  Proof.
    induction fuel as [| fuel IH]; intros [| a [| b l]] y; cbn [unionsFuel].
    - split; [intro H; destruct (SB.empty_spec H) | intros [s [[] _]]].
    - split; [intro H; exists a; split; [left; reflexivity | exact H]
             | intros [s [[<- | []] H]]; exact H].
    - rewrite in_fold_union; split;
        [intros [H | H]; [destruct (SB.empty_spec H) | exact H]
        | intro H; right; exact H].
    - split; [intro H; destruct (SB.empty_spec H) | intros [s [[] _]]].
    - split; [intro H; exists a; split; [left; reflexivity | exact H]
             | intros [s [[<- | []] H]]; exact H].
    - rewrite IH; exact (in_pairUp _ (a :: b :: l) y (le_n _)).
  Qed.

  Lemma mem_unions : forall (l : list SB.t) (y : B.t),
      SB.In y (unions l) <-> exists s, List.In s l /\ SB.In y s.
  Proof. intros l y; apply mem_unionsFuel. Qed.

  Lemma mem_ofList : forall (l : list B.t) (y : B.t),
      SB.In y (ofList l) <-> List.In y l.
  Proof.
    intros l y; unfold ofList; rewrite mem_unions; split.
    - intros [s [Hs Hy]]; apply List.in_map_iff in Hs;
        destruct Hs as [x [<- Hx]].
      apply SB.singleton_spec in Hy; assert (y = x) as -> by exact Hy; exact Hx.
    - intro Hy; exists (SB.singleton y); split;
        [apply List.in_map_iff; exists y; auto
        | apply SB.singleton_spec; reflexivity].
  Qed.
End SetBuild.

Module FSetUOT (X : UsualOrderedType).
  Module XLeibnizOT <: OrderedTypeWithLeibniz.
    Include X.
    Lemma eq_leibniz : forall x y, eq x y -> x = y.
    Proof. intros x y H; exact H. Qed.
  End XLeibnizOT.
  Module ListSet := MSetList.MakeWithLeibniz XLeibnizOT.
  Include ListSet.
  Include SetSpecs XLeibnizOT ListSet.
  Include SetBuild XLeibnizOT ListSet.

  Lemma ext : forall s s' : t, (forall x, In x s <-> In x s') -> s = s'.
  Proof. intros s s' H; apply eq_leibniz; exact H. Qed.

  Lemma is_empty_iff : forall s : t, is_empty s = true <-> s = empty.
  Proof.
    intro s; rewrite is_empty_spec; split.
    - intro H; apply ext; intro x; split; intro Hx.
      + destruct (H x Hx).
      + destruct (empty_spec Hx).
    - intros -> x Hx; exact (empty_spec Hx).
  Qed.

  Lemma empty_subset : forall s : t, Subset empty s.
  Proof. intros s x Hx; destruct (empty_spec Hx). Qed.

  Lemma choose_nonempty : forall s : t, is_empty s = false -> exists x, In x s.
  Proof.
    intros s E.
    destruct (choose s) as [x | ] eqn:C.
    - exists x; exact (choose_spec1 C).
    - apply choose_spec2 in C.
      rewrite <- is_empty_spec in C; congruence.
  Qed.

  (* Sets as elements of other sets need their own order. The set module
     itself does not match UsualOrderedType: its eq field is Equal, not
     Logic.eq, even though eq_leibniz makes them coincide. So AsUOT
     repackages the same components with eq := Logic.eq. *)
  Module AsUOT <: UsualOrderedType.
    Definition t := t.
    Definition eq := @Logic.eq t.
    Definition eq_equiv : Equivalence eq := eq_equivalence.
    Definition lt := lt.

    #[global] Instance lt_strorder : StrictOrder lt.
    Proof.
      split.
      - intros s H. exact (StrictOrder_Irreflexive s H).
      - intros s1 s2 s3 H12 H23. exact (StrictOrder_Transitive _ _ _ H12 H23).
    Qed.

    #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
    Proof. intros x x' -> y y' ->; reflexivity. Qed.

    Definition compare := compare.

    Lemma compare_spec : forall x y, CompSpec eq lt x y (compare x y).
    Proof.
      intros x y; unfold compare, eq, lt.
      destruct (compare_spec x y) as [E | L | G].
      - constructor; apply eq_leibniz; exact E.
      - constructor; exact L.
      - constructor; exact G.
    Qed.

    Definition eq_dec : forall x y : t, {x = y} + {x <> y}.
    Proof.
      intros x y.
      destruct (eq_dec x y) as [E | Hn].
      - left; apply eq_leibniz; exact E.
      - right; intro H; apply Hn; subst; reflexivity.
    Defined.
  End AsUOT.
End FSetUOT.

Module FibredRel (Tail Head : UsualOrderedType)
    (* the with-constraint exposes E's pair structure, so edges of an existing
       relation can be destructured here *)
    (E : UsualOrderedType with Definition t := (Tail.t * Head.t)%type)
    (S : SetsOn E).
  Module Specs := SetSpecs E S.

  Definition tail '((t, _) : E.t) : Tail.t := t.

  Definition tailFibre (R : S.t) (t : Tail.t) : S.t :=
    S.filter (fun e => if Tail.eq_dec (tail e) t then true else false) R.

  Lemma mem_tailFibre : forall R (t t' : Tail.t) (h : Head.t),
      S.In (t', h) (tailFibre R t) <-> S.In (t', h) R /\ t' = t.
  Proof.
    intros R t t' h; unfold tailFibre.
    rewrite Specs.filter_spec'.
    simpl.
    destruct (Tail.eq_dec t' t); intuition congruence.
  Qed.

  Lemma tailFibre_subset : forall R (t : Tail.t), S.Subset (tailFibre R t) R.
  Proof.
    intros R t [t' h] Hin; apply mem_tailFibre in Hin; destruct Hin as [Hin _];
      exact Hin.
  Qed.

  Definition head '((_, h) : E.t) : Head.t := h.

  Definition headFibre (R : S.t) (h : Head.t) : S.t :=
    S.filter (fun e => if Head.eq_dec (head e) h then true else false) R.

  Lemma mem_headFibre : forall R (t : Tail.t) (h h' : Head.t),
      S.In (t, h') (headFibre R h) <-> S.In (t, h') R /\ h' = h.
  Proof.
    intros R t h h'; unfold headFibre.
    rewrite Specs.filter_spec'.
    simpl.
    destruct (Head.eq_dec h' h); intuition congruence.
  Qed.

  Definition idFibre (R : S.t) (x : E.t) : S.t :=
    S.filter (fun e => if E.eq_dec e x then true else false) R.

  Lemma mem_idFibre : forall R (x y : E.t),
      S.In y (idFibre R x) <-> S.In y R /\ y = x.
  Proof.
    intros R x y; unfold idFibre.
    rewrite Specs.filter_spec'.
    destruct (E.eq_dec y x); intuition congruence.
  Qed.

  Lemma idFibre_subset : forall R (x : E.t), S.Subset (idFibre R x) R.
  Proof.
    intros R x y Hin; apply mem_idFibre in Hin; destruct Hin as [Hin _];
      exact Hin.
  Qed.
End FibredRel.

Module FibredLabelledRel (Tail N L : UsualOrderedType)
    (E : UsualOrderedType with Definition t := (Tail.t * (N.t * L.t))%type)
    (S : SetsOn E).
  Module Head := PairUOT N L.
  Include FibredRel Tail Head E S.

  Definition ends '((t, (m, _)) : E.t) : (Tail.t * N.t)%type := (t, m).

  Definition endsFibre (R : S.t) (t : Tail.t) (m : N.t) : S.t :=
    S.filter (fun e => let '(t', m') := ends e in
        if Tail.eq_dec t' t
        then if N.eq_dec m' m then true else false
        else false)
      R.

  Lemma mem_endsFibre : forall R (t t' : Tail.t) (m m' : N.t) (l : L.t),
      S.In (t', (m', l)) (endsFibre R t m) <->
      S.In (t', (m', l)) R /\ t' = t /\ m' = m.
  Proof.
    intros R t t' m m' l; unfold endsFibre.
    rewrite Specs.filter_spec'.
    simpl.
    destruct (Tail.eq_dec t' t); [destruct (N.eq_dec m' m) |];
      intuition congruence.
  Qed.

  Lemma endsFibre_subset : forall R (t : Tail.t) (m : N.t),
      S.Subset (endsFibre R t m) R.
  Proof.
    intros R t m [t' [m' l]] Hin; apply mem_endsFibre in Hin;
      destruct Hin as [Hin _]; exact Hin.
  Qed.

  Definition node '((_, (n, _)) : E.t) : N.t := n.

  Definition nodeFibre (R : S.t) (m : N.t) : S.t :=
    S.filter (fun e => if N.eq_dec (node e) m then true else false) R.

  Lemma mem_nodeFibre : forall R (t : Tail.t) (m m' : N.t) (l : L.t),
      S.In (t, (m', l)) (nodeFibre R m) <-> S.In (t, (m', l)) R /\ m' = m.
  Proof.
    intros R t m m' l; unfold nodeFibre.
    rewrite Specs.filter_spec'.
    simpl.
    destruct (N.eq_dec m' m); intuition congruence.
  Qed.

  Lemma nodeFibre_subset : forall R (m : N.t), S.Subset (nodeFibre R m) R.
  Proof.
    intros R m [t [m' l]] Hin; apply mem_nodeFibre in Hin;
      destruct Hin as [Hin _]; exact Hin.
  Qed.
End FibredLabelledRel.

Module Preimage (A : UsualOrderedType) (S : SetsOn A).
  Module Specs := SetSpecs A S.

  Section OfTest.
    Context {K : Type}.
    Variables (key : A.t -> K) (test : K -> bool).

    Definition preimage (s : S.t) : S.t :=
      S.filter (fun x => test (key x)) s.

    Lemma mem_preimage : forall (s : S.t) (x : A.t),
        S.In x (preimage s) <-> S.In x s /\ test (key x) = true.
    Proof. intros s x; unfold preimage; apply Specs.filter_spec'. Qed.

    Lemma preimage_subset : forall s : S.t, S.Subset (preimage s) s.
    Proof. intros s x Hx; apply mem_preimage in Hx; exact (proj1 Hx). Qed.
  End OfTest.
End Preimage.

Module PreimageOfKeys (K A : UsualOrderedType) (SK : SetsOn K) (SA : SetsOn A).
  Include Preimage A SA.

  Definition ofKeys (key : A.t -> K.t) (ks : SK.t) (s : SA.t) : SA.t :=
    preimage key (fun k => SK.mem k ks) s.

  Lemma mem_ofKeys : forall key ks (s : SA.t) (x : A.t),
      SA.In x (ofKeys key ks s) <-> SA.In x s /\ SK.In (key x) ks.
  Proof.
    intros key ks s x; unfold ofKeys.
    rewrite mem_preimage, SK.mem_spec; reflexivity.
  Qed.

  Lemma ofKeys_subset : forall key ks (s : SA.t),
      SA.Subset (ofKeys key ks s) s.
  Proof. intros key ks s; apply preimage_subset. Qed.

End PreimageOfKeys.

(* Asking the relation one key at a time is what keeps the preimage along it a
   semijoin; the key set it stands for is never built. *)
Module RelKeys (K B : UsualOrderedType) (SB : SetsOn B).
  Module Specs := SetSpecs B SB.
  Module KEqb := UOTEqb K.

  Definition hasKey (key : B.t -> K.t) (R : SB.t) (k : K.t) : bool :=
    SB.exists_ (fun e => KEqb.eqb (key e) k) R.

  Lemma hasKey_iff : forall key (R : SB.t) (k : K.t),
      hasKey key R k = true <-> exists e : B.t, SB.In e R /\ key e = k.
  Proof.
    intros key R k; unfold hasKey; rewrite Specs.exists_spec'.
    split; (intros [e [He Hk]]; exists e;
            split; [exact He | apply KEqb.eqb_true_iff; exact Hk]).
  Qed.
End RelKeys.

(* MSets provide no cross-type map; SetOps reifies the missing combinators
   (map, filterMap, unionMap, filterExists, ofList) together with their
   membership specs. The comprehensions list their images and hand the list
   to SetBuild, so each is one merge sort; [in_fold] remains the tool for
   hand-written folds that fit none of them. *)
Module SetOps (A B : UsualOrderedType) (SA : SetsOn A) (SB : SetsOn B).
  Module ASpecs := SetSpecs A SA.
  Module BSpecs := SetSpecs B SB.
  Include SetBuild B SB.

  Lemma add_in : forall (x : B.t) (s : SB.t) (y : B.t),
      SB.In y (SB.add x s) <-> y = x \/ SB.In y s.
  Proof.
    intros x s y; rewrite SB.add_spec;
      split; (intros [H | H]; [left; exact H | right; exact H]).
  Qed.

  Lemma singleton_in : forall (x y : B.t),
      SB.In y (SB.singleton x) <-> y = x.
  Proof.
    intros x y; rewrite SB.singleton_spec;
      split; intro H; exact H.
  Qed.

  Lemma empty_in : forall y : B.t, ~ SB.In y SB.empty.
  Proof. intros y H; exact (SB.empty_spec H). Qed.

  Lemma union_subset : forall a a' b b' : SB.t,
      SB.Subset a a' -> SB.Subset b b' ->
      SB.Subset (SB.union a b) (SB.union a' b').
  Proof.
    intros a a' b b' Ha Hb y Hy; apply SB.union_spec in Hy.
    apply SB.union_spec; destruct Hy as [Hy | Hy];
      [left; exact (Ha _ Hy) | right; exact (Hb _ Hy)].
  Qed.

  Lemma elements_in : forall (s : SA.t) (x : A.t),
      List.In x (SA.elements s) <-> SA.In x s.
  Proof.
    intros s x; rewrite <- SA.elements_spec1, SetoidList.InA_alt.
    split.
    - intro H; exists x; split; [reflexivity | exact H].
    - intros [y [E H]]; assert (x = y) as -> by exact E; exact H.
  Qed.

  Lemma in_fold_list :
    forall (step : A.t -> SB.t -> SB.t) (h : A.t -> SB.t),
      (forall e a y, SB.In y (step e a) <-> SB.In y (h e) \/ SB.In y a) ->
      forall (l : list A.t) (i : SB.t) (y : B.t),
        SB.In y (List.fold_left (fun a e => step e a) l i) <->
        SB.In y i \/ exists e, List.In e l /\ SB.In y (h e).
  Proof.
    intros step h Hstep l; induction l as [ | e l IH ]; intros i y; simpl.
    - split; [tauto | intros [H | [e [[] _]]]; exact H].
    - rewrite IH, Hstep; split.
      + intros [[Hh | Hi] | [e' [He' Hh']]].
        * right; exists e; auto.
        * left; exact Hi.
        * right; exists e'; auto.
      + intros [Hi | [e' [[-> | He'] Hh']]].
        * left; right; exact Hi.
        * left; left; exact Hh'.
        * right; exists e'; auto.
  Qed.

  Lemma in_fold :
    forall (step : A.t -> SB.t -> SB.t) (h : A.t -> SB.t),
      (forall e a y, SB.In y (step e a) <-> SB.In y (h e) \/ SB.In y a) ->
      forall (s : SA.t) (i : SB.t) (y : B.t),
        SB.In y (SA.fold step s i) <->
        SB.In y i \/ exists e, SA.In e s /\ SB.In y (h e).
  Proof.
    intros step h Hstep s i y.
    rewrite SA.fold_spec, (in_fold_list step h Hstep).
    split.
    - intros [Hi | [e [He Hh]]]; [left; exact Hi |].
      right; exists e; split; [apply elements_in in He; exact He | exact Hh].
    - intros [Hi | [e [He Hh]]]; [left; exact Hi |].
      right; exists e; split; [apply elements_in; exact He | exact Hh].
  Qed.

  Definition map (f : A.t -> B.t) (s : SA.t) : SB.t :=
    ofList (List.map f (SA.elements s)).

  (* The witness is annotated at A.t rather than left to unify at SA.elt:
     tactics downstream build the witness out of pieces typed at A.t, and the
     two spellings, though convertible, are not syntactically equal, so
     destruct/rewrite would miss the occurrence. *)
  Lemma mem_map : forall f s y,
      SB.In y (map f s) <-> exists x : A.t, SA.In x s /\ y = f x.
  Proof.
    intros f s y; unfold map; rewrite mem_ofList, List.in_map_iff.
    split.
    - intros [x [Hf Hx]]; exists x;
        split; [apply elements_in; exact Hx | symmetry; exact Hf].
    - intros [x [Hx Hy]]; exists x;
        split; [symmetry; exact Hy | apply elements_in; exact Hx].
  Qed.

  (* Containment transfers through each combinator pointwise, so callers do
     not have to round-trip through the mem_ characterisations and name the
     witness a second time. *)
  Lemma map_mono : forall (f g : A.t -> B.t) (s s' : SA.t),
      SA.Subset s s' -> (forall x, f x = g x) ->
      SB.Subset (map f s) (map g s').
  Proof.
    intros f g s s' Hs Hfg y Hy; apply mem_map in Hy.
    destruct Hy as [x [Hx ->]]; apply mem_map.
    exists x; split; [exact (Hs _ Hx) | exact (Hfg x)].
  Qed.

  Definition filterMap (f : A.t -> option B.t) (s : SA.t) : SB.t :=
    ofList (List.flat_map
              (fun x => match f x with Some y => y :: nil | None => nil end)
              (SA.elements s)).

  Lemma mem_filterMap : forall f s y,
      SB.In y (filterMap f s) <-> exists x : A.t, SA.In x s /\ f x = Some y.
  Proof.
    intros f s y; unfold filterMap; rewrite mem_ofList, List.in_flat_map.
    split; intros [x [Hx Hy]]; exists x.
    - apply elements_in in Hx; split; [exact Hx |].
      destruct (f x) as [z | ];
        [destruct Hy as [-> | []]; reflexivity | destruct Hy].
    - split; [apply elements_in; exact Hx | rewrite Hy; left; reflexivity].
  Qed.

  Lemma filterMap_mono : forall (f g : A.t -> option B.t) (s s' : SA.t),
      SA.Subset s s' -> (forall x y, f x = Some y -> g x = Some y) ->
      SB.Subset (filterMap f s) (filterMap g s').
  Proof.
    intros f g s s' Hs Hfg y Hy; apply mem_filterMap in Hy.
    destruct Hy as [x [Hx Hf]]; apply mem_filterMap.
    exists x; split; [exact (Hs _ Hx) | exact (Hfg _ _ Hf)].
  Qed.

  Definition unionMap (f : A.t -> SB.t) (s : SA.t) : SB.t :=
    unions (List.map f (SA.elements s)).

  Lemma mem_unionMap : forall f s y,
      SB.In y (unionMap f s) <-> exists x : A.t, SA.In x s /\ SB.In y (f x).
  Proof.
    intros f s y; unfold unionMap; rewrite mem_unions.
    split.
    - intros [t [Ht Hy]]; apply List.in_map_iff in Ht;
        destruct Ht as [x [<- Hx]].
      exists x; split; [apply elements_in; exact Hx | exact Hy].
    - intros [x [Hx Hy]]; exists (f x); split; [| exact Hy].
      apply List.in_map_iff; exists x;
        split; [reflexivity | apply elements_in; exact Hx].
  Qed.

  Lemma unionMap_mono : forall (f g : A.t -> SB.t) (s s' : SA.t),
      SA.Subset s s' -> (forall x, SB.Subset (f x) (g x)) ->
      SB.Subset (unionMap f s) (unionMap g s').
  Proof.
    intros f g s s' Hs Hfg y Hy; apply mem_unionMap in Hy.
    destruct Hy as [x [Hx Hf]]; apply mem_unionMap.
    exists x; split; [exact (Hs _ Hx) | exact (Hfg _ _ Hf)].
  Qed.

  Definition filterExists (p : A.t -> B.t -> bool) (s2 : SB.t) (s1 : SA.t)
      : SA.t :=
    SA.filter (fun x => SB.exists_ (p x) s2) s1.

  Lemma mem_filterExists : forall p s2 s1 (x : A.t),
      SA.In x (filterExists p s2 s1) <->
      SA.In x s1 /\ exists y : B.t, SB.In y s2 /\ p x y = true.
  Proof.
    intros p s2 s1 x; unfold filterExists.
    rewrite ASpecs.filter_spec', BSpecs.exists_spec'; reflexivity.
  Qed.

  Lemma filterMap_restrict : forall (f : A.t -> option B.t) (s s' : SA.t) y,
      SA.Subset s' s -> (forall x, SA.In x s -> f x = Some y -> SA.In x s') ->
      (SB.In y (filterMap f s') <-> SB.In y (filterMap f s)).
  Proof.
    intros f s s' y Hsub Hkeep; rewrite !mem_filterMap; split.
    - intros [x [Hx Hf]]; exists x; split; [exact (Hsub _ Hx) | exact Hf].
    - intros [x [Hx Hf]]; exists x; split; [exact (Hkeep _ Hx Hf) | exact Hf].
  Qed.

  Lemma mem_filterMap_if : forall (b : A.t -> bool) (f : A.t -> B.t) s y,
      SB.In y (filterMap (fun x => if b x then Some (f x) else None) s) <->
      exists x : A.t, SA.In x s /\ b x = true /\ y = f x.
  Proof.
    intros b f s y; rewrite mem_filterMap; split.
    - intros [x [Hx Hf]]; exists x; cbn beta in Hf.
      destruct (b x); [injection Hf as <-; auto | discriminate Hf].
    - intros [x [Hx [Hb ->]]]; exists x; split; [exact Hx |].
      rewrite Hb; reflexivity.
  Qed.

  Lemma mem_filterMap_dec : forall (P : A.t -> Prop)
      (d : forall x, {P x} + {~ P x}) (f : A.t -> B.t) s y,
      SB.In y (filterMap (fun x => if d x then Some (f x) else None) s) <->
      exists x : A.t, SA.In x s /\ P x /\ y = f x.
  Proof.
    intros P d f s y; rewrite mem_filterMap; split.
    - intros [x [Hx Hf]]; exists x; cbn beta in Hf.
      destruct (d x) as [Hp | _]; [injection Hf as <-; auto | discriminate Hf].
    - intros [x [Hx [Hp ->]]]; exists x; split; [exact Hx |].
      destruct (d x) as [_ | Hn]; [reflexivity | contradiction].
  Qed.

  Lemma in_if_empty : forall (b : bool) (s : SB.t) y,
      SB.In y (if b then s else SB.empty) <-> b = true /\ SB.In y s.
  Proof.
    intros [|] s y; split;
      [intro H; split; [reflexivity | exact H] | intros [_ H]; exact H
      | intro H; destruct (empty_in _ H) | intros [E _]; discriminate E].
  Qed.

  Lemma mem_unionMap_if : forall (b : A.t -> bool) (f : A.t -> SB.t) s y,
      SB.In y (unionMap (fun x => if b x then f x else SB.empty) s) <->
      exists x : A.t, SA.In x s /\ b x = true /\ SB.In y (f x).
  Proof.
    intros b f s y; rewrite mem_unionMap; split.
    - intros [x [Hx Hy]]; apply in_if_empty in Hy; exists x; tauto.
    - intros [x [Hx [Hb Hy]]]; exists x; split; [exact Hx |].
      apply in_if_empty; auto.
  Qed.

  Lemma mem_unionMap_dec : forall (P : A.t -> Prop)
      (d : forall x, {P x} + {~ P x}) (f : A.t -> SB.t) s y,
      SB.In y (unionMap (fun x => if d x then f x else SB.empty) s) <->
      exists x : A.t, SA.In x s /\ P x /\ SB.In y (f x).
  Proof.
    intros P d f s y; rewrite mem_unionMap; split.
    - intros [x [Hx Hy]]; exists x; cbn beta in Hy.
      destruct (d x) as [Hp | _]; [auto | destruct (empty_in _ Hy)].
    - intros [x [Hx [Hp Hy]]]; exists x; split; [exact Hx |].
      destruct (d x) as [_ | Hn]; [exact Hy | contradiction].
  Qed.

  Section PartialInverse.
    Variables (inv : A.t -> option B.t) (emb : B.t -> A.t).
    Hypothesis inv_emb : forall b, inv (emb b) = Some b.
    Hypothesis inv_sound : forall a b, inv a = Some b -> emb b = a.

    Lemma mem_filterMap_inv : forall (s : SA.t) (b : B.t),
        SB.In b (filterMap inv s) <-> SA.In (emb b) s.
    Proof.
      intros s b; rewrite mem_filterMap; split.
      - intros [a [Ha Hf]]; rewrite (inv_sound _ _ Hf); exact Ha.
      - intro H; exists (emb b); split; [exact H | apply inv_emb].
    Qed.

    Lemma emb_injective : forall b b', emb b = emb b' -> b = b'.
    Proof.
      intros b b' H.
      assert (Some b = Some b') as E by (rewrite <- !inv_emb, H; reflexivity).
      injection E as ->; reflexivity.
    Qed.
  End PartialInverse.

  Lemma mem_map_inj : forall (f : A.t -> B.t) (s : SA.t) (x : A.t),
      (forall x y, f x = f y -> x = y) ->
      (SB.In (f x) (map f s) <-> SA.In x s).
  Proof.
    intros f s x Hinj; rewrite mem_map; split.
    - intros [z [Hz Hf]]; rewrite (Hinj _ _ Hf); exact Hz.
    - intro H; exists x; split; [exact H | reflexivity].
  Qed.
End SetOps.

(* Takes apart what the membership specs produce: the witnesses of their
   existentials, their conjunctions, and the equations between pairs and
   options, substituting as it goes. *)
Ltac mem_destruct :=
  repeat match goal with
         | H : exists _, _ |- _ => destruct H
         | H : _ /\ _ |- _ => destruct H
         | H : Some _ = Some _ |- _ => injection H; clear H; intros
         | H : (_, _) = (_, _) |- _ => injection H; clear H; intros
         end;
  subst.
