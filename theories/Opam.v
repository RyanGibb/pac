From Stdlib Require Import MSets List Bool.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula
  ConflictClass.
From PackageCalculus Require Signatures.

Create HintDb cmp_opam.
Create Rewrite HintDb cmp_opam.

(* opam reads a string as a Boolean where it wants one (opamFilter.ml,
   value_bool) and a Boolean as a string (value_string), which the order
   on values does not give. *)
Module Type ValueBool (Y : UsualOrderedType).
  Parameter valueBool : Y.t -> option bool.
  Parameter boolString : bool -> Y.t.
End ValueBool.

(* opam expands %{x}% in a string where it evaluates it (opamFilter.ml,
   expand_string), which the order on values does not give either.  None
   is a string opam leaves undefined.  A variable's value is a Boolean or
   a string (OpamVariable.variable_contents). *)
Module Type Expand (X Y : UsualOrderedType).
  Parameter template : Type.
  Parameter expand : (X.t -> option (bool + Y.t)) -> template -> option Y.t.
End Expand.

(* opam reads a value as a version where a constraint names a variable
   (OpamPackage.Version.of_string), None where it refuses the string. *)
Module Type ValueVersion (Y V : UsualOrderedType).
  Parameter valueVersion : Y.t -> option V.t.
End ValueVersion.

Module Opam (N V X Y E : UsualOrderedType) (ValueBool : ValueBool Y)
  (Expand : Expand X Y) (ValueVersion : ValueVersion Y V).
  (* Its core shared, so that a class relation here is the conflict-class
     calculus' own and its class lookups apply as they stand. *)
  Module ConflictClass := ConflictClass N V.
  Module Source := ConflictClass.Source.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.
  Module VersionFormula := VersionFormula N V.

  (* a Boolean or a string, as opam's environment binds a variable to
     either (OpamVariable.variable_contents); its lists are not read *)
  Definition Valuation : Type := X.t -> option (bool + Y.t).

  Inductive Operand : Type :=
  | OpVar (x : X.t)
  | OpLit (y : Y.t)
  | OpTpl (t : Expand.template).

  Inductive Filter : Type :=
  | FlTrue
  | FlFalse
  | FlOp (a : Operand)
  | FlCmp (omega : CmpOp) (a1 a2 : Operand)
  | FlDef (xi' : Filter)
  | FlAnd (xi1 xi2 : Filter)
  | FlOr (xi1 xi2 : Filter)
  | FlNot (xi' : Filter).

  (* opam reduces a filter to a Boolean, a string or undefined
     (opamFilter.ml, reduce), and only a Boolean absorbs undefined in a
     connective, so a literal "true" is not a Boolean there. *)
  Inductive FValue : Type :=
  | FVBool (b : bool)
  | FVStr (y : Y.t)
  | FVUndef.

  Definition asBool (r : FValue) : option bool :=
    match r with
    | FVBool b => Some b
    | FVStr y => ValueBool.valueBool y
    | FVUndef => None
    end.

  Definition opValue (sigma : Valuation) (a : Operand) : FValue :=
    match a with
    | OpVar x =>
        match sigma x with
        | Some (inl b) => FVBool b
        | Some (inr y) => FVStr y
        | None => FVUndef
        end
    | OpLit y => FVStr y
    | OpTpl t =>
        match Expand.expand sigma t with
        | Some y => FVStr y
        | None => FVUndef
        end
    end.

  (* a value as a string, a Boolean as opam prints it (value_string) *)
  Definition opString (sigma : Valuation) (a : Operand) : option Y.t :=
    match opValue sigma a with
    | FVBool b => Some (ValueBool.boolString b)
    | FVStr y => Some y
    | FVUndef => None
    end.

  Definition andF (r1 r2 : FValue) : FValue :=
    match r1, r2 with
    | _, FVBool false | FVBool false, _ => FVBool false
    | FVUndef, _ | _, FVUndef => FVUndef
    | _, _ =>
        match asBool r1, asBool r2 with
        | Some b1, Some b2 => FVBool (andb b1 b2)
        | _, _ => FVUndef
        end
    end.

  Definition orF (r1 r2 : FValue) : FValue :=
    match r1, r2 with
    | _, FVBool true | FVBool true, _ => FVBool true
    | FVUndef, _ | _, FVUndef => FVUndef
    | _, _ =>
        match asBool r1, asBool r2 with
        | Some b1, Some b2 => FVBool (orb b1 b2)
        | _, _ => FVUndef
        end
    end.

  Definition notF (r : FValue) : FValue :=
    match asBool r with
    | Some b => FVBool (negb b)
    | None => FVUndef
    end.

  Fixpoint evalF (sigma : Valuation) (xi : Filter) : FValue :=
    match xi with
    | FlTrue => FVBool true
    | FlFalse => FVBool false
    | FlOp a => opValue sigma a
    | FlCmp omega a1 a2 =>
        match opString sigma a1, opString sigma a2 with
        | Some y, Some y' => FVBool (cmpOpEvalBy Y.compare omega y y')
        | _, _ => FVUndef
        end
    | FlDef xi' =>
        FVBool (match evalF sigma xi' with FVUndef => false | _ => true end)
    | FlAnd xi1 xi2 => andF (evalF sigma xi1) (evalF sigma xi2)
    | FlOr xi1 xi2 => orF (evalF sigma xi1) (evalF sigma xi2)
    | FlNot xi' => notF (evalF sigma xi')
    end.

  Definition defTrue (sigma : Valuation) (xi : Filter) : bool :=
    match asBool (evalF sigma xi) with Some true => true | _ => false end.

  (* A string absorbs nothing in a connective, as it is no Boolean there
     (opamFilter.ml, logop2): an operand whose value is a string. *)
  Definition isString (sigma : Valuation) (xi : Filter) : bool :=
    match xi with
    | FlOp a => match opValue sigma a with FVStr _ => true | _ => false end
    | _ => false
    end.

  (* sigma |= xi and sigma |= ~xi, a disjunct per rule, xi1 may absorb xi2
     written out.  N-DEF negates the rules for ?xi itself, so they are read
     by the filter's structure and are no inductive definition. *)
  Fixpoint satF (sigma : Valuation) (xi : Filter) : Prop :=
    match xi with
    | FlTrue => (* TOP *) True
    | FlFalse => False
    | FlOp a => (* OP *) asBool (opValue sigma a) = Some true
    | FlCmp omega a1 a2 => (* CMP *)
        exists y1 y2, opString sigma a1 = Some y1 /\
                      opString sigma a2 = Some y2 /\
                      cmpOpEvalBy Y.compare omega y1 y2 = true
    | FlDef xi' =>
        (* DEF-OP *) (exists a y, xi' = FlOp a /\ opString sigma a = Some y)
        \/ (* DEF-T *) satF sigma xi'
        \/ (* DEF-F *) satNotF sigma xi'
    | FlAnd xi1 xi2 => (* AND *) satF sigma xi1 /\ satF sigma xi2
    | FlOr xi1 xi2 =>
        (* OR-L *) satF sigma xi1 /\
          (isString sigma xi1 = false \/ satF sigma xi2 \/ satNotF sigma xi2)
        \/ (* OR-R *) satF sigma xi2 /\
          (isString sigma xi2 = false \/ satF sigma xi1 \/ satNotF sigma xi1)
    | FlNot xi' => satNotF sigma xi'
    end
  with satNotF (sigma : Valuation) (xi : Filter) : Prop :=
    match xi with
    | FlTrue => False
    | FlFalse => (* N-BOT *) True
    | FlOp a => (* N-OP *) asBool (opValue sigma a) = Some false
    | FlCmp omega a1 a2 => (* N-CMP *)
        exists y1 y2, opString sigma a1 = Some y1 /\
                      opString sigma a2 = Some y2 /\
                      cmpOpEvalBy Y.compare omega y1 y2 = false
    | FlDef xi' => (* N-DEF *)
        ~ ((exists a y, xi' = FlOp a /\ opString sigma a = Some y)
           \/ satF sigma xi' \/ satNotF sigma xi')
    | FlAnd xi1 xi2 =>
        (* N-AND-L *) satNotF sigma xi1 /\
          (isString sigma xi1 = false \/ satF sigma xi2 \/ satNotF sigma xi2)
        \/ (* N-AND-R *) satNotF sigma xi2 /\
          (isString sigma xi2 = false \/ satF sigma xi1 \/ satNotF sigma xi1)
    | FlOr xi1 xi2 => (* N-OR *) satNotF sigma xi1 /\ satNotF sigma xi2
    | FlNot xi' => (* N-NOT *) satF sigma xi'
    end.

  Lemma satNotF_def : forall sigma xi,
      satNotF sigma (FlDef xi) <-> ~ satF sigma (FlDef xi).
  Proof. intros sigma xi; cbn [satF satNotF]; tauto. Qed.

  Lemma opValue_undef : forall sigma a,
      opValue sigma a = FVUndef <-> opString sigma a = None.
  Proof.
    intros sigma a; unfold opString.
    destruct (opValue sigma a); split; intros; congruence.
  Qed.

  Local Ltac fv_cases :=
    repeat (cbn; match goal with
                 | |- context [match ?e with _ => _ end] => destruct e
                 end).

  Lemma evalF_noStr : forall sigma xi y,
      evalF sigma xi = FVStr y -> exists a, xi = FlOp a.
  Proof.
    intros sigma xi y; destruct xi; cbn [evalF]; intro H; eauto;
      exfalso; revert H; unfold andF, orF, notF; fv_cases; congruence.
  Qed.

  Lemma evalF_string : forall sigma xi,
      isString sigma xi = true <-> exists y, evalF sigma xi = FVStr y.
  Proof.
    intros sigma xi; split.
    - destruct xi as [| | a | | | | |]; cbn [isString evalF]; try discriminate.
      destruct (opValue sigma a); try discriminate; eauto.
    - intros [y H]; destruct (evalF_noStr _ _ _ H) as [a ->].
      cbn [evalF] in H; cbn [isString]; rewrite H; reflexivity.
  Qed.

  Lemma isString_evalF : forall sigma xi b,
      asBool (evalF sigma xi) = Some b ->
      (isString sigma xi = false <-> evalF sigma xi = FVBool b).
  Proof.
    intros sigma xi b H.
    destruct (isString sigma xi) eqn:Hs.
    - apply evalF_string in Hs; destruct Hs as [y E].
      rewrite E; split; intro; discriminate.
    - assert (Hn : forall y, evalF sigma xi <> FVStr y).
      { intros y E; assert (Ex : exists y, evalF sigma xi = FVStr y) by eauto.
        apply evalF_string in Ex; congruence. }
      revert H Hn; destruct (evalF sigma xi) as [b' | y |]; cbn [asBool];
        intros H Hn.
      + injection H as ->; tauto.
      + exfalso; exact (Hn y eq_refl).
      + discriminate.
  Qed.

  Lemma evalF_defined : forall sigma xi,
      (exists a y, xi = FlOp a /\ opString sigma a = Some y)
      \/ asBool (evalF sigma xi) = Some true
      \/ asBool (evalF sigma xi) = Some false
      <-> evalF sigma xi <> FVUndef.
  Proof.
    intros sigma xi; split.
    - intros [(a & y & -> & H) | [H | H]].
      + cbn [evalF]; rewrite opValue_undef; congruence.
      + intro E; rewrite E in H; discriminate.
      + intro E; rewrite E in H; discriminate.
    - intro H; revert H; destruct (evalF sigma xi) as [b | y |] eqn:E;
        intro H.
      + right; destruct b; auto.
      + left; destruct (evalF_noStr _ _ _ E) as [a ->]; exists a.
        cbn [evalF] in E; destruct (opString sigma a) as [y' |] eqn:F.
        * eauto.
        * apply opValue_undef in F; congruence.
      + contradiction.
  Qed.

  Lemma andF_true : forall r1 r2,
      asBool r1 = Some true /\ asBool r2 = Some true <->
      asBool (andF r1 r2) = Some true.
  Proof.
    intros [[] | y1 |] [[] | y2 |]; cbn;
      try destruct (ValueBool.valueBool y1) as [[] |];
      try destruct (ValueBool.valueBool y2) as [[] |];
      cbn; intuition congruence.
  Qed.

  Lemma andF_false : forall r1 r2 s1 s2,
      (forall b, asBool r1 = Some b -> (s1 = false <-> r1 = FVBool b)) ->
      (forall b, asBool r2 = Some b -> (s2 = false <-> r2 = FVBool b)) ->
      asBool r1 = Some false /\
        (s1 = false \/ asBool r2 = Some true \/ asBool r2 = Some false)
      \/ asBool r2 = Some false /\
        (s2 = false \/ asBool r1 = Some true \/ asBool r1 = Some false)
      <-> asBool (andF r1 r2) = Some false.
  Proof.
    intros [[] | y1 |] [[] | y2 |] s1 s2; cbn;
      try destruct (ValueBool.valueBool y1) as [[] |];
      try destruct (ValueBool.valueBool y2) as [[] |];
      cbn; intros H1 H2; try specialize (H1 _ eq_refl);
      try specialize (H2 _ eq_refl);
      destruct s1, s2; intuition congruence.
  Qed.

  Lemma orF_true : forall r1 r2 s1 s2,
      (forall b, asBool r1 = Some b -> (s1 = false <-> r1 = FVBool b)) ->
      (forall b, asBool r2 = Some b -> (s2 = false <-> r2 = FVBool b)) ->
      asBool r1 = Some true /\
        (s1 = false \/ asBool r2 = Some true \/ asBool r2 = Some false)
      \/ asBool r2 = Some true /\
        (s2 = false \/ asBool r1 = Some true \/ asBool r1 = Some false)
      <-> asBool (orF r1 r2) = Some true.
  Proof.
    intros [[] | y1 |] [[] | y2 |] s1 s2; cbn;
      try destruct (ValueBool.valueBool y1) as [[] |];
      try destruct (ValueBool.valueBool y2) as [[] |];
      cbn; intros H1 H2; try specialize (H1 _ eq_refl);
      try specialize (H2 _ eq_refl);
      destruct s1, s2; intuition congruence.
  Qed.

  Lemma orF_false : forall r1 r2,
      asBool r1 = Some false /\ asBool r2 = Some false <->
      asBool (orF r1 r2) = Some false.
  Proof.
    intros [[] | y1 |] [[] | y2 |]; cbn;
      try destruct (ValueBool.valueBool y1) as [[] |];
      try destruct (ValueBool.valueBool y2) as [[] |];
      cbn; intuition congruence.
  Qed.

  Lemma satF_satNotF_evalF : forall sigma xi,
      (satF sigma xi <-> asBool (evalF sigma xi) = Some true) /\
      (satNotF sigma xi <-> asBool (evalF sigma xi) = Some false).
  Proof.
    intros sigma xi.
    induction xi as [| | a | omega a1 a2 | xi [IHT IHF]
                    | xi1 [IHT1 IHF1] xi2 [IHT2 IHF2]
                    | xi1 [IHT1 IHF1] xi2 [IHT2 IHF2] | xi [IHT IHF]];
      cbn [satF satNotF evalF asBool].
    - intuition congruence.
    - intuition congruence.
    - split; reflexivity.
    - destruct (opString sigma a1) as [y1 |], (opString sigma a2) as [y2 |];
        cbn [asBool]; split; split.
      all: try (intros (z1 & z2 & H1 & H2 & H);
                injection H1 as <-; injection H2 as <-; rewrite H;
                reflexivity).
      all: try (intros (z1 & z2 & H1 & H2 & _);
                discriminate H1 || discriminate H2).
      all: try (intro H; injection H as H; exists y1, y2; auto).
      all: intro H; discriminate H.
    - rewrite IHT, IHF, evalF_defined.
      destruct (evalF sigma xi); intuition congruence.
    - rewrite IHT1, IHF1, IHT2, IHF2; split;
        [apply andF_true | apply andF_false; apply isString_evalF].
    - rewrite IHT1, IHF1, IHT2, IHF2; split;
        [apply orF_true; apply isString_evalF | apply orF_false].
    - rewrite IHT, IHF; unfold notF.
      destruct (asBool (evalF sigma xi)) as [[] |]; cbn [asBool negb];
        intuition congruence.
  Qed.

  Lemma satF_evalF : forall sigma xi,
      satF sigma xi <-> asBool (evalF sigma xi) = Some true.
  Proof. intros sigma xi; apply satF_satNotF_evalF. Qed.

  Lemma satNotF_evalF : forall sigma xi,
      satNotF sigma xi <-> asBool (evalF sigma xi) = Some false.
  Proof. intros sigma xi; apply satF_satNotF_evalF. Qed.

  Lemma defTrue_satF : forall sigma xi,
      defTrue sigma xi = true <-> satF sigma xi.
  Proof.
    intros sigma xi; unfold defTrue; rewrite satF_evalF.
    destruct (asBool (evalF sigma xi)) as [[] |]; intuition congruence.
  Qed.

  Inductive VFormula : Type :=
  | VFTop
  | VFCmp (omega : CmpOp) (c : V.t)
  | VFAnd (phi1 phi2 : VFormula)
  | VFOr (phi1 phi2 : VFormula)
  | VFNot (phi : VFormula).

  Fixpoint vfHolds (phi : VFormula) (v : V.t) : bool :=
    match phi with
    | VFTop => true
    | VFCmp omega c => VersionFormula.cmpOpEval omega v c
    | VFAnd phi1 phi2 => andb (vfHolds phi1 v) (vfHolds phi2 v)
    | VFOr phi1 phi2 => orb (vfHolds phi1 v) (vfHolds phi2 v)
    | VFNot phi' => negb (vfHolds phi' v)
    end.

  (* The first clause of the formula's CNF (OpamFormula.cnf_of_formula):
     0install takes its alternatives as written, each a virtual
     implementation (opam_0install_cudf's model.ml, group_ors). *)
  Fixpoint firstClause (phi : VFormula) : list VFormula :=
    match phi with
    | VFOr phi1 phi2 => firstClause phi1 ++ firstClause phi2
    | VFAnd phi1 _ => firstClause phi1
    | _ => phi :: nil
    end.

  Lemma firstClause_cover : forall phi v,
      vfHolds phi v = true ->
      exists phi', In phi' (firstClause phi) /\ vfHolds phi' v = true.
  Proof.
    induction phi as [| omega c | phi1 IH1 phi2 _ | phi1 IH1 phi2 IH2 | phi' _];
      intros v H; cbn [firstClause];
      try (eexists; split; [left; reflexivity | exact H]).
    - cbn [vfHolds] in H; apply andb_prop in H; destruct H as [H _].
      exact (IH1 v H).
    - cbn [vfHolds] in H; apply orb_prop in H.
      destruct H as [H | H];
        [destruct (IH1 v H) as [c [Hc Hv]] | destruct (IH2 v H) as [c [Hc Hv]]];
        exists c; split; try exact Hv; apply in_or_app; auto.
  Qed.

  Inductive Bound : Type :=
  | BVer (c : V.t)
  | BVal (a : Operand).

  Definition boundVersion (sigma : Valuation) (k : Bound) : option V.t :=
    match k with
    | BVer c => Some c
    | BVal a =>
        match opString sigma a with
        | Some y => ValueVersion.valueVersion y
        | None => None
        end
    end.

  (* An atom's brace, a tree over filters and version constraints, as
     opam parses it (opamFormat.ml, filtered_constraints), its parser
     pushing a negation to the leaves (OpamFormula.neg). *)
  Inductive Brace : Type :=
  | BrFilter (xi : Filter)
  | BrCons (omega : CmpOp) (k : Bound)
  | BrAnd (beta1 beta2 : Brace)
  | BrOr (beta1 beta2 : Brace).

  (* opam's partial evaluation of a brace under sigma
     (OpamFormula.partial_eval, opamFilter.ml filter_constraints): true,
     false, or the version formula left *)
  Inductive Partial (A : Type) : Type :=
  | PTrue
  | PFalse
  | PForm (a : A).
  Arguments PTrue {A}.
  Arguments PFalse {A}.
  Arguments PForm {A} a.

  Definition pAnd {A : Type} (mk : A -> A -> A) (r1 r2 : Partial A)
    : Partial A :=
    match r1, r2 with
    | PFalse, _ | _, PFalse => PFalse
    | PTrue, r | r, PTrue => r
    | PForm a1, PForm a2 => PForm (mk a1 a2)
    end.

  Definition pOr {A : Type} (mk : A -> A -> A) (r1 r2 : Partial A)
    : Partial A :=
    match r1, r2 with
    | PTrue, _ | _, PTrue => PTrue
    | PFalse, r | r, PFalse => r
    | PForm a1, PForm a2 => PForm (mk a1 a2)
    end.

  Fixpoint pevalWith {A : Type} (sigma : Valuation)
      (leaf : CmpOp -> option V.t -> Partial A) (mkAnd mkOr : A -> A -> A)
      (beta : Brace) : Partial A :=
    match beta with
    | BrFilter xi => if defTrue sigma xi then PTrue else PFalse
    | BrCons omega k => leaf omega (boundVersion sigma k)
    | BrAnd beta1 beta2 =>
        pAnd mkAnd (pevalWith sigma leaf mkAnd mkOr beta1)
          (pevalWith sigma leaf mkAnd mkOr beta2)
    | BrOr beta1 beta2 =>
        pOr mkOr (pevalWith sigma leaf mkAnd mkOr beta1)
          (pevalWith sigma leaf mkAnd mkOr beta2)
    end.

  (* In a dependency a constraint by an undefined variable is the filter
     false where it stands (OpamSwitchState.get_dependencies_t). *)
  Definition peval (sigma : Valuation) : Brace -> Partial VFormula :=
    pevalWith sigma
      (fun omega o =>
         match o with Some c => PForm (VFCmp omega c) | None => PFalse end)
      VFAnd VFOr.

  (* In a conflict it is opam's Empty (OpamFilter.filter_constraints), true
     in a conjunction (OpamFormula.eval) and dropped from the disjunction
     the version formula is cut into (OpamFormula.set_to_disjunction); alone
     it is the conflict at every version. *)
  Inductive CForm : Type :=
  | CEmpty
  | CCons (omega : CmpOp) (c : V.t)
  | CAnd (f1 f2 : CForm)
  | COr (f1 f2 : CForm).

  Fixpoint cfHolds (f : CForm) (u : V.t) : bool :=
    match f with
    | CEmpty => true
    | CCons omega c => VersionFormula.cmpOpEval omega u c
    | CAnd f1 f2 => andb (cfHolds f1 u) (cfHolds f2 u)
    | COr f1 f2 => orb (cfHolds f1 u) (cfHolds f2 u)
    end.

  Fixpoint cfDisj (f : CForm) (u : V.t) : bool :=
    match f with
    | CEmpty => false
    | COr f1 f2 => orb (cfDisj f1 u) (cfDisj f2 u)
    | _ => cfHolds f u
    end.

  Definition pevalC (sigma : Valuation) : Brace -> Partial CForm :=
    pevalWith sigma
      (fun omega o =>
         PForm (match o with Some c => CCons omega c | None => CEmpty end))
      CAnd COr.

  Definition atomPhi (r : Partial VFormula) : option VFormula :=
    match r with
    | PTrue => Some VFTop
    | PFalse => None
    | PForm phi => Some phi
    end.

  Definition conflictsAt (sigma : Valuation) (beta : Brace) (u : V.t) : bool :=
    match pevalC sigma beta with
    | PTrue | PForm CEmpty => true
    | PFalse => false
    | PForm f => cfDisj f u
    end.

  Inductive OFormula : Type :=
  | OFAtom (n : N.t) (beta : Brace)
  | OFAnd (d1 d2 : OFormula)
  | OFOr (d1 d2 : OFormula).

  Inductive RFormula : Type :=
  | RAtom (n : N.t) (phi : VFormula)
  | RAnd (d1 d2 : RFormula)
  | ROr (d1 d2 : RFormula).

  Definition rMerge (mk : RFormula -> RFormula -> RFormula)
      (d1 d2 : option RFormula) : option RFormula :=
    match d1, d2 with
    | None, d2 => d2
    | d1, None => d1
    | Some d1, Some d2 => Some (mk d1 d2)
    end.

  Fixpoint reduceFormula (sigma : Valuation) (d : OFormula) : option RFormula :=
    match d with
    | OFAtom n beta => option_map (RAtom n) (atomPhi (peval sigma beta))
    | OFAnd d1 d2 =>
        rMerge RAnd (reduceFormula sigma d1) (reduceFormula sigma d2)
    | OFOr d1 d2 =>
        rMerge ROr (reduceFormula sigma d1) (reduceFormula sigma d2)
    end.

  Fixpoint rSat (S : PackageSet.t) (d : RFormula) : Prop :=
    match d with
    | RAtom n phi => exists v, PackageSet.In (n, v) S /\ vfHolds phi v = true
    | RAnd d1 d2 => rSat S d1 /\ rSat S d2
    | ROr d1 d2 => rSat S d1 \/ rSat S d2
    end.

  Definition oSat (sigma : Valuation) (S : PackageSet.t)
      (d : OFormula) : Prop :=
    forall d', reduceFormula sigma d = Some d' -> rSat S d'.

  Module ConflictClassElt := ConflictClass.ConflictClassElt.
  Module ConflictClassRel := ConflictClass.ConflictClassRel.
  Module ESet := FSetUOT E.

  (* Formula-valued relations are lists: they feed only the spec and the
     translation, and sets would demand formula comparators used nowhere. *)
  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_dep : list (Package.t * OFormula)
    ; inst_cfl : list (Package.t * (N.t * Brace))
    ; inst_cls : ConflictClassRel.t
    ; inst_av : list (Package.t * Filter)
    ; inst_depexts : list (Package.t * (E.t * Filter))
    ; inst_pins : PackageSet.t
    ; inst_pind : list (Package.t * (Package.t * Y.t))
    ; inst_root : Package.t }.

  Definition availOK (sigma : Valuation) (I : Inst) (p : Package.t) : Prop :=
    forall xi, In (p, xi) (inst_av I) -> defTrue sigma xi = true.

  Record IsResolution (sigma : Valuation) (I : Inst) (S : PackageSet.t)
    : Prop := MkRes
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_available : forall p, PackageSet.In p S -> availOK sigma I p
    ; res_pins :
        forall n v, PackageSet.In (n, v) (inst_pins I) ->
        forall v', PackageSet.In (n, v') S -> v' = v
    ; res_dep_closure :
        forall p, PackageSet.In p S ->
        forall d, In (p, d) (inst_dep I) -> oSat sigma S d
    ; res_conflict_avoidance :
        forall n v, PackageSet.In (n, v) S ->
        forall m beta, In ((n, v), (m, beta)) (inst_cfl I) ->
        ~ exists u, PackageSet.In (m, u) S /\ m <> n /\
                    conflictsAt sigma beta u = true
    ; res_class_exclusion : ConflictClass.ClassExclusion (inst_cls I) S
    ; res_pin_depends :
        forall p, PackageSet.In p S -> PackageSet.In p (inst_pins I) ->
        forall m u url, In (p, ((m, u), url)) (inst_pind I) ->
        forall u', PackageSet.In (m, u') S -> u' = u
    ; res_version_unique : Source.VersionUnique S }.

  Definition depexts (sigma : Valuation) (I : Inst) (S : PackageSet.t)
    : ESet.t :=
    List.fold_right
      (fun r acc =>
         if andb (PackageSet.mem (fst r) S) (defTrue sigma (snd (snd r)))
         then ESet.add (fst (snd r)) acc
         else acc)
      ESet.empty (inst_depexts I).

  Lemma mem_depexts : forall sigma I S e,
      ESet.In e (depexts sigma I S) <->
      exists p xi, PackageSet.In p S /\ In (p, (e, xi)) (inst_depexts I) /\
                   defTrue sigma xi = true.
  Proof.
    intros sigma I S e; unfold depexts.
    induction (inst_depexts I) as [| [p [e' xi]] l IH];
      cbn [List.fold_right fst snd].
    - split.
      + intro H; apply ESet.empty_spec in H; destruct H.
      + intros [q [xi [_ [[] _]]]].
    - destruct (andb (PackageSet.mem p S) (defTrue sigma xi)) eqn:Hc.
      + rewrite ESet.add_spec, IH; split.
        * intros [-> | [q [xi' [Hq [Hin Hg]]]]].
          -- apply Bool.andb_true_iff in Hc; destruct Hc as [Hm Hg].
             exists p, xi; split;
               [apply PackageSet.mem_spec; exact Hm
               | split; [left; reflexivity | exact Hg]].
          -- exists q, xi'; split;
               [exact Hq | split; [right; exact Hin | exact Hg]].
        * intros [q [xi' [Hq [[Heq | Hin] Hg]]]].
          -- injection Heq as <- <- <-; left; reflexivity.
          -- right; exists q, xi'; repeat split; assumption.
      + rewrite IH; split.
        * intros [q [xi' [Hq [Hin Hg]]]].
          exists q, xi'; split;
            [exact Hq | split; [right; exact Hin | exact Hg]].
        * intros [q [xi' [Hq [[Heq | Hin] Hg]]]].
          -- injection Heq as <- <- <-.
             apply Bool.andb_false_iff in Hc; destruct Hc as [Hm | Hg'].
             ++ apply PackageSet.mem_spec in Hq; rewrite Hq in Hm; discriminate.
             ++ rewrite Hg in Hg'; discriminate.
          -- exists q, xi'; repeat split; assumption.
  Qed.

  Module Reduction.
    Module NFacts := UOTCompareFacts N.
    Module VFacts := UOTCompareFacts V.
    #[local] Hint Rewrite NFacts.compare_eq_iff
      VFacts.compare_eq_iff : cmp_opam.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_opam.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_opam.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_opam.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_opam.

    Module ReducedN.
      Inductive name : Type :=
      | Real (n : N.t)
      | Class (k : N.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Real n1, Real n2 => N.compare n1 n2
        | Real _, _ => Lt
        | _, Real _ => Gt
        | Class k1, Class k2 => N.compare k1 k2
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_opam. Qed.

      Lemma compare_antisym : forall x y,
          compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_opam. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_opam. Qed.
    End ReducedN.
    Module ReducedN_OT := UOTFromCompare ReducedN.

    Module ReducedV.
      Inductive version : Type :=
      | RV (v : V.t)
      | NV (n : N.t).
      Definition t := version.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | RV v1, RV v2 => V.compare v1 v2
        | RV _, _ => Lt
        | _, RV _ => Gt
        | NV n1, NV n2 => N.compare n1 n2
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_opam. Qed.

      Lemma compare_antisym : forall x y,
          compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_opam. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_opam. Qed.
    End ReducedV.
    Module ReducedV_OT := UOTFromCompare ReducedV.

    Module PackageFormula := PackageFormula ReducedN_OT ReducedV_OT.

    Definition embedPkg (p : Package.t) : PackageFormula.Package.t :=
      (ReducedN.Real (fst p), ReducedV.RV (snd p)).

    Module SOpt :=
      SetOps Package PackageFormula.Package PackageSet
      PackageFormula.PackageSet.
    Definition embedSet (S : PackageSet.t) : PackageFormula.PackageSet.t :=
      SOpt.map embedPkg S.

    Module SOvv := SetOps V ReducedV_OT VSet PackageFormula.VSet.

    Definition pinOKb (P : PackageSet.t) '((n, v) : Package.t) : bool :=
      PackageSet.for_all
        (fun '(n', w) =>
           if N.eq_dec n' n
           then if V.eq_dec w v then true else false
           else true)
        P.

    Definition availb (sigma : Valuation) (av : list (Package.t * Filter))
        (p : Package.t) : bool :=
      forallb
        (fun '(q, xi) => if Package.eq_dec q p then defTrue sigma xi else true)
        av.

    Definition effRepo (sigma : Valuation) (I : Inst) : PackageSet.t :=
      PackageSet.filter
        (fun p => andb (pinOKb (inst_pins I) p) (availb sigma (inst_av I) p))
        (inst_real I).

    Definition srcVersions (sigma : Valuation) (I : Inst) (n : N.t)
      : VSet.t :=
      Source.versions (effRepo sigma I) n.

    Definition versSetBy (Vq : N.t -> VSet.t) (n : N.t) (f : V.t -> bool)
      : PackageFormula.VSet.t :=
      SOvv.map ReducedV.RV (VSet.filter f (Vq n)).

    Definition altAtom (vs : VSet.t) (n : N.t) (f : V.t -> bool) :
        PackageFormula.Formula :=
      PackageFormula.FAtom (ReducedN.Real n)
        (SOvv.map ReducedV.RV (VSet.filter f vs)).

    Definition altOf (phi phi' : VFormula) (v : V.t) : bool :=
      andb (vfHolds phi' v) (vfHolds phi v).

    Fixpoint encAlts (vs : VSet.t) (n : N.t) (phi : VFormula)
        (acc : PackageFormula.Formula) (phis : list VFormula) :
        PackageFormula.Formula :=
      match phis with
      | nil => acc
      | phi' :: phis' =>
          encAlts vs n phi
            (PackageFormula.FDisj (altAtom vs n (altOf phi phi')) acc) phis'
      end.

    (* An atom whose first clause has alternatives is their disjunction,
       each within the whole formula and the first written last, as for
       ROr, so that the resolver prefers it as 0install does.  Where the
       first already admits every version, the atom stays whole. *)
    Definition encAtom (vs : VSet.t) (n : N.t) (phi : VFormula) :
        PackageFormula.Formula :=
      match firstClause phi with
      | phi1 :: ((_ :: _) as phis) =>
          if VSet.equal (VSet.filter (altOf phi phi1) vs)
               (VSet.filter (vfHolds phi) vs)
          then altAtom vs n (vfHolds phi)
          else encAlts vs n phi (altAtom vs n (altOf phi phi1)) phis
      | _ => altAtom vs n (vfHolds phi)
      end.

    Fixpoint encR (Vq : N.t -> VSet.t) (d : RFormula) :
        PackageFormula.Formula :=
      match d with
      | RAtom n phi => encAtom (Vq n) n phi
      | RAnd d1 d2 => PackageFormula.FConj (encR Vq d1) (encR Vq d2)
      | ROr d1 d2 => PackageFormula.FDisj (encR Vq d2) (encR Vq d1)
      end.

    Definition encodeOF (sigma : Valuation) (Vq : N.t -> VSet.t)
        (d : OFormula) : option PackageFormula.Formula :=
      option_map (encR Vq) (reduceFormula sigma d).

    Definition confVS (Vq : N.t -> VSet.t) (p : Package.t) (m : N.t)
        (f : V.t -> bool) : PackageFormula.VSet.t :=
      if N.eq_dec (fst p) m then PackageFormula.VSet.empty else
        versSetBy Vq m f.

    Module PackageFormulaSet := PackageFormula.PackageFormulaSet.
    Module NSet := Source.NSet.

    Definition ownb {A : Type} (p : Package.t) '((q, _) : Package.t * A)
        : bool :=
      if Package.eq_dec q p then true else false.

    Definition ownedBy {A : Type} (p : Package.t) (l : list (Package.t * A))
      : list A :=
      List.map snd (List.filter (ownb p) l).

    Definition somes {A : Type} (l : list (option A)) : list A :=
      List.flat_map (fun o => match o with Some a => a :: nil | None => nil end)
        l.

    Definition depForms (sigma : Valuation) (Vq : N.t -> VSet.t) (I : Inst)
        (p : Package.t) : list PackageFormula.Formula :=
      somes (List.map (encodeOF sigma Vq) (ownedBy p (inst_dep I))).

    Definition cflForm (sigma : Valuation) (Vq : N.t -> VSet.t) (p : Package.t)
        (nc : N.t * Brace) : option PackageFormula.Formula :=
      match pevalC sigma (snd nc) with
      | PFalse => None
      | _ =>
          Some (PackageFormula.FNeg
            (PackageFormula.FAtom (ReducedN.Real (fst nc))
               (confVS Vq p (fst nc) (conflictsAt sigma (snd nc)))))
      end.

    Lemma cflForm_some : forall sigma Vq p m beta psi,
        cflForm sigma Vq p (m, beta) = Some psi ->
        psi = PackageFormula.FNeg
                (PackageFormula.FAtom (ReducedN.Real m)
                   (confVS Vq p m (conflictsAt sigma beta))).
    Proof.
      intros sigma Vq p m beta psi; unfold cflForm; cbn [fst snd].
      destruct (pevalC sigma beta); intro H; try discriminate H;
        injection H as <-; reflexivity.
    Qed.

    Lemma cflForm_conflicts : forall sigma Vq p m beta u,
        conflictsAt sigma beta u = true ->
        cflForm sigma Vq p (m, beta) =
        Some (PackageFormula.FNeg
                (PackageFormula.FAtom (ReducedN.Real m)
                   (confVS Vq p m (conflictsAt sigma beta)))).
    Proof.
      intros sigma Vq p m beta u; unfold cflForm, conflictsAt at 1;
        cbn [fst snd].
      destruct (pevalC sigma beta); intro H; try discriminate H; reflexivity.
    Qed.

    Definition cflForms (sigma : Valuation) (Vq : N.t -> VSet.t) (I : Inst)
        (p : Package.t) : list PackageFormula.Formula :=
      somes (List.map (cflForm sigma Vq p) (ownedBy p (inst_cfl I))).

    Module SOcf :=
      SetOps ConflictClassElt PackageFormula.Dependee ConflictClassRel
      PackageFormulaSet.
    Definition clsForms (cls : ConflictClassRel.t) (p : Package.t) :
        PackageFormulaSet.t :=
      SOcf.filterMap
        (fun '(q, k) =>
           if Package.eq_dec q p
           then Some (PackageFormula.FAtom (ReducedN.Class k)
                        (PackageFormula.VSet.singleton (ReducedV.NV (fst p))))
           else None)
        cls.

    Module SOcp :=
      SetOps ConflictClassElt PackageFormula.Package ConflictClassRel
      PackageFormula.PackageSet.
    Definition clsPkg (qk : ConflictClassElt.t) : PackageFormula.Package.t :=
      (ReducedN.Class (snd qk), ReducedV.NV (fst (fst qk))).

    Definition clsPkgs (cls : ConflictClassRel.t) :
        PackageFormula.PackageSet.t :=
      SOcp.map clsPkg cls.

    Module SOcv :=
      SetOps ConflictClassElt ReducedV_OT ConflictClassRel PackageFormula.VSet.
    Definition clsVersions (cls : ConflictClassRel.t) (k : N.t) :
        PackageFormula.VSet.t :=
      SOcv.filterMap
        (fun '(q, k') =>
           if N.eq_dec k' k then Some (ReducedV.NV (fst q)) else None)
        cls.

    Definition pindForm (Vq : N.t -> VSet.t) (nvu : Package.t * Y.t)
      : PackageFormula.Formula :=
      PackageFormula.FNeg
        (PackageFormula.FAtom (ReducedN.Real (fst (fst nvu)))
           (SOvv.map ReducedV.RV
              (VSet.remove (snd (fst nvu)) (Vq (fst (fst nvu)))))).

    Definition pindForms (Vq : N.t -> VSet.t) (I : Inst) (p : Package.t)
      : list PackageFormula.Formula :=
      if PackageSet.mem p (inst_pins I)
      then List.map (pindForm Vq) (ownedBy p (inst_pind I))
      else nil.

    Module SOlf :=
      SetOps Package PackageFormula.Dependee PackageSet PackageFormulaSet.

    Definition dependeesBy (sigma : Valuation) (Vq : N.t -> VSet.t)
        (I : Inst) (p : PackageFormula.Package.t) : PackageFormulaSet.t :=
      match p with
      | (ReducedN.Real n, ReducedV.RV v) =>
          PackageFormulaSet.union (SOlf.ofList (depForms sigma Vq I (n, v)))
            (PackageFormulaSet.union (SOlf.ofList (cflForms sigma Vq I (n, v)))
               (PackageFormulaSet.union (clsForms (inst_cls I) (n, v))
                  (SOlf.ofList (pindForms Vq I (n, v)))))
      | _ => PackageFormulaSet.empty
      end.

    Definition dependees (sigma : Valuation) (I : Inst)
        (p : PackageFormula.Package.t)
      : PackageFormulaSet.t :=
      let R := effRepo sigma I in dependeesBy sigma (Source.versions R) I p.

    Definition versions (sigma : Valuation) (I : Inst) (n : ReducedN.t)
      : PackageFormula.VSet.t :=
      match n with
      | ReducedN.Real n => SOvv.map ReducedV.RV (srcVersions sigma I n)
      | ReducedN.Class k => clsVersions (inst_cls I) k
      end.

    Definition reduceReal (sigma : Valuation) (I : Inst) :
        PackageFormula.PackageSet.t :=
      PackageFormula.PackageSet.union (embedSet (effRepo sigma I))
        (clsPkgs (inst_cls I)).

    Module SOqd :=
      SetOps PackageFormula.Package PackageFormula.DependencyElt
      PackageFormula.PackageSet PackageFormula.DependencyRel.
    Definition reduceDeps (sigma : Valuation) (I : Inst) :
        PackageFormula.DependencyRel.t :=
      SOqd.unionMap (fun q => PackageFormula.depEdges q (dependees sigma I q))
        (reduceReal sigma I).

    Definition reduce (sigma : Valuation) (I : Inst) : PackageFormula.Inst :=
      PackageFormula.MkInst (reduceReal sigma I) (reduceDeps sigma I)
        (embedPkg (inst_root I)).

    Definition coreVersions (sigma : Valuation) (I : Inst)
        (k : PackageFormula.Reduction.ReducedN.t) :
        PackageFormula.Reduction.Reduced.VSet.t :=
      match k with
      | PackageFormula.Reduction.ReducedN.Orig n =>
          PackageFormula.Reduction.Reduced.VSet.add
            PackageFormula.Reduction.ReducedV.Bot
            (PackageFormula.Reduction.embedVS (versions sigma I n))
      | PackageFormula.Reduction.ReducedN.Disjunct chis =>
          PackageFormula.Reduction.idxSet (List.length chis)
      end.

    Definition coreDependees (sigma : Valuation) (I : Inst)
        (p : PackageFormula.Reduction.Reduced.Package.t) :
        PackageFormula.Reduction.Reduced.DependeeSet.t :=
      match p with
      | (PackageFormula.Reduction.ReducedN.Orig n,
         PackageFormula.Reduction.ReducedV.Orig v) =>
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDepsBy (versions sigma I)
               (PackageFormula.depEdges (n, v) (dependees sigma I (n, v))))
            p
      | (PackageFormula.Reduction.ReducedN.Disjunct chis,
         PackageFormula.Reduction.ReducedV.Idx i) =>
          match List.nth_error chis i with
          | Some chi =>
              PackageFormula.Reduction.Reduced.dependees
                (PackageFormula.Reduction.encode (versions sigma I) p chi) p
          | None => PackageFormula.Reduction.Reduced.DependeeSet.empty
          end
      | _ => PackageFormula.Reduction.Reduced.DependeeSet.empty
      end.

    Definition clsSel (cls : ConflictClassRel.t) (S : PackageSet.t) :
        PackageFormula.PackageSet.t :=
      SOcp.map clsPkg
        (ConflictClassRel.filter (fun qk => PackageSet.mem (fst qk) S) cls).

    Definition coreResolution (cls : ConflictClassRel.t) (S : PackageSet.t) :
        PackageFormula.PackageSet.t :=
      PackageFormula.PackageSet.union (embedSet S) (clsSel cls S).

    Module SOtp :=
      SetOps PackageFormula.Package Package
      PackageFormula.PackageSet PackageSet.
    Definition tryInvPkg (q : PackageFormula.Package.t) : option Package.t :=
      match q with
      | (ReducedN.Real n, ReducedV.RV v) => Some (n, v)
      | _ => None
      end.

    Definition opamResolution (S' : PackageFormula.PackageSet.t) :
        PackageSet.t :=
      SOtp.filterMap tryInvPkg S'.

    Lemma mem_versSetBy : forall Vq n f u,
        PackageFormula.VSet.In u (versSetBy Vq n f) <->
        exists v, u = ReducedV.RV v /\ VSet.In v (Vq n) /\ f v = true.
    Proof.
      intros Vq n f u; unfold versSetBy; rewrite SOvv.mem_map.
      split.
      - intros [v [Hv ->]]; apply VSet.filter_spec' in Hv;
          destruct Hv as [Hv Hh].
        exists v; split; [reflexivity | split; [exact Hv | exact Hh]].
      - intros [v [-> [Hm Hh]]]; exists v; split; [| reflexivity].
        apply VSet.filter_spec'; split; [exact Hm | exact Hh].
    Qed.

    Lemma mem_srcVersions : forall sigma I n v,
        VSet.In v (srcVersions sigma I n) <->
        PackageSet.In (n, v) (effRepo sigma I).
    Proof. intros; unfold srcVersions; apply Source.mem_versions. Qed.

    Lemma mem_opamResolution : forall S' n v,
        PackageSet.In (n, v) (opamResolution S') <->
        PackageFormula.PackageSet.In (ReducedN.Real n, ReducedV.RV v) S'.
    Proof.
      intros S' n v; unfold opamResolution; rewrite SOtp.mem_filterMap.
      split.
      - intros [[o u] [Hm Hf]];
          destruct o as [m | k]; destruct u as [w | m'];
          simpl in Hf; try discriminate.
        injection Hf as -> ->; exact Hm.
      - intro H; exists (ReducedN.Real n, ReducedV.RV v); split;
          [exact H | reflexivity].
    Qed.

    Lemma mem_clsPkgs : forall cls q,
        PackageFormula.PackageSet.In q (clsPkgs cls) <->
        exists n v k, ConflictClassRel.In ((n, v), k) cls /\
                      q = (ReducedN.Class k, ReducedV.NV n).
    Proof.
      intros cls q; unfold clsPkgs; rewrite SOcp.mem_map; split.
      - intros [[[n v] k] [Hm ->]]; exists n, v, k; split;
          [exact Hm | reflexivity].
      - intros [n [v [k [Hm ->]]]]; exists ((n, v), k); split;
          [exact Hm | reflexivity].
    Qed.

    Lemma mem_clsSel : forall cls S q,
        PackageFormula.PackageSet.In q (clsSel cls S) <->
        exists n v k, PackageSet.In (n, v) S /\
          ConflictClassRel.In ((n, v), k) cls /\
                      q = (ReducedN.Class k, ReducedV.NV n).
    Proof.
      intros cls S q; unfold clsSel; rewrite SOcp.mem_map; split.
      - intros [[[n v] k] [Hm ->]]; apply ConflictClassRel.filter_spec' in Hm;
          destruct Hm as [Hm Hs]; simpl in Hs.
        exists n, v, k; split;
          [apply PackageSet.mem_spec; exact Hs
          | split; [exact Hm | reflexivity]].
      - intros [n [v [k [Hs [Hm ->]]]]]; exists ((n, v), k); split;
          [| reflexivity].
        apply ConflictClassRel.filter_spec'; split;
          [exact Hm | simpl; apply PackageSet.mem_spec; exact Hs].
    Qed.

    Lemma mem_clsVersions : forall cls k w,
        PackageFormula.VSet.In w (clsVersions cls k) <->
        exists n v, ConflictClassRel.In ((n, v), k) cls /\ w = ReducedV.NV n.
    Proof.
      intros cls k w; unfold clsVersions; rewrite SOcv.mem_filterMap.
      split.
      - intros [[[n v] k'] [Hm Hf]]; cbn beta iota in Hf.
        destruct (N.eq_dec k' k) as [-> |]; [| discriminate].
        injection Hf as <-; exists n, v; split; [exact Hm | reflexivity].
      - intros [n [v [Hm ->]]]; exists ((n, v), k); split; [exact Hm |].
        cbn beta iota; rewrite dec_refl; reflexivity.
    Qed.

    Definition PinOK (P : PackageSet.t) '((n, v) : Package.t) : Prop :=
      forall m w, PackageSet.In (m, w) P -> m = n -> w = v.

    Lemma mem_effRepo : forall sigma I p,
        PackageSet.In p (effRepo sigma I) <->
        PackageSet.In p (inst_real I) /\ PinOK (inst_pins I) p /\
        availOK sigma I p.
    Proof.
      intros sigma I [n v]; unfold effRepo; rewrite PackageSet.filter_spec'.
      rewrite Bool.andb_true_iff; unfold pinOKb, availb; cbv beta iota.
      rewrite PackageSet.for_all_spec'.
      split.
      - intros [Hr [Hpin Hav]]; split; [exact Hr |]; split.
        + intros m w Hm Hn.
          specialize (Hpin _ Hm); simpl in Hpin.
          destruct (N.eq_dec m n) as [_ | NE];
            [| contradiction NE].
          destruct (V.eq_dec w v) as [E | _];
            [exact E | discriminate].
        + intros xi Hg.
          rewrite List.forallb_forall in Hav.
          specialize (Hav _ Hg); cbv beta iota in Hav; rewrite dec_refl in Hav.
          exact Hav.
      - intros [Hr [Hpin Hav]]; split; [exact Hr |]; split.
        + intros [m w] Hm; simpl.
          destruct (N.eq_dec m n) as [E | _]; [| reflexivity].
          destruct (V.eq_dec w v) as [_ | NE]; [reflexivity |].
          contradiction NE; exact (Hpin _ _ Hm E).
        + rewrite List.forallb_forall; intros [q xi] Hg; simpl.
          destruct (Package.eq_dec q (n, v)) as [-> |]; [| reflexivity].
          exact (Hav _ Hg).
    Qed.

    Lemma mem_reduceReal : forall sigma I q,
        PackageFormula.PackageSet.In q (reduceReal sigma I) <->
        (exists p, PackageSet.In p (effRepo sigma I) /\ q = embedPkg p) \/
        (exists n v k, ConflictClassRel.In ((n, v), k) (inst_cls I) /\
                       q = (ReducedN.Class k, ReducedV.NV n)).
    Proof.
      intros sigma I q; unfold reduceReal, embedSet.
      rewrite PackageFormula.PackageSet.union_spec, SOpt.mem_map, mem_clsPkgs.
      tauto.
    Qed.

    Lemma mem_coreResolution : forall cls S q,
        PackageFormula.PackageSet.In q (coreResolution cls S) <->
        (exists p, PackageSet.In p S /\ q = embedPkg p) \/
        (exists n v k, PackageSet.In (n, v) S /\
          ConflictClassRel.In ((n, v), k) cls /\
                       q = (ReducedN.Class k, ReducedV.NV n)).
    Proof.
      intros cls S q; unfold coreResolution, embedSet.
      rewrite PackageFormula.PackageSet.union_spec, SOpt.mem_map, mem_clsSel.
      tauto.
    Qed.

    Lemma mem_coreResolution_real : forall cls S n v,
        PackageFormula.PackageSet.In (ReducedN.Real n, ReducedV.RV v)
          (coreResolution cls S) <->
        PackageSet.In (n, v) S.
    Proof.
      intros cls S n v; rewrite mem_coreResolution; split.
      - intros [[p [Hp He]] | [n' [v' [k [_ [_ He]]]]]];
          try discriminate.
        destruct p as [m w]; unfold embedPkg in He; simpl in He.
        injection He as -> ->; exact Hp.
      - intro H; left; exists (n, v); split; [exact H | reflexivity].
    Qed.

    Theorem opam_retraction : forall cls S,
        opamResolution (coreResolution cls S) = S.
    Proof.
      intros cls S; apply PackageSet.ext; intros [n v].
      rewrite mem_opamResolution, mem_coreResolution_real; reflexivity.
    Qed.

    (* Each of the core's names draws its versions from one branch of
       coreResolution, so version uniqueness splits two ways rather than
       four. *)
    Lemma coreResolution_at_real : forall cls S n u,
        PackageFormula.PackageSet.In (ReducedN.Real n, u)
          (coreResolution cls S) ->
        exists v, u = ReducedV.RV v /\ PackageSet.In (n, v) S.
    Proof.
      intros cls S n u H; apply mem_coreResolution in H.
      destruct H as [[[m w] [Hp He]] | [n' [v' [k [_ [_ He]]]]]];
        unfold embedPkg in He; cbn [fst snd] in He;
        try discriminate.
      injection He as -> ->; exists w; split; [reflexivity | exact Hp].
    Qed.

    Lemma coreResolution_at_cls : forall cls S k w,
        PackageFormula.PackageSet.In (ReducedN.Class k, w)
          (coreResolution cls S) ->
        exists n v, w = ReducedV.NV n /\ PackageSet.In (n, v) S /\
                    ConflictClassRel.In ((n, v), k) cls.
    Proof.
      intros cls S k w H; apply mem_coreResolution in H.
      destruct H as [[[m u] [_ He]] | [n [v [k' [Hp [Hpk He]]]]]];
        unfold embedPkg in He; cbn [fst snd] in He;
        try discriminate.
      injection He as -> ->; exists n, v; split;
        [reflexivity | split; [exact Hp | exact Hpk]].
    Qed.

    Lemma altAtom_correct : forall Vq S',
        (forall n v,
            PackageSet.In (n, v) (opamResolution S') -> VSet.In v (Vq n)) ->
        forall n f, PackageFormula.Satisfies S' (altAtom (Vq n) n f) <->
          exists v, PackageSet.In (n, v) (opamResolution S') /\ f v = true.
    Proof.
      intros Vq S' HV n f; unfold altAtom; cbn [PackageFormula.Satisfies].
      change (SOvv.map ReducedV.RV (VSet.filter f (Vq n)))
        with (versSetBy Vq n f).
      split.
      - intros [u [Hu Hm]].
        apply mem_versSetBy in Hu; destruct Hu as [v [-> [_ Hh]]].
        exists v; split; [apply mem_opamResolution; exact Hm | exact Hh].
      - intros [v [Hv Hh]].
        assert (Hvq := HV _ _ Hv).
        apply mem_opamResolution in Hv.
        exists (ReducedV.RV v); split; [| exact Hv].
        apply mem_versSetBy; exists v; split;
          [reflexivity | split; [exact Hvq | exact Hh]].
    Qed.

    Lemma encAlts_correct : forall Vq S',
        (forall n v,
            PackageSet.In (n, v) (opamResolution S') -> VSet.In v (Vq n)) ->
        forall n phi cs acc,
          PackageFormula.Satisfies S' (encAlts (Vq n) n phi acc cs) <->
          PackageFormula.Satisfies S' acc \/
          exists c v, In c cs /\ PackageSet.In (n, v) (opamResolution S') /\
            altOf phi c v = true.
    Proof.
      intros Vq S' HV n phi cs; induction cs as [| c cs IH]; intro acc;
        cbn [encAlts].
      - split; [intro H; left; exact H |].
        intros [H | [c [v [Hc _]]]]; [exact H | destruct Hc].
      - rewrite IH; cbn [PackageFormula.Satisfies In].
        rewrite (altAtom_correct Vq S' HV).
        split.
        + intros [[[v [Hv Ha]] | Hacc] | [c' [v [Hc' [Hv Ha]]]]].
          * right; exists c, v; split; [left; reflexivity | auto].
          * left; exact Hacc.
          * right; exists c', v; split; [right; exact Hc' | auto].
        + intros [Hacc | [c' [v [[<- | Hc'] [Hv Ha]]]]].
          * left; right; exact Hacc.
          * left; left; exists v; auto.
          * right; exists c', v; auto.
    Qed.

    Lemma encAtom_correct : forall Vq S',
        (forall n v,
            PackageSet.In (n, v) (opamResolution S') -> VSet.In v (Vq n)) ->
        forall n phi,
          PackageFormula.Satisfies S' (encAtom (Vq n) n phi) <->
          exists v, PackageSet.In (n, v) (opamResolution S') /\
            vfHolds phi v = true.
    Proof.
      intros Vq S' HV n phi; unfold encAtom.
      destruct (firstClause phi) as [| c [| c2 cs]] eqn:Ef; cbv beta iota;
        try exact (altAtom_correct Vq S' HV n (vfHolds phi)).
      destruct (VSet.equal _ _);
        [exact (altAtom_correct Vq S' HV n (vfHolds phi)) |].
      rewrite (encAlts_correct Vq S' HV), (altAtom_correct Vq S' HV).
      split.
      - intros [[v [Hv Ha]] | [c' [v [_ [Hv Ha]]]]];
          exists v; split; try exact Hv;
          unfold altOf in Ha; apply andb_prop in Ha; apply Ha.
      - intros [v [Hv Hh]].
        destruct (firstClause_cover phi v Hh) as [c' [Hc' Hc'v]].
        rewrite Ef in Hc'; cbn [In] in Hc'.
        destruct Hc' as [<- | Hc'].
        + left; exists v; split;
            [exact Hv | unfold altOf; rewrite Hc'v, Hh; reflexivity].
        + right; exists c', v; split; [exact Hc' | split];
            [exact Hv | unfold altOf; rewrite Hc'v, Hh; reflexivity].
    Qed.

    Lemma encR_correct : forall Vq S',
        (forall n v,
            PackageSet.In (n, v) (opamResolution S') -> VSet.In v (Vq n)) ->
        forall d, PackageFormula.Satisfies S' (encR Vq d) <->
          rSat (opamResolution S') d.
    Proof.
      intros Vq S' HV.
      induction d as [n phi | d1 IHd1 d2 IHd2 | d1 IHd1 d2 IHd2];
        cbn [encR rSat PackageFormula.Satisfies].
      - exact (encAtom_correct Vq S' HV n phi).
      - rewrite IHd1, IHd2; reflexivity.
      - rewrite IHd1, IHd2; tauto.
    Qed.

    Lemma encodeOF_correct : forall sigma Vq S',
        (forall n v,
            PackageSet.In (n, v) (opamResolution S') -> VSet.In v (Vq n)) ->
        forall d,
          (forall psi, encodeOF sigma Vq d = Some psi ->
             PackageFormula.Satisfies S' psi) <->
          oSat sigma (opamResolution S') d.
    Proof.
      intros sigma Vq S' HV d; unfold encodeOF, oSat.
      destruct (reduceFormula sigma d) as [d' |]; cbn [option_map].
      - split.
        + intros H d'' Hd''; injection Hd'' as <-.
          apply (encR_correct Vq S' HV d'), H; reflexivity.
        + intros H psi Hpsi; injection Hpsi as <-.
          apply (encR_correct Vq S' HV d'), H; reflexivity.
      - split; intros _ x Hx; discriminate Hx.
    Qed.

    Lemma in_somes : forall (A : Type) (l : list (option A)) a,
        In a (somes l) <-> In (Some a) l.
    Proof.
      intros A l a; unfold somes; rewrite List.in_flat_map; split.
      - intros [[b |] [Hin Ha]]; [| destruct Ha].
        destruct Ha as [-> | []]; exact Hin.
      - intro H; exists (Some a); split; [exact H | left; reflexivity].
    Qed.

    Lemma ownedBy_in : forall (A : Type) (p : Package.t)
        (l : list (Package.t * A)) (a : A),
        In a (ownedBy p l) <-> In (p, a) l.
    Proof.
      intros A p l a; unfold ownedBy, ownb.
      rewrite List.in_map_iff; split.
      - intros [[q b] [Hb Hf]]; simpl in Hb; subst b.
        apply List.filter_In in Hf; destruct Hf as [Hin Ht];
          simpl in Ht.
        destruct (Package.eq_dec q p) as [-> |]; [exact Hin | discriminate].
      - intro H; exists (p, a); split; [reflexivity |].
        apply List.filter_In; split; [exact H | simpl; apply dec_refl].
    Qed.

    Lemma in_pindForms : forall Vq I p psi,
        In psi (pindForms Vq I p) <->
        PackageSet.In p (inst_pins I) /\
        exists nvu, In (p, nvu) (inst_pind I) /\ psi = pindForm Vq nvu.
    Proof.
      intros Vq I p psi; unfold pindForms.
      destruct (PackageSet.mem p (inst_pins I)) eqn:Hm.
      - apply PackageSet.mem_spec in Hm.
        rewrite List.in_map_iff; split.
        + intros [nvu [<- Hin]]; split; [exact Hm |].
          exists nvu; split; [apply ownedBy_in; exact Hin | reflexivity].
        + intros [_ [nvu [Hin ->]]]; exists nvu; split;
            [reflexivity | apply ownedBy_in; exact Hin].
      - split; [intros [] |].
        intros [Hp _]; apply PackageSet.mem_spec in Hp; rewrite Hp in Hm;
          discriminate.
    Qed.

    Lemma mem_dependees_real : forall sigma Vq I n v psi,
        PackageFormulaSet.In psi
          (dependeesBy sigma Vq I (ReducedN.Real n, ReducedV.RV v)) <->
        (exists d, In ((n, v), d) (inst_dep I) /\
                    encodeOF sigma Vq d = Some psi) \/
        (exists nc, In ((n, v), nc) (inst_cfl I) /\
                    cflForm sigma Vq (n, v) nc = Some psi) \/
        (exists k, ConflictClassRel.In ((n, v), k) (inst_cls I) /\
                   psi = PackageFormula.FAtom (ReducedN.Class k)
                         (PackageFormula.VSet.singleton (ReducedV.NV n))) \/
        (PackageSet.In (n, v) (inst_pins I) /\
         exists nvu, In ((n, v), nvu) (inst_pind I) /\
                     psi = pindForm Vq nvu).
    Proof.
      intros sigma Vq I n v psi; simpl.
      rewrite !PackageFormulaSet.union_spec, !SOlf.mem_ofList, in_pindForms.
      unfold depForms, cflForms.
      rewrite !in_somes, !List.in_map_iff.
      unfold clsForms; rewrite SOcf.mem_filterMap.
      split.
      - intros [H | [H | [H | H]]].
        + destruct H as [d [He Hf0]]; apply ownedBy_in in Hf0.
          left; exists d; auto.
        + destruct H as [nc [He Hnc]]; apply ownedBy_in in Hnc.
          right; left; exists nc; auto.
        + destruct H as [[q k] [Hq He]]; cbn beta iota in He.
          destruct (Package.eq_dec q (n, v)) as [-> |]; [| discriminate He].
          mem_destruct; right; right; left; exists k; auto.
        + right; right; right; exact H.
      - intros [H | [H | [H | H]]].
        + destruct H as [d [Hin He]].
          left; exists d; split;
            [exact He | apply ownedBy_in; exact Hin].
        + destruct H as [nc [Hin He]].
          right; left; exists nc; split;
            [exact He | apply ownedBy_in; exact Hin].
        + destruct H as [k [Hp ->]].
          right; right; left; exists ((n, v), k); split; [exact Hp |].
          cbn beta iota; rewrite dec_refl; reflexivity.
        + right; right; right; exact H.
    Qed.

    Lemma mem_reduceDeps : forall sigma I q psi,
        PackageFormula.DependencyRel.In (q, psi) (reduceDeps sigma I) <->
        PackageFormula.PackageSet.In q (reduceReal sigma I) /\
        PackageFormulaSet.In psi (dependees sigma I q).
    Proof.
      intros sigma I q psi; unfold reduceDeps; rewrite SOqd.mem_unionMap.
      split.
      - intros [q0 [Hq0 Hf]]; unfold PackageFormula.depEdges in Hf.
        apply PackageFormula.SOfd.mem_map in Hf; mem_destruct;
          split; assumption.
      - intros [Hq Hf]; exists q; split; [exact Hq |].
        unfold PackageFormula.depEdges; apply PackageFormula.SOfd.mem_map;
          exists psi; split;
          [exact Hf | reflexivity].
    Qed.

    Lemma res_sub_eff : forall sigma I S,
        IsResolution sigma I S -> PackageSet.Subset S (effRepo sigma I).
    Proof.
      intros sigma I S HR [n v] Hp; apply mem_effRepo.
      split; [exact (res_subset _ _ _ HR _ Hp) |].
      split.
      - intros m w Hm Hn; simpl in Hn; subst m.
        symmetry; exact (res_pins _ _ _ HR _ _ Hm _ Hp).
      - exact (res_available _ _ _ HR _ Hp).
    Qed.

    Theorem opam_soundness : forall sigma I S,
        PackageFormula.IsResolution (reduce sigma I) S ->
        IsResolution sigma I (opamResolution S).
    Proof.
      unfold reduce.
      intros sigma I S HR.
      assert (Hsub : forall n v,
                 PackageSet.In (n, v) (opamResolution S) ->
                 PackageSet.In (n, v) (effRepo sigma I)).
      { intros n v Hnv; apply mem_opamResolution in Hnv.
        apply (PackageFormula.res_subset _ _ HR) in Hnv.
        cbn [PackageFormula.inst_real] in Hnv.
        apply mem_reduceReal in Hnv.
        destruct Hnv as [[p [Hp He]] | [n' [v' [k [_ He]]]]];
          try discriminate.
        destruct p as [m w]; unfold embedPkg in He; simpl in He.
        injection He as -> ->; exact Hp. }
      assert (HV : forall n v,
                 PackageSet.In (n, v) (opamResolution S) ->
                 VSet.In v (srcVersions sigma I n)).
      { intros n v Hnv; apply mem_srcVersions, Hsub; exact Hnv. }
      assert (Hemb : forall n v,
                 PackageSet.In (n, v) (opamResolution S) ->
                 PackageFormula.PackageSet.In (embedPkg (n, v)) S).
      { intros n v Hnv; apply mem_opamResolution in Hnv; exact Hnv. }
      assert (Hdeps : forall n v psi,
                 PackageSet.In (n, v) (opamResolution S) ->
                 PackageFormulaSet.In psi
                   (dependees sigma I (embedPkg (n, v))) ->
                 PackageFormula.Satisfies S psi).
      { intros n v psi Hnv Hf.
        apply (PackageFormula.res_formula_closure _ _ HR _ (Hemb _ _ Hnv)).
        apply mem_reduceDeps; split; [| exact Hf].
        apply mem_reduceReal; left; exists (n, v); split;
          [exact (Hsub _ _ Hnv) | reflexivity]. }
      constructor.
      - intros [n v] Hp.
        assert (H := Hsub _ _ Hp); apply mem_effRepo in H; tauto.
      - assert (Hroot := PackageFormula.res_root_mem _ _ HR).
        cbn [PackageFormula.inst_root] in Hroot.
        revert Hroot; destruct (inst_root I) as [n v]; intro Hroot.
        apply mem_opamResolution; exact Hroot.
      - intros [n v] Hp.
        assert (H := Hsub _ _ Hp); apply mem_effRepo in H; tauto.
      - intros n v Hpin v' Hv'.
        assert (H := Hsub _ _ Hv'); apply mem_effRepo in H.
        destruct H as [_ [Hp _]]; symmetry.
        exact (Hp _ _ Hpin eq_refl).
      - intros [n v] Hp d Hf.
        apply (proj1 (encodeOF_correct sigma _ _ HV d)); intros psi He.
        apply (Hdeps _ _ _ Hp); unfold dependees.
        apply mem_dependees_real; left; exists d; auto.
      - intros n v Hp m b Hcfl [u [Hu [Hne Hh]]].
        assert (Hs : PackageFormula.Satisfies S
                       (PackageFormula.FNeg
                          (PackageFormula.FAtom (ReducedN.Real m)
                             (confVS (srcVersions sigma I) (n, v) m
                                (conflictsAt sigma b))))).
        { apply (Hdeps _ _ _ Hp); unfold dependees.
          apply mem_dependees_real; right; left.
          exists (m, b); split; [exact Hcfl |].
          exact (cflForm_conflicts _ _ _ _ _ _ Hh). }
        cbn [PackageFormula.Satisfies] in Hs; apply Hs; clear Hs.
        exists (ReducedV.RV u); split; [| apply mem_opamResolution; exact Hu].
        unfold confVS.
        destruct (N.eq_dec (fst (n, v)) m) as [E | _];
          [contradiction Hne; symmetry; exact E |].
        apply mem_versSetBy; exists u; split;
          [reflexivity
          | split; [exact (HV _ _ Hu) | exact Hh]].
      - intros k [n v] [m u] Hp Hq Hpk Hqk.
        assert (Hcl : forall m' w,
                   PackageSet.In (m', w) (opamResolution S) ->
                   ConflictClassRel.In ((m', w), k) (inst_cls I) ->
                   PackageFormula.PackageSet.In
                     (ReducedN.Class k, ReducedV.NV m')
                     S).
        { intros m' w Hm' Hm'k.
          assert (Hs : PackageFormula.Satisfies S
                         (PackageFormula.FAtom (ReducedN.Class k)
                            (PackageFormula.VSet.singleton (ReducedV.NV m')))).
          { apply (Hdeps _ _ _ Hm'); unfold dependees.
            apply mem_dependees_real; right; right; left.
            exists k; split; [exact Hm'k | reflexivity]. }
          destruct Hs as [v' [Hv' Hin]].
          apply PackageFormula.VSet.singleton_spec in Hv'; subst v'.
          exact Hin. }
        assert (E := PackageFormula.res_version_unique _ _ HR (ReducedN.Class k)
                       _ _ (Hcl _ _ Hp Hpk) (Hcl _ _ Hq Hqk)).
        injection E as ->.
        apply mem_opamResolution in Hp, Hq.
        assert (E := PackageFormula.res_version_unique _ _ HR
                       (ReducedN.Real m) _ _ Hp Hq).
        injection E as ->; reflexivity.
      - intros [n v] Hp Hpin m u url Hpind u' Hu'.
        assert (Hs : PackageFormula.Satisfies S
                       (pindForm (srcVersions sigma I) ((m, u), url))).
        { apply (Hdeps _ _ _ Hp); unfold dependees.
          apply mem_dependees_real; right; right; right.
          split; [exact Hpin | exists ((m, u), url); auto]. }
        unfold pindForm in Hs; simpl in Hs.
        destruct (V.eq_dec u' u) as [E | NE]; [exact E |].
        exfalso; apply Hs.
        exists (ReducedV.RV u'); split;
          [| apply mem_opamResolution; exact Hu'].
        apply SOvv.mem_map; exists u'; split; [| reflexivity].
        apply VSet.remove_spec; split;
          [exact (HV _ _ Hu') | exact NE].
      - intros n v v' Hv Hv'.
        apply mem_opamResolution in Hv, Hv'.
        assert (E := PackageFormula.res_version_unique _ _ HR
                       (ReducedN.Real n) _ _ Hv Hv').
        injection E as ->; reflexivity.
    Qed.

    Theorem opam_completeness : forall sigma I S,
        IsResolution sigma I S ->
        PackageFormula.IsResolution (reduce sigma I)
          (coreResolution (inst_cls I) S).
    Proof.
      unfold reduce.
      intros sigma I S HR.
      assert (Hse := res_sub_eff _ _ _ HR).
      assert (HV : forall n v,
                 PackageSet.In (n, v)
                   (opamResolution (coreResolution (inst_cls I) S)) ->
                 VSet.In v (srcVersions sigma I n)).
      { intros n v Hm; rewrite opam_retraction in Hm.
        apply mem_srcVersions; exact (Hse _ Hm). }
      constructor;
        cbn [PackageFormula.inst_real PackageFormula.inst_deps
             PackageFormula.inst_root].
      - intros q Hq; apply mem_coreResolution in Hq; apply mem_reduceReal.
        destruct Hq as [[p [Hp ->]] | [n [v [k [_ [Hpk ->]]]]]].
        + left; exists p; split; [exact (Hse _ Hp) | reflexivity].
        + right; exists n, v, k; split; [exact Hpk | reflexivity].
      - apply mem_coreResolution; left; exists (inst_root I); split;
          [exact (res_root_mem _ _ _ HR) | reflexivity].
      - intros p' Hp' psi Hpsi.
        apply mem_reduceDeps in Hpsi; destruct Hpsi as [_ Hpsi].
        apply mem_coreResolution in Hp'.
        destruct Hp' as [[[n v] [Hp0 ->]] | [n [v [k [_ [_ ->]]]]]].
        + unfold dependees in Hpsi.
          apply mem_dependees_real in Hpsi.
          destruct Hpsi
            as [[d [Hin He]] | [[nc [Hin He]]
               | [[k [Hpk ->]] | [Hpin [nvu [Hin ->]]]]]].
          * refine (proj2 (encodeOF_correct sigma _ _ HV d) _ _ He).
            rewrite opam_retraction.
            exact (res_dep_closure _ _ _ HR _ Hp0 _ Hin).
          * destruct nc as [m b]; apply cflForm_some in He; subst psi.
            cbn [PackageFormula.Satisfies]; intros [u' [Hu' Hm]].
            unfold confVS in Hu'; cbn [fst snd] in Hu', Hin.
            destruct (N.eq_dec n m) as [| Hne].
            { destruct (PackageFormula.VSet.empty_spec Hu'). }
            apply mem_versSetBy in Hu';
              destruct Hu' as [u [-> [Hra Hh]]].
            apply mem_coreResolution_real in Hm.
            exact (res_conflict_avoidance _ _ _ HR _ _ Hp0 _ _ Hin
                     (ex_intro _ u
                        (conj Hm (conj (fun E => Hne (eq_sym E)) Hh)))).
          * cbn [PackageFormula.Satisfies].
            exists (ReducedV.NV n); split;
              [apply PackageFormula.VSet.singleton_spec; reflexivity |].
            apply mem_coreResolution; right.
            exists n, v, k; split;
              [exact Hp0 | split; [exact Hpk | reflexivity]].
          * destruct nvu as [[m u] url]; unfold pindForm; simpl.
            intros [w [Hw Hm]].
            apply SOvv.mem_map in Hw; destruct Hw as [u' [Hu' ->]].
            apply VSet.remove_spec in Hu'; destruct Hu' as [_ NE].
            apply mem_coreResolution_real in Hm.
            exact (NE (res_pin_depends _ _ _ HR _ Hp0 Hpin _ _ _ Hin
                         _ Hm)).
        + unfold dependees, dependeesBy in Hpsi; cbn beta iota in Hpsi.
          destruct (PackageFormulaSet.empty_spec Hpsi).
      - intros m u u' Hv Hv'; destruct m as [n | k].
        + destruct (coreResolution_at_real _ _ _ _ Hv) as [v [-> Hp]].
          destruct (coreResolution_at_real _ _ _ _ Hv') as [w [-> Hq]].
          f_equal; exact (res_version_unique _ _ _ HR _ _ _ Hp Hq).
        + destruct (coreResolution_at_cls _ _ _ _ Hv)
            as [n [v [-> [Hp Hpk]]]].
          destruct (coreResolution_at_cls _ _ _ _ Hv')
            as [m [u [-> [Hq Hqk]]]].
          injection (res_class_exclusion _ _ _ HR _ _ _ Hp Hq Hpk Hqk)
            as -> _; reflexivity.
    Qed.

    Corollary opam_core_soundness : forall sigma I S,
        PackageFormula.Reduction.Reduced.IsResolution
          (PackageFormula.Reduction.reduce (reduce sigma I)) S ->
        IsResolution sigma I
          (opamResolution
            (PackageFormula.Reduction.packageFormulaResolution S)).
    Proof.
      unfold reduce.
      intros sigma I S H.
      exact (opam_soundness sigma I _
               (PackageFormula.Reduction.package_formula_soundness _ S H)).
    Qed.

    Corollary opam_core_completeness : forall sigma I S,
        IsResolution sigma I S ->
        PackageFormula.Reduction.Reduced.IsResolution
          (PackageFormula.Reduction.reduce (reduce sigma I))
          (PackageFormula.Reduction.coreResolution (reduce sigma I)
             (coreResolution (inst_cls I) S)).
    Proof.
      unfold reduce.
      intros sigma I S H.
      exact (PackageFormula.package_formula_completeness _ _
               (opam_completeness sigma I S H)).
    Qed.

    Corollary opam_core_retraction : forall sigma I S,
        opamResolution
          (PackageFormula.Reduction.packageFormulaResolution
             (PackageFormula.Reduction.coreResolution (reduce sigma I)
                (coreResolution (inst_cls I) S)))
        = S.
    Proof.
      unfold reduce.
      intros sigma I S;
        rewrite PackageFormula.Reduction.package_formula_retraction.
      apply opam_retraction.
    Qed.

    Module Locality.
      Fixpoint ofNames (d : OFormula) : NSet.t :=
        match d with
        | OFAtom n _ => NSet.singleton n
        | OFAnd d1 d2 => NSet.union (ofNames d1) (ofNames d2)
        | OFOr d1 d2 => NSet.union (ofNames d1) (ofNames d2)
        end.

      Definition listNames {A : Type} (names : A -> NSet.t) (l : list A)
        : NSet.t :=
        List.fold_right (fun a acc => NSet.union (names a) acc) NSet.empty l.

      Definition declaredNames (I : Inst) (p : Package.t) : NSet.t :=
        NSet.union (listNames ofNames (ownedBy p (inst_dep I)))
          (NSet.union
             (listNames (fun nc => NSet.singleton (fst nc))
                (ownedBy p (inst_cfl I)))
             (listNames (fun nvu => NSet.singleton (fst (fst nvu)))
                (ownedBy p (inst_pind I)))).

      Definition clsFibre (cls : ConflictClassRel.t) (p : Package.t) :
          ConflictClassRel.t :=
        ConflictClassRel.filter
          (fun qk => if Package.eq_dec (fst qk) p then true else false) cls.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        MkInst (Source.namePreimage (inst_real I) (declaredNames I p))
          (List.filter (ownb p) (inst_dep I))
          (List.filter (ownb p) (inst_cfl I))
          (clsFibre (inst_cls I) p)
          (List.filter (fun e => NSet.mem (fst (fst e)) (declaredNames I p))
             (inst_av I))
          (List.filter (ownb p) (inst_depexts I))
          (Source.namePreimage (inst_pins I)
             (NSet.add (fst p) (declaredNames I p)))
          (List.filter (ownb p) (inst_pind I))
          (inst_root I).

      Definition declSubInst (I : Inst) (p : Package.t) : Inst :=
        MkInst PackageSet.empty
          (List.filter (ownb p) (inst_dep I))
          (List.filter (ownb p) (inst_cfl I))
          (clsFibre (inst_cls I) p)
          nil
          (List.filter (ownb p) (inst_depexts I))
          (Source.namePreimage (inst_pins I) (NSet.singleton (fst p)))
          (List.filter (ownb p) (inst_pind I))
          (inst_root I).

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        MkInst (Source.namePreimage (inst_real I) (NSet.singleton n))
          nil nil ConflictClassRel.empty
          (List.filter (fun e => NSet.mem (fst (fst e)) (NSet.singleton n))
             (inst_av I))
          nil (Source.namePreimage (inst_pins I) (NSet.singleton n)) nil
          (inst_root I).

      Definition classSubInst (I : Inst) (k : N.t) : Inst :=
        MkInst PackageSet.empty nil nil
          (ConflictClass.Reduction.Locality.classRelAt (inst_cls I) k)
          nil nil PackageSet.empty nil (inst_root I).

      Lemma srcVersions_subInst_agree : forall sigma I I' ns ns' n,
          inst_real I' = Source.namePreimage (inst_real I) ns ->
          inst_av I' =
            List.filter (fun e => NSet.mem (fst (fst e)) ns) (inst_av I) ->
          inst_pins I' = Source.namePreimage (inst_pins I) ns' ->
          NSet.In n ns -> NSet.In n ns' ->
          srcVersions sigma I' n = srcVersions sigma I n.
      Proof.
        intros sigma I I' ns ns' n Hr Ha Hp Hn Hn'; apply VSet.ext; intro v.
        unfold srcVersions; rewrite !Source.mem_versions, !mem_effRepo.
        unfold availOK, PinOK; cbv beta iota.
        rewrite Hr, Ha, Hp, Source.mem_namePreimage.
        split.
        - intros ((HR & _) & HP & HA); split; [exact HR |]; split.
          + intros m w Hm Em; subst m; apply (HP n w); [| reflexivity].
            apply Source.mem_namePreimage; split; [exact Hm | exact Hn'].
          + intros xi Hxi; apply HA, List.filter_In; split; [exact Hxi |].
            cbn [fst]; apply NSet.mem_spec; exact Hn.
        - intros (HR & HP & HA); split; [split; [exact HR | exact Hn] |].
          split.
          + intros m w Hm Em; apply Source.mem_namePreimage in Hm.
            exact (HP m w (proj1 Hm) Em).
          + intros xi Hxi; apply List.filter_In in Hxi.
            exact (HA _ (proj1 Hxi)).
      Qed.

      Lemma mem_pinsAt : forall P ns (p : Package.t),
          NSet.In (fst p) ns ->
          PackageSet.mem p (Source.namePreimage P ns) = PackageSet.mem p P.
      Proof.
        intros P ns [n v] Hn; apply Bool.eq_iff_eq_true.
        rewrite !PackageSet.mem_spec, Source.mem_namePreimage; tauto.
      Qed.

      Lemma versSetBy_agree : forall Vq Vq' n f,
          Vq n = Vq' n -> versSetBy Vq n f = versSetBy Vq' n f.
      Proof. intros Vq Vq' n f H; unfold versSetBy; rewrite H;
        reflexivity. Qed.

      Lemma encR_agree : forall sigma Vq Vq' d,
          (forall n, NSet.In n (ofNames d) -> Vq n = Vq' n) ->
          forall d', reduceFormula sigma d = Some d' ->
          encR Vq d' = encR Vq' d'.
      Proof.
        intros sigma Vq Vq'.
        induction d as [n b | d1 IHd1 d2 IHd2 | d1 IHd1 d2 IHd2];
          intros H d' Hred; cbn [reduceFormula] in Hred.
        2,3: assert (Hd1 : forall m, NSet.In m (ofNames d1) -> Vq m = Vq' m)
               by (intros m Hm; apply H; simpl; apply NSet.union_spec; auto);
          assert (Hd2 : forall m, NSet.In m (ofNames d2) -> Vq m = Vq' m)
            by (intros m Hm; apply H; simpl; apply NSet.union_spec; auto);
          destruct (reduceFormula sigma d1) eqn:Ed1;
            destruct (reduceFormula sigma d2) eqn:Ed2;
            simpl in Hred; try discriminate; injection Hred as <-; simpl;
            [rewrite (IHd1 Hd1 _ eq_refl), (IHd2 Hd2 _ eq_refl); reflexivity
            | exact (IHd1 Hd1 _ eq_refl) | exact (IHd2 Hd2 _ eq_refl)].
        destruct (atomPhi (peval sigma b)) as [phi |];
          cbn [option_map] in Hred; [| discriminate].
        injection Hred as <-; cbn [encR].
        rewrite (H n); [reflexivity |].
        simpl; apply NSet.singleton_spec; reflexivity.
      Qed.

      Lemma encodeOF_agree : forall sigma Vq Vq' d,
          (forall n, NSet.In n (ofNames d) -> Vq n = Vq' n) ->
          encodeOF sigma Vq d = encodeOF sigma Vq' d.
      Proof.
        intros sigma Vq Vq' d H; unfold encodeOF.
        destruct (reduceFormula sigma d) as [d' |] eqn:Hred; cbn [option_map];
          [f_equal; exact (encR_agree sigma Vq Vq' d H d' Hred) | reflexivity].
      Qed.

      Lemma cflForm_agree : forall sigma Vq Vq' p n beta,
          Vq n = Vq' n ->
          cflForm sigma Vq p (n, beta) = cflForm sigma Vq' p (n, beta).
      Proof.
        intros sigma Vq Vq' p n beta H; unfold cflForm, confVS;
          cbn [fst snd].
        destruct (N.eq_dec (fst p) n); [reflexivity |].
        rewrite (versSetBy_agree Vq Vq' n _ H); reflexivity.
      Qed.

      Lemma pindForm_agree : forall Vq Vq' m u url,
          Vq m = Vq' m ->
          pindForm Vq ((m, u), url) = pindForm Vq' ((m, u), url).
      Proof.
        intros Vq Vq' m u url H; unfold pindForm; simpl in *.
        rewrite H; reflexivity.
      Qed.

      Lemma listNames_in : forall (A : Type) (names : A -> NSet.t) l n a,
          In a l -> NSet.In n (names a) -> NSet.In n (listNames names l).
      Proof.
        intros A names l n a; induction l as [| b l IH]; simpl;
          [intros [] |].
        intros [-> | Hin] Hn; apply NSet.union_spec;
          [left; exact Hn | right; exact (IH Hin Hn)].
      Qed.

      Lemma ownedBy_filter : forall (A : Type) p (l : list (Package.t * A)),
          ownedBy p (List.filter (ownb p) l) = ownedBy p l.
      Proof.
        intros A p l; unfold ownedBy; f_equal.
        induction l as [| a l IH]; simpl; [reflexivity |].
        destruct (ownb p a) eqn:E; simpl; rewrite ?E, IH; reflexivity.
      Qed.

      Theorem versions_lookupOrig : forall sigma I n,
          versions sigma I (ReducedN.Real n) =
          versions sigma (nameSubInst I n) (ReducedN.Real n).
      Proof.
        intros sigma I n; cbn [versions]; f_equal; symmetry.
        apply (srcVersions_subInst_agree sigma I (nameSubInst I n)
                 (NSet.singleton n) (NSet.singleton n)); try reflexivity;
          apply NSet.singleton_spec; reflexivity.
      Qed.

      Module SOcd :=
        SetOps ConflictClassElt Package ConflictClassRel PackageSet.
      Definition declarers (cls : ConflictClassRel.t) : PackageSet.t :=
          SOcd.map fst cls.

      Lemma clsVersions_reduceReal : forall J k v,
          (forall q k',
             ConflictClassRel.In (q, k') (ConflictClass.inst_cls J) ->
             PackageSet.In q (ConflictClass.inst_real J)) ->
          PackageFormula.VSet.In v
            (clsVersions (ConflictClass.inst_cls J) k) <->
          exists n, v = ReducedV.NV n /\
            ConflictClass.Reduction.Reduced.VSet.In
              (ConflictClass.Reduction.ReducedV.OfName n)
              (ConflictClass.Reduction.Reduced.versions
                (ConflictClass.Reduction.reduceReal J)
                 (ConflictClass.Reduction.ReducedN.Class k)).
      Proof.
        intros J k v HR.
        rewrite mem_clsVersions, ConflictClass.Reduction.Locality.versions_cls.
        split.
        - intros [n [u [Hq ->]]]; exists n; split; [reflexivity |].
          apply ConflictClass.Reduction.Locality.SOpv.mem_map;
            exists (n, u); split;
            [apply ConflictClass.Reduction.Locality.mem_inClass; split;
               [exact (HR _ _ Hq) | exact Hq]
            | reflexivity].
        - intros [n [-> Hn]];
            apply ConflictClass.Reduction.Locality.SOpv.mem_map in Hn.
          destruct Hn as [[m u] [Hq E]]; injection E as ->.
          apply ConflictClass.Reduction.Locality.mem_inClass in Hq.
          exists m, u; split; [exact (proj2 Hq) | reflexivity].
      Qed.

      Theorem versions_lookupClass : forall sigma I k,
          versions sigma I (ReducedN.Class k) =
          versions sigma (classSubInst I k) (ReducedN.Class k).
      Proof.
        intros sigma I k; symmetry; cbn [versions classSubInst inst_cls].
        assert (HD : forall q k', ConflictClassRel.In (q, k') (inst_cls I) ->
                       PackageSet.In q (declarers (inst_cls I)))
          by (intros q k' H; apply SOcd.mem_map; exists (q, k');
              split; [exact H | reflexivity]).
        apply PackageFormula.VSet.ext; intro v.
        assert (E : forall r : Package.t,
                   PackageFormula.VSet.In v
                     (clsVersions
                        (ConflictClass.Reduction.Locality.classRelAt
                           (inst_cls I) k) k) <->
                   PackageFormula.VSet.In v (clsVersions (inst_cls I) k)).
        { intro r.
          pose (J := ConflictClass.MkInst (declarers (inst_cls I))
                       Source.DependencyRel.empty (inst_cls I) r).
          pose (J' := ConflictClass.Reduction.Locality.classSubInst J k).
          pose proof (clsVersions_reduceReal J k v HD) as E1.
          rewrite (ConflictClass.Reduction.Locality.versions_lookupClass J k)
            in E1.
          assert (HD' : forall q k',
                     ConflictClassRel.In (q, k') (ConflictClass.inst_cls J') ->
                     PackageSet.In q (ConflictClass.inst_real J')).
          { intros q k' H.
            apply ConflictClass.Reduction.Locality.mem_classRelAt in H;
              destruct H as [H ->].
            apply ConflictClass.Reduction.Locality.mem_inClass; split;
              [exact (HD _ _ H) | exact H]. }
          pose proof (clsVersions_reduceReal J' k v HD') as E2.
          exact (iff_trans E2 (iff_sym E1)). }
        split; intro Hv; pose proof Hv as Hw; rewrite mem_clsVersions in Hw;
          destruct Hw as [n [u _]]; apply (E (n, u)); exact Hv.
      Qed.

      Lemma versions_class_mono : forall sigma I' I k,
          ConflictClassRel.Subset (inst_cls I') (inst_cls I) ->
          PackageFormula.VSet.Subset (versions sigma I' (ReducedN.Class k))
            (versions sigma I (ReducedN.Class k)).
      Proof.
        intros sigma I' I k HC v; cbn [versions]; rewrite !mem_clsVersions.
        intros [n [u [Hp ->]]]; exists n, u; split;
          [exact (HC _ Hp) | reflexivity].
      Qed.

      Theorem dependeesBy_lookupOrig : forall sigma I Vq n v,
          (forall m, NSet.In m (declaredNames I (n, v)) ->
             Vq m = srcVersions sigma I m) ->
          dependees sigma I (embedPkg (n, v)) =
          dependeesBy sigma Vq (declSubInst I (n, v)) (embedPkg (n, v)).
      Proof.
        intros sigma I Vq n v HVq; symmetry.
        unfold dependees, embedPkg, declaredNames in *;
          cbn [fst snd dependeesBy].
        unfold depForms, cflForms, pindForms.
        cbn [declSubInst inst_dep inst_cfl inst_cls inst_pins inst_pind].
        rewrite !ownedBy_filter.
        f_equal; [| f_equal; [| f_equal]].
        - do 2 f_equal; apply List.map_ext_in; intros d Hin.
          apply encodeOF_agree; intros m Hm; apply HVq.
          apply NSet.union_spec; left; exact (listNames_in _ _ _ _ _ Hin Hm).
        - do 2 f_equal; apply List.map_ext_in; intros [m b] Hin.
          apply cflForm_agree, HVq; rewrite !NSet.union_spec; right; left.
          apply (listNames_in _ _ _ _ _ Hin), NSet.singleton_spec; reflexivity.
        - apply PackageFormulaSet.ext; intro psi; apply SOcf.filterMap_restrict.
          + intros qk Hqk;
              apply ConflictClassRel.filter_spec' in Hqk; apply Hqk.
          + intros [q k] Hqk Hf; apply ConflictClassRel.filter_spec'.
            split; [exact Hqk |].
            cbn beta iota in Hf; cbn [fst].
            destruct (Package.eq_dec q (n, v)); [reflexivity | discriminate Hf].
        - rewrite mem_pinsAt by (apply NSet.singleton_spec; reflexivity).
          destruct (PackageSet.mem (n, v) (inst_pins I)); [| reflexivity].
          f_equal; apply List.map_ext_in; intros [[m u] url] Hin.
          apply pindForm_agree, HVq; rewrite !NSet.union_spec; right; right.
          apply (listNames_in _ _ _ _ _ Hin), NSet.singleton_spec; reflexivity.
      Qed.

      Theorem dependees_lookupOrig : forall sigma I n v,
          dependees sigma I (embedPkg (n, v)) =
          dependees sigma (pkgSubInst I (n, v)) (embedPkg (n, v)).
      Proof.
        intros sigma I n v.
        rewrite (dependeesBy_lookupOrig sigma I
                      (srcVersions sigma (pkgSubInst I (n, v))) n v).
        - unfold dependees, dependeesBy, embedPkg, depForms, cflForms,
            pindForms; cbn [fst snd].
          cbn [declSubInst pkgSubInst inst_dep inst_cfl inst_cls inst_pins
               inst_pind].
          rewrite !mem_pinsAt
            by (cbn [fst]; first [apply NSet.singleton_spec; reflexivity
                                 | apply NSet.add_spec; left; reflexivity]).
          reflexivity.
        - intros m Hm.
          apply (srcVersions_subInst_agree sigma I (pkgSubInst I (n, v))
                   (declaredNames I (n, v))
                   (NSet.add n (declaredNames I (n, v))) m);
            try reflexivity; [exact Hm |].
          apply NSet.add_spec; right; exact Hm.
      Qed.

      Lemma versions_reduceReal : forall sigma I n,
          PackageFormula.Source.versions (reduceReal sigma I) n =
            versions sigma I n.
      Proof.
        intros sigma I m; apply PackageFormula.VSet.ext; intro u.
        rewrite PackageFormula.Source.mem_versions, mem_reduceReal.
        destruct m as [n | k]; cbn [versions].
        - rewrite SOvv.mem_map; split.
          + intros [[[m w] [Hp E]] | [n' [v' [k [_ E]]]]];
              unfold embedPkg in E; cbn [fst snd] in E;
              try discriminate E.
            injection E as -> ->; exists w; split;
              [apply mem_srcVersions; exact Hp | reflexivity].
          + intros [v [Hv ->]]; left; exists (n, v); split;
              [apply mem_srcVersions; exact Hv | reflexivity].
        - rewrite mem_clsVersions; split.
          + intros [[p [_ E]] | [m' [u' [k' [Hpk E]]]]];
              unfold embedPkg in E; try discriminate E.
            injection E as -> ->; exists m', u'; split;
              [exact Hpk | reflexivity].
          + intros [m' [u' [Hpk ->]]]; right; exists m', u', k; split;
              [exact Hpk | reflexivity].
      Qed.

      Lemma reduceDeps_tailFibre : forall sigma I q,
          PackageFormula.PackageSet.In q (reduceReal sigma I) ->
          PackageFormula.Reduction.Locality.DependencyRelFibred.tailFibre
            (reduceDeps sigma I) q =
          PackageFormula.depEdges q (dependees sigma I q).
      Proof.
        intros sigma I q Hq; apply PackageFormula.DependencyRel.ext;
          intros [q' psi].
        rewrite PackageFormula.Reduction.Locality.DependencyRelFibred.mem_tailFibre, mem_reduceDeps.
        unfold PackageFormula.depEdges; rewrite PackageFormula.SOfd.mem_map.
        split.
        - intros [[_ Hf] ->]; exists psi; split; [exact Hf | reflexivity].
        - intros [psi0 [Hf0 E]]; mem_destruct.
          split; [split; [exact Hq | exact Hf0] | reflexivity].
      Qed.

      Lemma dependees_core : forall sigma I Vq o u,
          PackageFormula.PackageSet.In (o, u) (reduceReal sigma I) ->
          (forall psi m,
             PackageFormulaSet.In psi (dependees sigma I (o, u)) ->
             PackageFormula.Reduction.NSet.In m
               (PackageFormula.Reduction.Locality.ownNegNames psi) ->
             Vq m = versions sigma I m) ->
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDeps (reduce sigma I))
            (PackageFormula.Reduction.ReducedN.Orig o,
             PackageFormula.Reduction.ReducedV.Orig u) =
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDepsBy Vq
              (PackageFormula.depEdges (o, u) (dependees sigma I (o, u))))
            (PackageFormula.Reduction.ReducedN.Orig o,
             PackageFormula.Reduction.ReducedV.Orig u).
      Proof.
        unfold reduce.
        intros sigma I Vq o u Hq HVq.
        rewrite (PackageFormula.Reduction.Locality.dependees_lookupOrigBy
                   _ Vq).
        - cbn [PackageFormula.inst_deps].
          rewrite (reduceDeps_tailFibre sigma I (o, u) Hq); reflexivity.
        - intros m Hm;
            cbn [PackageFormula.inst_deps PackageFormula.inst_real] in Hm |- *.
          rewrite (reduceDeps_tailFibre sigma I (o, u) Hq) in Hm.
          apply PackageFormula.Reduction.Locality.mem_ownNegDepNames in Hm.
          destruct Hm as [p [psi [Hpf Hm]]].
          unfold PackageFormula.depEdges in Hpf;
            apply PackageFormula.SOfd.mem_map in Hpf as [psi0 [Hf0 E]].
          mem_destruct.
          rewrite versions_reduceReal; exact (HVq _ _ Hf0 Hm).
      Qed.

      Lemma ownNegNames_encR : forall Vq d m,
          ~ PackageFormula.Reduction.NSet.In m
              (PackageFormula.Reduction.Locality.ownNegNames (encR Vq d)).
      Proof.
        intros Vq d m.
        assert (Halt : forall vs n f,
                   ~ PackageFormula.Reduction.NSet.In m
                       (PackageFormula.Reduction.Locality.ownNegNames
                          (altAtom vs n f)))
          by (intros vs n f H;
              exact (PackageFormula.Reduction.NSet.empty_spec H)).
        assert (Halts : forall vs n phi phis acc,
                   ~ PackageFormula.Reduction.NSet.In m
                       (PackageFormula.Reduction.Locality.ownNegNames acc) ->
                   ~ PackageFormula.Reduction.NSet.In m
                       (PackageFormula.Reduction.Locality.ownNegNames
                          (encAlts vs n phi acc phis))).
        { intros vs n phi phis; induction phis as [| phi' phis IH];
            intros acc H; [exact H |].
          apply IH; intro H'.
          exact (PackageFormula.Reduction.NSet.empty_spec H'). }
        induction d as [n phi | d1 IH1 d2 IH2 | d1 _ d2 _]; cbn [encR].
        - unfold encAtom.
          destruct (firstClause phi) as [| phi1 [| phi2 phis]];
            try apply Halt.
          match goal with
          | |- context [VSet.equal ?a ?b] => destruct (VSet.equal a b)
          end; [apply Halt | apply Halts, Halt].
        - cbn [PackageFormula.Reduction.Locality.ownNegNames]; intro H.
          apply PackageFormula.Reduction.NSet.union_spec in H; tauto.
        - intro H; exact (PackageFormula.Reduction.NSet.empty_spec H).
      Qed.

      Lemma ownNegNames_dependees : forall sigma I n v psi m,
          PackageFormulaSet.In psi (dependees sigma I (embedPkg (n, v))) ->
          PackageFormula.Reduction.NSet.In m
            (PackageFormula.Reduction.Locality.ownNegNames psi) ->
          exists m', m = ReducedN.Real m' /\
            NSet.In m' (declaredNames I (n, v)).
      Proof.
        intros sigma I n v psi m Hpsi Hm.
        unfold dependees, embedPkg in Hpsi; cbv zeta in Hpsi;
          cbn [fst snd] in Hpsi.
        apply mem_dependees_real in Hpsi; unfold declaredNames.
        destruct Hpsi
          as [[d [_ He]] | [[[m0 beta] [Hc He]]
             | [[k [_ ->]] | [_ [[[m0 u] url] [Hp ->]]]]]].
        - unfold encodeOF in He; destruct (reduceFormula sigma d) as [d' |];
            cbn [option_map] in He; [| discriminate He].
          injection He as <-; destruct (ownNegNames_encR _ _ _ Hm).
        - apply cflForm_some in He; subst psi.
          cbn [PackageFormula.Reduction.Locality.ownNegNames
               PackageFormula.Reduction.Locality.ownNegNamesNeg] in Hm.
          apply PackageFormula.Reduction.NSet.singleton_spec in Hm; subst m.
          exists m0; split; [reflexivity |].
          rewrite !NSet.union_spec; right; left.
          apply (listNames_in _ _ _ _ (m0, beta));
            [apply ownedBy_in; exact Hc
            | apply NSet.singleton_spec; reflexivity].
        - destruct (PackageFormula.Reduction.NSet.empty_spec Hm).
        - unfold pindForm in Hm; cbn [fst snd] in Hm.
          cbn [PackageFormula.Reduction.Locality.ownNegNames
               PackageFormula.Reduction.Locality.ownNegNamesNeg] in Hm.
          apply PackageFormula.Reduction.NSet.singleton_spec in Hm; subst m.
          exists m0; split; [reflexivity |].
          rewrite !NSet.union_spec; right; right.
          apply (listNames_in _ _ _ _ ((m0, u), url));
            [apply ownedBy_in; exact Hp
            | apply NSet.singleton_spec; reflexivity].
      Qed.

      Lemma srcVersions_agreeAt : forall sigma I I' n,
          (forall v, PackageSet.In (n, v) (inst_real I') <->
                     PackageSet.In (n, v) (inst_real I)) ->
          (forall v xi, In ((n, v), xi) (inst_av I') <->
                        In ((n, v), xi) (inst_av I)) ->
          (forall w, PackageSet.In (n, w) (inst_pins I') <->
                     PackageSet.In (n, w) (inst_pins I)) ->
          srcVersions sigma I' n = srcVersions sigma I n.
      Proof.
        intros sigma I I' n HR HA HP; apply VSet.ext; intro v.
        rewrite !mem_srcVersions, !mem_effRepo, HR.
        unfold availOK, PinOK; cbv beta iota.
        split; intros (Hr & Hp & Ha); (split; [exact Hr |]); split.
        - intros m w Hm E; subst m; apply (Hp n w); [apply HP; exact Hm |].
          reflexivity.
        - intros xi Hxi; apply Ha, HA; exact Hxi.
        - intros m w Hm E; subst m; apply (Hp n w); [apply HP; exact Hm |].
          reflexivity.
        - intros xi Hxi; apply Ha, HA; exact Hxi.
      Qed.

      Theorem coreVersions_reduceReal : forall sigma I k w,
          PackageFormula.Reduction.Reduced.PackageSet.In (k, w)
            (PackageFormula.Reduction.reduceReal (reduce sigma I)) ->
          PackageFormula.Reduction.Reduced.versions
            (PackageFormula.Reduction.reduceReal (reduce sigma I)) k =
          coreVersions sigma I k.
      Proof.
        intros sigma I [n | chis] w Hw; cbn [coreVersions].
        - rewrite (PackageFormula.Reduction.Locality.versions_reduceReal_orig
                     _ n w eq_refl Hw).
          unfold reduce; cbn [PackageFormula.inst_real].
          rewrite versions_reduceReal; reflexivity.
        - exact (PackageFormula.Reduction.Locality.versions_reduceReal_disjunct
                   _ chis w Hw).
      Qed.

      Theorem coreDependees_reduceDeps : forall sigma I p,
          PackageFormula.Reduction.Reduced.PackageSet.In p
            (PackageFormula.Reduction.reduceReal (reduce sigma I)) ->
          coreDependees sigma I p =
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDeps (reduce sigma I)) p.
      Proof.
        intros sigma I p Hp.
        apply PackageFormula.Reduction.mem_reduceReal in Hp.
        destruct Hp as [[[o u] [Hq ->]] | [[q [psi [HD Hw]]] | [n [_ [_ ->]]]]].
        - cbn [PackageFormula.Reduction.embedPkg coreDependees]; symmetry.
          apply (dependees_core sigma I (versions sigma I) o u);
            [exact Hq | intros; reflexivity].
        - destruct p as [k i].
          pose proof (proj1
            (PackageFormula.Reduction.Locality.arisingPkgs_synthetic_aux psi)
            _ _ _ Hw) as Hg.
          destruct k as [x | chis]; cbn
            [PackageFormula.Reduction.Locality.syntheticPkgs] in Hg;
            [destruct (PackageFormula.Reduction.Reduced.PackageSet.empty_spec
                         Hg) |].
          apply PackageFormula.Reduction.mem_idxPkgs in Hg.
          destruct Hg as [j [_ E]].
          assert (i = PackageFormula.Reduction.ReducedV.Idx j)
            as -> by congruence.
          unfold PackageFormula.Reduction.reduceDeps.
          rewrite (PackageFormula.Reduction.Locality.dependees_disjunctBy
                     _ _ chis (PackageFormula.Reduction.ReducedV.Idx j))
            by (exists q, psi; split; [exact HD | exact Hw]).
          cbn [PackageFormula.Reduction.Locality.disjAlt coreDependees].
          destruct (List.nth_error chis j) as [chi |]; [| reflexivity].
          f_equal; refine (proj1 (PackageFormula.Reduction.Locality
                                    .encode_agree_aux _ _ chi _) _).
          intros m _; unfold reduce; cbn [PackageFormula.inst_real].
          rewrite versions_reduceReal; reflexivity.
        - cbn [coreDependees]; symmetry.
          apply PackageFormula.Reduction.Locality.dependees_lookupAbsent.
      Qed.

      Theorem versions_lookupOrigCore : forall sigma I n,
          coreVersions sigma I
            (PackageFormula.Reduction.ReducedN.Orig (ReducedN.Real n)) =
          coreVersions sigma (nameSubInst I n)
            (PackageFormula.Reduction.ReducedN.Orig (ReducedN.Real n)).
      Proof.
        intros sigma I n; cbn [coreVersions].
        rewrite <- versions_lookupOrig; reflexivity.
      Qed.

      Theorem versions_lookupClassCore : forall sigma I k,
          coreVersions sigma I
            (PackageFormula.Reduction.ReducedN.Orig (ReducedN.Class k)) =
          coreVersions sigma (classSubInst I k)
            (PackageFormula.Reduction.ReducedN.Orig (ReducedN.Class k)).
      Proof.
        intros sigma I k; cbn [coreVersions].
        rewrite <- versions_lookupClass; reflexivity.
      Qed.

      Theorem versions_lookupDisjunctCore : forall sigma I chis,
          coreVersions sigma I
            (PackageFormula.Reduction.ReducedN.Disjunct chis) =
          PackageFormula.Reduction.idxSet (List.length chis).
      Proof. reflexivity. Qed.

      Theorem dependees_lookupOrigCore : forall sigma I n v,
          coreDependees sigma I
            (PackageFormula.Reduction.embedPkg (embedPkg (n, v))) =
          coreDependees sigma (pkgSubInst I (n, v))
            (PackageFormula.Reduction.embedPkg (embedPkg (n, v))).
      Proof.
        intros sigma I n v.
        change (PackageFormula.Reduction.embedPkg (embedPkg (n, v))) with
          (PackageFormula.Reduction.ReducedN.Orig (ReducedN.Real n),
           PackageFormula.Reduction.ReducedV.Orig (ReducedV.RV v)).
        cbn [coreDependees].
        change (ReducedN.Real n, ReducedV.RV v) with (embedPkg (n, v)).
        rewrite <- (dependees_lookupOrig sigma I n v).
        apply PackageFormula.Reduction.Locality.dependees_origAgree.
        intros q psi m Hd Hm.
        unfold PackageFormula.depEdges in Hd;
          apply PackageFormula.SOfd.mem_map in Hd.
        destruct Hd as [psi0 [Hpsi E]]; cbv beta in E;
          injection E as -> ->.
        destruct (ownNegNames_dependees sigma I n v psi0 m Hpsi Hm)
          as [m' [-> Hm']].
        cbn [versions]; f_equal; symmetry.
        apply (srcVersions_subInst_agree sigma I (pkgSubInst I (n, v))
                 (declaredNames I (n, v))
                 (NSet.add n (declaredNames I (n, v))) m');
          try reflexivity; [exact Hm' |].
        apply NSet.add_spec; right; exact Hm'.
      Qed.

      Theorem dependees_lookupClassCore : forall sigma I k w,
          coreDependees sigma I
            (PackageFormula.Reduction.ReducedN.Orig (ReducedN.Class k), w) =
          PackageFormula.Reduction.Reduced.DependeeSet.empty.
      Proof. intros sigma I k [w | i |]; reflexivity. Qed.

      Theorem dependees_lookupDisjunctCore : forall sigma I chis i chi,
          List.nth_error chis i = Some chi ->
          coreDependees sigma I
            (PackageFormula.Reduction.ReducedN.Disjunct chis,
             PackageFormula.Reduction.ReducedV.Idx i) =
          let ns := PackageFormula.Reduction.Locality.negNames chi in
          coreDependees sigma
            (MkInst
               (PackageSet.filter
                  (fun q => PackageFormula.Reduction.NSet.mem
                              (ReducedN.Real (fst q)) ns)
                  (inst_real I))
               nil nil
               (ConflictClassRel.filter
                  (fun qk => PackageFormula.Reduction.NSet.mem
                               (ReducedN.Class (snd qk)) ns)
                  (inst_cls I))
               (List.filter
                  (fun e => PackageFormula.Reduction.NSet.mem
                              (ReducedN.Real (fst (fst e))) ns)
                  (inst_av I))
               nil
               (PackageSet.filter
                  (fun q => PackageFormula.Reduction.NSet.mem
                              (ReducedN.Real (fst q)) ns)
                  (inst_pins I))
               nil (inst_root I))
            (PackageFormula.Reduction.ReducedN.Disjunct chis,
             PackageFormula.Reduction.ReducedV.Idx i).
      Proof.
        intros sigma I chis i chi E; cbv zeta; cbn [coreDependees]; rewrite E.
        f_equal; refine (proj1 (PackageFormula.Reduction.Locality
                                  .encode_agreeNeg_aux _ _ chi _) _).
        intros [m | k] Hm; cbn [versions inst_real inst_cls inst_av inst_pins];
          assert (Hb := proj2 (PackageFormula.Reduction.NSet.mem_spec _ _) Hm).
        - f_equal; symmetry; apply srcVersions_agreeAt; cbn [inst_real inst_av
            inst_pins].
          + intro v; rewrite PackageSet.filter_spec'; cbn [fst]; rewrite Hb;
              tauto.
          + intros v xi; rewrite List.filter_In; cbn [fst]; rewrite Hb; tauto.
          + intro w; rewrite PackageSet.filter_spec'; cbn [fst]; rewrite Hb;
              tauto.
        - apply PackageFormula.VSet.ext; intro w; rewrite !mem_clsVersions.
          split; intros [n [u [Hc ->]]]; exists n, u; (split; [| reflexivity]).
          + apply ConflictClassRel.filter_spec'; split; [exact Hc |].
            cbn [snd]; exact Hb.
          + apply ConflictClassRel.filter_spec' in Hc; exact (proj1 Hc).
      Qed.

      Theorem dependees_lookupAbsentCore : forall sigma I x,
          coreDependees sigma I
            (PackageFormula.Reduction.ReducedN.Orig x,
             PackageFormula.Reduction.ReducedV.Bot) =
          PackageFormula.Reduction.Reduced.DependeeSet.empty.
      Proof. reflexivity. Qed.
    End Locality.
  End Reduction.

  Module AsReduction
      <: Signatures.Reduction Reduction.PackageFormula.AsReduction.
    Definition Inst := (Inst * Valuation)%type.
    Definition Resolution := PackageSet.t.
    Definition IsResolution (I : Inst) (S : Resolution) :=
      IsResolution (snd I) (fst I) S.
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce (I : Inst) := Reduction.reduce (snd I) (fst I).
    Definition decode (_ : Inst) := Reduction.opamResolution.
    Definition encode (I : Inst) := Reduction.coreResolution (inst_cls (fst I)).
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.opam_soundness (snd I) (fst I) S.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.opam_completeness (snd I) (fst I) S.
  End AsReduction.

  Module Bridge.
    Module Old.
      Record Inst : Type := MkInst
        { inst_real : PackageSet.t
        ; inst_dep : list (Package.t * OFormula)
        ; inst_cfl : list (Package.t * (N.t * Brace))
        ; inst_cls : ConflictClassRel.t
        ; inst_av : list (Package.t * Filter)
        ; inst_depexts : list (Package.t * (E.t * Filter))
        ; inst_pins : PackageSet.t
        ; inst_pind : list (Package.t * (Package.t * Y.t))
        ; inst_query : OFormula
        ; inst_inv : OFormula }.

      Definition availOK (sigma : Valuation) (I : Inst) (p : Package.t)
        : Prop :=
        forall xi, In (p, xi) (inst_av I) -> defTrue sigma xi = true.

      Record IsResolution (sigma : Valuation) (I : Inst) (S : PackageSet.t)
        : Prop := MkRes
        { res_subset : PackageSet.Subset S (inst_real I)
        ; res_available : forall p, PackageSet.In p S -> availOK sigma I p
        ; res_pins :
            forall n v, PackageSet.In (n, v) (inst_pins I) ->
            forall v', PackageSet.In (n, v') S -> v' = v
        ; res_dep_closure :
            forall p, PackageSet.In p S ->
            forall d, In (p, d) (inst_dep I) -> oSat sigma S d
        ; res_conflict_avoidance :
            forall n v, PackageSet.In (n, v) S ->
            forall m beta, In ((n, v), (m, beta)) (inst_cfl I) ->
            ~ exists u, PackageSet.In (m, u) S /\ m <> n /\
                        conflictsAt sigma beta u = true
        ; res_class_exclusion : ConflictClass.ClassExclusion (inst_cls I) S
        ; res_pin_depends :
            forall p, PackageSet.In p S -> PackageSet.In p (inst_pins I) ->
            forall m u url, In (p, ((m, u), url)) (inst_pind I) ->
            forall u', PackageSet.In (m, u') S -> u' = u
        ; res_version_unique : Source.VersionUnique S
        ; res_request :
            oSat sigma S (inst_query I) /\ oSat sigma S (inst_inv I) }.
    End Old.

    Definition Mentions (I : Old.Inst) (n : N.t) : Prop :=
      (exists v, PackageSet.In (n, v) (Old.inst_real I)) \/
      (exists v d, In ((n, v), d) (Old.inst_dep I)) \/
      (exists v c, In ((n, v), c) (Old.inst_cfl I)) \/
      (exists v x, In ((n, v), x) (Old.inst_pind I)) \/
      (exists v x, In ((n, v), x) (Old.inst_depexts I)) \/
      (exists p d, In (p, d) (Old.inst_dep I) /\
         Source.NSet.In n (Reduction.Locality.ofNames d)) \/
      (exists p beta, In (p, (n, beta)) (Old.inst_cfl I)) \/
      (exists p u url, In (p, ((n, u), url)) (Old.inst_pind I)) \/
      (exists v, PackageSet.In (n, v) (Old.inst_pins I)) \/
      (exists v xi, In ((n, v), xi) (Old.inst_av I)) \/
      (exists v k, ConflictClassRel.In ((n, v), k) (Old.inst_cls I)) \/
      Source.NSet.In n (Reduction.Locality.ofNames (Old.inst_query I)) \/
      Source.NSet.In n (Reduction.Locality.ofNames (Old.inst_inv I)).

    Definition withRoot (I : Old.Inst) (r : Package.t) : Inst :=
      MkInst (PackageSet.add r (Old.inst_real I))
        ((r, Old.inst_query I) :: (r, Old.inst_inv I) :: Old.inst_dep I)
        (Old.inst_cfl I) (Old.inst_cls I) (Old.inst_av I)
        (Old.inst_depexts I) (Old.inst_pins I) (Old.inst_pind I) r.

    Lemma rSat_remove : forall sigma S r d d',
        reduceFormula sigma d = Some d' ->
        ~ Source.NSet.In (fst r) (Reduction.Locality.ofNames d) ->
        rSat (PackageSet.remove r S) d' <-> rSat S d'.
    Proof.
      intros sigma S r d.
      induction d as [n b | d1 IH1 d2 IH2 | d1 IH1 d2 IH2];
        intros d' Hred Hn; cbn [reduceFormula Reduction.Locality.ofNames]
          in Hred, Hn.
      - destruct (atomPhi (peval sigma b)) as [phi |];
          cbn [option_map] in Hred; [| discriminate Hred].
        injection Hred as <-; cbn [rSat].
        assert (Hne : n <> fst r)
          by (intro E; apply Hn, Source.NSet.singleton_spec; symmetry;
              exact E).
        split; intros [v [Hv Hh]]; exists v; split; try exact Hh.
        + apply PackageSet.remove_spec in Hv; exact (proj1 Hv).
        + apply PackageSet.remove_spec; split; [exact Hv |].
          intro E; apply Hne; destruct r as [rn rv].
          change ((n, v) = (rn, rv)) in E; injection E as -> _; reflexivity.
      - rewrite Source.NSet.union_spec in Hn.
        destruct (reduceFormula sigma d1) as [e1 |] eqn:E1;
          destruct (reduceFormula sigma d2) as [e2 |] eqn:E2;
          cbn [rMerge] in Hred; try discriminate Hred;
          injection Hred as <-; cbn [rSat];
          rewrite ?(IH1 _ eq_refl), ?(IH2 _ eq_refl) by tauto; reflexivity.
      - rewrite Source.NSet.union_spec in Hn.
        destruct (reduceFormula sigma d1) as [e1 |] eqn:E1;
          destruct (reduceFormula sigma d2) as [e2 |] eqn:E2;
          cbn [rMerge] in Hred; try discriminate Hred;
          injection Hred as <-; cbn [rSat];
          rewrite ?(IH1 _ eq_refl), ?(IH2 _ eq_refl) by tauto; reflexivity.
    Qed.

    Lemma oSat_remove : forall sigma S r d,
        ~ Source.NSet.In (fst r) (Reduction.Locality.ofNames d) ->
        oSat sigma (PackageSet.remove r S) d <-> oSat sigma S d.
    Proof.
      intros sigma S r d Hn; unfold oSat; split; intros H d' Hd';
        apply (rSat_remove sigma S r d d' Hd' Hn); exact (H d' Hd').
    Qed.

    Theorem withRoot_iff : forall sigma I r S,
        ~ Mentions I (fst r) ->
        IsResolution sigma (withRoot I r) S <->
        PackageSet.In r S /\
        Old.IsResolution sigma I (PackageSet.remove r S).
    Proof.
      intros sigma I [rn rv] S Hf; cbn [fst] in Hf; unfold Mentions in Hf.
      assert (Hrem : forall p, PackageSet.In p S -> p <> (rn, rv) ->
                       PackageSet.In p (PackageSet.remove (rn, rv) S))
        by (intros p Hp Hne; apply PackageSet.remove_spec; split;
            [exact Hp | exact Hne]).
      assert (Hin : forall p, PackageSet.In p (PackageSet.remove (rn, rv) S) ->
                      PackageSet.In p S)
        by (intros p Hp; apply PackageSet.remove_spec in Hp; exact (proj1 Hp)).
      split.
      - intro HR; split; [exact (res_root_mem _ _ _ HR) |].
        constructor.
        + intros p Hp; apply PackageSet.remove_spec in Hp;
            destruct Hp as [Hp Hne].
          apply (res_subset _ _ _ HR), PackageSet.add_spec in Hp.
          destruct Hp as [E | Hp]; [contradiction | exact Hp].
        + intros p Hp; exact (res_available _ _ _ HR p (Hin _ Hp)).
        + intros n v Hpin v' Hv';
            exact (res_pins _ _ _ HR n v Hpin v' (Hin _ Hv')).
        + intros p Hp d Hd; apply oSat_remove.
          * intro Hn; apply Hf; do 5 right; left; exists p, d; split;
              [exact Hd | exact Hn].
          * exact (res_dep_closure _ _ _ HR p (Hin _ Hp) d
                     (or_intror (or_intror Hd))).
        + intros n v Hp m b Hc [u [Hu Hr]].
          exact (res_conflict_avoidance _ _ _ HR n v (Hin _ Hp) m b Hc
                   (ex_intro _ u (conj (Hin _ Hu) Hr))).
        + intros k p q Hp Hq;
            exact (res_class_exclusion _ _ _ HR k p q (Hin _ Hp) (Hin _ Hq)).
        + intros p Hp Hpin m u url Hpd u' Hu'.
          exact (res_pin_depends _ _ _ HR p (Hin _ Hp) Hpin m u url Hpd u'
                   (Hin _ Hu')).
        + intros n v v' Hv Hv';
            exact (res_version_unique _ _ _ HR n v v' (Hin _ Hv) (Hin _ Hv')).
        + assert (Hr := res_root_mem _ _ _ HR).
          split; apply oSat_remove.
          * intro Hn; apply Hf; do 11 right; left; exact Hn.
          * exact (res_dep_closure _ _ _ HR _ Hr _ (or_introl eq_refl)).
          * intro Hn; apply Hf; do 12 right; exact Hn.
          * exact (res_dep_closure _ _ _ HR _ Hr _
                     (or_intror (or_introl eq_refl))).
      - intros [Hr HO]; constructor.
        + intros p Hp; apply PackageSet.add_spec.
          destruct (Package.eq_dec p (rn, rv)) as [-> | Hne];
            [left; reflexivity |].
          right; exact (Old.res_subset _ _ _ HO _ (Hrem _ Hp Hne)).
        + exact Hr.
        + intros p Hp xi Hxi.
          destruct (Package.eq_dec p (rn, rv)) as [-> | Hne].
          * exfalso; apply Hf; do 9 right; left; exists rv, xi; exact Hxi.
          * exact (Old.res_available _ _ _ HO p (Hrem _ Hp Hne) xi Hxi).
        + intros n v Hpin v' Hv'.
          destruct (Package.eq_dec (n, v') (rn, rv)) as [E | Hne].
          * injection E as -> ->; exfalso; apply Hf; do 8 right; left;
              exists v; exact Hpin.
          * exact (Old.res_pins _ _ _ HO n v Hpin v' (Hrem _ Hv' Hne)).
        + intros p Hp d [E | [E | Hd]].
          * injection E as <- <-; apply oSat_remove with (r := (rn, rv)).
            -- intro Hn; apply Hf; do 11 right; left; exact Hn.
            -- exact (proj1 (Old.res_request _ _ _ HO)).
          * injection E as <- <-; apply oSat_remove with (r := (rn, rv)).
            -- intro Hn; apply Hf; do 12 right; exact Hn.
            -- exact (proj2 (Old.res_request _ _ _ HO)).
          * destruct (Package.eq_dec p (rn, rv)) as [-> | Hne].
            -- exfalso; apply Hf; right; left; exists rv, d; exact Hd.
            -- apply oSat_remove with (r := (rn, rv)).
               ++ intro Hn; apply Hf; do 5 right; left; exists p, d; split;
                    [exact Hd | exact Hn].
               ++ exact (Old.res_dep_closure _ _ _ HO p (Hrem _ Hp Hne) d Hd).
        + intros n v Hp m b Hc [u [Hu [Hmn Hh]]].
          assert (Hnr : (n, v) <> (rn, rv)).
          { intro E; injection E as -> ->; apply Hf; do 2 right; left;
              exists rv, (m, b); exact Hc. }
          assert (Hur : (m, u) <> (rn, rv)).
          { intro E; injection E as -> ->; apply Hf; do 6 right; left;
              exists (n, v), b; exact Hc. }
          exact (Old.res_conflict_avoidance _ _ _ HO n v (Hrem _ Hp Hnr)
                   m b Hc
                   (ex_intro _ u (conj (Hrem _ Hu Hur) (conj Hmn Hh)))).
        + intros k p q Hp Hq Hpk Hqk.
          assert (Hcls : forall p', ConflictClassRel.In (p', k)
                                      (Old.inst_cls I) -> p' <> (rn, rv)).
          { intros p' Hp' E; subst p'; apply Hf; do 10 right; left;
              exists rv, k; exact Hp'. }
          exact (Old.res_class_exclusion _ _ _ HO k p q
                   (Hrem _ Hp (Hcls _ Hpk)) (Hrem _ Hq (Hcls _ Hqk)) Hpk Hqk).
        + intros p Hp Hpin m u url Hpd u' Hu'.
          assert (Hpr : p <> (rn, rv)).
          { intro E; subst p; apply Hf; do 8 right; left; exists rv;
              exact Hpin. }
          assert (Hur : (m, u') <> (rn, rv)).
          { intro E; injection E as -> ->; apply Hf; do 7 right; left;
              exists p, u, url; exact Hpd. }
          exact (Old.res_pin_depends _ _ _ HO p (Hrem _ Hp Hpr) Hpin m u url
                   Hpd u' (Hrem _ Hu' Hur)).
        + intros n v v' Hv Hv'.
          assert (Hreal : forall w, (n, w) <> (rn, rv) ->
                            PackageSet.In (n, w) S -> n <> rn).
          { intros w Hne Hw E; subst n; apply Hf; left; exists w.
            exact (Old.res_subset _ _ _ HO _ (Hrem _ Hw Hne)). }
          destruct (Package.eq_dec (n, v) (rn, rv)) as [E1 | Hne1];
            destruct (Package.eq_dec (n, v') (rn, rv)) as [E2 | Hne2].
          * injection E1 as _ ->; injection E2 as _ ->; reflexivity.
          * injection E1 as -> _; destruct (Hreal _ Hne2 Hv' eq_refl).
          * injection E2 as -> _; destruct (Hreal _ Hne1 Hv eq_refl).
          * exact (Old.res_version_unique _ _ _ HO n v v'
                     (Hrem _ Hv Hne1) (Hrem _ Hv' Hne2)).
    Qed.
  End Bridge.
End Opam.
