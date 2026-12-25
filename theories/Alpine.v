From Stdlib Require Import MSets OrdersEx Bool List.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula.
From PackageCalculus Require Signatures.

Create HintDb cmp_alp.
Create Rewrite HintDb cmp_alp.

(* apk's ~ (component-prefix) and >< (build identity) constraints are not
   expressible through V.compare; they arrive as opaque predicates and only
   ever build version sets, so no laws are demanded of them. *)
Module Type ApkVersionMatch (V : UsualOrderedType).
  Parameter prefix : V.t -> V.t -> bool.
  Parameter hash : V.t -> V.t -> bool.
End ApkVersionMatch.

Module Alpine (N V : UsualOrderedType) (ApkVersionMatch : ApkVersionMatch V).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module NEqb := UOTEqb N.
  Module PackageEqb := UOTEqb Package.

  Inductive Constr : Type :=
  | CAny
  | COp (omega : CmpOp) (c : V.t)
  | CPrefix (c : V.t)
  | CGtPrefix (c : V.t)
  | CLtPrefix (c : V.t)
  | CHash (c : V.t).

  Definition constrMatch (zeta : Constr) (u : V.t) : bool :=
    match zeta with
    | CAny => true
    | COp omega c => cmpOpEvalBy V.compare omega u c
    | CPrefix c => ApkVersionMatch.prefix u c
    | CGtPrefix c =>
        orb (cmpOpEvalBy V.compare OpGt u c) (ApkVersionMatch.prefix u c)
    | CLtPrefix c =>
        orb (cmpOpEvalBy V.compare OpLt u c) (ApkVersionMatch.prefix u c)
    | CHash c => ApkVersionMatch.hash u c
    end.

  Definition bareMatch (zeta : Constr) : bool :=
    match zeta with
    | CAny => true
    | COp omega _ =>
        match omega with OpLt | OpLe | OpNe => true | _ => false end
    | CLtPrefix _ => true
    | CPrefix _ | CGtPrefix _ | CHash _ => false
    end.

  Module VFacts := UOTCompareFacts V.
  Module ComparisonConstraint := PairUOT ComparisonOperatorOT V.
  Module ComparisonConstraintFacts := UOTCompareFacts ComparisonConstraint.
  #[local] Hint Rewrite ComparisonConstraintFacts.compare_eq_iff
    VFacts.compare_eq_iff : cmp_alp.
  #[local] Hint Extern 1 =>
    cmp_by ComparisonConstraintFacts.compare_antisym : cmp_alp.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_alp.
  #[local] Hint Extern 1 =>
    cmp_by ComparisonConstraintFacts.compare_lt_trans : cmp_alp.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_alp.
  Module ConstraintComp <: ComparableType.
    Definition t := Constr.
    Definition rank (zeta : Constr) : nat :=
      match zeta with
      | CAny => 0 | COp _ _ => 1 | CPrefix _ => 2
      | CGtPrefix _ => 3 | CLtPrefix _ => 4 | CHash _ => 5
      end.
    Definition compare (x y : t) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq =>
          match x, y with
          | COp o1 c1, COp o2 c2 =>
              ComparisonConstraint.compare (o1, c1) (o2, c2)
          | CPrefix c1, CPrefix c2 => V.compare c1 c2
          | CGtPrefix c1, CGtPrefix c2 => V.compare c1 c2
          | CLtPrefix c1, CLtPrefix c2 => V.compare c1 c2
          | CHash c1, CHash c2 => V.compare c1 c2
          | _, _ => Eq
          end
      | c => c
      end.
    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_alp. Qed.
    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_alp. Qed.
    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_alp. Qed.
  End ConstraintComp.
  Module ConstraintOT := UOTFromCompare ConstraintComp.

  Module Atom := PairUOT N ConstraintOT.
  Module AtomFacts := UOTCompareFacts Atom.

  Inductive Dep : Type :=
  | DPos (a : Atom.t)
  | DNeg (a : Atom.t).

  Module DependencyAtomComp <: ComparableType.
    Definition t := Dep.
    Definition rank (d : Dep) : nat :=
      match d with DPos _ => 0 | DNeg _ => 1 end.
    Definition compare (x y : t) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq =>
          match x, y with
          | DPos a1, DPos a2 => Atom.compare a1 a2
          | DNeg a1, DNeg a2 => Atom.compare a1 a2
          | _, _ => Eq
          end
      | c => c
      end.
    #[local] Hint Rewrite AtomFacts.compare_eq_iff : cmp_alp.
    #[local] Hint Extern 1 => cmp_by AtomFacts.compare_antisym : cmp_alp.
    #[local] Hint Extern 1 => cmp_by AtomFacts.compare_lt_trans : cmp_alp.
    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_alp. Qed.
    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_alp. Qed.
    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_alp. Qed.
  End DependencyAtomComp.
  Module DependencyAtomOT := UOTFromCompare DependencyAtomComp.

  Module DependencyElt := PairUOT Package DependencyAtomOT.
  Module DependencyRel := FSetUOT DependencyElt.

  Inductive PTag : Type :=
  | PVer (u : V.t)
  | PBare.

  Module ProvidedVersionComp <: ComparableType.
    Definition t := PTag.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | PVer v1, PVer v2 => V.compare v1 v2
      | PVer _, PBare => Lt
      | PBare, PVer _ => Gt
      | PBare, PBare => Eq
      end.
    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_alp. Qed.
    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_alp. Qed.
    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_alp. Qed.
  End ProvidedVersionComp.
  Module ProvidedVersionOT := UOTFromCompare ProvidedVersionComp.

  Module Provided := PairUOT N ProvidedVersionOT.
  Module ProvidesElt := PairUOT Package Provided.
  Module ProvidesRel := FSetUOT ProvidesElt.

  Module ConditionSet := FSetUOT DependencyAtomOT.
  Module InstallIfRuleElt := PairUOT Package ConditionSet.AsUOT.
  Module InstallIfRuleRel := FSetUOT InstallIfRuleElt.

  Module PriorityElt := PairUOT Package Nat_as_OT.
  Module PriorityRel := FSetUOT PriorityElt.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : DependencyRel.t
    ; inst_prov : ProvidesRel.t
    ; inst_installIf : InstallIfRuleRel.t
    ; inst_prio : PriorityRel.t
    ; inst_root : Package.t }.

  Definition Match (I : Inst) (S : PackageSet.t)
      (n : N.t) (zeta : Constr) : Prop :=
    (exists u, PackageSet.In (n, u) S /\ constrMatch zeta u = true) \/
    (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
       PackageSet.In q S /\ constrMatch zeta u = true) \/
    (bareMatch zeta = true /\
     exists q, ProvidesRel.In (q, (n, PBare)) (inst_prov I) /\
       PackageSet.In q S).

  Definition HasPriority (I : Inst) (q : Package.t) : Prop :=
    exists prio, PriorityRel.In (q, prio) (inst_prio I) /\ prio <> 0.

  (* apk selects a provider without k: only when the user names it: the
     root's dependencies are the user's request *)
  Definition Selectable (I : Inst) '(((m, w) as q) : Package.t) : Prop :=
    HasPriority I q \/
    exists zeta, DependencyRel.In (inst_root I, DPos (m, zeta)) (inst_deps I).

  Definition Req (I : Inst) (S : PackageSet.t)
      (n : N.t) (zeta : Constr) : Prop :=
    (exists u, PackageSet.In (n, u) S /\ constrMatch zeta u = true) \/
    (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
       PackageSet.In q S /\ constrMatch zeta u = true) \/
    (bareMatch zeta = true /\
     exists q, ProvidesRel.In (q, (n, PBare)) (inst_prov I) /\
       PackageSet.In q S /\
       Selectable I q).

  Definition MatchDep (I : Inst) (S : PackageSet.t) (p : Package.t) (d : Dep)
      : Prop :=
    match d with
    | DPos (n, zeta) => Req I S n zeta
    | DNeg (n, zeta) => ~ Match I (PackageSet.remove p S) n zeta
    end.

  Definition MatchCond (I : Inst) (S : PackageSet.t) (d : Dep) : Prop :=
    match d with
    | DPos (n, zeta) => Match I S n zeta
    | DNeg (n, zeta) => ~ Match I S n zeta
    end.

  Definition Claims (I : Inst) (n : N.t) '((m, v) : Package.t) : Prop :=
    m = n \/ exists u, ProvidesRel.In ((m, v), (n, PVer u)) (inst_prov I).

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_dep_closure :
        forall p d, PackageSet.In p S ->
          DependencyRel.In (p, d) (inst_deps I) ->
        MatchDep I S p d
    ; res_claim_unique :
        forall n p q, PackageSet.In p S -> PackageSet.In q S ->
        Claims I n p ->
        Claims I n q \/ ProvidesRel.In (q, (n, PBare)) (inst_prov I) ->
        p = q
    ; res_own_unprovided :
        forall m v t, PackageSet.In (m, v) S ->
        ~ ProvidesRel.In ((m, v), (m, t)) (inst_prov I)
    ; res_provides_unique :
        forall n p t t', PackageSet.In p S ->
        ProvidesRel.In (p, (n, t)) (inst_prov I) ->
        ProvidesRel.In (p, (n, t')) (inst_prov I) -> t = t'
    ; res_install_if :
        forall n v B, InstallIfRuleRel.In ((n, v), B) (inst_installIf I) ->
        (forall d, ConditionSet.In d B -> MatchCond I S d) ->
        Match I S n CAny }.

  Module Type Designation.
    Parameter designation : ConditionSet.t -> option Atom.t.
    Parameter designation_spec : forall B : ConditionSet.t,
        (exists a, ConditionSet.In (DPos a) B) ->
        exists a, designation B = Some a /\ ConditionSet.In (DPos a) B.
  End Designation.

  Module LeastDesignation <: Designation.
    Fixpoint firstPos (l : list Dep) : option Atom.t :=
      match l with
      | nil => None
      | DPos a :: _ => Some a
      | DNeg _ :: l' => firstPos l'
      end.

    Lemma firstPos_spec : forall l,
        (exists a, List.In (DPos a) l) ->
        exists a, firstPos l = Some a /\ List.In (DPos a) l.
    Proof.
      induction l as [| d l IH]; intros [a Ha]; [destruct Ha |].
      destruct d as [a' | a']; cbn [firstPos].
      - exists a'; split; [reflexivity | left; reflexivity].
      - destruct Ha as [He | Ha]; [discriminate He |].
        destruct (IH (ex_intro _ a Ha)) as [a'' [E H]].
        exists a''; split; [exact E | right; exact H].
    Qed.

    Definition designation (B : ConditionSet.t) : option Atom.t :=
      firstPos (ConditionSet.elements B).

    Lemma in_elements : forall B d,
        List.In d (ConditionSet.elements B) <-> ConditionSet.In d B.
    Proof.
      intros B d; rewrite <- (ConditionSet.elements_spec1 B d).
      rewrite InA_alt; split.
      - intro H; exists d; split; reflexivity + assumption.
      - intros [d' [-> Hd']]; exact Hd'.
    Qed.

    Lemma designation_spec : forall B : ConditionSet.t,
        (exists a, ConditionSet.In (DPos a) B) ->
        exists a, designation B = Some a /\ ConditionSet.In (DPos a) B.
    Proof.
      intros B [a Ha]; unfold designation.
      destruct (firstPos_spec (ConditionSet.elements B)
                  (ex_intro _ a (proj2 (in_elements _ _) Ha)))
        as [a' [E H]].
      exists a'; split; [exact E | apply in_elements; exact H].
    Qed.
  End LeastDesignation.

  Module ReductionUnder (Designation : Designation).
    Module NFacts := UOTCompareFacts N.
    Module ProvidesVersion := PairUOT Package V.
    Module ProvidesVersionFacts := UOTCompareFacts ProvidesVersion.
    #[local] Hint Rewrite NFacts.compare_eq_iff
      ProvidesVersionFacts.compare_eq_iff : cmp_alp.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_alp.
    #[local] Hint Extern 1 =>
      cmp_by ProvidesVersionFacts.compare_antisym : cmp_alp.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_alp.
    #[local] Hint Extern 1 =>
      cmp_by ProvidesVersionFacts.compare_lt_trans : cmp_alp.

    Module ReducedV.
      Inductive version : Type :=
      | Orig (v : V.t)
      | Prov (q : Package.t) (u : V.t).
      Definition t := version.

      Definition rank (w : t) : nat :=
        match w with Orig _ => 0 | Prov _ _ => 1 end.
      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq =>
            match x, y with
            | Orig v1, Orig v2 => V.compare v1 v2
            | Prov p1 v1, Prov p2 v2 =>
                ProvidesVersion.compare (p1, v1) (p2, v2)
            | _, _ => Eq
            end
        | c => c
        end.
      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_alp. Qed.
      Lemma compare_antisym : forall x y,
          compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_alp. Qed.
      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_alp. Qed.
    End ReducedV.
    Module ReducedV_OT := UOTFromCompare ReducedV.

    Module PackageFormula := PackageFormula N ReducedV_OT.

    Module ProvidesRelFibred :=
      FibredLabelledRel Package N ProvidedVersionOT ProvidesElt ProvidesRel.

    Module SOpw := SetOps Package ReducedV_OT PackageSet PackageFormula.VSet.
    Module SOrw :=
      SetOps ProvidesElt ReducedV_OT ProvidesRel PackageFormula.VSet.
    Definition versionsAt (I : Inst) (n : N.t) (zeta : Constr) :
        PackageFormula.VSet.t :=
      PackageFormula.VSet.union
        (SOpw.filterMap
           (fun p =>
              if andb (NEqb.eqb (fst p) n) (constrMatch zeta (snd p))
              then Some (ReducedV.Orig (snd p)) else None)
           (inst_real I))
        (SOrw.filterMap
           (fun '(q, (m, u)) =>
              match u with
              | PVer u' =>
                  if andb (NEqb.eqb m n)
                       (andb (PackageSet.mem q (inst_real I))
                          (constrMatch zeta u'))
                  then Some (ReducedV.Prov q u') else None
              | PBare => None
              end)
           (inst_prov I)).

    Definition versions (I : Inst) (n : N.t) : PackageFormula.VSet.t :=
      versionsAt I n CAny.

    Module SOrp := SetOps ProvidesElt Package ProvidesRel PackageSet.
    Definition bareProvSet (I : Inst) (n : N.t) : PackageSet.t :=
      SOrp.filterMap
        (fun '(q, (m, u)) =>
           match u with
           | PBare =>
               if andb (NEqb.eqb m n) (PackageSet.mem q (inst_real I))
               then Some q else None
           | PVer _ => None
           end)
        (inst_prov I).

    Definition bareProvL (I : Inst) (n : N.t) : list Package.t :=
      PackageSet.elements (bareProvSet I n).

    Definition encPos (I : Inst) (n : N.t) (zeta : Constr) :
        PackageFormula.Formula :=
      let base := PackageFormula.FAtom n (versionsAt I n zeta) in
      if bareMatch zeta
      then
        fold_right
          (fun q psi =>
             PackageFormula.FDisj
               (PackageFormula.FAtom (fst q)
                  (PackageFormula.VSet.singleton (ReducedV.Orig (snd q)))) psi)
          base (bareProvL I n)
      else base.

    Definition hasPriorityb (I : Inst) (q : Package.t) : bool :=
      PriorityRel.exists_
        (fun '(q', prio) => andb (PackageEqb.eqb q' q) (negb (Nat.eqb prio 0)))
        (inst_prio I).

    Module DependencyRelFibred :=
      FibredRel Package DependencyAtomOT DependencyElt DependencyRel.

    Definition rootFibre (I : Inst) : DependencyRel.t :=
      DependencyRelFibred.tailFibre (inst_deps I) (inst_root I).

    Definition rootNamesb (I : Inst) (m : N.t) : bool :=
      DependencyRel.exists_
        (fun '(_, d) => match d with
                        | DPos (m', _) => NEqb.eqb m' m
                        | DNeg _ => false
                        end)
        (rootFibre I).

    Definition selectableb (I : Inst) '((m, w) : Package.t) : bool :=
      orb (hasPriorityb I (m, w)) (rootNamesb I m).

    Definition encReq (I : Inst) (n : N.t) (zeta : Constr) :
        PackageFormula.Formula :=
      let base := PackageFormula.FAtom n (versionsAt I n zeta) in
      if bareMatch zeta
      then
        fold_right
          (fun q psi =>
             PackageFormula.FDisj
               (PackageFormula.FAtom (fst q)
                  (PackageFormula.VSet.singleton (ReducedV.Orig (snd q)))) psi)
          base (List.filter (selectableb I) (bareProvL I n))
      else base.

    Definition fromb (p : Package.t) (n : N.t) (u : ReducedV.t) : bool :=
      match u with
      | ReducedV.Orig v => PackageEqb.eqb (n, v) p
      | ReducedV.Prov q _ => PackageEqb.eqb q p
      end.

    Definition versionsAtExcept (I : Inst) (p : Package.t) (n : N.t)
        (zeta : Constr) : PackageFormula.VSet.t :=
      PackageFormula.VSet.filter (fun u => negb (fromb p n u))
        (versionsAt I n zeta).

    Definition encPosExcept (I : Inst) (p : Package.t) (n : N.t)
        (zeta : Constr) : PackageFormula.Formula :=
      let base := PackageFormula.FAtom n (versionsAtExcept I p n zeta) in
      if bareMatch zeta
      then
        fold_right
          (fun q psi =>
             PackageFormula.FDisj
               (PackageFormula.FAtom (fst q)
                  (PackageFormula.VSet.singleton (ReducedV.Orig (snd q)))) psi)
          base
          (List.filter (fun q => negb (PackageEqb.eqb q p)) (bareProvL I n))
      else base.

    Definition encDep (I : Inst) (p : Package.t) (d : Dep) :
        PackageFormula.Formula :=
      match d with
      | DPos (n, zeta) => encReq I n zeta
      | DNeg (n, zeta) => PackageFormula.FNeg (encPosExcept I p n zeta)
      end.

    Definition attachAt (I : Inst) '((n, v) : Package.t) '((m', zeta) : Atom.t)
        : bool :=
      orb (andb (NEqb.eqb n m') (constrMatch zeta v))
        (ProvidesRel.exists_
           (fun '(q, (m, u)) =>
              andb (PackageEqb.eqb q (n, v))
                (andb (NEqb.eqb m m')
                   (match u with
                    | PVer u' => constrMatch zeta u'
                    | PBare => bareMatch zeta
                    end)))
           (inst_prov I)).

    Definition condRest (B : ConditionSet.t) : ConditionSet.t :=
      match Designation.designation B with
      | Some a => ConditionSet.remove (DPos a) B
      | None => B
      end.

    Definition attachDesignation (I : Inst) (p : Package.t)
        (B : ConditionSet.t) : bool :=
      match Designation.designation B with
      | Some a => attachAt I p a
      | None => false
      end.

    Definition installIfFibre (I : Inst) (p : Package.t) : InstallIfRuleRel.t :=
      InstallIfRuleRel.filter (fun '(_, B) => attachDesignation I p B)
        (inst_installIf I).

    Definition encCond (I : Inst) (d : Dep) : PackageFormula.Formula :=
      match d with
      | DPos (n, zeta) => encPos I n zeta
      | DNeg (n, zeta) => PackageFormula.FNeg (encPos I n zeta)
      end.

    Definition installIfForm (I : Inst) (p : Package.t) (B : ConditionSet.t) :
        PackageFormula.Formula :=
      fold_right
        (fun d psi =>
          PackageFormula.FDisj (PackageFormula.FNeg (encCond I d)) psi)
        (encPos I (fst p) CAny) (ConditionSet.elements (condRest B)).

    Module PackageFormulaSet := PackageFormula.PackageFormulaSet.
    Module SOdf :=
      SetOps DependencyElt PackageFormula.PackageFormulaOT DependencyRel
      PackageFormulaSet.
    Module SOrf :=
      SetOps ProvidesElt PackageFormula.PackageFormulaOT ProvidesRel
      PackageFormulaSet.
    Module SOtf :=
      SetOps InstallIfRuleElt PackageFormula.PackageFormulaOT InstallIfRuleRel
      PackageFormulaSet.
    Definition dependees (I : Inst) (p : PackageFormula.Package.t) :
        PackageFormulaSet.t :=
      match p with
      | (n, ReducedV.Orig v) =>
          PackageFormulaSet.union
            (SOdf.map (fun '(_, d) => encDep I (n, v) d)
               (DependencyRelFibred.tailFibre (inst_deps I) (n, v)))
            (PackageFormulaSet.union
               (SOrf.map
                  (fun '(_, (m, u)) =>
                     match u with
                     | PVer u' =>
                         PackageFormula.FAtom m
                           (PackageFormula.VSet.singleton
                              (ReducedV.Prov (n, v) u'))
                     | PBare =>
                         PackageFormula.FNeg
                           (PackageFormula.FAtom m (versions I m))
                     end)
                  (ProvidesRelFibred.tailFibre (inst_prov I) (n, v)))
               (SOtf.map (fun '(p, B) => installIfForm I p B)
                  (installIfFibre I (n, v))))
      | (_, ReducedV.Prov q0 _) =>
          PackageFormulaSet.singleton
            (PackageFormula.FAtom (fst q0)
               (PackageFormula.VSet.singleton (ReducedV.Orig (snd q0))))
      end.

    Module SOpp :=
      SetOps Package PackageFormula.Package PackageSet
      PackageFormula.PackageSet.
    Module SOrq :=
      SetOps ProvidesElt PackageFormula.Package ProvidesRel
      PackageFormula.PackageSet.
    Definition embedPkg (p : Package.t) : PackageFormula.Package.t :=
      (fst p, ReducedV.Orig (snd p)).

    Definition provPkgs (I : Inst) (S : PackageSet.t) :
        PackageFormula.PackageSet.t :=
      SOrq.filterMap
        (fun '(q, (m, u)) =>
           match u with
           | PVer u' =>
               if PackageSet.mem q S
               then Some (m, ReducedV.Prov q u') else None
           | PBare => None
           end)
        (inst_prov I).

    Definition reduceReal (I : Inst) : PackageFormula.PackageSet.t :=
      PackageFormula.PackageSet.union (SOpp.map embedPkg (inst_real I))
        (provPkgs I (inst_real I)).

    Module SOqd :=
      SetOps PackageFormula.Package PackageFormula.DependencyElt
      PackageFormula.PackageSet PackageFormula.DependencyRel.

    Definition reduceDeps (I : Inst) : PackageFormula.DependencyRel.t :=
      SOqd.unionMap (fun q => PackageFormula.depEdges q (dependees I q))
        (reduceReal I).

    Definition reduce (I : Inst) : PackageFormula.Inst :=
      PackageFormula.MkInst (reduceReal I) (reduceDeps I)
        (embedPkg (inst_root I)).

    Definition coreVersions (I : Inst)
        (k : PackageFormula.Reduction.ReducedN.t) :
        PackageFormula.Reduction.Reduced.VSet.t :=
      match k with
      | PackageFormula.Reduction.ReducedN.Orig n =>
          PackageFormula.Reduction.Reduced.VSet.add
            PackageFormula.Reduction.ReducedV.Bot
            (PackageFormula.Reduction.embedVS (versions I n))
      | PackageFormula.Reduction.ReducedN.Disjunct chis =>
          PackageFormula.Reduction.idxSet (List.length chis)
      end.

    Definition coreDependees (I : Inst)
        (p : PackageFormula.Reduction.Reduced.Package.t) :
        PackageFormula.Reduction.Reduced.DependeeSet.t :=
      match p with
      | (PackageFormula.Reduction.ReducedN.Orig n,
         PackageFormula.Reduction.ReducedV.Orig w) =>
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDepsBy (versions I)
               (PackageFormula.depEdges (n, w) (dependees I (n, w))))
            p
      | (PackageFormula.Reduction.ReducedN.Disjunct chis,
         PackageFormula.Reduction.ReducedV.Idx i) =>
          match List.nth_error chis i with
          | Some chi =>
              PackageFormula.Reduction.Reduced.dependees
                (PackageFormula.Reduction.encode (versions I) p chi) p
          | None => PackageFormula.Reduction.Reduced.DependeeSet.empty
          end
      | _ => PackageFormula.Reduction.Reduced.DependeeSet.empty
      end.

    Definition tryInvPkg (q : PackageFormula.Package.t) : option Package.t :=
      match q with
      | (n, ReducedV.Orig v) => Some (n, v)
      | _ => None
      end.
    Module SOqp :=
      SetOps PackageFormula.Package Package
      PackageFormula.PackageSet PackageSet.
    Definition alpineResolution (S' : PackageFormula.PackageSet.t) :
        PackageSet.t :=
      SOqp.filterMap tryInvPkg S'.

    Definition coreResolution (I : Inst) (S : PackageSet.t) :
        PackageFormula.PackageSet.t :=
      PackageFormula.PackageSet.union (SOpp.map embedPkg S) (provPkgs I S).

    Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma tryInvPkg_some : forall q p, tryInvPkg q = Some p -> embedPkg p = q.
    Proof.
      intros [n [v|q0 u]] p H; try discriminate.
      injection H as <-; reflexivity.
    Qed.

    Lemma mem_alpineResolution : forall S' p,
        PackageSet.In p (alpineResolution S') <->
        PackageFormula.PackageSet.In (embedPkg p) S'.
    Proof.
      exact (SOqp.mem_filterMap_inv tryInvPkg embedPkg
               tryInvPkg_embed tryInvPkg_some).
    Qed.

    Lemma mem_versionsAt : forall I n zeta w,
        PackageFormula.VSet.In w (versionsAt I n zeta) <->
        (exists v, PackageSet.In (n, v) (inst_real I) /\
           constrMatch zeta v = true /\ w = ReducedV.Orig v) \/
        (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
           PackageSet.In q (inst_real I) /\ constrMatch zeta u = true /\
           w = ReducedV.Prov q u).
    Proof.
      intros I n zeta w; unfold versionsAt.
      rewrite PackageFormula.VSet.union_spec, SOpw.mem_filterMap_if,
        SOrw.mem_filterMap.
      split.
      - intros [[[m v] [Hm [Hb ->]]] | [[q [m u]] [Hm Hf]]].
        + cbn [fst snd] in Hb.
          rewrite Bool.andb_true_iff, NEqb.eqb_true_iff in Hb.
          destruct Hb as [-> Hc]; left; eauto.
        + cbn in Hf; destruct u as [u' |]; [| discriminate].
          rewrite if_some_iff, !Bool.andb_true_iff, NEqb.eqb_true_iff,
            PackageSet.mem_spec in Hf.
          destruct Hf as [[-> [Hq Hc]] <-]; right; exists q, u'; auto.
      - intros [[v [Hv [Hc ->]]] | [q [u [Hr [Hq [Hc ->]]]]]].
        + left; exists (n, v); cbn [fst snd].
          rewrite Bool.andb_true_iff, NEqb.eqb_true_iff; auto.
        + right; exists (q, (n, PVer u)); split; [exact Hr | cbn].
          apply if_some_iff; rewrite !Bool.andb_true_iff, NEqb.eqb_true_iff,
            PackageSet.mem_spec; auto.
    Qed.

    Lemma mem_bareProvSet : forall I n q,
        PackageSet.In q (bareProvSet I n) <->
        ProvidesRel.In (q, (n, PBare)) (inst_prov I) /\
        PackageSet.In q (inst_real I).
    Proof.
      intros I n q; unfold bareProvSet; rewrite SOrp.mem_filterMap.
      split.
      - intros [[q0 [m u]] [Hm Hf]]; cbn in Hf.
        destruct u as [|]; [discriminate |].
        rewrite if_some_iff, Bool.andb_true_iff, NEqb.eqb_true_iff,
          PackageSet.mem_spec in Hf.
        destruct Hf as [[-> Hq] <-]; auto.
      - intros [Hr Hq]; exists (q, (n, PBare)); split; [exact Hr | cbn].
        apply if_some_iff; rewrite Bool.andb_true_iff, NEqb.eqb_true_iff,
          PackageSet.mem_spec; auto.
    Qed.

    Lemma mem_provPkgs : forall I S p,
        PackageFormula.PackageSet.In p (provPkgs I S) <->
        exists q m u, ProvidesRel.In (q, (m, PVer u)) (inst_prov I) /\
          PackageSet.In q S /\ p = (m, ReducedV.Prov q u).
    Proof.
      intros I S p; unfold provPkgs; rewrite SOrq.mem_filterMap.
      split.
      - intros [[q [m u]] [Hm Hf]]; cbn in Hf.
        destruct u as [u' |]; [| discriminate].
        rewrite if_some_iff, PackageSet.mem_spec in Hf; destruct Hf as [Hq <-].
        exists q, m, u'; auto.
      - intros [q [m [u [Hr [Hq ->]]]]].
        exists (q, (m, PVer u)); split; [exact Hr | cbn].
        apply if_some_iff; rewrite PackageSet.mem_spec; auto.
    Qed.

    Lemma attachAt_spec : forall I n v m zeta,
        attachAt I (n, v) (m, zeta) = true <->
        (n = m /\ constrMatch zeta v = true) \/
        (exists u, ProvidesRel.In ((n, v), (m, PVer u)) (inst_prov I) /\
           constrMatch zeta u = true) \/
        (bareMatch zeta = true /\
         ProvidesRel.In ((n, v), (m, PBare)) (inst_prov I)).
    Proof.
      intros I n v m zeta; unfold attachAt; cbv beta iota.
      rewrite Bool.orb_true_iff, Bool.andb_true_iff, NEqb.eqb_true_iff.
      rewrite ProvidesRel.exists_spec'.
      apply or_iff_compat_l.
      split.
      - intros [[q [m' u]] [Hr Hb]]; cbn in Hb.
        apply Bool.andb_true_iff in Hb; destruct Hb as [Hq Hb].
        apply PackageEqb.eqb_true_iff in Hq; subst q.
        apply Bool.andb_true_iff in Hb; destruct Hb as [Hm Hb].
        apply NEqb.eqb_true_iff in Hm; subst m'.
        destruct u as [u' |]; [left; eauto | right; eauto].
      - intros [[u [Hr Hc]] | [Hany Hr]].
        + exists ((n, v), (m, PVer u)); split; [exact Hr | cbv beta iota].
          rewrite (proj2 (PackageEqb.eqb_true_iff (n, v) (n, v)) eq_refl).
          rewrite (proj2 (NEqb.eqb_true_iff m m) eq_refl).
          rewrite Hc; reflexivity.
        + exists ((n, v), (m, PBare)); split; [exact Hr | cbv beta iota].
          rewrite (proj2 (PackageEqb.eqb_true_iff (n, v) (n, v)) eq_refl).
          rewrite (proj2 (NEqb.eqb_true_iff m m) eq_refl).
          rewrite Hany; reflexivity.
    Qed.

    Lemma match_attachAt : forall I S n zeta,
        Match I S n zeta <->
        exists p, PackageSet.In p S /\ attachAt I p (n, zeta) = true.
    Proof.
      intros I S n zeta; unfold Match; split.
      - intros [[v [Hv Hc]] |
                [[q [u [Hr [Hq Hc]]]] | [Hany [q [Hr Hq]]]]].
        + exists (n, v); split; [exact Hv |].
          apply attachAt_spec; left; split; [reflexivity | exact Hc].
        + exists q; split; [exact Hq |].
          destruct q as [m w].
          apply attachAt_spec; right; left; exists u; split; assumption.
        + exists q; split; [exact Hq |].
          destruct q as [m w].
          apply attachAt_spec; right; right; split; assumption.
      - intros [[m v] [Hp Ha]]; apply attachAt_spec in Ha.
        destruct Ha as [[Hn Hc] | [[u [Hr Hc]] | [Hany Hr]]].
        + left; exists v; split; [| exact Hc].
          subst m; exact Hp.
        + right; left; exists (m, v), u; repeat split; assumption.
        + right; right; split;
            [exact Hany | exists (m, v); split; assumption].
    Qed.

    Lemma mem_installIfFibre : forall I q p B,
        InstallIfRuleRel.In (p, B) (installIfFibre I q) <->
        InstallIfRuleRel.In (p, B) (inst_installIf I) /\
        attachDesignation I q B = true.
    Proof.
      intros I q p B; unfold installIfFibre.
      rewrite InstallIfRuleRel.filter_spec'; reflexivity.
    Qed.

    Lemma condRest_subset : forall B d,
        ConditionSet.In d (condRest B) -> ConditionSet.In d B.
    Proof.
      intros B d; unfold condRest.
      destruct (Designation.designation B) as [a |]; [| exact (fun H => H)].
      intro H; apply ConditionSet.remove_spec in H; exact (proj1 H).
    Qed.

    Lemma mem_coreResolution : forall I S p',
        PackageFormula.PackageSet.In p' (coreResolution I S) <->
        (exists p, PackageSet.In p S /\ p' = embedPkg p) \/
        (exists q m u, ProvidesRel.In (q, (m, PVer u)) (inst_prov I) /\
           PackageSet.In q S /\ p' = (m, ReducedV.Prov q u)).
    Proof.
      intros I S p'; unfold coreResolution.
      rewrite PackageFormula.PackageSet.union_spec, SOpp.mem_map,
        mem_provPkgs.
      reflexivity.
    Qed.

    Lemma reduceReal_coreResolution : forall I,
        reduceReal I = coreResolution I (inst_real I).
    Proof. reflexivity. Qed.

    Lemma mem_reduceReal : forall I p',
        PackageFormula.PackageSet.In p' (reduceReal I) <->
        (exists p, PackageSet.In p (inst_real I) /\ p' = embedPkg p) \/
        (exists q m u, ProvidesRel.In (q, (m, PVer u)) (inst_prov I) /\
           PackageSet.In q (inst_real I) /\
           p' = (m, ReducedV.Prov q u)).
    Proof.
      intros I p'; rewrite reduceReal_coreResolution; apply mem_coreResolution.
    Qed.

    (* Each of the core's names draws its versions from one branch of
       coreResolution, so the callers name the branch they mean rather than
       its position. *)
    Lemma coreResolution_at : forall I S n w,
        PackageFormula.PackageSet.In (n, w) (coreResolution I S) ->
        (exists v, PackageSet.In (n, v) S /\ w = ReducedV.Orig v) \/
        (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
           PackageSet.In q S /\ w = ReducedV.Prov q u).
    Proof.
      intros I S n w H; apply mem_coreResolution in H.
      unfold embedPkg in H.
      destruct H as [[[n' v] [Hp E]] | [q [m [u [Hr [Hq E]]]]]];
        [left; exists v | right; exists q, u];
        cbn [fst snd] in E; injection E as <- ->; auto.
    Qed.

    Lemma coreResolution_embed : forall I S p,
        PackageFormula.PackageSet.In (embedPkg p) (coreResolution I S) <->
          PackageSet.In p S.
    Proof.
      intros I S [n v]; split.
      - intro H; apply coreResolution_at in H.
        destruct H as [[v' [Hp E]] | [q [u [_ [_ E]]]]];
          [injection E as <-; exact Hp | discriminate E].
      - intro Hp; apply mem_coreResolution; left; exists (n, v); auto.
    Qed.

    Lemma coreResolution_prov : forall I S m q u,
        PackageFormula.PackageSet.In (m, ReducedV.Prov q u)
          (coreResolution I S) <->
        ProvidesRel.In (q, (m, PVer u)) (inst_prov I) /\ PackageSet.In q S.
    Proof.
      intros I S m q u; split.
      - intro H; apply coreResolution_at in H.
        destruct H as [[v [_ E]] | [q' [u' [Hr [Hq E]]]]];
          [discriminate E | injection E as <- <-; auto].
      - intros [Hr Hq]; apply mem_coreResolution; right.
        exists q, m, u; auto.
    Qed.

    Lemma mem_reduceDeps : forall I p psi,
        PackageFormula.DependencyRel.In (p, psi) (reduceDeps I) <->
        PackageFormula.PackageSet.In p (reduceReal I) /\
          PackageFormulaSet.In psi (dependees I p).
    Proof.
      intros I p psi; unfold reduceDeps; rewrite SOqd.mem_unionMap.
      split.
      - intros [q [Hq Hf]]; unfold PackageFormula.depEdges in Hf.
        apply PackageFormula.SOfd.mem_map in Hf; mem_destruct; auto.
      - intros [Hp Hf]; exists p; split; [exact Hp |].
        unfold PackageFormula.depEdges; apply PackageFormula.SOfd.mem_map;
          exists psi; split;
          [exact Hf | reflexivity].
    Qed.

    Lemma satisfies_disjFold : forall S' l (base : PackageFormula.Formula),
        PackageFormula.Satisfies S'
          (fold_right
             (fun q psi =>
                PackageFormula.FDisj
                  (PackageFormula.FAtom (fst q)
                     (PackageFormula.VSet.singleton (ReducedV.Orig (snd q))))
                  psi)
             base l) <->
        PackageFormula.Satisfies S' base \/
        (exists q, List.In q l /\ PackageFormula.PackageSet.In (embedPkg q) S').
    Proof.
      intros S' l base; induction l as [| q l IH]; cbn.
      - split; [intro H; left; exact H | intros [H | [q [[] _]]]; exact H].
      - rewrite IH; split.
        + intros [[w [Hw Hm]] | H].
          * apply PackageFormula.VSet.singleton_spec in Hw; subst w.
            right; exists q; auto.
          * destruct H as [H | [q0 [Hq0 Hm]]]; [left; exact H |].
            right; exists q0; auto.
        + intros [H | [q0 [[<- | Hq0] Hm]]].
          * right; left; exact H.
          * left; exists (ReducedV.Orig (snd q)); split;
              [apply PackageFormula.VSet.singleton_spec;
                reflexivity | exact Hm].
          * right; right; exists q0; auto.
    Qed.

    Lemma satisfies_encPos : forall I S' n zeta,
        PackageFormula.Satisfies S' (encPos I n zeta) <->
        (exists v, PackageFormula.VSet.In v (versionsAt I n zeta) /\
           PackageFormula.PackageSet.In (n, v) S') \/
        (bareMatch zeta = true /\
         exists q, PackageSet.In q (bareProvSet I n) /\
           PackageFormula.PackageSet.In (embedPkg q) S').
    Proof.
      intros I S' n zeta; unfold encPos.
      destruct (bareMatch zeta) eqn:Ea.
      - rewrite satisfies_disjFold; cbn.
        unfold bareProvL; split.
        + intros [[w [Hw Hm]] | [q [Hq Hm]]]; [left; eauto |].
          apply SOpp.elements_in in Hq; right; split; [reflexivity |].
          eauto.
        + intros [[w [Hw Hm]] | [_ [q [Hq Hm]]]]; [left; eauto |].
          right; exists q; split; [| exact Hm].
          apply SOpp.elements_in; exact Hq.
      - cbn; split.
        + intros [w [Hw Hm]]; left; eauto.
        + intros [[w [Hw Hm]] | [Hany _]]; [eauto | congruence].
    Qed.

    Lemma satisfies_encReq : forall I S' n zeta,
        PackageFormula.Satisfies S' (encReq I n zeta) <->
        (exists v, PackageFormula.VSet.In v (versionsAt I n zeta) /\
           PackageFormula.PackageSet.In (n, v) S') \/
        (bareMatch zeta = true /\
         exists q, PackageSet.In q (bareProvSet I n) /\
           selectableb I q = true /\
           PackageFormula.PackageSet.In (embedPkg q) S').
    Proof.
      intros I S' n zeta; unfold encReq; cbv zeta.
      destruct (bareMatch zeta) eqn:Ea.
      - rewrite satisfies_disjFold; cbn [PackageFormula.Satisfies].
        apply or_iff_compat_l; split.
        + intros [q [Hq Hm]]; apply filter_In in Hq; destruct Hq as [Hq Hs].
          split; [reflexivity |]; exists q.
          split; [apply SOpp.elements_in; exact Hq | split; assumption].
        + intros [_ [q [Hq [Hs Hm]]]]; exists q; split; [| exact Hm].
          apply filter_In; split; [apply SOpp.elements_in; exact Hq | exact Hs].
      - cbn [PackageFormula.Satisfies]; split; [intro H; left; exact H |].
        intros [H | [Hany _]]; [exact H | discriminate Hany].
    Qed.

    Lemma hasPriorityb_spec : forall I q,
        hasPriorityb I q = true <-> HasPriority I q.
    Proof.
      intros I q; unfold hasPriorityb, HasPriority;
        rewrite PriorityRel.exists_spec'.
      split.
      - intros [[q' prio] [Hin Hb]]; cbn in Hb.
        apply Bool.andb_true_iff in Hb; destruct Hb as [Hq Hprio].
        apply PackageEqb.eqb_true_iff in Hq; subst q'.
        exists prio; split; [exact Hin |].
        intro Hprio0; subst prio; discriminate Hprio.
      - intros [prio [Hin Hprio]]; exists (q, prio); split; [exact Hin | cbn].
        rewrite (proj2 (PackageEqb.eqb_true_iff q q) eq_refl).
        destruct prio; [contradiction | reflexivity].
    Qed.

    Lemma selectableb_spec : forall I q,
        selectableb I q = true <-> Selectable I q.
    Proof.
      intros I [m w]; unfold selectableb, Selectable.
      rewrite Bool.orb_true_iff, hasPriorityb_spec.
      apply or_iff_compat_l.
      unfold rootNamesb, rootFibre; rewrite DependencyRel.exists_spec'; split.
      - intros [[p [[m' zeta] | [m' zeta]]] [Hd Hb]]; cbn in Hb;
          [| discriminate].
        apply NEqb.eqb_true_iff in Hb; subst m'.
        apply DependencyRelFibred.mem_tailFibre in Hd; destruct Hd as [Hd ->].
        exists zeta; exact Hd.
      - intros [zeta Hd]; exists (inst_root I, DPos (m, zeta)); split.
        + apply DependencyRelFibred.mem_tailFibre; split;
            [exact Hd | reflexivity].
        + cbn; apply NEqb.eqb_true_iff; reflexivity.
    Qed.

    Lemma satisfies_negFold : forall I S' l (base : PackageFormula.Formula),
        PackageFormula.Satisfies S'
          (fold_right
             (fun d psi => PackageFormula.FDisj
               (PackageFormula.FNeg (encCond I d)) psi)
             base l) <->
        (exists d, List.In d l /\
          ~ PackageFormula.Satisfies S' (encCond I d)) \/
        PackageFormula.Satisfies S' base.
    Proof.
      intros I S' l base; induction l as [| d l IH]; cbn.
      - split; [intro H; right; exact H | intros [[d [[] _]] | H]; exact H].
      - rewrite IH; split.
        + intros [Hn | [[d0 [Hd0 Hn]] | Hb]].
          * left; exists d; auto.
          * left; exists d0; auto.
          * right; exact Hb.
        + intros [[d0 [[<- | Hd0] Hn]] | Hb].
          * left; exact Hn.
          * right; left; exists d0; auto.
          * right; right; exact Hb.
    Qed.

    Lemma satisfies_installIfForm : forall I S' n v B,
        PackageFormula.Satisfies S' (installIfForm I (n, v) B) <->
        (exists d, ConditionSet.In d (condRest B) /\
           ~ PackageFormula.Satisfies S' (encCond I d)) \/
        PackageFormula.Satisfies S' (encPos I n CAny).
    Proof.
      intros I S' n v B; unfold installIfForm.
      rewrite satisfies_negFold.
      split; intros [[d [Hd Hn]] | Hb];
        try (right; exact Hb); left; exists d;
        (split; [| exact Hn]); apply LeastDesignation.in_elements; exact Hd.
    Qed.

    Lemma embed_reduceReal : forall I p,
        PackageFormula.PackageSet.In (embedPkg p) (reduceReal I) ->
        PackageSet.In p (inst_real I).
    Proof.
      intros I p H.
      rewrite reduceReal_coreResolution, coreResolution_embed in H; exact H.
    Qed.

    Lemma prov_selected : forall I S' m q u,
        PackageFormula.IsResolution (reduce I) S' ->
        PackageFormula.PackageSet.In (m, ReducedV.Prov q u) S' ->
        ProvidesRel.In (q, (m, PVer u)) (inst_prov I) /\
        PackageFormula.PackageSet.In (embedPkg q) S'.
    Proof.
      unfold reduce.
      intros I S' m q u [Hsub Hroot Hclo Huniq] Hm.
      cbn [PackageFormula.inst_real PackageFormula.inst_deps
           PackageFormula.inst_root] in Hsub, Hroot, Hclo.
      assert (Ht := Hsub _ Hm).
      rewrite reduceReal_coreResolution, coreResolution_prov in Ht.
      split; [exact (proj1 Ht) |].
      assert (Hf : PackageFormulaSet.In
                     (PackageFormula.FAtom (fst q)
                        (PackageFormula.VSet.singleton (ReducedV.Orig (snd q))))
                     (dependees I (m, ReducedV.Prov q u))).
      { cbn [dependees]; apply PackageFormulaSet.singleton_spec; reflexivity. }
      assert (Hd : PackageFormula.DependencyRel.In
                     ((m, ReducedV.Prov q u),
                      PackageFormula.FAtom (fst q)
                        (PackageFormula.VSet.singleton (ReducedV.Orig (snd q))))
                     (reduceDeps I)).
      { apply mem_reduceDeps; split; [apply Hsub; exact Hm | exact Hf]. }
      assert (Hs := Hclo _ Hm _ Hd).
      destruct Hs as [w [Hw HwS]].
      apply PackageFormula.VSet.singleton_spec in Hw; subst w.
      destruct q as [n v]; exact HwS.
    Qed.

    Lemma reg_edge : forall I S' p m u,
        PackageFormula.IsResolution (reduce I) S' ->
        PackageFormula.PackageSet.In (embedPkg p) S' ->
        ProvidesRel.In (p, (m, PVer u)) (inst_prov I) ->
        PackageFormula.PackageSet.In (m, ReducedV.Prov p u) S'.
    Proof.
      unfold reduce.
      intros I S' [n v] m u [Hsub Hroot Hclo Huniq] HpS Hprov.
      cbn [PackageFormula.inst_real PackageFormula.inst_deps
           PackageFormula.inst_root] in Hsub, Hroot, Hclo.
      assert (Hf : PackageFormulaSet.In
                     (PackageFormula.FAtom m
                        (PackageFormula.VSet.singleton
                         (ReducedV.Prov (n, v) u)))
                     (dependees I (embedPkg (n, v)))).
      { cbn [dependees embedPkg fst snd];
          apply PackageFormulaSet.union_spec; right.
        apply PackageFormulaSet.union_spec; left.
        apply SOrf.mem_map.
        exists ((n, v), (m, PVer u)); split; [| reflexivity].
        apply ProvidesRelFibred.mem_tailFibre; split;
          [exact Hprov | reflexivity]. }
      assert (Hd : PackageFormula.DependencyRel.In
                     (embedPkg (n, v),
                      PackageFormula.FAtom m
                        (PackageFormula.VSet.singleton
                         (ReducedV.Prov (n, v) u)))
                     (reduceDeps I)).
      { apply mem_reduceDeps; split; [apply Hsub; exact HpS | exact Hf]. }
      assert (Hs := Hclo _ HpS _ Hd).
      destruct Hs as [w [Hw HwS]].
      apply PackageFormula.VSet.singleton_spec in Hw; subst w; exact HwS.
    Qed.

    Definition Closed (I : Inst) (S' : PackageFormula.PackageSet.t) : Prop :=
      PackageFormula.PackageSet.Subset S' (reduceReal I) /\
      (forall m q u,
          PackageFormula.PackageSet.In (m, ReducedV.Prov q u) S' ->
          PackageFormula.PackageSet.In (embedPkg q) S') /\
      (forall q m u,
          PackageFormula.PackageSet.In (embedPkg q) S' ->
          ProvidesRel.In (q, (m, PVer u)) (inst_prov I) ->
          PackageFormula.PackageSet.In (m, ReducedV.Prov q u) S').

    Lemma resolution_closed : forall I S',
        PackageFormula.IsResolution (reduce I) S' -> Closed I S'.
    Proof.
      intros I S' Hres; split; [exact (PackageFormula.res_subset _ _ Hres) |].
      split.
      - intros m q u Hm; exact (proj2 (prov_selected _ _ _ _ _ Hres Hm)).
      - intros q m u Hq Hp; exact (reg_edge _ _ _ _ _ Hres Hq Hp).
    Qed.

    Lemma base_decode : forall I S' n zeta,
        Closed I S' ->
        ((exists w, PackageFormula.VSet.In w (versionsAt I n zeta) /\
            PackageFormula.PackageSet.In (n, w) S') <->
         (exists v, PackageSet.In (n, v) (alpineResolution S') /\
            constrMatch zeta v = true) \/
         (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
            PackageSet.In q (alpineResolution S') /\
              constrMatch zeta u = true)).
    Proof.
      intros I S' n zeta [Hsub [Hps Hre]].
      split.
      - intros [w [Hw Hm]].
        apply mem_versionsAt in Hw.
        destruct Hw as
          [[v [Hrep [Hc ->]]] | [q [u [Hprov [Hrep [Hc ->]]]]]].
        + left; exists v; split; [| exact Hc].
          apply mem_alpineResolution; exact Hm.
        + right; exists q, u.
          assert (HqS' := Hps _ _ _ Hm).
          repeat split; try assumption.
          apply mem_alpineResolution; exact HqS'.
      - intros [[v [HvS Hc]] | [q [u [Hprov [HqS Hc]]]]].
        + apply mem_alpineResolution in HvS.
          exists (ReducedV.Orig v); split; [| exact HvS].
          apply mem_versionsAt; left; exists v.
          repeat split; try assumption.
          exact (embed_reduceReal _ _ (Hsub _ HvS)).
        + apply mem_alpineResolution in HqS.
          exists (ReducedV.Prov q u); split.
          * apply mem_versionsAt; right; exists q, u.
            repeat split; try assumption.
            exact (embed_reduceReal _ _ (Hsub _ HqS)).
          * exact (Hre _ _ _ HqS Hprov).
    Qed.

    Lemma match_decode : forall I S' n zeta,
        Closed I S' ->
        (PackageFormula.Satisfies S' (encPos I n zeta) <->
         Match I (alpineResolution S') n zeta).
    Proof.
      intros I S' n zeta Hcl.
      assert (Hsub := proj1 Hcl).
      rewrite satisfies_encPos, (base_decode I S' n zeta Hcl).
      unfold Match; rewrite or_assoc.
      apply or_iff_compat_l, or_iff_compat_l, and_iff_compat_l; split.
      - intros [q [Hq Hm]]; apply mem_bareProvSet in Hq.
        exists q; split; [exact (proj1 Hq) |].
        apply mem_alpineResolution; exact Hm.
      - intros [q [Hp HqS]]; exists q.
        apply mem_alpineResolution in HqS; split; [| exact HqS].
        apply mem_bareProvSet; split;
          [exact Hp | exact (embed_reduceReal _ _ (Hsub _ HqS))].
    Qed.

    Lemma req_decode : forall I S' n zeta,
        PackageFormula.IsResolution (reduce I) S' ->
        (PackageFormula.Satisfies S' (encReq I n zeta) <->
         Req I (alpineResolution S') n zeta).
    Proof.
      unfold reduce.
      intros I S' n zeta Hres.
      assert (Hsub := PackageFormula.res_subset _ _ Hres).
      cbn [PackageFormula.inst_real] in Hsub.
      rewrite satisfies_encReq,
        (base_decode I S' n zeta (resolution_closed _ _ Hres)).
      unfold Req; rewrite or_assoc.
      apply or_iff_compat_l, or_iff_compat_l, and_iff_compat_l; split.
      - intros [q [Hq [Hs Hm]]]; apply mem_bareProvSet in Hq.
        exists q; split; [exact (proj1 Hq) |].
        split; [apply mem_alpineResolution; exact Hm |].
        apply selectableb_spec; exact Hs.
      - intros [q [Hp [HqS Ha]]]; exists q.
        apply mem_alpineResolution in HqS.
        split; [apply mem_bareProvSet; split;
                [exact Hp | exact (embed_reduceReal _ _ (Hsub _ HqS))] |].
        split; [apply selectableb_spec; exact Ha | exact HqS].
    Qed.

    Lemma cond_decode : forall I S' d,
        PackageFormula.IsResolution (reduce I) S' ->
        (PackageFormula.Satisfies S' (encCond I d) <->
         MatchCond I (alpineResolution S') d).
    Proof.
      unfold reduce.
      intros I S' [[n zeta] | [n zeta]] Hres;
        cbn [encCond MatchCond PackageFormula.Satisfies];
        rewrite (match_decode I S' n zeta (resolution_closed _ _ Hres));
        reflexivity.
    Qed.

    Lemma fromb_embed : forall p q,
        fromb p (fst q) (ReducedV.Orig (snd q)) = PackageEqb.eqb q p.
    Proof. intros p [m v]; reflexivity. Qed.

    Lemma mem_versionsAtExcept : forall I p n zeta w,
        PackageFormula.VSet.In w (versionsAtExcept I p n zeta) <->
        PackageFormula.VSet.In w (versionsAt I n zeta) /\ fromb p n w = false.
    Proof.
      intros I p n zeta w; unfold versionsAtExcept.
      rewrite PackageFormula.VSet.filter_spec', Bool.negb_true_iff.
      reflexivity.
    Qed.

    Definition exceptPkgs (p : Package.t) (S' : PackageFormula.PackageSet.t)
        : PackageFormula.PackageSet.t :=
      PackageFormula.PackageSet.filter (fun '(m, w) => negb (fromb p m w)) S'.

    Lemma mem_exceptPkgs : forall p S' m w,
        PackageFormula.PackageSet.In (m, w) (exceptPkgs p S') <->
        PackageFormula.PackageSet.In (m, w) S' /\ fromb p m w = false.
    Proof.
      intros p S' m w; unfold exceptPkgs.
      rewrite PackageFormula.PackageSet.filter_spec', Bool.negb_true_iff.
      reflexivity.
    Qed.

    Lemma satisfies_encPosExcept : forall I S' p n zeta,
        PackageFormula.Satisfies S' (encPosExcept I p n zeta) <->
        PackageFormula.Satisfies (exceptPkgs p S') (encPos I n zeta).
    Proof.
      intros I S' p n zeta; rewrite satisfies_encPos; unfold encPosExcept.
      assert (Hbase :
        PackageFormula.Satisfies S'
          (PackageFormula.FAtom n (versionsAtExcept I p n zeta)) <->
        exists v, PackageFormula.VSet.In v (versionsAt I n zeta) /\
          PackageFormula.PackageSet.In (n, v) (exceptPkgs p S')).
      { cbn [PackageFormula.Satisfies]; split.
        - intros [w [Hw Hm]]; apply mem_versionsAtExcept in Hw.
          exists w; split; [exact (proj1 Hw) |].
          apply mem_exceptPkgs; split; [exact Hm | exact (proj2 Hw)].
        - intros [w [Hw Hm]]; apply mem_exceptPkgs in Hm.
          exists w; split; [| exact (proj1 Hm)].
          apply mem_versionsAtExcept; split; [exact Hw | exact (proj2 Hm)]. }
      destruct (bareMatch zeta) eqn:Ea.
      - rewrite satisfies_disjFold, Hbase; apply or_iff_compat_l.
        unfold bareProvL; split.
        + intros [q [Hq Hm]]; apply filter_In in Hq; destruct Hq as [Hq Hn].
          apply Bool.negb_true_iff in Hn.
          split; [reflexivity |]; exists q.
          split; [apply SOpp.elements_in; exact Hq |].
          destruct q as [m v]; apply mem_exceptPkgs.
          split; [exact Hm | rewrite fromb_embed; exact Hn].
        + intros [_ [q [Hq Hm]]]; destruct q as [m v].
          apply mem_exceptPkgs in Hm; rewrite fromb_embed in Hm.
          exists (m, v); split; [| exact (proj1 Hm)].
          apply filter_In; split; [apply SOpp.elements_in; exact Hq |].
          apply Bool.negb_true_iff; exact (proj2 Hm).
      - rewrite Hbase; split; [intro H; left; exact H |].
        intros [H | [Hany _]]; [exact H | discriminate Hany].
    Qed.

    Lemma exceptPkgs_closed : forall I S' p,
        Closed I S' -> Closed I (exceptPkgs p S').
    Proof.
      intros I S' p [Hsub [Hps Hre]]; split; [| split].
      - intros [m w] Hm; apply mem_exceptPkgs in Hm; exact (Hsub _ (proj1 Hm)).
      - intros m q u Hm; apply mem_exceptPkgs in Hm; destruct Hm as [Hm Hf].
        destruct q as [n v]; apply mem_exceptPkgs.
        split; [exact (Hps _ _ _ Hm) | rewrite fromb_embed; exact Hf].
      - intros [n v] m u Hq Hp; apply mem_exceptPkgs in Hq.
        destruct Hq as [Hq Hf]; rewrite fromb_embed in Hf.
        apply mem_exceptPkgs; split; [exact (Hre _ _ _ Hq Hp) | exact Hf].
    Qed.

    Lemma alpineResolution_except : forall p S',
        alpineResolution (exceptPkgs p S') =
        PackageSet.remove p (alpineResolution S').
    Proof.
      intros p S'; apply PackageSet.ext; intros [m v].
      rewrite PackageSet.remove_spec, !mem_alpineResolution.
      unfold embedPkg; cbn [fst snd]; rewrite mem_exceptPkgs.
      cbn [fromb]; rewrite PackageEqb.eqb_false_iff; reflexivity.
    Qed.

    Lemma exceptPkgs_coreResolution : forall I S p,
        exceptPkgs p (coreResolution I S) =
        coreResolution I (PackageSet.remove p S).
    Proof.
      intros I S p; apply PackageFormula.PackageSet.ext; intros [m w].
      rewrite mem_exceptPkgs.
      destruct w as [v | q u]; cbn [fromb];
        rewrite PackageEqb.eqb_false_iff.
      - change (m, ReducedV.Orig v) with (embedPkg (m, v)).
        rewrite !coreResolution_embed, PackageSet.remove_spec; reflexivity.
      - rewrite !coreResolution_prov, PackageSet.remove_spec; tauto.
    Qed.

    Lemma bare_excludes : forall I S' q m w,
        PackageFormula.IsResolution (reduce I) S' ->
        PackageFormula.PackageSet.In (embedPkg q) S' ->
        ProvidesRel.In (q, (m, PBare)) (inst_prov I) ->
        PackageFormula.VSet.In w (versions I m) ->
        ~ PackageFormula.PackageSet.In (m, w) S'.
    Proof.
      unfold reduce.
      intros I S' [qn qv] m w [Hsub Hroot Hclo Huniq] HqS Hq Hw HwS.
      cbn [PackageFormula.inst_real PackageFormula.inst_deps] in Hsub, Hclo.
      assert (Hf : PackageFormulaSet.In
                     (PackageFormula.FNeg
                        (PackageFormula.FAtom m (versions I m)))
                     (dependees I (embedPkg (qn, qv)))).
      { cbn [dependees embedPkg fst snd];
          apply PackageFormulaSet.union_spec; right.
        apply PackageFormulaSet.union_spec; left.
        apply SOrf.mem_map.
        exists ((qn, qv), (m, PBare)); split; [| reflexivity].
        apply ProvidesRelFibred.mem_tailFibre; split;
          [exact Hq | reflexivity]. }
      assert (Hdep : PackageFormula.DependencyRel.In
                       (embedPkg (qn, qv),
                        PackageFormula.FNeg
                          (PackageFormula.FAtom m (versions I m)))
                       (reduceDeps I)).
      { apply mem_reduceDeps; split; [apply Hsub; exact HqS | exact Hf]. }
      apply (Hclo _ HqS _ Hdep); cbn [PackageFormula.Satisfies].
      exists w; split; assumption.
    Qed.

    Lemma claims_version : forall I S' n p,
        PackageFormula.IsResolution (reduce I) S' ->
        PackageFormula.PackageSet.In (embedPkg p) S' ->
        Claims I n p ->
        exists w, PackageFormula.VSet.In w (versions I n) /\
          PackageFormula.PackageSet.In (n, w) S'.
    Proof.
      intros I S' n [pn pv] Hres HpS Hp.
      assert (Hreal : PackageSet.In (pn, pv) (inst_real I)).
      { apply embed_reduceReal, (PackageFormula.res_subset _ _ Hres).
        exact HpS. }
      unfold versions; destruct Hp as [-> | [u Hprov]].
      - exists (ReducedV.Orig pv); split; [| exact HpS].
        apply mem_versionsAt; left; exists pv.
        split; [exact Hreal | split; reflexivity].
      - exists (ReducedV.Prov (pn, pv) u); split.
        + apply mem_versionsAt; right; exists (pn, pv), u.
          split; [exact Hprov | split; [exact Hreal | split; reflexivity]].
        + exact (reg_edge _ _ _ _ _ Hres HpS Hprov).
    Qed.

    Definition WfInstallIf (I : Inst) : Prop :=
      forall p B, InstallIfRuleRel.In (p, B) (inst_installIf I) ->
      exists a, ConditionSet.In (DPos a) B.

    Theorem alpine_soundness : forall I S,
        WfInstallIf I ->
        PackageFormula.IsResolution (reduce I) S ->
        IsResolution I (alpineResolution S).
    Proof.
      unfold reduce.
      intros I S Hwf Hres.
      assert (Hres' := Hres); destruct Hres' as [Hsub Hroot Hclo Huniq].
      cbn [PackageFormula.inst_real PackageFormula.inst_deps
           PackageFormula.inst_root] in Hsub, Hroot, Hclo.
      constructor.
      - intros p Hp; apply mem_alpineResolution in Hp.
        exact (embed_reduceReal _ _ (Hsub _ Hp)).
      - apply mem_alpineResolution; exact Hroot.
      - intros p d Hp Hdep0; apply mem_alpineResolution in Hp.
        destruct p as [n v].
        assert (Hf : PackageFormulaSet.In (encDep I (n, v) d)
                       (dependees I (embedPkg (n, v)))).
        { cbn [dependees embedPkg fst snd];
            apply PackageFormulaSet.union_spec; left.
          apply SOdf.mem_map; exists ((n, v), d); split; [| reflexivity].
          apply DependencyRelFibred.mem_tailFibre; split;
            [exact Hdep0 | reflexivity]. }
        assert (Hdep :
          PackageFormula.DependencyRel.In (embedPkg (n, v), encDep I (n, v) d)
                         (reduceDeps I)).
        { apply mem_reduceDeps; split; [apply Hsub; exact Hp | exact Hf]. }
        assert (Hs := Hclo _ Hp _ Hdep).
        destruct d as [[m zeta] | [m zeta]]; cbn [MatchDep].
        + exact (proj1 (req_decode _ _ _ _ Hres) Hs).
        + intro HM; cbn [encDep PackageFormula.Satisfies] in Hs; apply Hs.
          apply satisfies_encPosExcept, match_decode;
            [exact (exceptPkgs_closed _ _ _ (resolution_closed _ _ Hres)) |].
          rewrite alpineResolution_except; exact HM.
      - intros m p q HpS HqS Hp [Hq | Hq];
          apply mem_alpineResolution in HpS, HqS; [| exfalso].
        2:{
          destruct (claims_version _ _ _ _ Hres HpS Hp) as [w [Hw HwS]].
          exact (bare_excludes _ _ _ _ _ Hres HqS Hq Hw HwS). }
        assert (Hwp : exists w,
                   PackageFormula.PackageSet.In (m, w) S /\
                   ((exists v, p = (m, v) /\ w = ReducedV.Orig v) \/
                    (exists u, w = ReducedV.Prov p u))).
        { destruct p as [n v]; destruct Hp as [Hp | [u Hprovp]].
          - subst n.
            exists (ReducedV.Orig v); split; [exact HpS |].
            left; exists v; split; reflexivity.
          - exists (ReducedV.Prov (n, v) u); split.
            + exact (reg_edge _ _ _ _ _ Hres HpS Hprovp).
            + right; exists u; reflexivity. }
        assert (Hwq : exists w,
                   PackageFormula.PackageSet.In (m, w) S /\
                   ((exists v, q = (m, v) /\ w = ReducedV.Orig v) \/
                    (exists u, w = ReducedV.Prov q u))).
        { destruct q as [n v]; destruct Hq as [Hq | [u Hprovq]].
          - subst n.
            exists (ReducedV.Orig v); split; [exact HqS |].
            left; exists v; split; reflexivity.
          - exists (ReducedV.Prov (n, v) u); split.
            + exact (reg_edge _ _ _ _ _ Hres HqS Hprovq).
            + right; exists u; reflexivity. }
        destruct Hwp as [w [HwS Hshp]], Hwq as [w' [Hw'S Hshq]].
        assert (Hew : w = w') by exact (Huniq _ _ _ HwS Hw'S).
        subst w'.
        destruct Hshp as [[v [-> ->]] | [u ->]],
            Hshq as [[v' [-> He]] | [u' He]];
          try discriminate He.
        + injection He as <-; reflexivity.
        + injection He as <- _; reflexivity.
      - intros n v t HvS Hp; apply mem_alpineResolution in HvS.
        destruct t as [u |].
        + assert (Hu := reg_edge _ _ _ _ _ Hres HvS Hp).
          discriminate (Huniq _ _ _ HvS Hu).
        + apply (bare_excludes _ _ _ _ (ReducedV.Orig v) Hres HvS Hp);
            [| exact HvS].
          unfold versions; apply mem_versionsAt; left; exists v.
          split; [exact (embed_reduceReal _ _ (Hsub _ HvS)) |].
          split; reflexivity.
      - intros n p t t' HpS Ht Ht'; apply mem_alpineResolution in HpS.
        assert (Hreal := embed_reduceReal _ _ (Hsub _ HpS)).
        assert (Hb : forall u, ProvidesRel.In (p, (n, PVer u)) (inst_prov I) ->
                       ProvidesRel.In (p, (n, PBare)) (inst_prov I) -> False).
        { intros u Hu Hbare.
          apply (bare_excludes _ _ _ _ (ReducedV.Prov p u) Hres HpS Hbare).
          - unfold versions; apply mem_versionsAt; right; exists p, u.
            split; [exact Hu | split; [exact Hreal | split; reflexivity]].
          - exact (reg_edge _ _ _ _ _ Hres HpS Hu). }
        destruct t as [u |], t' as [u' |].
        + assert (E := Huniq _ _ _ (reg_edge _ _ _ _ _ Hres HpS Ht)
                         (reg_edge _ _ _ _ _ Hres HpS Ht')).
          injection E as ->; reflexivity.
        + destruct (Hb u Ht Ht').
        + destruct (Hb u' Ht' Ht).
        + reflexivity.
      - intros n v B Hrule Hc; set (p := (n, v)) in *.
        destruct (Designation.designation_spec B (Hwf _ _ Hrule))
          as [[m zeta] [Hdes Hin]].
        assert (HM := Hc _ Hin); cbn [MatchCond] in HM.
        apply (match_attachAt I (alpineResolution S) m zeta) in HM.
        destruct HM as [q [HqS Hatt]].
        apply mem_alpineResolution in HqS.
        assert (Hfib : InstallIfRuleRel.In (p, B) (installIfFibre I q)).
        { apply mem_installIfFibre; split; [exact Hrule |].
          unfold attachDesignation; rewrite Hdes; exact Hatt. }
        assert (Hf : PackageFormulaSet.In (installIfForm I p B)
                       (dependees I (embedPkg q))).
        { destruct q as [m' u]; cbn [dependees embedPkg fst snd].
          apply PackageFormulaSet.union_spec; right;
            apply PackageFormulaSet.union_spec; right.
          apply SOtf.mem_map; exists (p, B); split;
            [exact Hfib | reflexivity]. }
        assert (Hdep :
          PackageFormula.DependencyRel.In (embedPkg q, installIfForm I p B)
                         (reduceDeps I)).
        { apply mem_reduceDeps; split; [apply Hsub; exact HqS | exact Hf]. }
        assert (Hs := Hclo _ HqS _ Hdep).
        apply satisfies_installIfForm in Hs.
        destruct Hs as [[d [Hdr Hn]] | Hb].
        + exfalso; apply Hn.
          apply (proj2 (cond_decode _ _ _ Hres)).
          exact (Hc _ (condRest_subset _ _ Hdr)).
        + exact (proj1 (match_decode _ _ _ _ (resolution_closed _ _ Hres)) Hb).
    Qed.

    Lemma base_coreResolution : forall I S n zeta,
        PackageSet.Subset S (inst_real I) ->
        ((exists w, PackageFormula.VSet.In w (versionsAt I n zeta) /\
            PackageFormula.PackageSet.In (n, w)
              (coreResolution I S)) <->
         (exists v, PackageSet.In (n, v) S /\ constrMatch zeta v = true) \/
         (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
            PackageSet.In q S /\ constrMatch zeta u = true)).
    Proof.
      intros I S n zeta Hsub; split.
      - intros [w [Hw Hm]]; apply mem_versionsAt in Hw.
        destruct Hw as [[v [_ [Hc ->]]] | [q [u [_ [_ [Hc ->]]]]]].
        + apply (coreResolution_embed I S (n, v)) in Hm; left; eauto.
        + apply coreResolution_prov in Hm; destruct Hm as [Hprov Hq].
          right; exists q, u; auto.
      - intros [[v [HvS Hc]] | [q [u [Hprov [HqS Hc]]]]].
        + exists (ReducedV.Orig v); split.
          * apply mem_versionsAt; left; exists v.
            repeat split; try assumption.
            exact (Hsub _ HvS).
          * exact (proj2 (coreResolution_embed I S (n, v)) HvS).
        + exists (ReducedV.Prov q u); split.
          * apply mem_versionsAt; right; exists q, u.
            repeat split; try assumption.
            exact (Hsub _ HqS).
          * apply coreResolution_prov; split; assumption.
    Qed.

    Lemma match_coreResolution : forall I S n zeta,
        PackageSet.Subset S (inst_real I) ->
        (PackageFormula.Satisfies (coreResolution I S) (encPos I n zeta) <->
         Match I S n zeta).
    Proof.
      intros I S n zeta Hsub.
      rewrite satisfies_encPos, (base_coreResolution I S n zeta Hsub).
      unfold Match; rewrite or_assoc.
      apply or_iff_compat_l, or_iff_compat_l, and_iff_compat_l; split.
      - intros [q [Hq Hm]]; apply mem_bareProvSet in Hq.
        apply coreResolution_embed in Hm; exists q; split; [exact (proj1 Hq) |].
        exact Hm.
      - intros [q [Hp HqS]]; exists q; split;
          [apply mem_bareProvSet; split; [exact Hp | exact (Hsub _ HqS)]
          | apply coreResolution_embed; exact HqS].
    Qed.

    Lemma req_coreResolution : forall I S n zeta,
        PackageSet.Subset S (inst_real I) ->
        (PackageFormula.Satisfies (coreResolution I S) (encReq I n zeta) <->
         Req I S n zeta).
    Proof.
      intros I S n zeta Hsub.
      rewrite satisfies_encReq, (base_coreResolution I S n zeta Hsub).
      unfold Req; rewrite or_assoc.
      apply or_iff_compat_l, or_iff_compat_l, and_iff_compat_l; split.
      - intros [q [Hq [Hs Hm]]]; apply mem_bareProvSet in Hq.
        apply coreResolution_embed in Hm; exists q; split; [exact (proj1 Hq) |].
        split; [exact Hm | apply selectableb_spec; exact Hs].
      - intros [q [Hp [HqS Ha]]]; exists q.
        split;
          [apply mem_bareProvSet; split; [exact Hp | exact (Hsub _ HqS)] |].
        split; [apply selectableb_spec; exact Ha |].
        apply coreResolution_embed; exact HqS.
    Qed.

    Theorem alpine_completeness : forall I S,
        IsResolution I S ->
        PackageFormula.IsResolution (reduce I)
          (coreResolution I S).
    Proof.
      unfold reduce.
      intros I S Hres.
      destruct Hres as [Hsub Hrm Hd Hcu Hou Hpu Ht].
      assert (Hiff := fun n zeta => match_coreResolution I S n zeta Hsub).
      assert (Hreq := fun n zeta => req_coreResolution I S n zeta Hsub).
      assert (Hcond : forall d,
                 PackageFormula.Satisfies (coreResolution I S) (encCond I d) <->
                                MatchCond I S d).
      { intros [[n zeta] | [n zeta]];
          cbn [encCond MatchCond PackageFormula.Satisfies];
          rewrite (Hiff n zeta); reflexivity. }
      constructor;
        cbn [PackageFormula.inst_real PackageFormula.inst_deps
             PackageFormula.inst_root].
      - intros [n w] Hy.
        rewrite reduceReal_coreResolution; apply coreResolution_at in Hy.
        destruct Hy as [[v [Hv ->]] | [q [u [Hpr [Hq ->]]]]].
        + exact (proj2 (coreResolution_embed I _ (n, v)) (Hsub _ Hv)).
        + apply coreResolution_prov; split; [exact Hpr | exact (Hsub _ Hq)].
      - apply coreResolution_embed; exact Hrm.
      - intros p' Hp' psi Hdep.
        apply mem_reduceDeps in Hdep; destruct Hdep as [Hp'R Hpsi].
        apply mem_coreResolution in Hp'.
        destruct Hp' as [[p [Hp ->]] | [q [m [u [Hr [Hq ->]]]]]].
        + destruct p as [n0 v0].
          cbn [dependees embedPkg fst snd] in Hpsi.
          apply PackageFormulaSet.union_spec in Hpsi;
            destruct Hpsi as [Hpsi | Hpsi];
            [| apply PackageFormulaSet.union_spec in Hpsi;
              destruct Hpsi as [Hpsi | Hpsi]].
          * apply SOdf.mem_map in Hpsi; destruct Hpsi as [[p' d] [Hin ->]].
            apply DependencyRelFibred.mem_tailFibre in Hin.
            destruct Hin as [Hin ->].
            assert (Hmd := Hd _ _ Hp Hin).
            destruct d as [[m zeta] | [m zeta]]; cbn [MatchDep] in Hmd;
              cbn [encDep].
            -- apply Hreq; exact Hmd.
            -- cbn [PackageFormula.Satisfies]; intro Hs; apply Hmd.
               apply satisfies_encPosExcept in Hs.
               rewrite exceptPkgs_coreResolution in Hs.
               refine (proj1 (match_coreResolution I _ m zeta _) Hs).
               intros q Hq; apply PackageSet.remove_spec in Hq.
               exact (Hsub _ (proj1 Hq)).
          * apply SOrf.mem_map in Hpsi.
            destruct Hpsi as [[p' [m u]] [Hin ->]].
            apply ProvidesRelFibred.mem_tailFibre in Hin.
            destruct Hin as [Hin ->].
            destruct u as [u' |]; cbn [PackageFormula.Satisfies].
            -- exists (ReducedV.Prov (n0, v0) u'); split.
               ++ apply PackageFormula.VSet.singleton_spec; reflexivity.
               ++ apply coreResolution_prov; split; assumption.
            -- intros [w [_ Hm]]; apply coreResolution_at in Hm.
               destruct Hm as [[v [Hv ->]] | [[qn qv] [u [Hr [Hq ->]]]]].
               ++ assert (E := Hcu m (m, v) (n0, v0) Hv Hp (or_introl eq_refl)
                                 (or_intror Hin)).
                  injection E as -> ->; exact (Hou _ _ _ Hp Hin).
               ++ assert (E := Hcu m (qn, qv) (n0, v0) Hq Hp
                                 (or_intror (ex_intro _ u Hr)) (or_intror Hin)).
                  injection E as -> ->.
                  discriminate (Hpu _ _ _ _ Hp Hr Hin).
          * apply SOtf.mem_map in Hpsi.
            destruct Hpsi as [[[n' v'] B] [Hfib ->]].
            apply mem_installIfFibre in Hfib.
            destruct Hfib as [Ht0 Hatt]; unfold attachDesignation in Hatt.
            destruct (Designation.designation B) as [a |] eqn:Edes;
              [| discriminate].
            apply satisfies_installIfForm.
            destruct (ConditionSet.exists_
                        (fun d => negb
                          (PackageFormula.satisfiesb (coreResolution I S)
                                          (encCond I d)))
                        (condRest B)) eqn:Ee.
            -- apply ConditionSet.exists_spec' in Ee.
               destruct Ee as [d [Hd' Hnd]].
               apply Bool.negb_true_iff in Hnd.
               left; exists d; split; [exact Hd' |].
               intro Hs; apply PackageFormula.satisfiesb_iff in Hs; congruence.
            -- right; apply Hiff, (Ht n' v' B Ht0).
               intros d Hd'.
               destruct (DependencyAtomOT.eq_dec d (DPos a)) as [He | Hne].
               ++ subst d; destruct a as [m zeta]; cbn [MatchCond].
                  apply match_attachAt; exists (n0, v0).
                  split; [exact Hp | exact Hatt].
               ++ assert (Hr : ConditionSet.In d (condRest B)).
                  { unfold condRest; rewrite Edes.
                    apply ConditionSet.remove_spec; split;
                      [exact Hd' | exact Hne]. }
                  assert (Hbt : PackageFormula.satisfiesb (coreResolution I S)
                                  (encCond I d) = true).
                  { destruct (PackageFormula.satisfiesb (coreResolution I S)
                      (encCond I d))
                      eqn:Eb; [reflexivity |].
                    exfalso.
                    assert (Hex : ConditionSet.exists_
                                    (fun d' =>
                                       negb (PackageFormula.satisfiesb
                                         (coreResolution I S)
                                               (encCond I d')))
                                    (condRest B) = true).
                    { apply ConditionSet.exists_spec'; exists d; split;
                        [exact Hr | cbn; rewrite Eb; reflexivity]. }
                    congruence. }
                  apply Hcond; apply PackageFormula.satisfiesb_iff; exact Hbt.
        + cbn [dependees] in Hpsi.
          apply PackageFormulaSet.singleton_spec in Hpsi; subst psi.
          cbn [PackageFormula.Satisfies].
          exists (ReducedV.Orig (snd q)); split.
          * apply PackageFormula.VSet.singleton_spec; reflexivity.
          * exact (proj2 (coreResolution_embed I S q) Hq).
      - intros n w w' H1 H2.
        apply coreResolution_at in H1, H2.
        destruct H1 as [[v1 [Hv1 ->]] | [q1 [u1 [Hr1 [Hq1 ->]]]]],
            H2 as [[v2 [Hv2 ->]] | [q2 [u2 [Hr2 [Hq2 ->]]]]].
        + f_equal.
          assert (He : (n, v1) = (n, v2)).
          { apply (Hcu n (n, v1) (n, v2) Hv1 Hv2);
              [left | left; left]; reflexivity. }
          injection He as He; exact He.
        + exfalso.
          assert (He : (n, v1) = q2).
          { apply (Hcu n (n, v1) q2 Hv1 Hq2);
              [left; reflexivity
              | left; destruct q2; right; exists u2; exact Hr2]. }
          subst q2; exact (Hou _ _ _ Hv1 Hr2).
        + exfalso.
          assert (He : q1 = (n, v2)).
          { apply (Hcu n q1 (n, v2) Hq1 Hv2);
              [destruct q1; right; exists u1; exact Hr1
              | left; left; reflexivity]. }
          subst q1; exact (Hou _ _ _ Hv2 Hr1).
        + assert (He : q1 = q2).
          { apply (Hcu n q1 q2 Hq1 Hq2);
              [destruct q1; right; exists u1; exact Hr1
              | left; destruct q2; right; exists u2; exact Hr2]. }
          subst q2.
          assert (E := Hpu _ _ _ _ Hq1 Hr1 Hr2).
          injection E as ->; reflexivity.
    Qed.

    Module Locality.
      Lemma or_iff : forall A B C D : Prop,
          (A <-> C) -> (B <-> D) -> (A \/ B <-> C \/ D).
      Proof. tauto. Qed.

      Module NSet := PackageFormula.Reduction.NSet.
      Module SOdn := SetOps DependencyElt N DependencyRel NSet.
      Definition depName (d : Dep) : N.t :=
        match d with DPos (n, _) => n | DNeg (n, _) => n end.

      Definition atomNames (I : Inst) (p : Package.t) : NSet.t :=
        SOdn.map (fun '(_, d) => depName d)
          (DependencyRelFibred.tailFibre (inst_deps I) p).

      Definition provTouchb (I : Inst) (ms : NSet.t) (q : Package.t) : bool :=
        ProvidesRel.exists_
          (fun '(q', (m, _)) => andb (PackageEqb.eqb q' q) (NSet.mem m ms))
          (inst_prov I).

      Module PackageSetPreimage := Preimage Package PackageSet.
      Definition repoPreimage (I : Inst) (ms : NSet.t) : PackageSet.t :=
        PackageSetPreimage.preimage (fun p => p)
          (fun q => orb (NSet.mem (fst q) ms) (provTouchb I ms q))
          (inst_real I).

      Module ProvidesRelPreimage := Preimage ProvidesElt ProvidesRel.
      Definition provPreimage (I : Inst) (ms : NSet.t) : ProvidesRel.t :=
        ProvidesRelPreimage.preimage (fun '(_, (m, _)) => m)
          (fun m => NSet.mem m ms) (inst_prov I).

      Lemma mem_repoPreimage : forall I ms n v,
          PackageSet.In (n, v) (repoPreimage I ms) <->
          PackageSet.In (n, v) (inst_real I) /\
          (NSet.In n ms \/
           exists m u, ProvidesRel.In ((n, v), (m, u)) (inst_prov I) /\
             NSet.In m ms).
      Proof.
        intros I ms n v; unfold repoPreimage.
        rewrite PackageSetPreimage.mem_preimage, Bool.orb_true_iff.
        apply and_iff_compat_l.
        rewrite NSet.mem_spec; apply or_iff_compat_l.
        unfold provTouchb; rewrite ProvidesRel.exists_spec'.
        split.
        - intros [[q' [m u]] [Hr Hb]]; cbn in Hb.
          apply Bool.andb_true_iff in Hb; destruct Hb as [Hq Hm].
          apply PackageEqb.eqb_true_iff in Hq; subst q'.
          apply NSet.mem_spec in Hm; eauto.
        - intros [m [u [Hr Hm]]]; exists ((n, v), (m, u)); split;
            [exact Hr | cbv beta iota].
          rewrite (proj2 (PackageEqb.eqb_true_iff (n, v) (n, v)) eq_refl).
          rewrite (proj2 (NSet.mem_spec _ _) Hm); reflexivity.
      Qed.

      Lemma mem_provPreimage : forall I ms q m u,
          ProvidesRel.In (q, (m, u)) (provPreimage I ms) <->
          ProvidesRel.In (q, (m, u)) (inst_prov I) /\ NSet.In m ms.
      Proof.
        intros I ms q m u; unfold provPreimage.
        rewrite ProvidesRelPreimage.mem_preimage, NSet.mem_spec; cbn.
        reflexivity.
      Qed.

      Lemma encPos_agree : forall I I' n zeta,
          versionsAt I' n zeta = versionsAt I n zeta ->
          bareProvSet I' n = bareProvSet I n ->
          encPos I' n zeta = encPos I n zeta.
      Proof.
        intros I I' n zeta Hc Hu; unfold encPos, bareProvL.
        rewrite Hc, Hu; reflexivity.
      Qed.

      Definition prioOf (I : Inst) (qs : PackageSet.t) : PriorityRel.t :=
        PriorityRel.filter (fun '(q, _) => PackageSet.mem q qs) (inst_prio I).

      Lemma mem_prioOf : forall I qs q prio,
          PriorityRel.In (q, prio) (prioOf I qs) <->
          PriorityRel.In (q, prio) (inst_prio I) /\ PackageSet.In q qs.
      Proof.
        intros I qs q prio; unfold prioOf; rewrite PriorityRel.filter_spec'.
        cbn; rewrite PackageSet.mem_spec; reflexivity.
      Qed.

      Definition subInst (I : Inst) (ms : NSet.t) (D : DependencyRel.t)
          (Pi : ProvidesRel.t) (T : InstallIfRuleRel.t) : Inst :=
        {| inst_real := repoPreimage I ms
         ; inst_deps := D
         ; inst_prov := ProvidesRel.union Pi (provPreimage I ms)
         ; inst_installIf := T
         ; inst_prio := prioOf I (repoPreimage I ms)
         ; inst_root := inst_root I |}.

      Lemma versionsAt_subInst :
        forall I ms D Pi T n zeta,
          NSet.In n ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          versionsAt (subInst I ms D Pi T) n zeta =
          versionsAt I n zeta.
      Proof.
        intros I ms D Pi T n zeta Hn HPi.
        apply PackageFormula.VSet.ext; intro w.
        rewrite !mem_versionsAt; cbn [subInst inst_real inst_prov].
        split.
        - intros [[v [Hrep [Hc ->]]] | [[m w'] [u [Hprov [Hrep [Hc ->]]]]]].
          + apply mem_repoPreimage in Hrep; destruct Hrep as [Hrep _].
            left; eauto.
          + apply ProvidesRel.union_spec in Hprov.
            assert (Hprov' :
              ProvidesRel.In ((m, w'), (n, PVer u)) (inst_prov I)).
            { destruct Hprov as [Hprov | Hprov]; [exact (HPi _ Hprov) |].
              apply mem_provPreimage in Hprov; exact (proj1 Hprov). }
            apply mem_repoPreimage in Hrep; destruct Hrep as [Hrep _].
            right; exists (m, w'), u; auto.
        - intros [[v [Hrep [Hc ->]]] | [[m w'] [u [Hprov [Hrep [Hc ->]]]]]].
          + left; exists v; repeat split; try assumption.
            apply mem_repoPreimage; split; [exact Hrep |].
            left; exact Hn.
          + right; exists (m, w'), u; repeat split; try assumption.
            * apply ProvidesRel.union_spec; right.
              apply mem_provPreimage; split; [exact Hprov | exact Hn].
            * apply mem_repoPreimage; split; [exact Hrep |].
              right; exists n, (PVer u); split; assumption.
      Qed.

      Lemma bareProvSet_subInst : forall I ms D Pi T n,
          NSet.In n ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          bareProvSet (subInst I ms D Pi T) n =
          bareProvSet I n.
      Proof.
        intros I ms D Pi T n Hn HPi.
        apply PackageSet.ext; intros [m w].
        rewrite !mem_bareProvSet; cbn [subInst inst_real inst_prov].
        split.
        - intros [Hprov Hrep].
          apply ProvidesRel.union_spec in Hprov.
          assert (Hprov' : ProvidesRel.In ((m, w), (n, PBare)) (inst_prov I)).
          { destruct Hprov as [Hprov | Hprov]; [exact (HPi _ Hprov) |].
            apply mem_provPreimage in Hprov; exact (proj1 Hprov). }
          apply mem_repoPreimage in Hrep; destruct Hrep as [Hrep _].
          split; assumption.
        - intros [Hprov Hrep]; split.
          + apply ProvidesRel.union_spec; right.
            apply mem_provPreimage; split; [exact Hprov | exact Hn].
          + apply mem_repoPreimage; split; [exact Hrep |].
            right; exists n, PBare; split; assumption.
      Qed.

      Theorem dependees_lookupProv : forall I m n v u,
          dependees I (m, ReducedV.Prov (n, v) u) =
          PackageFormulaSet.singleton
            (PackageFormula.FAtom n
              (PackageFormula.VSet.singleton (ReducedV.Orig v))).
      Proof. reflexivity. Qed.

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        subInst I (NSet.singleton n) DependencyRel.empty ProvidesRel.empty
          InstallIfRuleRel.empty.

      Theorem versions_lookupOrig : forall I n,
          versions I n = versions (nameSubInst I n) n.
      Proof.
        intros I n; symmetry; unfold versions, nameSubInst.
        apply versionsAt_subInst.
        - apply NSet.singleton_spec; reflexivity.
        - intros e He; destruct (ProvidesRel.empty_spec He).
      Qed.

      Module SOan := SetOps DependencyAtomOT N ConditionSet NSet.
      Module SOtn := SetOps InstallIfRuleElt N InstallIfRuleRel NSet.

      Definition condNames (B : ConditionSet.t) : NSet.t :=
        SOan.map depName B.

      Lemma encPos_subInst : forall I ms D Pi T
              (n : N.t) (zeta : Constr),
          NSet.In n ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          encPos (subInst I ms D Pi T) n zeta =
          encPos I n zeta.
      Proof.
        intros I ms D Pi T n zeta Hn HPi.
        apply encPos_agree.
        - apply versionsAt_subInst; assumption.
        - apply bareProvSet_subInst; assumption.
      Qed.

      Lemma selectableb_subInst : forall I ms D Pi T q,
          PackageSet.In q (repoPreimage I ms) ->
          (forall d, DependencyRel.In (inst_root I, d) D <->
                     DependencyRel.In (inst_root I, d) (inst_deps I)) ->
          selectableb (subInst I ms D Pi T) q =
          selectableb I q.
      Proof.
        intros I ms D Pi T [m w] Hq HD.
        unfold selectableb; f_equal.
        - unfold hasPriorityb; cbn [subInst inst_prio].
          apply PriorityRel.exists_restrict.
          + intros [q' prio] H; apply mem_prioOf in H; exact (proj1 H).
          + intros [q' prio] Hin Hb; cbn in Hb.
            apply Bool.andb_true_iff in Hb; destruct Hb as [Hq' _].
            apply PackageEqb.eqb_true_iff in Hq'; subst q'.
            apply mem_prioOf; split; assumption.
        - unfold rootNamesb, rootFibre; cbn [subInst inst_deps inst_root].
          f_equal; apply DependencyRel.ext; intros [p d].
          rewrite !DependencyRelFibred.mem_tailFibre.
          split; intros [H ->]; (split; [| reflexivity]); apply HD; exact H.
      Qed.

      Lemma encReq_subInst : forall I ms D Pi T
              (n : N.t) (zeta : Constr),
          NSet.In n ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          (forall d, DependencyRel.In (inst_root I, d) D <->
                     DependencyRel.In (inst_root I, d) (inst_deps I)) ->
          encReq (subInst I ms D Pi T) n zeta =
          encReq I n zeta.
      Proof.
        intros I ms D Pi T n zeta Hn HPi HD.
        unfold encReq, bareProvL; cbv zeta.
        rewrite (versionsAt_subInst I ms D Pi T n zeta Hn HPi).
        rewrite (bareProvSet_subInst I ms D Pi T n Hn HPi).
        destruct (bareMatch zeta); [| reflexivity].
        f_equal; apply filter_ext_in; intros [m w] Hq.
        apply selectableb_subInst; [| exact HD].
        apply SOpp.elements_in, mem_bareProvSet in Hq;
          destruct Hq as [Hp Hr].
        apply mem_repoPreimage; split; [exact Hr |].
        right; exists n, PBare; split; assumption.
      Qed.

      Lemma versionsAtExcept_subInst : forall I ms D Pi T p n zeta,
          NSet.In n ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          versionsAtExcept (subInst I ms D Pi T) p n zeta =
          versionsAtExcept I p n zeta.
      Proof.
        intros I ms D Pi T p n zeta Hn HPi; unfold versionsAtExcept.
        rewrite (versionsAt_subInst I ms D Pi T n zeta Hn HPi).
        reflexivity.
      Qed.

      Lemma encPosExcept_subInst : forall I ms D Pi T p n zeta,
          NSet.In n ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          encPosExcept (subInst I ms D Pi T) p n zeta =
          encPosExcept I p n zeta.
      Proof.
        intros I ms D Pi T p n zeta Hn HPi; unfold encPosExcept, bareProvL.
        rewrite (versionsAtExcept_subInst I ms D Pi T p n zeta Hn HPi).
        rewrite (bareProvSet_subInst I ms D Pi T n Hn HPi).
        reflexivity.
      Qed.

      Lemma encDep_subInst : forall I ms D Pi T p d,
          NSet.In (depName d) ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          (forall d, DependencyRel.In (inst_root I, d) D <->
                     DependencyRel.In (inst_root I, d) (inst_deps I)) ->
          encDep (subInst I ms D Pi T) p d =
          encDep I p d.
      Proof.
        intros I ms D Pi T p [[m zeta] | [m zeta]] Hn HPi HD;
          cbn [encDep depName] in *; [| f_equal].
        - apply encReq_subInst; assumption.
        - apply encPosExcept_subInst; assumption.
      Qed.

      Lemma encCond_subInst : forall I ms D Pi T d,
          NSet.In (depName d) ms ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          encCond (subInst I ms D Pi T) d =
          encCond I d.
      Proof.
        intros I ms D Pi T [[m zeta] | [m zeta]] Hn HPi;
          cbn [encCond depName] in *; [| f_equal];
          apply encPos_subInst; assumption.
      Qed.

      Lemma negFold_agree : forall I I' l base,
          (forall d, List.In d l -> encCond I' d = encCond I d) ->
          fold_right
            (fun d psi => PackageFormula.FDisj
              (PackageFormula.FNeg (encCond I' d)) psi) base l =
          fold_right
            (fun d psi => PackageFormula.FDisj
              (PackageFormula.FNeg (encCond I d)) psi) base l.
      Proof.
        intros I I' l base H; induction l as [| d l IH]; cbn.
        - reflexivity.
        - rewrite (H d (or_introl eq_refl)), IH; [reflexivity |].
          intros d' Hd'; apply H; right; exact Hd'.
      Qed.

      Lemma installIfForm_subInst : forall I ms D Pi T
              (n : N.t) (v : V.t) (B : ConditionSet.t),
          NSet.In n ms ->
          (forall d : Dep,
              ConditionSet.In d (condRest B) -> NSet.In (depName d) ms) ->
          ProvidesRel.Subset Pi (inst_prov I) ->
          installIfForm (subInst I ms D Pi T) (n, v) B =
          installIfForm I (n, v) B.
      Proof.
        intros I ms D Pi T n v B Hn Hc HPi.
        unfold installIfForm; cbn [fst snd].
        rewrite (encPos_subInst I ms D Pi T n CAny
                   Hn HPi).
        apply negFold_agree; intros d Hcl.
        apply LeastDesignation.in_elements in Hcl.
        apply encCond_subInst; [exact (Hc _ Hcl) | exact HPi].
      Qed.

      Lemma subInst_installIf : forall I ms D Pi T,
          inst_installIf (subInst I ms D Pi T) =
          T.
      Proof. reflexivity. Qed.

      Lemma attachAt_subInst : forall I ms D Pi T p a,
          ProvidesRel.Subset Pi (inst_prov I) ->
          (forall m u, ProvidesRel.In (p, (m, u)) (inst_prov I) ->
             ProvidesRel.In (p, (m, u)) Pi) ->
          attachAt (subInst I ms D Pi T) p a =
          attachAt I p a.
      Proof.
        intros I ms D Pi T [n v] [m zeta] HPi Hcov.
        unfold attachAt; cbn [subInst inst_prov];
          f_equal; try reflexivity.
        apply ProvidesRel.exists_restrict.
        - intros [q [m' u]] He; apply ProvidesRel.union_spec in He.
          destruct He as [He | He]; [exact (HPi _ He) |].
          apply mem_provPreimage in He; exact (proj1 He).
        - intros [q [m' u]] He Hb; cbn in Hb.
          apply Bool.andb_true_iff in Hb; destruct Hb as [Hq _].
          apply PackageEqb.eqb_true_iff in Hq; subst q.
          apply ProvidesRel.union_spec; left; exact (Hcov _ _ He).
      Qed.

      Lemma attachDesignation_subInst :
        forall I ms D Pi T p B,
          ProvidesRel.Subset Pi (inst_prov I) ->
          (forall m u, ProvidesRel.In (p, (m, u)) (inst_prov I) ->
             ProvidesRel.In (p, (m, u)) Pi) ->
          attachDesignation (subInst I ms D Pi T) p
            B = attachDesignation I p B.
      Proof.
        intros I ms D Pi T p B HPi Hcov.
        unfold attachDesignation; destruct (Designation.designation B) as [a |];
          [apply attachAt_subInst; assumption | reflexivity].
      Qed.

      Lemma installIfFibre_subInst : forall I ms D Pi p,
          ProvidesRel.Subset Pi (inst_prov I) ->
          (forall m u, ProvidesRel.In (p, (m, u)) (inst_prov I) ->
             ProvidesRel.In (p, (m, u)) Pi) ->
          installIfFibre
            (subInst I ms D Pi (installIfFibre I p)) p =
          installIfFibre I p.
      Proof.
        intros I ms D Pi p HPi Hcov.
        apply InstallIfRuleRel.ext; intros [p' B].
        rewrite (mem_installIfFibre I p p' B).
        rewrite (mem_installIfFibre
                   (subInst I ms D Pi (installIfFibre I p))
                   p p' B).
        rewrite subInst_installIf.
        rewrite (attachDesignation_subInst I ms D Pi
                   (installIfFibre I p) p B HPi Hcov).
        rewrite (mem_installIfFibre I p p' B).
        tauto.
      Qed.

      Module SOrn := SetOps ProvidesElt N ProvidesRel NSet.
      Definition bareNames (I : Inst) (p : Package.t) : NSet.t :=
        SOrn.filterMap
          (fun '(_, (m, u)) =>
             match u with PBare => Some m | PVer _ => None end)
          (ProvidesRelFibred.tailFibre (inst_prov I) p).

      Definition pkgNames (I : Inst) (p : Package.t) : NSet.t :=
        NSet.union (atomNames I p)
          (NSet.union (bareNames I p)
             (SOtn.unionMap
                (fun '(p', B) =>
                   NSet.add (fst p') (condNames (condRest B)))
                (installIfFibre I p))).

      Lemma bare_pkgNames : forall I p m,
          ProvidesRel.In (p, (m, PBare)) (inst_prov I) ->
          NSet.In m (pkgNames I p).
      Proof.
        intros I p m H; unfold pkgNames; apply NSet.union_spec; right.
        apply NSet.union_spec; left; unfold bareNames.
        apply SOrn.mem_filterMap; exists (p, (m, PBare)); split;
          [apply ProvidesRelFibred.mem_tailFibre; split;
           [exact H | reflexivity] | reflexivity].
      Qed.

      Lemma dep_pkgNames : forall I p d,
          DependencyRel.In (p, d)
            (DependencyRelFibred.tailFibre (inst_deps I) p) ->
          NSet.In (depName d) (pkgNames I p).
      Proof.
        intros I p d H; unfold pkgNames; apply NSet.union_spec; left.
        unfold atomNames; apply SOdn.mem_map; exists (p, d); split;
          [exact H | reflexivity].
      Qed.

      Lemma selfName_pkgNames : forall I q n v B,
          InstallIfRuleRel.In ((n, v), B) (installIfFibre I q) ->
          NSet.In n (pkgNames I q).
      Proof.
        intros I q n v B H; unfold pkgNames; apply NSet.union_spec; right.
        apply NSet.union_spec; right; apply SOtn.mem_unionMap.
        exists ((n, v), B); split; [exact H |].
        cbv beta iota; apply NSet.add_spec; left; reflexivity.
      Qed.

      Lemma condName_pkgNames : forall I q p B d,
          InstallIfRuleRel.In (p, B) (installIfFibre I q) ->
          ConditionSet.In d (condRest B) ->
          NSet.In (depName d) (pkgNames I q).
      Proof.
        intros I q p B d Ht Hd; unfold pkgNames.
        apply NSet.union_spec; right; apply NSet.union_spec; right.
        apply SOtn.mem_unionMap; exists (p, B); split; [exact Ht |].
        cbv beta iota; apply NSet.add_spec; right.
        unfold condNames; apply SOan.mem_map; exists d; split;
          [exact Hd | reflexivity].
      Qed.

      (* p's lines read Selectable, which reads the root's lines *)
      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        subInst I (pkgNames I p)
          (DependencyRel.union (DependencyRelFibred.tailFibre (inst_deps I) p)
             (rootFibre I))
          (ProvidesRelFibred.tailFibre (inst_prov I) p)
          (installIfFibre I p).

      Lemma dependees_subInst : forall I ms n v,
          NSet.Subset (pkgNames I (n, v)) ms ->
          dependees
            (subInst I ms
               (DependencyRel.union
                  (DependencyRelFibred.tailFibre (inst_deps I) (n, v))
                  (rootFibre I))
               (ProvidesRelFibred.tailFibre (inst_prov I) (n, v))
               (installIfFibre I (n, v)))
            (embedPkg (n, v)) =
          dependees I (embedPkg (n, v)).
      Proof.
        intros I ms n v Hms.
        assert (HPi : ProvidesRel.Subset
                         (ProvidesRelFibred.tailFibre (inst_prov I) (n, v))
                         (inst_prov I))
          by apply ProvidesRelFibred.tailFibre_subset.
        assert (Hcov : forall m u,
                   ProvidesRel.In ((n, v), (m, u)) (inst_prov I) ->
                   ProvidesRel.In ((n, v), (m, u))
                     (ProvidesRelFibred.tailFibre (inst_prov I) (n, v))).
        { intros m u H; apply ProvidesRelFibred.mem_tailFibre; split;
            [exact H | reflexivity]. }
        assert (Hfib : forall D,
                   installIfFibre
                     (subInst I ms D
                        (ProvidesRelFibred.tailFibre (inst_prov I) (n, v))
                        (installIfFibre I (n, v))) (n, v) =
                   installIfFibre I (n, v))
          by (intro D; apply installIfFibre_subInst; assumption).
        set (D := DependencyRel.union
                    (DependencyRelFibred.tailFibre (inst_deps I) (n, v))
                    (rootFibre I)).
        assert (HD : forall d,
                   DependencyRel.In (inst_root I, d) D <->
                   DependencyRel.In (inst_root I, d) (inst_deps I)).
        { intro d; unfold D, rootFibre.
          rewrite DependencyRel.union_spec, !DependencyRelFibred.mem_tailFibre.
          split; [intros [[H _] | [H _]]; exact H |].
          intro H; right; split; [exact H | reflexivity]. }
        assert (Hfd : DependencyRelFibred.tailFibre D (n, v) =
                        DependencyRelFibred.tailFibre (inst_deps I) (n, v)).
        { apply DependencyRel.ext; intros [q d]; unfold D, rootFibre.
          rewrite !DependencyRelFibred.mem_tailFibre, DependencyRel.union_spec,
            !DependencyRelFibred.mem_tailFibre.
          split; [intros [[[H _] | [H _]] ->]; auto |].
          intros [H ->]; split; [left; split; [exact H |] |]; reflexivity. }
        apply PackageFormulaSet.ext; intro psi.
        cbn [dependees embedPkg fst snd].
        rewrite Hfib.
        cbn [subInst inst_deps inst_prov].
        fold D; rewrite Hfd.
        rewrite !PackageFormulaSet.union_spec, !SOdf.mem_map, !SOrf.mem_map,
          !SOtf.mem_map.
        apply or_iff; [| apply or_iff].
        - split; intros [[p' d] [Hin ->]]; assert (Hfb := Hin);
            apply DependencyRelFibred.mem_tailFibre in Hin;
            destruct Hin as [_ ->]; exists ((n, v), d); split;
            try exact Hfb; cbv beta iota; [| symmetry]; apply encDep_subInst;
            [ exact (Hms _ (dep_pkgNames I (n, v) d Hfb)) | exact HPi
            | exact HD | exact (Hms _ (dep_pkgNames I (n, v) d Hfb))
            | exact HPi | exact HD ].
        - assert (Hbare : forall m u,
                     ProvidesRel.In ((n, v), (m, u)) (inst_prov I) ->
                     match u with
                     | PVer u' =>
                         PackageFormula.FAtom m
                           (PackageFormula.VSet.singleton
                              (ReducedV.Prov (n, v) u'))
                     | PBare =>
                         PackageFormula.FNeg
                           (PackageFormula.FAtom m
                              (versions
                                 (subInst I ms D
                                    (ProvidesRelFibred.tailFibre
                                       (inst_prov I) (n, v))
                                    (installIfFibre I (n, v))) m))
                     end =
                     match u with
                     | PVer u' =>
                         PackageFormula.FAtom m
                           (PackageFormula.VSet.singleton
                              (ReducedV.Prov (n, v) u'))
                     | PBare =>
                         PackageFormula.FNeg
                           (PackageFormula.FAtom m (versions I m))
                     end).
          { intros m [u |] Hin; [reflexivity |].
            unfold versions; rewrite versionsAt_subInst;
              [reflexivity | exact (Hms _ (bare_pkgNames I (n, v) m Hin))
              | exact HPi]. }
          split.
          + intros [[p' [m u]] [Hin ->]].
            apply ProvidesRelFibred.mem_tailFibre in Hin.
            destruct Hin as [Hin ->].
            apply ProvidesRel.union_spec in Hin.
            assert (Hin' : ProvidesRel.In ((n, v), (m, u)) (inst_prov I)).
            { destruct Hin as [Hin | Hin].
              - apply ProvidesRelFibred.mem_tailFibre in Hin;
                  exact (proj1 Hin).
              - apply mem_provPreimage in Hin; exact (proj1 Hin). }
            exists ((n, v), (m, u)); split; [| exact (Hbare m u Hin')].
            apply ProvidesRelFibred.mem_tailFibre; split;
              [exact Hin' | reflexivity].
          + intros [[p' [m u]] [Hin ->]].
            apply ProvidesRelFibred.mem_tailFibre in Hin.
            destruct Hin as [Hin ->].
            exists ((n, v), (m, u)); split; [| symmetry; exact (Hbare m u Hin)].
            apply ProvidesRelFibred.mem_tailFibre; split; [| reflexivity].
            apply ProvidesRel.union_spec; left.
            apply ProvidesRelFibred.mem_tailFibre; split;
              [exact Hin | reflexivity].
        - split.
          + intros [[[m u] B] [Hin ->]].
            exists ((m, u), B); split; [exact Hin |].
            cbv beta iota; apply installIfForm_subInst;
              [ exact (Hms _ (selfName_pkgNames I (n, v) m u B Hin))
              | intros d Hd;
                exact (Hms _ (condName_pkgNames I (n, v) (m, u) B d Hin Hd))
              | exact HPi ].
          + intros [[[m u] B] [Hin ->]].
            exists ((m, u), B); split; [exact Hin |].
            cbv beta iota; symmetry; apply installIfForm_subInst;
              [ exact (Hms _ (selfName_pkgNames I (n, v) m u B Hin))
              | intros d Hd;
                exact (Hms _ (condName_pkgNames I (n, v) (m, u) B d Hin Hd))
              | exact HPi ].
      Qed.

      Theorem dependees_lookupOrig : forall I n v,
          dependees I (embedPkg (n, v)) =
          dependees (pkgSubInst I (n, v)) (embedPkg (n, v)).
      Proof.
        intros I n v; symmetry.
        exact (dependees_subInst I (pkgNames I (n, v)) n v (fun m H => H)).
      Qed.

      Lemma versions_reduceReal : forall I n,
          PackageFormula.Source.versions (reduceReal I) n =
            versions I n.
      Proof.
        intros I n; apply PackageFormula.VSet.ext; intro w.
        rewrite PackageFormula.Source.mem_versions, reduceReal_coreResolution;
          unfold versions.
        rewrite mem_versionsAt; split.
        - intro H; apply coreResolution_at in H.
          destruct H as [[v [Hv ->]] | [q [u [Hprov [Hq ->]]]]];
            [left; exists v | right; exists q, u]; auto.
        - intros [[v [Hv [_ ->]]] | [q [u [Hprov [Hq [_ ->]]]]]].
          + exact (proj2 (coreResolution_embed I _ (n, v)) Hv).
          + apply coreResolution_prov; split; assumption.
      Qed.

      Lemma reduceDeps_tailFibre : forall I q,
          PackageFormula.PackageSet.In q (reduceReal I) ->
          PackageFormula.Reduction.Locality.DependencyRelFibred.tailFibre
            (reduceDeps I) q =
          PackageFormula.depEdges q (dependees I q).
      Proof.
        intros I q Hq; apply PackageFormula.DependencyRel.ext; intros [q' psi].
        rewrite PackageFormula.Reduction.Locality.DependencyRelFibred.mem_tailFibre, mem_reduceDeps.
        unfold PackageFormula.depEdges; rewrite PackageFormula.SOfd.mem_map.
        split.
        - intros [[_ Hpsi] ->]; exists psi; split; [exact Hpsi | reflexivity].
        - intro H; mem_destruct; auto.
      Qed.

      Lemma dependees_core : forall I Vq n v,
          PackageFormula.PackageSet.In (n, v) (reduceReal I) ->
          (forall psi m,
             PackageFormulaSet.In psi (dependees I (n, v)) ->
             PackageFormula.Reduction.NSet.In m
               (PackageFormula.Reduction.Locality.ownNegNames psi) ->
             Vq m = versions I m) ->
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDeps (reduce I))
            (PackageFormula.Reduction.ReducedN.Orig n,
             PackageFormula.Reduction.ReducedV.Orig v) =
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDepsBy Vq
              (PackageFormula.depEdges (n, v) (dependees I (n, v))))
            (PackageFormula.Reduction.ReducedN.Orig n,
             PackageFormula.Reduction.ReducedV.Orig v).
      Proof.
        unfold reduce.
        intros I Vq n v Hq HO.
        rewrite (PackageFormula.Reduction.Locality.dependees_lookupOrigBy
                   _ Vq).
        - cbn [PackageFormula.inst_deps].
          rewrite (reduceDeps_tailFibre I (n, v) Hq); reflexivity.
        - intros m Hm;
            cbn [PackageFormula.inst_deps PackageFormula.inst_real] in Hm |- *.
          rewrite (reduceDeps_tailFibre I (n, v) Hq) in Hm.
          apply PackageFormula.Reduction.Locality.mem_ownNegDepNames in Hm.
          destruct Hm as [p [psi [Hpf Hm]]].
          unfold PackageFormula.depEdges in Hpf;
            apply PackageFormula.SOfd.mem_map in Hpf as [psi0 [Hf0 E]].
          mem_destruct.
          rewrite versions_reduceReal; exact (HO _ _ Hf0 Hm).
      Qed.

      Module SOpn := SetOps Package N PackageSet NSet.
      (* A conflict negates each bare provider of its name at the
         provider's own name, so its complement is taken there. *)
      Definition confProvNames (I : Inst) (p : Package.t) : NSet.t :=
        SOdn.unionMap
          (fun '(_, d) =>
             match d with
             | DNeg (m, zeta) =>
                 if bareMatch zeta then SOpn.map fst (bareProvSet I m)
                 else NSet.empty
             | DPos _ => NSet.empty
             end)
          (DependencyRelFibred.tailFibre (inst_deps I) p).

      Lemma ownNegNamesNeg_encPosExcept : forall I p n zeta m,
          NSet.In m
            (PackageFormula.Reduction.Locality.ownNegNamesNeg
               (encPosExcept I p n zeta)) ->
          m = n \/
          (bareMatch zeta = true /\
           exists q, PackageSet.In q (bareProvSet I n) /\ m = fst q).
      Proof.
        intros I p n zeta m; unfold encPosExcept, bareProvL; cbv zeta.
        destruct (bareMatch zeta).
        - assert (Hl : forall q,
                     List.In q
                       (List.filter (fun q => negb (PackageEqb.eqb q p))
                          (PackageSet.elements (bareProvSet I n))) ->
                     PackageSet.In q (bareProvSet I n))
            by (intros q Hq; apply List.filter_In in Hq;
                apply SOpp.elements_in; exact (proj1 Hq)).
          revert Hl.
          generalize (List.filter (fun q => negb (PackageEqb.eqb q p))
                        (PackageSet.elements (bareProvSet I n))) as l.
          intro l; induction l as [| q l IH]; intros Hl Hm;
            cbn [fold_right PackageFormula.Reduction.Locality.ownNegNamesNeg]
              in Hm.
          + left; apply NSet.singleton_spec in Hm; exact Hm.
          + apply NSet.union_spec in Hm; destruct Hm as [Hm | Hm].
            * right; split; [reflexivity |]; exists q; split;
                [apply Hl; left; reflexivity |].
              apply NSet.singleton_spec in Hm; exact Hm.
            * apply IH; [intros q' Hq'; apply Hl; right; exact Hq' | exact Hm].
        - cbn [PackageFormula.Reduction.Locality.ownNegNamesNeg]; intro Hm.
          left; apply NSet.singleton_spec in Hm; exact Hm.
      Qed.

      Lemma ownNegNames_dependees : forall I n v psi m,
          PackageFormulaSet.In psi (dependees I (embedPkg (n, v))) ->
          NSet.In m (PackageFormula.Reduction.Locality.ownNegNames psi) ->
          NSet.In m (NSet.union (pkgNames I (n, v)) (confProvNames I (n, v))).
      Proof.
        intros I n v psi m Hpsi Hm.
        cbn [dependees embedPkg fst snd] in Hpsi.
        rewrite !PackageFormulaSet.union_spec, SOdf.mem_map, SOrf.mem_map,
          SOtf.mem_map in Hpsi.
        apply NSet.union_spec.
        destruct Hpsi as [[[p' d] [Hd ->]] | [[[p' [m' u]] [Hp ->]]
                         | [[p' B] [Ht ->]]]]; cbv beta iota in Hm.
        - assert (Hd' := Hd); apply DependencyRelFibred.mem_tailFibre in Hd'.
          destruct Hd' as [_ ->].
          destruct d as [[m' zeta] | [m' zeta]]; cbn [encDep] in Hm.
          + exfalso; unfold encReq in Hm; cbv zeta in Hm.
            destruct (bareMatch zeta);
              [destruct (List.filter (selectableb I) (bareProvL I m')) |];
              cbn [fold_right PackageFormula.Reduction.Locality.ownNegNames]
                in Hm; exact (NSet.empty_spec Hm).
          + cbn [PackageFormula.Reduction.Locality.ownNegNames] in Hm.
            destruct (ownNegNamesNeg_encPosExcept I (n, v) m' zeta m Hm)
              as [-> | [Hb [q [Hq ->]]]].
            * left; exact (dep_pkgNames I (n, v) (DNeg (m', zeta)) Hd).
            * right; unfold confProvNames; apply SOdn.mem_unionMap.
              exists ((n, v), DNeg (m', zeta)); split; [exact Hd |].
              cbv beta iota; rewrite Hb; apply SOpn.mem_map.
              exists q; split; [exact Hq | reflexivity].
        - apply ProvidesRelFibred.mem_tailFibre in Hp; destruct Hp as [Hp ->].
          destruct u as [u |];
            cbn [PackageFormula.Reduction.Locality.ownNegNames
                 PackageFormula.Reduction.Locality.ownNegNamesNeg] in Hm;
            [destruct (NSet.empty_spec Hm) |].
          apply NSet.singleton_spec in Hm; subst m.
          left; exact (bare_pkgNames I (n, v) m' Hp).
        - exfalso; unfold installIfForm in Hm.
          destruct (ConditionSet.elements (condRest B));
            cbn [fold_right PackageFormula.Reduction.Locality.ownNegNames]
              in Hm; [| exact (NSet.empty_spec Hm)].
          unfold encPos in Hm; cbv zeta in Hm.
          destruct (bareMatch CAny); [destruct (bareProvL I (fst p')) |];
            cbn [fold_right PackageFormula.Reduction.Locality.ownNegNames]
              in Hm; exact (NSet.empty_spec Hm).
      Qed.

      Theorem coreVersions_reduceReal : forall I k w,
          PackageFormula.Reduction.Reduced.PackageSet.In (k, w)
            (PackageFormula.Reduction.reduceReal (reduce I)) ->
          PackageFormula.Reduction.Reduced.versions
            (PackageFormula.Reduction.reduceReal (reduce I)) k =
          coreVersions I k.
      Proof.
        intros I [n | chis] w Hw; cbn [coreVersions].
        - rewrite (PackageFormula.Reduction.Locality.versions_reduceReal_orig
                     _ n w eq_refl Hw).
          unfold reduce; cbn [PackageFormula.inst_real].
          rewrite versions_reduceReal; reflexivity.
        - exact (PackageFormula.Reduction.Locality.versions_reduceReal_disjunct
                   _ chis w Hw).
      Qed.

      Theorem coreDependees_reduceDeps : forall I p,
          PackageFormula.Reduction.Reduced.PackageSet.In p
            (PackageFormula.Reduction.reduceReal (reduce I)) ->
          coreDependees I p =
          PackageFormula.Reduction.Reduced.dependees
            (PackageFormula.Reduction.reduceDeps (reduce I)) p.
      Proof.
        intros I p Hp; apply PackageFormula.Reduction.mem_reduceReal in Hp.
        destruct Hp as [[[o u] [Hq ->]] | [[q [psi [HD Hw]]] | [n [_ [_ ->]]]]].
        - cbn [PackageFormula.Reduction.embedPkg coreDependees]; symmetry.
          apply (dependees_core I (versions I) o u);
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

      Theorem versions_lookupOrigCore : forall I n,
          coreVersions I (PackageFormula.Reduction.ReducedN.Orig n) =
          coreVersions (nameSubInst I n)
            (PackageFormula.Reduction.ReducedN.Orig n).
      Proof.
        intros I n; cbn [coreVersions].
        rewrite <- versions_lookupOrig; reflexivity.
      Qed.

      Theorem versions_lookupDisjunctCore : forall I chis,
          coreVersions I (PackageFormula.Reduction.ReducedN.Disjunct chis) =
          PackageFormula.Reduction.idxSet (List.length chis).
      Proof. reflexivity. Qed.

      Theorem dependees_lookupOrigCore : forall I n v,
          coreDependees I
            (PackageFormula.Reduction.embedPkg (embedPkg (n, v))) =
          let ms := NSet.union (pkgNames I (n, v)) (confProvNames I (n, v)) in
          coreDependees
            (subInst I ms
               (DependencyRel.union
                  (DependencyRelFibred.tailFibre (inst_deps I) (n, v))
                  (rootFibre I))
               (ProvidesRelFibred.tailFibre (inst_prov I) (n, v))
               (installIfFibre I (n, v)))
            (PackageFormula.Reduction.embedPkg (embedPkg (n, v))).
      Proof.
        intros I n v; cbv zeta.
        change (PackageFormula.Reduction.embedPkg (embedPkg (n, v))) with
          (PackageFormula.Reduction.ReducedN.Orig n,
           PackageFormula.Reduction.ReducedV.Orig (ReducedV.Orig v)).
        cbn [coreDependees].
        change (n, ReducedV.Orig v) with (embedPkg (n, v)).
        rewrite dependees_subInst
          by (intros m Hm; apply NSet.union_spec; left; exact Hm).
        apply PackageFormula.Reduction.Locality.dependees_origAgree.
        intros q psi m Hd Hm.
        unfold PackageFormula.depEdges in Hd;
          apply PackageFormula.SOfd.mem_map in Hd.
        destruct Hd as [psi0 [Hpsi E]]; cbv beta in E;
          injection E as -> ->.
        unfold versions; symmetry; apply versionsAt_subInst;
          [exact (ownNegNames_dependees I n v psi0 m Hpsi Hm) |].
        apply ProvidesRelFibred.tailFibre_subset.
      Qed.

      Theorem dependees_lookupProvCore : forall I m n v u,
          coreDependees I
            (PackageFormula.Reduction.ReducedN.Orig m,
             PackageFormula.Reduction.ReducedV.Orig (ReducedV.Prov (n, v) u)) =
          PackageFormula.Reduction.Reduced.DependeeSet.singleton
            (PackageFormula.Reduction.ReducedN.Orig n,
             PackageFormula.Reduction.Reduced.VSet.singleton
               (PackageFormula.Reduction.ReducedV.Orig (ReducedV.Orig v))).
      Proof.
        intros I m n v u; cbn [coreDependees]; rewrite dependees_lookupProv.
        assert (Es : PackageFormula.Reduction.embedVS
                       (PackageFormula.VSet.singleton (ReducedV.Orig v)) =
                     PackageFormula.Reduction.Reduced.VSet.singleton
                       (PackageFormula.Reduction.ReducedV.Orig
                          (ReducedV.Orig v))).
        { apply PackageFormula.Reduction.Reduced.VSet.ext; intro w.
          unfold PackageFormula.Reduction.embedVS.
          rewrite PackageFormula.Reduction.SOvv.mem_map,
            PackageFormula.Reduction.Reduced.VSet.singleton_spec.
          split; [intros [x [Hx ->]] | intros ->].
          - apply PackageFormula.VSet.singleton_spec in Hx; subst x;
              reflexivity.
          - exists (ReducedV.Orig v); split; [| reflexivity].
            apply PackageFormula.VSet.singleton_spec; reflexivity. }
        apply PackageFormula.Reduction.Reduced.DependeeSet.ext; intro h.
        rewrite PackageFormula.Reduction.Reduced.mem_dependees,
          PackageFormula.Reduction.mem_reduceDepsBy,
          PackageFormula.Reduction.Reduced.DependeeSet.singleton_spec.
        split.
        - intros [q [psi [Hd He]]].
          unfold PackageFormula.depEdges in Hd;
            apply PackageFormula.SOfd.mem_map in Hd.
          destruct Hd as [psi0 [Hpsi E]]; cbv beta in E.
          apply PackageFormulaSet.singleton_spec in Hpsi; subst psi0.
          injection E as -> ->.
          cbn [PackageFormula.Reduction.encode
               PackageFormula.Reduction.embedPkg] in He.
          apply PackageFormula.Reduction.Reduced.DependencyRel.singleton_spec
            in He.
          injection He as ->; rewrite Es; reflexivity.
        - intros ->; exists (m, ReducedV.Prov (n, v) u),
            (PackageFormula.FAtom n
               (PackageFormula.VSet.singleton (ReducedV.Orig v))).
          split.
          + unfold PackageFormula.depEdges; apply PackageFormula.SOfd.mem_map.
            exists (PackageFormula.FAtom n
                      (PackageFormula.VSet.singleton (ReducedV.Orig v))).
            split; [apply PackageFormulaSet.singleton_spec; reflexivity |].
            reflexivity.
          + cbn [PackageFormula.Reduction.encode
                 PackageFormula.Reduction.embedPkg].
            apply PackageFormula.Reduction.Reduced.DependencyRel.singleton_spec.
            rewrite Es; reflexivity.
      Qed.

      Theorem dependees_lookupDisjunctCore : forall I chis i chi,
          List.nth_error chis i = Some chi ->
          coreDependees I
            (PackageFormula.Reduction.ReducedN.Disjunct chis,
             PackageFormula.Reduction.ReducedV.Idx i) =
          coreDependees
            (subInst I (PackageFormula.Reduction.Locality.negNames chi)
               DependencyRel.empty ProvidesRel.empty InstallIfRuleRel.empty)
            (PackageFormula.Reduction.ReducedN.Disjunct chis,
             PackageFormula.Reduction.ReducedV.Idx i).
      Proof.
        intros I chis i chi E; cbn [coreDependees]; rewrite E.
        f_equal; refine (proj1 (PackageFormula.Reduction.Locality
                                  .encode_agreeNeg_aux _ _ chi _) _).
        intros m Hm; unfold versions; symmetry.
        apply versionsAt_subInst; [exact Hm |].
        intros e He; destruct (ProvidesRel.empty_spec He).
      Qed.

      Theorem dependees_lookupAbsentCore : forall I n,
          coreDependees I
            (PackageFormula.Reduction.ReducedN.Orig n,
             PackageFormula.Reduction.ReducedV.Bot) =
          PackageFormula.Reduction.Reduced.DependeeSet.empty.
      Proof. reflexivity. Qed.

    End Locality.

    Theorem alpine_retraction : forall I S,
        alpineResolution (coreResolution I S) = S.
    Proof.
      intros I S; apply PackageSet.ext; intros [n v].
      rewrite mem_alpineResolution, coreResolution_embed; reflexivity.
    Qed.

    Corollary alpine_core_soundness : forall I S,
        WfInstallIf I ->
        PackageFormula.Reduction.Reduced.IsResolution
          (PackageFormula.Reduction.reduce (reduce I)) S ->
        IsResolution I
          (alpineResolution
            (PackageFormula.Reduction.packageFormulaResolution S)).
    Proof.
      unfold reduce.
      intros I S Hwf H.
      exact (alpine_soundness I _ Hwf
               (PackageFormula.Reduction.package_formula_soundness _ S H)).
    Qed.

    Corollary alpine_core_completeness : forall I S,
        IsResolution I S ->
        PackageFormula.Reduction.Reduced.IsResolution
          (PackageFormula.Reduction.reduce (reduce I))
          (PackageFormula.Reduction.coreResolution (reduce I)
             (coreResolution I S)).
    Proof.
      unfold reduce.
      intros I S H.
      exact (PackageFormula.package_formula_completeness _ _
               (alpine_completeness I S H)).
    Qed.

    Corollary alpine_core_retraction : forall I S,
        alpineResolution
          (PackageFormula.Reduction.packageFormulaResolution
             (PackageFormula.Reduction.coreResolution (reduce I)
                (coreResolution I S)))
        = S.
    Proof.
      unfold reduce.
      intros I S; rewrite PackageFormula.Reduction.package_formula_retraction.
      apply alpine_retraction.
    Qed.
  End ReductionUnder.

  Module Reduction := ReductionUnder LeastDesignation.

  Module AsReduction
      <: Signatures.Reduction Reduction.PackageFormula.AsReduction.
    Definition Inst := Inst.
    Definition Resolution := PackageSet.t.
    Definition IsResolution := IsResolution.
    Definition SoundnessHyp (I : Inst) := Reduction.WfInstallIf I.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) := Reduction.alpineResolution.
    Definition encode := Reduction.coreResolution.
    Definition soundness I S (H : SoundnessHyp I) :=
      Reduction.alpine_soundness I S H.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.alpine_completeness I S.
  End AsReduction.

  (* Old is the calculus whose instance holds the world as a component in
     place of a root.  withRoot_iff says the two agree once the world is the
     dependencies of a root at a name Old's instance never mentions. *)
  Module Bridge.
    Module WorldSet := FSetUOT DependencyAtomOT.

    Module Old.
      Record Inst : Type := MkInst
        { inst_real : PackageSet.t
        ; inst_deps : DependencyRel.t
        ; inst_prov : ProvidesRel.t
        ; inst_installIf : InstallIfRuleRel.t
        ; inst_world : WorldSet.t
        ; inst_prio : PriorityRel.t }.

      Definition Match (I : Inst) (S : PackageSet.t)
          (n : N.t) (zeta : Constr) : Prop :=
        (exists u, PackageSet.In (n, u) S /\ constrMatch zeta u = true) \/
        (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
           PackageSet.In q S /\ constrMatch zeta u = true) \/
        (bareMatch zeta = true /\
         exists q, ProvidesRel.In (q, (n, PBare)) (inst_prov I) /\
           PackageSet.In q S).

      Definition HasPriority (I : Inst) (q : Package.t) : Prop :=
        exists prio, PriorityRel.In (q, prio) (inst_prio I) /\ prio <> 0.

      Definition Selectable (I : Inst) '(((m, w) as q) : Package.t) : Prop :=
        HasPriority I q \/
        exists zeta, WorldSet.In (DPos (m, zeta)) (inst_world I).

      Definition Req (I : Inst) (S : PackageSet.t)
          (n : N.t) (zeta : Constr) : Prop :=
        (exists u, PackageSet.In (n, u) S /\ constrMatch zeta u = true) \/
        (exists q u, ProvidesRel.In (q, (n, PVer u)) (inst_prov I) /\
           PackageSet.In q S /\ constrMatch zeta u = true) \/
        (bareMatch zeta = true /\
         exists q, ProvidesRel.In (q, (n, PBare)) (inst_prov I) /\
           PackageSet.In q S /\
           Selectable I q).

      (* Sc is what a conflict sees: S less the declarer, which a world
         atom does not have *)
      Definition MatchDep (I : Inst) (S Sc : PackageSet.t) (d : Dep) : Prop :=
        match d with
        | DPos (n, zeta) => Req I S n zeta
        | DNeg (n, zeta) => ~ Match I Sc n zeta
        end.

      Definition MatchCond (I : Inst) (S : PackageSet.t) (d : Dep) : Prop :=
        match d with
        | DPos (n, zeta) => Match I S n zeta
        | DNeg (n, zeta) => ~ Match I S n zeta
        end.

      Definition Claims (I : Inst) (n : N.t) '((m, v) : Package.t) : Prop :=
        m = n \/ exists u, ProvidesRel.In ((m, v), (n, PVer u)) (inst_prov I).

      Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
        { res_subset : PackageSet.Subset S (inst_real I)
        ; res_world :
            forall d, WorldSet.In d (inst_world I) -> MatchDep I S S d
        ; res_dep_closure :
            forall p d, PackageSet.In p S ->
              DependencyRel.In (p, d) (inst_deps I) ->
            MatchDep I S (PackageSet.remove p S) d
        ; res_claim_unique :
            forall n p q, PackageSet.In p S -> PackageSet.In q S ->
            Claims I n p ->
            Claims I n q \/ ProvidesRel.In (q, (n, PBare)) (inst_prov I) ->
            p = q
        ; res_own_unprovided :
            forall m v t, PackageSet.In (m, v) S ->
            ~ ProvidesRel.In ((m, v), (m, t)) (inst_prov I)
        ; res_provides_unique :
            forall n p t t', PackageSet.In p S ->
            ProvidesRel.In (p, (n, t)) (inst_prov I) ->
            ProvidesRel.In (p, (n, t')) (inst_prov I) -> t = t'
        ; res_install_if :
            forall n v B, InstallIfRuleRel.In ((n, v), B) (inst_installIf I) ->
            (forall d, ConditionSet.In d B -> MatchCond I S d) ->
            Match I S n CAny }.
    End Old.

    Definition depName := Reduction.Locality.depName.

    Definition Mentions (I : Old.Inst) (n : N.t) : Prop :=
      (exists v, PackageSet.In (n, v) (Old.inst_real I)) \/
      (exists p d, DependencyRel.In (p, d) (Old.inst_deps I) /\
         depName d = n) \/
      (exists v d, DependencyRel.In ((n, v), d) (Old.inst_deps I)) \/
      (exists q t, ProvidesRel.In (q, (n, t)) (Old.inst_prov I)) \/
      (exists v m t, ProvidesRel.In ((n, v), (m, t)) (Old.inst_prov I)) \/
      (exists v B, InstallIfRuleRel.In ((n, v), B) (Old.inst_installIf I)) \/
      (exists p B d, InstallIfRuleRel.In (p, B) (Old.inst_installIf I) /\
         ConditionSet.In d B /\ depName d = n) \/
      (exists v k, PriorityRel.In ((n, v), k) (Old.inst_prio I)) \/
      (exists d, WorldSet.In d (Old.inst_world I) /\ depName d = n).

    Module SOwd := SetOps DependencyAtomOT DependencyElt WorldSet DependencyRel.
    Definition withRoot (I : Old.Inst) (r : Package.t) : Inst :=
      MkInst (PackageSet.add r (Old.inst_real I))
        (DependencyRel.union (Old.inst_deps I)
           (SOwd.map (fun d => (r, d)) (Old.inst_world I)))
        (Old.inst_prov I) (Old.inst_installIf I) (Old.inst_prio I) r.

    Lemma mem_remove_ne : forall (r : Package.t) S q,
        fst q <> fst r ->
        (PackageSet.In q (PackageSet.remove r S) <-> PackageSet.In q S).
    Proof.
      intros r S q Hne; rewrite PackageSet.remove_spec.
      split; [intros [H _]; exact H |].
      intro H; split; [exact H |]; intro E; apply Hne; rewrite E; reflexivity.
    Qed.

    Section Fresh.
      Variable I : Old.Inst.
      Variable r : Package.t.
      Hypothesis Hpo : forall q m t,
          ProvidesRel.In (q, (m, t)) (Old.inst_prov I) -> fst q <> fst r.
      Hypothesis Hdo : forall v d,
          ~ DependencyRel.In ((fst r, v), d) (Old.inst_deps I).

      Lemma match_withRoot : forall S n zeta,
          n <> fst r ->
          (Match (withRoot I r) S n zeta <->
           Old.Match I (PackageSet.remove r S) n zeta).
      Proof.
        intros S n zeta Hn; unfold Match, Old.Match; cbn [withRoot inst_prov].
        split.
        - intros [[u [Hu Hc]] | [[q [u [Hq [HqS Hc]]]] | [Hb [q [Hq HqS]]]]].
          + left; exists u; split; [| exact Hc].
            apply mem_remove_ne; [exact Hn | exact Hu].
          + right; left; exists q, u; split; [exact Hq |]; split; [| exact Hc].
            apply mem_remove_ne; [exact (Hpo _ _ _ Hq) | exact HqS].
          + right; right; split; [exact Hb |]; exists q; split; [exact Hq |].
            apply mem_remove_ne; [exact (Hpo _ _ _ Hq) | exact HqS].
        - intros [[u [Hu Hc]] | [[q [u [Hq [HqS Hc]]]] | [Hb [q [Hq HqS]]]]].
          + left; exists u; split; [| exact Hc].
            exact (proj1 (mem_remove_ne r S (n, u) Hn) Hu).
          + right; left; exists q, u; split; [exact Hq |]; split; [| exact Hc].
            exact (proj1 (mem_remove_ne r S q (Hpo _ _ _ Hq)) HqS).
          + right; right; split; [exact Hb |]; exists q; split; [exact Hq |].
            exact (proj1 (mem_remove_ne r S q (Hpo _ _ _ Hq)) HqS).
      Qed.

      Lemma selectable_withRoot : forall q,
          Selectable (withRoot I r) q <-> Old.Selectable I q.
      Proof.
        intros [m w]; unfold Selectable, Old.Selectable, HasPriority,
          Old.HasPriority; cbn [withRoot inst_prio inst_deps inst_root].
        apply or_iff_compat_l; split.
        - intros [zeta Hz]; exists zeta.
          apply DependencyRel.union_spec in Hz; destruct Hz as [Hz | Hz].
          + exfalso; apply (Hdo (snd r) (DPos (m, zeta))).
            rewrite <- surjective_pairing; exact Hz.
          + apply SOwd.mem_map in Hz; destruct Hz as [d [Hd E]].
            injection E as E; rewrite E; exact Hd.
        - intros [zeta Hz]; exists zeta.
          apply DependencyRel.union_spec; right; apply SOwd.mem_map.
          exists (DPos (m, zeta)); split; [exact Hz | reflexivity].
      Qed.

      Lemma req_withRoot : forall S n zeta,
          n <> fst r ->
          (Req (withRoot I r) S n zeta <->
           Old.Req I (PackageSet.remove r S) n zeta).
      Proof.
        intros S n zeta Hn; unfold Req, Old.Req; cbn [withRoot inst_prov].
        split.
        - intros [[u [Hu Hc]] |
                  [[q [u [Hq [HqS Hc]]]] | [Hb [q [Hq [HqS Hs]]]]]].
          + left; exists u; split; [| exact Hc].
            apply mem_remove_ne; [exact Hn | exact Hu].
          + right; left; exists q, u; split; [exact Hq |]; split; [| exact Hc].
            apply mem_remove_ne; [exact (Hpo _ _ _ Hq) | exact HqS].
          + right; right; split; [exact Hb |]; exists q; split; [exact Hq |].
            split; [apply mem_remove_ne; [exact (Hpo _ _ _ Hq) | exact HqS] |].
            apply selectable_withRoot; exact Hs.
        - intros [[u [Hu Hc]] |
                  [[q [u [Hq [HqS Hc]]]] | [Hb [q [Hq [HqS Hs]]]]]].
          + left; exists u; split; [| exact Hc].
            exact (proj1 (mem_remove_ne r S (n, u) Hn) Hu).
          + right; left; exists q, u; split; [exact Hq |]; split; [| exact Hc].
            exact (proj1 (mem_remove_ne r S q (Hpo _ _ _ Hq)) HqS).
          + right; right; split; [exact Hb |]; exists q; split; [exact Hq |].
            split; [exact (proj1 (mem_remove_ne r S q (Hpo _ _ _ Hq)) HqS) |].
            apply selectable_withRoot; exact Hs.
      Qed.

      Lemma matchDep_withRoot : forall S p d,
          depName d <> fst r ->
          (MatchDep (withRoot I r) S p d <->
           Old.MatchDep I (PackageSet.remove r S)
             (PackageSet.remove r (PackageSet.remove p S)) d).
      Proof.
        intros S p [[n zeta] | [n zeta]] Hn; cbn [MatchDep Old.MatchDep];
          [apply req_withRoot; exact Hn |].
        pose proof (match_withRoot (PackageSet.remove p S) n zeta Hn); tauto.
      Qed.

      Lemma matchCond_withRoot : forall S d,
          depName d <> fst r ->
          (MatchCond (withRoot I r) S d <->
           Old.MatchCond I (PackageSet.remove r S) d).
      Proof.
        intros S [[n zeta] | [n zeta]] Hn; cbn [MatchCond Old.MatchCond];
          pose proof (match_withRoot S n zeta Hn); tauto.
      Qed.
    End Fresh.

    Lemma remove_twice : forall (r : Package.t) S,
        PackageSet.remove r (PackageSet.remove r S) = PackageSet.remove r S.
    Proof.
      intros r S; apply PackageSet.ext; intro q.
      rewrite !PackageSet.remove_spec; tauto.
    Qed.

    Lemma remove_comm : forall (p r : Package.t) S,
        PackageSet.remove r (PackageSet.remove p S) =
        PackageSet.remove p (PackageSet.remove r S).
    Proof.
      intros p r S; apply PackageSet.ext; intro q.
      rewrite !PackageSet.remove_spec; tauto.
    Qed.

    Theorem withRoot_iff : forall I r S,
        ~ Mentions I (fst r) ->
        IsResolution (withRoot I r) S <->
        PackageSet.In r S /\ Old.IsResolution I (PackageSet.remove r S).
    Proof.
      intros I r S Hf.
      assert (Hreal : forall v, ~ PackageSet.In (fst r, v) (Old.inst_real I))
        by (intros v H; apply Hf; left; exists v; exact H).
      assert (Hdn : forall p d, DependencyRel.In (p, d) (Old.inst_deps I) ->
                      depName d <> fst r)
        by (intros p d H E; apply Hf; right; left; exists p, d; auto).
      assert (Hdo : forall v d,
                 ~ DependencyRel.In ((fst r, v), d) (Old.inst_deps I))
        by (intros v d H; apply Hf; do 2 right; left; exists v, d; exact H).
      assert (Hpn : forall q t,
                 ~ ProvidesRel.In (q, (fst r, t)) (Old.inst_prov I))
        by (intros q t H; apply Hf; do 3 right; left; exists q, t; exact H).
      assert (Hpo : forall q m t,
                 ProvidesRel.In (q, (m, t)) (Old.inst_prov I) ->
                 fst q <> fst r).
      { intros [n v] m t H E; apply Hf; do 4 right; left.
        cbn [fst] in E; subst n; exists v, m, t; exact H. }
      assert (Hio : forall v B,
                 ~ InstallIfRuleRel.In ((fst r, v), B) (Old.inst_installIf I))
        by (intros v B H; apply Hf; do 5 right; left; exists v, B; exact H).
      assert (Hic : forall p B d,
                 InstallIfRuleRel.In (p, B) (Old.inst_installIf I) ->
                 ConditionSet.In d B -> depName d <> fst r)
        by (intros p B d H Hd E; apply Hf; do 6 right; left;
            exists p, B, d; auto).
      assert (Hw : forall d, WorldSet.In d (Old.inst_world I) ->
                     depName d <> fst r)
        by (intros d H E; apply Hf; do 8 right; exists d; auto).
      (* the root claims only its own name, which nothing else claims *)
      assert (Hcr : forall n, Claims (withRoot I r) n r -> n = fst r).
      { destruct r as [rn rv]; intros n [E | [u Hu]]; [symmetry; exact E |].
        exfalso; exact (Hpo _ _ _ Hu eq_refl). }
      assert (Hco : forall n q, PackageSet.In q (Old.inst_real I) ->
                      Claims (withRoot I r) n q -> n <> fst r).
      { intros n [m v] Hq [E | [u Hu]] En.
        - subst m; rewrite En in Hq; exact (Hreal v Hq).
        - cbn [withRoot inst_prov] in Hu; rewrite En in Hu.
          exact (Hpn _ _ Hu). }
      split.
      - intros [Hsub Hrm Hcl Hcu Hou Hpu Hii];
          cbn [withRoot inst_real inst_deps inst_prov inst_installIf inst_root]
          in Hsub, Hrm, Hcl, Hii.
        split; [exact Hrm |]; constructor.
        + intros p Hp; apply PackageSet.remove_spec in Hp.
          destruct Hp as [Hp Hne].
          apply Hsub, PackageSet.add_spec in Hp.
          destruct Hp as [E | H]; [contradiction | exact H].
        + intros d Hd; rewrite <- (remove_twice r S) at 2.
          apply (matchDep_withRoot I r Hpo Hdo S r d (Hw d Hd)).
          apply (Hcl r d Hrm); apply DependencyRel.union_spec; right.
          apply SOwd.mem_map; exists d; split; [exact Hd | reflexivity].
        + intros p d Hp Hd; rewrite <- remove_comm.
          apply PackageSet.remove_spec in Hp.
          apply (matchDep_withRoot I r Hpo Hdo S p d (Hdn p d Hd)).
          apply (Hcl p d (proj1 Hp)); apply DependencyRel.union_spec; left.
          exact Hd.
        + intros n p q Hp Hq Cp Cq.
          apply PackageSet.remove_spec in Hp, Hq.
          exact (Hcu n p q (proj1 Hp) (proj1 Hq) Cp Cq).
        + intros n v t Hp; apply PackageSet.remove_spec in Hp.
          exact (Hou n v t (proj1 Hp)).
        + intros n p t t' Hp; apply PackageSet.remove_spec in Hp.
          exact (Hpu n p t t' (proj1 Hp)).
        + intros n v B Hr Hc.
          assert (Hn : n <> fst r)
            by (intro E; subst n; exact (Hio v B Hr)).
          apply (match_withRoot I r Hpo S n CAny Hn).
          apply (Hii n v B Hr); intros d Hd.
          apply (matchCond_withRoot I r Hpo S d (Hic _ _ _ Hr Hd)).
          exact (Hc d Hd).
      - intros [Hrm [Hsub Hw0 Hcl Hcu Hou Hpu Hii]]; constructor;
          cbn [withRoot inst_real inst_deps inst_prov inst_installIf
               inst_root].
        + intros p Hp; apply PackageSet.add_spec.
          destruct (Package.eq_dec p r) as [E | Ne]; [left; exact E |].
          right; apply Hsub, PackageSet.remove_spec; split; assumption.
        + exact Hrm.
        + intros p d Hp Hd; apply DependencyRel.union_spec in Hd.
          destruct Hd as [Hd | Hd].
          * assert (Ne : p <> r).
            { intro E; subst p; apply (Hdo (snd r) d).
              rewrite <- surjective_pairing; exact Hd. }
            apply (matchDep_withRoot I r Hpo Hdo S p d (Hdn p d Hd)).
            rewrite remove_comm.
            apply (Hcl p d); [| exact Hd].
            apply PackageSet.remove_spec; split; assumption.
          * apply SOwd.mem_map in Hd; destruct Hd as [d' [Hd' E]].
            injection E as Ep Ed; subst p d.
            apply (matchDep_withRoot I r Hpo Hdo S r d' (Hw d' Hd')).
            rewrite remove_twice.
            exact (Hw0 d' Hd').
        + intros n p q Hp Hq Cp Cq.
          destruct (Package.eq_dec p r) as [Ep | Np],
            (Package.eq_dec q r) as [Eq | Nq].
          * congruence.
          * subst p; exfalso.
            assert (Hn := Hcr n Cp); destruct Cq as [Cq | Bq].
            -- apply (Hco n q); [| exact Cq | exact Hn].
               apply Hsub, PackageSet.remove_spec; split; assumption.
            -- subst n; exact (Hpn _ _ Bq).
          * subst q; exfalso; destruct Cq as [Cq | Bq].
            -- apply (Hco n p); [| exact Cp | exact (Hcr n Cq)].
               apply Hsub, PackageSet.remove_spec; split; assumption.
            -- exact (Hpo _ _ _ Bq eq_refl).
          * apply (Hcu n p q); try assumption;
              apply PackageSet.remove_spec; split; assumption.
        + intros n v t Hp Ht.
          destruct (Package.eq_dec (n, v) r) as [E | Ne].
          * apply (Hpo _ _ _ Ht); rewrite E; reflexivity.
          * apply (Hou n v t); [| exact Ht].
            apply PackageSet.remove_spec; split; assumption.
        + intros n p t t' Hp Ht Ht'.
          destruct (Package.eq_dec p r) as [E | Ne].
          * subst p; destruct (Hpo _ _ _ Ht eq_refl).
          * apply (Hpu n p t t'); [| exact Ht | exact Ht'].
            apply PackageSet.remove_spec; split; assumption.
        + intros n v B Hr Hc.
          assert (Hn : n <> fst r)
            by (intro E; subst n; exact (Hio v B Hr)).
          apply (match_withRoot I r Hpo S n CAny Hn).
          apply (Hii n v B Hr); intros d Hd.
          apply (matchCond_withRoot I r Hpo S d (Hic _ _ _ Hr Hd)).
          exact (Hc d Hd).
    Qed.
  End Bridge.
End Alpine.
