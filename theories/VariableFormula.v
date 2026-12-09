From Stdlib Require Import MSets List.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula.
From PackageCalculus Require Signatures.

Create HintDb cmp_varf.
Create Rewrite HintDb cmp_varf.

Module VariableFormula (N V : UsualOrderedType)
    (X : FiniteUsualOrderedType) (Y : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Inductive Formula : Type :=
  | FAtom (n : N.t) (vs : VSet.t)
  | FConj (psiL psiR : Formula)
  | FDisj (psiL psiR : Formula)
  | FNeg (psi : Formula)
  | FVarCmp (x : X.t) (omega : CmpOp) (y : Y.t).

  Definition opEvalY (omega : CmpOp) (y' y : Y.t) : bool :=
    cmpOpEvalBy Y.compare omega y' y.

  Fixpoint Satisfies (S : PackageSet.t) (sigma : X.t -> Y.t) (psi : Formula) :
      Prop :=
    match psi with
    | FAtom n vs => exists v, VSet.In v vs /\ PackageSet.In (n, v) S
    | FConj psiL psiR => Satisfies S sigma psiL /\ Satisfies S sigma psiR
    | FDisj psiL psiR => Satisfies S sigma psiL \/ Satisfies S sigma psiR
    | FNeg psi' => ~ Satisfies S sigma psi'
    | FVarCmp x omega y => opEvalY omega (sigma x) y = true
    end.

  Fixpoint satisfiesb (S : PackageSet.t) (sigma : X.t -> Y.t) (psi : Formula) :
      bool :=
    match psi with
    | FAtom m vs => VSet.exists_ (fun v => PackageSet.mem (m, v) S) vs
    | FConj psiL psiR =>
        andb (satisfiesb S sigma psiL) (satisfiesb S sigma psiR)
    | FDisj psiL psiR => orb (satisfiesb S sigma psiL) (satisfiesb S sigma psiR)
    | FNeg psi' => negb (satisfiesb S sigma psi')
    | FVarCmp x omega y => opEvalY omega (sigma x) y
    end.

  Lemma satisfiesb_iff : forall S sigma psi,
      satisfiesb S sigma psi = true <-> Satisfies S sigma psi.
  Proof.
    intros S sigma psi;
      induction psi
        as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa
           | x omega y];
      simpl.
    - rewrite VSet.exists_spec'.
      split; intros [v [Hv Hm]]; exists v; split; try assumption;
        apply PackageSet.mem_spec; assumption.
    - rewrite Bool.andb_true_iff, IHa, IHb; reflexivity.
    - rewrite Bool.orb_true_iff, IHa, IHb; reflexivity.
    - rewrite Bool.negb_true_iff; split.
      + intros E Hs; apply IHa in Hs; congruence.
      + intro Hn; destruct (satisfiesb S sigma psi') eqn:E; [| reflexivity].
        exfalso; apply Hn, IHa; reflexivity.
    - reflexivity.
  Qed.

  Lemma satisfiesb_false_iff : forall S sigma psi,
      satisfiesb S sigma psi = false <-> ~ Satisfies S sigma psi.
  Proof.
    intros S sigma psi; split.
    - intros E Hs; apply satisfiesb_iff in Hs; congruence.
    - intro Hn; destruct (satisfiesb S sigma psi) eqn:E; [| reflexivity].
      exfalso; apply Hn, satisfiesb_iff; exact E.
  Qed.

  Lemma satisfies_double_neg : forall S sigma psi,
      ~ ~ Satisfies S sigma psi -> Satisfies S sigma psi.
  Proof.
    intros S sigma psi Hnn; destruct (satisfiesb S sigma psi) eqn:E.
    - apply satisfiesb_iff; exact E.
    - exfalso; apply Hnn, satisfiesb_false_iff; exact E.
  Qed.

  Module VariableComparison := TripleUOT X ComparisonOperatorOT Y.
  Module VariableComparisonFacts := UOTCompareFacts VariableComparison.
  Module NFacts := UOTCompareFacts N.
  Module VSetFacts := UOTCompareFacts VSet.AsUOT.
  #[local] Hint Rewrite NFacts.compare_eq_iff : cmp_varf.
  #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_varf.
  #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_varf.

  Module VariableFormulaComp <: ComparableType.
    Definition t := Formula.
    Definition rank (psi : Formula) : nat :=
      match psi with
      | FAtom _ _ => 0 | FConj _ _ => 1 | FDisj _ _ => 2 | FNeg _ => 3
      | FVarCmp _ _ _ => 4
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
          | FVarCmp x1 o1 y1, FVarCmp x2 o2 y2 =>
              VariableComparison.compare (x1, (o1, y1)) (x2, (o2, y2))
          | _, _ => Eq
          end
      | c => c
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof.
      intros x; induction x
        as [n1 vs1 | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa
           | x1 o1 y1];
        intros y; destruct y as [n2 vs2 | a2 b2 | a2 b2 | a2 | x2 o2 y2]; simpl;
        try (split; intro H; congruence).
      - rewrite lex_eq_iff, NFacts.compare_eq_iff, VSetFacts.compare_eq_iff;
          split; intro H; [destruct H; congruence | injection H as -> ->; auto].
      - rewrite lex_eq_iff, IHa, IHb;
          split; intro H; [destruct H; congruence | injection H as -> ->; auto].
      - rewrite lex_eq_iff, IHa, IHb;
          split; intro H; [destruct H; congruence | injection H as -> ->; auto].
      - rewrite IHa; split; intro H; congruence.
      - rewrite VariableComparisonFacts.compare_eq_iff; split;
          intro H; congruence.
    Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof.
      intros x; induction x
        as [n1 vs1 | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa
           | x1 o1 y1];
        intros y; destruct y as [n2 vs2 | a2 b2 | a2 b2 | a2 | x2 o2 y2]; simpl;
        try reflexivity.
      - rewrite lex_opp, NFacts.compare_antisym, VSetFacts.compare_antisym;
          reflexivity.
      - rewrite lex_opp, IHa, IHb; reflexivity.
      - rewrite lex_opp, IHa, IHb; reflexivity.
      - apply IHa.
      - apply VariableComparisonFacts.compare_antisym.
    Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof.
      intros x; induction x
        as [n1 vs1 | a1 IHa b1 IHb | a1 IHa b1 IHb | a1 IHa | x1 o1 y1];
        intros y z; destruct y as [n2 vs2 | a2 b2 | a2 b2 | a2 | x2 o2 y2],
          z as [n3 vs3 | a3 b3 | a3 b3 | a3 | x3 o3 y3]; simpl; intros H1 H2;
        try congruence.
      - exact (lex_lt_trans NFacts.compare_eq_iff
          (NFacts.compare_lt_trans _ _ _)
                 (VSetFacts.compare_lt_trans _ _ _) H1 H2).
      - exact (lex_lt_trans compare_eq_iff (IHa _ _) (IHb _ _) H1 H2).
      - exact (lex_lt_trans compare_eq_iff (IHa _ _) (IHb _ _) H1 H2).
      - exact (IHa _ _ H1 H2).
      - exact (VariableComparisonFacts.compare_lt_trans _ _ _ H1 H2).
    Qed.
  End VariableFormulaComp.
  Module VariableFormulaOT := UOTFromCompare VariableFormulaComp.

  Module Dependee := VariableFormulaOT.
  Module DependencyElt := PairUOT Package Dependee.
  Module DependencyRel := FSetUOT DependencyElt.
  Module YSet := FSetUOT Y.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : DependencyRel.t
    ; inst_dom : X.t -> YSet.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) (sigma : X.t -> Y.t) :
      Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_formula_closure :
        forall p, PackageSet.In p S ->
        forall psi : Formula, DependencyRel.In (p, psi) (inst_deps I) ->
          Satisfies S sigma psi
    ; res_version_unique : Source.VersionUnique S
    ; res_assignment_mem : forall x, YSet.In (sigma x) (inst_dom I x) }.

  Module NX := SumUOT N X.
  Module VY := SumUOT V Y.

  Module Absent <: AbsentNames NX.
    Definition hasAbsent (n : NX.t) : bool :=
      match n with inl _ => true | inr _ => false end.
  End Absent.

  Module FormulaCalculus := FormulaCalculus NX VY Absent.

  Module Reduction.
    Module Reduced := FormulaCalculus.Reduction.Reduced.
    Module Name := FormulaCalculus.Reduction.Name.
    Module Version := FormulaCalculus.Reduction.Version.
    Module NSet := Source.NSet.

    Definition liftPkg (p : Package.t) : FormulaCalculus.Package.t :=
        (inl (fst p), inl (snd p)).

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
      FormulaCalculus.Reduction.embedPkg (liftPkg p).

    Module SOvl := SetOps V VY VSet FormulaCalculus.VSet.
    Definition liftVS (vs : VSet.t) : FormulaCalculus.VSet.t := SOvl.map inl vs.

    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      FormulaCalculus.Reduction.embedVS (liftVS vs).

    Module SOyl := SetOps Y VY YSet FormulaCalculus.VSet.
    Definition cmpVersionSet (Y_x : X.t -> YSet.t) (x : X.t) (omega : CmpOp)
        (y : Y.t) : FormulaCalculus.VSet.t :=
      SOyl.filterMap (fun y' =>
          if opEvalY omega y' y then Some (inr y') else None)
        (Y_x x).

    Fixpoint liftFormula (Y_x : X.t -> YSet.t) (psi : Formula) :
        FormulaCalculus.Formula :=
      match psi with
      | FAtom m vs => FormulaCalculus.FAtom (inl m) (liftVS vs)
      | FConj psiL psiR =>
          FormulaCalculus.FConj (liftFormula Y_x psiL) (liftFormula Y_x psiR)
      | FDisj psiL psiR =>
          FormulaCalculus.FDisj (liftFormula Y_x psiL) (liftFormula Y_x psiR)
      | FNeg psi' => FormulaCalculus.FNeg (liftFormula Y_x psi')
      | FVarCmp x omega y =>
          FormulaCalculus.FAtom (inr x) (cmpVersionSet Y_x x omega y)
      end.

    Module SOyp :=
      SetOps Y FormulaCalculus.Package YSet FormulaCalculus.PackageSet.
    Definition varPkgs (Y_x : X.t -> YSet.t) : FormulaCalculus.PackageSet.t :=
      List.fold_right (fun x acc =>
          FormulaCalculus.PackageSet.union
            (SOyp.map (fun y => (inr x, inr y)) (Y_x x)) acc)
        FormulaCalculus.PackageSet.empty X.enum.

    Module SOpl :=
      SetOps Package FormulaCalculus.Package PackageSet
      FormulaCalculus.PackageSet.
    Definition liftReal (Y_x : X.t -> YSet.t) (R : PackageSet.t) :
        FormulaCalculus.PackageSet.t :=
      FormulaCalculus.PackageSet.union (SOpl.map liftPkg R) (varPkgs Y_x).

    Module SOdl :=
      SetOps DependencyElt FormulaCalculus.DependencyElt DependencyRel
      FormulaCalculus.DependencyRel.
    Definition liftDeps (Y_x : X.t -> YSet.t) (D : DependencyRel.t) :
        FormulaCalculus.DependencyRel.t :=
      SOdl.map (fun e => (liftPkg (fst e), liftFormula Y_x (snd e))) D.

    Definition liftOracle (Y_x : X.t -> YSet.t) (Vq : N.t -> VSet.t)
        (n : NX.t) : FormulaCalculus.VSet.t :=
      match n with
      | inl m => liftVS (Vq m)
      | inr x => SOyl.map inr (Y_x x)
      end.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      FormulaCalculus.Reduction.reduceReal
        (FormulaCalculus.MkInst (liftReal (inst_dom I) (inst_real I))
           (liftDeps (inst_dom I) (inst_deps I)) (liftPkg (inst_root I))).

    Definition reduceDepsBy (Y_x : X.t -> YSet.t) (Vq : N.t -> VSet.t)
        (D : DependencyRel.t) : Reduced.DependencyRel.t :=
      FormulaCalculus.Reduction.reduceDepsBy (liftOracle Y_x Vq)
        (liftDeps Y_x D).

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      FormulaCalculus.Reduction.reduceDeps
        (FormulaCalculus.MkInst (liftReal (inst_dom I) (inst_real I))
           (liftDeps (inst_dom I) (inst_deps I)) (liftPkg (inst_root I))).

    Lemma mem_liftVS : forall vs u,
        FormulaCalculus.VSet.In u (liftVS vs) <-> exists v,
          VSet.In v vs /\ u = inl v.
    Proof. intros vs u; unfold liftVS; apply SOvl.mem_map. Qed.

    Lemma mem_cmpVersionSet : forall Y_x x omega y u,
        FormulaCalculus.VSet.In u (cmpVersionSet Y_x x omega y) <->
        exists y', YSet.In y' (Y_x x) /\ opEvalY omega y' y = true /\
          u = inr y'.
    Proof.
      intros Y_x x omega y u; unfold cmpVersionSet; rewrite SOyl.mem_filterMap.
      split.
      - intros [y' [Hy' He]]; destruct (opEvalY omega y' y) eqn:Ho;
          [| discriminate He].
        injection He as <-; exists y'; auto.
      - intros [y' [Hy' [Ho ->]]]; exists y'; split; [exact Hy' |].
        rewrite Ho; reflexivity.
    Qed.

    Lemma mem_varPkgs : forall Y_x q,
        FormulaCalculus.PackageSet.In q (varPkgs Y_x) <->
        exists x y, YSet.In y (Y_x x) /\ q = (inr x, inr y).
    Proof.
      intros Y_x q; unfold varPkgs.
      assert (H : forall l, FormulaCalculus.PackageSet.In q
                    (List.fold_right (fun x acc =>
                        FormulaCalculus.PackageSet.union
                          (SOyp.map (fun y => (inr x, inr y)) (Y_x x)) acc)
                       FormulaCalculus.PackageSet.empty l) <->
                  exists x y, List.In x l /\ YSet.In y (Y_x x) /\
                              q = (inr x, inr y)).
      { induction l as [| x0 l IH]; cbn [List.fold_right].
        - split; [intro Hq; destruct (SOyp.empty_in _ Hq) |].
          intros [x [y [[] _]]].
        - rewrite FormulaCalculus.PackageSet.union_spec,
            SOyp.mem_map, IH; split.
          + intros [[y [Hy ->]] | [x [y [Hx Hy]]]].
            * exists x0, y; split; [left; reflexivity | auto].
            * exists x, y; split; [right; exact Hx | exact Hy].
          + intros [x [y [[<- | Hx] [Hy ->]]]].
            * left; exists y; auto.
            * right; exists x, y; auto. }
      rewrite H; split.
      - intros [x [y [_ Hy]]]; exists x, y; exact Hy.
      - intros [x [y Hy]]; exists x, y; split; [apply X.enum_complete | ].
        exact Hy.
    Qed.

    Lemma mem_liftReal : forall Y_x R q,
        FormulaCalculus.PackageSet.In q (liftReal Y_x R) <->
        (exists n v, PackageSet.In (n, v) R /\ q = (inl n, inl v)) \/
        (exists x y, YSet.In y (Y_x x) /\ q = (inr x, inr y)).
    Proof.
      intros Y_x R q; unfold liftReal.
      rewrite FormulaCalculus.PackageSet.union_spec, SOpl.mem_map, mem_varPkgs.
      apply or_iff_compat_r; split.
      - intros [[n v] [Hp ->]]; exists n, v; split; [exact Hp | reflexivity].
      - intros [n [v [Hp ->]]]; exists (n, v); split; [exact Hp | reflexivity].
    Qed.

    Lemma mem_liftDeps : forall Y_x D e,
        FormulaCalculus.DependencyRel.In e (liftDeps Y_x D) <->
        exists p psi, DependencyRel.In (p, psi) D /\
          e = (liftPkg p, liftFormula Y_x psi).
    Proof.
      intros Y_x D e; unfold liftDeps; rewrite SOdl.mem_map; split.
      - intros [[p psi] [He ->]]; exists p, psi; split;
          [exact He | reflexivity].
      - intros [p [psi [He ->]]]; exists (p, psi); split;
          [exact He | reflexivity].
    Qed.

    Lemma versions_liftReal : forall Y_x R n,
        FormulaCalculus.Source.versions (liftReal Y_x R) n =
          liftOracle Y_x (Source.versions R) n.
    Proof.
      intros Y_x R n; apply FormulaCalculus.VSet.ext; intro w.
      rewrite FormulaCalculus.Source.mem_versions, mem_liftReal.
      destruct n as [m | x]; cbn [liftOracle].
      - rewrite mem_liftVS; split.
        + intros [[m' [v [Hp E]]] | [x [y [_ E]]]]; [| discriminate E].
          injection E as -> ->; exists v; split; [| reflexivity].
          apply Source.mem_versions; exact Hp.
        + intros [v [Hv ->]]; left; exists m, v; split; [| reflexivity].
          apply Source.mem_versions; exact Hv.
      - rewrite SOyl.mem_map; split.
        + intros [[m' [v [_ E]]] | [x' [y [Hy E]]]]; [discriminate E |].
          injection E as -> ->; exists y; auto.
        + intros [y [Hy ->]]; right; exists x, y; auto.
    Qed.

    Lemma reduceDeps_by : forall I,
        reduceDeps I =
        reduceDepsBy (inst_dom I) (Source.versions (inst_real I)) (inst_deps I).
    Proof.
      intros I;
        unfold reduceDeps, reduceDepsBy, FormulaCalculus.Reduction.reduceDeps;
        cbn [FormulaCalculus.inst_real FormulaCalculus.inst_deps].
      apply FormulaCalculus.Reduction.Locality.reduceDepsBy_agree; intros n _.
      apply versions_liftReal.
    Qed.

    Definition tryInvPkg (p' : Reduced.Package.t) : option Package.t :=
      match p' with
      | (Name.Orig (inl m), Version.Orig (inl v)) => Some (m, v)
      | _ => None
      end.

    Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
    Proof. intros [m v]; reflexivity. Qed.

    Lemma tryInvPkg_some : forall (p' : Reduced.Package.t) (p : Package.t),
        tryInvPkg p' = Some p -> embedPkg p = p'.
    Proof.
      intros [[[n' | x'] | chis] [[v' | y'] | i |]] p H; cbn [tryInvPkg] in H;
        try discriminate.
      injection H as <-; reflexivity.
    Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedPkg (inst_root I)).

    Module SOtp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
    Definition variableFormulaResolution (S : Reduced.PackageSet.t) :
        PackageSet.t :=
      SOtp.filterMap tryInvPkg S.

    Lemma mem_variableFormulaResolution :
        forall (S : Reduced.PackageSet.t) (p : Package.t),
        PackageSet.In p (variableFormulaResolution S) <->
        Reduced.PackageSet.In (embedPkg p) S.
    Proof.
      unfold variableFormulaResolution.
      exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Module SOty := SetOps Reduced.Package Y Reduced.PackageSet YSet.
    Definition assignCand (S : Reduced.PackageSet.t) (x : X.t) : YSet.t :=
      SOty.filterMap (fun p' =>
          match p' with
          | (Name.Orig (inr x'), Version.Orig (inr y)) =>
              if X.eq_dec x' x then Some y else None
          | _ => None
          end)
        S.

    Definition assignment (y0 : Y.t) (Y_x : X.t -> YSet.t)
        (S : Reduced.PackageSet.t) (x : X.t) : Y.t :=
      match YSet.min_elt (assignCand S x) with
      | Some y => y
      | None =>
          match YSet.min_elt (Y_x x) with
          | Some y => y
          | None => y0
          end
      end.

    Lemma mem_assignCand : forall S x y,
        YSet.In y (assignCand S x) <->
        Reduced.PackageSet.In (Name.Orig (inr x), Version.Orig (inr y)) S.
    Proof.
      intros S x y; unfold assignCand; rewrite SOty.mem_filterMap.
      split.
      - intros [[[[n' | x'] | chis] [[v' | y'] | i |]] [Hp' Hin]];
          cbn beta iota in Hin; try discriminate.
        destruct (X.eq_dec x' x) as [-> | NE]; [| discriminate].
        injection Hin as <-; exact Hp'.
      - intro H; exists (Name.Orig (inr x), Version.Orig (inr y));
          split; [exact H | cbn beta iota].
        destruct (X.eq_dec x x) as [_ | NE];
          [reflexivity | contradiction NE; reflexivity].
    Qed.

    Lemma assignment_at : forall y0 Y_x S x y,
        Reduced.VersionUnique S ->
        Reduced.PackageSet.In (Name.Orig (inr x), Version.Orig (inr y)) S ->
        assignment y0 Y_x S x = y.
    Proof.
      intros y0 Y_x S x y Huniq Hin; unfold assignment.
      destruct (YSet.min_elt (assignCand S x)) as [y' |] eqn:E.
      - apply YSet.min_elt_spec1, mem_assignCand in E.
        assert (Ey' := Huniq _ _ _ E Hin); injection Ey' as ->; reflexivity.
      - exfalso; apply YSet.min_elt_spec3 in E.
        exact (E y (proj2 (mem_assignCand S x y) Hin)).
    Qed.

    Definition assignPkgs (sigma : X.t -> Y.t) : FormulaCalculus.PackageSet.t :=
      List.fold_right
        (fun x acc => FormulaCalculus.PackageSet.add (inr x, inr (sigma x)) acc)
        FormulaCalculus.PackageSet.empty X.enum.

    Lemma mem_assignPkgs : forall sigma q,
        FormulaCalculus.PackageSet.In q (assignPkgs sigma) <->
        exists x, q = (inr x, inr (sigma x)).
    Proof.
      intros sigma q; unfold assignPkgs.
      assert (H : forall l, FormulaCalculus.PackageSet.In q
                    (List.fold_right (fun x acc =>
                        FormulaCalculus.PackageSet.add
                          (inr x, inr (sigma x)) acc)
                       FormulaCalculus.PackageSet.empty l) <->
                  exists x, List.In x l /\ q = (inr x, inr (sigma x))).
      { induction l as [| x0 l IH]; cbn [List.fold_right].
        - split; [intro Hq; destruct (SOyp.empty_in _ Hq) |].
          intros [x [[] _]].
        - rewrite SOyp.add_in, IH; split.
          + intros [-> | [x [Hx ->]]];
              [exists x0; split; [left |]; reflexivity
              | exists x; split; [right; exact Hx | reflexivity]].
          + intros [x [[<- | Hx] ->]]; [left; reflexivity |].
            right; exists x; auto. }
      rewrite H; split.
      - intros [x [_ ->]]; exists x; reflexivity.
      - intros [x ->]; exists x; split; [apply X.enum_complete | reflexivity].
    Qed.

    Definition liftModel (S : PackageSet.t) (sigma : X.t -> Y.t) :
        FormulaCalculus.PackageSet.t :=
      FormulaCalculus.PackageSet.union (SOpl.map liftPkg S) (assignPkgs sigma).

    Lemma mem_liftModel_inl : forall S sigma m w,
        FormulaCalculus.PackageSet.In (inl m, w) (liftModel S sigma) <->
        exists v, w = inl v /\ PackageSet.In (m, v) S.
    Proof.
      intros S sigma m w; unfold liftModel.
      rewrite FormulaCalculus.PackageSet.union_spec, SOpl.mem_map,
        mem_assignPkgs; split.
      - intros [[[m' v] [Hp E]] | [x E]]; [| discriminate E].
        unfold liftPkg in E; cbn [fst snd] in E; injection E as <- ->.
        exists v; split; [reflexivity | exact Hp].
      - intros [v [-> Hp]]; left; exists (m, v); split; [exact Hp |].
        reflexivity.
    Qed.

    Lemma mem_liftModel_inr : forall S sigma x w,
        FormulaCalculus.PackageSet.In (inr x, w) (liftModel S sigma) <-> w =
          inr (sigma x).
    Proof.
      intros S sigma x w; unfold liftModel.
      rewrite FormulaCalculus.PackageSet.union_spec, SOpl.mem_map,
        mem_assignPkgs; split.
      - intros [[p [_ E]] | [x' E]]; [unfold liftPkg in E; discriminate E |].
        injection E as <- ->; reflexivity.
      - intros ->; right; exists x; reflexivity.
    Qed.

    Lemma satisfies_liftFormula : forall Y_x S sigma psi,
        (forall x, YSet.In (sigma x) (Y_x x)) ->
        (Satisfies S sigma psi <->
         FormulaCalculus.Satisfies (liftModel S sigma) (liftFormula Y_x psi)).
    Proof.
      intros Y_x S sigma psi Hs;
        induction psi
          as [m vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa
             | x omega y];
        cbn [Satisfies FormulaCalculus.Satisfies liftFormula].
      - split.
        + intros [v [Hv Hm]]; exists (inl v); split;
            [apply mem_liftVS; exists v; auto |].
          apply mem_liftModel_inl; exists v; auto.
        + intros [w [Hw Hm]]; apply mem_liftVS in Hw.
          destruct Hw as [v [Hv ->]]; apply mem_liftModel_inl in Hm.
          destruct Hm as [v' [E Hm]]; injection E as <-.
          exists v; auto.
      - rewrite IHa, IHb; reflexivity.
      - rewrite IHa, IHb; reflexivity.
      - rewrite IHa; reflexivity.
      - split.
        + intro Ho; exists (inr (sigma x)); split;
            [apply mem_cmpVersionSet; exists (sigma x); auto |].
          apply mem_liftModel_inr; reflexivity.
        + intros [w [Hw Hm]]; apply mem_liftModel_inr in Hm; subst w.
          apply mem_cmpVersionSet in Hw.
          destruct Hw as [y' [_ [Ho E]]]; injection E as <-; exact Ho.
    Qed.

    Theorem variable_formula_soundness :
      forall (y0 : Y.t) I,
        (forall x, exists y, YSet.In y (inst_dom I x)) ->
        forall (S : Reduced.PackageSet.t),
          Reduced.IsResolution (reduce I) S ->
          IsResolution I (variableFormulaResolution S)
            (assignment y0 (inst_dom I) S).
    Proof.
      intros y0 [R D Y_x r] Hne S Hres; cbn [inst_dom] in *.
      set (sigma := assignment y0 Y_x S).
      assert (Hres' := Hres); destruct Hres' as [Hsub Hroot Hdep Huniq].
      unfold reduce in Hsub, Hroot, Hdep;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root]
          in Hsub, Hroot, Hdep.
      assert (Hreal : forall n w,
                 Reduced.PackageSet.In (Name.Orig n, Version.Orig w) S ->
                 FormulaCalculus.PackageSet.In (n, w) (liftReal Y_x R)).
      { intros n w H.
        exact (FormulaCalculus.Reduction.embedPkg_mem_reduceReal (n, w) _
          (Hsub _ H)). }
      assert (Hsig : forall x, YSet.In (sigma x) (Y_x x)).
      { intro x; unfold sigma, assignment.
        destruct (YSet.min_elt (assignCand S x)) as [y |] eqn:E.
        - apply YSet.min_elt_spec1, mem_assignCand, Hreal, mem_liftReal in E.
          destruct E as [[m [v [_ E]]] | [x' [y' [Hy E]]]]; [discriminate E |].
          injection E as -> ->; exact Hy.
        - destruct (Hne x) as [y' Hy'].
          destruct (YSet.min_elt (Y_x x)) as [y |] eqn:E2.
          + exact (YSet.min_elt_spec1 E2).
          + exfalso; apply YSet.min_elt_spec3 in E2; exact (E2 y' Hy'). }
      set (S_Psi := liftModel (variableFormulaResolution S) sigma).
      assert (HM : FormulaCalculus.Reduction.AgreesOn S S_Psi).
      { intros [m | x] w Hn; unfold S_Psi.
        - rewrite mem_liftModel_inl; destruct w as [v | y]; split.
          + intros [v' [E Hv]]; injection E as <-.
            apply mem_variableFormulaResolution in Hv; exact Hv.
          + intro Hv; exists v; split; [reflexivity |].
            apply mem_variableFormulaResolution; exact Hv.
          + intros [v' [E _]]; discriminate E.
          + intro H; apply Hreal, mem_liftReal in H.
            destruct H as [[m' [v' [_ E]]] | [x [y' [_ E]]]];
              discriminate E.
        - rewrite mem_liftModel_inr.
          destruct Hn as [Hn | [u Hu]];
            [cbv [Absent.hasAbsent] in Hn; discriminate Hn |].
          assert (Hu' := Hreal _ _ Hu); apply mem_liftReal in Hu'.
          destruct Hu' as [[m' [v' [_ E]]] | [x' [y [_ E]]]];
            [discriminate E |].
          injection E as <- ->.
          assert (Hs : sigma x = y)
            by exact (assignment_at y0 Y_x S x y Huniq Hu).
          rewrite Hs; split.
          + intros ->; exact Hu.
          + intro Hw; assert (E := Huniq _ _ _ Hu Hw).
            injection E as E'; exact (eq_sym E'). }
      constructor; cbn [inst_real inst_deps inst_dom inst_root].
      - intros [m v] Hp; apply mem_variableFormulaResolution in Hp.
        apply (Hreal (inl m) (inl v)), mem_liftReal in Hp.
        destruct Hp as [[m' [v' [Hp E]]] | [x [y [_ E]]]]; [| discriminate E].
        injection E as <- <-; exact Hp.
      - apply mem_variableFormulaResolution; exact Hroot.
      - intros p Hp psi Hdf.
        apply (satisfies_liftFormula Y_x _ sigma psi Hsig).
        apply (FormulaCalculus.Reduction.package_formula_soundness_agree
                 (FormulaCalculus.MkInst (liftReal Y_x R) (liftDeps Y_x D)
                    (liftPkg r))
                 S S_Psi Hres HM (liftPkg p) (liftFormula Y_x psi)).
        + apply FormulaCalculus.Reduction.mem_packageFormulaResolution.
          apply mem_variableFormulaResolution in Hp; exact Hp.
        + apply mem_liftDeps; exists p, psi; auto.
      - intros m v v' Hv Hv'.
        apply mem_variableFormulaResolution in Hv, Hv'.
        unfold embedPkg, FormulaCalculus.Reduction.embedPkg, liftPkg in Hv, Hv'.
        cbn [fst snd] in Hv, Hv'.
        assert (E := Huniq _ _ _ Hv Hv'); injection E as E; exact E.
      - exact Hsig.
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t)
        (sigma : X.t -> Y.t) : Reduced.PackageSet.t :=
      FormulaCalculus.Reduction.coreResolution
        (FormulaCalculus.MkInst (liftReal (inst_dom I) (inst_real I))
           (liftDeps (inst_dom I) (inst_deps I)) (liftPkg (inst_root I)))
        (liftModel S sigma).

    Theorem variable_formula_completeness :
      forall I (S : PackageSet.t) (sigma : X.t -> Y.t),
        IsResolution I S sigma ->
        Reduced.IsResolution (reduce I) (coreResolution I S sigma).
    Proof.
      intros [R D Y_x r] S sigma [Hsub Hroot Hclo Huniq Hs];
        cbn [inst_real inst_deps inst_dom inst_root] in *.
      apply (FormulaCalculus.Reduction.formula_calculus_completeness
               (FormulaCalculus.MkInst (liftReal Y_x R) (liftDeps Y_x D)
                  (liftPkg r))
               (liftModel S sigma)).
      - constructor;
          cbn [FormulaCalculus.inst_real FormulaCalculus.inst_deps
               FormulaCalculus.inst_root].
        + intros [[m | x] w] Hq; apply mem_liftReal.
          * apply mem_liftModel_inl in Hq; destruct Hq as [v [-> Hv]].
            left; exists m, v; split; [exact (Hsub _ Hv) | reflexivity].
          * apply mem_liftModel_inr in Hq; subst w.
            right; exists x, (sigma x); auto.
        + apply mem_liftModel_inl; exists (snd r); split; [reflexivity |].
          destruct r as [n_r v_r]; exact Hroot.
        + intros [[m | x] w] Hq psi' Hpsi'.
          * apply mem_liftModel_inl in Hq; destruct Hq as [v [-> Hv]].
            apply mem_liftDeps in Hpsi';
              destruct Hpsi' as [[m' v'] [psi [Hd E]]].
            unfold liftPkg in E; cbn [fst snd] in E.
            injection E as <- <- ->.
            apply (satisfies_liftFormula Y_x S sigma psi Hs).
            exact (Hclo _ Hv psi Hd).
          * apply mem_liftDeps in Hpsi'; destruct Hpsi' as [p [psi [_ E]]].
            unfold liftPkg in E; discriminate E.
        + intros [m | x] w w' Hw Hw'.
          * apply mem_liftModel_inl in Hw, Hw'.
            destruct Hw as [v [-> Hv]]; destruct Hw' as [v' [-> Hv']].
            rewrite (Huniq _ _ _ Hv Hv'); reflexivity.
          * apply mem_liftModel_inr in Hw, Hw'; congruence.
      - intros [m | x] _ Ha; [cbv [Absent.hasAbsent] in Ha; discriminate Ha |].
        exists (inr (sigma x)); apply mem_liftModel_inr; reflexivity.
    Qed.

    Theorem variable_formula_retraction : forall y0 I S sigma,
        variableFormulaResolution (coreResolution I S sigma) = S /\
        forall x,
          assignment y0 (inst_dom I) (coreResolution I S sigma) x = sigma x.
    Proof.
      intros y0 I S sigma; split.
      { apply PackageSet.ext; intros [m v].
        rewrite mem_variableFormulaResolution; unfold embedPkg, coreResolution.
        rewrite <- FormulaCalculus.Reduction.mem_packageFormulaResolution,
          FormulaCalculus.Reduction.package_formula_retraction.
        unfold liftPkg; cbn [fst snd]; rewrite mem_liftModel_inl; split.
        - intros [v' [E Hv]]; injection E as <-; exact Hv.
        - intro Hv; exists v; split; [reflexivity | exact Hv]. }
      intro x.
      assert (Hc : forall y,
                 YSet.In y (assignCand (coreResolution I S sigma) x) <->
                 y = sigma x).
      { intro y; rewrite mem_assignCand; unfold coreResolution.
        change (Name.Orig (inr x), Version.Orig (inr y))
          with (FormulaCalculus.Reduction.embedPkg (inr x, inr y)).
        rewrite <- FormulaCalculus.Reduction.mem_packageFormulaResolution,
          FormulaCalculus.Reduction.package_formula_retraction,
          mem_liftModel_inr.
        split; [intro E; injection E as -> | intros ->]; reflexivity. }
      unfold assignment.
      destruct (YSet.min_elt (assignCand (coreResolution I S sigma) x))
        as [y |] eqn:E.
      - apply YSet.min_elt_spec1, Hc in E; exact E.
      - exfalso; apply YSet.min_elt_spec3 in E.
        exact (E (sigma x) (proj2 (Hc _) eq_refl)).
    Qed.

    Module Locality.
      Module PackageSetFibred := FibredRel N V Package PackageSet.
      Module DependencyRelFibred :=
        FibredRel Package Dependee DependencyElt DependencyRel.

      Fixpoint ownNegNames (psi : Formula) : NSet.t :=
        match psi with
        | FAtom _ _ => NSet.empty
        | FConj psiL psiR => NSet.union (ownNegNames psiL) (ownNegNames psiR)
        | FDisj _ _ => NSet.empty
        | FNeg psi' => ownNegNamesNeg psi'
        | FVarCmp _ _ _ => NSet.empty
        end
      with ownNegNamesNeg (psi : Formula) : NSet.t :=
        match psi with
        | FAtom m _ => NSet.singleton m
        | FConj _ _ => NSet.empty
        | FDisj psiL psiR =>
            NSet.union (ownNegNamesNeg psiL) (ownNegNamesNeg psiR)
        | FNeg psi' => ownNegNames psi'
        | FVarCmp _ _ _ => NSet.empty
        end.

      Module SOen := SetOps DependencyElt N DependencyRel NSet.
      Definition ownNegDepNames (D : DependencyRel.t) : NSet.t :=
        SOen.unionMap (fun e => ownNegNames (snd e)) D.

      Definition valuesAt (Y_x : X.t -> YSet.t) (x : X.t) : X.t -> YSet.t :=
        fun x' => if X.eq_dec x x' then Y_x x else YSet.empty.

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := DependencyRel.empty
         ; inst_dom := fun _ => YSet.empty
         ; inst_root := inst_root I |}.

      Definition varSubInst (I : Inst) (x : X.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRel.empty
         ; inst_dom := valuesAt (inst_dom I) x
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real :=
             Source.namePreimage (inst_real I)
               (ownNegDepNames (DependencyRelFibred.tailFibre (inst_deps I) p))
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_dom := inst_dom I
         ; inst_root := inst_root I |}.

      Lemma ownNegNames_liftFormula : forall Y_x psi m,
          (FormulaCalculus.Reduction.NSet.In (inl m)
             (FormulaCalculus.Reduction.Locality.ownNegNames
               (liftFormula Y_x psi)) ->
           NSet.In m (ownNegNames psi)) /\
          (FormulaCalculus.Reduction.NSet.In (inl m)
             (FormulaCalculus.Reduction.Locality.ownNegNamesNeg
               (liftFormula Y_x psi)) ->
           NSet.In m (ownNegNamesNeg psi)).
      Proof.
        intros Y_x psi m;
          induction psi
            as [o vs | psiL IHa psiR IHb | psiL IHa psiR IHb | psi' IHa
               | x omega y];
          cbn [liftFormula FormulaCalculus.Reduction.Locality.ownNegNames
               FormulaCalculus.Reduction.Locality.ownNegNamesNeg ownNegNames
                 ownNegNamesNeg];
          split; intro H;
          try (destruct (FormulaCalculus.Reduction.NSet.empty_spec H)).
        - apply FormulaCalculus.Reduction.NSet.singleton_spec in H;
            injection H as ->.
          apply NSet.singleton_spec; reflexivity.
        - apply FormulaCalculus.Reduction.NSet.union_spec in H;
            apply NSet.union_spec.
          destruct H as [H | H];
            [left; exact (proj1 IHa H) | right; exact (proj1 IHb H)].
        - apply FormulaCalculus.Reduction.NSet.union_spec in H;
            apply NSet.union_spec.
          destruct H as [H | H];
            [left; exact (proj2 IHa H) | right; exact (proj2 IHb H)].
        - exact (proj2 IHa H).
        - exact (proj1 IHa H).
        - apply FormulaCalculus.Reduction.NSet.singleton_spec in H;
            discriminate H.
      Qed.

      Lemma ownNegDepNames_liftDeps : forall Y_x D m,
          FormulaCalculus.Reduction.NSet.In (inl m)
            (FormulaCalculus.Reduction.Locality.ownNegDepNames
              (liftDeps Y_x D)) ->
          NSet.In m (ownNegDepNames D).
      Proof.
        intros Y_x D m Hn.
        apply FormulaCalculus.Reduction.Locality.mem_ownNegDepNames in Hn.
        destruct Hn as [p' [psi' [Hpsi' Hm]]]; apply mem_liftDeps in Hpsi'.
        destruct Hpsi' as [p [psi [Hf E]]]; injection E as _ ->.
        apply SOen.mem_unionMap; exists (p, psi); split; [exact Hf |].
        exact (proj1 (ownNegNames_liftFormula Y_x psi m) Hm).
      Qed.

      Lemma liftDeps_tailFibre : forall Y_x D (m : N.t) (v : V.t),
          FormulaCalculus.Reduction.Locality.DependencyRelFibred.tailFibre
            (liftDeps Y_x D)
            (inl m, inl v) =
          liftDeps Y_x (DependencyRelFibred.tailFibre D (m, v)).
      Proof.
        intros Y_x D m v; apply FormulaCalculus.DependencyRel.ext;
          intros [p' psi'].
        rewrite FormulaCalculus.Reduction.Locality.DependencyRelFibred.mem_tailFibre, !mem_liftDeps.
        split.
        - intros [[[m' v'] [psi [Hd E]]] ->].
          unfold liftPkg in E; cbn [fst snd] in E; injection E as <- <- ->.
          exists (m, v), psi; split; [| reflexivity].
          apply DependencyRelFibred.mem_tailFibre; split;
            [exact Hd | reflexivity].
        - intros [p [psi [Hd E]]].
          apply DependencyRelFibred.mem_tailFibre in Hd; destruct Hd as [Hd ->].
          injection E as -> ->.
          split; [exists (m, v), psi; split; [exact Hd | reflexivity] |].
          reflexivity.
      Qed.

      Theorem versions_lookupOrig :
        forall I (m : N.t) (u : V.t) (n : N.t),
          PackageSet.In (m, u) (inst_real I) ->
          (exists p vs,
              Reduced.DependencyRel.In (p, (Name.Orig (inl n), vs))
                (reduceDeps I)) \/
          n = m ->
          Reduced.versions (reduceReal I) (Name.Orig (inl n)) =
          Reduced.VSet.add Version.Bot
            (Reduced.versions (reduceReal (nameSubInst I n))
               (Name.Orig (inl n))).
      Proof.
        intros [R D Y_x r] m u n Hr Hreach; unfold nameSubInst;
          cbn [inst_real inst_deps inst_dom inst_root] in *.
        assert (Hr' :
          FormulaCalculus.PackageSet.In (inl m, inl u) (liftReal Y_x R))
          by (apply mem_liftReal; left; exists m, u;
              split; [exact Hr | reflexivity]).
        unfold reduceReal; cbn [inst_real inst_deps inst_dom inst_root].
        rewrite (FormulaCalculus.Reduction.Locality.versions_lookupOrig
                   (FormulaCalculus.MkInst (liftReal Y_x R) (liftDeps Y_x D)
                      (liftPkg r))
                   (inl m) (inl u) (inl n) Hr').
        - rewrite !FormulaCalculus.Reduction.Locality.versions_reduceReal_bot.
          cbn [FormulaCalculus.Reduction.Locality.nameSubInst
               FormulaCalculus.inst_real FormulaCalculus.inst_root].
          do 2 f_equal; apply FormulaCalculus.Source.versions_ext; intro w.
          rewrite FormulaCalculus.Reduction.Locality.PackageSetFibred.mem_tailFibre, !mem_liftReal.
          split.
          + intros [[[m' [v [Hp E]]] | [x [y [_ E]]]] _]; [| discriminate E].
            injection E as <- ->; left; exists n, v; split; [| reflexivity].
            apply PackageSetFibred.mem_tailFibre; split;
              [exact Hp | reflexivity].
          + intros [[m' [v [Hp E]]] | [x [y [Hy _]]]];
              [| destruct (YSet.empty_spec Hy)].
            apply PackageSetFibred.mem_tailFibre in Hp; destruct Hp as [Hp Hm].
            cbn [fst] in Hm; subst m'; injection E as ->.
            split; [left; exists n, v; split; [exact Hp | reflexivity] |].
            reflexivity.
        - destruct Hreach as [H | ->]; [left; exact H | right; reflexivity].
        - reflexivity.
      Qed.

      Theorem versions_lookupVar : forall I (x : X.t),
          Reduced.versions (reduceReal I) (Name.Orig (inr x)) =
          Reduced.versions (reduceReal (varSubInst I x)) (Name.Orig (inr x)).
      Proof.
        intros [R D Y_x r] x; unfold reduceReal, varSubInst;
          cbn [inst_real inst_deps inst_dom inst_root].
        rewrite !FormulaCalculus.Reduction.Locality.versions_lookupOrigPresent
          by reflexivity.
        cbn [FormulaCalculus.inst_real].
        f_equal; apply FormulaCalculus.VSet.ext; intro w.
        rewrite !FormulaCalculus.Source.mem_versions,
          !FormulaCalculus.Reduction.Locality.PackageSetFibred.mem_tailFibre,
            !mem_liftReal.
        split.
        - intros [[[m [v [_ E]]] | [x' [y [Hy E]]]] _]; [discriminate E |].
          injection E as <- ->; split; [| reflexivity].
          right; exists x, y; split; [| reflexivity].
          unfold valuesAt; destruct (X.eq_dec x x) as [_ | NE];
            [exact Hy | contradiction NE; reflexivity].
        - intros [[[m [v [Hv E]]] | [x' [y [Hy E]]]] _];
            [destruct (PackageSet.empty_spec Hv) |].
          injection E as <- ->; split; [| reflexivity].
          right; exists x, y; split; [| reflexivity].
          revert Hy; unfold valuesAt; destruct (X.eq_dec x x) as [_ | NE];
            [intro Hy; exact Hy | contradiction NE; reflexivity].
      Qed.

      Theorem dependees_lookupOrigBy : forall I Vq n v,
          (forall m,
             NSet.In m (ownNegDepNames
               (DependencyRelFibred.tailFibre (inst_deps I) (n, v))) ->
             Vq m = Source.versions (inst_real I) m) ->
          Reduced.dependees (reduceDeps I)
            (Name.Orig (inl n), Version.Orig (inl v)) =
          Reduced.dependees
            (reduceDepsBy (inst_dom I) Vq
               (DependencyRelFibred.tailFibre (inst_deps I) (n, v)))
            (Name.Orig (inl n), Version.Orig (inl v)).
      Proof.
        intros [R D Y_x r] Vq n v HVq; unfold reduceDeps, reduceDepsBy;
          cbn [inst_real inst_deps inst_dom inst_root] in *.
        rewrite (FormulaCalculus.Reduction.Locality.dependees_lookupOrigBy _
                   (liftOracle Y_x Vq));
          cbn [FormulaCalculus.inst_real FormulaCalculus.inst_deps].
        - rewrite liftDeps_tailFibre; reflexivity.
        - rewrite liftDeps_tailFibre; intros [m' | x] Hn;
            rewrite versions_liftReal; [| reflexivity].
          cbn [liftOracle]; f_equal; apply HVq.
          exact (ownNegDepNames_liftDeps Y_x _ m' Hn).
      Qed.

      Theorem dependees_lookupOrig : forall I n v,
          Reduced.dependees (reduceDeps I)
            (Name.Orig (inl n), Version.Orig (inl v)) =
          Reduced.dependees (reduceDeps (pkgSubInst I (n, v)))
            (Name.Orig (inl n), Version.Orig (inl v)).
      Proof.
        intros [R D Y_x r] n v.
        rewrite (dependees_lookupOrigBy (MkInst R D Y_x r)
                   (Source.versions (Source.namePreimage R
                      (ownNegDepNames
                        (DependencyRelFibred.tailFibre D (n, v)))))),
          reduceDeps_by by
          (intros m Hn; apply Source.versions_namePreimage; exact Hn).
        reflexivity.
      Qed.

      Theorem dependees_lookupAbsent : forall I n,
          Reduced.dependees (reduceDeps I)
            (Name.Orig (inl n), Version.Bot) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n;
          apply FormulaCalculus.Reduction.Locality.dependees_lookupAbsent.
      Qed.

      Theorem dependees_lookupVar : forall I x (y : Version.t),
          Reduced.dependees (reduceDeps I) (Name.Orig (inr x), y) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I x y; apply Reduced.dependees_empty_iff; intros h H.
        apply FormulaCalculus.Reduction.mem_reduceDeps in H.
        destruct H as [p' [psi' [Hpsi' He]]];
          cbn [FormulaCalculus.inst_deps] in Hpsi'.
        assert (E := proj1
                       (FormulaCalculus.Reduction.Locality.encode_depender_orig_aux
                          _ psi')
                       _ _ _ _ He).
        apply mem_liftDeps in Hpsi'; destruct Hpsi' as [[m v] [psi [_ Ep]]].
        injection Ep as -> _.
        unfold FormulaCalculus.Reduction.embedPkg, liftPkg in E;
          cbn [fst snd] in E.
        discriminate E.
      Qed.

      Theorem versions_lookupDisjunct : forall I chis,
          (exists p vs, Reduced.DependencyRel.In (p, (Name.Disjunct chis, vs))
                         (reduceDeps I)) ->
          Reduced.versions (reduceReal I) (Name.Disjunct chis) =
          FormulaCalculus.Reduction.idxSet (List.length chis).
      Proof.
        intros I chis H;
          exact (FormulaCalculus.Reduction.Locality.versions_lookupDisjunct
            _ chis H).
      Qed.

      Theorem dependees_lookupDisjunct : forall I chis (i : Version.t),
          Reduced.PackageSet.In (Name.Disjunct chis, i) (reduceReal I) ->
          Reduced.dependees (reduceDeps I) (Name.Disjunct chis, i) =
          match FormulaCalculus.Reduction.Locality.disjAlt chis i with
          | Some chi =>
              Reduced.dependees
                (FormulaCalculus.Reduction.encode
                  (liftOracle (inst_dom I) (Source.versions (inst_real I)))
                   (Name.Disjunct chis, i) chi)
                (Name.Disjunct chis, i)
          | None => Reduced.DependeeSet.empty
          end.
      Proof.
        intros [R D Y_x r] chis i H; unfold reduceDeps, reduceReal in *;
          cbn [inst_real inst_deps inst_dom inst_root] in *.
        rewrite (FormulaCalculus.Reduction.Locality.dependees_lookupDisjunct _
          chis i H).
        cbn [FormulaCalculus.inst_real].
        destruct (FormulaCalculus.Reduction.Locality.disjAlt chis i) as [chi |];
          [| reflexivity].
        f_equal.
        refine (proj1
          (FormulaCalculus.Reduction.Locality.encode_agree_aux _ _ chi _) _).
        intros n _; apply versions_liftReal.
      Qed.

      Theorem dependees_lookupDisjunctBy : forall I R' D' Vq chis i,
          DependencyRel.Subset D' (inst_deps I) ->
          Reduced.PackageSet.In (Name.Disjunct chis, i)
            (reduceReal {| inst_real := R'; inst_deps := D'
                         ; inst_dom := inst_dom I
                         ; inst_root := inst_root I |}) ->
          (forall p psi m, DependencyRel.In (p, psi) D' ->
             FormulaCalculus.Reduction.NSet.In m
               (FormulaCalculus.Reduction.Locality.negNames
                 (liftFormula (inst_dom I) psi)) ->
             liftOracle (inst_dom I) Vq m =
             liftOracle (inst_dom I) (Source.versions (inst_real I)) m) ->
          Reduced.dependees (reduceDeps I) (Name.Disjunct chis, i) =
          Reduced.dependees (reduceDepsBy (inst_dom I) Vq D')
            (Name.Disjunct chis, i).
      Proof.
        intros [R D Y_x r] R' D' Vq chis i Hsub Hin HVq.
        unfold reduceDeps, reduceDepsBy, reduceReal in *;
          cbn [inst_real inst_deps inst_dom inst_root] in *.
        apply (FormulaCalculus.Reduction.Locality.dependees_lookupDisjunctBy _
                 (liftReal Y_x R') (liftDeps Y_x D'));
          cbn [FormulaCalculus.inst_real FormulaCalculus.inst_deps].
        - intros e He; apply mem_liftDeps in He; apply mem_liftDeps.
          destruct He as [p [psi [Hd ->]]]; exists p, psi.
          split; [exact (Hsub _ Hd) | reflexivity].
        - exact Hin.
        - intros p' psi' n Hpsi' Hn; apply mem_liftDeps in Hpsi'.
          destruct Hpsi' as [p [psi [Hf E]]]; injection E as _ ->.
          rewrite versions_liftReal; exact (HVq p psi n Hf Hn).
      Qed.
    End Locality.

    Module Lifting.
      Module FCLifting := FormulaCalculus.Reduction.Lifting.
      Module YFacts := UOTCompareFacts Y.

      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        SOtp.filterMap tryInvPkg R'.

      Module SOvd := SetOps VY V FormulaCalculus.VSet VSet.
      Definition decodeVS (ws : FormulaCalculus.VSet.t) : VSet.t :=
        SOvd.filterMap (fun w =>
          match w with inl v => Some v | inr _ => None end) ws.

      Module SOyd := SetOps VY Y FormulaCalculus.VSet YSet.
      Definition decodeYS (ws : FormulaCalculus.VSet.t) : YSet.t :=
        SOyd.filterMap (fun w =>
          match w with inl _ => None | inr y => Some y end) ws.

      (* The calculus has no false constant; m at no version serves. *)
      Fixpoint valuesFormula (m : N.t) (x : X.t) (ys : list Y.t) : Formula :=
        match ys with
        | nil => FAtom m VSet.empty
        | y :: nil => FVarCmp x OpEq y
        | y :: ys' => FDisj (FVarCmp x OpEq y) (valuesFormula m x ys')
        end.

      Definition negOp (omega : CmpOp) : CmpOp :=
        match omega with
        | OpGe => OpLt | OpLt => OpGe | OpGt => OpLe | OpLe => OpGt
        | OpEq => OpNe | OpNe => OpEq
        end.

      Lemma opEvalY_negOp : forall omega a b,
          opEvalY (negOp omega) a b = negb (opEvalY omega a b).
      Proof.
        intros [] a b; unfold opEvalY, cmpOpEvalBy; cbn [negOp];
          destruct (Y.compare a b); reflexivity.
      Qed.

      Definition cmpSet (ys : YSet.t) (omega : CmpOp) (y : Y.t) : YSet.t :=
        YSet.filter (fun d => opEvalY omega d y) ys.

      Lemma mem_cmpSet : forall ys omega y d,
          YSet.In d (cmpSet ys omega y) <->
          YSet.In d ys /\ opEvalY omega d y = true.
      Proof.
        intros ys omega y d; unfold cmpSet.
        rewrite YSet.filter_spec; [reflexivity |].
        intros a b E; hnf in E; subst; reflexivity.
      Qed.

      Definition cands (ys : YSet.t) (y0 : Y.t) : list (CmpOp * Y.t) :=
        List.flat_map (fun y => List.map (fun omega => (omega, y))
            (OpEq :: OpNe :: OpLe :: OpLt :: OpGe :: OpGt :: nil))
          (YSet.elements ys ++ y0 :: nil).

      Definition findCmp (ys ts : YSet.t) (y0 : Y.t) : option (CmpOp * Y.t) :=
        List.find (fun c => YSet.equal (cmpSet ys (fst c) (snd c)) ts)
          (cands ys y0).

      Lemma in_cands : forall ys y0 omega y,
          YSet.In y ys \/ y = y0 -> List.In (omega, y) (cands ys y0).
      Proof.
        intros ys y0 omega y Hy; unfold cands; apply List.in_flat_map.
        exists y; split.
        - apply List.in_app_iff; destruct Hy as [Hy | ->];
            [left; apply SOyl.elements_in; exact Hy | right; left; reflexivity].
        - apply List.in_map_iff; exists omega; split; [reflexivity |].
          destruct omega; cbn; tauto.
      Qed.

      Lemma cmp_lt_le : forall a b c,
          Y.compare a b <> Gt -> Y.compare b c = Lt -> Y.compare a c = Lt.
      Proof.
        intros a b c H1 H2; destruct (Y.compare a b) eqn:E.
        - apply YFacts.Facts.compare_eq_iff in E; subst; exact H2.
        - exact (YFacts.compare_lt_trans _ _ _ E H2).
        - contradiction H1; reflexivity.
      Qed.

      Lemma cmp_lt_le' : forall a b c,
          Y.compare a b = Lt -> Y.compare b c <> Gt -> Y.compare a c = Lt.
      Proof.
        intros a b c H1 H2; destruct (Y.compare b c) eqn:E.
        - apply YFacts.Facts.compare_eq_iff in E; subst; exact H1.
        - exact (YFacts.compare_lt_trans _ _ _ H1 E).
        - contradiction H2; reflexivity.
      Qed.

      Lemma empty_rep : forall ys y0, exists c, List.In c (cands ys y0) /\
          forall d, ~ YSet.In d (cmpSet ys (fst c) (snd c)).
      Proof.
        intros ys y0; destruct (YSet.min_elt ys) as [m |] eqn:Em.
        - exists (OpLt, m); split; [apply in_cands; left;
                                    exact (YSet.min_elt_spec1 Em) |].
          intros d Hd; apply mem_cmpSet in Hd; destruct Hd as [Hd Ho].
          apply (YSet.min_elt_spec2 Em Hd); apply YFacts.Facts.compare_lt_iff.
          cbn [fst snd opEvalY cmpOpEvalBy] in Ho; revert Ho.
          destruct (Y.compare d m); intro Ho; congruence.
        - exists (OpEq, y0); split; [apply in_cands; right; reflexivity |].
          intros d Hd; apply mem_cmpSet in Hd.
          exact (YSet.min_elt_spec3 Em (proj1 Hd)).
      Qed.

      Lemma rep : forall ys y0 omega y, exists c, List.In c (cands ys y0) /\
          cmpSet ys (fst c) (snd c) = cmpSet ys omega y.
      Proof.
        intros ys y0 omega y.
        assert (Hempty : (forall d, ~ YSet.In d (cmpSet ys omega y)) ->
                  exists c, List.In c (cands ys y0) /\
                    cmpSet ys (fst c) (snd c) = cmpSet ys omega y).
        { intro H0; destruct (empty_rep ys y0) as [c [Hc H1]].
          exists c; split; [exact Hc |]; apply YSet.ext; intro d; split;
            intro Hd; [destruct (H1 d Hd) | destruct (H0 d Hd)]. }
        destruct (YSet.mem y ys) eqn:Hy.
        { exists (omega, y); split; [apply in_cands; left; apply YSet.mem_spec;
                                 exact Hy | reflexivity]. }
        assert (Hny : forall d, YSet.In d ys -> d <> y).
        { intros d Hd ->; apply YSet.mem_spec in Hd; congruence. }
        assert (Hlt : forall d, YSet.In d ys -> Y.compare d y <> Eq).
        { intros d Hd E; apply YFacts.Facts.compare_eq_iff in E.
          exact (Hny d Hd E). }
        destruct omega.
        5: { apply Hempty; intros d Hd; apply mem_cmpSet in Hd.
             destruct Hd as [Hd Ho]; cbn [fst snd opEvalY cmpOpEvalBy] in Ho.
             destruct (Y.compare d y) eqn:E; try discriminate Ho.
             exact (Hlt d Hd E). }
        5: { destruct (YSet.min_elt ys) as [m |] eqn:Em.
             - exists (OpGe, m); split;
                 [apply in_cands; left; exact (YSet.min_elt_spec1 Em) |].
               cbn [fst snd]; apply YSet.ext; intro d; rewrite !mem_cmpSet.
               split; intros [Hd _]; split; [exact Hd | | exact Hd |].
               + unfold opEvalY, cmpOpEvalBy; destruct (Y.compare d y) eqn:E;
                   [destruct (Hlt d Hd E) | reflexivity | reflexivity].
               + unfold opEvalY, cmpOpEvalBy; destruct (Y.compare d m) eqn:E;
                   try reflexivity.
                 apply YFacts.Facts.compare_lt_iff in E.
                 destruct (YSet.min_elt_spec2 Em Hd E).
             - apply Hempty; intros d Hd; apply mem_cmpSet in Hd.
               exact (YSet.min_elt_spec3 Em (proj1 Hd)). }
        1, 2: match goal with |- exists _, _ /\ _ = ?ts =>
                destruct (YSet.min_elt ts) as [m |] eqn:Em;
                [| apply Hempty; intros d Hd;
                   exact (YSet.min_elt_spec3 Em Hd)] end;
              assert (Hm := YSet.min_elt_spec1 Em); apply mem_cmpSet in Hm;
              destruct Hm as [HmD Hmo];
              assert (Emy : Y.compare m y = Gt) by
                (cbn [fst snd opEvalY cmpOpEvalBy] in Hmo; revert Hmo;
                 destruct (Y.compare m y) eqn:E; intro Hmo;
                 try discriminate Hmo;
                 first [exact (False_ind _ (Hlt m HmD E)) | reflexivity]);
              exists (OpGe, m); split; [apply in_cands; left; exact HmD |];
              apply YSet.ext; intro d; rewrite !mem_cmpSet; split;
              intros [Hd Ho]; split; try exact Hd;
              cbn [fst snd opEvalY cmpOpEvalBy] in *.
        1, 3: assert (Edy : Y.compare y d = Lt);
              [ apply (cmp_lt_le' y m d);
                [ rewrite YFacts.compare_antisym, Emy; reflexivity
                | rewrite YFacts.compare_antisym;
                  revert Ho; destruct (Y.compare d m); intro Ho;
                  try discriminate Ho; discriminate ]
              | rewrite YFacts.compare_antisym, Edy; reflexivity ].
        1, 2: destruct (Y.compare d m) eqn:E; try reflexivity;
              apply YFacts.Facts.compare_lt_iff in E; exfalso;
              refine (YSet.min_elt_spec2 Em _ E);
              apply mem_cmpSet; exact (conj Hd Ho).
        1, 2: match goal with |- exists _, _ /\ _ = ?ts =>
                destruct (YSet.max_elt ts) as [m |] eqn:Em;
                [| apply Hempty; intros d Hd;
                   exact (YSet.max_elt_spec3 Em Hd)] end;
              assert (Hm := YSet.max_elt_spec1 Em); apply mem_cmpSet in Hm;
              destruct Hm as [HmD Hmo];
              assert (Emy : Y.compare m y = Lt) by
                (cbn [fst snd opEvalY cmpOpEvalBy] in Hmo; revert Hmo;
                 destruct (Y.compare m y) eqn:E; intro Hmo;
                 try discriminate Hmo;
                 first [exact (False_ind _ (Hlt m HmD E)) | reflexivity]);
              exists (OpLe, m); split; [apply in_cands; left; exact HmD |];
              apply YSet.ext; intro d; rewrite !mem_cmpSet; split;
              intros [Hd Ho]; split; try exact Hd;
              cbn [fst snd opEvalY cmpOpEvalBy] in *.
        1, 3: rewrite (cmp_lt_le d m y); [reflexivity | | exact Emy];
              revert Ho; destruct (Y.compare d m); intro Ho;
              try discriminate Ho; discriminate.
        1, 2: destruct (Y.compare d m) eqn:E; try reflexivity;
              apply YFacts.Facts.compare_gt_iff in E; exfalso;
              refine (YSet.max_elt_spec2 Em _ E);
              apply mem_cmpSet; exact (conj Hd Ho).
      Qed.

      (* A variable atom is read back as one atom x omega y, with y in Y_x or
         y0, when one has its values, so that the normal form reduces as
         the instance does. *)
      Fixpoint decodeFormula (Y_x : X.t -> YSet.t) (y0 : Y.t) (m : N.t)
          (chi : FormulaCalculus.Formula) : Formula :=
        match chi with
        | FormulaCalculus.FAtom (inl n) ws => FAtom n (decodeVS ws)
        | FormulaCalculus.FAtom (inr x) ws =>
            match findCmp (Y_x x) (YSet.inter (decodeYS ws) (Y_x x)) y0
            with
            | Some (omega, y) => FVarCmp x omega y
            | None =>
                valuesFormula m x
                  (YSet.elements (YSet.inter (decodeYS ws) (Y_x x)))
            end
        | FormulaCalculus.FConj a b =>
            FConj (decodeFormula Y_x y0 m a) (decodeFormula Y_x y0 m b)
        | FormulaCalculus.FDisj a b =>
            FDisj (decodeFormula Y_x y0 m a) (decodeFormula Y_x y0 m b)
        | FormulaCalculus.FNeg a => FNeg (decodeFormula Y_x y0 m a)
        end.

      Module SOal :=
        SetOps FormulaCalculus.DependencyElt DependencyElt
        FormulaCalculus.DependencyRel DependencyRel.
      Definition liftAtoms (Y_x : X.t -> YSet.t) (y0 : Y.t)
          (R' : Reduced.PackageSet.t) (D' : Reduced.DependencyRel.t) :
          DependencyRel.t :=
        SOal.filterMap (fun '(q, chi) =>
            match q with
            | (inl m, inl v) => Some ((m, v), decodeFormula Y_x y0 m chi)
            | _ => None
            end) (FCLifting.liftAtoms R' D').

      (* Y_x is an input: the one I' encodes equals it only pointwise. *)
      Definition lift (Y_x : X.t -> YSet.t) (y0 : Y.t) (r : Package.t)
          (I' : Reduced.Inst) : Inst :=
        {| inst_real := liftReal (Reduced.inst_real I')
         ; inst_deps :=
             liftAtoms Y_x y0 (Reduced.inst_real I') (Reduced.inst_deps I')
         ; inst_dom := Y_x
         ; inst_root := r |}.

      Module SOdd :=
        SetOps DependencyElt DependencyElt DependencyRel DependencyRel.
      Module SOfd :=
        SetOps FormulaCalculus.PackageFormulaOT DependencyElt
        FormulaCalculus.PackageFormulaSet DependencyRel.
      Definition normalForm (I : Inst) (y0 : Y.t) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps :=
             SOdd.unionMap (fun '(p, psi) =>
               SOfd.map
                 (fun chi => (p, decodeFormula (inst_dom I) y0 (fst p) chi))
                 (FCLifting.atoms
                    (liftOracle (inst_dom I) (Source.versions (inst_real I)))
                    (liftFormula (inst_dom I) psi))) (inst_deps I)
         ; inst_dom := inst_dom I
         ; inst_root := inst_root I |}.

      Lemma mem_liftReal : forall R' (p : Package.t),
          PackageSet.In p (liftReal R') <->
          Reduced.PackageSet.In (embedPkg p) R'.
      Proof.
        unfold liftReal.
        exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
                 tryInvPkg_some).
      Qed.

      Lemma mem_decodeVS : forall ws v,
          VSet.In v (decodeVS ws) <-> FormulaCalculus.VSet.In (inl v) ws.
      Proof.
        intros ws v; unfold decodeVS; rewrite SOvd.mem_filterMap; split.
        - intros [[v' | y] [Hw E]]; [| discriminate E].
          injection E as <-; exact Hw.
        - intro Hw; exists (inl v); split; [exact Hw | reflexivity].
      Qed.

      Lemma mem_decodeYS : forall ws y,
          YSet.In y (decodeYS ws) <-> FormulaCalculus.VSet.In (inr y) ws.
      Proof.
        intros ws y; unfold decodeYS; rewrite SOyd.mem_filterMap; split.
        - intros [[v | y'] [Hw E]]; [discriminate E |].
          injection E as <-; exact Hw.
        - intro Hw; exists (inr y); split; [exact Hw | reflexivity].
      Qed.

      Lemma opEvalY_eq : forall y' y, opEvalY OpEq y' y = true <-> y' = y.
      Proof.
        intros y' y; unfold opEvalY, cmpOpEvalBy.
        rewrite <- YFacts.compare_eq_iff.
        destruct (Y.compare y' y); split; intro H; congruence.
      Qed.

      Lemma valuesFormula_cons2 : forall m x y y' ys,
          valuesFormula m x (y :: y' :: ys) =
          FDisj (FVarCmp x OpEq y) (valuesFormula m x (y' :: ys)).
      Proof. reflexivity. Qed.

      Lemma sat_valuesFormula : forall S sigma m x ys,
          Satisfies S sigma (valuesFormula m x ys) <-> List.In (sigma x) ys.
      Proof.
        intros S sigma m x ys; induction ys as [| y ys IH].
        - cbn [valuesFormula Satisfies List.In]; split; [| intros []].
          intros [v [Hv _]]; exact (VSet.empty_spec Hv).
        - destruct ys as [| y' ys].
          + cbn [valuesFormula Satisfies]; rewrite opEvalY_eq.
            split; [intros ->; left; reflexivity |].
            intros [<- | []]; reflexivity.
          + rewrite valuesFormula_cons2; cbn [Satisfies].
            rewrite opEvalY_eq, IH; split.
            * intros [-> | H]; [left; reflexivity | right; exact H].
            * intros [<- | H]; [left; reflexivity | right; exact H].
      Qed.

      Lemma sat_decodeFormula : forall Y_x y0 S sigma m chi,
          (forall x, YSet.In (sigma x) (Y_x x)) ->
          Satisfies S sigma (decodeFormula Y_x y0 m chi) <->
          FormulaCalculus.Satisfies (liftModel S sigma) chi.
      Proof.
        intros Y_x y0 S sigma m chi Hs;
          induction chi as [n ws | chiL IHL chiR IHR | chiL IHL chiR IHR
                           | chi' IH].
        - destruct n as [n | x]; cbn [decodeFormula].
          + cbn [Satisfies FormulaCalculus.Satisfies]; split.
            * intros [v [Hv HS]]; exists (inl v); split;
                [apply mem_decodeVS; exact Hv |].
              apply mem_liftModel_inl; exists v; auto.
            * intros [w [Hw HS]]; apply mem_liftModel_inl in HS.
              destruct HS as [v [-> HS]]; exists v; split; [| exact HS].
              apply mem_decodeVS; exact Hw.
          + destruct (findCmp (Y_x x)
                        (YSet.inter (decodeYS ws) (Y_x x)) y0)
              as [[omega y] |] eqn:Ef.
            * apply List.find_some in Ef; destruct Ef as [_ Ef].
              cbn [fst snd] in Ef; apply YSet.equal_spec in Ef.
              cbn [Satisfies FormulaCalculus.Satisfies]; split.
              -- intro Ho; exists (inr (sigma x)); split;
                   [| apply mem_liftModel_inr; reflexivity].
                 assert (H : YSet.In (sigma x) (cmpSet (Y_x x) omega y))
                   by (apply mem_cmpSet; auto).
                 apply (proj1 (Ef (sigma x))), YSet.inter_spec in H.
                 apply mem_decodeYS; exact (proj1 H).
              -- intros [w [Hw HS]]; apply mem_liftModel_inr in HS; subst w.
                 assert (H : YSet.In (sigma x)
                               (YSet.inter (decodeYS ws) (Y_x x))).
                 { apply YSet.inter_spec; split; [| apply Hs].
                   apply mem_decodeYS; exact Hw. }
                 apply (proj2 (Ef (sigma x))), mem_cmpSet in H; exact (proj2 H).
            * rewrite sat_valuesFormula, SOyl.elements_in, YSet.inter_spec,
                mem_decodeYS; cbn [FormulaCalculus.Satisfies]; split.
              -- intros [Hw _]; exists (inr (sigma x)); split; [exact Hw |].
                 apply mem_liftModel_inr; reflexivity.
              -- intros [w [Hw HS]]; apply mem_liftModel_inr in HS; subst w.
                 split; [exact Hw | apply Hs].
        - cbn [decodeFormula Satisfies FormulaCalculus.Satisfies].
          rewrite IHL, IHR; reflexivity.
        - cbn [decodeFormula Satisfies FormulaCalculus.Satisfies].
          rewrite IHL, IHR; reflexivity.
        - cbn [decodeFormula Satisfies FormulaCalculus.Satisfies].
          rewrite IH; reflexivity.
      Qed.

      Theorem liftReal_reduceReal : forall I,
          liftReal (reduceReal I) = inst_real I.
      Proof.
        intros [R D Y_x r]; apply PackageSet.ext; intros [m v].
        rewrite mem_liftReal; unfold reduceReal, embedPkg;
          cbn [inst_real inst_deps inst_dom inst_root]; split.
        - intro H;
            apply FormulaCalculus.Reduction.embedPkg_mem_reduceReal in H.
          cbn [FormulaCalculus.inst_real] in H.
          apply Reduction.mem_liftReal in H.
          destruct H as [[n [u [Hp E]]] | [x [y [_ E]]]]; [| discriminate E].
          injection E as -> ->; exact Hp.
        - intro Hp; apply FormulaCalculus.Reduction.mem_reduceReal; left.
          exists (liftPkg (m, v)); split; [| reflexivity].
          apply Reduction.mem_liftReal; left; exists m, v; auto.
      Qed.

      Theorem liftAtoms_reduceDeps : forall I y0,
          liftAtoms (inst_dom I) y0 (reduceReal I) (reduceDeps I) =
          inst_deps (normalForm I y0).
      Proof.
        intros [R D Y_x r] y0; apply DependencyRel.ext; intros [[m v] phi].
        assert (Ea := fun psi => proj1 (FCLifting.atoms_ext _ _ psi
                                          (versions_liftReal Y_x R))).
        unfold liftAtoms, normalForm, reduceReal, reduceDeps;
          cbn [inst_real inst_deps inst_dom inst_root].
        rewrite FCLifting.liftAtoms_reduceDeps;
          cbn [FormulaCalculus.inst_real FormulaCalculus.inst_deps].
        rewrite SOal.mem_filterMap, SOdd.mem_unionMap.
        split.
        - intros [[q chi] [Hin Hf]].
          destruct q as [[m' | x] [v' | y]]; cbn beta iota in Hf;
            try discriminate Hf.
          injection Hf as -> -> <-.
          apply FCLifting.SOda.mem_unionMap in Hin.
          destruct Hin as [[p0 psi0] [Hd Hin]].
          apply mem_liftDeps in Hd; destruct Hd as [p1 [psi [Hd E]]].
          injection E as -> ->.
          unfold FormulaCalculus.depEdges in Hin;
            apply FormulaCalculus.SOfd.mem_map in Hin.
          destruct Hin as [a [Ha E]]; destruct p1 as [m1 v1].
          unfold liftPkg in E; cbn [fst snd] in E; injection E as -> -> ->.
          exists ((m1, v1), psi); split; [exact Hd |].
          apply SOfd.mem_map; exists a; split; [| reflexivity].
          rewrite <- Ea; exact Ha.
        - intros [[p1 psi] [Hd Hin]]; apply SOfd.mem_map in Hin.
          destruct Hin as [a [Ha E]]; injection E as <- ->.
          exists ((inl m, inl v), a); split; [| reflexivity].
          apply FCLifting.SOda.mem_unionMap.
          exists (liftPkg (m, v), liftFormula Y_x psi); split.
          + apply mem_liftDeps; exists (m, v), psi; auto.
          + unfold FormulaCalculus.depEdges; apply FormulaCalculus.SOfd.mem_map.
            exists a; split; [rewrite Ea; exact Ha | reflexivity].
      Qed.

      Theorem variable_formula_lift_round_trip : forall I y0,
          lift (inst_dom I) y0 (inst_root I) (reduce I) = normalForm I y0.
      Proof.
        intros I y0; unfold lift, reduce.
        cbn [Reduced.inst_real Reduced.inst_deps].
        rewrite liftReal_reduceReal, liftAtoms_reduceDeps.
        destruct I; reflexivity.
      Qed.

      Theorem satisfies_iff_atoms : forall Y_x R S sigma psi,
          PackageSet.Subset S R -> (forall x, YSet.In (sigma x) (Y_x x)) ->
          Satisfies S sigma psi <->
          (forall chi, FormulaCalculus.PackageFormulaSet.In chi
             (FCLifting.atoms (liftOracle Y_x (Source.versions R))
                (liftFormula Y_x psi)) ->
           FormulaCalculus.Satisfies (liftModel S sigma) chi).
      Proof.
        intros Y_x R S sigma psi Hsub Hs.
        rewrite (satisfies_liftFormula Y_x S sigma psi Hs).
        rewrite <- (proj1 (FCLifting.atoms_ext _ _ (liftFormula Y_x psi)
                             (versions_liftReal Y_x R))).
        apply (FCLifting.satisfies_iff_atoms (Reduction.liftReal Y_x R)).
        - intros [[m | x] w] Hq; apply Reduction.mem_liftReal.
          + apply mem_liftModel_inl in Hq; destruct Hq as [v [-> Hv]].
            left; exists m, v; split; [exact (Hsub _ Hv) | reflexivity].
          + apply mem_liftModel_inr in Hq; subst w.
            right; exists x, (sigma x); auto.
        - intros [m | x] _ Ha;
            [cbv [Absent.hasAbsent] in Ha; discriminate Ha |].
          exists (inr (sigma x)); intro w; apply mem_liftModel_inr.
      Qed.

      Theorem variable_formula_lift_resolutions : forall I y0 S sigma,
          IsResolution (normalForm I y0) S sigma <-> IsResolution I S sigma.
      Proof.
        intros [R D Y_x r] y0 S sigma; unfold normalForm;
          cbn [inst_real inst_deps inst_dom inst_root].
        split; intros [Hsub Hroot Hclo Huniq Hs]; constructor;
          cbn [inst_real inst_deps inst_dom inst_root] in *; try assumption.
        - intros p Hp psi Hd.
          apply (proj2 (satisfies_iff_atoms Y_x R S sigma psi Hsub Hs)).
          intros chi Hchi.
          apply (sat_decodeFormula Y_x y0 S sigma (fst p) chi Hs).
          apply (Hclo p Hp), SOdd.mem_unionMap.
          exists (p, psi); split; [exact Hd | cbn beta iota].
          apply SOfd.mem_map; exists chi; auto.
        - intros p Hp phi Hphi; apply SOdd.mem_unionMap in Hphi.
          destruct Hphi as [[q psi] [Hd Hphi]]; cbn beta iota in Hphi.
          apply SOfd.mem_map in Hphi; destruct Hphi as [chi [Hchi E]].
          injection E as -> ->.
          apply (sat_decodeFormula Y_x y0 S sigma (fst q) chi Hs).
          exact (proj1 (satisfies_iff_atoms Y_x R S sigma psi Hsub Hs)
                   (Hclo q Hp psi Hd) chi Hchi).
      Qed.

      (* The atoms of a lifted formula, as the normal form meets them. *)
      Fixpoint GoodF (Y_x : X.t -> YSet.t) (chi : FormulaCalculus.Formula) :
          Prop :=
        match chi with
        | FormulaCalculus.FAtom (inl _) ws =>
            forall w, FormulaCalculus.VSet.In w ws -> exists v, w = inl v
        | FormulaCalculus.FAtom (inr x) ws =>
            exists omega y, ws = cmpVersionSet Y_x x omega y
        | FormulaCalculus.FConj a b => GoodF Y_x a /\ GoodF Y_x b
        | FormulaCalculus.FDisj a b => GoodF Y_x a /\ GoodF Y_x b
        | FormulaCalculus.FNeg a => GoodF Y_x a
        end.

      Lemma cmpVersionSet_cmpSet : forall Y_x x omega y,
          cmpVersionSet Y_x x omega y = SOyl.map inr (cmpSet (Y_x x) omega y).
      Proof.
        intros Y_x x omega y; apply FormulaCalculus.VSet.ext; intro w.
        rewrite mem_cmpVersionSet, SOyl.mem_map; split.
        - intros [y' [Hy [Ho ->]]]; exists y'; split; [| reflexivity].
          apply mem_cmpSet; auto.
        - intros [y' [Hy ->]]; apply mem_cmpSet in Hy; destruct Hy.
          exists y'; auto.
      Qed.

      Lemma inter_cmp : forall Y_x x omega y,
          YSet.inter (decodeYS (cmpVersionSet Y_x x omega y)) (Y_x x) =
          cmpSet (Y_x x) omega y.
      Proof.
        intros Y_x x omega y; apply YSet.ext; intro d.
        rewrite YSet.inter_spec, mem_decodeYS, mem_cmpVersionSet,
          mem_cmpSet; split.
        - intros [[y' [_ [Ho E]]] Hd]; injection E as <-; auto.
        - intros [Hd Ho]; split; [exists d; auto | exact Hd].
      Qed.

      Lemma cmp_complement : forall Y_x x omega y,
          FormulaCalculus.VSet.diff (SOyl.map inr (Y_x x))
            (cmpVersionSet Y_x x omega y) =
          cmpVersionSet Y_x x (negOp omega) y.
      Proof.
        intros Y_x x omega y; apply FormulaCalculus.VSet.ext; intro w.
        rewrite FormulaCalculus.VSet.diff_spec, SOyl.mem_map,
          !mem_cmpVersionSet; split.
        - intros [[y' [Hy' ->]] Hn]; exists y'; split; [exact Hy' |].
          split; [| reflexivity].
          rewrite opEvalY_negOp; destruct (opEvalY omega y' y) eqn:E;
            [| reflexivity].
          exfalso; apply Hn; exists y'; auto.
        - intros [y' [Hy' [Ho ->]]]; split; [exists y'; auto |].
          intros [y'' [_ [Ho' E]]]; injection E as <-.
          rewrite opEvalY_negOp, Ho' in Ho; discriminate Ho.
      Qed.

      Lemma findCmp_some : forall ys ts y0 c,
          findCmp ys ts y0 = Some c -> cmpSet ys (fst c) (snd c) = ts.
      Proof.
        intros ys ts y0 c H; apply List.find_some in H; destruct H as [_ H].
        apply YSet.equal_spec in H; exact (YSet.ext _ _ H).
      Qed.

      Lemma findCmp_rep : forall ys y0 omega y,
          exists c, findCmp ys (cmpSet ys omega y) y0 = Some c.
      Proof.
        intros ys y0 omega y;
          destruct (findCmp ys (cmpSet ys omega y) y0) as [c |] eqn:Ef;
          [exists c; reflexivity |].
        exfalso; destruct (rep ys y0 omega y) as [c [Hc Ec]].
        assert (H := List.find_none _ _ Ef c Hc); cbn beta in H.
        rewrite Ec in H.
        assert (Ht : YSet.equal (cmpSet ys omega y) (cmpSet ys omega y) = true)
          by (apply YSet.equal_spec; intro; reflexivity).
        congruence.
      Qed.

      Lemma liftFormula_decodeFormula : forall Y_x y0 m chi, GoodF Y_x chi ->
          liftFormula Y_x (decodeFormula Y_x y0 m chi) = chi.
      Proof.
        intros Y_x y0 m chi;
          induction chi as [n ws | a IHa b IHb | a IHa b IHb | a IHa]; intro Hg.
        - destruct n as [n | x]; cbn [decodeFormula GoodF] in *.
          + cbn [liftFormula]; f_equal; apply FormulaCalculus.VSet.ext; intro w.
            rewrite mem_liftVS; split.
            * intros [v [Hv ->]]; apply mem_decodeVS in Hv; exact Hv.
            * intro Hw; destruct (Hg w Hw) as [v ->]; exists v; split;
                [apply mem_decodeVS; exact Hw | reflexivity].
          + destruct Hg as [omega [y ->]]; rewrite inter_cmp.
            destruct (findCmp_rep (Y_x x) y0 omega y) as [[omega' y'] Ef].
            rewrite Ef.
            apply findCmp_some in Ef; cbn [fst snd liftFormula] in *.
            rewrite !cmpVersionSet_cmpSet, Ef; reflexivity.
        - cbn [decodeFormula liftFormula GoodF] in *; destruct Hg as [Ha Hb].
          rewrite (IHa Ha), (IHb Hb); reflexivity.
        - cbn [decodeFormula liftFormula GoodF] in *; destruct Hg as [Ha Hb].
          rewrite (IHa Ha), (IHb Hb); reflexivity.
        - cbn [decodeFormula liftFormula GoodF] in *; rewrite (IHa Hg).
          reflexivity.
      Qed.

      Lemma Good_lift : forall Y_x psi, GoodF Y_x (liftFormula Y_x psi).
      Proof.
        intros Y_x psi;
          induction psi as [n vs | a IHa b IHb | a IHa b IHb | a IHa
                           | x omega y];
          cbn [liftFormula GoodF].
        - intros w Hw; apply mem_liftVS in Hw; destruct Hw as [v [_ ->]].
          exists v; reflexivity.
        - split; assumption.
        - split; assumption.
        - exact IHa.
        - exists omega, y; reflexivity.
      Qed.

      Lemma Good_unspine : forall Y_x R c, GoodF Y_x c -> GoodF Y_x R ->
          GoodF Y_x (FCLifting.unspine c
                       (FormulaCalculus.Reduction.negSpine R)).
      Proof.
        intros Y_x R;
          induction R as [n ws | R1 _ R2 IH | R1 _ R2 _ | R' _]; intros c Hc HR.
        - cbn [FormulaCalculus.Reduction.negSpine FCLifting.unspine].
          split; [exact Hc | exact HR].
        - cbn [FormulaCalculus.Reduction.negSpine FCLifting.unspine].
          destruct HR as [H1 H2]; split; [exact Hc |].
          exact (IH (FormulaCalculus.FNeg R1) H1 H2).
        - cbn [FormulaCalculus.Reduction.negSpine FCLifting.unspine].
          split; [exact Hc | exact HR].
        - cbn [FormulaCalculus.Reduction.negSpine FCLifting.unspine].
          split; [exact Hc | exact HR].
      Qed.

      Lemma Good_atoms : forall Y_x Vq0 psi, GoodF Y_x psi ->
          (forall chi, FormulaCalculus.PackageFormulaSet.In chi
             (FCLifting.atoms (liftOracle Y_x Vq0) psi) ->
           GoodF Y_x chi) /\
          (forall chi, FormulaCalculus.PackageFormulaSet.In chi
             (FCLifting.atomsNeg (liftOracle Y_x Vq0) psi) ->
           GoodF Y_x chi).
      Proof.
        intros Y_x Vq0 psi;
          induction psi as [n ws | a IHa b IHb | a IHa b IHb | a IHa]; intro Hg;
          cbn [FCLifting.atoms FCLifting.atomsNeg]; split;
          intros chi Hchi;
          rewrite ?FormulaCalculus.PackageFormulaSet.union_spec,
            ?FormulaCalculus.PackageFormulaSet.singleton_spec in Hchi.
        - hnf in Hchi; subst chi; exact Hg.
        - hnf in Hchi; subst chi; destruct n as [n | x];
            cbv [Absent.hasAbsent]; cbn [GoodF liftOracle] in *.
          + intros w Hw; apply FormulaCalculus.VSet.inter_spec in Hw.
            exact (Hg w (proj2 Hw)).
          + destruct Hg as [omega [y ->]]; exists (negOp omega), y.
            apply cmp_complement.
        - destruct Hg as [Ha Hb]; destruct Hchi as [H | H];
            [exact (proj1 (IHa Ha) chi H) | exact (proj1 (IHb Hb) chi H)].
        - hnf in Hchi; subst chi; destruct Hg as [Ha Hb].
          exact (Good_unspine Y_x b (FormulaCalculus.FNeg a) Ha Hb).
        - hnf in Hchi; subst chi; exact Hg.
        - destruct Hg as [Ha Hb]; destruct Hchi as [H | H];
            [exact (proj2 (IHa Ha) chi H) | exact (proj2 (IHb Hb) chi H)].
        - exact (proj2 (IHa Hg) chi Hchi).
        - exact (proj1 (IHa Hg) chi Hchi).
      Qed.

      Theorem variable_formula_lift_idempotent : forall I y0,
          normalForm (normalForm I y0) y0 = normalForm I y0.
      Proof.
        intros [R D Y_x r] y0; unfold normalForm;
          cbn [inst_real inst_deps inst_dom inst_root]; f_equal.
        set (D' := SOdd.unionMap _ D).
        assert (Hfix : forall p phi, DependencyRel.In (p, phi) D' ->
                  exists b,
                    FCLifting.atoms (liftOracle Y_x (Source.versions R))
                      (liftFormula Y_x phi) =
                    FormulaCalculus.PackageFormulaSet.singleton b /\
                    decodeFormula Y_x y0 (fst p) b = phi).
        { intros p phi H; subst D'; apply SOdd.mem_unionMap in H.
          destruct H as [[p1 psi] [_ H]]; cbn beta iota in H.
          apply SOfd.mem_map in H; destruct H as [chi [Hchi E]].
          injection E as -> ->.
          assert (Hg := proj1 (Good_atoms Y_x (Source.versions R) _
                                 (Good_lift Y_x psi)) chi Hchi).
          exists chi; split; [| reflexivity].
          rewrite liftFormula_decodeFormula by exact Hg.
          exact (proj1 (FCLifting.atoms_atoms _ _) chi Hchi). }
        apply DependencyRel.ext; intros [p phi].
        rewrite SOdd.mem_unionMap; split.
        - intros [[p0 phi0] [H Hin]]; cbn beta iota in Hin.
          destruct (Hfix p0 phi0 H) as [b [Hb Eb]]; rewrite Hb in Hin.
          apply SOfd.mem_map in Hin; destruct Hin as [b' [Hb' E]].
          apply FormulaCalculus.PackageFormulaSet.singleton_spec in Hb'.
          hnf in Hb'; subst b'.
          injection E as -> ->; rewrite Eb; exact H.
        - intro H; exists (p, phi); split; [exact H | cbn beta iota].
          destruct (Hfix p phi H) as [b [Hb Eb]]; rewrite Hb.
          apply SOfd.mem_map; exists b; split;
            [apply FormulaCalculus.PackageFormulaSet.singleton_spec;
             reflexivity |].
          rewrite Eb; reflexivity.
      Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := (Inst * Y.t)%type.
    Definition Resolution := (PackageSet.t * (X.t -> Y.t))%type.
    Definition IsResolution (I : Inst) (S : Resolution) :=
      IsResolution (fst I) (fst S) (snd S).
    Definition SoundnessHyp (I : Inst) :=
      forall x, exists y, YSet.In y (inst_dom (fst I) x).
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce (I : Inst) := Reduction.reduce (fst I).
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :
        Resolution :=
      (Reduction.variableFormulaResolution S,
       Reduction.assignment (snd I) (inst_dom (fst I)) S).
    Definition encode (I : Inst) (S : Resolution) :=
      Reduction.coreResolution (fst I) (fst S) (snd S).
    Definition soundness I S (H : SoundnessHyp I) :=
      Reduction.variable_formula_soundness (snd I) (fst I) H S.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.variable_formula_completeness (fst I) (fst S) (snd S).
  End AsReduction.

  Module AsLift
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := ((X.t -> YSet.t) * Y.t * Package.t)%type.
    Definition liftInput (I : AsReduction.Inst) : LiftInput :=
      (inst_dom (fst I), snd I, inst_root (fst I)).
    Definition RoundTripHyp (I : AsReduction.Inst) :=
      forall x, exists y, YSet.In y (inst_dom (fst I) x).
    Definition ResolutionsHyp (_ : AsReduction.Inst)
        (_ : AsReduction.Resolution) := True.
    Definition lift (J : LiftInput) (I' : Reduction.Reduced.Inst) :
        AsReduction.Inst :=
      let '(Y_x, y0, r) := J in (L.lift Y_x y0 r I', y0).
    Definition normalForm (I : AsReduction.Inst) : AsReduction.Inst :=
      (L.normalForm (fst I) (snd I), snd I).
    Definition lift_round_trip I (_ : RoundTripHyp I) :
        lift (liftInput I) (AsReduction.reduce I) = normalForm I :=
      f_equal (fun J => (J, snd I))
        (L.variable_formula_lift_round_trip (fst I) (snd I)).
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      L.variable_formula_lift_resolutions (fst I) (snd I) (fst S) (snd S).
    Definition lift_idempotent I :
        normalForm (normalForm I) = normalForm I :=
      f_equal (fun J => (J, snd I))
        (L.variable_formula_lift_idempotent (fst I) (snd I)).
  End AsLift.
End VariableFormula.
