From Stdlib Require Import MSets List Sorted.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

Create HintDb cmp_vers.
Create Rewrite HintDb cmp_vers.

Inductive CmpOp : Type := OpGe | OpGt | OpLe | OpLt | OpEq | OpNe.

Module ComparisonOperatorComp <: ComparableType.
  Definition t := CmpOp.
  Definition rank (o : CmpOp) : nat :=
    match o with
    | OpGe => 0 | OpGt => 1 | OpLe => 2 | OpLt => 3 | OpEq => 4 | OpNe => 5
    end.

  Definition compare (o1 o2 : CmpOp) : comparison :=
    Nat.compare (rank o1) (rank o2).

  Lemma compare_eq_iff : forall o1 o2, compare o1 o2 = Eq <-> o1 = o2.
  Proof. cmp_eq_iff cmp_vers. Qed.

  Lemma compare_antisym : forall o1 o2,
      compare o2 o1 = CompOpp (compare o1 o2).
  Proof. cmp_antisym cmp_vers. Qed.

  Lemma compare_lt_trans : forall o1 o2 o3,
      compare o1 o2 = Lt -> compare o2 o3 = Lt -> compare o1 o3 = Lt.
  Proof. cmp_lt_trans cmp_vers. Qed.
End ComparisonOperatorComp.
Module ComparisonOperatorOT := UOTFromCompare ComparisonOperatorComp.

Definition cmpOpEvalBy {A} (cmp : A -> A -> comparison)
    (omega : CmpOp) (x c : A) : bool :=
  match omega with
  | OpGe => match cmp x c with Lt => false | _ => true end
  | OpGt => match cmp x c with Gt => true | _ => false end
  | OpLe => match cmp x c with Gt => false | _ => true end
  | OpLt => match cmp x c with Lt => true | _ => false end
  | OpEq => match cmp x c with Eq => true | _ => false end
  | OpNe => match cmp x c with Eq => false | _ => true end
  end.

Module VersionFormula (N V : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Inductive Formula : Type :=
  | FTop
  | FBot
  | FConj (phi1 phi2 : Formula)
  | FDisj (phi1 phi2 : Formula)
  | FCmp (omega : CmpOp) (c : V.t).

  Definition cmpOpEval (omega : CmpOp) (v c : V.t) : bool :=
    cmpOpEvalBy V.compare omega v c.

  Module VFacts := UOTCompareFacts V.
  Lemma cmpOpEval_ne_iff : forall v c, cmpOpEval OpNe v c = true <-> v <> c.
  Proof.
    intros v c; unfold cmpOpEval, cmpOpEvalBy.
    destruct (V.compare v c) eqn:Hc; split; intro H.
    - discriminate.
    - apply VFacts.compare_eq_iff in Hc; contradiction.
    - intro He; subst c;
        rewrite (proj2 (VFacts.compare_eq_iff v v) eq_refl) in Hc;
        discriminate.
    - reflexivity.
    - intro He; subst c;
        rewrite (proj2 (VFacts.compare_eq_iff v v) eq_refl) in Hc;
        discriminate.
    - reflexivity.
  Qed.

  Fixpoint Satisfies (v : V.t) (phi : Formula) : Prop :=
    match phi with
    | FTop => True
    | FBot => False
    | FConj phi1 phi2 => Satisfies v phi1 /\ Satisfies v phi2
    | FDisj phi1 phi2 => Satisfies v phi1 \/ Satisfies v phi2
    | FCmp omega c => cmpOpEval omega v c = true
    end.

  Fixpoint satisfiesb (v : V.t) (phi : Formula) : bool :=
    match phi with
    | FTop => true
    | FBot => false
    | FConj phi1 phi2 => andb (satisfiesb v phi1) (satisfiesb v phi2)
    | FDisj phi1 phi2 => orb (satisfiesb v phi1) (satisfiesb v phi2)
    | FCmp omega c => cmpOpEval omega v c
    end.

  Lemma satisfiesb_iff : forall v phi,
      satisfiesb v phi = true <-> Satisfies v phi.
  Proof.
    intros v phi;
      induction phi as [ | | phi1 IH1 phi2 IH2 | phi1 IH1 phi2 IH2 | omega c ];
      simpl.
    - split; intros _; reflexivity + exact I.
    - split; intro H; [discriminate H | destruct H].
    - rewrite Bool.andb_true_iff, IH1, IH2; reflexivity.
    - rewrite Bool.orb_true_iff, IH1, IH2; reflexivity.
    - reflexivity.
  Qed.

  Definition eval (phi : Formula) (Vn : VSet.t) : VSet.t :=
    VSet.filter (fun v => satisfiesb v phi) Vn.

  Lemma mem_eval : forall phi Vn v,
      VSet.In v (eval phi Vn) <-> VSet.In v Vn /\ Satisfies v phi.
  Proof.
    intros phi Vn v; unfold eval; rewrite VSet.filter_spec', satisfiesb_iff.
    reflexivity.
  Qed.

  Module VersionFormulaComp <: ComparableType.
    Definition t := Formula.
    Definition rank (phi : Formula) : nat :=
      match phi with
      | FTop => 0 | FBot => 1 | FConj _ _ => 2 | FDisj _ _ => 3 | FCmp _ _ => 4
      end.

    Fixpoint compare (x y : Formula) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq =>
          match x, y with
          | FConj a1 b1, FConj a2 b2 => lex (compare a1 a2) (compare b1 b2)
          | FDisj a1 b1, FDisj a2 b2 => lex (compare a1 a2) (compare b1 b2)
          | FCmp o1 c1, FCmp o2 c2 =>
              lex (ComparisonOperatorComp.compare o1 o2) (V.compare c1 c2)
          | _, _ => Eq
          end
      | c => c
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof.
      intros x; induction x as [ | | a IHa b IHb | a IHa b IHb | o c ];
        intros y; destruct y; simpl; try (split; intro H; congruence).
      1,2: rewrite lex_eq_iff, IHa, IHb.
      3: rewrite lex_eq_iff, ComparisonOperatorComp.compare_eq_iff,
        VFacts.compare_eq_iff.
      all: split;
        [intros [-> ->]; reflexivity | intro H; injection H as -> ->; auto].
    Qed.

    Lemma compare_antisym : forall x y,
        compare y x = CompOpp (compare x y).
    Proof.
      intros x; induction x as [ | | a IHa b IHb | a IHa b IHb | o c ];
        intros y; destruct y; simpl; try reflexivity.
      - rewrite lex_opp, IHa, IHb; reflexivity.
      - rewrite lex_opp, IHa, IHb; reflexivity.
      - rewrite lex_opp, ComparisonOperatorComp.compare_antisym,
          VFacts.compare_antisym;
          reflexivity.
    Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof.
      intros x; induction x as [ | | a1 IHa b1 IHb | a1 IHa b1 IHb | o1 c1 ];
        intros y z; destruct y as [ | | a2 b2 | a2 b2 | o2 c2 ],
          z as [ | | a3 b3 | a3 b3 | o3 c3 ]; simpl; intros H1 H2;
        try congruence.
      - exact (lex_lt_trans compare_eq_iff (IHa _ _) (IHb _ _) H1 H2).
      - exact (lex_lt_trans compare_eq_iff (IHa _ _) (IHb _ _) H1 H2).
      - exact (lex_lt_trans ComparisonOperatorComp.compare_eq_iff
                 (ComparisonOperatorComp.compare_lt_trans _ _ _)
                   (VFacts.compare_lt_trans _ _ _)
                 H1 H2).
    Qed.
  End VersionFormulaComp.
  Module VersionFormulaOT := UOTFromCompare VersionFormulaComp.

  Module Dependee := PairUOT N VersionFormulaOT.
  Module DependencyElt := PairUOT Package Dependee.
  Module DependencyRel := FSetUOT DependencyElt.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : DependencyRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_dep_closure :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (phi : Formula),
          DependencyRel.In (p, (n, phi)) (inst_deps I) ->
          exists v, Satisfies v phi /\ PackageSet.In (n, v) S
    ; res_version_unique : Source.VersionUnique S }.

  Module Reduction.
    Module SOvd :=
      SetOps DependencyElt Source.DependencyElt DependencyRel
      Source.DependencyRel.
    Definition reduceDeps (I : Inst) : Source.DependencyRel.t :=
      SOvd.map (fun '(p, (m, phi)) =>
        (p, (m, eval phi (Source.versions (inst_real I) m)))) (inst_deps I).

    Lemma mem_reduceDeps : forall I (p : Package.t) (n : N.t) (vs : VSet.t),
        Source.DependencyRel.In (p, (n, vs)) (reduceDeps I) <->
        exists phi, DependencyRel.In (p, (n, phi)) (inst_deps I) /\ vs =
          eval phi (Source.versions (inst_real I) n).
    Proof.
      intros I p n vs; unfold reduceDeps; rewrite SOvd.mem_map.
      split.
      - intros [[q [m phi]] [HeD He]]; cbn beta iota in He.
        injection He as -> -> ->.
        exists phi; split; [exact HeD | reflexivity].
      - intros [phi [HD ->]].
        exists (p, (n, phi)); split; [exact HD | reflexivity].
    Qed.

    Definition reduce (I : Inst) : Source.Inst :=
      Source.MkInst (inst_real I) (reduceDeps I) (inst_root I).

    Theorem version_formula_correct : forall I S,
        Source.IsResolution (reduce I) S <-> IsResolution I S.
    Proof.
      intros I S; unfold reduce;
        split; intros [Hsub Hroot Hdep Huniq]; constructor;
        cbn [Source.inst_real Source.inst_deps Source.inst_root] in *;
        try assumption.
      - intros p Hp m phi HD.
        destruct (Hdep p Hp m (eval phi (Source.versions (inst_real I) m)))
          as [v [Hv HvS]].
        + apply mem_reduceDeps; exists phi; split; [exact HD | reflexivity].
        + apply mem_eval in Hv; exists v; split; [apply Hv | exact HvS].
      - intros p Hp m vs Hmem.
        apply mem_reduceDeps in Hmem; destruct Hmem as [phi [HD ->]].
        destruct (Hdep p Hp m phi HD) as [v [Hv HvS]].
        exists v; split; [| exact HvS].
        apply mem_eval; split; [| exact Hv].
        apply Source.mem_versions, Hsub; exact HvS.
    Qed.

    Module Locality.
      Module DependencyRelFibred :=
        FibredLabelledRel Package N VersionFormulaOT DependencyElt
        DependencyRel.
      Module DependencyRelKeys := RelKeys N DependencyElt DependencyRel.
      Module PackageSetPreimage := Preimage Package PackageSet.
      Module PackageSetFibred := FibredRel N V Package PackageSet.

      Definition realPreimage (R : PackageSet.t) (Dp : DependencyRel.t) :
          PackageSet.t :=
        PackageSetPreimage.preimage fst
          (DependencyRelKeys.hasKey DependencyRelFibred.node Dp) R.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real :=
             realPreimage (inst_real I)
               (DependencyRelFibred.tailFibre (inst_deps I) p)
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_root := inst_root I |}.

      Lemma versions_realPreimage : forall R Dp n,
          (exists q phi, DependencyRel.In (q, (n, phi)) Dp) ->
          Source.versions (realPreimage R Dp) n = Source.versions R n.
      Proof.
        intros R Dp m [q [phi He]].
        apply VSet.ext; intro v.
        rewrite !Source.mem_versions; unfold realPreimage.
        rewrite PackageSetPreimage.mem_preimage.
        split.
        - intros [H _]; exact H.
        - intro H; split; [exact H |].
          apply DependencyRelKeys.hasKey_iff.
          exists (q, (m, phi)); split; [exact He | reflexivity].
      Qed.

      Lemma dependees_fibre : forall R D r (p : Package.t),
          Source.dependees (reduceDeps (MkInst R D r)) p =
          Source.dependees
            (reduceDeps (MkInst R (DependencyRelFibred.tailFibre D p) r)) p.
      Proof.
        intros R D r p; apply Source.dependees_ext; intros [n vs];
          rewrite !mem_reduceDeps; cbn [inst_real inst_deps].
        split; intros [phi [HD ->]]; exists phi; split; try reflexivity.
        - apply DependencyRelFibred.mem_tailFibre; split;
            [exact HD | reflexivity].
        - exact (DependencyRelFibred.tailFibre_subset _ _ _ HD).
      Qed.

      Lemma reduce_realPreimage : forall R Dp r,
          reduceDeps (MkInst (realPreimage R Dp) Dp r) =
          reduceDeps (MkInst R Dp r).
      Proof.
        intros R Dp r; apply Source.DependencyRel.ext; intros [q [n vs]].
        rewrite !mem_reduceDeps; cbn [inst_real inst_deps].
        split; intros [phi [HD ->]]; exists phi; split;
          [exact HD | | exact HD |];
          rewrite (versions_realPreimage R Dp n);
          solve [reflexivity
                | exists q, phi; exact HD].
      Qed.

      Theorem versions_lookup : forall I (n : N.t),
          Source.versions (inst_real I) n =
            Source.versions (PackageSetFibred.tailFibre (inst_real I) n) n.
      Proof.
        intros I n; apply Source.versions_ext; intro v.
        rewrite PackageSetFibred.mem_tailFibre; tauto.
      Qed.

      Theorem dependees_lookup : forall I (p : Package.t),
        Source.dependees (reduceDeps I) p =
        Source.dependees (reduceDeps (pkgSubInst I p)) p.
      Proof.
        intros [R D r] p; unfold pkgSubInst;
          cbn [inst_real inst_deps inst_root].
        rewrite reduce_realPreimage; apply dependees_fibre.
      Qed.

      Module SOdp := SetOps DependencyElt Package DependencyRel PackageSet.
      Definition tails (D : DependencyRel.t) : PackageSet.t :=
        SOdp.map (fun '(q, _) => q) D.

      Lemma mem_tails : forall D (q : Package.t),
          PackageSet.In q (tails D) <-> exists h, DependencyRel.In (q, h) D.
      Proof.
        intros D q; unfold tails; rewrite SOdp.mem_map.
        split.
        - intros [[q0 h] [HeD He]]; cbn beta iota in He; subst q0; eauto.
        - intros [h HD]; exists (q, h); split; [exact HD | reflexivity].
      Qed.

      Module SOpcd :=
        SetOps Package Source.DependencyElt PackageSet Source.DependencyRel.
      Corollary reduce_glue : forall I,
          reduceDeps I =
          SOpcd.unionMap (fun p => reduceDeps (pkgSubInst I p))
            (tails (inst_deps I)).
      Proof.
        intros [R D r]; apply Source.DependencyRel.ext; intros [q [n vs]].
        unfold pkgSubInst; cbn [inst_real inst_deps inst_root].
        rewrite SOpcd.mem_unionMap, mem_reduceDeps; cbn [inst_real inst_deps].
        split.
        - intros [phi [HD ->]].
          exists q; split; [apply mem_tails; eauto |].
          rewrite reduce_realPreimage, mem_reduceDeps;
            cbn [inst_real inst_deps].
          exists phi; split; [| reflexivity].
          apply DependencyRelFibred.mem_tailFibre; split;
            [exact HD | reflexivity].
        - intros [p [_ Hy]].
          rewrite reduce_realPreimage, mem_reduceDeps in Hy;
            cbn [inst_real inst_deps] in Hy.
          destruct Hy as [phi [Hf ->]].
          apply DependencyRelFibred.mem_tailFibre in Hf; destruct Hf as [HD _].
          exists phi; split; [exact HD | reflexivity].
      Qed.

    End Locality.

    Module Lifting.
      Module VOrd := VFacts.Facts.

      Definition InRange (lo hi v : V.t) : Prop :=
        ~ V.lt v lo /\ ~ V.lt hi v.

      Definition rangeFormula (lo hi : V.t) : Formula :=
        if V.eq_dec lo hi then FCmp OpEq lo
        else FConj (FCmp OpGe lo) (FCmp OpLe hi).

      Fixpoint disjoin (phis : list Formula) : Formula :=
        match phis with
        | nil => FBot
        | phi :: nil => phi
        | phi :: phis' => FDisj phi (disjoin phis')
        end.

      Fixpoint ranges (vs : VSet.t) (l : list V.t) (cur : option (V.t * V.t))
          : list (V.t * V.t) :=
        match l with
        | nil => match cur with Some r => r :: nil | None => nil end
        | v :: l' =>
            if VSet.mem v vs then
              ranges vs l'
                (Some (match cur with Some (lo, _) => (lo, v) | None => (v, v)
                       end))
            else
              match cur with
              | Some r => r :: ranges vs l' None
              | None => ranges vs l' None
              end
        end.

      Definition rangesFormula (Vn vs : VSet.t) : Formula :=
        disjoin (List.map (fun '(lo, hi) => rangeFormula lo hi)
                   (ranges vs (VSet.elements Vn) None)).

      Module SOld :=
        SetOps Source.DependencyElt DependencyElt Source.DependencyRel
        DependencyRel.
      Definition liftDeps (R : PackageSet.t) (D : Source.DependencyRel.t) :
          DependencyRel.t :=
        SOld.map (fun '(p, (m, vs)) =>
          (p, (m, rangesFormula (Source.versions R m) vs))) D.

      Definition lift (I' : Source.Inst) : Inst :=
        {| inst_real := Source.inst_real I'
         ; inst_deps := liftDeps (Source.inst_real I') (Source.inst_deps I')
         ; inst_root := Source.inst_root I' |}.

      Module SOdd :=
        SetOps DependencyElt DependencyElt DependencyRel DependencyRel.
      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps :=
             SOdd.map (fun '(p, (m, phi)) =>
               (p, (m, rangesFormula (Source.versions (inst_real I) m)
                         (eval phi (Source.versions (inst_real I) m)))))
               (inst_deps I)
         ; inst_root := inst_root I |}.

      Module SOrr :=
        SetOps Source.DependencyElt Source.DependencyElt Source.DependencyRel
        Source.DependencyRel.
      Definition restrictReal (R : PackageSet.t) (D : Source.DependencyRel.t) :
          Source.DependencyRel.t :=
        SOrr.map (fun '(p, (m, vs)) =>
          (p, (m, VSet.inter vs (Source.versions R m)))) D.

      Lemma cmpOpEval_ge : forall v c,
          cmpOpEval OpGe v c = true <-> ~ V.lt v c.
      Proof.
        intros v c; unfold cmpOpEval, cmpOpEvalBy.
        destruct (V.compare_spec v c) as [E | L | G]; split; intro H;
          try reflexivity; try discriminate H.
        - change (v = c) in E; subst c; apply VOrd.lt_irrefl.
        - contradiction.
        - intro H'; exact (VOrd.lt_irrefl (VOrd.lt_trans G H')).
      Qed.

      Lemma cmpOpEval_le : forall v c,
          cmpOpEval OpLe v c = true <-> ~ V.lt c v.
      Proof.
        intros v c; unfold cmpOpEval, cmpOpEvalBy.
        destruct (V.compare_spec v c) as [E | L | G]; split; intro H;
          try reflexivity; try discriminate H.
        - change (v = c) in E; subst c; apply VOrd.lt_irrefl.
        - intro H'; exact (VOrd.lt_irrefl (VOrd.lt_trans L H')).
        - contradiction.
      Qed.

      Lemma cmpOpEval_eq : forall v c,
          cmpOpEval OpEq v c = true <-> v = c.
      Proof.
        intros v c; unfold cmpOpEval, cmpOpEvalBy.
        destruct (V.compare_spec v c) as [E | L | G]; split; intro H;
          try reflexivity; try discriminate H.
        - exact E.
        - subst c; exfalso; exact (VOrd.lt_irrefl L).
        - subst c; exfalso; exact (VOrd.lt_irrefl G).
      Qed.

      Lemma sat_rangeFormula : forall lo hi v,
          Satisfies v (rangeFormula lo hi) <-> InRange lo hi v.
      Proof.
        intros lo hi v; unfold rangeFormula, InRange.
        destruct (V.eq_dec lo hi) as [<- | _]; cbn [Satisfies].
        - rewrite cmpOpEval_eq; split;
            [intros ->; split; apply VOrd.lt_irrefl | intros [H1 H2]].
          destruct (V.compare_spec v lo) as [E | L | G];
            [exact E | contradiction | contradiction].
        - rewrite cmpOpEval_ge, cmpOpEval_le; reflexivity.
      Qed.

      Lemma sat_disjoin : forall v phis,
          Satisfies v (disjoin phis) <->
          exists phi, List.In phi phis /\ Satisfies v phi.
      Proof.
        intros v phis; induction phis as [| phi phis IH].
        - cbn; split; [intros [] | intros [phi [[] _]]].
        - destruct phis as [| phi' phis'].
          + cbn [disjoin]; split.
            * intro Hs; exists phi; split; [left; reflexivity | exact Hs].
            * intros [psi [Hin Hs]]; destruct Hin as [<- | []]; exact Hs.
          + cbn [disjoin Satisfies]; rewrite IH; split.
            * intros [H | [psi [Hin Hs]]];
                [exists phi; split; [left |]; auto
                | exists psi; split; [right |]; auto].
            * intros [psi [Hin H]]; destruct Hin as [<- | Hin];
                [left; exact H |].
              right; exists psi; auto.
      Qed.

      Definition Covered (rs : list (V.t * V.t)) (v : V.t) : Prop :=
        exists lo hi, List.In (lo, hi) rs /\ InRange lo hi v.

      Lemma sat_rangesFormula : forall Vn vs v,
          Satisfies v (rangesFormula Vn vs) <->
          Covered (ranges vs (VSet.elements Vn) None) v.
      Proof.
        intros Vn vs v; unfold rangesFormula; rewrite sat_disjoin; split.
        - intros [phi [Hin Hs]]; apply in_map_iff in Hin.
          destruct Hin as [[lo hi] [<- Hin]]; apply sat_rangeFormula in Hs.
          exists lo, hi; auto.
        - intros [lo [hi [Hin Hr]]]; exists (rangeFormula lo hi); split.
          + apply in_map_iff; exists (lo, hi); auto.
          + apply sat_rangeFormula; exact Hr.
      Qed.

      Lemma sorted_head : forall v l,
          Sorted V.lt (v :: l) -> forall x, List.In x l -> V.lt v x.
      Proof.
        intros v l Hs; apply Sorted_extends in Hs;
          [| intros a b c; apply VOrd.lt_trans].
        apply Forall_forall; exact Hs.
      Qed.

      Lemma ranges_good : forall vs (Rep : V.t -> Prop) l cur,
          Sorted V.lt l ->
          (forall w x, Rep w -> List.In x l -> ~ V.lt w x -> List.In w l) ->
          match cur with
          | Some (lo, hi) =>
              (forall w, Rep w -> InRange lo hi w -> VSet.In w vs) /\
              (forall w, Rep w -> V.lt hi w -> List.In w l)
          | None => True
          end ->
          forall lo hi, List.In (lo, hi) (ranges vs l cur) ->
          forall w, Rep w -> InRange lo hi w -> VSet.In w vs.
      Proof.
        intros vs Rep l; induction l as [| v l IH];
          intros cur Hs Hup Hcur lo hi Hin.
        - destruct cur as [[lo' hi'] |]; cbn in Hin; [| destruct Hin].
          destruct Hin as [E | []]; injection E as <- <-; exact (proj1 Hcur).
        - assert (Hlt := sorted_head v l Hs).
          apply Sorted_inv in Hs; destruct Hs as [Hs _].
          assert (Hup' : forall w x, Rep w -> List.In x l -> ~ V.lt w x ->
                           List.In w l).
          { intros w x Hw Hx Hwx.
            destruct (Hup w x Hw (or_intror Hx) Hwx) as [<- | H]; [| exact H].
            exfalso; exact (Hwx (Hlt x Hx)). }
          assert (Habove : forall w, Rep w -> V.lt v w -> List.In w l).
          { intros w Hw Hvw.
            assert (Hwv : ~ V.lt w v)
              by (intro H; exact (VOrd.lt_irrefl (VOrd.lt_trans H Hvw))).
            destruct (Hup w v Hw (or_introl eq_refl) Hwv) as [<- | H];
              [exfalso; exact (VOrd.lt_irrefl Hvw) | exact H]. }
          cbn [ranges] in Hin; destruct (VSet.mem v vs) eqn:Hm.
          + apply VSet.mem_spec in Hm.
            refine (IH _ Hs Hup' _ lo hi Hin).
            destruct cur as [[lo' hi'] |]; (split; [| exact Habove]).
            * intros w Hw [H1 H2]; destruct Hcur as [Hgood Hab].
              destruct (VOrd.lt_dec hi' w) as [Hhw | Hhw];
                [| exact (Hgood w Hw (conj H1 Hhw))].
              destruct (Hab w Hw Hhw) as [<- | Hwl]; [exact Hm |].
              exfalso; exact (H2 (Hlt w Hwl)).
            * intros w Hw [H1 H2].
              destruct (V.compare_spec w v) as [E | L | G];
                [subst w; exact Hm | contradiction | contradiction].
          + destruct cur as [[lo' hi'] |].
            * destruct Hin as [E | Hin];
                [injection E as <- <-; exact (proj1 Hcur) |].
              exact (IH None Hs Hup' I lo hi Hin).
            * exact (IH None Hs Hup' I lo hi Hin).
      Qed.

      Lemma ranges_complete : forall vs l cur,
          Sorted V.lt l ->
          match cur with
          | Some (lo, hi) =>
              ~ V.lt hi lo /\ (forall x, List.In x l -> V.lt hi x)
          | None => True
          end ->
          (forall w, List.In w l -> VSet.In w vs ->
             Covered (ranges vs l cur) w) /\
          (forall lo hi, cur = Some (lo, hi) ->
             exists hi', List.In (lo, hi') (ranges vs l cur) /\ ~ V.lt hi' hi).
      Proof.
        intros vs l; induction l as [| v l IH]; intros cur Hs Hcur.
        - split; [intros w [] |].
          intros lo hi ->; exists hi; split;
            [left; reflexivity | apply VOrd.lt_irrefl].
        - assert (Hlt := sorted_head v l Hs).
          apply Sorted_inv in Hs; destruct Hs as [Hs _].
          cbn [ranges]; destruct (VSet.mem v vs) eqn:Hm.
          + destruct cur as [[lo hi] |].
            * destruct Hcur as [Hlh Hhx].
              assert (Hhv := Hhx v (or_introl eq_refl)).
              assert (Hvl : ~ V.lt v lo)
                by (intro H; exact (Hlh (VOrd.lt_trans Hhv H))).
              destruct (IH (Some (lo, v)) Hs (conj Hvl Hlt)) as [IH1 IH2].
              destruct (IH2 lo v eq_refl) as [hi' [Hin Hle]].
              split.
              -- intros w [<- | Hw] Hwv; [| exact (IH1 w Hw Hwv)].
                 exists lo, hi'; split; [exact Hin | split; assumption].
              -- intros lo0 hi0 E; injection E as <- <-.
                 exists hi'; split; [exact Hin |].
                 intro H; exact (Hle (VOrd.lt_trans H Hhv)).
            * destruct (IH (Some (v, v)) Hs (conj (@VOrd.lt_irrefl v) Hlt))
                as [IH1 IH2].
              destruct (IH2 v v eq_refl) as [hi' [Hin Hle]].
              split; [| intros lo hi E; discriminate E].
              intros w [<- | Hw] Hwv; [| exact (IH1 w Hw Hwv)].
              exists v, hi'; split;
                [exact Hin | split; [apply VOrd.lt_irrefl | exact Hle]].
          + destruct (IH None Hs I) as [IH1 _].
            split.
            * intros w [<- | Hw] Hwv;
                [apply VSet.mem_spec in Hwv; congruence |].
              destruct (IH1 w Hw Hwv) as [lo [hi [Hin Hr]]].
              exists lo, hi; split; [| exact Hr].
              destruct cur as [r |]; [right; exact Hin | exact Hin].
            * intros lo hi ->; exists hi; split;
                [left; reflexivity | apply VOrd.lt_irrefl].
      Qed.

      Lemma eval_rangesFormula : forall Vn vs,
          eval (rangesFormula Vn vs) Vn = VSet.inter vs Vn.
      Proof.
        intros Vn vs; apply VSet.ext; intro v.
        rewrite mem_eval, VSet.inter_spec, sat_rangesFormula.
        assert (Hs := VSet.elements_spec2 Vn).
        assert (Hel : forall w, List.In w (VSet.elements Vn) <-> VSet.In w Vn).
        { intro w; rewrite <- VSet.elements_spec1, SetoidList.InA_alt.
          split; [intro H; exists w; split; [reflexivity | exact H] |].
          intros [y [E H]]; assert (w = y) as -> by exact E; exact H. }
        split.
        - intros [Hv [lo [hi [Hin Hr]]]]; split; [| exact Hv].
          refine (ranges_good vs (fun w => List.In w (VSet.elements Vn)) _ None
                    Hs _ I lo hi Hin v (proj2 (Hel v) Hv) Hr).
          intros w x Hw _ _; exact Hw.
        - intros [Hvs Hv]; split; [exact Hv |].
          exact (proj1 (ranges_complete vs _ None Hs I) v (proj2 (Hel v) Hv)
                   Hvs).
      Qed.

      Theorem version_formula_reduce_lift : forall I',
          reduceDeps (lift I') =
          restrictReal (Source.inst_real I') (Source.inst_deps I').
      Proof.
        intros [R D r]; unfold lift;
          cbn [Source.inst_real Source.inst_deps Source.inst_root].
        apply Source.DependencyRel.ext; intros [p [n vs]].
        rewrite mem_reduceDeps; cbn [inst_real inst_deps].
        unfold restrictReal; rewrite SOrr.mem_map.
        split.
        - intros [phi [Hphi ->]].
          unfold liftDeps in Hphi; apply SOld.mem_map in Hphi.
          destruct Hphi as [[q [m ws]] [Hd E]]; cbn beta iota in E.
          injection E as -> -> ->.
          exists (q, (m, ws)); split; [exact Hd |].
          cbn beta iota; rewrite eval_rangesFormula; reflexivity.
        - intros [[q [m ws]] [Hd E]]; cbn beta iota in E.
          injection E as -> -> ->.
          exists (rangesFormula (Source.versions R m) ws); split.
          + unfold liftDeps; apply SOld.mem_map.
            exists (q, (m, ws)); split; [exact Hd | reflexivity].
          + rewrite eval_rangesFormula; reflexivity.
      Qed.

      Lemma inter_eval : forall phi Vn,
          VSet.inter (eval phi Vn) Vn = eval phi Vn.
      Proof.
        intros phi Vn; apply VSet.ext; intro v.
        rewrite VSet.inter_spec, mem_eval; tauto.
      Qed.

      Theorem version_formula_lift_reduce : forall I,
          lift (reduce I) = normalForm I.
      Proof.
        intros [R D r]; unfold lift, reduce, normalForm;
          cbn [Source.inst_real Source.inst_deps Source.inst_root
               inst_real inst_deps inst_root].
        f_equal.
        apply DependencyRel.ext; intros [p [n phi]].
        unfold liftDeps; rewrite SOld.mem_map, SOdd.mem_map; split.
        - intros [[q [m vs]] [Hd E]]; cbn beta iota in E.
          injection E as -> -> ->.
          apply mem_reduceDeps in Hd; destruct Hd as [psi [Hd ->]].
          exists (q, (m, psi)); split; [exact Hd | reflexivity].
        - intros [[q [m psi]] [Hd E]]; cbn beta iota in E.
          injection E as -> -> ->.
          exists (q, (m, eval psi (Source.versions R m))); split;
            [apply mem_reduceDeps; exists psi; auto | reflexivity].
      Qed.

      Theorem version_formula_reduce_lift_reduce : forall I,
          reduceDeps (normalForm I) = reduceDeps I.
      Proof.
        intros [R D r]; rewrite <- version_formula_lift_reduce.
        rewrite version_formula_reduce_lift; unfold reduce;
          cbn [Source.inst_real Source.inst_deps].
        apply Source.DependencyRel.ext; intros [p [n vs]].
        unfold restrictReal; rewrite SOrr.mem_map, mem_reduceDeps;
          cbn [inst_real inst_deps]; split.
        - intros [[q [m ws]] [Hd E]]; cbn beta iota in E.
          injection E as E1 E2 E3; subst.
          apply mem_reduceDeps in Hd; destruct Hd as [phi [Hd ->]].
          exists phi; split; [exact Hd | apply inter_eval].
        - intros [phi [Hd ->]].
          exists (p, (n, eval phi (Source.versions R n))); split;
            [apply mem_reduceDeps; exists phi; auto |].
          cbn beta iota; rewrite inter_eval; reflexivity.
      Qed.

      Lemma reduce_normalForm : forall I, reduce (normalForm I) = reduce I.
      Proof.
        intro I; unfold reduce; rewrite version_formula_reduce_lift_reduce.
        destruct I; reflexivity.
      Qed.

      Theorem version_formula_lift_reduce_idem : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intro I; rewrite <- (version_formula_lift_reduce (normalForm I)),
          reduce_normalForm.
        apply version_formula_lift_reduce.
      Qed.

      Theorem version_formula_lift_reduce_resolution_iff : forall I S,
          IsResolution (normalForm I) S <-> IsResolution I S.
      Proof.
        intros I S; rewrite <- !version_formula_correct, reduce_normalForm.
        reflexivity.
      Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Source.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := PackageSet.t.
    Definition IsResolution := IsResolution.
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition RetractionHyp (_ : Inst) (_ : Resolution) := True.
    Definition ResolutionEq := @eq Resolution.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) (S : PackageSet.t) := S.
    Definition encode (_ : Inst) (S : Resolution) := S.
    Definition soundness I S (_ : SoundnessHyp I) :=
      proj1 (Reduction.version_formula_correct I S).
    Definition completeness I S (_ : CompletenessHyp I) :=
      proj2 (Reduction.version_formula_correct I S).
    Definition retraction I S (_ : IsResolution I S) (_ : RetractionHyp I S) :
        ResolutionEq (decode I (encode I S)) S :=
      eq_refl.
  End AsReduction.

  Module AsLift <: Signatures.Lift Source.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := unit.
    Definition liftInput (_ : Inst) := tt.
    Definition LiftReduceHyp (_ : Inst) := True.
    Definition ResolutionIffHyp (_ : Inst) (_ : PackageSet.t) := True.
    Definition lift (_ : LiftInput) (I' : Source.Inst) := Some (L.lift I').
    Definition normalForm := L.normalForm.
    Definition lift_reduce I (_ : LiftReduceHyp I) :=
      f_equal Some (L.version_formula_lift_reduce I).
    Definition lift_reduce_resolution_iff I S (_ : ResolutionIffHyp I S) :=
      L.version_formula_lift_reduce_resolution_iff I S.
    Definition lift_reduce_idem := L.version_formula_lift_reduce_idem.
  End AsLift.
End VersionFormula.
