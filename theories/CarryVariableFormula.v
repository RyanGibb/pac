From Stdlib Require Import Orders OrdersEx OrdersFacts List.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula
  VariableFormula.
Import ListNotations.

Module BoolFinite <: FiniteUsualOrderedType.
  Include UOTFromCompare BoolComp.
  Definition enum : list t := (false :: true :: nil).
  Lemma enum_complete : forall x : t, List.In x enum.
  Proof. intros [|]; simpl; auto. Qed.
End BoolFinite.

Module NatVF := VariableFormula Nat_as_OT Nat_as_OT BoolFinite Nat_as_OT.

(* Two instances with one normal form and different reductions: no codec
   that reads only the normal form can be the reduction's on both. *)
Module NoCodec.
  Import NatVF.Reduction.
  Module C := NatVF.Reduction.Reduced.
  Module FC := NatVF.FormulaCalculus.
  Module AR := NatVF.AsReduction.
  Module AL := NatVF.AsLift.

  Definition dom (_ : bool) : NatVF.YSet.t := NatVF.YSet.ofList [1; 2].
  Definition p0 : NatVF.Package.t := (0, 0).

  Definition inst (psi : NatVF.Formula) : AR.Inst :=
    (NatVF.MkInst (NatVF.PackageSet.singleton p0)
       (NatVF.DependencyRel.singleton (p0, psi)) dom p0, 0).

  (* x <= 2, and x = 1 or x = 2, where x ranges over {1, 2}. *)
  Definition I1 := inst (NatVF.FVarCmp false OpLe 2).
  Definition I2 := inst (NatVF.FDisj (NatVF.FVarCmp false OpEq 1)
                           (NatVF.FVarCmp false OpEq 2)).

  Definition S0 : AR.Resolution := (NatVF.PackageSet.singleton p0, fun _ => 1).

  Lemma deps_same :
      NatVF.inst_deps (Lifting.normalForm (fst I1)) =
      NatVF.inst_deps (Lifting.normalForm (fst I2)).
  Proof.
    apply NatVF.DependencyRel.ext, NatVF.DependencyRel.equal_spec.
    vm_compute; reflexivity.
  Qed.

  Lemma normalForm_same : AL.normalForm I1 = AL.normalForm I2.
  Proof.
    assert (E : forall J, Lifting.normalForm J =
              NatVF.MkInst (NatVF.inst_real J)
                (NatVF.inst_deps (Lifting.normalForm J))
                (NatVF.inst_dom J) (NatVF.inst_root J)) by reflexivity.
    unfold AL.normalForm; rewrite (E (fst I1)), (E (fst I2)), deps_same.
    reflexivity.
  Qed.

  Definition dj : Name.t :=
    Name.Disjunct
      [FC.FAtom (inr false) (cmpVersionSet dom false OpEq 1);
       FC.FAtom (inr false) (cmpVersionSet dom false OpEq 2)].

  Example reduce_I2_disjunct :
    C.DependencyRel.mem (embedPkg p0, (dj, FC.Reduction.idxSet 2))
      (C.inst_deps (AR.reduce I2)) = true.
  Proof. vm_compute; reflexivity. Qed.

  Definition notDisjunct (q : C.Package.t) : bool :=
    match fst q with Name.Disjunct _ => false | _ => true end.

  Example reduce_I1_no_disjunct :
    C.PackageSet.for_all notDisjunct (C.inst_real (AR.reduce I1)) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* F stands for any codec that reads the normal form only, such as
     encodeW (embedW (normalForm I)) of an embedded resolution. *)
  Theorem no_codec : forall F : AR.Inst -> AR.Resolution -> C.PackageSet.t,
      C.IsResolution (AR.reduce I1) (F (AL.normalForm I1) S0) ->
      C.IsResolution (AR.reduce I2) (F (AL.normalForm I2) S0) -> False.
  Proof.
    intros F H1 H2; rewrite <- normalForm_same in H2.
    destruct H1 as [Hsub _ _ _]; destruct H2 as [_ Hroot Hclo _].
    destruct (Hclo _ Hroot dj (FC.Reduction.idxSet 2)) as [v [_ Hv]].
    { apply C.DependencyRel.mem_spec; exact reduce_I2_disjunct. }
    apply Hsub in Hv.
    assert (H := reduce_I1_no_disjunct).
    apply C.PackageSet.for_all_spec in H;
      [| intros a b E; hnf in E; subst; reflexivity].
    assert (E := H _ Hv); cbn in E; discriminate E.
  Qed.

  Lemma S0_res : forall I, I = I1 \/ I = I2 -> AR.IsResolution I S0.
  Proof.
    intros I HI; unfold AR.IsResolution, S0.
    destruct HI as [-> | ->]; unfold I1, I2, inst; cbn [fst snd];
      constructor;
      cbn [NatVF.inst_real NatVF.inst_deps NatVF.inst_dom NatVF.inst_root].
    1, 6: intros q Hq; exact Hq.
    1, 5: apply NatVF.PackageSet.singleton_spec; reflexivity.
    1, 4: intros p _ psi Hd; apply NatVF.DependencyRel.singleton_spec in Hd;
          injection Hd as -> ->; vm_compute; auto.
    1, 3: intros n v v' Hv Hv';
          apply NatVF.PackageSet.singleton_spec in Hv, Hv'; congruence.
    all: intro x; apply NatVF.YSet.mem_spec; vm_compute; reflexivity.
  Qed.

  (* The codec lemma in its strong form: at the normal form, encode is the
     reduction's encode at I. *)
  Corollary no_encode_codec :
      forall F : AR.Inst -> AR.Resolution -> C.PackageSet.t,
      F (AL.normalForm I1) S0 = AR.encode I1 S0 ->
      F (AL.normalForm I2) S0 = AR.encode I2 S0 -> False.
  Proof.
    intros F E1 E2; apply (no_codec F).
    - rewrite E1; exact (AR.completeness I1 S0 Logic.I
                           (S0_res I1 (or_introl eq_refl))).
    - rewrite E2; exact (AR.completeness I2 S0 Logic.I
                           (S0_res I2 (or_intror eq_refl))).
  Qed.
End NoCodec.

(* Variable Formula's normal form with every variable atom read back as one
   comparison against a domain value or y0, so that reducing the normal
   form gives the reduction of the instance. *)
Module Variant (N V : UsualOrderedType) (X : FiniteUsualOrderedType)
    (Y : UsualOrderedType).
  Module VF := VariableFormula N V X Y.
  Import VF VF.Reduction.
  Module FC := VF.FormulaCalculus.
  Module YF := OrderedTypeFacts Y.
  Local Open Scope bool_scope.

  Definition negOp (o : CmpOp) : CmpOp :=
    match o with
    | OpGe => OpLt | OpLt => OpGe | OpGt => OpLe | OpLe => OpGt
    | OpEq => OpNe | OpNe => OpEq
    end.

  Lemma opEvalY_negOp : forall o a b,
      opEvalY (negOp o) a b = negb (opEvalY o a b).
  Proof.
    intros [] a b; unfold opEvalY, cmpOpEvalBy; cbn [negOp];
      destruct (Y.compare a b); reflexivity.
  Qed.

  Definition cmpSet (D : YSet.t) (o : CmpOp) (y : Y.t) : YSet.t :=
    YSet.filter (fun d => opEvalY o d y) D.

  Lemma mem_cmpSet : forall D o y d,
      YSet.In d (cmpSet D o y) <-> YSet.In d D /\ opEvalY o d y = true.
  Proof.
    intros D o y d; unfold cmpSet.
    rewrite YSet.filter_spec; [reflexivity |].
    intros a b E; hnf in E; subst; reflexivity.
  Qed.

  Definition cands (D : YSet.t) (y0 : Y.t) : list (CmpOp * Y.t) :=
    List.flat_map (fun y => List.map (fun o => (o, y))
                              [OpEq; OpNe; OpLe; OpLt; OpGe; OpGt])
      (YSet.elements D ++ [y0]).

  Definition findCmp (D T : YSet.t) (y0 : Y.t) : option (CmpOp * Y.t) :=
    List.find (fun c => YSet.equal (cmpSet D (fst c) (snd c)) T)
      (cands D y0).

  Lemma in_cands : forall D y0 o y,
      YSet.In y D \/ y = y0 -> List.In (o, y) (cands D y0).
  Proof.
    intros D y0 o y Hy; unfold cands; apply List.in_flat_map.
    exists y; split.
    - apply List.in_app_iff; destruct Hy as [Hy | ->];
        [left; apply SOyl.elements_in; exact Hy | right; left; reflexivity].
    - apply List.in_map_iff; exists o; split; [reflexivity |].
      destruct o; cbn; tauto.
  Qed.

  Lemma cmp_lt_le : forall a b c,
      Y.compare a b <> Gt -> Y.compare b c = Lt -> Y.compare a c = Lt.
  Proof.
    intros a b c H1 H2; destruct (Y.compare a b) eqn:E.
    - apply YF.compare_eq_iff in E; subst; exact H2.
    - exact (Lifting.YFacts.compare_lt_trans _ _ _ E H2).
    - contradiction H1; reflexivity.
  Qed.

  Lemma cmp_lt_le' : forall a b c,
      Y.compare a b = Lt -> Y.compare b c <> Gt -> Y.compare a c = Lt.
  Proof.
    intros a b c H1 H2; destruct (Y.compare b c) eqn:E.
    - apply YF.compare_eq_iff in E; subst; exact H1.
    - exact (Lifting.YFacts.compare_lt_trans _ _ _ H1 E).
    - contradiction H2; reflexivity.
  Qed.

  Lemma empty_rep : forall D y0, exists c, List.In c (cands D y0) /\
      forall d, ~ YSet.In d (cmpSet D (fst c) (snd c)).
  Proof.
    intros D y0; destruct (YSet.min_elt D) as [m |] eqn:Em.
    - exists (OpLt, m); split; [apply in_cands; left;
                                exact (YSet.min_elt_spec1 Em) |].
      intros d Hd; apply mem_cmpSet in Hd; destruct Hd as [Hd Ho].
      apply (YSet.min_elt_spec2 Em Hd); apply YF.compare_lt_iff.
      cbn [fst snd opEvalY cmpOpEvalBy] in Ho; revert Ho.
      destruct (Y.compare d m); intro Ho; congruence.
    - exists (OpEq, y0); split; [apply in_cands; right; reflexivity |].
      intros d Hd; apply mem_cmpSet in Hd.
      exact (YSet.min_elt_spec3 Em (proj1 Hd)).
  Qed.

  Lemma rep : forall D y0 o y, exists c, List.In c (cands D y0) /\
      cmpSet D (fst c) (snd c) = cmpSet D o y.
  Proof.
    intros D y0 o y.
    assert (Hempty : (forall d, ~ YSet.In d (cmpSet D o y)) ->
              exists c, List.In c (cands D y0) /\
                cmpSet D (fst c) (snd c) = cmpSet D o y).
    { intro H0; destruct (empty_rep D y0) as [c [Hc H1]].
      exists c; split; [exact Hc |]; apply YSet.ext; intro d; split;
        intro Hd; [destruct (H1 d Hd) | destruct (H0 d Hd)]. }
    destruct (YSet.mem y D) eqn:Hy.
    { exists (o, y); split; [apply in_cands; left; apply YSet.mem_spec;
                             exact Hy | reflexivity]. }
    assert (Hny : forall d, YSet.In d D -> d <> y).
    { intros d Hd ->; apply YSet.mem_spec in Hd; congruence. }
    assert (Hlt : forall d, YSet.In d D -> Y.compare d y <> Eq).
    { intros d Hd E; apply YF.compare_eq_iff in E; exact (Hny d Hd E). }
    destruct o.
    5: { apply Hempty; intros d Hd; apply mem_cmpSet in Hd.
         destruct Hd as [Hd Ho]; cbn [fst snd opEvalY cmpOpEvalBy] in Ho.
         destruct (Y.compare d y) eqn:E; try discriminate Ho.
         exact (Hlt d Hd E). }
    5: { destruct (YSet.min_elt D) as [m |] eqn:Em.
         - exists (OpGe, m); split;
             [apply in_cands; left; exact (YSet.min_elt_spec1 Em) |].
           cbn [fst snd]; apply YSet.ext; intro d; rewrite !mem_cmpSet.
           split; intros [Hd _]; split; [exact Hd | | exact Hd |].
           + unfold opEvalY, cmpOpEvalBy; destruct (Y.compare d y) eqn:E;
               [destruct (Hlt d Hd E) | reflexivity | reflexivity].
           + unfold opEvalY, cmpOpEvalBy; destruct (Y.compare d m) eqn:E;
               try reflexivity.
             apply YF.compare_lt_iff in E.
             destruct (YSet.min_elt_spec2 Em Hd E).
         - apply Hempty; intros d Hd; apply mem_cmpSet in Hd.
           exact (YSet.min_elt_spec3 Em (proj1 Hd)). }
    1, 2: match goal with |- exists _, _ /\ _ = ?T =>
            destruct (YSet.min_elt T) as [m |] eqn:Em;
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
            [ rewrite Lifting.YFacts.compare_antisym, Emy; reflexivity
            | rewrite Lifting.YFacts.compare_antisym;
              revert Ho; destruct (Y.compare d m); intro Ho;
              try discriminate Ho; discriminate ]
          | rewrite Lifting.YFacts.compare_antisym, Edy; reflexivity ].
    1, 2: destruct (Y.compare d m) eqn:E; try reflexivity;
          apply YF.compare_lt_iff in E; exfalso;
          refine (YSet.min_elt_spec2 Em _ E);
          apply mem_cmpSet; exact (conj Hd Ho).
    1, 2: match goal with |- exists _, _ /\ _ = ?T =>
            destruct (YSet.max_elt T) as [m |] eqn:Em;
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
          apply YF.compare_gt_iff in E; exfalso;
          refine (YSet.max_elt_spec2 Em _ E);
          apply mem_cmpSet; exact (conj Hd Ho).
  Qed.
  Module FCN.
    Import FC.Reduction.
    Lemma single_ex : forall (P : FC.Formula -> Prop) b,
        (exists a, FC.PackageFormulaSet.In a
                     (FC.PackageFormulaSet.singleton b) /\ P a) <-> P b.
    Proof.
      intros P b; split.
      - intros [a [Ha HP]]; apply FC.PackageFormulaSet.singleton_spec in Ha.
        hnf in Ha; subst a; exact HP.
      - intro HP; exists b; split; [| exact HP].
        apply FC.PackageFormulaSet.singleton_spec; reflexivity.
    Qed.

    Lemma union_ex : forall (P : FC.Formula -> Prop) s s',
        (exists a, FC.PackageFormulaSet.In a (FC.PackageFormulaSet.union s s')
                   /\ P a) <->
        (exists a, FC.PackageFormulaSet.In a s /\ P a) \/
        (exists a, FC.PackageFormulaSet.In a s' /\ P a).
    Proof.
      intros P s s'; split.
      - intros [a [Ha HP]]; apply FC.PackageFormulaSet.union_spec in Ha.
        destruct Ha as [Ha | Ha]; [left | right]; exists a; auto.
      - intros [[a [Ha HP]] | [a [Ha HP]]]; exists a; split; try exact HP;
          apply FC.PackageFormulaSet.union_spec; auto.
    Qed.

    Lemma complementVS_inter : forall Vq m vs,
        complementVS Vq m (FC.VSet.inter (Vq m) vs) = complementVS Vq m vs.
    Proof.
      intros Vq m vs; apply Reduced.VSet.ext; intro w.
      rewrite !mem_complementVS.
      split; intros [H | [u [Hu [Hn E]]]]; try (left; exact H); right;
        exists u; (split; [exact Hu | split; [| exact E]]); intro Hv.
      - apply Hn, FC.VSet.inter_spec; split; assumption.
      - apply FC.VSet.inter_spec in Hv; apply Hn; exact (proj2 Hv).
    Qed.

    Lemma negSpine_shape : forall Vq R, exists c cs,
        negSpine R = c :: cs /\
        spine (Lifting.unspine c cs) = c :: cs /\
        (forall n i, encodeDisj Vq n i (Lifting.unspine c cs) =
                     encodeConjNeg Vq n i R) /\
        (forall n i, arisingDisj n i (Lifting.unspine c cs) =
                     arisingConjNeg n i R) /\
        (forall m, NSet.In m (fnames (Lifting.unspine c cs)) <->
                   NSet.In m (fnames R)).
    Proof.
      intros Vq R; induction R as [m vs | R1 _ R2 IH | R1 _ R2 _ | R' _].
      - exists (FC.FNeg (FC.FAtom m vs)), nil.
        refine (conj eq_refl (conj eq_refl (conj _ (conj _ _))));
          intros; reflexivity.
      - destruct IH as [c [cs [Hn [Hs [He [Ha Hf]]]]]].
        exists (FC.FNeg R1), (c :: cs); cbn [negSpine]; rewrite Hn.
        cbn [Lifting.unspine spine]; rewrite Hs.
        split; [reflexivity |]; split; [reflexivity |].
        split; [| split].
        + intros n i; cbn [encodeDisj encode encodeConjNeg]; rewrite He.
          reflexivity.
        + intros n i; cbn [arisingDisj arisingPkgs arisingConjNeg]; rewrite Ha.
          reflexivity.
        + intro m; cbn [fnames]; rewrite !NSet.union_spec, Hf; reflexivity.
      - exists (FC.FNeg (FC.FDisj R1 R2)), nil.
        refine (conj eq_refl (conj eq_refl (conj _ (conj _ _))));
          intros; reflexivity.
      - exists (FC.FNeg (FC.FNeg R')), nil.
        refine (conj eq_refl (conj eq_refl (conj _ (conj _ _))));
          intros; reflexivity.
    Qed.

    Lemma unspine_neg : forall Vq L R,
        (forall q, encode Vq q (Lifting.unspine (FC.FNeg L) (negSpine R)) =
                   encodeNNFneg Vq q (FC.FConj L R)) /\
        (forall q, arisingPkgs q (Lifting.unspine (FC.FNeg L) (negSpine R)) =
                   arisingNeg q (FC.FConj L R)) /\
        (forall m, NSet.In m
                     (fnames (Lifting.unspine (FC.FNeg L) (negSpine R))) <->
                   NSet.In m (fnames L) \/ NSet.In m (fnames R)).
    Proof.
      intros Vq L R.
      destruct (negSpine_shape Vq R) as [c [cs [Hn [Hs [He [Ha Hf]]]]]].
      rewrite Hn; cbn [Lifting.unspine]; split; [| split].
      - intro q; cbn [encode encodeNNFneg]; rewrite Hn, Hs, He; reflexivity.
      - intro q; cbn [arisingPkgs arisingNeg]; rewrite Hn, Hs, Ha; reflexivity.
      - intro m; cbn [fnames]; rewrite NSet.union_spec, Hf; reflexivity.
    Qed.

    Lemma encode_atoms : forall Vq psi q d,
        (Reduced.DependencyRel.In d (encode Vq q psi) <->
         exists a, FC.PackageFormulaSet.In a (Lifting.atoms Vq psi) /\
           Reduced.DependencyRel.In d (encode Vq q a)) /\
        (Reduced.DependencyRel.In d (encodeNNFneg Vq q psi) <->
         exists a, FC.PackageFormulaSet.In a (Lifting.atomsNeg Vq psi) /\
           Reduced.DependencyRel.In d (encode Vq q a)).
    Proof.
      intros Vq psi; induction psi as [m vs | L IHL R IHR | L IHL R IHR
                                      | P IHP]; intros q d;
        cbn [Lifting.atoms Lifting.atomsNeg]; rewrite ?single_ex, ?union_ex.
      - split; [reflexivity |].
        destruct (VF.Absent.hasAbsent m) eqn:Hm; cbn [encode encodeNNFneg].
        + rewrite complementVS_inter; reflexivity.
        + unfold complementVS, absentVS; rewrite Hm; reflexivity.
      - split.
        + cbn [encode]; rewrite Reduced.DependencyRel.union_spec,
            (proj1 (IHL q d)), (proj1 (IHR q d)); reflexivity.
        + rewrite (proj1 (unspine_neg Vq L R)); reflexivity.
      - split; [reflexivity |].
        cbn [encodeNNFneg]; rewrite Reduced.DependencyRel.union_spec,
          (proj2 (IHL q d)), (proj2 (IHR q d)); reflexivity.
      - cbn [encode encodeNNFneg].
        split; [exact (proj2 (IHP q d)) | exact (proj1 (IHP q d))].
    Qed.

    Lemma arising_atoms : forall psi Vq q p,
        (Reduced.PackageSet.In p (arisingPkgs q psi) <->
         exists a, FC.PackageFormulaSet.In a (Lifting.atoms Vq psi) /\
           Reduced.PackageSet.In p (arisingPkgs q a)) /\
        (Reduced.PackageSet.In p (arisingNeg q psi) <->
         exists a, FC.PackageFormulaSet.In a (Lifting.atomsNeg Vq psi) /\
           Reduced.PackageSet.In p (arisingPkgs q a)).
    Proof.
      intro psi; induction psi as [m vs | L IHL R IHR | L IHL R IHR
                                  | P IHP]; intros Vq q p;
        cbn [Lifting.atoms Lifting.atomsNeg]; rewrite ?single_ex, ?union_ex.
      - split; [reflexivity |].
        destruct (VF.Absent.hasAbsent m); cbn [arisingPkgs arisingNeg];
          reflexivity.
      - split.
        + cbn [arisingPkgs]; rewrite Reduced.PackageSet.union_spec,
            (proj1 (IHL Vq q p)), (proj1 (IHR Vq q p)); reflexivity.
        + rewrite (proj1 (proj2 (unspine_neg Vq L R))); reflexivity.
      - split; [reflexivity |].
        cbn [arisingNeg]; rewrite Reduced.PackageSet.union_spec,
          (proj2 (IHL Vq q p)), (proj2 (IHR Vq q p)); reflexivity.
      - cbn [arisingPkgs arisingNeg].
        split; [exact (proj2 (IHP Vq q p)) | exact (proj1 (IHP Vq q p))].
    Qed.

    Lemma fnames_atoms : forall Vq psi m,
        (NSet.In m (fnames psi) <->
         exists a, FC.PackageFormulaSet.In a (Lifting.atoms Vq psi) /\
           NSet.In m (fnames a)) /\
        (NSet.In m (fnames psi) <->
         exists a, FC.PackageFormulaSet.In a (Lifting.atomsNeg Vq psi) /\
           NSet.In m (fnames a)).
    Proof.
      intros Vq psi; induction psi as [n vs | L IHL R IHR | L IHL R IHR
                                      | P IHP]; intro m;
        cbn [Lifting.atoms Lifting.atomsNeg]; rewrite ?single_ex, ?union_ex.
      - split; [reflexivity |].
        destruct (VF.Absent.hasAbsent n); cbn [fnames]; reflexivity.
      - split.
        + cbn [fnames]; rewrite NSet.union_spec,
            (proj1 (IHL m)), (proj1 (IHR m)); reflexivity.
        + rewrite (proj2 (proj2 (unspine_neg Vq L R))).
          cbn [fnames]; rewrite NSet.union_spec; reflexivity.
      - split; [reflexivity |].
        cbn [fnames]; rewrite NSet.union_spec,
          (proj2 (IHL m)), (proj2 (IHR m)); reflexivity.
      - cbn [fnames].
        split; [exact (proj2 (IHP m)) | exact (proj1 (IHP m))].
    Qed.

    Lemma mem_nf_deps : forall J p a,
        FC.DependencyRel.In (p, a)
          (FC.inst_deps (Lifting.normalForm J)) <->
        exists psi, FC.DependencyRel.In (p, psi) (FC.inst_deps J) /\
          FC.PackageFormulaSet.In a
            (Lifting.atoms (FC.Source.versions (FC.inst_real J)) psi).
    Proof.
      intros J p a; unfold Lifting.normalForm; cbn [FC.inst_deps].
      rewrite Lifting.SOda.mem_unionMap; split.
      - intros [[p0 psi] [Hd Hin]]; cbn beta iota in Hin.
        unfold FC.depEdges in Hin; apply FC.SOfd.mem_map in Hin.
        destruct Hin as [b [Hb E]]; injection E as -> ->.
        exists psi; split; assumption.
      - intros [psi [Hd Ha]]; exists (p, psi); split; [exact Hd |].
        cbn beta iota; unfold FC.depEdges; apply FC.SOfd.mem_map.
        exists a; split; [exact Ha | reflexivity].
    Qed.

    Theorem reduceDeps_normalForm : forall J,
        reduceDeps (Lifting.normalForm J) = reduceDeps J.
    Proof.
      intro J; apply Reduced.DependencyRel.ext; intro d.
      rewrite !mem_reduceDeps.
      change (FC.inst_real (Lifting.normalForm J)) with (FC.inst_real J).
      set (Vq := FC.Source.versions (FC.inst_real J)).
      split.
      - intros [p [a [Hd Hin]]]; apply mem_nf_deps in Hd.
        destruct Hd as [psi [Hd Ha]]; exists p, psi; split; [exact Hd |].
        apply (proj1 (encode_atoms Vq psi (embedPkg p) d)).
        exists a; split; assumption.
      - intros [p [psi [Hd Hin]]].
        apply (proj1 (encode_atoms Vq psi (embedPkg p) d)) in Hin.
        destruct Hin as [a [Ha Hin]]; exists p, a; split; [| exact Hin].
        apply mem_nf_deps; exists psi; split; assumption.
    Qed.

    Lemma depNames_normalForm : forall J m,
        NSet.In m (depNames (FC.inst_deps (Lifting.normalForm J))) <->
        NSet.In m (depNames (FC.inst_deps J)).
    Proof.
      intros J m; rewrite !mem_depNames.
      set (Vq := FC.Source.versions (FC.inst_real J)); split.
      - intros [p [a [Hd Hm]]]; apply mem_nf_deps in Hd.
        destruct Hd as [psi [Hd Ha]]; exists p, psi; split; [exact Hd |].
        apply (proj1 (fnames_atoms Vq psi m)); exists a; split; assumption.
      - intros [p [psi [Hd Hm]]].
        apply (proj1 (fnames_atoms Vq psi m)) in Hm.
        destruct Hm as [a [Ha Hm]]; exists p, a; split; [| exact Hm].
        apply mem_nf_deps; exists psi; split; assumption.
    Qed.

    Theorem reduceReal_normalForm : forall J,
        reduceReal (Lifting.normalForm J) = reduceReal J.
    Proof.
      intro J; apply Reduced.PackageSet.ext; intro p'.
      rewrite !mem_reduceReal.
      change (FC.inst_real (Lifting.normalForm J)) with (FC.inst_real J).
      set (Vq := FC.Source.versions (FC.inst_real J)).
      assert (Hn : forall n,
                 NSet.In n (instNames (FC.inst_real J)
                                 (FC.inst_deps (Lifting.normalForm J))) <->
                 NSet.In n (instNames (FC.inst_real J) (FC.inst_deps J))).
      { intro n; rewrite !mem_instNames, depNames_normalForm; reflexivity. }
      assert (Ha : (exists p psi,
                     FC.DependencyRel.In (p, psi)
                       (FC.inst_deps (Lifting.normalForm J)) /\
                     Reduced.PackageSet.In p'
                       (arisingPkgs (embedPkg p) psi)) <->
                   (exists p psi,
                     FC.DependencyRel.In (p, psi) (FC.inst_deps J) /\
                     Reduced.PackageSet.In p' (arisingPkgs (embedPkg p) psi))).
      { split.
        - intros [p [a [Hd Hin]]]; apply mem_nf_deps in Hd.
          destruct Hd as [psi [Hd Ha]]; exists p, psi; split; [exact Hd |].
          apply (proj1 (arising_atoms psi Vq (embedPkg p) p')).
          exists a; split; assumption.
        - intros [p [psi [Hd Hin]]].
          apply (proj1 (arising_atoms psi Vq (embedPkg p) p')) in Hin.
          destruct Hin as [a [Ha Hin]]; exists p, a; split; [| exact Hin].
          apply mem_nf_deps; exists psi; split; assumption. }
      rewrite Ha; split; (intros [H | [H | [n [H1 H2]]]];
        [left; exact H | right; left; exact H |
         right; right; exists n; split; [apply Hn; exact H1 | exact H2]]).
    Qed.
  End FCN.

  Fixpoint decodeFormulaC (Y_x : X.t -> YSet.t) (y0 : Y.t) (m : N.t)
      (chi : FC.Formula) : Formula :=
    match chi with
    | FC.FAtom (inl n) ws => FAtom n (Lifting.decodeVS ws)
    | FC.FAtom (inr x) ws =>
        match findCmp (Y_x x) (YSet.inter (Lifting.decodeYS ws) (Y_x x)) y0
        with
        | Some (o, y) => FVarCmp x o y
        | None =>
            Lifting.valuesFormula m x
              (YSet.elements (YSet.inter (Lifting.decodeYS ws) (Y_x x)))
        end
    | FC.FConj a b =>
        FConj (decodeFormulaC Y_x y0 m a) (decodeFormulaC Y_x y0 m b)
    | FC.FDisj a b =>
        FDisj (decodeFormulaC Y_x y0 m a) (decodeFormulaC Y_x y0 m b)
    | FC.FNeg a => FNeg (decodeFormulaC Y_x y0 m a)
    end.

  Definition normalFormC (I : Inst) (y0 : Y.t) : Inst :=
    {| inst_real := inst_real I
     ; inst_deps :=
         Lifting.SOdd.unionMap (fun '(p, psi) =>
           Lifting.SOfd.map
             (fun chi => (p, decodeFormulaC (inst_dom I) y0 (fst p) chi))
             (Lifting.FCLifting.atoms
                (liftOracle (inst_dom I) (Source.versions (inst_real I)))
                (liftFormula (inst_dom I) psi))) (inst_deps I)
     ; inst_dom := inst_dom I
     ; inst_root := inst_root I |}.

  Definition liftAtomsC (Y_x : X.t -> YSet.t) (y0 : Y.t)
      (R' : Reduced.PackageSet.t) (D' : Reduced.DependencyRel.t) :
      DependencyRel.t :=
    Lifting.SOal.filterMap (fun '(q, chi) =>
        match q with
        | (inl m, inl v) => Some ((m, v), decodeFormulaC Y_x y0 m chi)
        | _ => None
        end) (Lifting.FCLifting.liftAtoms R' D').

  Definition liftC (Y_x : X.t -> YSet.t) (y0 : Y.t) (r : Package.t)
      (I' : Reduced.Inst) : Inst :=
    {| inst_real := Lifting.liftReal (Reduced.inst_real I')
     ; inst_deps :=
         liftAtomsC Y_x y0 (Reduced.inst_real I') (Reduced.inst_deps I')
     ; inst_dom := Y_x
     ; inst_root := r |}.

  Theorem liftAtomsC_reduceDeps : forall I y0,
      liftAtomsC (inst_dom I) y0 (reduceReal I) (reduceDeps I) =
      inst_deps (normalFormC I y0).
  Proof.
    intros [R D Y_x r] y0; apply DependencyRel.ext; intros [[m v] phi].
    assert (Ea := fun psi => proj1 (Lifting.FCLifting.atoms_ext _ _ psi
                                      (versions_liftReal Y_x R))).
    unfold liftAtomsC, normalFormC, reduceReal, reduceDeps;
      cbn [inst_real inst_deps inst_dom inst_root].
    rewrite Lifting.FCLifting.liftAtoms_reduceDeps;
      cbn [FormulaCalculus.inst_real FormulaCalculus.inst_deps].
    rewrite Lifting.SOal.mem_filterMap, Lifting.SOdd.mem_unionMap.
    split.
    - intros [[q chi] [Hin Hf]].
      destruct q as [[m' | x] [v' | y]]; cbn beta iota in Hf;
        try discriminate Hf.
      injection Hf as -> -> <-.
      apply Lifting.FCLifting.SOda.mem_unionMap in Hin.
      destruct Hin as [[p0 psi0] [Hd Hin]].
      apply mem_liftDeps in Hd; destruct Hd as [p1 [psi [Hd E]]].
      injection E as -> ->.
      unfold FormulaCalculus.depEdges in Hin;
        apply FormulaCalculus.SOfd.mem_map in Hin.
      destruct Hin as [a [Ha E]]; destruct p1 as [m1 v1].
      unfold liftPkg in E; cbn [fst snd] in E; injection E as -> -> ->.
      exists ((m1, v1), psi); split; [exact Hd |].
      apply Lifting.SOfd.mem_map; exists a; split; [| reflexivity].
      rewrite <- Ea; exact Ha.
    - intros [[p1 psi] [Hd Hin]]; apply Lifting.SOfd.mem_map in Hin.
      destruct Hin as [a [Ha E]]; injection E as <- ->.
      exists ((inl m, inl v), a); split; [| reflexivity].
      apply Lifting.FCLifting.SOda.mem_unionMap.
      exists (liftPkg (m, v), liftFormula Y_x psi); split.
      + apply mem_liftDeps; exists (m, v), psi; auto.
      + unfold FormulaCalculus.depEdges; apply FormulaCalculus.SOfd.mem_map.
        exists a; split; [rewrite Ea; exact Ha | reflexivity].
  Qed.

  Theorem liftC_round_trip : forall I y0,
      liftC (inst_dom I) y0 (inst_root I) (reduce I) = normalFormC I y0.
  Proof.
    intros I y0; unfold liftC, reduce.
    cbn [Reduced.inst_real Reduced.inst_deps].
    rewrite Lifting.liftReal_reduceReal, liftAtomsC_reduceDeps.
    destruct I; reflexivity.
  Qed.

  Lemma sat_decodeFormulaC : forall Y_x y0 S sigma m chi,
      (forall x, YSet.In (sigma x) (Y_x x)) ->
      Satisfies S sigma (decodeFormulaC Y_x y0 m chi) <->
      FormulaCalculus.Satisfies (liftModel S sigma) chi.
  Proof.
    intros Y_x y0 S sigma m chi Hs;
      induction chi as [n ws | chiL IHL chiR IHR | chiL IHL chiR IHR
                       | chi' IH].
    - destruct n as [n | x]; cbn [decodeFormulaC].
      + cbn [Satisfies FormulaCalculus.Satisfies]; split.
        * intros [v [Hv HS]]; exists (inl v); split;
            [apply Lifting.mem_decodeVS; exact Hv |].
          apply mem_liftModel_inl; exists v; auto.
        * intros [w [Hw HS]]; apply mem_liftModel_inl in HS.
          destruct HS as [v [-> HS]]; exists v; split; [| exact HS].
          apply Lifting.mem_decodeVS; exact Hw.
      + destruct (findCmp (Y_x x)
                    (YSet.inter (Lifting.decodeYS ws) (Y_x x)) y0)
          as [[o y] |] eqn:Ef.
        * apply List.find_some in Ef; destruct Ef as [_ Ef].
          cbn [fst snd] in Ef; apply YSet.equal_spec in Ef.
          cbn [Satisfies FormulaCalculus.Satisfies]; split.
          -- intro Ho; exists (inr (sigma x)); split;
               [| apply mem_liftModel_inr; reflexivity].
             assert (H : YSet.In (sigma x) (cmpSet (Y_x x) o y))
               by (apply mem_cmpSet; auto).
             apply (proj1 (Ef (sigma x))), YSet.inter_spec in H.
             apply Lifting.mem_decodeYS; exact (proj1 H).
          -- intros [w [Hw HS]]; apply mem_liftModel_inr in HS; subst w.
             assert (H : YSet.In (sigma x)
                           (YSet.inter (Lifting.decodeYS ws) (Y_x x))).
             { apply YSet.inter_spec; split; [| apply Hs].
               apply Lifting.mem_decodeYS; exact Hw. }
             apply (proj2 (Ef (sigma x))), mem_cmpSet in H; exact (proj2 H).
        * rewrite Lifting.sat_valuesFormula, SOyl.elements_in, YSet.inter_spec,
            Lifting.mem_decodeYS; cbn [FormulaCalculus.Satisfies]; split.
          -- intros [Hw _]; exists (inr (sigma x)); split; [exact Hw |].
             apply mem_liftModel_inr; reflexivity.
          -- intros [w [Hw HS]]; apply mem_liftModel_inr in HS; subst w.
             split; [exact Hw | apply Hs].
    - cbn [decodeFormulaC Satisfies FormulaCalculus.Satisfies].
      rewrite IHL, IHR; reflexivity.
    - cbn [decodeFormulaC Satisfies FormulaCalculus.Satisfies].
      rewrite IHL, IHR; reflexivity.
    - cbn [decodeFormulaC Satisfies FormulaCalculus.Satisfies].
      rewrite IH; reflexivity.
  Qed.

  Theorem normalFormC_resolutions : forall I y0 S sigma,
      IsResolution (normalFormC I y0) S sigma <-> IsResolution I S sigma.
  Proof.
    intros [R D Y_x r] y0 S sigma; unfold normalFormC;
      cbn [inst_real inst_deps inst_dom inst_root].
    split; intros [Hsub Hroot Hclo Huniq Hs]; constructor;
      cbn [inst_real inst_deps inst_dom inst_root] in *; try assumption.
    - intros p Hp psi Hd.
      apply (proj2 (Lifting.satisfies_iff_atoms Y_x R S sigma psi Hsub Hs)).
      intros chi Hchi.
      apply (sat_decodeFormulaC Y_x y0 S sigma (fst p) chi Hs).
      apply (Hclo p Hp), Lifting.SOdd.mem_unionMap.
      exists (p, psi); split; [exact Hd | cbn beta iota].
      apply Lifting.SOfd.mem_map; exists chi; auto.
    - intros p Hp phi Hphi; apply Lifting.SOdd.mem_unionMap in Hphi.
      destruct Hphi as [[q psi] [Hd Hphi]]; cbn beta iota in Hphi.
      apply Lifting.SOfd.mem_map in Hphi; destruct Hphi as [chi [Hchi E]].
      injection E as -> ->.
      apply (sat_decodeFormulaC Y_x y0 S sigma (fst q) chi Hs).
      exact (proj1 (Lifting.satisfies_iff_atoms Y_x R S sigma psi Hsub Hs)
               (Hclo q Hp psi Hd) chi Hchi).
  Qed.

  (* The atoms of a lifted formula, as the normal form meets them. *)
  Fixpoint GoodF (Y_x : X.t -> YSet.t) (chi : FC.Formula) : Prop :=
    match chi with
    | FC.FAtom (inl _) ws =>
        forall w, FC.VSet.In w ws -> exists v, w = inl v
    | FC.FAtom (inr x) ws => exists o y, ws = cmpVersionSet Y_x x o y
    | FC.FConj a b => GoodF Y_x a /\ GoodF Y_x b
    | FC.FDisj a b => GoodF Y_x a /\ GoodF Y_x b
    | FC.FNeg a => GoodF Y_x a
    end.

  Lemma cmpVersionSet_cmpSet : forall Y_x x o y,
      cmpVersionSet Y_x x o y = SOyl.map inr (cmpSet (Y_x x) o y).
  Proof.
    intros Y_x x o y; apply FC.VSet.ext; intro w.
    rewrite mem_cmpVersionSet, SOyl.mem_map; split.
    - intros [y' [Hy [Ho ->]]]; exists y'; split; [| reflexivity].
      apply mem_cmpSet; auto.
    - intros [y' [Hy ->]]; apply mem_cmpSet in Hy; destruct Hy.
      exists y'; auto.
  Qed.

  Lemma inter_cmp : forall Y_x x o y,
      YSet.inter (Lifting.decodeYS (cmpVersionSet Y_x x o y)) (Y_x x) =
      cmpSet (Y_x x) o y.
  Proof.
    intros Y_x x o y; apply YSet.ext; intro d.
    rewrite YSet.inter_spec, Lifting.mem_decodeYS, mem_cmpVersionSet,
      mem_cmpSet; split.
    - intros [[y' [_ [Ho E]]] Hd]; injection E as <-; auto.
    - intros [Hd Ho]; split; [exists d; auto | exact Hd].
  Qed.

  Lemma cmp_complement : forall Y_x x o y,
      FC.VSet.diff (SOyl.map inr (Y_x x)) (cmpVersionSet Y_x x o y) =
      cmpVersionSet Y_x x (negOp o) y.
  Proof.
    intros Y_x x o y; apply FC.VSet.ext; intro w.
    rewrite FC.VSet.diff_spec, SOyl.mem_map, !mem_cmpVersionSet; split.
    - intros [[y' [Hy' ->]] Hn]; exists y'; split; [exact Hy' |].
      split; [| reflexivity].
      rewrite opEvalY_negOp; destruct (opEvalY o y' y) eqn:E;
        [| reflexivity].
      exfalso; apply Hn; exists y'; auto.
    - intros [y' [Hy' [Ho ->]]]; split; [exists y'; auto |].
      intros [y'' [_ [Ho' E]]]; injection E as <-.
      rewrite opEvalY_negOp, Ho' in Ho; discriminate Ho.
  Qed.

  Lemma findCmp_some : forall D T y0 c,
      findCmp D T y0 = Some c -> cmpSet D (fst c) (snd c) = T.
  Proof.
    intros D T y0 c H; apply List.find_some in H; destruct H as [_ H].
    apply YSet.equal_spec in H; exact (YSet.ext _ _ H).
  Qed.

  Lemma findCmp_rep : forall D y0 o y,
      exists c, findCmp D (cmpSet D o y) y0 = Some c.
  Proof.
    intros D y0 o y; destruct (findCmp D (cmpSet D o y) y0) as [c |] eqn:Ef;
      [exists c; reflexivity |].
    exfalso; destruct (rep D y0 o y) as [c [Hc Ec]].
    assert (H := List.find_none _ _ Ef c Hc); cbn beta in H.
    rewrite Ec in H.
    assert (Ht : YSet.equal (cmpSet D o y) (cmpSet D o y) = true)
      by (apply YSet.equal_spec; intro; reflexivity).
    congruence.
  Qed.

  Lemma lift_decodeC : forall Y_x y0 m chi, GoodF Y_x chi ->
      liftFormula Y_x (decodeFormulaC Y_x y0 m chi) = chi.
  Proof.
    intros Y_x y0 m chi;
      induction chi as [n ws | a IHa b IHb | a IHa b IHb | a IHa]; intro Hg.
    - destruct n as [n | x]; cbn [decodeFormulaC GoodF] in *.
      + cbn [liftFormula]; f_equal; apply FC.VSet.ext; intro w.
        rewrite mem_liftVS; split.
        * intros [v [Hv ->]]; apply Lifting.mem_decodeVS in Hv; exact Hv.
        * intro Hw; destruct (Hg w Hw) as [v ->]; exists v; split;
            [apply Lifting.mem_decodeVS; exact Hw | reflexivity].
      + destruct Hg as [o [y ->]]; rewrite inter_cmp.
        destruct (findCmp_rep (Y_x x) y0 o y) as [[o' y'] Ef]; rewrite Ef.
        apply findCmp_some in Ef; cbn [fst snd liftFormula] in *.
        rewrite !cmpVersionSet_cmpSet, Ef; reflexivity.
    - cbn [decodeFormulaC liftFormula GoodF] in *; destruct Hg as [Ha Hb].
      rewrite (IHa Ha), (IHb Hb); reflexivity.
    - cbn [decodeFormulaC liftFormula GoodF] in *; destruct Hg as [Ha Hb].
      rewrite (IHa Ha), (IHb Hb); reflexivity.
    - cbn [decodeFormulaC liftFormula GoodF] in *; rewrite (IHa Hg).
      reflexivity.
  Qed.

  Lemma Good_lift : forall Y_x psi, GoodF Y_x (liftFormula Y_x psi).
  Proof.
    intros Y_x psi;
      induction psi as [n vs | a IHa b IHb | a IHa b IHb | a IHa | x o y];
      cbn [liftFormula GoodF].
    - intros w Hw; apply mem_liftVS in Hw; destruct Hw as [v [_ ->]].
      exists v; reflexivity.
    - split; assumption.
    - split; assumption.
    - exact IHa.
    - exists o, y; reflexivity.
  Qed.

  Lemma Good_unspine : forall Y_x R c, GoodF Y_x c -> GoodF Y_x R ->
      GoodF Y_x (Lifting.FCLifting.unspine c
                   (FormulaCalculus.Reduction.negSpine R)).
  Proof.
    intros Y_x R;
      induction R as [n ws | R1 _ R2 IH | R1 _ R2 _ | R' _]; intros c Hc HR.
    - cbn [FormulaCalculus.Reduction.negSpine Lifting.FCLifting.unspine].
      split; [exact Hc | exact HR].
    - cbn [FormulaCalculus.Reduction.negSpine Lifting.FCLifting.unspine].
      destruct HR as [H1 H2]; split; [exact Hc |].
      exact (IH (FC.FNeg R1) H1 H2).
    - cbn [FormulaCalculus.Reduction.negSpine Lifting.FCLifting.unspine].
      split; [exact Hc | exact HR].
    - cbn [FormulaCalculus.Reduction.negSpine Lifting.FCLifting.unspine].
      split; [exact Hc | exact HR].
  Qed.

  Lemma Good_atoms : forall Y_x Vq0 psi, GoodF Y_x psi ->
      (forall chi, FC.PackageFormulaSet.In chi
         (Lifting.FCLifting.atoms (liftOracle Y_x Vq0) psi) ->
       GoodF Y_x chi) /\
      (forall chi, FC.PackageFormulaSet.In chi
         (Lifting.FCLifting.atomsNeg (liftOracle Y_x Vq0) psi) ->
       GoodF Y_x chi).
  Proof.
    intros Y_x Vq0 psi;
      induction psi as [n ws | a IHa b IHb | a IHa b IHb | a IHa]; intro Hg;
      cbn [Lifting.FCLifting.atoms Lifting.FCLifting.atomsNeg]; split;
      intros chi Hchi;
      rewrite ?FC.PackageFormulaSet.union_spec,
        ?FC.PackageFormulaSet.singleton_spec in Hchi.
    - hnf in Hchi; subst chi; exact Hg.
    - hnf in Hchi; subst chi; destruct n as [n | x];
        cbv [Absent.hasAbsent]; cbn [GoodF liftOracle] in *.
      + intros w Hw; apply FC.VSet.inter_spec in Hw; exact (Hg w (proj2 Hw)).
      + destruct Hg as [o [y ->]]; exists (negOp o), y.
        apply cmp_complement.
    - destruct Hg as [Ha Hb]; destruct Hchi as [H | H];
        [exact (proj1 (IHa Ha) chi H) | exact (proj1 (IHb Hb) chi H)].
    - hnf in Hchi; subst chi; destruct Hg as [Ha Hb].
      exact (Good_unspine Y_x b (FC.FNeg a) Ha Hb).
    - hnf in Hchi; subst chi; exact Hg.
    - destruct Hg as [Ha Hb]; destruct Hchi as [H | H];
        [exact (proj2 (IHa Ha) chi H) | exact (proj2 (IHb Hb) chi H)].
    - exact (proj2 (IHa Hg) chi Hchi).
    - exact (proj1 (IHa Hg) chi Hchi).
  Qed.

  Theorem normalFormC_idempotent : forall I y0,
      normalFormC (normalFormC I y0) y0 = normalFormC I y0.
  Proof.
    intros [R D Y_x r] y0; unfold normalFormC;
      cbn [inst_real inst_deps inst_dom inst_root]; f_equal.
    set (D' := Lifting.SOdd.unionMap _ D).
    assert (Hfix : forall p phi, DependencyRel.In (p, phi) D' ->
              exists b,
                Lifting.FCLifting.atoms (liftOracle Y_x (Source.versions R))
                  (liftFormula Y_x phi) =
                FC.PackageFormulaSet.singleton b /\
                decodeFormulaC Y_x y0 (fst p) b = phi).
    { intros p phi H; subst D'; apply Lifting.SOdd.mem_unionMap in H.
      destruct H as [[p1 psi] [_ H]]; cbn beta iota in H.
      apply Lifting.SOfd.mem_map in H; destruct H as [chi [Hchi E]].
      injection E as -> ->.
      assert (Hg := proj1 (Good_atoms Y_x (Source.versions R) _
                             (Good_lift Y_x psi)) chi Hchi).
      exists chi; split; [| reflexivity].
      rewrite lift_decodeC by exact Hg.
      exact (proj1 (Lifting.FCLifting.atoms_atoms _ _) chi Hchi). }
    apply DependencyRel.ext; intros [p phi].
    rewrite Lifting.SOdd.mem_unionMap; split.
    - intros [[p0 phi0] [H Hin]]; cbn beta iota in Hin.
      destruct (Hfix p0 phi0 H) as [b [Hb Eb]]; rewrite Hb in Hin.
      apply Lifting.SOfd.mem_map in Hin; destruct Hin as [b' [Hb' E]].
      apply FC.PackageFormulaSet.singleton_spec in Hb'.
      hnf in Hb'; subst b'.
      injection E as -> ->; rewrite Eb; exact H.
    - intro H; exists (p, phi); split; [exact H | cbn beta iota].
      destruct (Hfix p phi H) as [b [Hb Eb]]; rewrite Hb.
      apply Lifting.SOfd.mem_map; exists b; split;
        [apply FC.PackageFormulaSet.singleton_spec; reflexivity |].
      rewrite Eb; reflexivity.
  Qed.

  Lemma liftDeps_normalFormC : forall I y0,
      liftDeps (inst_dom I) (inst_deps (normalFormC I y0)) =
      FC.inst_deps (Lifting.FCLifting.normalForm
        (FC.MkInst (liftReal (inst_dom I) (inst_real I))
           (liftDeps (inst_dom I) (inst_deps I)) (liftPkg (inst_root I)))).
  Proof.
    intros [R D Y_x r] y0; unfold normalFormC, Lifting.FCLifting.normalForm;
      cbn [inst_real inst_deps inst_dom inst_root FC.inst_real FC.inst_deps].
    assert (Ea := fun psi => proj1 (Lifting.FCLifting.atoms_ext _ _ psi
                                      (versions_liftReal Y_x R))).
    assert (Hg := fun psi => proj1 (Good_atoms Y_x (Source.versions R) _
                                      (Good_lift Y_x psi))).
    apply FC.DependencyRel.ext; intros [q chi].
    rewrite mem_liftDeps, Lifting.FCLifting.SOda.mem_unionMap; split.
    - intros [p [psi' [Hd E]]]; injection E as -> ->.
      apply Lifting.SOdd.mem_unionMap in Hd.
      destruct Hd as [[p1 psi] [Hd Hin]]; cbn beta iota in Hin.
      apply Lifting.SOfd.mem_map in Hin; destruct Hin as [a [Ha E]].
      injection E as -> ->.
      exists (liftPkg p1, liftFormula Y_x psi); split;
        [apply mem_liftDeps; exists p1, psi; auto |].
      cbn beta iota; unfold FC.depEdges; apply FC.SOfd.mem_map.
      exists a; split; [rewrite Ea; exact Ha |].
      rewrite lift_decodeC by exact (Hg psi a Ha); reflexivity.
    - intros [[q0 psi0] [Hd Hin]]; apply mem_liftDeps in Hd.
      destruct Hd as [p1 [psi [Hd E]]]; injection E as -> ->.
      cbn beta iota in Hin; unfold FC.depEdges in Hin.
      apply FC.SOfd.mem_map in Hin; destruct Hin as [a [Ha E]].
      injection E as -> ->; rewrite Ea in Ha.
      exists p1, (decodeFormulaC Y_x y0 (fst p1) a); split.
      + apply Lifting.SOdd.mem_unionMap; exists (p1, psi);
          split; [exact Hd | cbn beta iota].
        apply Lifting.SOfd.mem_map; exists a; auto.
      + rewrite lift_decodeC by exact (Hg psi a Ha); reflexivity.
  Qed.

  Theorem reduce_normalFormC : forall I y0,
      reduce (normalFormC I y0) = reduce I.
  Proof.
    intros I y0.
    assert (E := liftDeps_normalFormC I y0).
    unfold reduce, reduceReal, reduceDeps.
    change (inst_real (normalFormC I y0)) with (inst_real I).
    change (inst_dom (normalFormC I y0)) with (inst_dom I).
    change (inst_root (normalFormC I y0)) with (inst_root I).
    rewrite E.
    change (FC.MkInst (liftReal (inst_dom I) (inst_real I))
              (FC.inst_deps (Lifting.FCLifting.normalForm
                 (FC.MkInst (liftReal (inst_dom I) (inst_real I))
                    (liftDeps (inst_dom I) (inst_deps I))
                    (liftPkg (inst_root I)))))
              (liftPkg (inst_root I)))
      with (Lifting.FCLifting.normalForm
              (FC.MkInst (liftReal (inst_dom I) (inst_real I))
                 (liftDeps (inst_dom I) (inst_deps I))
                 (liftPkg (inst_root I)))).
    rewrite FCN.reduceReal_normalForm, FCN.reduceDeps_normalForm.
    reflexivity.
  Qed.
  Definition normalFormR (I : AsReduction.Inst) : AsReduction.Inst :=
    (normalFormC (fst I) (snd I), snd I).

  Definition liftR (x : AsLift.LiftInput) (I' : Reduced.Inst) :
      AsReduction.Inst :=
    let '(Y_x, y0, r) := x in (liftC Y_x y0 r I', y0).

  (* The variant is a lift in the sense of Signatures.IsLift. *)
  Module AsLiftC
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Definition LiftInput := AsLift.LiftInput.
    Definition liftInput := AsLift.liftInput.
    Definition RoundTripHyp (_ : AsReduction.Inst) := True.
    Definition ResolutionsHyp (_ : AsReduction.Inst)
        (_ : AsReduction.Resolution) := True.
    Definition lift := liftR.
    Definition normalForm := normalFormR.
    Definition lift_round_trip I (_ : RoundTripHyp I) :
        lift (liftInput I) (AsReduction.reduce I) = normalForm I :=
      f_equal (fun J => (J, snd I)) (liftC_round_trip (fst I) (snd I)).
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      normalFormC_resolutions (fst I) (snd I) (fst S) (snd S).
    Definition lift_idempotent I :
        normalForm (normalForm I) = normalForm I :=
      f_equal (fun J => (J, snd I)) (normalFormC_idempotent (fst I) (snd I)).
  End AsLiftC.

  Theorem reduce_normalFormR : forall I,
      AsReduction.reduce (normalFormR I) = AsReduction.reduce I.
  Proof. intro I; exact (reduce_normalFormC (fst I) (snd I)). Qed.

  (* The carrying statements.  W is Variable Formula over the core's own
     names and versions, so a core package is a W package as it is. *)
  Module W := VariableFormula FC.Reduction.NameOT FC.Reduction.VersionOT X Y.

  Definition toCore (p : W.Package.t) : Reduced.Package.t := p.
  Definition fromCore (q : Reduced.Package.t) : W.Package.t := q.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
  Proof. reflexivity. Qed.
  Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
  Proof. reflexivity. Qed.

  (* W's sets of values are a type of their own. *)
  Module SOyw := SetOps Y Y YSet W.YSet.
  Module SOwy := SetOps Y Y W.YSet YSet.
  Definition toWY (s : YSet.t) : W.YSet.t := SOyw.map (fun y => y) s.
  Definition fromWY (s : W.YSet.t) : YSet.t := SOwy.map (fun y => y) s.
  Definition domV (J : W.Inst) (x : X.t) : YSet.t :=
    fromWY (W.inst_dom J x).

  Lemma mem_toWY : forall s y, W.YSet.In y (toWY s) <-> YSet.In y s.
  Proof.
    intros s y; unfold toWY; rewrite SOyw.mem_map; split;
      [intros [y' [H ->]]; exact H | intro H; exists y; auto].
  Qed.

  Lemma fromWY_toWY : forall s, fromWY (toWY s) = s.
  Proof.
    intro s; apply YSet.ext; intro y; unfold fromWY.
    rewrite SOwy.mem_map; split;
      [intros [y' [H ->]]; apply mem_toWY in H; exact H
      | intro H; exists y; split; [apply mem_toWY; exact H | reflexivity]].
  Qed.

  Module SOvw := SetOps V FC.Reduction.VersionOT VSet W.VSet.
  Definition embVS (vs : VSet.t) : W.VSet.t :=
    SOvw.map (fun v => Version.Orig (inl v)) vs.

  Fixpoint embF (psi : Formula) : W.Formula :=
    match psi with
    | FAtom n vs => W.FAtom (Name.Orig (inl n)) (embVS vs)
    | FConj a b => W.FConj (embF a) (embF b)
    | FDisj a b => W.FDisj (embF a) (embF b)
    | FNeg a => W.FNeg (embF a)
    | FVarCmp x o y => W.FVarCmp x o y
    end.

  Module SOpw := SetOps Package W.Package PackageSet W.PackageSet.
  Module SOdw := SetOps DependencyElt W.DependencyElt DependencyRel
    W.DependencyRel.

  (* An instance of Variable Formula, read in the core's names. *)
  Definition embedInst (I : Inst) : W.Inst :=
    W.MkInst (SOpw.map embedPkg (inst_real I))
      (SOdw.map (fun e => (embedPkg (fst e), embF (snd e))) (inst_deps I))
      (fun x => toWY (inst_dom I x)) (embedPkg (inst_root I)).

  Definition embedW (I : AsReduction.Inst) : W.AsReduction.Inst :=
    (embedInst (fst I), snd I).

  Definition embedRes (S : AsReduction.Resolution) :
      W.AsReduction.Resolution :=
    (SOpw.map embedPkg (fst S), snd S).

  (* Everything but an original package is synthetic. *)
  Definition synth (q : Reduced.Package.t) : bool :=
    match q with
    | (Name.Orig (inl _), Version.Orig (inl _)) => false
    | _ => true
    end.

  Definition nameEqb (a b : Name.t) : bool :=
    match Name.compare a b with Eq => true | _ => false end.

  (* A core name J carries rather than recognises: J has a synthetic
     package of that name. *)
  Definition carried (J : W.Inst) (n : Name.t) : bool :=
    W.PackageSet.exists_ (fun q => nameEqb (fst q) n && synth q)
      (W.inst_real J).

  Definition recogPkg (J : W.Inst) (q : W.Package.t) : option Package.t :=
    if carried J (fst q) then None else tryInvPkg q.

  Module SOwp := SetOps W.Package Package W.PackageSet PackageSet.
  Definition recogSet (J : W.Inst) (S : W.PackageSet.t) : PackageSet.t :=
    SOwp.filterMap (recogPkg J) S.

  Definition origV (w : Version.t) : bool :=
    match w with Version.Orig (inl _) => true | _ => false end.

  Module SOwv := SetOps FC.Reduction.VersionOT V W.VSet VSet.
  Definition unembVS (ws : W.VSet.t) : VSet.t :=
    SOwv.filterMap (fun w =>
        match w with Version.Orig (inl v) => Some v | _ => None end) ws.

  Fixpoint unembF (J : W.Inst) (psi : W.Formula) : option Formula :=
    match psi with
    | W.FAtom (Name.Orig (inl n)) ws =>
        if negb (carried J (Name.Orig (inl n))) && W.VSet.for_all origV ws
        then Some (FAtom n (unembVS ws)) else None
    | W.FAtom _ _ => None
    | W.FVarCmp x o y =>
        if carried J (Name.Orig (inr x)) then None else Some (FVarCmp x o y)
    | W.FConj a b =>
        match unembF J a, unembF J b with
        | Some a', Some b' => Some (FConj a' b')
        | _, _ => None
        end
    | W.FDisj a b =>
        match unembF J a, unembF J b with
        | Some a', Some b' => Some (FDisj a' b')
        | _, _ => None
        end
    | W.FNeg a => option_map FNeg (unembF J a)
    end.

  Definition recogDep (J : W.Inst) (e : W.DependencyElt.t) :
      option DependencyElt.t :=
    match recogPkg J (fst e), unembF J (snd e) with
    | Some p, Some psi => Some (p, psi)
    | _, _ => None
    end.

  Module SOwd := SetOps W.DependencyElt DependencyElt W.DependencyRel
    DependencyRel.
  Definition recogDeps (J : W.Inst) : DependencyRel.t :=
    SOwd.filterMap (recogDep J) (W.inst_deps J).

  Definition assignPkgsR (J : W.Inst) (sigma : X.t -> Y.t) :
      FC.PackageSet.t :=
    List.fold_right (fun x acc =>
        if carried J (Name.Orig (inr x)) then acc
        else FC.PackageSet.add (inr x, inr (sigma x)) acc)
      FC.PackageSet.empty X.enum.

  Definition liftModelR (J : W.Inst) (S0 : PackageSet.t)
      (sigma : X.t -> Y.t) : FC.PackageSet.t :=
    FC.PackageSet.union (SOpl.map liftPkg S0) (assignPkgsR J sigma).

  (* The reduction's encode, coreResolution, over a real set and
     dependencies; it does not read the root. *)
  Definition encR (Y_x : X.t -> YSet.t) (R0 : PackageSet.t)
      (D0 : DependencyRel.t) (M : FC.PackageSet.t) : Reduced.PackageSet.t :=
    Reduced.PackageSet.union (FC.Reduction.SOpt.map FC.Reduction.embedPkg M)
      (Reduced.PackageSet.union
         (FC.Reduction.SOet.unionMap (fun '(p, psi) =>
              if FC.PackageSet.mem p M then FC.Reduction.witnessSet M psi
              else Reduced.PackageSet.empty) (liftDeps Y_x D0))
         (FC.Reduction.absentPkgs (FC.Source.absentIn M
            (FC.Reduction.instNames (liftReal Y_x R0) (liftDeps Y_x D0))))).

  Lemma encR_coreResolution : forall I S sigma,
      coreResolution I S sigma =
      encR (inst_dom I) (inst_real I) (inst_deps I) (liftModel S sigma).
  Proof. reflexivity. Qed.

  Module SOwc := SetOps W.Package Reduced.Package W.PackageSet
    Reduced.PackageSet.
  Module SOcw := SetOps Reduced.Package W.Package Reduced.PackageSet
    W.PackageSet.

  (* The reduction's encode on what J recognises, the identity on what it
     carries. *)
  Definition encodeW (J : W.AsReduction.Inst) (S : W.AsReduction.Resolution) :
      Reduced.PackageSet.t :=
    Reduced.PackageSet.union (SOwc.map toCore (fst S))
      (encR (domV (fst J)) (recogSet (fst J) (W.inst_real (fst J)))
         (recogDeps (fst J))
         (liftModelR (fst J) (recogSet (fst J) (fst S)) (snd S))).

  Definition dropped (J : W.Inst) (q : Reduced.Package.t) : bool :=
    synth q && negb (carried J (fst q)).

  (* The reduction's decode drops every synthetic package of a recognised
     name, and reads the assignment off those; every other core package
     maps to itself. *)
  Definition decodeW (J : W.AsReduction.Inst) (S' : Reduced.PackageSet.t) :
      W.AsReduction.Resolution :=
    (SOcw.filterMap (fun q =>
         if dropped (fst J) q then None else Some (fromCore q)) S',
     assignment (snd J) (domV (fst J))
       (Reduced.PackageSet.filter (dropped (fst J)) S')).

  Definition Sound (J : W.AsReduction.Inst) (I' : Reduced.Inst) : Prop :=
    forall S, W.AsReduction.IsResolution J S ->
      Reduced.IsResolution I' (encodeW J S).
  Definition Complete (J : W.AsReduction.Inst) (I' : Reduced.Inst) : Prop :=
    forall S', Reduced.IsResolution I' S' ->
      W.AsReduction.IsResolution J (decodeW J S').

  (* What the reduction erases: the domains and the default value.  The
     root is read off the core's root. *)
  Definition CarryInput := ((X.t -> YSet.t) * Y.t)%type.
  Definition carryInput (I : AsReduction.Inst) : CarryInput :=
    (inst_dom (fst I), snd I).

  Definition Liftable (I' : Reduced.Inst) : Prop :=
    exists J, Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : CarryInput -> Reduced.Inst -> W.AsReduction.Inst.
    Parameter lift_round_trip : forall I, AsLiftC.RoundTripHyp I ->
        lift (carryInput I) (AsReduction.reduce I) =
        embedW (normalFormR I).

    Parameter StructuralHyp : CarryInput -> Reduced.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        AsReduction.SoundnessHyp I -> AsReduction.CompletenessHyp I ->
        AsLiftC.RoundTripHyp I ->
        StructuralHyp (carryInput I) (AsReduction.reduce I).

    Parameter lift_correct : forall c I', Liftable I' ->
        StructuralHyp c I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsCarryingLift.

  (* The codec on the reduction's output. *)
  Lemma synth_embedPkg : forall p, synth (embedPkg p) = false.
  Proof. intros [n v]; reflexivity. Qed.

  Lemma carried_embed : forall I n, carried (embedInst I) n = false.
  Proof.
    intros I n; unfold carried; cbn [W.inst_real embedInst].
    destruct (W.PackageSet.exists_ _ _) eqn:E; [| reflexivity].
    apply W.PackageSet.exists_spec' in E; destruct E as [q [Hq Hf]].
    apply SOpw.mem_map in Hq; destruct Hq as [p [_ ->]].
    rewrite synth_embedPkg, Bool.andb_false_r in Hf; discriminate Hf.
  Qed.

  Lemma recogSet_embed : forall I S,
      recogSet (embedInst I) (SOpw.map embedPkg S) = S.
  Proof.
    intros I S; apply PackageSet.ext; intro p.
    unfold recogSet; rewrite SOwp.mem_filterMap; split.
    - intros [q [Hq Hf]]; apply SOpw.mem_map in Hq.
      destruct Hq as [p' [Hp' ->]]; unfold recogPkg in Hf.
      rewrite carried_embed, tryInvPkg_embed in Hf.
      injection Hf as <-; exact Hp'.
    - intro Hp; exists (embedPkg p); split;
        [apply SOpw.mem_map; exists p; auto |].
      unfold recogPkg; rewrite carried_embed; apply tryInvPkg_embed.
  Qed.

  Lemma unembVS_embVS : forall vs, unembVS (embVS vs) = vs.
  Proof.
    intro vs; apply VSet.ext; intro v; unfold unembVS, embVS.
    rewrite SOwv.mem_filterMap; split.
    - intros [w [Hw E]]; apply SOvw.mem_map in Hw; destruct Hw as [v' [Hv ->]].
      injection E as <-; exact Hv.
    - intro Hv; exists (Version.Orig (inl v)); split; [| reflexivity].
      apply SOvw.mem_map; exists v; auto.
  Qed.

  Lemma origV_embVS : forall vs, W.VSet.for_all origV (embVS vs) = true.
  Proof.
    intro vs; apply W.VSet.for_all_spec'; intros w Hw.
    apply SOvw.mem_map in Hw; destruct Hw as [v [_ ->]]; reflexivity.
  Qed.

  Lemma unembF_embF : forall I psi,
      unembF (embedInst I) (embF psi) = Some psi.
  Proof.
    intros I psi;
      induction psi as [n vs | a IHa b IHb | a IHa b IHb | a IHa | x o y];
      cbn [embF unembF].
    - rewrite carried_embed, origV_embVS, unembVS_embVS; reflexivity.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa; reflexivity.
    - rewrite carried_embed; reflexivity.
  Qed.

  Lemma recogDeps_embed : forall I, recogDeps (embedInst I) = inst_deps I.
  Proof.
    intro I; apply DependencyRel.ext; intros [p psi].
    unfold recogDeps; cbn [W.inst_deps embedInst].
    rewrite SOwd.mem_filterMap; split.
    - intros [e [He Hf]]; apply SOdw.mem_map in He.
      destruct He as [[p' psi'] [He ->]]; unfold recogDep in Hf.
      cbn [fst snd] in Hf; unfold recogPkg in Hf.
      rewrite carried_embed, tryInvPkg_embed, unembF_embF in Hf.
      injection Hf as <- <-; exact He.
    - intro H; exists (embedPkg p, embF psi); split.
      + apply SOdw.mem_map; exists (p, psi); auto.
      + unfold recogDep, recogPkg; cbn [fst snd].
        rewrite carried_embed, tryInvPkg_embed, unembF_embF; reflexivity.
  Qed.

  Lemma assignPkgsR_embed : forall I sigma,
      assignPkgsR (embedInst I) sigma = assignPkgs sigma.
  Proof.
    intros I sigma; unfold assignPkgsR, assignPkgs.
    induction X.enum as [| x l IH]; cbn [List.fold_right]; [reflexivity |].
    rewrite carried_embed, IH; reflexivity.
  Qed.

  Lemma liftFormula_ext : forall Y_x Y_x' psi,
      (forall x, Y_x x = Y_x' x) -> liftFormula Y_x psi = liftFormula Y_x' psi.
  Proof.
    intros Y_x Y_x' psi E;
      induction psi as [n vs | a IHa b IHb | a IHa b IHb | a IHa | x o y];
      cbn [liftFormula]; try rewrite IHa; try rewrite IHb; try reflexivity.
    unfold cmpVersionSet; rewrite E; reflexivity.
  Qed.

  Lemma encR_ext : forall Y_x Y_x' R D M,
      (forall x, Y_x x = Y_x' x) -> encR Y_x R D M = encR Y_x' R D M.
  Proof.
    intros Y_x Y_x' R D M E.
    assert (Hr : liftReal Y_x R = liftReal Y_x' R).
    { apply FC.PackageSet.ext; intro q; rewrite !mem_liftReal.
      setoid_rewrite E; reflexivity. }
    assert (Hd : liftDeps Y_x D = liftDeps Y_x' D).
    { apply FC.DependencyRel.ext; intro e; rewrite !mem_liftDeps.
      split; intros [p [psi [H ->]]]; exists p, psi; split; auto;
        rewrite (liftFormula_ext _ _ psi E); reflexivity. }
    unfold encR; rewrite Hr, Hd; reflexivity.
  Qed.

  Lemma domV_embed : forall I x, domV (embedInst I) x = inst_dom I x.
  Proof. intros I x; apply fromWY_toWY. Qed.

  Theorem encodeW_embedW : forall I S,
      encodeW (embedW I) (embedRes S) = AsReduction.encode I S.
  Proof.
    intros [I y0] [S sigma]; unfold encodeW, embedW, embedRes,
      AsReduction.encode; cbn [fst snd].
    unfold liftModelR; rewrite !recogSet_embed, recogDeps_embed,
      assignPkgsR_embed.
    change (FC.PackageSet.union (SOpl.map liftPkg S) (assignPkgs sigma))
      with (liftModel S sigma).
    cbn [W.inst_real embedInst]; rewrite recogSet_embed.
    rewrite (encR_ext _ (inst_dom I) _ _ _ (domV_embed I)).
    rewrite <- encR_coreResolution.
    apply Reduced.PackageSet.ext; intro q.
    rewrite Reduced.PackageSet.union_spec, SOwc.mem_map; split;
      [| intro H; right; exact H].
    intros [[p [Hp ->]] | H]; [| exact H].
    apply SOpw.mem_map in Hp; destruct Hp as [p0 [Hp0 ->]].
    unfold toCore, coreResolution.
    apply FC.Reduction.mem_coreResolution; left.
    exists (liftPkg p0); split; [| destruct p0; reflexivity].
    unfold liftModel; apply FC.PackageSet.union_spec; left.
    apply SOpl.mem_map; exists p0; auto.
  Qed.

  Theorem decodeW_embedW : forall I S',
      fst (decodeW (embedW I) S') = fst (embedRes (AsReduction.decode I S'))
      /\ forall x, snd (decodeW (embedW I) S') x =
                   snd (embedRes (AsReduction.decode I S')) x.
  Proof.
    intros [I y0] S'; unfold decodeW, embedW, embedRes, AsReduction.decode;
      cbn [fst snd]; split.
    - apply W.PackageSet.ext; intro q.
      rewrite SOcw.mem_filterMap, SOpw.mem_map; split.
      + intros [q' [Hq E]]; unfold dropped in E.
        rewrite carried_embed, Bool.andb_true_r in E.
        destruct (synth q') eqn:Es; [discriminate E |].
        injection E as <-.
        destruct q' as [[[n | x] | chis] [[v | y] | i |]];
          try discriminate Es.
        exists (n, v); split; [| reflexivity].
        apply mem_variableFormulaResolution; exact Hq.
      + intros [p [Hp ->]]; apply mem_variableFormulaResolution in Hp.
        exists (embedPkg p); split; [exact Hp |].
        unfold dropped; rewrite synth_embedPkg; reflexivity.
    - intro x; unfold assignment; rewrite domV_embed.
      replace (assignCand (Reduced.PackageSet.filter
                 (dropped (embedInst I)) S') x)
        with (assignCand S' x); [reflexivity |].
      apply YSet.ext; intro y; rewrite !mem_assignCand.
      rewrite Reduced.PackageSet.filter_spec'; unfold dropped.
      rewrite carried_embed; cbn; tauto.
  Qed.

  Lemma embed_sat : forall S sigma psi,
      W.Satisfies (SOpw.map embedPkg S) sigma (embF psi) <->
      Satisfies S sigma psi.
  Proof.
    intros S sigma psi;
      induction psi as [n vs | a IHa b IHb | a IHa b IHb | a IHa | x o y];
      cbn [embF W.Satisfies Satisfies].
    - split.
      + intros [w [Hw Hm]]; apply SOvw.mem_map in Hw.
        destruct Hw as [v [Hv ->]]; apply SOpw.mem_map in Hm.
        destruct Hm as [[n' v'] [Hp E]]; injection E as <- <-.
        exists v; auto.
      + intros [v [Hv Hm]]; exists (Version.Orig (inl v)); split;
          [apply SOvw.mem_map; exists v; auto |].
        apply SOpw.mem_map; exists (n, v); auto.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa; reflexivity.
    - reflexivity.
  Qed.

  Lemma embedPkg_inj : forall p q : Package.t,
      embedPkg p = embedPkg q -> p = q.
  Proof. intros [n v] [m w] E; injection E as -> ->; reflexivity. Qed.

  Lemma embed_resolution : forall I S sigma,
      W.IsResolution (embedInst I) (SOpw.map embedPkg S) sigma <->
      IsResolution I S sigma.
  Proof.
    intros [R D Y_x r] S sigma; unfold embedInst;
      cbn [inst_real inst_deps inst_dom inst_root].
    assert (HS : forall p, W.PackageSet.In (embedPkg p) (SOpw.map embedPkg S)
                   <-> PackageSet.In p S).
    { intro p; rewrite SOpw.mem_map; split;
        [intros [p' [Hp E]]; apply embedPkg_inj in E; subst; exact Hp
        | intro Hp; exists p; auto]. }
    assert (HR : forall p, W.PackageSet.In (embedPkg p) (SOpw.map embedPkg R)
                   <-> PackageSet.In p R).
    { intro p; rewrite SOpw.mem_map; split;
        [intros [p' [Hp E]]; apply embedPkg_inj in E; subst; exact Hp
        | intro Hp; exists p; auto]. }
    split; intros [Hsub Hroot Hclo Huniq Hs]; constructor;
      cbn [W.inst_real W.inst_deps W.inst_dom W.inst_root
           inst_real inst_deps inst_dom inst_root] in *.
    - intros p Hp; apply HR, Hsub, HS; exact Hp.
    - apply HS; exact Hroot.
    - intros p Hp psi Hd; apply embed_sat.
      apply (Hclo (embedPkg p)); [apply HS; exact Hp |].
      apply SOdw.mem_map; exists (p, psi); auto.
    - intros n v v' Hv Hv'.
      assert (E := Huniq (Name.Orig (inl n)) (Version.Orig (inl v))
                     (Version.Orig (inl v'))
                     (proj2 (HS (n, v)) Hv) (proj2 (HS (n, v')) Hv')).
      injection E as E; exact E.
    - intro x; apply mem_toWY, Hs.
    - intros q Hq; apply SOpw.mem_map in Hq; destruct Hq as [p [Hp ->]].
      apply HR, Hsub; exact Hp.
    - apply HS; exact Hroot.
    - intros q Hq psi Hd; apply SOpw.mem_map in Hq.
      destruct Hq as [p [Hp ->]]; apply SOdw.mem_map in Hd.
      destruct Hd as [[p' psi'] [Hd E]]; cbn [fst snd] in E.
      assert (E1 : embedPkg p = embedPkg p') by congruence.
      assert (E2 : psi = embF psi') by congruence.
      apply embedPkg_inj in E1; subst p' psi.
      apply embed_sat, (Hclo p Hp psi' Hd).
    - intros n v v' Hv Hv'; apply SOpw.mem_map in Hv, Hv'.
      destruct Hv as [[n1 v1] [H1 E1]]; destruct Hv' as [[n2 v2] [H2 E2]].
      injection E1 as -> ->; injection E2 as E2 ->; subst n2.
      rewrite (Huniq _ _ _ H1 H2); reflexivity.
    - intro x; apply mem_toWY, Hs.
  Qed.

  Lemma embed_res_shape : forall I S sigma,
      W.IsResolution (embedInst I) S sigma ->
      S = SOpw.map embedPkg (recogSet (embedInst I) S).
  Proof.
    intros I S sigma [Hsub _ _ _ _]; apply W.PackageSet.ext; intro q.
    rewrite SOpw.mem_map; split.
    - intro Hq; assert (H := Hsub q Hq); cbn [W.inst_real embedInst] in H.
      apply SOpw.mem_map in H; destruct H as [p [_ ->]].
      exists p; split; [| reflexivity].
      unfold recogSet; apply SOwp.mem_filterMap; exists (embedPkg p).
      split; [exact Hq |].
      unfold recogPkg; rewrite carried_embed; apply tryInvPkg_embed.
    - intros [p [Hp ->]]; unfold recogSet in Hp.
      apply SOwp.mem_filterMap in Hp; destruct Hp as [q [Hq Hf]].
      unfold recogPkg in Hf; rewrite carried_embed in Hf.
      apply tryInvPkg_some in Hf; subst q; exact Hq.
  Qed.

  Lemma sat_sigma_ext : forall S sigma sigma' psi,
      (forall x, sigma x = sigma' x) ->
      Satisfies S sigma psi -> Satisfies S sigma' psi.
  Proof.
    intros S sigma sigma' psi E; revert psi.
    assert (H : forall psi, Satisfies S sigma psi <-> Satisfies S sigma' psi).
    { intro psi;
        induction psi as [n vs | a IHa b IHb | a IHa b IHb | a IHa | x o y];
        cbn [Satisfies]; try rewrite IHa; try rewrite IHb; try reflexivity.
      rewrite E; reflexivity. }
    intro psi; apply H.
  Qed.

  Corollary decodeW_normalForm : forall I S',
      fst (decodeW (embedW (normalFormR I)) S') =
      fst (embedRes (AsReduction.decode I S'))
      /\ forall x, snd (decodeW (embedW (normalFormR I)) S') x =
                   snd (embedRes (AsReduction.decode I S')) x.
  Proof. intros I S'; exact (decodeW_embedW (normalFormR I) S'). Qed.

  (* The codec on reduction outputs: the normal form, read in W, is sound
     and complete for the reduction of the instance. *)
  Theorem embedW_normalForm_correct : forall I,
      AsReduction.SoundnessHyp I ->
      Sound (embedW (normalFormR I)) (AsReduction.reduce I) /\
      Complete (embedW (normalFormR I)) (AsReduction.reduce I).
  Proof.
    intros [I y0] Hne; split.
    - intros [SW sigma] H; unfold W.AsReduction.IsResolution in H.
      cbn [fst snd embedW normalFormR] in H.
      rewrite (embed_res_shape _ _ _ H) in H |- *.
      change (SOpw.map embedPkg _, sigma) with
        (embedRes (recogSet (embedInst (normalFormC I y0)) SW, sigma)).
      change (embedInst (normalFormC I y0), y0) with
        (embedW (normalFormR (I, y0))).
      rewrite encodeW_embedW; unfold AsReduction.encode; cbn [fst snd].
      apply embed_resolution in H.
      unfold AsReduction.reduce; cbn [fst].
      rewrite <- (reduce_normalFormC I y0).
      exact (variable_formula_completeness _ _ _ H).
    - intros S' H; unfold W.AsReduction.IsResolution.
      destruct (decodeW_embedW (normalFormR (I, y0)) S') as [E1 E2].
      destruct (decodeW (embedW (normalFormR (I, y0))) S') as [SW sigma].
      cbn [fst snd] in E1, E2 |- *; subst SW.
      cbn [fst embedW normalFormR].
      apply embed_resolution.
      unfold AsReduction.decode in E2; cbn [fst snd] in E2.
      unfold AsReduction.reduce in H; cbn [fst] in H.
      rewrite <- (reduce_normalFormC I y0) in H.
      assert (Hs := variable_formula_soundness y0 (normalFormC I y0)
                      Hne S' H).
      destruct Hs as [Hsub Hroot Hclo Huniq Hs]; constructor; auto.
      + intros p Hp psi Hd; apply (sat_sigma_ext _ _ _ psi
          (fun x => eq_sym (E2 x))), (Hclo p Hp psi Hd).
      + intro x; rewrite E2; apply Hs.
  Qed.
  (* The lift.  It recognises a core instance whole, when reducing the
     variant lift of it, rooted at the core's root read back, gives it
     back, and otherwise carries every package and edge as it is. *)
  Definition pkgEqb (a b : Reduced.Package.t) : bool :=
    match Reduced.Package.compare a b with Eq => true | _ => false end.

  Definition instEqb (A B : Reduced.Inst) : bool :=
    Reduced.PackageSet.equal (Reduced.inst_real A) (Reduced.inst_real B) &&
    Reduced.DependencyRel.equal (Reduced.inst_deps A) (Reduced.inst_deps B) &&
    pkgEqb (Reduced.inst_root A) (Reduced.inst_root B).

  Module SOvc := SetOps FC.Reduction.VersionOT FC.Reduction.VersionOT
    Reduced.VSet W.VSet.
  Definition toWV (ws : Reduced.VSet.t) : W.VSet.t := SOvc.map (fun w => w) ws.

  Module NS := FSetUOT FC.Reduction.NameOT.
  Module SOpn := SetOps Reduced.Package FC.Reduction.NameOT
    Reduced.PackageSet NS.
  Module SOdn := SetOps Reduced.DependencyElt FC.Reduction.NameOT
    Reduced.DependencyRel NS.

  (* Every name the core instance mentions, and every variable. *)
  Definition allNames (I' : Reduced.Inst) : NS.t :=
    NS.union (SOpn.map fst (Reduced.inst_real I'))
      (NS.union (SOdn.map (fun e => fst (fst e)) (Reduced.inst_deps I'))
        (NS.union (SOdn.map (fun e => fst (snd e)) (Reduced.inst_deps I'))
           (NS.ofList (List.map (fun x => Name.Orig (inr x)) X.enum)))).

  (* A name with no package (n, Bot) gets one that no resolution can
     choose, so that W carries the name. *)
  Definition markerNames (I' : Reduced.Inst) : NS.t :=
    NS.filter (fun n =>
        negb (Reduced.PackageSet.mem (n, Version.Bot) (Reduced.inst_real I')))
      (allNames I').

  Module SOnw := SetOps FC.Reduction.NameOT W.Package NS W.PackageSet.
  Module SOnd := SetOps FC.Reduction.NameOT W.DependencyElt NS
    W.DependencyRel.
  Module SOdd' := SetOps Reduced.DependencyElt W.DependencyElt
    Reduced.DependencyRel W.DependencyRel.

  Definition carryAll (c : CarryInput) (I' : Reduced.Inst) :
      W.AsReduction.Inst :=
    let '(Y_x, y0) := c in
    (W.MkInst
       (W.PackageSet.union (SOcw.map fromCore (Reduced.inst_real I'))
          (SOnw.map (fun n => (n, Version.Bot)) (markerNames I')))
       (W.DependencyRel.union
          (SOdd'.map (fun e => (fromCore (fst e),
                                W.FAtom (fst (snd e)) (toWV (snd (snd e)))))
             (Reduced.inst_deps I'))
          (SOnd.map (fun n => ((n, Version.Bot), W.FAtom n W.VSet.empty))
             (markerNames I')))
       (fun z => toWY (Y_x z)) (fromCore (Reduced.inst_root I')), y0).

  Definition liftW (c : CarryInput) (I' : Reduced.Inst) :
      W.AsReduction.Inst :=
    let '(Y_x, y0) := c in
    match tryInvPkg (Reduced.inst_root I') with
    | Some r =>
        if instEqb (AsReduction.reduce (liftR (Y_x, y0, r) I')) I'
        then embedW (liftR (Y_x, y0, r) I') else carryAll c I'
    | None => carryAll c I'
    end.
  Module PkgF := UOTCompareFacts Reduced.Package.

  Lemma pkgEqb_true : forall a b, pkgEqb a b = true -> a = b.
  Proof.
    intros a b H; unfold pkgEqb in H.
    destruct (Reduced.Package.compare a b) eqn:E; try discriminate H.
    apply PkgF.compare_eq_iff; exact E.
  Qed.

  Lemma instEqb_true : forall A B, instEqb A B = true -> A = B.
  Proof.
    intros [R D r] [R' D' r'] H; unfold instEqb in H.
    cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in H.
    apply Bool.andb_true_iff in H; destruct H as [H Hr].
    apply Bool.andb_true_iff in H; destruct H as [HR HD].
    apply Reduced.PackageSet.equal_spec, Reduced.PackageSet.ext in HR.
    apply Reduced.DependencyRel.equal_spec, Reduced.DependencyRel.ext in HD.
    apply pkgEqb_true in Hr; subst; reflexivity.
  Qed.

  Lemma pkgEqb_refl : forall a, pkgEqb a a = true.
  Proof.
    intro a; unfold pkgEqb.
    assert (H := proj2 (PkgF.compare_eq_iff a a) eq_refl).
    change (Reduced.Package.compare a a = Eq) in H; rewrite H; reflexivity.
  Qed.

  Lemma instEqb_refl : forall A, instEqb A A = true.
  Proof.
    intros [R D r]; unfold instEqb;
      cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
    rewrite pkgEqb_refl.
    replace (Reduced.PackageSet.equal R R) with true
      by (symmetry; apply Reduced.PackageSet.equal_spec; intro; reflexivity).
    replace (Reduced.DependencyRel.equal D D) with true
      by (symmetry; apply Reduced.DependencyRel.equal_spec; intro;
          reflexivity).
    reflexivity.
  Qed.

  Lemma nameEqb_refl : forall n, nameEqb n n = true.
  Proof.
    intro n; unfold nameEqb.
    rewrite (proj2 (Name.compare_eq_iff n n) eq_refl); reflexivity.
  Qed.

  Lemma mem_toWV : forall ws w, W.VSet.In w (toWV ws) <-> Reduced.VSet.In w ws.
  Proof.
    intros ws w; unfold toWV; rewrite SOvc.mem_map; split;
      [intros [w' [H ->]]; exact H | intro H; exists w; auto].
  Qed.

  Lemma allNames_real : forall I' q, Reduced.PackageSet.In q
      (Reduced.inst_real I') -> NS.In (fst q) (allNames I').
  Proof.
    intros I' q H; unfold allNames; apply NS.union_spec; left.
    apply SOpn.mem_map; exists q; auto.
  Qed.

  Lemma allNames_src : forall I' e, Reduced.DependencyRel.In e
      (Reduced.inst_deps I') -> NS.In (fst (fst e)) (allNames I').
  Proof.
    intros I' e H; unfold allNames; apply NS.union_spec; right.
    apply NS.union_spec; left; apply SOdn.mem_map; exists e; auto.
  Qed.

  Lemma allNames_var : forall I' x,
      NS.In (Name.Orig (inr x)) (allNames I').
  Proof.
    intros I' x; unfold allNames; rewrite !NS.union_spec; right; right; right.
    apply NS.mem_ofList, List.in_map_iff; exists x; split;
      [reflexivity | apply X.enum_complete].
  Qed.

  Lemma synth_bot : forall n, synth (n, Version.Bot) = true.
  Proof. intros [[n | x] | chis]; reflexivity. Qed.

  Lemma mem_markerNames : forall I' n, NS.In n (markerNames I') <->
      NS.In n (allNames I') /\
      ~ Reduced.PackageSet.In (n, Version.Bot) (Reduced.inst_real I').
  Proof.
    intros I' n; unfold markerNames; rewrite NS.filter_spec'.
    rewrite Bool.negb_true_iff, <- Bool.not_true_iff_false,
      Reduced.PackageSet.mem_spec; reflexivity.
  Qed.

  Section CarryAll.
    Variables (Y_x : X.t -> YSet.t) (y0 : Y.t) (I' : Reduced.Inst).
    Let J := fst (carryAll (Y_x, y0) I').

    Lemma mem_carry_real : forall q, W.PackageSet.In q (W.inst_real J) <->
        Reduced.PackageSet.In q (Reduced.inst_real I') \/
        exists n, NS.In n (markerNames I') /\ q = (n, Version.Bot).
    Proof.
      intro q; subst J; cbn [carryAll fst W.inst_real].
      rewrite W.PackageSet.union_spec, SOcw.mem_map, SOnw.mem_map.
      split.
      - intros [[q' [H ->]] | [n [H ->]]];
          [left; exact H | right; exists n; auto].
      - intros [H | [n [H ->]]]; [left; exists q; auto | right; exists n; auto].
    Qed.

    Lemma mem_carry_deps : forall q psi,
        W.DependencyRel.In (q, psi) (W.inst_deps J) <->
        (exists n ws, Reduced.DependencyRel.In (q, (n, ws))
                        (Reduced.inst_deps I') /\
                      psi = W.FAtom n (toWV ws)) \/
        exists n, NS.In n (markerNames I') /\ q = (n, Version.Bot) /\
                  psi = W.FAtom n W.VSet.empty.
    Proof.
      intros q psi; subst J; cbn [carryAll fst W.inst_deps].
      rewrite W.DependencyRel.union_spec, SOdd'.mem_map, SOnd.mem_map.
      split.
      - intros [[[q' [n ws]] [H E]] | [n [H E]]];
          [left | right]; injection E as -> ->; eauto.
      - intros [[n [ws [H ->]]] | [n [H [-> ->]]]]; [left | right].
        + exists (q, (n, ws)); auto.
        + exists n; auto.
    Qed.

    Lemma carried_carry : forall n, NS.In n (allNames I') ->
        carried J n = true.
    Proof.
      intros n Hn; unfold carried; apply W.PackageSet.exists_spec'.
      exists (n, Version.Bot); split.
      - apply mem_carry_real.
        destruct (Reduced.PackageSet.mem (n, Version.Bot)
                    (Reduced.inst_real I')) eqn:Eb.
        + left; apply Reduced.PackageSet.mem_spec; exact Eb.
        + right; exists n; split; [| reflexivity].
          apply mem_markerNames; split; [exact Hn |].
          intro H; apply Reduced.PackageSet.mem_spec in H; congruence.
      - cbn [fst]; rewrite nameEqb_refl, synth_bot; reflexivity.
    Qed.

    Lemma carried_real : forall q, W.PackageSet.In q (W.inst_real J) ->
        carried J (fst q) = true.
    Proof.
      intros q Hq; apply carried_carry; apply mem_carry_real in Hq.
      destruct Hq as [Hq | [n [Hn ->]]]; [exact (allNames_real _ _ Hq) |].
      apply mem_markerNames in Hn; exact (proj1 Hn).
    Qed.

    Lemma recogSet_carry : forall S,
        W.PackageSet.Subset S (W.inst_real J) ->
        recogSet J S = PackageSet.empty.
    Proof.
      intros S Hsub; apply PackageSet.ext; intro p; split;
        [| intro H; destruct (PackageSet.empty_spec H)].
      intro H; unfold recogSet in H; apply SOwp.mem_filterMap in H.
      destruct H as [q [Hq Hf]]; unfold recogPkg in Hf.
      rewrite (carried_real q (Hsub q Hq)) in Hf; discriminate Hf.
    Qed.

    Lemma recogDeps_carry : recogDeps J = DependencyRel.empty.
    Proof.
      apply DependencyRel.ext; intro e; split;
        [| intro H; destruct (DependencyRel.empty_spec H)].
      intro H; unfold recogDeps in H; apply SOwd.mem_filterMap in H.
      destruct H as [[q psi] [He Hf]]; unfold recogDep, recogPkg in Hf.
      cbn [fst snd] in Hf.
      replace (carried J (fst q)) with true in Hf; [discriminate Hf |].
      symmetry; apply carried_carry; apply mem_carry_deps in He.
      destruct He as [[n [ws [He _]]] | [n [Hn [-> _]]]].
      - exact (allNames_src _ _ He).
      - apply mem_markerNames in Hn; exact (proj1 Hn).
    Qed.

    Lemma assignPkgsR_carry : forall sigma,
        assignPkgsR J sigma = FC.PackageSet.empty.
    Proof.
      intro sigma; unfold assignPkgsR; induction X.enum as [| x l IH];
        cbn [List.fold_right]; [reflexivity |].
      rewrite carried_carry by apply allNames_var; exact IH.
    Qed.

    Lemma encR_nil : forall Y' q, ~ Reduced.PackageSet.In q
        (encR Y' PackageSet.empty DependencyRel.empty
           (FC.PackageSet.union (SOpl.map liftPkg PackageSet.empty)
              FC.PackageSet.empty)).
    Proof.
      intros Y' q H; unfold encR in H.
      rewrite !Reduced.PackageSet.union_spec in H.
      destruct H as [H | [H | H]].
      - apply FC.Reduction.SOpt.mem_map in H; destruct H as [p [Hp _]].
        apply FC.PackageSet.union_spec in Hp; destruct Hp as [Hp | Hp];
          [apply SOpl.mem_map in Hp; destruct Hp as [p' [Hp' _]];
           exact (PackageSet.empty_spec Hp')
          | exact (FC.PackageSet.empty_spec Hp)].
      - apply FC.Reduction.SOet.mem_unionMap in H.
        destruct H as [e [He _]]; apply mem_liftDeps in He.
        destruct He as [p [psi [He _]]]; exact (DependencyRel.empty_spec He).
      - apply FC.Reduction.mem_absentPkgs in H.
        destruct H as [n [Hn [Ha _]]]; apply FC.Source.mem_absentIn in Hn.
        destruct Hn as [Hn _]; apply FC.Reduction.mem_instNames in Hn.
        destruct Hn as [[u Hu] | Hn].
        + apply mem_liftReal in Hu.
          destruct Hu as [[n' [v [Hv _]]] | [x [y [_ E]]]];
            [exact (PackageSet.empty_spec Hv) |].
          injection E as -> _; cbv [Absent.hasAbsent] in Ha; discriminate Ha.
        + apply FC.Reduction.mem_depNames in Hn.
          destruct Hn as [p [psi [He _]]]; apply mem_liftDeps in He.
          destruct He as [p' [psi' [He _]]].
          exact (DependencyRel.empty_spec He).
    Qed.

    Lemma encodeW_carry : forall S sigma,
        W.PackageSet.Subset S (W.inst_real J) ->
        forall q, Reduced.PackageSet.In q
                    (encodeW (carryAll (Y_x, y0) I') (S, sigma)) <->
                  W.PackageSet.In q S.
    Proof.
      intros S sigma Hsub q; unfold encodeW; fold J; cbn [fst snd].
      rewrite (recogSet_carry S Hsub),
        (recogSet_carry (W.inst_real J) (fun _ h => h)), recogDeps_carry.
      unfold liftModelR; rewrite assignPkgsR_carry.
      rewrite Reduced.PackageSet.union_spec, SOwc.mem_map; split.
      - intros [[q' [H ->]] | H]; [exact H | destruct (encR_nil _ _ H)].
      - intro H; left; exists q; auto.
    Qed.

    Lemma markers_unchosen : forall S sigma n,
        W.IsResolution J S sigma -> NS.In n (markerNames I') ->
        ~ W.PackageSet.In (n, Version.Bot) S.
    Proof.
      intros S sigma n [_ _ Hclo _ _] Hn H.
      assert (Hd : W.DependencyRel.In ((n, Version.Bot),
                     W.FAtom n W.VSet.empty) (W.inst_deps J))
        by (apply mem_carry_deps; right; exists n; auto).
      destruct (Hclo _ H _ Hd) as [w [Hw _]].
      exact (W.VSet.empty_spec Hw).
    Qed.

    Theorem carry_sound : Sound (carryAll (Y_x, y0) I') I'.
    Proof.
      intros [S sigma] H; unfold W.AsReduction.IsResolution in H.
      cbn [fst snd] in H; fold J in H.
      assert (Hsub := W.res_subset _ _ _ H).
      assert (HE := encodeW_carry S sigma Hsub).
      assert (Hreal : forall q, W.PackageSet.In q S ->
                 Reduced.PackageSet.In q (Reduced.inst_real I')).
      { intros q Hq; destruct (proj1 (mem_carry_real q) (Hsub q Hq))
          as [Hr | [n [Hn ->]]]; [exact Hr |].
        destruct (markers_unchosen S sigma n H Hn Hq). }
      destruct H as [_ Hroot Hclo Huniq _]; constructor.
      - intros q Hq; apply HE in Hq; exact (Hreal q Hq).
      - apply HE; exact Hroot.
      - intros q Hq n ws Hd; apply HE in Hq.
        assert (Hd' : W.DependencyRel.In (q, W.FAtom n (toWV ws))
                        (W.inst_deps J))
          by (apply mem_carry_deps; left; exists n, ws; auto).
        destruct (Hclo q Hq _ Hd') as [w [Hw Hn]].
        exists w; split; [apply mem_toWV; exact Hw | apply HE; exact Hn].
      - intros n v v' Hv Hv'; apply HE in Hv, Hv'.
        exact (Huniq n v v' Hv Hv').
    Qed.

    Theorem carry_complete : (forall z, exists y, YSet.In y (Y_x z)) ->
        Complete (carryAll (Y_x, y0) I') I'.
    Proof.
      intros Hne S' H.
      assert (Hkeep : forall q, Reduced.PackageSet.In q
                        (Reduced.inst_real I') -> dropped J q = false).
      { intros q Hq; unfold dropped.
        assert (Hc : carried J (fst q) = true).
        { apply carried_carry, allNames_real; exact Hq. }
        rewrite Hc, Bool.andb_false_r; reflexivity. }
      assert (Hsub := Reduced.res_subset _ _ H).
      assert (HD : forall q, W.PackageSet.In q (fst (decodeW
                     (carryAll (Y_x, y0) I') S')) <->
                   Reduced.PackageSet.In q S').
      { intro q; unfold decodeW; fold J; cbn [fst].
        rewrite SOcw.mem_filterMap; split.
        - intros [q' [Hq E]]; rewrite (Hkeep q' (Hsub q' Hq)) in E.
          injection E as <-; exact Hq.
        - intro Hq; exists q; split; [exact Hq |].
          rewrite (Hkeep q (Hsub q Hq)); reflexivity. }
      unfold W.AsReduction.IsResolution; fold J.
      destruct H as [_ Hroot Hclo Huniq]; constructor.
      - intros q Hq; apply HD in Hq; apply mem_carry_real; left.
        exact (Hsub q Hq).
      - apply HD; subst J; exact Hroot.
      - intros q Hq psi Hd; apply HD in Hq; apply mem_carry_deps in Hd.
        destruct Hd as [[n [ws [Hd ->]]] | [n [Hn [-> _]]]].
        + destruct (Hclo q Hq n ws Hd) as [w [Hw Hn]].
          exists w; split; [apply mem_toWV; exact Hw | apply HD; exact Hn].
        + apply mem_markerNames in Hn; destruct Hn as [_ Hn].
          destruct (Hn (Hsub _ Hq)).
      - intros n v v' Hv Hv'; apply HD in Hv, Hv'.
        exact (Huniq n v v' Hv Hv').
      - intro z; unfold decodeW; fold J; cbn [snd].
        subst J; cbn [carryAll fst W.inst_dom].
        apply mem_toWY; unfold assignment.
        destruct (YSet.min_elt (assignCand _ z)) as [y |] eqn:E1.
        + exfalso; apply YSet.min_elt_spec1, mem_assignCand in E1.
          apply Reduced.PackageSet.filter_spec' in E1.
          destruct E1 as [Hq Hd].
          pose proof (eq_trans (eq_sym (Hkeep _ (Hsub _ Hq))) Hd) as F.
          discriminate F.
        + unfold domV; cbn [carryAll fst W.inst_dom]; rewrite fromWY_toWY.
          destruct (YSet.min_elt (Y_x z)) as [y |] eqn:E2;
            [exact (YSet.min_elt_spec1 E2) |].
          destruct (Hne z) as [y Hy]; destruct (YSet.min_elt_spec3 E2 Hy).
    Qed.
  End CarryAll.

  Lemma liftInput_liftR : forall x I', AsLift.liftInput (liftR x I') = x.
  Proof. intros [[Y_x y0] r] I'; reflexivity. Qed.

  Lemma liftR_fixed : forall x I',
      AsReduction.reduce (liftR x I') = I' ->
      normalFormR (liftR x I') = liftR x I'.
  Proof.
    intros x I' E.
    assert (H := AsLiftC.lift_round_trip (liftR x I') Logic.I).
    unfold AsLiftC.lift, AsLiftC.liftInput, AsLiftC.normalForm in H.
    rewrite liftInput_liftR, E in H; symmetry; exact H.
  Qed.

  (* The root is read off the core's root through tryInvPkg, which undoes
     the reduction's root embedding (tryInvPkg_embed). *)
  Theorem liftW_round_trip : forall I,
      liftW (carryInput I) (AsReduction.reduce I) = embedW (normalFormR I).
  Proof.
    intros [I y0]; unfold liftW, carryInput; cbn [fst snd].
    change (Reduced.inst_root (AsReduction.reduce (I, y0)))
      with (embedPkg (inst_root I)).
    rewrite tryInvPkg_embed.
    assert (E : liftR (inst_dom I, y0, inst_root I)
                  (AsReduction.reduce (I, y0)) = normalFormR (I, y0))
      by exact (AsLiftC.lift_round_trip (I, y0) Logic.I).
    rewrite E, reduce_normalFormR, instEqb_refl; reflexivity.
  Qed.

  (* Liftable is not needed.  Every domain having a value is: the
     reduction's soundness needs it, and without it no lift is correct
     (no_free_lift). *)
  Theorem liftW_correct : forall c I',
      (forall z, exists y, YSet.In y (fst c z)) ->
      Sound (liftW c I') I' /\ Complete (liftW c I') I'.
  Proof.
    intros [Y_x y0] I' Hne; unfold liftW; cbn [fst] in Hne.
    destruct (tryInvPkg (Reduced.inst_root I')) as [r |];
      [| split; [apply carry_sound | apply carry_complete; exact Hne]].
    destruct (instEqb (AsReduction.reduce (liftR (Y_x, y0, r) I')) I')
      eqn:Eq;
      [| split; [apply carry_sound | apply carry_complete; exact Hne]].
    apply instEqb_true in Eq.
    rewrite <- (liftR_fixed _ _ Eq).
    remember (liftR (Y_x, y0, r) I') as J0 eqn:EJ.
    assert (Hne' : AsReduction.SoundnessHyp J0) by (subst J0; exact Hne).
    rewrite <- Eq; exact (embedW_normalForm_correct J0 Hne').
  Qed.

  (* A variable with no value.  The reduction has a resolution, but the
     normal form, which Round-Trip forces, has none. *)
  Definition noValueInst (r : Package.t) (y0 : Y.t) : AsReduction.Inst :=
    (MkInst (PackageSet.singleton r) DependencyRel.empty
       (fun _ => YSet.empty) r, y0).

  Lemma noValue_core_res : forall r y0, exists S',
      Reduced.IsResolution (AsReduction.reduce (noValueInst r y0)) S'.
  Proof.
    intros r y0.
    pose (J := FC.MkInst
                 (liftReal (fun _ => YSet.empty) (PackageSet.singleton r))
                 (liftDeps (fun _ => YSet.empty) DependencyRel.empty)
                 (liftPkg r)).
    pose (M := FC.PackageSet.singleton (liftPkg r)).
    assert (HJ : FC.IsResolution J M).
    { constructor; cbn [J FC.inst_real FC.inst_deps FC.inst_root].
      - intros q Hq; apply FC.PackageSet.singleton_spec in Hq; subst q.
        apply mem_liftReal; left; exists (fst r), (snd r); split;
          [apply PackageSet.singleton_spec | unfold liftPkg];
          destruct r; reflexivity.
      - apply FC.PackageSet.singleton_spec; reflexivity.
      - intros p _ psi Hd; apply mem_liftDeps in Hd.
        destruct Hd as [p' [psi' [Hd _]]].
        destruct (DependencyRel.empty_spec Hd).
      - intros n v v' Hv Hv'; apply FC.PackageSet.singleton_spec in Hv, Hv'.
        congruence. }
    assert (Ht : forall m, FC.Reduction.NSet.In m
                   (FC.Reduction.depNames (FC.inst_deps J)) ->
                 Absent.hasAbsent m = false ->
                 exists u, FC.PackageSet.In (m, u) M).
    { intros m Hm _; apply FC.Reduction.mem_depNames in Hm.
      destruct Hm as [p [psi [Hd _]]]; apply mem_liftDeps in Hd.
      destruct Hd as [p' [psi' [Hd _]]].
      destruct (DependencyRel.empty_spec Hd). }
    exists (FC.Reduction.coreResolution J M).
    exact (FC.Reduction.formula_calculus_completeness J M HJ Ht).
  Qed.

  (* So with True for StructuralHyp, no lift meets Round-Trip and is
     correct wherever liftable: the carried instance with nonempty domains
     shows the reduction of noValueInst is liftable. *)
  Theorem no_free_lift : forall (x : X.t) (r : Package.t) (y0 : Y.t)
      (lift : CarryInput -> Reduced.Inst -> W.AsReduction.Inst),
      (forall I, lift (carryInput I) (AsReduction.reduce I) =
                 embedW (normalFormR I)) ->
      ~ (forall c I', Liftable I' ->
           Sound (lift c I') I' /\ Complete (lift c I') I').
  Proof.
    intros x r y0 lift Hrt Hc.
    destruct (noValue_core_res r y0) as [S' HS'].
    assert (HL : Liftable (AsReduction.reduce (noValueInst r y0))).
    { exists (carryAll (fun _ => YSet.singleton y0, y0)
                (AsReduction.reduce (noValueInst r y0))).
      split; [apply carry_sound |].
      apply carry_complete; intro z; exists y0.
      apply YSet.singleton_spec; reflexivity. }
    destruct (Hc (carryInput (noValueInst r y0)) _ HL) as [_ Hcomp].
    specialize (Hcomp S' HS'); rewrite Hrt in Hcomp.
    unfold W.AsReduction.IsResolution in Hcomp.
    destruct Hcomp as [_ _ _ _ Hs]; specialize (Hs x).
    change (W.YSet.In (snd (decodeW (embedW (normalFormR (noValueInst r y0)))
                              S') x) (toWY YSet.empty)) in Hs.
    apply mem_toWY in Hs; exact (YSet.empty_spec Hs).
  Qed.

  Module AsCarryingLift <: IsCarryingLift.
    Definition lift := liftW.
    Definition lift_round_trip I (_ : AsLiftC.RoundTripHyp I) :
        lift (carryInput I) (AsReduction.reduce I) =
        embedW (normalFormR I) := liftW_round_trip I.
    Definition StructuralHyp (c : CarryInput) (_ : Reduced.Inst) : Prop :=
      forall z, exists y, YSet.In y (fst c z).
    Definition structural_hyp_reduce (I : AsReduction.Inst)
        (H : AsReduction.SoundnessHyp I) (_ : AsReduction.CompletenessHyp I)
        (_ : AsLiftC.RoundTripHyp I) :
        StructuralHyp (carryInput I) (AsReduction.reduce I) := H.
    Definition lift_correct c I' (_ : Liftable I')
        (H : StructuralHyp c I') :
        Sound (lift c I') I' /\ Complete (lift c I') I' :=
      liftW_correct c I' H.
  End AsCarryingLift.
End Variant.

Module NatVariant := Variant Nat_as_OT Nat_as_OT BoolFinite Nat_as_OT.

Module VariantExamples.
  Import NatVariant.
  Module VF := NatVariant.VF.

  Definition dom (_ : bool) : VF.YSet.t := VF.YSet.ofList [1; 2].
  Definition p0 : VF.Package.t := (0, 0).
  Definition inst (psi : VF.Formula) : VF.AsReduction.Inst :=
    (VF.MkInst (VF.PackageSet.singleton p0)
       (VF.DependencyRel.singleton (p0, psi)) dom p0, 0).
  Definition I1 := inst (VF.FVarCmp false OpLe 2).
  Definition I2 := inst (VF.FDisj (VF.FVarCmp false OpEq 1)
                           (VF.FVarCmp false OpEq 2)).

  (* x <= 2 over {1, 2} stays one comparison, x >= 1. *)
  Example I1_normalForm :
    VF.DependencyRel.equal (VF.inst_deps (fst (normalFormR I1)))
      (VF.DependencyRel.singleton (p0, VF.FVarCmp false OpGe 1)) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* x = 2 over {1, 2} is read back as x <> 1: the first comparison, in
     the order of cands, with the same values. *)
  Example I2_normalForm :
    VF.DependencyRel.equal (VF.inst_deps (fst (normalFormR I2)))
      (VF.DependencyRel.singleton
         (p0, VF.FDisj (VF.FVarCmp false OpEq 1)
                (VF.FVarCmp false OpNe 1))) = true.
  Proof. vm_compute; reflexivity. Qed.
End VariantExamples.

Module Examples.
  Import NatVariant NatVariant.VF NatVariant.VF.Reduction.
  Module C := NatVariant.VF.Reduction.Reduced.
  Module WW := NatVariant.W.
  Local Open Scope bool_scope.

  Definition nameEq (a b : Name.t) : bool := nameEqb a b.

  Definition coreOK (I' : C.Inst) (S : C.PackageSet.t) : bool :=
    C.PackageSet.subset S (C.inst_real I') &&
    C.PackageSet.mem (C.inst_root I') S &&
    C.DependencyRel.for_all (fun e =>
        negb (C.PackageSet.mem (fst e) S) ||
        C.VSet.exists_ (fun w => C.PackageSet.mem (fst (snd e), w) S)
          (snd (snd e))) (C.inst_deps I') &&
    C.PackageSet.for_all (fun a => C.PackageSet.for_all (fun b =>
        negb (nameEq (fst a) (fst b)) || pkgEqb a b) S) S.

  Definition wOK (J : WW.AsReduction.Inst) (S : WW.AsReduction.Resolution) :
      bool :=
    let '(J0, _) := J in let '(S0, sigma) := S in
    WW.PackageSet.subset S0 (WW.inst_real J0) &&
    WW.PackageSet.mem (WW.inst_root J0) S0 &&
    WW.DependencyRel.for_all (fun e =>
        negb (WW.PackageSet.mem (fst e) S0) ||
        WW.satisfiesb S0 sigma (snd e)) (WW.inst_deps J0) &&
    WW.PackageSet.for_all (fun a => WW.PackageSet.for_all (fun b =>
        negb (nameEq (fst a) (fst b)) || pkgEqb a b) S0) S0 &&
    List.forallb (fun x => WW.YSet.mem (sigma x) (WW.inst_dom J0 x))
      BoolFinite.enum.

  Definition o (n v : nat) : C.Package.t :=
    (Name.Orig (inl n), Version.Orig (inl v)).
  Definition dom (_ : bool) : YSet.t := YSet.ofList [1; 2].
  Definition x0 (r : Package.t) : AsLift.LiftInput := (dom, 0, r).
  Definition c0 : CarryInput := (dom, 0).

  (* (a) The reduction of a small instance: (0,0) needs x <= 2. *)
  Definition Ia : AsReduction.Inst :=
    (MkInst (PackageSet.singleton (0, 0))
       (DependencyRel.singleton ((0, 0), FVarCmp false OpLe 2)) dom (0, 0),
     0).
  Definition Ca := AsReduction.reduce Ia.
  Definition Sa : AsReduction.Resolution :=
    (PackageSet.singleton (0, 0), fun _ => 1).

  Example a_recognised :
    instEqb (AsReduction.reduce (liftR (x0 (0, 0)) Ca)) Ca = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_lift :
    WW.DependencyRel.equal (WW.inst_deps (fst (liftW c0 Ca)))
      (WW.inst_deps (fst (embedW (normalFormR Ia)))) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_w : wOK (liftW c0 Ca) (embedRes Sa) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_core :
    coreOK Ca (encodeW (liftW c0 Ca) (embedRes Sa)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_core_x2 :
    coreOK Ca (C.PackageSet.ofList
      [o 0 0; (Name.Orig (inr false), Version.Orig (inr 2))]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example a_decode :
    wOK (liftW c0 Ca) (decodeW (liftW c0 Ca)
      (C.PackageSet.ofList
         [o 0 0; (Name.Orig (inr false), Version.Orig (inr 2))])) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  It is not a reduction
     output (no (n, Bot)), so the lift carries it. *)
  Definition Cb : C.Inst :=
    C.MkInst (C.PackageSet.ofList [o 1 10; o 2 20])
      (C.DependencyRel.singleton
         (o 1 10, (Name.Orig (inl 2),
                   C.VSet.singleton (Version.Orig (inl 20)))))
      (o 1 10).
  Example b_carried :
    instEqb (AsReduction.reduce (liftR (x0 (1, 10)) Cb)) Cb = false.
  Proof. vm_compute; reflexivity. Qed.
  Example b_core : coreOK Cb (C.PackageSet.ofList [o 1 10; o 2 20]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b_core_no2 : coreOK Cb (C.PackageSet.ofList [o 1 10]) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example b_w :
    wOK (liftW c0 Cb)
      (decodeW (liftW c0 Cb)
         (C.PackageSet.ofList [o 1 10; o 2 20])) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example b_w_no2 :
    wOK (liftW c0 Cb)
      (WW.PackageSet.ofList [o 1 10], fun _ => 1) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example b_encode :
    C.PackageSet.equal
      (encodeW (liftW c0 Cb)
         (WW.PackageSet.ofList [o 1 10; o 2 20], fun _ => 1))
      (C.PackageSet.ofList [o 1 10; o 2 20]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (c) A variable package the reduction never makes: x at 7, outside
     its domain {1, 2}.  The lift carries it as a package. *)
  Definition x7 : C.Package.t := (Name.Orig (inr false), Version.Orig (inr 7)).
  Definition Cc : C.Inst :=
    C.MkInst (C.PackageSet.ofList [o 1 10; x7])
      (C.DependencyRel.singleton
         (o 1 10, (Name.Orig (inr false),
                   C.VSet.singleton (Version.Orig (inr 7)))))
      (o 1 10).
  Example c_carried :
    instEqb (AsReduction.reduce (liftR (x0 (1, 10)) Cc)) Cc = false.
  Proof. vm_compute; reflexivity. Qed.
  Example c_core : coreOK Cc (C.PackageSet.ofList [o 1 10; x7]) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_w :
    wOK (liftW c0 Cc)
      (decodeW (liftW c0 Cc) (C.PackageSet.ofList [o 1 10; x7]))
    = true.
  Proof. vm_compute; reflexivity. Qed.
  Example c_encode :
    C.PackageSet.equal
      (encodeW (liftW c0 Cc)
         (decodeW (liftW c0 Cc) (C.PackageSet.ofList [o 1 10; x7])))
      (C.PackageSet.ofList [o 1 10; x7]) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* (d) The first design's pair: x <= 2, and x = 1 or x = 2.  Their
     reductions differ, and so do their lifts; each is recognised. *)
  Definition I2 : AsReduction.Inst :=
    (MkInst (PackageSet.singleton (0, 0))
       (DependencyRel.singleton
          ((0, 0), FDisj (FVarCmp false OpEq 1) (FVarCmp false OpEq 2)))
       dom (0, 0), 0).
  Definition C2 := AsReduction.reduce I2.
  Example d_recognised :
    instEqb (AsReduction.reduce (liftR (x0 (0, 0)) C2)) C2 = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_lifts_differ :
    WW.DependencyRel.equal (WW.inst_deps (fst (liftW c0 Ca)))
      (WW.inst_deps (fst (liftW c0 C2))) = false.
  Proof. vm_compute; reflexivity. Qed.
  Example d_core :
    coreOK C2 (encodeW (liftW c0 C2) (embedRes Sa)) = true.
  Proof. vm_compute; reflexivity. Qed.
  Example d_w : wOK (liftW c0 C2) (embedRes Sa) = true.
  Proof. vm_compute; reflexivity. Qed.
End Examples.
