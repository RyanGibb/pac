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
End Variant.
