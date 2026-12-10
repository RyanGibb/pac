From Stdlib Require Import Orders OrdersEx OrdersFacts List.
From PackageCalculus Require Import Prelude Core VersionFormula PackageFormula
  VariableFormula.
From PackageCalculus Require Signatures.
Import ListNotations.

Module BoolFinite <: FiniteUsualOrderedType.
  Include UOTFromCompare BoolComp.
  Definition enum : list t := (false :: true :: nil).
  Lemma enum_complete : forall x : t, List.In x enum.
  Proof. intros [|]; simpl; auto. Qed.
End BoolFinite.

(* Variable Formula's carrying lift.  W is Variable Formula over the core's
   own names and versions, so a core package is a W package as it is. *)
Module CarryVariableFormula (N V : UsualOrderedType)
    (X : FiniteUsualOrderedType) (Y : UsualOrderedType).
  Module VF := VariableFormula N V X Y.
  Import VF VF.Reduction.
  Module FC := VF.FormulaCalculus.
  Local Open Scope bool_scope.

  (* Reducing the normal form gives the reduction of the instance, so the
     lift can recognise the reduction's output by reducing again. *)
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

  Lemma liftDeps_normalForm : forall I y0,
      liftDeps (inst_dom I) (inst_deps (Lifting.normalForm I y0)) =
      FC.inst_deps (Lifting.FCLifting.normalForm
        (FC.MkInst (liftReal (inst_dom I) (inst_real I))
           (liftDeps (inst_dom I) (inst_deps I)) (liftPkg (inst_root I)))).
  Proof.
    intros [R D Y_x r] y0;
      unfold Lifting.normalForm, Lifting.FCLifting.normalForm;
      cbn [inst_real inst_deps inst_dom inst_root FC.inst_real FC.inst_deps].
    assert (Ea := fun psi => proj1 (Lifting.FCLifting.atoms_ext _ _ psi
                                      (versions_liftReal Y_x R))).
    assert (Hg := fun psi => proj1 (Lifting.Good_atoms Y_x (Source.versions R) _
                                      (Lifting.Good_lift Y_x psi))).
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
      rewrite Lifting.liftFormula_decodeFormula by exact (Hg psi a Ha).
      reflexivity.
    - intros [[q0 psi0] [Hd Hin]]; apply mem_liftDeps in Hd.
      destruct Hd as [p1 [psi [Hd E]]]; injection E as -> ->.
      cbn beta iota in Hin; unfold FC.depEdges in Hin.
      apply FC.SOfd.mem_map in Hin; destruct Hin as [a [Ha E]].
      injection E as -> ->; rewrite Ea in Ha.
      exists p1, (Lifting.decodeFormula Y_x y0 (fst p1) a); split.
      + apply Lifting.SOdd.mem_unionMap; exists (p1, psi);
          split; [exact Hd | cbn beta iota].
        apply Lifting.SOfd.mem_map; exists a; auto.
      + rewrite Lifting.liftFormula_decodeFormula by exact (Hg psi a Ha).
        reflexivity.
  Qed.

  Theorem reduce_normalForm : forall I y0,
      reduce (Lifting.normalForm I y0) = reduce I.
  Proof.
    intros I y0.
    assert (E := liftDeps_normalForm I y0).
    unfold reduce, reduceReal, reduceDeps.
    change (inst_real (Lifting.normalForm I y0)) with (inst_real I).
    change (inst_dom (Lifting.normalForm I y0)) with (inst_dom I).
    change (inst_root (Lifting.normalForm I y0)) with (inst_root I).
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

  (* The lift and the normal form by membership.  A dependency of the
     lift is a core dependency from an original package, read back by
     Package Formula's liftDependee and then by decodeFormula. *)
  Lemma mem_liftAtoms_any : forall Y_x y0 R' D' p psi,
      DependencyRel.In (p, psi) (Lifting.liftAtoms Y_x y0 R' D') <->
      exists h chi, Reduced.DependencyRel.In (embedPkg p, h) D' /\
        Lifting.FCLifting.liftDependee
          (FC.Source.versions (Lifting.FCLifting.liftReal R')) h = Some chi /\
        psi = Lifting.decodeFormula Y_x y0 (fst p) chi.
  Proof.
    intros Y_x y0 R' D' p psi; unfold Lifting.liftAtoms.
    rewrite Lifting.SOal.mem_filterMap; split.
    - intros [[[[m | x] [v | y]] chi] [Hin E]]; cbn beta iota in E;
        try discriminate E.
      injection E as <- <-.
      unfold Lifting.FCLifting.liftAtoms in Hin; cbv zeta in Hin.
      apply Lifting.FCLifting.SOdl.mem_filterMap in Hin.
      destruct Hin as [[q' h] [Hd E]]; cbn beta iota in E.
      destruct (FC.Reduction.tryInvPkg q') as [q |] eqn:Eq;
        [| discriminate E].
      destruct (Lifting.FCLifting.liftDependee _ h) as [a |] eqn:El;
        [| discriminate E].
      injection E as -> ->.
      apply FC.Reduction.tryInvPkg_some in Eq; subst q'.
      exists h, chi; split; [exact Hd | split; [exact El | reflexivity]].
    - intros [h [chi [Hd [El ->]]]]; destruct p as [m v].
      exists (liftPkg (m, v), chi); split.
      + unfold Lifting.FCLifting.liftAtoms; cbv zeta.
        apply Lifting.FCLifting.SOdl.mem_filterMap.
        exists (embedPkg (m, v), h); split; [exact Hd |].
        cbv beta iota; unfold embedPkg.
        rewrite FC.Reduction.tryInvPkg_embed, El; reflexivity.
      + reflexivity.
  Qed.

  Lemma mem_normalForm_deps : forall I y0 p psi',
      DependencyRel.In (p, psi') (inst_deps (Lifting.normalForm I y0)) <->
      exists psi chi, DependencyRel.In (p, psi) (inst_deps I) /\
        FC.PackageFormulaSet.In chi
          (Lifting.FCLifting.atoms
             (liftOracle (inst_dom I) (Source.versions (inst_real I)))
             (liftFormula (inst_dom I) psi)) /\
        psi' = Lifting.decodeFormula (inst_dom I) y0 (fst p) chi.
  Proof.
    intros I y0 p psi'; unfold Lifting.normalForm; cbn [inst_deps].
    rewrite Lifting.SOdd.mem_unionMap; split.
    - intros [[p0 psi] [Hd Hin]]; cbn beta iota in Hin.
      apply Lifting.SOfd.mem_map in Hin; destruct Hin as [chi [Hc E]].
      injection E as -> ->.
      exists psi, chi; split; [exact Hd | split; [exact Hc | reflexivity]].
    - intros [psi [chi [Hd [Hc ->]]]]; exists (p, psi).
      split; [exact Hd |]; cbn beta iota.
      apply Lifting.SOfd.mem_map; exists chi; split; [exact Hc | reflexivity].
  Qed.

  Module Codec <: Signatures.CarryingCodec Reduced.AsCalculus AsReduction.
    Module Wide :=
      VariableFormula FC.Reduction.NameOT FC.Reduction.VersionOT X Y.
    Module W := Wide.AsReduction.

    (* What the reduction erases: the value sets and y0.  The root is read
       off the core's root. *)
    Definition CarryInput := ((X.t -> YSet.t) * Y.t)%type.
    Definition carryInput (I : AsReduction.Inst) : CarryInput :=
      (inst_dom (fst I), snd I).


    Definition toCore (p : Wide.Package.t) : Reduced.Package.t := p.
    Definition fromCore (q : Reduced.Package.t) : Wide.Package.t := q.

    Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
    Proof. reflexivity. Qed.
    Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
    Proof. reflexivity. Qed.

    (* W's sets of values are a type of their own. *)
    Module SOyw := SetOps Y Y YSet Wide.YSet.
    Module SOwy := SetOps Y Y Wide.YSet YSet.
    Definition toWY (s : YSet.t) : Wide.YSet.t := SOyw.map (fun y => y) s.
    Definition fromWY (s : Wide.YSet.t) : YSet.t := SOwy.map (fun y => y) s.
    Definition domV (J : Wide.Inst) (x : X.t) : YSet.t :=
      fromWY (Wide.inst_dom J x).

    Lemma mem_toWY : forall s y, Wide.YSet.In y (toWY s) <-> YSet.In y s.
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

    Module SOvw := SetOps V FC.Reduction.VersionOT VSet Wide.VSet.
    Definition embVS (vs : VSet.t) : Wide.VSet.t :=
      SOvw.map (fun v => Version.Orig (inl v)) vs.

    Fixpoint embF (psi : Formula) : Wide.Formula :=
      match psi with
      | FAtom n vs => Wide.FAtom (Name.Orig (inl n)) (embVS vs)
      | FConj a b => Wide.FConj (embF a) (embF b)
      | FDisj a b => Wide.FDisj (embF a) (embF b)
      | FNeg a => Wide.FNeg (embF a)
      | FVarCmp x o y => Wide.FVarCmp x o y
      end.

    Module SOpw := SetOps Package Wide.Package PackageSet Wide.PackageSet.
    Module SOdw := SetOps DependencyElt Wide.DependencyElt DependencyRel
      Wide.DependencyRel.

    (* An instance of Variable Formula, read in the core's names. *)
    Definition embedInst (I : Inst) : Wide.Inst :=
      Wide.MkInst (SOpw.map embedPkg (inst_real I))
        (SOdw.map (fun e => (embedPkg (fst e), embF (snd e))) (inst_deps I))
        (fun x => toWY (inst_dom I x)) (embedPkg (inst_root I)).

    Definition embedW (I : AsReduction.Inst) : W.Inst :=
      (embedInst (fst I), snd I).

    Definition embedRes (S : AsReduction.Resolution) :
        W.Resolution :=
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
    Definition carried (J : Wide.Inst) (n : Name.t) : bool :=
      Wide.PackageSet.exists_ (fun q => nameEqb (fst q) n && synth q)
        (Wide.inst_real J).

    Definition recogPkg (J : Wide.Inst) (q : Wide.Package.t) :
        option Package.t :=
      if carried J (fst q) then None else tryInvPkg q.

    Module SOwp := SetOps Wide.Package Package Wide.PackageSet PackageSet.
    Definition recogSet (J : Wide.Inst) (S : Wide.PackageSet.t) :
        PackageSet.t :=
      SOwp.filterMap (recogPkg J) S.

    Definition origV (w : Version.t) : bool :=
      match w with Version.Orig (inl _) => true | _ => false end.

    Module SOwv := SetOps FC.Reduction.VersionOT V Wide.VSet VSet.
    Definition unembVS (ws : Wide.VSet.t) : VSet.t :=
      SOwv.filterMap (fun w =>
          match w with Version.Orig (inl v) => Some v | _ => None end) ws.

    Fixpoint unembF (J : Wide.Inst) (psi : Wide.Formula) : option Formula :=
      match psi with
      | Wide.FAtom (Name.Orig (inl n)) ws =>
          if negb (carried J (Name.Orig (inl n))) && Wide.VSet.for_all origV ws
          then Some (FAtom n (unembVS ws)) else None
      | Wide.FAtom _ _ => None
      | Wide.FVarCmp x o y =>
          if carried J (Name.Orig (inr x)) then None else Some (FVarCmp x o y)
      | Wide.FConj a b =>
          match unembF J a, unembF J b with
          | Some a', Some b' => Some (FConj a' b')
          | _, _ => None
          end
      | Wide.FDisj a b =>
          match unembF J a, unembF J b with
          | Some a', Some b' => Some (FDisj a' b')
          | _, _ => None
          end
      | Wide.FNeg a => option_map FNeg (unembF J a)
      end.

    Definition recogDep (J : Wide.Inst) (e : Wide.DependencyElt.t) :
        option DependencyElt.t :=
      match recogPkg J (fst e), unembF J (snd e) with
      | Some p, Some psi => Some (p, psi)
      | _, _ => None
      end.

    Module SOwd := SetOps Wide.DependencyElt DependencyElt Wide.DependencyRel
      DependencyRel.
    Definition recogDeps (J : Wide.Inst) : DependencyRel.t :=
      SOwd.filterMap (recogDep J) (Wide.inst_deps J).

    Definition assignPkgsR (J : Wide.Inst) (sigma : X.t -> Y.t) :
        FC.PackageSet.t :=
      List.fold_right (fun x acc =>
          if carried J (Name.Orig (inr x)) then acc
          else FC.PackageSet.add (inr x, inr (sigma x)) acc)
        FC.PackageSet.empty X.enum.

    Definition liftModelR (J : Wide.Inst) (S0 : PackageSet.t)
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

    Module SOwc := SetOps Wide.Package Reduced.Package Wide.PackageSet
      Reduced.PackageSet.
    Module SOcw := SetOps Reduced.Package Wide.Package Reduced.PackageSet
      Wide.PackageSet.

    (* The reduction's encode on what J recognises, the identity on what it
       carries. *)
    Definition encodeW (J : W.Inst) (S : W.Resolution) :
        Reduced.PackageSet.t :=
      Reduced.PackageSet.union (SOwc.map toCore (fst S))
        (encR (domV (fst J)) (recogSet (fst J) (Wide.inst_real (fst J)))
           (recogDeps (fst J))
           (liftModelR (fst J) (recogSet (fst J) (fst S)) (snd S))).

    Definition dropped (J : Wide.Inst) (q : Reduced.Package.t) : bool :=
      synth q && negb (carried J (fst q)).

    (* The reduction's decode drops every synthetic package of a recognised
       name, and reads the assignment off those; every other core package
       maps to itself. *)
    Definition decodeW (J : W.Inst) (S' : Reduced.PackageSet.t) :
        W.Resolution :=
      (SOcw.filterMap (fun q =>
           if dropped (fst J) q then None else Some (fromCore q)) S',
       assignment (snd J) (domV (fst J))
         (Reduced.PackageSet.filter (dropped (fst J)) S')).

    (* The codec on the reduction's output. *)
    Lemma synth_embedPkg : forall p, synth (embedPkg p) = false.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma carried_embed : forall I n, carried (embedInst I) n = false.
    Proof.
      intros I n; unfold carried; cbn [Wide.inst_real embedInst].
      destruct (Wide.PackageSet.exists_ _ _) eqn:E; [| reflexivity].
      apply Wide.PackageSet.exists_spec' in E; destruct E as [q [Hq Hf]].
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
      - intros [w [Hw E]]; apply SOvw.mem_map in Hw.
        destruct Hw as [v' [Hv ->]].
        injection E as <-; exact Hv.
      - intro Hv; exists (Version.Orig (inl v)); split; [| reflexivity].
        apply SOvw.mem_map; exists v; auto.
    Qed.

    Lemma origV_embVS : forall vs, Wide.VSet.for_all origV (embVS vs) = true.
    Proof.
      intro vs; apply Wide.VSet.for_all_spec'; intros w Hw.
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
      unfold recogDeps; cbn [Wide.inst_deps embedInst].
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
        (forall x, Y_x x = Y_x' x) ->
        liftFormula Y_x psi = liftFormula Y_x' psi.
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
      cbn [Wide.inst_real embedInst]; rewrite recogSet_embed.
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
      - apply Wide.PackageSet.ext; intro q.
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
        Wide.Satisfies (SOpw.map embedPkg S) sigma (embF psi) <->
        Satisfies S sigma psi.
    Proof.
      intros S sigma psi;
        induction psi as [n vs | a IHa b IHb | a IHa b IHb | a IHa | x o y];
        cbn [embF Wide.Satisfies Satisfies].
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
        Wide.IsResolution (embedInst I) (SOpw.map embedPkg S) sigma <->
        IsResolution I S sigma.
    Proof.
      intros [R D Y_x r] S sigma; unfold embedInst;
        cbn [inst_real inst_deps inst_dom inst_root].
      assert (HS : forall p,
                 Wide.PackageSet.In (embedPkg p) (SOpw.map embedPkg S)
                 <-> PackageSet.In p S).
      { intro p; rewrite SOpw.mem_map; split;
          [intros [p' [Hp E]]; apply embedPkg_inj in E; subst; exact Hp
          | intro Hp; exists p; auto]. }
      assert (HR : forall p,
                 Wide.PackageSet.In (embedPkg p) (SOpw.map embedPkg R)
                 <-> PackageSet.In p R).
      { intro p; rewrite SOpw.mem_map; split;
          [intros [p' [Hp E]]; apply embedPkg_inj in E; subst; exact Hp
          | intro Hp; exists p; auto]. }
      split; intros [Hsub Hroot Hclo Huniq Hs]; constructor;
        cbn [Wide.inst_real Wide.inst_deps Wide.inst_dom Wide.inst_root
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
        Wide.IsResolution (embedInst I) S sigma ->
        S = SOpw.map embedPkg (recogSet (embedInst I) S).
    Proof.
      intros I S sigma [Hsub _ _ _ _]; apply Wide.PackageSet.ext; intro q.
      rewrite SOpw.mem_map; split.
      - intro Hq; assert (H := Hsub q Hq); cbn [Wide.inst_real embedInst] in H.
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
  End Codec.

  Module K := Signatures.Carrying Reduced.AsCalculus AsReduction AsLift
    Codec.

  Module Lift <: K.IsCarryingLift.
    Import Codec.

    (* The codec on reduction outputs: the normal form, read in W, is sound
       and complete for the reduction of the instance. *)
    Theorem embedW_normalForm_correct : forall I,
        AsReduction.SoundnessHyp I ->
        K.Sound (embedW (AsLift.normalForm I)) (AsReduction.reduce I) /\
        K.Complete (embedW (AsLift.normalForm I)) (AsReduction.reduce I).
    Proof.
      intros [I y0] Hne; split.
      - intros [SW sigma] H; unfold W.IsResolution in H.
        cbn [fst snd embedW AsLift.normalForm] in H.
        rewrite (embed_res_shape _ _ _ H) in H |- *.
        change (SOpw.map embedPkg _, sigma) with
          (embedRes (recogSet (embedInst (Lifting.normalForm I y0)) SW, sigma)).
        change (embedInst (Lifting.normalForm I y0), y0) with
          (embedW (AsLift.normalForm (I, y0))).
        rewrite encodeW_embedW; unfold AsReduction.encode; cbn [fst snd].
        apply embed_resolution in H.
        unfold AsReduction.reduce; cbn [fst].
        rewrite <- (reduce_normalForm I y0).
        exact (variable_formula_completeness _ _ _ H).
      - intros S' H; unfold W.IsResolution.
        destruct (decodeW_embedW (AsLift.normalForm (I, y0)) S') as [E1 E2].
        destruct (decodeW (embedW (AsLift.normalForm (I, y0))) S')
          as [SW sigma].
        cbn [fst snd] in E1, E2 |- *; subst SW.
        cbn [fst embedW AsLift.normalForm].
        apply embed_resolution.
        unfold AsReduction.decode in E2; cbn [fst snd] in E2.
        unfold AsReduction.reduce in H; cbn [fst] in H.
        rewrite <- (reduce_normalForm I y0) in H.
        assert (Hs := variable_formula_soundness y0 (Lifting.normalForm I y0)
                        Hne S' H).
        destruct Hs as [Hsub Hroot Hclo Huniq Hs]; constructor; auto.
        + intros p Hp psi Hd; apply (sat_sigma_ext _ _ _ psi
            (fun x => eq_sym (E2 x))), (Hclo p Hp psi Hd).
        + intro x; rewrite E2; apply Hs.
    Qed.

    (* The lift recognises a core instance whole, when reducing Variable
       Formula's lift of it, rooted at the core's root read back, gives it
       back, and otherwise carries every package and edge as it is. *)
    Definition pkgEqb (a b : Reduced.Package.t) : bool :=
      match Reduced.Package.compare a b with Eq => true | _ => false end.

    Definition instEqb (A B : Reduced.Inst) : bool :=
      Reduced.PackageSet.equal (Reduced.inst_real A) (Reduced.inst_real B) &&
      Reduced.DependencyRel.equal (Reduced.inst_deps A) (Reduced.inst_deps B) &&
      pkgEqb (Reduced.inst_root A) (Reduced.inst_root B).

    Module SOvc := SetOps FC.Reduction.VersionOT FC.Reduction.VersionOT
      Reduced.VSet Wide.VSet.
    Definition toWV (ws : Reduced.VSet.t) : Wide.VSet.t :=
      SOvc.map (fun w => w) ws.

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

    Module SOnw := SetOps FC.Reduction.NameOT Wide.Package NS Wide.PackageSet.
    Module SOnd := SetOps FC.Reduction.NameOT Wide.DependencyElt NS
      Wide.DependencyRel.
    Module SOdd' := SetOps Reduced.DependencyElt Wide.DependencyElt
      Reduced.DependencyRel Wide.DependencyRel.

    Definition carryAll (c : CarryInput) (I' : Reduced.Inst) :
        W.Inst :=
      let '(Y_x, y0) := c in
      (Wide.MkInst
         (Wide.PackageSet.union (SOcw.map fromCore (Reduced.inst_real I'))
            (SOnw.map (fun n => (n, Version.Bot)) (markerNames I')))
         (Wide.DependencyRel.union
            (SOdd'.map (fun e =>
                (fromCore (fst e),
                 Wide.FAtom (fst (snd e)) (toWV (snd (snd e)))))
               (Reduced.inst_deps I'))
            (SOnd.map
               (fun n => ((n, Version.Bot), Wide.FAtom n Wide.VSet.empty))
               (markerNames I')))
         (fun z => toWY (Y_x z)) (fromCore (Reduced.inst_root I')), y0).

    (* Every value set is non-empty: Round-Trip asks for it, as the thesis
       does. *)
    Definition hasValues (Y_x : X.t -> YSet.t) : bool :=
      List.forallb (fun z => negb (YSet.is_empty (Y_x z))) X.enum.

    (* A carried instance never reads a variable, so an empty value set may
       be given a value. *)
    Definition fillDom (Y_x : X.t -> YSet.t) (y0 : Y.t) (z : X.t) : YSet.t :=
      if YSet.is_empty (Y_x z) then YSet.singleton y0 else Y_x z.

    Definition lift (c : CarryInput) (I' : Reduced.Inst) :
        W.Inst :=
      let '(Y_x, y0) := c in
      let carried := carryAll (fillDom Y_x y0, y0) I' in
      match tryInvPkg (Reduced.inst_root I') with
      | Some r =>
          if hasValues Y_x &&
             instEqb (AsReduction.reduce (AsLift.lift (Y_x, y0, r) I')) I'
          then embedW (AsLift.lift (Y_x, y0, r) I') else carried
      | None => carried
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

    Lemma mem_toWV : forall ws w,
        Wide.VSet.In w (toWV ws) <-> Reduced.VSet.In w ws.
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

    Lemma mem_allNames : forall I' n,
        NS.In n (allNames I') <->
        (exists w, Reduced.PackageSet.In (n, w) (Reduced.inst_real I')) \/
        (exists w h, Reduced.DependencyRel.In ((n, w), h)
                       (Reduced.inst_deps I')) \/
        (exists q ws, Reduced.DependencyRel.In (q, (n, ws))
                        (Reduced.inst_deps I')) \/
        (exists x, n = Name.Orig (inr x)).
    Proof.
      intros I' n; unfold allNames.
      rewrite !NS.union_spec, SOpn.mem_map, !SOdn.mem_map, NS.mem_ofList,
        List.in_map_iff.
      split.
      - intros [[[a w] [Hq ->]] | [[[[a w] h] [He ->]] |
                [[[q [a ws]] [He ->]] | [x [<- _]]]]].
        + left; exists w; exact Hq.
        + right; left; exists w, h; exact He.
        + right; right; left; exists q, ws; exact He.
        + right; right; right; exists x; reflexivity.
      - intros [[w Hq] | [[w [h He]] | [[q [ws He]] | [x ->]]]].
        + left; exists (n, w); split; [exact Hq | reflexivity].
        + right; left; exists ((n, w), h); split; [exact He | reflexivity].
        + right; right; left; exists (q, (n, ws)); split;
            [exact He | reflexivity].
        + right; right; right; exists x; split;
            [reflexivity | apply X.enum_complete].
    Qed.

    Section CarryAll.
      Variables (Y_x : X.t -> YSet.t) (y0 : Y.t) (I' : Reduced.Inst).
      Let J := fst (carryAll (Y_x, y0) I').

      Lemma mem_carry_real : forall q,
          Wide.PackageSet.In q (Wide.inst_real J) <->
          Reduced.PackageSet.In q (Reduced.inst_real I') \/
          exists n, NS.In n (markerNames I') /\ q = (n, Version.Bot).
      Proof.
        intro q; subst J; cbn [carryAll fst Wide.inst_real].
        rewrite Wide.PackageSet.union_spec, SOcw.mem_map, SOnw.mem_map.
        split.
        - intros [[q' [H ->]] | [n [H ->]]];
            [left; exact H | right; exists n; auto].
        - intros [H | [n [H ->]]];
            [left; exists q; auto | right; exists n; auto].
      Qed.

      Lemma mem_carry_deps : forall q psi,
          Wide.DependencyRel.In (q, psi) (Wide.inst_deps J) <->
          (exists n ws, Reduced.DependencyRel.In (q, (n, ws))
                          (Reduced.inst_deps I') /\
                        psi = Wide.FAtom n (toWV ws)) \/
          exists n, NS.In n (markerNames I') /\ q = (n, Version.Bot) /\
                    psi = Wide.FAtom n Wide.VSet.empty.
      Proof.
        intros q psi; subst J; cbn [carryAll fst Wide.inst_deps].
        rewrite Wide.DependencyRel.union_spec, SOdd'.mem_map, SOnd.mem_map.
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
        intros n Hn; unfold carried; apply Wide.PackageSet.exists_spec'.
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

      Lemma carried_real : forall q, Wide.PackageSet.In q (Wide.inst_real J) ->
          carried J (fst q) = true.
      Proof.
        intros q Hq; apply carried_carry; apply mem_carry_real in Hq.
        destruct Hq as [Hq | [n [Hn ->]]]; [exact (allNames_real _ _ Hq) |].
        apply mem_markerNames in Hn; exact (proj1 Hn).
      Qed.

      Lemma recogSet_carry : forall S,
          Wide.PackageSet.Subset S (Wide.inst_real J) ->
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
          Wide.PackageSet.Subset S (Wide.inst_real J) ->
          forall q, Reduced.PackageSet.In q
                      (encodeW (carryAll (Y_x, y0) I') (S, sigma)) <->
                    Wide.PackageSet.In q S.
      Proof.
        intros S sigma Hsub q; unfold encodeW; fold J; cbn [fst snd].
        rewrite (recogSet_carry S Hsub),
          (recogSet_carry (Wide.inst_real J) (fun _ h => h)), recogDeps_carry.
        unfold liftModelR; rewrite assignPkgsR_carry.
        rewrite Reduced.PackageSet.union_spec, SOwc.mem_map; split.
        - intros [[q' [H ->]] | H]; [exact H | destruct (encR_nil _ _ H)].
        - intro H; left; exists q; auto.
      Qed.

      Lemma markers_unchosen : forall S sigma n,
          Wide.IsResolution J S sigma -> NS.In n (markerNames I') ->
          ~ Wide.PackageSet.In (n, Version.Bot) S.
      Proof.
        intros S sigma n [_ _ Hclo _ _] Hn H.
        assert (Hd : Wide.DependencyRel.In ((n, Version.Bot),
                       Wide.FAtom n Wide.VSet.empty) (Wide.inst_deps J))
          by (apply mem_carry_deps; right; exists n; auto).
        destruct (Hclo _ H _ Hd) as [w [Hw _]].
        exact (Wide.VSet.empty_spec Hw).
      Qed.

      Theorem carry_sound : K.Sound (carryAll (Y_x, y0) I') I'.
      Proof.
        intros [S sigma] H; unfold W.IsResolution in H.
        cbn [fst snd] in H; fold J in H.
        assert (Hsub := Wide.res_subset _ _ _ H).
        assert (HE := encodeW_carry S sigma Hsub).
        assert (Hreal : forall q, Wide.PackageSet.In q S ->
                   Reduced.PackageSet.In q (Reduced.inst_real I')).
        { intros q Hq; destruct (proj1 (mem_carry_real q) (Hsub q Hq))
            as [Hr | [n [Hn ->]]]; [exact Hr |].
          destruct (markers_unchosen S sigma n H Hn Hq). }
        destruct H as [_ Hroot Hclo Huniq _]; constructor.
        - intros q Hq; apply HE in Hq; exact (Hreal q Hq).
        - apply HE; exact Hroot.
        - intros q Hq n ws Hd; apply HE in Hq.
          assert (Hd' : Wide.DependencyRel.In (q, Wide.FAtom n (toWV ws))
                          (Wide.inst_deps J))
            by (apply mem_carry_deps; left; exists n, ws; auto).
          destruct (Hclo q Hq _ Hd') as [w [Hw Hn]].
          exists w; split; [apply mem_toWV; exact Hw | apply HE; exact Hn].
        - intros n v v' Hv Hv'; apply HE in Hv, Hv'.
          exact (Huniq n v v' Hv Hv').
      Qed.

      Theorem carry_complete : (forall z, exists y, YSet.In y (Y_x z)) ->
          K.Complete (carryAll (Y_x, y0) I') I'.
      Proof.
        intros Hne S' H.
        assert (Hkeep : forall q, Reduced.PackageSet.In q
                          (Reduced.inst_real I') -> dropped J q = false).
        { intros q Hq; unfold dropped.
          assert (Hc : carried J (fst q) = true).
          { apply carried_carry, allNames_real; exact Hq. }
          rewrite Hc, Bool.andb_false_r; reflexivity. }
        assert (Hsub := Reduced.res_subset _ _ H).
        assert (HD : forall q, Wide.PackageSet.In q (fst (decodeW
                       (carryAll (Y_x, y0) I') S')) <->
                     Reduced.PackageSet.In q S').
        { intro q; unfold decodeW; fold J; cbn [fst].
          rewrite SOcw.mem_filterMap; split.
          - intros [q' [Hq E]]; rewrite (Hkeep q' (Hsub q' Hq)) in E.
            injection E as <-; exact Hq.
          - intro Hq; exists q; split; [exact Hq |].
            rewrite (Hkeep q (Hsub q Hq)); reflexivity. }
        unfold W.IsResolution; fold J.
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
          subst J; cbn [carryAll fst Wide.inst_dom].
          apply mem_toWY; unfold assignment.
          destruct (YSet.min_elt (assignCand _ z)) as [y |] eqn:E1.
          + exfalso; apply YSet.min_elt_spec1, mem_assignCand in E1.
            apply Reduced.PackageSet.filter_spec' in E1.
            destruct E1 as [Hq Hd].
            pose proof (eq_trans (eq_sym (Hkeep _ (Hsub _ Hq))) Hd) as F.
            discriminate F.
          + unfold domV; cbn [carryAll fst Wide.inst_dom]; rewrite fromWY_toWY.
            destruct (YSet.min_elt (Y_x z)) as [y |] eqn:E2;
              [exact (YSet.min_elt_spec1 E2) |].
            destruct (Hne z) as [y Hy]; destruct (YSet.min_elt_spec3 E2 Hy).
      Qed.
    End CarryAll.

    (* Variable Formula's Round-Trip, which holds with no hypothesis. *)
    Lemma lift_reduce : forall I,
        AsLift.lift (AsLift.liftInput I) (AsReduction.reduce I) =
        AsLift.normalForm I.
    Proof.
      intro I; exact (f_equal (fun J => (J, snd I))
        (Lifting.variable_formula_lift_round_trip (fst I) (snd I))).
    Qed.

    Lemma liftInput_lift : forall x I',
        AsLift.liftInput (AsLift.lift x I') = x.
    Proof. intros [[Y_x y0] r] I'; reflexivity. Qed.

    Lemma lift_fixed : forall x I',
        AsReduction.reduce (AsLift.lift x I') = I' ->
        AsLift.normalForm (AsLift.lift x I') = AsLift.lift x I'.
    Proof.
      intros x I' E.
      assert (H := lift_reduce (AsLift.lift x I')).
      rewrite liftInput_lift, E in H; symmetry; exact H.
    Qed.

    Lemma hasValues_spec : forall Y_x, hasValues Y_x = true <->
        forall z, exists y, YSet.In y (Y_x z).
    Proof.
      intro Y_x; unfold hasValues; rewrite List.forallb_forall; split.
      - intros H z; specialize (H z (X.enum_complete z)).
        apply Bool.negb_true_iff in H.
        destruct (YSet.choose (Y_x z)) as [y |] eqn:E;
          [exists y; exact (YSet.choose_spec1 E) |].
        apply YSet.choose_spec2, YSet.is_empty_spec in E; congruence.
      - intros H z _; apply Bool.negb_true_iff.
        destruct (YSet.is_empty (Y_x z)) eqn:E; [| reflexivity].
        apply YSet.is_empty_spec in E; destruct (H z) as [y Hy].
        destruct (E y Hy).
    Qed.

    Lemma fillDom_values : forall Y_x y0 z,
        exists y, YSet.In y (fillDom Y_x y0 z).
    Proof.
      intros Y_x y0 z; unfold fillDom.
      destruct (YSet.is_empty (Y_x z)) eqn:E.
      - exists y0; apply YSet.singleton_spec; reflexivity.
      - destruct (YSet.choose (Y_x z)) as [y |] eqn:Ec;
          [exists y; exact (YSet.choose_spec1 Ec) |].
        apply YSet.choose_spec2, YSet.is_empty_spec in Ec; congruence.
    Qed.

    (* The root is read off the core's root through tryInvPkg, which undoes
       the reduction's root embedding (tryInvPkg_embed). *)
    Theorem lift_round_trip : forall I, AsLift.RoundTripHyp I ->
        lift (carryInput I) (AsReduction.reduce I) =
        embedW (AsLift.normalForm I).
    Proof.
      intros [I y0] Hne; unfold lift, carryInput; cbn [fst snd].
      change (Reduced.inst_root (AsReduction.reduce (I, y0)))
        with (embedPkg (inst_root I)).
      rewrite tryInvPkg_embed.
      assert (E : AsLift.lift (inst_dom I, y0, inst_root I)
                    (AsReduction.reduce (I, y0)) = AsLift.normalForm (I, y0))
        by exact (lift_reduce (I, y0)).
      assert (Hv : hasValues (inst_dom I) = true)
        by exact (proj2 (hasValues_spec _) Hne).
      assert (Er : AsReduction.reduce (AsLift.normalForm (I, y0)) =
                   AsReduction.reduce (I, y0))
        by exact (reduce_normalForm I y0).
      rewrite Hv, E, Er, instEqb_refl; reflexivity.
    Qed.

    (* Correct on every core instance, with no hypothesis. *)
    Theorem lift_correct : forall c I',
        Reduced.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros [Y_x y0] I' _; unfold lift.
      assert (Hc : K.Sound (carryAll (fillDom Y_x y0, y0) I') I' /\
                   K.Complete (carryAll (fillDom Y_x y0, y0) I') I')
        by (split; [apply carry_sound |
                    apply carry_complete; apply fillDom_values]).
      destruct (tryInvPkg (Reduced.inst_root I')) as [r |]; [| exact Hc].
      destruct (hasValues Y_x) eqn:Eh; [| exact Hc]; cbn [andb].
      destruct (instEqb (AsReduction.reduce (AsLift.lift (Y_x, y0, r) I')) I')
        eqn:Eq; [| exact Hc].
      apply instEqb_true in Eq.
      rewrite <- (lift_fixed _ _ Eq).
      remember (AsLift.lift (Y_x, y0, r) I') as J0 eqn:EJ.
      assert (Hne : AsReduction.SoundnessHyp J0)
        by (subst J0; exact (proj1 (hasValues_spec _) Eh)).
      rewrite <- Eq; exact (embedW_normalForm_correct J0 Hne).
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryVariableFormula.

Module NatCarry :=
  CarryVariableFormula Nat_as_OT Nat_as_OT BoolFinite Nat_as_OT.

(* The lift on the reduction's output and on a core instance it never
   produces.  The resolutions on both sides and the codec between them are
   checked in test/theories/CarryVariableFormulaExamples.v. *)
Module Examples.
  Import NatCarry VF VF.Reduction Codec Lift.

  Definition o (n v : nat) : Reduced.Package.t :=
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
    instEqb (AsReduction.reduce (AsLift.lift (x0 (0, 0)) Ca)) Ca = true.
  Proof. reflexivity. Qed.
  Example a_lift :
    Wide.DependencyRel.equal (Wide.inst_deps (fst (Lift.lift c0 Ca)))
      (Wide.inst_deps (fst (embedW (AsLift.normalForm Ia)))) = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  It is not a reduction
     output (no (n, Bot)), so the lift carries it. *)
  Definition Cb : Reduced.Inst :=
    Reduced.MkInst (Reduced.PackageSet.ofList [o 1 10; o 2 20])
      (Reduced.DependencyRel.singleton
         (o 1 10, (Name.Orig (inl 2),
                   Reduced.VSet.singleton (Version.Orig (inl 20)))))
      (o 1 10).
  Example b_carried :
    instEqb (AsReduction.reduce (AsLift.lift (x0 (1, 10)) Cb)) Cb = false.
  Proof. reflexivity. Qed.
End Examples.
