From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core PackageFormula.

(* The carrying variant, for Package Formula.  The lift goes into Package
   Formula over the reduction's own names and versions, which name every
   core package, so a pattern the lift does not recognise can stay as it
   is.  Decode and encode are the reduction's own on the disjunct names
   and absent versions the lift recognises, and the identity on the
   rest. *)
Module CarryPackageFormula (N V : UsualOrderedType).
  Module PF := PackageFormula N V.
  Import PF.Reduction.
  Module C := PF.Reduction.Reduced.
  Module W := PackageFormula PF.Reduction.NameOT PF.Reduction.VersionOT.

  (* W's packages are the core's, so the bijection is the identity. *)
  Definition toCore (p : W.Package.t) : C.Package.t := p.
  Definition fromCore (q : C.Package.t) : W.Package.t := q.

  Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
  Proof. reflexivity. Qed.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
  Proof. reflexivity. Qed.

  (* An instance of Package Formula, read in the wider names. *)
  Definition embedPkgW (p : PF.Package.t) : W.Package.t := embedPkg p.

  Module SOvw := SetOps V VersionOT PF.VSet W.VSet.
  Definition embedVSW (vs : PF.VSet.t) : W.VSet.t := SOvw.map Version.Orig vs.

  Fixpoint embedF (psi : PF.Formula) : W.Formula :=
    match psi with
    | PF.FAtom n vs => W.FAtom (Name.Orig n) (embedVSW vs)
    | PF.FConj a b => W.FConj (embedF a) (embedF b)
    | PF.FDisj a b => W.FDisj (embedF a) (embedF b)
    | PF.FNeg a => W.FNeg (embedF a)
    end.

  Module SOp := SetOps PF.Package W.Package PF.PackageSet W.PackageSet.
  Module SOd := SetOps PF.DependencyElt W.DependencyElt PF.DependencyRel
    W.DependencyRel.

  Definition embedW (I : PF.Inst) : W.Inst :=
    W.MkInst (SOp.map embedPkgW (PF.inst_real I))
      (SOd.map (fun '(p, psi) => (embedPkgW p, embedF psi)) (PF.inst_deps I))
      (embedPkgW (PF.inst_root I)).

  (* A formula of W read back in Package Formula, when it names only
     original names and versions. *)
  Definition isOrigV (w : Version.t) : bool :=
    match w with Version.Orig _ => true | _ => false end.

  Module SOwv := SetOps VersionOT V W.VSet PF.VSet.
  Definition origVS (ws : W.VSet.t) : option PF.VSet.t :=
    if W.VSet.for_all isOrigV ws
    then Some (SOwv.filterMap (fun w =>
                 match w with Version.Orig v => Some v | _ => None end) ws)
    else None.

  Fixpoint fromWF (psi : W.Formula) : option PF.Formula :=
    match psi with
    | W.FAtom (Name.Orig n) ws =>
        match origVS ws with Some vs => Some (PF.FAtom n vs) | None => None end
    | W.FAtom (Name.Disjunct _) _ => None
    | W.FConj a b =>
        match fromWF a, fromWF b with
        | Some a', Some b' => Some (PF.FConj a' b') | _, _ => None
        end
    | W.FDisj a b =>
        match fromWF a, fromWF b with
        | Some a', Some b' => Some (PF.FDisj a' b') | _, _ => None
        end
    | W.FNeg a =>
        match fromWF a with Some a' => Some (PF.FNeg a') | None => None end
    end.

  Module SOwo := SetOps W.Package PF.Package W.PackageSet PF.PackageSet.
  Definition origPart (S : W.PackageSet.t) : PF.PackageSet.t :=
    SOwo.filterMap tryInvPkg S.

  Definition nameEqb (n m : Name.t) : bool :=
    match Name.compare n m with Eq => true | _ => false end.

  Definition wNames (J : W.Inst) : W.Source.NSet.t :=
    W.Reduction.instNames (W.inst_real J) (W.inst_deps J).

  (* Recognised: a disjunct name that one of J's formulas, read back,
     gives rise to; an original name of J whose absent package J does not
     carry. *)
  Definition recDisj (J : W.Inst) (chis : list PF.Formula) : bool :=
    W.DependencyRel.exists_ (fun '(p, psi) =>
        match fromWF psi with
        | Some a => C.PackageSet.exists_
                      (fun q => nameEqb (fst q) (Name.Disjunct chis))
                      (arisingPkgs (toCore p) a)
        | None => false
        end) (W.inst_deps J).

  Definition padded (J : W.Inst) (m : N.t) : bool :=
    W.Source.NSet.mem (Name.Orig m) (wNames J) &&
    negb (W.PackageSet.mem (Name.Orig m, Version.Bot) (W.inst_real J)).

  Module SOe := SetOps W.Package C.Package W.PackageSet C.PackageSet.
  Module SOwd := SetOps W.DependencyElt C.Package W.DependencyRel
    C.PackageSet.
  Module SOwn := SetOps NameOT C.Package W.Source.NSet C.PackageSet.

  (* The reduction's encode on what J recognises: the witnesses of the
     disjunctions of J's formulas that read back, at chosen packages, and
     the absent package of each recognised name the resolution lacks.
     Chosen packages map to themselves. *)
  Definition witnessesW (J : W.Inst) (S : W.PackageSet.t) : C.PackageSet.t :=
    SOwd.unionMap (fun '(p, psi) =>
        if W.PackageSet.mem p S then
          match fromWF psi with
          | Some a => witnessSet (origPart S) a
          | None => C.PackageSet.empty
          end
        else C.PackageSet.empty) (W.inst_deps J).

  Definition paddingW (J : W.Inst) (S : W.PackageSet.t) : C.PackageSet.t :=
    SOwn.filterMap (fun n =>
        match n with
        | Name.Orig m =>
            if W.PackageSet.mem (Name.Orig m, Version.Bot) (W.inst_real J)
            then None else Some (Name.Orig m, Version.Bot)
        | Name.Disjunct _ => None
        end) (W.Source.absentIn S (wNames J)).

  Definition encodeW (J : W.Inst) (S : W.PackageSet.t) : C.PackageSet.t :=
    C.PackageSet.union (SOe.map toCore S)
      (C.PackageSet.union (witnessesW J S) (paddingW J S)).

  Module SOd' := SetOps C.Package W.Package C.PackageSet W.PackageSet.

  (* The reduction's decode drops the packages of recognised disjunct
     names and recognised absent packages; every other core package maps
     to itself. *)
  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) : W.PackageSet.t :=
    SOd'.filterMap (fun q =>
        match q with
        | (Name.Disjunct chis, _) =>
            if recDisj J chis then None else Some (fromCore q)
        | (Name.Orig m, Version.Bot) =>
            if padded J m then None else Some (fromCore q)
        | _ => Some (fromCore q)
        end) S'.

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S, W.IsResolution J S -> C.IsResolution I' (encodeW J S).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' -> W.IsResolution J (decodeW J S').

  (* The lift takes only what the reduction erases, here nothing: the
     root it reads off the core. *)
  Definition CarryInput := unit.
  Definition carryInput (_ : PF.Inst) : CarryInput := tt.

  Definition Liftable (I' : C.Inst) : Prop :=
    exists J, Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : CarryInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, PF.AsLift.RoundTripHyp I ->
        lift (carryInput I) (PF.AsReduction.reduce I) =
        embedW (PF.AsLift.normalForm I).

    Parameter StructuralHyp : CarryInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        PF.AsReduction.SoundnessHyp I -> PF.AsReduction.CompletenessHyp I ->
        PF.AsLift.RoundTripHyp I ->
        StructuralHyp (carryInput I) (PF.AsReduction.reduce I).

    Parameter lift_correct : forall c I', Liftable I' ->
        StructuralHyp c I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsCarryingLift.

  (* The codec on the reduction's output.  The normal form splits
     conjunctions and pushes negations inward; a negated conjunction
     becomes a disjunction of negations with the same disjunct name. *)
  Definition negTail (b : PF.Formula) : PF.Formula :=
    match b with
    | PF.FConj b1 b2 => Lifting.unspine (PF.FNeg b1) (negSpine b2)
    | _ => PF.FNeg b
    end.

  Lemma unspine_negSpine : forall b c,
      Lifting.unspine c (negSpine b) = PF.FDisj c (negTail b).
  Proof. intros b c; destruct b; reflexivity. Qed.

  Lemma negTail_conj : forall b1 b2,
      negTail (PF.FConj b1 b2) = PF.FDisj (PF.FNeg b1) (negTail b2).
  Proof. intros b1 b2; exact (unspine_negSpine b2 (PF.FNeg b1)). Qed.

  Lemma spine_negTail : forall b, spine (negTail b) = negSpine b.
  Proof.
    intro b; induction b as [m vs | b1 _ b2 IH | b1 _ b2 _ | b1 _];
      try reflexivity.
    rewrite negTail_conj; cbn [spine negSpine]; rewrite IH; reflexivity.
  Qed.

  Lemma arisingDisj_negTail : forall b n i,
      arisingDisj n i (negTail b) = arisingConjNeg n i b.
  Proof.
    intro b; induction b as [m vs | b1 _ b2 IH | b1 _ b2 _ | b1 _];
      intros n i; try reflexivity.
    rewrite negTail_conj; cbn [arisingDisj arisingConjNeg arisingPkgs].
    rewrite IH; reflexivity.
  Qed.

  Lemma takenDisj_negTail : forall S b,
      takenDisj S (negTail b) = takenConjNeg S b.
  Proof.
    intros S b; induction b as [m vs | b1 _ b2 IH | b1 _ b2 _ | b1 _];
      try reflexivity.
    rewrite negTail_conj, takenDisj_disj_eq, IH, takenConjNeg_conj_eq.
    change (PF.satisfiesb S (PF.FNeg b1)) with (negb (PF.satisfiesb S b1)).
    change (witnessSet S (PF.FNeg b1)) with (witnessSetNeg S b1).
    destruct (PF.satisfiesb S b1); reflexivity.
  Qed.

  Lemma fnames_negTail : forall b, fnames (negTail b) = fnames b.
  Proof.
    intro b; induction b as [m vs | b1 _ b2 IH | b1 _ b2 _ | b1 _];
      try reflexivity.
    rewrite negTail_conj; cbn [fnames]; rewrite IH; reflexivity.
  Qed.

  Lemma arisingNeg_conj : forall p a b,
      arisingNeg p (PF.FConj a b) =
      arisingPkgs p (Lifting.unspine (PF.FNeg a) (negSpine b)).
  Proof.
    intros p a b; rewrite unspine_negSpine; cbn [arisingPkgs arisingNeg].
    rewrite spine_negTail, arisingDisj_negTail; reflexivity.
  Qed.

  Lemma witnessSetNeg_conj : forall S a b,
      witnessSetNeg S (PF.FConj a b) =
      witnessSet S (Lifting.unspine (PF.FNeg a) (negSpine b)).
  Proof.
    intros S a b; rewrite unspine_negSpine, witnessSet_disj_eq,
      witnessSetNeg_conj_eq, takenDisj_disj_eq, takenConjNeg_conj_eq,
      spine_negTail, takenDisj_negTail.
    change (PF.satisfiesb S (PF.FNeg a)) with (negb (PF.satisfiesb S a)).
    change (witnessSet S (PF.FNeg a)) with (witnessSetNeg S a).
    destruct (PF.satisfiesb S a); reflexivity.
  Qed.

  Lemma fnames_conj : forall a b,
      fnames (Lifting.unspine (PF.FNeg a) (negSpine b)) =
      fnames (PF.FConj a b).
  Proof.
    intros a b; rewrite unspine_negSpine; cbn [fnames].
    rewrite fnames_negTail; reflexivity.
  Qed.

  (* What a formula gives rise to is what its normal form's atoms give
     rise to, for any measure that follows the formula's shape. *)
  Lemma atoms_gen : forall Vq (M Mn : PF.Formula -> Prop),
      (forall a b, M (PF.FConj a b) <-> M a \/ M b) ->
      (forall a, M (PF.FNeg a) <-> Mn a) ->
      (forall m vs, Mn (PF.FAtom m vs) <->
         M (PF.FNeg (PF.FAtom m (PF.VSet.inter (Vq m) vs)))) ->
      (forall a b, Mn (PF.FConj a b) <->
         M (Lifting.unspine (PF.FNeg a) (negSpine b))) ->
      (forall a b, Mn (PF.FDisj a b) <-> Mn a \/ Mn b) ->
      (forall a, Mn (PF.FNeg a) <-> M a) ->
      forall psi,
        (M psi <-> exists a,
           PF.PackageFormulaSet.In a (Lifting.atoms Vq psi) /\ M a) /\
        (Mn psi <-> exists a,
           PF.PackageFormulaSet.In a (Lifting.atomsNeg Vq psi) /\ M a).
  Proof.
    intros Vq M Mn HC HN HnA HnC HnD HnN psi.
    assert (Hs : forall b, (exists a, PF.PackageFormulaSet.In a
                   (PF.PackageFormulaSet.singleton b) /\ M a) <-> M b).
    { intro b; split.
      - intros [a [Ha HM]]; apply PF.PackageFormulaSet.singleton_spec in Ha.
        rewrite Ha in HM; exact HM.
      - intro HM; exists b; split; [| exact HM].
        apply PF.PackageFormulaSet.singleton_spec; reflexivity. }
    assert (Hu : forall s t,
               (exists a, PF.PackageFormulaSet.In a
                  (PF.PackageFormulaSet.union s t) /\ M a) <->
               (exists a, PF.PackageFormulaSet.In a s /\ M a) \/
               (exists a, PF.PackageFormulaSet.In a t /\ M a)).
    { intros s t; split.
      - intros [a [Ha HM]]; apply PF.PackageFormulaSet.union_spec in Ha.
        destruct Ha as [Ha | Ha]; [left | right]; exists a; auto.
      - intros [[a [Ha HM]] | [a [Ha HM]]]; exists a; split; auto;
          apply PF.PackageFormulaSet.union_spec; auto. }
    induction psi as [m vs | a [IHa1 IHa2] b [IHb1 IHb2]
                     | a [IHa1 IHa2] b [IHb1 IHb2] | a [IHa1 IHa2]];
      cbn [Lifting.atoms Lifting.atomsNeg]; split.
    - rewrite Hs; reflexivity.
    - rewrite Hs; exact (HnA m vs).
    - rewrite HC, Hu, <- IHa1, <- IHb1; reflexivity.
    - rewrite Hs; apply HnC.
    - rewrite Hs; reflexivity.
    - rewrite HnD, Hu, <- IHa2, <- IHb2; reflexivity.
    - rewrite HN; exact IHa2.
    - rewrite HnN; exact IHa1.
  Qed.

  Lemma arising_atoms : forall Vq p psi y,
      C.PackageSet.In y (arisingPkgs p psi) <->
      exists a, PF.PackageFormulaSet.In a (Lifting.atoms Vq psi) /\
        C.PackageSet.In y (arisingPkgs p a).
  Proof.
    intros Vq p psi y.
    refine (proj1 (atoms_gen Vq
      (fun f => C.PackageSet.In y (arisingPkgs p f))
      (fun f => C.PackageSet.In y (arisingNeg p f)) _ _ _ _ _ _ psi));
      intros; try (rewrite <- arisingNeg_conj; reflexivity);
      cbn [arisingPkgs arisingNeg];
      rewrite ?C.PackageSet.union_spec; reflexivity.
  Qed.

  Lemma witness_atoms : forall Vq S psi y,
      C.PackageSet.In y (witnessSet S psi) <->
      exists a, PF.PackageFormulaSet.In a (Lifting.atoms Vq psi) /\
        C.PackageSet.In y (witnessSet S a).
  Proof.
    intros Vq S psi y.
    refine (proj1 (atoms_gen Vq
      (fun f => C.PackageSet.In y (witnessSet S f))
      (fun f => C.PackageSet.In y (witnessSetNeg S f)) _ _ _ _ _ _ psi));
      intros; try (rewrite <- witnessSetNeg_conj; reflexivity);
      cbn [witnessSet witnessSetNeg];
      rewrite ?C.PackageSet.union_spec; reflexivity.
  Qed.

  Lemma fnames_atoms : forall Vq psi m,
      NSet.In m (fnames psi) <->
      exists a, PF.PackageFormulaSet.In a (Lifting.atoms Vq psi) /\
        NSet.In m (fnames a).
  Proof.
    intros Vq psi m.
    refine (proj1 (atoms_gen Vq
      (fun f => NSet.In m (fnames f)) (fun f => NSet.In m (fnames f))
      _ _ _ _ _ _ psi));
      intros; try (rewrite fnames_conj; reflexivity);
      cbn [fnames]; rewrite ?NSet.union_spec; reflexivity.
  Qed.

  Lemma mem_nfDeps : forall I p a,
      PF.DependencyRel.In (p, a) (PF.inst_deps (Lifting.normalForm I)) <->
      exists psi, PF.DependencyRel.In (p, psi) (PF.inst_deps I) /\
        PF.PackageFormulaSet.In a
          (Lifting.atoms (PF.Source.versions (PF.inst_real I)) psi).
  Proof.
    intros I p a; unfold Lifting.normalForm; cbn [PF.inst_deps].
    rewrite Lifting.SOda.mem_unionMap; split.
    - intros [[q psi] [Hd Ha]]; cbn beta iota in Ha; unfold PF.depEdges in Ha.
      apply PF.SOfd.mem_map in Ha; destruct Ha as [b [Hb E]].
      injection E as -> ->; exists psi; auto.
    - intros [psi [Hd Ha]]; exists (p, psi); split; [exact Hd |].
      cbn beta iota; unfold PF.depEdges; apply PF.SOfd.mem_map.
      exists a; auto.
  Qed.

  Lemma instNames_nf : forall I m,
      NSet.In m (instNames (PF.inst_real (Lifting.normalForm I))
                   (PF.inst_deps (Lifting.normalForm I))) <->
      NSet.In m (instNames (PF.inst_real I) (PF.inst_deps I)).
  Proof.
    intros I m; rewrite !mem_instNames, !mem_depNames.
    cbn [Lifting.normalForm PF.inst_real]; split.
    - intros [H | [p [a [Hd Hm]]]]; [left; exact H | right].
      apply mem_nfDeps in Hd; destruct Hd as [psi [Hd Ha]].
      exists p, psi; split; [exact Hd |].
      apply (fnames_atoms (PF.Source.versions (PF.inst_real I))).
      exists a; auto.
    - intros [H | [p [psi [Hd Hm]]]]; [left; exact H | right].
      apply (fnames_atoms (PF.Source.versions (PF.inst_real I))) in Hm.
      destruct Hm as [a [Ha Hm]]; exists p, a; split; [| exact Hm].
      apply mem_nfDeps; exists psi; auto.
  Qed.

  (* The embedding, read back. *)
  Lemma mem_embedVSW : forall vs w,
      W.VSet.In w (embedVSW vs) <->
      exists v, PF.VSet.In v vs /\ w = Version.Orig v.
  Proof. intros vs w; unfold embedVSW; apply SOvw.mem_map. Qed.

  Lemma origVS_embed : forall vs, origVS (embedVSW vs) = Some vs.
  Proof.
    intro vs; unfold origVS.
    replace (W.VSet.for_all isOrigV (embedVSW vs)) with true.
    - f_equal; apply PF.VSet.ext; intro v; rewrite SOwv.mem_filterMap.
      split.
      + intros [w [Hw E]]; apply mem_embedVSW in Hw.
        destruct Hw as [u [Hu ->]]; injection E as ->; exact Hu.
      + intro Hv; exists (Version.Orig v); split; [| reflexivity].
        apply mem_embedVSW; exists v; auto.
    - symmetry; apply W.VSet.for_all_spec'; intros w Hw.
      apply mem_embedVSW in Hw; destruct Hw as [u [_ ->]]; reflexivity.
  Qed.

  Lemma fromWF_embedF : forall psi, fromWF (embedF psi) = Some psi.
  Proof.
    intro psi; induction psi as [m vs | a IHa b IHb | a IHa b IHb | a IHa];
      cbn [embedF fromWF].
    - rewrite origVS_embed; reflexivity.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa; reflexivity.
  Qed.

  Lemma mem_fnamesW : forall psi n,
      W.Source.NSet.In n (W.Reduction.fnames (embedF psi)) <->
      exists m, n = Name.Orig m /\ NSet.In m (fnames psi).
  Proof.
    intro psi; induction psi as [m vs | a IHa b IHb | a IHa b IHb | a IHa];
      intro n; cbn [embedF W.Reduction.fnames fnames].
    - rewrite W.Source.NSet.singleton_spec; split.
      + intro E; exists m; split; [exact E |].
        apply NSet.singleton_spec; reflexivity.
      + intros [m' [E Hm]]; apply NSet.singleton_spec in Hm.
        rewrite E, Hm; reflexivity.
    - rewrite W.Source.NSet.union_spec, IHa, IHb; split.
      + intros [[m [E H]] | [m [E H]]]; exists m; split; auto;
          apply NSet.union_spec; auto.
      + intros [m [E H]]; apply NSet.union_spec in H.
        destruct H; [left | right]; exists m; auto.
    - rewrite W.Source.NSet.union_spec, IHa, IHb; split.
      + intros [[m [E H]] | [m [E H]]]; exists m; split; auto;
          apply NSet.union_spec; auto.
      + intros [m [E H]]; apply NSet.union_spec in H.
        destruct H; [left | right]; exists m; auto.
    - exact (IHa n).
  Qed.

  Lemma embedPkg_inj : forall p q : PF.Package.t,
      embedPkgW p = embedPkgW q -> p = q.
  Proof. exact embedPkg_injective. Qed.

  Lemma mem_embedReal : forall I p,
      W.PackageSet.In p (W.inst_real (embedW I)) <->
      exists q, PF.PackageSet.In q (PF.inst_real I) /\ p = embedPkgW q.
  Proof. intros I p; unfold embedW; cbn [W.inst_real]; apply SOp.mem_map. Qed.

  Lemma mem_embedDeps : forall I p psi,
      W.DependencyRel.In (p, psi) (W.inst_deps (embedW I)) <->
      exists q a, PF.DependencyRel.In (q, a) (PF.inst_deps I) /\
        p = embedPkgW q /\ psi = embedF a.
  Proof.
    intros I p psi; unfold embedW; cbn [W.inst_deps]; rewrite SOd.mem_map.
    split.
    - intros [[q a] [Hd E]]; injection E as -> ->; exists q, a; auto.
    - intros [q [a [Hd [-> ->]]]]; exists (q, a); auto.
  Qed.

  Lemma mem_wNames_embed : forall I n,
      W.Source.NSet.In n (wNames (embedW I)) <->
      exists m, n = Name.Orig m /\
        NSet.In m (instNames (PF.inst_real I) (PF.inst_deps I)).
  Proof.
    intros I n; unfold wNames.
    rewrite W.Reduction.mem_instNames, W.Reduction.mem_depNames.
    split.
    - intros [[u Hu] | [p [psi [Hd Hn]]]].
      + apply mem_embedReal in Hu; destruct Hu as [[m v] [Hq E]].
        injection E as -> _; exists m; split; [reflexivity |].
        apply mem_instNames; left; exists v; exact Hq.
      + apply mem_embedDeps in Hd; destruct Hd as [q [a [Hd [_ ->]]]].
        apply mem_fnamesW in Hn; destruct Hn as [m [-> Hm]].
        exists m; split; [reflexivity |].
        apply mem_instNames; right; apply mem_depNames.
        exists q, a; auto.
    - intros [m [-> Hm]]; apply mem_instNames in Hm.
      destruct Hm as [[v Hv] | Hm].
      + left; exists (Version.Orig v); apply mem_embedReal.
        exists (m, v); auto.
      + right; apply mem_depNames in Hm; destruct Hm as [q [a [Hd Hm]]].
        exists (embedPkgW q), (embedF a); split.
        * apply mem_embedDeps; exists q, a; auto.
        * apply mem_fnamesW; exists m; auto.
  Qed.

  Lemma embed_no_bot : forall I m,
      ~ W.PackageSet.In (Name.Orig m, Version.Bot) (W.inst_real (embedW I)).
  Proof.
    intros I m H; apply mem_embedReal in H; destruct H as [[n v] [_ E]].
    discriminate E.
  Qed.

  Lemma mem_embedSet : forall T p,
      W.PackageSet.In (embedPkgW p) (SOp.map embedPkgW T) <->
      PF.PackageSet.In p T.
  Proof. intros T p; apply SOp.mem_map_inj, embedPkg_inj. Qed.

  Lemma origPart_embed : forall T, origPart (SOp.map embedPkgW T) = T.
  Proof.
    intro T; apply PF.PackageSet.ext; intro p; unfold origPart.
    rewrite (SOwo.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    apply mem_embedSet.
  Qed.

  Lemma mem_encodeW : forall J S y,
      C.PackageSet.In y (encodeW J S) <->
      W.PackageSet.In y S \/
      (exists p psi a, W.DependencyRel.In (p, psi) (W.inst_deps J) /\
         W.PackageSet.In p S /\ fromWF psi = Some a /\
         C.PackageSet.In y (witnessSet (origPart S) a)) \/
      (exists m, W.Source.NSet.In (Name.Orig m) (wNames J) /\
         (forall u, ~ W.PackageSet.In (Name.Orig m, u) S) /\
         ~ W.PackageSet.In (Name.Orig m, Version.Bot) (W.inst_real J) /\
         y = (Name.Orig m, Version.Bot)).
  Proof.
    intros J S y; unfold encodeW.
    rewrite !C.PackageSet.union_spec, SOe.mem_map.
    unfold witnessesW, paddingW; rewrite SOwd.mem_unionMap, SOwn.mem_filterMap.
    split.
    - intros [[p [Hp ->]] | [[[p psi] [Hd Hy]] | [n [Hn Hf]]]].
      + left; exact Hp.
      + right; left; cbn beta iota in Hy.
        destruct (W.PackageSet.mem p S) eqn:Hp;
          [| destruct (C.PackageSet.empty_spec Hy)].
        destruct (fromWF psi) as [a |] eqn:Ha;
          [| destruct (C.PackageSet.empty_spec Hy)].
        exists p, psi, a; split; [exact Hd |].
        split; [apply W.PackageSet.mem_spec; exact Hp |]; auto.
      + right; right; apply W.Source.mem_absentIn in Hn.
        destruct Hn as [Hn Hnone].
        destruct n as [m | chis]; [| discriminate Hf].
        destruct (W.PackageSet.mem (Name.Orig m, Version.Bot) (W.inst_real J))
          eqn:Hb; [discriminate Hf |].
        injection Hf as <-; exists m; split; [exact Hn |].
        split; [exact Hnone |]; split; [| reflexivity].
        intro H; apply W.PackageSet.mem_spec in H; congruence.
    - intros [Hp | [[p [psi [a [Hd [Hp [Ha Hy]]]]]]
                  | [m [Hn [Hnone [Hb ->]]]]]].
      + left; exists y; split; [exact Hp | reflexivity].
      + right; left; exists (p, psi); split; [exact Hd |]; cbn beta iota.
        apply W.PackageSet.mem_spec in Hp; rewrite Hp, Ha; exact Hy.
      + right; right; exists (Name.Orig m); split;
          [apply W.Source.mem_absentIn; auto |].
        destruct (W.PackageSet.mem (Name.Orig m, Version.Bot) (W.inst_real J))
          eqn:E; [| reflexivity].
        apply W.PackageSet.mem_spec in E; contradiction.
  Qed.

  (* On the reduction's output, encode at the embedded normal form is the
     reduction's encode at I, and decode is its decode, embedded. *)
  Theorem encodeW_embedW : forall I (T : PF.PackageSet.t),
      encodeW (embedW (Lifting.normalForm I)) (SOp.map embedPkgW T) =
      coreResolution I T.
  Proof.
    intros I T; apply C.PackageSet.ext; intro y.
    rewrite mem_encodeW, mem_coreResolution, origPart_embed; split.
    - intros [Hy | [[p [psi [a [Hd [Hp [Ha Hy]]]]]] | [m [Hn [Hnone [_ ->]]]]]].
      + left; apply SOp.mem_map in Hy; destruct Hy as [q [Hq ->]].
        exists q; auto.
      + right; left; apply mem_embedDeps in Hd.
        destruct Hd as [q [b [Hd [-> ->]]]].
        rewrite fromWF_embedF in Ha; injection Ha as <-.
        apply mem_nfDeps in Hd; destruct Hd as [psi [Hd Hb]].
        exists q, psi; split; [exact Hd |].
        split; [apply mem_embedSet; exact Hp |].
        apply (witness_atoms (PF.Source.versions (PF.inst_real I))).
        exists b; auto.
      + right; right; apply mem_wNames_embed in Hn.
        destruct Hn as [m' [E Hm]]; injection E as <-.
        exists m; split; [apply instNames_nf; exact Hm |].
        split; [reflexivity |]; split; [| reflexivity].
        intros u Hu; apply (Hnone (Version.Orig u)).
        apply (mem_embedSet T (m, u)); exact Hu.
    - intros [[q [Hq ->]] | [[q [psi [Hd [Hq Hy]]]] | [m [Hm [_ [Hnone ->]]]]]].
      + left; apply SOp.mem_map; exists q; auto.
      + right; left.
        apply (witness_atoms (PF.Source.versions (PF.inst_real I))) in Hy.
        destruct Hy as [b [Hb Hy]].
        exists (embedPkgW q), (embedF b), b; split.
        * apply mem_embedDeps; exists q, b; split; [| auto].
          apply mem_nfDeps; exists psi; auto.
        * split; [apply mem_embedSet; exact Hq |].
          split; [apply fromWF_embedF | exact Hy].
      + right; right; exists m; split.
        * apply mem_wNames_embed; exists m; split; [reflexivity |].
          apply instNames_nf; exact Hm.
        * split; [| split; [apply embed_no_bot | reflexivity]].
          intros u Hu; apply SOp.mem_map in Hu.
          destruct Hu as [[n v] [Hq E]]; unfold embedPkgW, embedPkg in E.
          injection E as -> E; subst u; exact (Hnone v Hq).
  Qed.

  Lemma recDisj_spec : forall J chis,
      recDisj J chis = true <->
      exists p psi a q, W.DependencyRel.In (p, psi) (W.inst_deps J) /\
        fromWF psi = Some a /\
        C.PackageSet.In q (arisingPkgs (toCore p) a) /\
        fst q = Name.Disjunct chis.
  Proof.
    intros J chis; unfold recDisj; rewrite W.DependencyRel.exists_spec'.
    split.
    - intros [[p psi] [Hd H]]; cbn beta iota in H.
      destruct (fromWF psi) as [a |] eqn:Ha; [| discriminate H].
      apply C.PackageSet.exists_spec' in H; destruct H as [q [Hq E]].
      unfold nameEqb in E; destruct (Name.compare (fst q) (Name.Disjunct chis))
        eqn:Ec; try discriminate E.
      apply Name.compare_eq_iff in Ec; exists p, psi, a, q; auto.
    - intros [p [psi [a [q [Hd [Ha [Hq E]]]]]]]; exists (p, psi).
      split; [exact Hd |]; cbn beta iota; rewrite Ha.
      apply C.PackageSet.exists_spec'; exists q; split; [exact Hq |].
      unfold nameEqb; rewrite E.
      replace (Name.compare (Name.Disjunct chis) (Name.Disjunct chis))
        with Eq by (symmetry; apply Name.compare_eq_iff; reflexivity).
      reflexivity.
  Qed.

  Theorem decodeW_embedW : forall I (U : C.PackageSet.t),
      C.PackageSet.Subset U (C.inst_real (reduce I)) ->
      decodeW (embedW (Lifting.normalForm I)) U =
      SOp.map embedPkgW (packageFormulaResolution U).
  Proof.
    intros I U Hsub; apply W.PackageSet.ext; intro y.
    unfold decodeW; rewrite SOd'.mem_filterMap, SOp.mem_map; split.
    - intros [q [Hq Hf]]; pose proof (Hsub _ Hq) as HR.
      unfold reduce in HR; cbn [C.inst_real] in HR.
      apply mem_reduceReal in HR.
      destruct HR as [[p [_ ->]] | [[p [psi [Hd Hp]]] | [m [Hm [_ ->]]]]].
      + destruct p as [m v]; cbn in Hf; injection Hf as <-.
        exists (m, v); split; [| reflexivity].
        apply mem_packageFormulaResolution; exact Hq.
      + exfalso; destruct q as [n v].
        destruct (proj1 (arisingPkgs_name_classify_aux psi) _ _ _ Hp)
          as [chis Ec]; subst n.
        assert (Hr : recDisj (embedW (Lifting.normalForm I)) chis = true).
        { apply recDisj_spec.
          apply (arising_atoms (PF.Source.versions (PF.inst_real I))) in Hp.
          destruct Hp as [a [Ha Hp]].
          exists (embedPkgW p), (embedF a), a, (Name.Disjunct chis, v).
          split; [apply mem_embedDeps; exists p, a; split; [| auto] |].
          - apply mem_nfDeps; exists psi; auto.
          - split; [apply fromWF_embedF |]; split; [exact Hp | reflexivity]. }
        rewrite Hr in Hf; discriminate Hf.
      + exfalso.
        assert (Hp : padded (embedW (Lifting.normalForm I)) m = true).
        { unfold padded; apply andb_true_iff; split.
          - apply W.Source.NSet.mem_spec, mem_wNames_embed.
            exists m; split; [reflexivity |]; apply instNames_nf; exact Hm.
          - apply negb_true_iff, Bool.not_true_iff_false; intro H.
            apply W.PackageSet.mem_spec in H; exact (embed_no_bot _ _ H). }
        cbn beta iota in Hf; rewrite Hp in Hf; discriminate Hf.
    - intros [p [Hp ->]]; apply mem_packageFormulaResolution in Hp.
      exists (embedPkg p); split; [exact Hp |].
      destruct p as [m v]; reflexivity.
  Qed.

  (* So the embedded normal form is itself correct for the reduction's
     output: the type can be instantiated. *)
  Lemma sat_embed : forall T psi,
      W.Satisfies (SOp.map embedPkgW T) (embedF psi) <-> PF.Satisfies T psi.
  Proof.
    intros T psi;
      induction psi as [m vs | a IHa b IHb | a IHa b IHb | a IHa];
      cbn [embedF W.Satisfies PF.Satisfies].
    - split.
      + intros [w [Hw Hm]]; apply mem_embedVSW in Hw.
        destruct Hw as [v [Hv ->]]; exists v; split; [exact Hv |].
        apply (mem_embedSet T (m, v)); exact Hm.
      + intros [v [Hv Hm]]; exists (Version.Orig v); split;
          [apply mem_embedVSW; exists v; auto |].
        apply (mem_embedSet T (m, v)); exact Hm.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa, IHb; reflexivity.
    - rewrite IHa; reflexivity.
  Qed.

  Lemma mem_origPart : forall S p,
      PF.PackageSet.In p (origPart S) <-> W.PackageSet.In (embedPkgW p) S.
  Proof.
    intros S p; unfold origPart.
    exact (SOwo.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
             tryInvPkg_some S p).
  Qed.

  Lemma subset_embed : forall I S,
      W.PackageSet.Subset S (W.inst_real (embedW I)) ->
      S = SOp.map embedPkgW (origPart S).
  Proof.
    intros I S Hs; apply W.PackageSet.ext; intro p; split.
    - intro Hp; destruct (proj1 (mem_embedReal I p) (Hs _ Hp))
        as [q [_ ->]].
      apply mem_embedSet, mem_origPart; exact Hp.
    - intro Hp; apply SOp.mem_map in Hp; destruct Hp as [q [Hq ->]].
      apply mem_origPart; exact Hq.
  Qed.

  Lemma res_embed : forall I T,
      W.IsResolution (embedW I) (SOp.map embedPkgW T) <->
      PF.IsResolution I T.
  Proof.
    intros I T; split; intros [Hs Hr Hc Hu]; constructor.
    - intros p Hp; apply mem_embedSet in Hp.
      destruct (proj1 (mem_embedReal I _) (Hs _ Hp)) as [q [Hq E]].
      apply embedPkg_inj in E; subst q; exact Hq.
    - apply mem_embedSet; exact Hr.
    - intros p Hp psi Hd; apply sat_embed.
      apply (Hc (embedPkgW p)); [apply mem_embedSet; exact Hp |].
      apply mem_embedDeps; exists p, psi; auto.
    - intros n v v' Hv Hv'.
      apply (mem_embedSet T (n, v)) in Hv.
      apply (mem_embedSet T (n, v')) in Hv'.
      assert (E : Version.Orig v = Version.Orig v') by exact (Hu _ _ _ Hv Hv').
      injection E as ->; reflexivity.
    - intros p Hp; apply SOp.mem_map in Hp; destruct Hp as [q [Hq ->]].
      apply mem_embedReal; exists q; split; [exact (Hs _ Hq) | reflexivity].
    - apply mem_embedSet; exact Hr.
    - intros p Hp psi Hd; apply mem_embedDeps in Hd.
      destruct Hd as [q [a [Hd [-> ->]]]]; apply sat_embed.
      apply mem_embedSet in Hp; exact (Hc q Hp a Hd).
    - intros n v v' Hv Hv'.
      apply SOp.mem_map in Hv; destruct Hv as [[a b] [Hb E]].
      apply SOp.mem_map in Hv'; destruct Hv' as [[a' b'] [Hb' E']].
      unfold embedPkgW, embedPkg in E, E'.
      injection E as -> ->; injection E' as <- ->.
      rewrite (Hu a b b' Hb Hb'); reflexivity.
  Qed.

  Theorem embedW_correct : forall I,
      Sound (embedW (Lifting.normalForm I)) (reduce I) /\
      Complete (embedW (Lifting.normalForm I)) (reduce I).
  Proof.
    intro I; split.
    - intros S HS.
      assert (E := subset_embed _ _ (W.res_subset _ _ HS)).
      rewrite E in HS |- *; rewrite encodeW_embedW.
      apply PF.package_formula_completeness.
      apply (PF.AsLift.lift_resolutions I _ Logic.I).
      apply res_embed; exact HS.
    - intros S' HS'.
      rewrite (decodeW_embedW I S' (C.res_subset _ _ HS')).
      apply res_embed, (PF.AsLift.lift_resolutions I _ Logic.I).
      exact (package_formula_soundness I S' HS').
  Qed.
End CarryPackageFormula.

Module NatCarryPF := CarryPackageFormula Nat_as_OT Nat_as_OT.
