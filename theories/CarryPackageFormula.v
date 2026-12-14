From Stdlib Require Import Orders OrdersEx List Bool PeanoNat Lia.
From PackageCalculus Require Import Prelude Core PackageFormula.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Package Formula's lift.  W is Package Formula over the
   reduction's own names and versions, which name every core package, so
   a pattern the lift does not recognise can stay as it is.  Decode and
   encode are the reduction's own on the disjunct names and absent
   versions the lift recognises, and the identity on the rest. *)
Module CarryPackageFormula (N V : UsualOrderedType).
  Module PF := PackageFormula N V.
  Module C := PF.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus PF.AsReduction.
    Import PF.Reduction.
    Module Wide :=
      PackageFormula PF.Reduction.ReducedN_OT PF.Reduction.ReducedV_OT.
    Module W := Wide.AsReduction.

    (* The lift takes only what the reduction erases, here nothing: the
       root it reads off the core. *)
    Definition CarryInput := unit.
    Definition carryInput (_ : PF.Inst) : CarryInput := tt.

    (* W's packages are the core's, so the bijection is the identity. *)
    Definition toCore (p : Wide.Package.t) : C.Package.t := p.
    Definition fromCore (q : C.Package.t) : Wide.Package.t := q.

    Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
    Proof. reflexivity. Qed.

    Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
    Proof. reflexivity. Qed.

    (* An instance of Package Formula, read in the wider names. *)
    Definition embedPkgW (p : PF.Package.t) : Wide.Package.t := embedPkg p.

    Module SOvw := SetOps V ReducedV_OT PF.VSet Wide.VSet.
    Definition embedVSW (vs : PF.VSet.t) : Wide.VSet.t :=
      SOvw.map ReducedV.Orig vs.

    Fixpoint embedF (psi : PF.Formula) : Wide.Formula :=
      match psi with
      | PF.FAtom n vs => Wide.FAtom (ReducedN.Orig n) (embedVSW vs)
      | PF.FConj a b => Wide.FConj (embedF a) (embedF b)
      | PF.FDisj a b => Wide.FDisj (embedF a) (embedF b)
      | PF.FNeg a => Wide.FNeg (embedF a)
      end.

    Module SOp := SetOps PF.Package Wide.Package PF.PackageSet Wide.PackageSet.
    Module SOd := SetOps PF.DependencyElt Wide.DependencyElt PF.DependencyRel
      Wide.DependencyRel.

    Definition embedW (I : PF.Inst) : Wide.Inst :=
      Wide.MkInst (SOp.map embedPkgW (PF.inst_real I))
        (SOd.map (fun '(p, psi) => (embedPkgW p, embedF psi)) (PF.inst_deps I))
        (embedPkgW (PF.inst_root I)).

    (* A formula of W read back in Package Formula, when it names only
       original names and versions. *)
    Definition isOrigV (w : ReducedV.t) : bool :=
      match w with ReducedV.Orig _ => true | _ => false end.

    Module SOwv := SetOps ReducedV_OT V Wide.VSet PF.VSet.
    Definition origVS (ws : Wide.VSet.t) : option PF.VSet.t :=
      if Wide.VSet.for_all isOrigV ws
      then Some (SOwv.filterMap (fun w =>
                   match w with ReducedV.Orig v => Some v | _ => None end) ws)
      else None.

    Fixpoint fromWF (psi : Wide.Formula) : option PF.Formula :=
      match psi with
      | Wide.FAtom (ReducedN.Orig n) ws =>
          match origVS ws with
          | Some vs => Some (PF.FAtom n vs)
          | None => None
          end
      | Wide.FAtom (ReducedN.Disjunct _) _ => None
      | Wide.FConj a b =>
          match fromWF a, fromWF b with
          | Some a', Some b' => Some (PF.FConj a' b') | _, _ => None
          end
      | Wide.FDisj a b =>
          match fromWF a, fromWF b with
          | Some a', Some b' => Some (PF.FDisj a' b') | _, _ => None
          end
      | Wide.FNeg a =>
          match fromWF a with Some a' => Some (PF.FNeg a') | None => None end
      end.

    Module SOwo := SetOps Wide.Package PF.Package Wide.PackageSet PF.PackageSet.
    Definition origPart (S : Wide.PackageSet.t) : PF.PackageSet.t :=
      SOwo.filterMap tryInvPkg S.

    Definition nameEqb (n m : ReducedN.t) : bool :=
      match ReducedN.compare n m with Eq => true | _ => false end.

    Definition wNames (J : Wide.Inst) : Wide.Source.NSet.t :=
      Wide.Reduction.instNames (Wide.inst_real J) (Wide.inst_deps J).

    (* Recognised: a disjunct name that one of J's formulas, read back,
       gives rise to; an original name of J whose absent package J does not
       carry. *)
    Definition recDisj (J : Wide.Inst) (chis : list PF.Formula) : bool :=
      Wide.DependencyRel.exists_ (fun '(p, psi) =>
          match fromWF psi with
          | Some a => C.PackageSet.exists_
                        (fun q => nameEqb (fst q) (ReducedN.Disjunct chis))
                        (arisingPkgs (toCore p) a)
          | None => false
          end) (Wide.inst_deps J).

    Definition padded (J : Wide.Inst) (m : N.t) : bool :=
      Wide.Source.NSet.mem (ReducedN.Orig m) (wNames J) &&
      negb (Wide.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
            (Wide.inst_real J)).

    Module SOe := SetOps Wide.Package C.Package Wide.PackageSet C.PackageSet.
    Module SOwd := SetOps Wide.DependencyElt C.Package Wide.DependencyRel
      C.PackageSet.
    Module SOwn := SetOps ReducedN_OT C.Package Wide.Source.NSet C.PackageSet.

    (* The reduction's encode on what J recognises: the witnesses of the
       disjunctions of J's formulas that read back, at chosen packages, and
       the absent package of each recognised name the resolution lacks.
       Chosen packages map to themselves. *)
    Definition witnessesW (J : Wide.Inst) (S : Wide.PackageSet.t) :
        C.PackageSet.t :=
      SOwd.unionMap (fun '(p, psi) =>
          if Wide.PackageSet.mem p S then
            match fromWF psi with
            | Some a => witnessSet (origPart S) a
            | None => C.PackageSet.empty
            end
          else C.PackageSet.empty) (Wide.inst_deps J).

    Definition paddingW (J : Wide.Inst) (S : Wide.PackageSet.t) :
        C.PackageSet.t :=
      SOwn.filterMap (fun n =>
          match n with
          | ReducedN.Orig m =>
              if Wide.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                   (Wide.inst_real J)
              then None else Some (ReducedN.Orig m, ReducedV.Bot)
          | ReducedN.Disjunct _ => None
          end) (Wide.Source.absentIn S (wNames J)).

    Definition encodeW (J : Wide.Inst) (S : Wide.PackageSet.t) :
        C.PackageSet.t :=
      C.PackageSet.union (SOe.map toCore S)
        (C.PackageSet.union (witnessesW J S) (paddingW J S)).

    Module SOd' := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.

    (* The reduction's decode drops the packages of recognised disjunct
       names and recognised absent packages; every other core package maps
       to itself. *)
    Definition decodeW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.PackageSet.t :=
      SOd'.filterMap (fun q =>
          match q with
          | (ReducedN.Disjunct chis, _) =>
              if recDisj J chis then None else Some (fromCore q)
          | (ReducedN.Orig m, ReducedV.Bot) =>
              if padded J m then None else Some (fromCore q)
          | _ => Some (fromCore q)
          end) S'.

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
        Wide.VSet.In w (embedVSW vs) <->
        exists v, PF.VSet.In v vs /\ w = ReducedV.Orig v.
    Proof. intros vs w; unfold embedVSW; apply SOvw.mem_map. Qed.

    Lemma origVS_embed : forall vs, origVS (embedVSW vs) = Some vs.
    Proof.
      intro vs; unfold origVS.
      replace (Wide.VSet.for_all isOrigV (embedVSW vs)) with true.
      - f_equal; apply PF.VSet.ext; intro v; rewrite SOwv.mem_filterMap.
        split.
        + intros [w [Hw E]]; apply mem_embedVSW in Hw.
          destruct Hw as [u [Hu ->]]; injection E as ->; exact Hu.
        + intro Hv; exists (ReducedV.Orig v); split; [| reflexivity].
          apply mem_embedVSW; exists v; auto.
      - symmetry; apply Wide.VSet.for_all_spec'; intros w Hw.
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
        Wide.Source.NSet.In n (Wide.Reduction.fnames (embedF psi)) <->
        exists m, n = ReducedN.Orig m /\ NSet.In m (fnames psi).
    Proof.
      intro psi; induction psi as [m vs | a IHa b IHb | a IHa b IHb | a IHa];
        intro n; cbn [embedF Wide.Reduction.fnames fnames].
      - rewrite Wide.Source.NSet.singleton_spec; split.
        + intro E; exists m; split; [exact E |].
          apply NSet.singleton_spec; reflexivity.
        + intros [m' [E Hm]]; apply NSet.singleton_spec in Hm.
          rewrite E, Hm; reflexivity.
      - rewrite Wide.Source.NSet.union_spec, IHa, IHb; split.
        + intros [[m [E H]] | [m [E H]]]; exists m; split; auto;
            apply NSet.union_spec; auto.
        + intros [m [E H]]; apply NSet.union_spec in H.
          destruct H; [left | right]; exists m; auto.
      - rewrite Wide.Source.NSet.union_spec, IHa, IHb; split.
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
        Wide.PackageSet.In p (Wide.inst_real (embedW I)) <->
        exists q, PF.PackageSet.In q (PF.inst_real I) /\ p = embedPkgW q.
    Proof.
      intros I p; unfold embedW; cbn [Wide.inst_real]; apply SOp.mem_map.
    Qed.

    Lemma mem_embedDeps : forall I p psi,
        Wide.DependencyRel.In (p, psi) (Wide.inst_deps (embedW I)) <->
        exists q a, PF.DependencyRel.In (q, a) (PF.inst_deps I) /\
          p = embedPkgW q /\ psi = embedF a.
    Proof.
      intros I p psi; unfold embedW; cbn [Wide.inst_deps]; rewrite SOd.mem_map.
      split.
      - intros [[q a] [Hd E]]; injection E as -> ->; exists q, a; auto.
      - intros [q [a [Hd [-> ->]]]]; exists (q, a); auto.
    Qed.

    Lemma mem_wNames_embed : forall I n,
        Wide.Source.NSet.In n (wNames (embedW I)) <->
        exists m, n = ReducedN.Orig m /\
          NSet.In m (instNames (PF.inst_real I) (PF.inst_deps I)).
    Proof.
      intros I n; unfold wNames.
      rewrite Wide.Reduction.mem_instNames, Wide.Reduction.mem_depNames.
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
        + left; exists (ReducedV.Orig v); apply mem_embedReal.
          exists (m, v); auto.
        + right; apply mem_depNames in Hm; destruct Hm as [q [a [Hd Hm]]].
          exists (embedPkgW q), (embedF a); split.
          * apply mem_embedDeps; exists q, a; auto.
          * apply mem_fnamesW; exists m; auto.
    Qed.

    Lemma embed_no_bot : forall I m,
        ~ Wide.PackageSet.In (ReducedN.Orig m, ReducedV.Bot)
          (Wide.inst_real (embedW I)).
    Proof.
      intros I m H; apply mem_embedReal in H; destruct H as [[n v] [_ E]].
      discriminate E.
    Qed.

    Lemma mem_embedSet : forall T p,
        Wide.PackageSet.In (embedPkgW p) (SOp.map embedPkgW T) <->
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
        Wide.PackageSet.In y S \/
        (exists p psi a, Wide.DependencyRel.In (p, psi) (Wide.inst_deps J) /\
           Wide.PackageSet.In p S /\ fromWF psi = Some a /\
           C.PackageSet.In y (witnessSet (origPart S) a)) \/
        (exists m, Wide.Source.NSet.In (ReducedN.Orig m) (wNames J) /\
           (forall u, ~ Wide.PackageSet.In (ReducedN.Orig m, u) S) /\
           ~ Wide.PackageSet.In (ReducedN.Orig m, ReducedV.Bot)
             (Wide.inst_real J) /\
           y = (ReducedN.Orig m, ReducedV.Bot)).
    Proof.
      intros J S y; unfold encodeW.
      rewrite !C.PackageSet.union_spec, SOe.mem_map.
      unfold witnessesW, paddingW.
      rewrite SOwd.mem_unionMap, SOwn.mem_filterMap.
      split.
      - intros [[p [Hp ->]] | [[[p psi] [Hd Hy]] | [n [Hn Hf]]]].
        + left; exact Hp.
        + right; left; cbn beta iota in Hy.
          destruct (Wide.PackageSet.mem p S) eqn:Hp;
            [| destruct (C.PackageSet.empty_spec Hy)].
          destruct (fromWF psi) as [a |] eqn:Ha;
            [| destruct (C.PackageSet.empty_spec Hy)].
          exists p, psi, a; split; [exact Hd |].
          split; [apply Wide.PackageSet.mem_spec; exact Hp |]; auto.
        + right; right; apply Wide.Source.mem_absentIn in Hn.
          destruct Hn as [Hn Hnone].
          destruct n as [m | chis]; [| discriminate Hf].
          destruct (Wide.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                      (Wide.inst_real J)) eqn:Hb; [discriminate Hf |].
          injection Hf as <-; exists m; split; [exact Hn |].
          split; [exact Hnone |]; split; [| reflexivity].
          intro H; apply Wide.PackageSet.mem_spec in H; congruence.
      - intros [Hp | [[p [psi [a [Hd [Hp [Ha Hy]]]]]]
                    | [m [Hn [Hnone [Hb ->]]]]]].
        + left; exists y; split; [exact Hp | reflexivity].
        + right; left; exists (p, psi); split; [exact Hd |]; cbn beta iota.
          apply Wide.PackageSet.mem_spec in Hp; rewrite Hp, Ha; exact Hy.
        + right; right; exists (ReducedN.Orig m); split;
            [apply Wide.Source.mem_absentIn; auto |].
          destruct (Wide.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                      (Wide.inst_real J)) eqn:E; [| reflexivity].
          apply Wide.PackageSet.mem_spec in E; contradiction.
    Qed.

    (* On the reduction's output, encode at the embedded normal form is the
       reduction's encode at I, and decode is its decode, embedded. *)
    Theorem encodeW_embedW : forall I (T : PF.PackageSet.t),
        encodeW (embedW (Lifting.normalForm I)) (SOp.map embedPkgW T) =
        coreResolution I T.
    Proof.
      intros I T; apply C.PackageSet.ext; intro y.
      rewrite mem_encodeW, mem_coreResolution, origPart_embed; split.
      - intros [Hy | [[p [psi [a [Hd [Hp [Ha Hy]]]]]] |
                      [m [Hn [Hnone [_ ->]]]]]].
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
          intros u Hu; apply (Hnone (ReducedV.Orig u)).
          apply (mem_embedSet T (m, u)); exact Hu.
      - intros [[q [Hq ->]] | [[q [psi [Hd [Hq Hy]]]] |
                                [m [Hm [_ [Hnone ->]]]]]].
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
        exists p psi a q, Wide.DependencyRel.In (p, psi) (Wide.inst_deps J) /\
          fromWF psi = Some a /\
          C.PackageSet.In q (arisingPkgs (toCore p) a) /\
          fst q = ReducedN.Disjunct chis.
    Proof.
      intros J chis; unfold recDisj; rewrite Wide.DependencyRel.exists_spec'.
      split.
      - intros [[p psi] [Hd H]]; cbn beta iota in H.
        destruct (fromWF psi) as [a |] eqn:Ha; [| discriminate H].
        apply C.PackageSet.exists_spec' in H; destruct H as [q [Hq E]].
        unfold nameEqb in E.
        destruct (ReducedN.compare (fst q) (ReducedN.Disjunct chis)) eqn:Ec;
          try discriminate E.
        apply ReducedN.compare_eq_iff in Ec; exists p, psi, a, q; auto.
      - intros [p [psi [a [q [Hd [Ha [Hq E]]]]]]]; exists (p, psi).
        split; [exact Hd |]; cbn beta iota; rewrite Ha.
        apply C.PackageSet.exists_spec'; exists q; split; [exact Hq |].
        unfold nameEqb; rewrite E.
        replace (ReducedN.compare (ReducedN.Disjunct chis)
                 (ReducedN.Disjunct chis))
          with Eq by (symmetry; apply ReducedN.compare_eq_iff; reflexivity).
        reflexivity.
    Qed.

    Theorem decodeW_embedW : forall I (U : C.PackageSet.t),
        C.PackageSet.Subset U (C.inst_real (reduce I)) ->
        decodeW (embedW (Lifting.normalForm I)) U =
        SOp.map embedPkgW (packageFormulaResolution U).
    Proof.
      intros I U Hsub; apply Wide.PackageSet.ext; intro y.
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
            exists (embedPkgW p), (embedF a), a, (ReducedN.Disjunct chis, v).
            split; [apply mem_embedDeps; exists p, a; split; [| auto] |].
            - apply mem_nfDeps; exists psi; auto.
            - split; [apply fromWF_embedF |]; split; [exact Hp | reflexivity]. }
          rewrite Hr in Hf; discriminate Hf.
        + exfalso.
          assert (Hp : padded (embedW (Lifting.normalForm I)) m = true).
          { unfold padded; apply andb_true_iff; split.
            - apply Wide.Source.NSet.mem_spec, mem_wNames_embed.
              exists m; split; [reflexivity |]; apply instNames_nf; exact Hm.
            - apply negb_true_iff, Bool.not_true_iff_false; intro H.
              apply Wide.PackageSet.mem_spec in H; exact (embed_no_bot _ _ H). }
          cbn beta iota in Hf; rewrite Hp in Hf; discriminate Hf.
      - intros [p [Hp ->]]; apply mem_packageFormulaResolution in Hp.
        exists (embedPkg p); split; [exact Hp |].
        destruct p as [m v]; reflexivity.
    Qed.

    Lemma mem_origPart : forall S p,
        PF.PackageSet.In p (origPart S) <->
        Wide.PackageSet.In (embedPkgW p) S.
    Proof.
      intros S p; unfold origPart.
      exact (SOwo.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some S p).
    Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus PF.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import PF.Reduction Codec.

    Definition RoundTripHyp (_ : PF.AsReduction.Inst) := True.
    Definition ResolutionsHyp (_ : PF.AsReduction.Inst)
        (_ : PF.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    (* Every name has the absent version, so the hypothesis on names
       without one holds vacuously. *)
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      Lifting.package_formula_lift_resolutions I S
        (fun m _ (H : PF.Absent.hasAbsent m = false) =>
           False_ind _ (Bool.diff_true_false H)).
    Definition lift_idempotent := Lifting.package_formula_lift_idempotent.

    (* By compare, not eq_dec, so that it computes on examples. *)
    Definition pkgEqb (a b : C.Package.t) : bool :=
      match C.Package.compare a b with Eq => true | _ => false end.

    Definition liftVq (R' : C.PackageSet.t) : N.t -> PF.VSet.t :=
      PF.Source.versions (Lifting.liftReal R').

    (* What a formula gives rise to does not depend on its depender. *)
    Definition p0 : C.Package.t := (ReducedN.Disjunct nil, ReducedV.Bot).
    Definition arisingOf (u : PF.Formula) : C.PackageSet.t := arisingPkgs p0 u.

    Definition unspineL (chis : list PF.Formula) : option PF.Formula :=
      match chis with c :: cs => Some (Lifting.unspine c cs) | nil => None end.

    Definition hasName (A : C.PackageSet.t) (n : ReducedN.t) : bool :=
      C.PackageSet.exists_ (fun y => nameEqb (fst y) n) A.

    Definition ownEdges (y : C.Package.t) (D : C.DependencyRel.t) :
        C.DependencyRel.t :=
      C.DependencyRel.filter (fun e => pkgEqb (fst e) y) D.

    (* A disjunct package's edges are those the reduction gives its
       alternative. *)
    Definition ownOK (Vq : N.t -> PF.VSet.t) (D' : C.DependencyRel.t)
        (y : C.Package.t) : bool :=
      match y with
      | (ReducedN.Disjunct chis, ReducedV.Idx i) =>
          match nth_error chis i with
          | Some chi =>
              C.DependencyRel.equal (ownEdges y D')
                (ownEdges y (encode Vq y chi))
          | None => false
          end
      | _ => false
      end.

    Definition isIdx (w : ReducedV.t) : bool :=
      match w with ReducedV.Idx _ => true | _ => false end.

    (* Name m's absent package has the reduction's shape: real, with no edge,
       no Idx version of m beside it, and not the root. *)
    Definition botRec (I' : C.Inst) (m : N.t) : bool :=
      let b := (ReducedN.Orig m, ReducedV.Bot) in
      C.PackageSet.mem b (C.inst_real I') &&
      negb (C.DependencyRel.exists_ (fun e => pkgEqb (fst e) b)
              (C.inst_deps I')) &&
      negb (C.PackageSet.exists_ (fun y => nameEqb (fst y) (ReducedN.Orig m) &&
                                           isIdx (snd y)) (C.inst_real I')) &&
      negb (pkgEqb (C.inst_root I') b).

    Definition idxSetEqb (n : ReducedN.t) (ws : C.VSet.t) : bool :=
      match n with
      | ReducedN.Disjunct chis => C.VSet.equal ws (idxSet (length chis))
      | ReducedN.Orig _ => true
      end.

    (* The disjunct name chis, and every name nested in its label, have the
       reduction's shape in I': its label's encoding gives rise to it, every
       package that encoding gives rise to is real with the reduction's
       edges, every edge into those names admits exactly their alternatives,
       every name of the label has a recognisable absent package, and the
       root is none of them. *)
    Definition agree (I' : C.Inst) (chis : list PF.Formula) : bool :=
      match unspineL chis with
      | None => false
      | Some u =>
          let A := arisingOf u in
          C.PackageSet.mem (ReducedN.Disjunct chis, ReducedV.Idx 0) A &&
          C.PackageSet.for_all (fun y =>
              C.PackageSet.mem y (C.inst_real I') &&
              ownOK (liftVq (C.inst_real I')) (C.inst_deps I') y) A &&
          C.DependencyRel.for_all (fun '(_, (n, ws)) =>
              negb (hasName A n) || idxSetEqb n ws) (C.inst_deps I') &&
          NSet.for_all (botRec I') (fnames u) &&
          negb (hasName A (fst (C.inst_root I')))
      end.

    Definition isOrigName (q : C.Package.t) : bool :=
      match fst q with ReducedN.Orig _ => true | ReducedN.Disjunct _ => false
        end.

    (* Recognised disjunct names: those an original package's edge into an
       agreeing name gives rise to. *)
    Definition dnName (I' : C.Inst) (n : ReducedN.t) : bool :=
      C.DependencyRel.exists_ (fun '(q, (n0, _)) =>
          match n0 with
          | ReducedN.Disjunct chis =>
              isOrigName q && agree I' chis &&
              match unspineL chis with
              | Some u => hasName (arisingOf u) n
              | None => false
              end
          | ReducedN.Orig _ => false
          end) (C.inst_deps I').

    Definition dropped (I' : C.Inst) (y : C.Package.t) : bool :=
      match fst y with
      | ReducedN.Disjunct _ => dnName I' (fst y)
      | ReducedN.Orig _ => false
      end.

    Module SOcw := SetOps ReducedV_OT ReducedV_OT C.VSet Wide.VSet.
    Definition toWVS (ws : C.VSet.t) : Wide.VSet.t := SOcw.map (fun w => w) ws.

    (* An edge into a recognised disjunct name reads its label; an edge that
       admits a recognised absent package says the name has no other
       version; every other edge is carried as it is. *)
    Definition liftFormula (I' : C.Inst) (h : C.Dependee.t) : Wide.Formula :=
      let '(n, ws) := h in
      match n with
      | ReducedN.Orig m =>
          if C.VSet.mem ReducedV.Bot ws && botRec I' m
          then embedF (PF.FNeg (PF.FAtom m
                 (PF.VSet.diff (liftVq (C.inst_real I') m)
                    (Lifting.decodeVS ws))))
          else Wide.FAtom n (toWVS ws)
      | ReducedN.Disjunct chis =>
          match dnName I' n, unspineL chis with
          | true, Some u => embedF u
          | _, _ => Wide.FAtom n (toWVS ws)
          end
      end.

    Module SOde := SetOps C.DependencyElt Wide.DependencyElt C.DependencyRel
      Wide.DependencyRel.
    Definition depsW (I' : C.Inst) : Wide.DependencyRel.t :=
      SOde.filterMap (fun '(q, h) =>
          if dropped I' q then None else Some (q, liftFormula I' h))
        (C.inst_deps I').

    Definition isBot (y : C.Package.t) : bool :=
      match y with (ReducedN.Orig _, ReducedV.Bot) => true | _ => false end.

    Module SOcp := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.
    Definition realBase (I' : C.Inst) : Wide.PackageSet.t :=
      SOcp.filterMap (fun y =>
          if dropped I' y || isBot y then None else Some y) (C.inst_real I').

    Definition names0 (I' : C.Inst) : Wide.Source.NSet.t :=
      Wide.Reduction.instNames (realBase I') (depsW I').

    (* An absent package is recognised, and left to the encoding, when it
       has the reduction's shape and its name occurs in the lift. *)
    Definition botRecognised (I' : C.Inst) (m : N.t) : bool :=
      botRec I' m && Wide.Source.NSet.mem (ReducedN.Orig m) (names0 I').

    Definition keptBots (I' : C.Inst) : Wide.PackageSet.t :=
      SOcp.filterMap (fun y =>
          match y with
          | (ReducedN.Orig m, ReducedV.Bot) =>
              if botRecognised I' m then None else Some y
          | _ => None
          end) (C.inst_real I').

    (* A name of the lift whose absent package I' lacks must not be padded
       by the encoding: the lift holds that absent package itself, with an
       edge nothing meets, so no resolution chooses it. *)
    Module SOnw :=
      SetOps ReducedN_OT Wide.Package Wide.Source.NSet Wide.PackageSet.
    Definition placeholders (I' : C.Inst) : Wide.PackageSet.t :=
      SOnw.filterMap (fun n =>
          match n with
          | ReducedN.Orig m =>
              if C.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                (C.inst_real I')
              then None else Some (ReducedN.Orig m, ReducedV.Bot)
          | ReducedN.Disjunct _ => None
          end) (names0 I').

    Module SOpw := SetOps Wide.Package Wide.DependencyElt Wide.PackageSet
      Wide.DependencyRel.
    Definition placeholderDeps (I' : C.Inst) : Wide.DependencyRel.t :=
      SOpw.map (fun y => (y, Wide.FAtom (fst y) Wide.VSet.empty))
        (placeholders I').

    Definition lift (_ : CarryInput) (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst
        (Wide.PackageSet.union (realBase I')
           (Wide.PackageSet.union (keptBots I') (placeholders I')))
        (Wide.DependencyRel.union (depsW I') (placeholderDeps I'))
        (C.inst_root I').

    (* Generic facts about the reduction's encoding. *)
    Module PkgFacts := UOTCompareFacts C.Package.

    Lemma pkgEqb_spec : forall a b, pkgEqb a b = true <-> a = b.
    Proof.
      intros a b; unfold pkgEqb; split; intro H.
      - destruct (C.Package.compare a b) eqn:E; try discriminate H.
        apply PkgFacts.compare_eq_iff; exact E.
      - subst b.
        assert (E : C.Package.compare a a = Eq)
          by exact (proj2 (PkgFacts.compare_eq_iff a a) eq_refl).
        rewrite E; reflexivity.
    Qed.

    Lemma nameEqb_spec : forall n m, nameEqb n m = true <-> n = m.
    Proof.
      intros n m; unfold nameEqb; split; intro H.
      - destruct (ReducedN.compare n m) eqn:E; try discriminate H.
        apply ReducedN.compare_eq_iff; exact E.
      - subst m.
        assert (E : ReducedN.compare n n = Eq)
          by exact (proj2 (ReducedN.compare_eq_iff n n) eq_refl).
        rewrite E; reflexivity.
    Qed.

    Lemma hasName_spec : forall A n,
        hasName A n = true <-> exists v, C.PackageSet.In (n, v) A.
    Proof.
      intros A n; unfold hasName; rewrite C.PackageSet.exists_spec'; split.
      - intros [[m v] [Hy E]]; apply nameEqb_spec in E; cbn [fst] in E.
        subst m; exists v; exact Hy.
      - intros [v Hv]; exists (n, v); split; [exact Hv |].
        apply nameEqb_spec; reflexivity.
    Qed.

    Lemma arising_indep : forall psi p p',
        arisingPkgs p psi = arisingPkgs p' psi /\
        arisingNeg p psi = arisingNeg p' psi.
    Proof.
      intro psi; induction psi as [m vs | a IHa b IHb | a IHa b IHb | a IHa];
        intros p p'; cbn [arisingPkgs arisingNeg]; split; try reflexivity.
      - rewrite (proj1 (IHa p p')), (proj1 (IHb p p')); reflexivity.
      - rewrite (proj2 (IHa p p')), (proj2 (IHb p p')); reflexivity.
      - exact (proj2 (IHa p p')).
      - exact (proj1 (IHa p p')).
    Qed.

    Lemma arisingOf_eq : forall p psi, arisingOf psi = arisingPkgs p psi.
    Proof. intros p psi; exact (proj1 (arising_indep psi p0 p)). Qed.

    (* A disjunct name that a formula gives rise to is the spine of a
       disjunction within it, which gives rise to no more than it does. *)
    Definition Nest (chis : list PF.Formula) (v : ReducedV.t)
        (X : C.PackageSet.t) (psi : PF.Formula) : Prop :=
      exists u, unspineL chis = Some u /\ (exists a b, u = PF.FDisj a b) /\
        spine u = chis /\ (exists i, v = ReducedV.Idx i /\ i < length chis) /\
        C.PackageSet.Subset (arisingOf u) X /\
        NSet.Subset (fnames u) (fnames psi).

    Lemma nest_sub : forall chis v X Y psi psi',
        Nest chis v X psi -> C.PackageSet.Subset X Y ->
        NSet.Subset (fnames psi) (fnames psi') -> Nest chis v Y psi'.
    Proof.
      intros chis v X Y psi psi' [u [Hu [Hf [Hs [Hi [HX HN]]]]]] HXY HN'.
      exists u; repeat split; auto.
      - intros y Hy; exact (HXY _ (HX _ Hy)).
      - intros m Hm; exact (HN' _ (HN _ Hm)).
    Qed.

    Ltac sub_tac :=
      let y := fresh "y" in let H := fresh "H" in
      intros y H;
        cbn [arisingPkgs arisingNeg arisingDisj arisingConjNeg fnames];
      rewrite ?C.PackageSet.union_spec, ?NSet.union_spec; tauto.

    Lemma idx_nest : forall p chis v c rest u,
        chis = c :: rest -> u = Lifting.unspine c rest ->
        (exists a b, u = PF.FDisj a b) -> spine u = chis ->
        C.PackageSet.In (ReducedN.Disjunct chis, v)
          (idxPkgs (ReducedN.Disjunct chis) (length chis)) ->
        Nest chis v (arisingPkgs p u) u.
    Proof.
      intros p chis v c rest u -> Eu Hf Hs H.
      apply mem_idxPkgs in H; destruct H as [i [Hi E]]; injection E as ->.
      exists u; split; [subst u; reflexivity |].
      split; [exact Hf |]; split; [exact Hs |].
      split; [exists i; auto |]; split.
      - rewrite (arisingOf_eq p); intros y Hy; exact Hy.
      - intros m Hm; exact Hm.
    Qed.

    Lemma arising_nest : forall psi,
        (forall p chis v,
           C.PackageSet.In (ReducedN.Disjunct chis, v) (arisingPkgs p psi) ->
           Nest chis v (arisingPkgs p psi) psi) /\
        (forall p chis v,
           C.PackageSet.In (ReducedN.Disjunct chis, v) (arisingNeg p psi) ->
           Nest chis v (arisingNeg p psi) psi) /\
        (forall n i chis v,
           C.PackageSet.In (ReducedN.Disjunct chis, v) (arisingDisj n i psi) ->
           Nest chis v (arisingDisj n i psi) psi) /\
        (forall n i chis v,
           C.PackageSet.In (ReducedN.Disjunct chis, v)
             (arisingConjNeg n i psi) ->
           Nest chis v (arisingConjNeg n i psi) psi).
    Proof.
      intro psi;
        induction psi as [m vs | a (IA1 & IA2 & IA3 & IA4)
                                   b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4) b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4)];
        split4.
      all: try (intros; exfalso; eapply C.PackageSet.empty_spec; eassumption).
      - (* FConj, arisingPkgs *)
        intros p chis v H; cbn [arisingPkgs] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H];
          [eapply nest_sub; [exact (IA1 _ _ _ H) | sub_tac | sub_tac]
          | eapply nest_sub; [exact (IB1 _ _ _ H) | sub_tac | sub_tac]].
      - (* FConj, arisingNeg *)
        intros p chis v H.
        assert (Hu : Lifting.unspine (PF.FNeg a) (negSpine b) =
                     PF.FDisj (PF.FNeg a) (negTail b))
          by apply unspine_negSpine.
        cbn [arisingNeg] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H].
        + assert (E : arisingNeg p (PF.FConj a b) =
                      arisingPkgs p (Lifting.unspine (PF.FNeg a) (negSpine b)))
            by apply arisingNeg_conj.
          rewrite E.
          assert (Hc : chis = PF.FNeg a :: negSpine b).
          { apply mem_idxPkgs in H; destruct H as [i [_ E']].
            injection E' as ->; reflexivity. }
          subst chis.
          assert (Hn : Nest (PF.FNeg a :: negSpine b) v
            (arisingPkgs p (Lifting.unspine (PF.FNeg a) (negSpine b)))
            (Lifting.unspine (PF.FNeg a) (negSpine b))).
          { apply (idx_nest p _ v (PF.FNeg a) (negSpine b) _ eq_refl eq_refl).
            - rewrite Hu; eauto.
            - rewrite Hu; cbn [spine]; rewrite spine_negTail; reflexivity.
            - exact H. }
          eapply nest_sub; [exact Hn | intros y Hy; exact Hy |].
          rewrite fnames_conj; intros y Hy; exact Hy.
        + apply C.PackageSet.union_spec in H; destruct H as [H | H];
            [eapply nest_sub; [exact (IA2 _ _ _ H) | sub_tac | sub_tac]
            | eapply nest_sub; [exact (IB4 _ _ _ _ H) | sub_tac | sub_tac]].
      - intros n i chis v H; cbn [arisingDisj] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H];
          [eapply nest_sub; [exact (IA1 _ _ _ H) | sub_tac | sub_tac]
          | eapply nest_sub; [exact (IB1 _ _ _ H) | sub_tac | sub_tac]].
      - intros n i chis v H; cbn [arisingConjNeg] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H];
          [eapply nest_sub; [exact (IA2 _ _ _ H) | sub_tac | sub_tac]
          | eapply nest_sub; [exact (IB4 _ _ _ _ H) | sub_tac | sub_tac]].
      - (* FDisj, arisingPkgs *)
        intros p chis v H; cbn [arisingPkgs] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H].
        + assert (Hc : chis = a :: spine b).
          { apply mem_idxPkgs in H; destruct H as [i [_ E']].
            injection E' as ->; reflexivity. }
          subst chis.
          assert (Hn := idx_nest p _ v a (spine b) (PF.FDisj a b) eq_refl
            (eq_sym (Lifting.unspine_spine b a)) (ex_intro _ a (ex_intro _ b
            eq_refl)) eq_refl H).
          exact Hn.
        + apply C.PackageSet.union_spec in H; destruct H as [H | H];
            [eapply nest_sub; [exact (IA1 _ _ _ H) | sub_tac | sub_tac]
            | eapply nest_sub; [exact (IB3 _ _ _ _ H) | sub_tac | sub_tac]].
      - intros p chis v H; cbn [arisingNeg] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H];
          [eapply nest_sub; [exact (IA2 _ _ _ H) | sub_tac | sub_tac]
          | eapply nest_sub; [exact (IB2 _ _ _ H) | sub_tac | sub_tac]].
      - intros n i chis v H; cbn [arisingDisj] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H];
          [eapply nest_sub; [exact (IA1 _ _ _ H) | sub_tac | sub_tac]
          | eapply nest_sub; [exact (IB3 _ _ _ _ H) | sub_tac | sub_tac]].
      - intros n i chis v H; cbn [arisingConjNeg] in H.
        apply C.PackageSet.union_spec in H; destruct H as [H | H];
          [eapply nest_sub; [exact (IA2 _ _ _ H) | sub_tac | sub_tac]
          | eapply nest_sub; [exact (IB2 _ _ _ H) | sub_tac | sub_tac]].
      - intros p chis v H; exact (IA2 _ _ _ H).
      - intros p chis v H; exact (IA1 _ _ _ H).
      - intros n i chis v H; exact (IA2 _ _ _ H).
      - intros n i chis v H; exact (IA1 _ _ _ H).
    Qed.

    Lemma nest_arisingOf : forall u chis v,
        C.PackageSet.In (ReducedN.Disjunct chis, v) (arisingOf u) ->
        Nest chis v (arisingOf u) u.
    Proof. intros u chis v H; exact (proj1 (arising_nest u) _ _ _ H). Qed.

    Lemma top_arising : forall chis u i,
        unspineL chis = Some u -> (exists a b, u = PF.FDisj a b) ->
        spine u = chis -> i < length chis ->
        C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i) (arisingOf u).
    Proof.
      intros chis u i _ [a [b ->]] Hs Hi; unfold arisingOf;
        cbn [arisingPkgs]; apply C.PackageSet.union_spec; left.
      apply mem_idxPkgs; exists i; split.
      - cbn [spine] in Hs; rewrite Hs; exact Hi.
      - cbn [spine] in Hs; rewrite Hs; reflexivity.
    Qed.

    (* Every edge of an encoding leaves its depender or a package the
       encoding gives rise to. *)
    Lemma encode_sources : forall Vq psi,
        (forall q s h, C.DependencyRel.In (s, h) (encode Vq q psi) ->
           s = q \/ C.PackageSet.In s (arisingPkgs q psi)) /\
        (forall q s h, C.DependencyRel.In (s, h) (encodeNNFneg Vq q psi) ->
           s = q \/ C.PackageSet.In s (arisingNeg q psi)) /\
        (forall n i s h, C.DependencyRel.In (s, h) (encodeDisj Vq n i psi) ->
           C.PackageSet.In s (arisingDisj n i psi) \/
           exists j, s = (n, ReducedV.Idx j) /\ i <= j /\
             j < i + length (spine psi)) /\
        (forall n i s h, C.DependencyRel.In (s, h) (encodeConjNeg Vq n i psi) ->
           C.PackageSet.In s (arisingConjNeg n i psi) \/
           exists j, s = (n, ReducedV.Idx j) /\ i <= j /\
             j < i + length (negSpine psi)).
    Proof.
      intros Vq psi;
        induction psi as [m vs | a (IA1 & IA2 & IA3 & IA4)
                                   b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4) b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4)];
        split4.
      all: try (intros q s h H; cbn [encode encodeNNFneg] in H;
                apply C.DependencyRel.singleton_spec in H;
                injection H as -> _; left; reflexivity).
      all: try (intros n i s h H; cbn [encodeDisj encodeConjNeg] in H;
                apply C.DependencyRel.singleton_spec in H;
                injection H as -> _; right; exists i;
                cbn [spine negSpine length];
                split; [reflexivity | lia]).
      - intros q s h H; cbn [encode] in H.
        apply C.DependencyRel.union_spec in H.
        cbn [arisingPkgs]; rewrite C.PackageSet.union_spec.
        destruct H as [H | H];
          [destruct (IA1 _ _ _ H) | destruct (IB1 _ _ _ H)]; auto.
      - intros q s h H; cbn [encodeNNFneg] in H.
        apply C.DependencyRel.add_spec in H; destruct H as [H | H];
          [injection H as -> _; left; reflexivity | right].
        cbn [arisingNeg]; rewrite !C.PackageSet.union_spec.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H].
        + destruct (IA2 _ _ _ H) as [-> | H']; [| right; left; exact H'].
          left; apply mem_idxPkgs; exists 0; split; [cbn; lia | reflexivity].
        + destruct (IB4 _ _ _ _ H) as [H' | [j [-> [Hj1 Hj2]]]];
            [right; right; exact H' |].
          left; apply mem_idxPkgs; exists j; split; [cbn [length]; lia |].
          reflexivity.
      - intros n i s h H; cbn [encodeDisj] in H.
        apply C.DependencyRel.union_spec in H.
        cbn [arisingDisj]; rewrite C.PackageSet.union_spec.
        destruct H as [H | H].
        + destruct (IA1 _ _ _ H) as [-> | H']; [| left; left; exact H'].
          right; exists i; cbn [spine length]; split; [reflexivity | lia].
        + destruct (IB1 _ _ _ H) as [-> | H']; [| left; right; exact H'].
          right; exists i; cbn [spine length]; split; [reflexivity | lia].
      - intros n i s h H; cbn [encodeConjNeg] in H.
        apply C.DependencyRel.union_spec in H.
        cbn [arisingConjNeg]; rewrite C.PackageSet.union_spec.
        destruct H as [H | H].
        + destruct (IA2 _ _ _ H) as [-> | H']; [| left; left; exact H'].
          right; exists i; cbn [negSpine length]; split; [reflexivity | lia].
        + destruct (IB4 _ _ _ _ H) as [H' | [j [-> [Hj1 Hj2]]]];
            [left; right; exact H' |].
          right; exists j; cbn [negSpine length]; split; [reflexivity | lia].
      - intros q s h H; cbn [encode] in H.
        apply C.DependencyRel.add_spec in H; destruct H as [H | H];
          [injection H as -> _; left; reflexivity | right].
        cbn [arisingPkgs]; rewrite !C.PackageSet.union_spec.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H].
        + destruct (IA1 _ _ _ H) as [-> | H']; [| right; left; exact H'].
          left; apply mem_idxPkgs; exists 0; split; [cbn; lia | reflexivity].
        + destruct (IB3 _ _ _ _ H) as [H' | [j [-> [Hj1 Hj2]]]];
            [right; right; exact H' |].
          left; apply mem_idxPkgs; exists j; split; [cbn [length]; lia |].
          reflexivity.
      - intros q s h H; cbn [encodeNNFneg] in H.
        apply C.DependencyRel.union_spec in H.
        cbn [arisingNeg]; rewrite C.PackageSet.union_spec.
        destruct H as [H | H];
          [destruct (IA2 _ _ _ H) | destruct (IB2 _ _ _ H)]; auto.
      - intros n i s h H; cbn [encodeDisj] in H.
        apply C.DependencyRel.union_spec in H.
        cbn [arisingDisj]; rewrite C.PackageSet.union_spec.
        destruct H as [H | H].
        + destruct (IA1 _ _ _ H) as [-> | H']; [| left; left; exact H'].
          right; exists i; cbn [spine length]; split; [reflexivity | lia].
        + destruct (IB3 _ _ _ _ H) as [H' | [j [-> [Hj1 Hj2]]]];
            [left; right; exact H' |].
          right; exists j; cbn [spine length]; split; [reflexivity | lia].
      - intros n i s h H; cbn [encodeConjNeg] in H.
        apply C.DependencyRel.union_spec in H.
        cbn [arisingConjNeg]; rewrite C.PackageSet.union_spec.
        destruct H as [H | H].
        + destruct (IA2 _ _ _ H) as [-> | H']; [| left; left; exact H'].
          right; exists i; cbn [negSpine length]; split; [reflexivity | lia].
        + destruct (IB2 _ _ _ H) as [-> | H']; [| left; right; exact H'].
          right; exists i; cbn [negSpine length]; split; [reflexivity | lia].
      - intros q s h H; cbn [encode] in H; destruct (IA2 _ _ _ H); auto.
      - intros q s h H; cbn [encodeNNFneg] in H; destruct (IA1 _ _ _ H); auto.
      - intros n i s h H; cbn [encodeDisj] in H.
        destruct (IA2 _ _ _ H) as [-> | H']; [| left; exact H'].
        right; exists i; cbn [spine length]; split; [reflexivity | lia].
      - intros n i s h H; cbn [encodeConjNeg] in H.
        destruct (IA1 _ _ _ H) as [-> | H']; [| left; exact H'].
        right; exists i; cbn [negSpine length]; split; [reflexivity | lia].
    Qed.

    Lemma encode_disj_targets : forall Vq psi,
        (forall q s chis ws,
           C.DependencyRel.In (s, (ReducedN.Disjunct chis, ws))
             (encode Vq q psi) ->
           ws = idxSet (length chis) /\
           C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx 0)
             (arisingPkgs q psi)) /\
        (forall q s chis ws,
           C.DependencyRel.In (s, (ReducedN.Disjunct chis, ws))
             (encodeNNFneg Vq q psi) ->
           ws = idxSet (length chis) /\
           C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx 0)
             (arisingNeg q psi)) /\
        (forall n i s chis ws,
           C.DependencyRel.In (s, (ReducedN.Disjunct chis, ws))
             (encodeDisj Vq n i psi) ->
           ws = idxSet (length chis) /\
           C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx 0)
             (arisingDisj n i psi)) /\
        (forall n i s chis ws,
           C.DependencyRel.In (s, (ReducedN.Disjunct chis, ws))
             (encodeConjNeg Vq n i psi) ->
           ws = idxSet (length chis) /\
           C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx 0)
             (arisingConjNeg n i psi)).
    Proof.
      intros Vq psi;
        induction psi as [m vs | a (IA1 & IA2 & IA3 & IA4)
                                   b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4) b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4)];
        split4;
        try (intros ? ? ? ? H; cbn [encode encodeNNFneg] in H;
             apply C.DependencyRel.singleton_spec in H; discriminate H);
        try (intros ? ? ? ? ? H; cbn [encodeDisj encodeConjNeg] in H;
             apply C.DependencyRel.singleton_spec in H; discriminate H).
      - intros q s chis ws H; cbn [encode] in H.
        apply C.DependencyRel.union_spec in H; cbn [arisingPkgs].
        destruct H as [H | H];
          [destruct (IA1 _ _ _ _ H) | destruct (IB1 _ _ _ _ H)];
          split; auto; apply C.PackageSet.union_spec; auto.
      - intros q s chis ws H; cbn [encodeNNFneg] in H; cbn [arisingNeg].
        apply C.DependencyRel.add_spec in H; destruct H as [H | H].
        + injection H as _ -> ->; split; [reflexivity |].
          apply C.PackageSet.union_spec; left; apply mem_idxPkgs.
          exists 0; split; [cbn; lia | reflexivity].
        + rewrite !C.PackageSet.union_spec.
          apply C.DependencyRel.union_spec in H; destruct H as [H | H];
            [destruct (IA2 _ _ _ _ H) | destruct (IB4 _ _ _ _ _ H)]; auto.
      - intros n i s chis ws H; cbn [encodeDisj] in H; cbn [arisingDisj].
        apply C.DependencyRel.union_spec in H; rewrite C.PackageSet.union_spec.
        destruct H as [H | H];
          [destruct (IA1 _ _ _ _ H) | destruct (IB1 _ _ _ _ H)]; auto.
      - intros n i s chis ws H; cbn [encodeConjNeg] in H; cbn [arisingConjNeg].
        apply C.DependencyRel.union_spec in H; rewrite C.PackageSet.union_spec.
        destruct H as [H | H];
          [destruct (IA2 _ _ _ _ H) | destruct (IB4 _ _ _ _ _ H)]; auto.
      - intros q s chis ws H; cbn [encode] in H; cbn [arisingPkgs].
        apply C.DependencyRel.add_spec in H; destruct H as [H | H].
        + injection H as _ -> ->; split; [reflexivity |].
          apply C.PackageSet.union_spec; left; apply mem_idxPkgs.
          exists 0; split; [cbn; lia | reflexivity].
        + rewrite !C.PackageSet.union_spec.
          apply C.DependencyRel.union_spec in H; destruct H as [H | H];
            [destruct (IA1 _ _ _ _ H) | destruct (IB3 _ _ _ _ _ H)]; auto.
      - intros q s chis ws H; cbn [encodeNNFneg] in H; cbn [arisingNeg].
        apply C.DependencyRel.union_spec in H; rewrite C.PackageSet.union_spec.
        destruct H as [H | H];
          [destruct (IA2 _ _ _ _ H) | destruct (IB2 _ _ _ _ H)]; auto.
      - intros n i s chis ws H; cbn [encodeDisj] in H; cbn [arisingDisj].
        apply C.DependencyRel.union_spec in H; rewrite C.PackageSet.union_spec.
        destruct H as [H | H];
          [destruct (IA1 _ _ _ _ H) | destruct (IB3 _ _ _ _ _ H)]; auto.
      - intros n i s chis ws H; cbn [encodeConjNeg] in H; cbn [arisingConjNeg].
        apply C.DependencyRel.union_spec in H; rewrite C.PackageSet.union_spec.
        destruct H as [H | H];
          [destruct (IA2 _ _ _ _ H) | destruct (IB2 _ _ _ _ H)]; auto.
      - intros q s chis ws H; exact (IA2 _ _ _ _ H).
      - intros q s chis ws H; exact (IA1 _ _ _ _ H).
      - intros n i s chis ws H; exact (IA2 _ _ _ _ H).
      - intros n i s chis ws H; exact (IA1 _ _ _ _ H).
    Qed.

    Definition OrigT (m : N.t) (ws : C.VSet.t) (psi : PF.Formula) : Prop :=
      NSet.In m (fnames psi) /\
      forall w, C.VSet.In w ws ->
        w = ReducedV.Bot \/ exists v, w = ReducedV.Orig v.

    Lemma origT_sub : forall m ws psi psi',
        OrigT m ws psi -> NSet.Subset (fnames psi) (fnames psi') ->
        OrigT m ws psi'.
    Proof. intros m ws psi psi' [Hm Hw] Hs; split; [exact (Hs _ Hm) | exact Hw].
    Qed.

    Lemma origT_embedVS : forall m vs, OrigT m (embedVS vs) (PF.FAtom m vs).
    Proof.
      intros m vs; split; [apply NSet.singleton_spec; reflexivity |].
      intros w Hw; unfold embedVS in Hw; apply SOvv.mem_map in Hw.
      destruct Hw as [v [_ ->]]; right; exists v; reflexivity.
    Qed.

    Lemma origT_complementVS : forall Vq m vs,
        OrigT m (complementVS Vq m vs) (PF.FAtom m vs).
    Proof.
      intros Vq m vs; split; [apply NSet.singleton_spec; reflexivity |].
      intros w Hw; apply mem_complementVS in Hw.
      destruct Hw as [[-> _] | [u [_ [_ ->]]]]; [left | right; exists u];
        reflexivity.
    Qed.

    Ltac ot IH := eapply origT_sub; [eapply IH; eassumption | sub_tac].

    Lemma encode_orig_targets : forall Vq psi,
        (forall q s m ws,
           C.DependencyRel.In (s, (ReducedN.Orig m, ws)) (encode Vq q psi) ->
           OrigT m ws psi) /\
        (forall q s m ws,
           C.DependencyRel.In (s, (ReducedN.Orig m, ws))
             (encodeNNFneg Vq q psi) ->
           OrigT m ws psi) /\
        (forall n i s m ws,
           C.DependencyRel.In (s, (ReducedN.Orig m, ws))
             (encodeDisj Vq n i psi) ->
           OrigT m ws psi) /\
        (forall n i s m ws,
           C.DependencyRel.In (s, (ReducedN.Orig m, ws))
             (encodeConjNeg Vq n i psi) ->
           OrigT m ws psi).
    Proof.
      intros Vq psi;
        induction psi as [m0 vs | a (IA1 & IA2 & IA3 & IA4)
                                    b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4) b (IB1 & IB2 & IB3 & IB4)
                       | a (IA1 & IA2 & IA3 & IA4)];
        split4.
      - intros q s m ws H; cbn [encode] in H.
        apply C.DependencyRel.singleton_spec in H; injection H as _ -> ->.
        apply origT_embedVS.
      - intros q s m ws H; cbn [encodeNNFneg] in H.
        apply C.DependencyRel.singleton_spec in H; injection H as _ -> ->.
        apply origT_complementVS.
      - intros n i s m ws H; cbn [encodeDisj] in H.
        apply C.DependencyRel.singleton_spec in H; injection H as _ -> ->.
        apply origT_embedVS.
      - intros n i s m ws H; cbn [encodeConjNeg] in H.
        apply C.DependencyRel.singleton_spec in H; injection H as _ -> ->.
        apply origT_complementVS.
      - intros q s m ws H; cbn [encode] in H.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA1 | ot IB1].
      - intros q s m ws H; cbn [encodeNNFneg] in H.
        apply C.DependencyRel.add_spec in H; destruct H as [H | H];
          [discriminate H |].
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA2 | ot IB4].
      - intros n i s m ws H; cbn [encodeDisj] in H.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA1 | ot IB1].
      - intros n i s m ws H; cbn [encodeConjNeg] in H.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA2 | ot IB4].
      - intros q s m ws H; cbn [encode] in H.
        apply C.DependencyRel.add_spec in H; destruct H as [H | H];
          [discriminate H |].
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA1 | ot IB3].
      - intros q s m ws H; cbn [encodeNNFneg] in H.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA2 | ot IB2].
      - intros n i s m ws H; cbn [encodeDisj] in H.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA1 | ot IB3].
      - intros n i s m ws H; cbn [encodeConjNeg] in H.
        apply C.DependencyRel.union_spec in H; destruct H as [H | H];
          [ot IA2 | ot IB2].
      - intros q s m ws H; cbn [encode] in H; ot IA2.
      - intros q s m ws H; cbn [encodeNNFneg] in H; ot IA1.
      - intros n i s m ws H; cbn [encodeDisj] in H; ot IA2.
      - intros n i s m ws H; cbn [encodeConjNeg] in H; ot IA1.
    Qed.

    (* A package an encoding gives rise to has, in that encoding, the edges
       the reduction gives its alternative. *)
    Lemma own_encode : forall Vq q psi chis i chi h,
        C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
          (arisingPkgs q psi) ->
        nth_error chis i = Some chi ->
        (ReducedN.Disjunct chis, ReducedV.Idx i) <> q ->
        (C.DependencyRel.In ((ReducedN.Disjunct chis, ReducedV.Idx i), h)
           (encode Vq q psi) <->
         C.DependencyRel.In ((ReducedN.Disjunct chis, ReducedV.Idx i), h)
           (encode Vq (ReducedN.Disjunct chis, ReducedV.Idx i) chi)).
    Proof.
      intros Vq q psi chis i chi h Ha Hc Hq; split; intro H.
      - destruct (proj1 (Locality.encode_alt_aux Vq psi) _ _ _ _ H)
          as [E | [chi' [Hc' Hin]]]; [congruence |].
        rewrite Hc in Hc'; injection Hc' as <-; exact Hin.
      - exact (proj1 (Locality.arisingPkgs_alt_aux Vq psi) _ _ _ _ _ Ha Hc H).
    Qed.

    Lemma sat_read : forall S u,
        Wide.Satisfies S (embedF u) <-> PF.Satisfies (origPart S) u.
    Proof.
      intros S u; induction u as [m vs | a IHa b IHb | a IHa b IHb | a IHa];
        cbn [embedF Wide.Satisfies PF.Satisfies].
      - split.
        + intros [w [Hw Hm]]; apply mem_embedVSW in Hw.
          destruct Hw as [v [Hv ->]]; exists v; split; [exact Hv |].
          apply mem_origPart; exact Hm.
        + intros [v [Hv Hm]]; exists (ReducedV.Orig v); split;
            [apply mem_embedVSW; exists v; auto |].
          apply mem_origPart in Hm; exact Hm.
      - rewrite IHa, IHb; reflexivity.
      - rewrite IHa, IHb; reflexivity.
      - rewrite IHa; reflexivity.
    Qed.

    (* The recogniser, as Props. *)
    Definition OwnP (Vq : N.t -> PF.VSet.t) (D' : C.DependencyRel.t)
        (y : C.Package.t) : Prop :=
      exists chis i chi, y = (ReducedN.Disjunct chis, ReducedV.Idx i) /\
        nth_error chis i = Some chi /\
        forall h, C.DependencyRel.In (y, h) D' <->
          C.DependencyRel.In (y, h) (encode Vq y chi).

    Lemma mem_ownEdges : forall y D e,
        C.DependencyRel.In e (ownEdges y D) <->
        C.DependencyRel.In e D /\ fst e = y.
    Proof.
      intros y D e; unfold ownEdges.
      rewrite C.DependencyRel.filter_spec', pkgEqb_spec; reflexivity.
    Qed.

    Lemma ownOK_spec : forall Vq D' y, ownOK Vq D' y = true <-> OwnP Vq D' y.
    Proof.
      intros Vq D' [[m | chis] [v | i |]]; unfold ownOK;
        try (split; [discriminate |
                     intros (? & ? & ? & E & _); discriminate E]).
      destruct (nth_error chis i) as [chi |] eqn:Hc.
      - rewrite C.DependencyRel.equal_spec; split.
        + intro H; exists chis, i, chi; split; [reflexivity |].
          split; [exact Hc |]; intro h; split; intro Hh.
          * assert (Ho : C.DependencyRel.In
              ((ReducedN.Disjunct chis, ReducedV.Idx i), h)
              (ownEdges (ReducedN.Disjunct chis, ReducedV.Idx i) D'))
              by (apply mem_ownEdges; auto).
            apply H, mem_ownEdges in Ho; exact (proj1 Ho).
          * assert (Ho : C.DependencyRel.In
              ((ReducedN.Disjunct chis, ReducedV.Idx i), h)
              (ownEdges (ReducedN.Disjunct chis, ReducedV.Idx i)
                 (encode Vq (ReducedN.Disjunct chis, ReducedV.Idx i) chi)))
              by (apply mem_ownEdges; auto).
            apply H, mem_ownEdges in Ho; exact (proj1 Ho).
        + intros (chis' & i' & chi' & E & Hc' & Hh).
          injection E as <- <-; rewrite Hc in Hc'; injection Hc' as <-.
          intros [s h']; rewrite !mem_ownEdges; cbn [fst]; split;
            intros [Hd E]; subst s; split; auto; apply Hh; exact Hd.
      - split; [discriminate |].
        intros (chis' & i' & chi' & E & Hc' & _).
        injection E as <- <-; congruence.
    Qed.

    Definition BotRecP (I' : C.Inst) (m : N.t) : Prop :=
      C.PackageSet.In (ReducedN.Orig m, ReducedV.Bot) (C.inst_real I') /\
      (forall h, ~ C.DependencyRel.In ((ReducedN.Orig m, ReducedV.Bot), h)
                     (C.inst_deps I')) /\
      (forall i, ~ C.PackageSet.In (ReducedN.Orig m, ReducedV.Idx i)
                     (C.inst_real I')) /\
      C.inst_root I' <> (ReducedN.Orig m, ReducedV.Bot).

    Lemma botRec_spec : forall I' m, botRec I' m = true <-> BotRecP I' m.
    Proof.
      intros I' m; unfold botRec, BotRecP.
      rewrite !andb_true_iff, !negb_true_iff, C.PackageSet.mem_spec.
      rewrite <- !Bool.not_true_iff_false, C.DependencyRel.exists_spec',
        C.PackageSet.exists_spec', pkgEqb_spec.
      split.
      - intros [[[Hb Hd] Hj] Hr]; split; [exact Hb |]; split; [| split].
        + intros h H; apply Hd; exists ((ReducedN.Orig m, ReducedV.Bot), h).
          split; [exact H | apply pkgEqb_spec; reflexivity].
        + intros i H; apply Hj; exists (ReducedN.Orig m, ReducedV.Idx i).
          split; [exact H |]; apply andb_true_iff; split;
            [apply nameEqb_spec; reflexivity | reflexivity].
        + exact Hr.
      - intros [Hb [Hd [Hj Hr]]]; split; [split; [split |] |].
        + exact Hb.
        + intros [[s h] [H E]]; apply pkgEqb_spec in E; cbn [fst] in E.
          subst s; exact (Hd h H).
        + intros [[n w] [H E]]; apply andb_true_iff in E.
          destruct E as [En Ew]; apply nameEqb_spec in En; cbn [fst snd] in *.
          subst n; destruct w; try discriminate Ew; exact (Hj _ H).
        + exact Hr.
    Qed.

    Definition IdxP (n : ReducedN.t) (ws : C.VSet.t) : Prop :=
      forall chis, n = ReducedN.Disjunct chis -> ws = idxSet (length chis).

    Lemma idxSetEqb_spec : forall n ws, idxSetEqb n ws = true <-> IdxP n ws.
    Proof.
      intros [m | chis] ws; unfold IdxP; cbn [idxSetEqb].
      - split; [intros _ chis E; discriminate E | reflexivity].
      - rewrite C.VSet.equal_spec; split.
        + intros H chis' E; injection E as <-; apply C.VSet.ext; exact H.
        + intro H; rewrite (H chis eq_refl); intro w; reflexivity.
    Qed.

    Definition AgreeP (I' : C.Inst) (chis : list PF.Formula) : Prop :=
      exists u, unspineL chis = Some u /\
        C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx 0)
          (arisingOf u) /\
        (forall y, C.PackageSet.In y (arisingOf u) ->
           C.PackageSet.In y (C.inst_real I') /\
           OwnP (liftVq (C.inst_real I')) (C.inst_deps I') y) /\
        (forall p n ws, C.DependencyRel.In (p, (n, ws)) (C.inst_deps I') ->
           (exists v, C.PackageSet.In (n, v) (arisingOf u)) -> IdxP n ws) /\
        (forall m, NSet.In m (fnames u) -> BotRecP I' m) /\
        (forall v, ~ C.PackageSet.In (fst (C.inst_root I'), v) (arisingOf u)).

    Lemma agree_spec : forall I' chis, agree I' chis = true <-> AgreeP I' chis.
    Proof.
      intros I' chis; unfold agree, AgreeP.
      destruct (unspineL chis) as [u |] eqn:Hu.
      - rewrite !andb_true_iff, C.PackageSet.mem_spec,
          C.PackageSet.for_all_spec', C.DependencyRel.for_all_spec',
          NSet.for_all_spec', negb_true_iff, <- Bool.not_true_iff_false,
          hasName_spec.
        split.
        + intros [[[[Htop Hall] Hed] Hbot] Hroot]; exists u; split;
            [reflexivity |]; split; [exact Htop |]; split; [| split; [| split]].
          * intros y Hy; specialize (Hall y Hy); apply andb_true_iff in Hall.
            destruct Hall as [Hr Ho]; split;
              [apply C.PackageSet.mem_spec; exact Hr
              | apply ownOK_spec; exact Ho].
          * intros p n ws Hd Hn; specialize (Hed _ Hd); cbn beta iota in Hed.
            apply orb_true_iff in Hed; destruct Hed as [Hed | Hed].
            -- apply negb_true_iff, Bool.not_true_iff_false in Hed.
               exfalso; apply Hed, hasName_spec; exact Hn.
            -- apply idxSetEqb_spec; exact Hed.
          * intros m Hm; apply botRec_spec, Hbot; exact Hm.
          * intros v Hv; apply Hroot; exists v; exact Hv.
        + intros [u' [Hu' [Htop [Hall [Hed [Hbot Hroot]]]]]].
          injection Hu' as <-; split; [split; [split; [split |] |] |].
          * exact Htop.
          * intros y Hy; destruct (Hall y Hy) as [Hr Ho].
            apply andb_true_iff; split;
              [apply C.PackageSet.mem_spec; exact Hr
              | apply ownOK_spec; exact Ho].
          * intros [p [n ws]] Hd; cbn beta iota; apply orb_true_iff.
            destruct (hasName (arisingOf u) n) eqn:Hn;
              [right | left; reflexivity].
            apply idxSetEqb_spec, (Hed p n ws Hd), hasName_spec; exact Hn.
          * intros m Hm; apply botRec_spec, Hbot; exact Hm.
          * intros [v Hv]; exact (Hroot v Hv).
      - split; [discriminate | intros [u [E _]]; discriminate E].
    Qed.

    Lemma dnName_spec : forall I' n, dnName I' n = true <->
        exists q chis ws u,
          C.DependencyRel.In (q, (ReducedN.Disjunct chis, ws))
            (C.inst_deps I') /\
          isOrigName q = true /\ AgreeP I' chis /\ unspineL chis = Some u /\
          exists v, C.PackageSet.In (n, v) (arisingOf u).
    Proof.
      intros I' n; unfold dnName; rewrite C.DependencyRel.exists_spec'; split.
      - intros [[q [n0 ws]] [Hd H]]; cbn beta iota in H.
        destruct n0 as [m | chis]; [discriminate H |].
        rewrite !andb_true_iff in H; destruct H as [[Ho Ha] Hh].
        destruct (unspineL chis) as [u |] eqn:Hu; [| discriminate Hh].
        apply hasName_spec in Hh; apply agree_spec in Ha.
        exists q, chis, ws, u; auto.
      - intros (q & chis & ws & u & Hd & Ho & Ha & Hu & Hh).
        exists (q, (ReducedN.Disjunct chis, ws)); split; [exact Hd |].
        cbn beta iota; rewrite Ho, (proj2 (agree_spec _ _) Ha), Hu.
        apply hasName_spec; exact Hh.
    Qed.

    Lemma dropped_spec : forall I' y, dropped I' y = true <->
        exists chis, fst y = ReducedN.Disjunct chis /\
          dnName I' (ReducedN.Disjunct chis) = true.
    Proof.
      intros I' [[m | chis] v]; unfold dropped; cbn [fst].
      - split; [discriminate | intros [chis [E _]]; discriminate E].
      - split; [intro H; exists chis; auto | intros [chis' [E H]]].
        injection E as <-; exact H.
    Qed.

    (* A recognised disjunct name: its label's encoding is in I' as the
       reduction makes it, and everything it gives rise to is recognised. *)
    Definition GoodP (I' : C.Inst) (chis : list PF.Formula) (u : PF.Formula) :
        Prop :=
      unspineL chis = Some u /\ (exists a b, u = PF.FDisj a b) /\
      spine u = chis /\
      (forall y, C.PackageSet.In y (arisingOf u) ->
         C.PackageSet.In y (C.inst_real I') /\
         OwnP (liftVq (C.inst_real I')) (C.inst_deps I') y /\
         dropped I' y = true) /\
      (forall p n ws, C.DependencyRel.In (p, (n, ws)) (C.inst_deps I') ->
         (exists v, C.PackageSet.In (n, v) (arisingOf u)) -> IdxP n ws) /\
      (forall m, NSet.In m (fnames u) -> BotRecP I' m) /\
      (forall v, ~ C.PackageSet.In (fst (C.inst_root I'), v) (arisingOf u)).

    Lemma dn_good : forall I' chis, dnName I' (ReducedN.Disjunct chis) = true ->
        exists u, GoodP I' chis u.
    Proof.
      intros I' chis H.
      destruct (proj1 (dnName_spec _ _) H)
        as (q & chis0 & ws0 & u0 & Hd & Ho & Ha & Hu0 & [v Hv]).
      pose proof Ha as Ha0.
      destruct Ha as [u0' [Hu0' [_ [Hall [Hed [Hbot Hroot]]]]]].
      rewrite Hu0 in Hu0'; injection Hu0' as <-.
      destruct (nest_arisingOf _ _ _ Hv) as (u & Hu & Hf & Hs & _ & HX & HN).
      exists u; split; [exact Hu |]; split; [exact Hf |]; split; [exact Hs |].
      split; [| split; [| split]].
      - intros y Hy; destruct (Hall y (HX _ Hy)) as [Hr Hw].
        split; [exact Hr |]; split; [exact Hw |].
        destruct Hw as (chis' & i & chi & -> & _).
        apply dropped_spec; exists chis'; split; [reflexivity |].
        apply dnName_spec; exists q, chis0, ws0, u0.
        split; [exact Hd |]; split; [exact Ho |]; split.
        + exact Ha0.
        + split; [exact Hu0 |]; exists (ReducedV.Idx i); exact (HX _ Hy).
      - intros p n ws Hd' [v' Hv'].
        exact (Hed p n ws Hd' (ex_intro _ v' (HX _ Hv'))).
      - intros m Hm; exact (Hbot m (HN m Hm)).
      - intros v' Hv'; exact (Hroot v' (HX _ Hv')).
    Qed.

    (* The lift's packages and edges. *)
    Lemma mem_depsW : forall I' s psi,
        Wide.DependencyRel.In (s, psi) (depsW I') <->
        exists h, C.DependencyRel.In (s, h) (C.inst_deps I') /\
          dropped I' s = false /\ psi = liftFormula I' h.
    Proof.
      intros I' s psi; unfold depsW; rewrite SOde.mem_filterMap; split.
      - intros [[q h] [Hd Hf]]; cbn beta iota in Hf.
        destruct (dropped I' q) eqn:E; [discriminate Hf |].
        injection Hf as E1 E2; subst; exists h; auto.
      - intros [h [Hd [Hn ->]]]; exists (s, h); split; [exact Hd |].
        cbn beta iota; rewrite Hn; reflexivity.
    Qed.

    Lemma mem_realBase : forall I' y,
        Wide.PackageSet.In y (realBase I') <->
        C.PackageSet.In y (C.inst_real I') /\ dropped I' y = false /\
        isBot y = false.
    Proof.
      intros I' y; unfold realBase; rewrite SOcp.mem_filterMap; split.
      - intros [z [Hz Hf]]; destruct (dropped I' z || isBot z) eqn:E;
          [discriminate Hf |].
        injection Hf as <-; apply orb_false_iff in E; tauto.
      - intros [Hy [Hd Hb]]; exists y; split; [exact Hy |].
        rewrite Hd, Hb; reflexivity.
    Qed.

    Lemma mem_keptBots : forall I' y,
        Wide.PackageSet.In y (keptBots I') <->
        exists m, y = (ReducedN.Orig m, ReducedV.Bot) /\
          C.PackageSet.In y (C.inst_real I') /\ botRecognised I' m = false.
    Proof.
      intros I' y; unfold keptBots; rewrite SOcp.mem_filterMap; split.
      - intros [z [Hz Hf]]; destruct z as [[m | chis] [v | i |]];
          try discriminate Hf.
        destruct (botRecognised I' m) eqn:E; [discriminate Hf |].
        injection Hf as <-; exists m; auto.
      - intros [m [-> [Hy E]]]; exists (ReducedN.Orig m, ReducedV.Bot).
        split; [exact Hy |]; rewrite E; reflexivity.
    Qed.

    Lemma mem_placeholders : forall I' y,
        Wide.PackageSet.In y (placeholders I') <->
        exists m, y = (ReducedN.Orig m, ReducedV.Bot) /\
          Wide.Source.NSet.In (ReducedN.Orig m) (names0 I') /\
          ~ C.PackageSet.In y (C.inst_real I').
    Proof.
      intros I' y; unfold placeholders; rewrite SOnw.mem_filterMap; split.
      - intros [n [Hn Hf]]; destruct n as [m | chis]; [| discriminate Hf].
        destruct (C.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                  (C.inst_real I'))
          eqn:E; [discriminate Hf |].
        injection Hf as <-; exists m; split; [reflexivity |].
        split; [exact Hn |]; intro H; apply C.PackageSet.mem_spec in H.
        congruence.
      - intros [m [-> [Hn Hy]]]; exists (ReducedN.Orig m); split; [exact Hn |].
        destruct (C.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                  (C.inst_real I'))
          eqn:E; [apply C.PackageSet.mem_spec in E; contradiction |].
        reflexivity.
    Qed.

    Lemma mem_placeholderDeps : forall I' y psi,
        Wide.DependencyRel.In (y, psi) (placeholderDeps I') <->
        Wide.PackageSet.In y (placeholders I') /\
        psi = Wide.FAtom (fst y) Wide.VSet.empty.
    Proof.
      intros I' y psi; unfold placeholderDeps; rewrite SOpw.mem_map; split.
      - intros [z [Hz E]]; injection E as -> ->; auto.
      - intros [Hy ->]; exists y; auto.
    Qed.

    Lemma mem_liftReal : forall x I' y,
        Wide.PackageSet.In y (Wide.inst_real (lift x I')) <->
        Wide.PackageSet.In y (realBase I') \/
        Wide.PackageSet.In y (keptBots I') \/
        Wide.PackageSet.In y (placeholders I').
    Proof.
      intros x I' y; unfold lift; cbn [Wide.inst_real].
      rewrite !Wide.PackageSet.union_spec; reflexivity.
    Qed.

    Lemma mem_liftDeps : forall x I' e,
        Wide.DependencyRel.In e (Wide.inst_deps (lift x I')) <->
        Wide.DependencyRel.In e (depsW I') \/
        Wide.DependencyRel.In e (placeholderDeps I').
    Proof.
      intros x I' e; unfold lift; cbn [Wide.inst_deps].
      rewrite Wide.DependencyRel.union_spec; reflexivity.
    Qed.

    Lemma mem_lift_deps : forall x I' s psi,
        Wide.DependencyRel.In (s, psi) (Wide.inst_deps (lift x I')) <->
        (exists h, C.DependencyRel.In (s, h) (C.inst_deps I') /\
           dropped I' s = false /\
           ((exists m ws, h = (ReducedN.Orig m, ws) /\
               C.VSet.In ReducedV.Bot ws /\ BotRecP I' m /\
               psi = embedF (PF.FNeg (PF.FAtom m
                       (PF.VSet.diff (liftVq (C.inst_real I') m)
                          (Lifting.decodeVS ws))))) \/
            (exists m ws, h = (ReducedN.Orig m, ws) /\
               ~ (C.VSet.In ReducedV.Bot ws /\ BotRecP I' m) /\
               psi = Wide.FAtom (ReducedN.Orig m) (toWVS ws)) \/
            (exists chis ws u, h = (ReducedN.Disjunct chis, ws) /\
               dnName I' (ReducedN.Disjunct chis) = true /\
               unspineL chis = Some u /\ psi = embedF u) \/
            (exists chis ws, h = (ReducedN.Disjunct chis, ws) /\
               (dnName I' (ReducedN.Disjunct chis) = false \/
                unspineL chis = None) /\
               psi = Wide.FAtom (ReducedN.Disjunct chis) (toWVS ws)))) \/
        (exists m, s = (ReducedN.Orig m, ReducedV.Bot) /\
           Wide.Source.NSet.In (ReducedN.Orig m) (names0 I') /\
           ~ C.PackageSet.In s (C.inst_real I') /\
           psi = Wide.FAtom (ReducedN.Orig m) Wide.VSet.empty).
    Proof.
      intros x I' s psi; unfold lift; cbn [Wide.inst_deps].
      rewrite Wide.DependencyRel.union_spec, mem_depsW, mem_placeholderDeps,
        mem_placeholders.
      split.
      - intros [(h & He & Hd & ->) | [(m & -> & Hn & HR) ->]].
        + left; exists h; split; [exact He |]; split; [exact Hd |].
          destruct h as [[m | chis] ws]; cbn [liftFormula].
          * destruct (C.VSet.mem ReducedV.Bot ws && botRec I' m) eqn:B.
            -- left; exists m, ws; apply andb_true_iff in B.
               destruct B as [B1 B2]; split; [reflexivity |].
               split; [apply C.VSet.mem_spec; exact B1 |].
               split; [apply botRec_spec; exact B2 | reflexivity].
            -- right; left; exists m, ws; split; [reflexivity |].
               split; [| reflexivity]; intros [H1 H2].
               rewrite (proj2 (C.VSet.mem_spec _ _) H1),
                 (proj2 (botRec_spec _ _) H2) in B; discriminate B.
          * destruct (dnName I' (ReducedN.Disjunct chis)) eqn:Dn;
              destruct (unspineL chis) as [u |] eqn:Hu.
            -- right; right; left; exists chis, ws, u.
               split; [reflexivity | split; [exact Dn |]].
               split; [exact Hu | reflexivity].
            -- right; right; right; exists chis, ws.
               split; [reflexivity | split; [right; exact Hu | reflexivity]].
            -- right; right; right; exists chis, ws.
               split; [reflexivity | split; [left; exact Dn | reflexivity]].
            -- right; right; right; exists chis, ws.
               split; [reflexivity | split; [left; exact Dn | reflexivity]].
        + right; exists m; split; [reflexivity |].
          split; [exact Hn | split; [exact HR | reflexivity]].
      - intros [(h & He & Hd & Hc) | (m & -> & Hn & HR & ->)].
        + left; exists h; split; [exact He |]; split; [exact Hd |].
          destruct Hc as [(m & ws & -> & Hb & Hr & ->)
                         | [(m & ws & -> & Hn & ->)
                         | [(chis & ws & u & -> & Dn & Hu & ->)
                         | (chis & ws & -> & Hn & ->)]]];
            cbn [liftFormula].
          * rewrite (proj2 (C.VSet.mem_spec _ _) Hb),
              (proj2 (botRec_spec _ _) Hr); reflexivity.
          * destruct (C.VSet.mem ReducedV.Bot ws && botRec I' m) eqn:B;
              [| reflexivity].
            exfalso; apply Hn; apply andb_true_iff in B.
            destruct B as [B1 B2]; split;
              [apply C.VSet.mem_spec; exact B1 | apply botRec_spec; exact B2].
          * rewrite Dn, Hu; reflexivity.
          * destruct Hn as [Hn | Hn]; rewrite Hn; [reflexivity |].
            destruct (dnName I' (ReducedN.Disjunct chis)); reflexivity.
        + right; split; [| reflexivity].
          exists m; split; [reflexivity | split; assumption].
    Qed.

    Lemma botRecognised_spec : forall I' m,
        botRecognised I' m = true <->
        BotRecP I' m /\ Wide.Source.NSet.In (ReducedN.Orig m) (names0 I').
    Proof.
      intros I' m; unfold botRecognised.
      rewrite andb_true_iff, botRec_spec, Wide.Source.NSet.mem_spec.
      reflexivity.
    Qed.

    Lemma real_lift_cases : forall x I' y,
        Wide.PackageSet.In y (Wide.inst_real (lift x I')) ->
        (C.PackageSet.In y (C.inst_real I') /\ dropped I' y = false /\
         forall m, y = (ReducedN.Orig m, ReducedV.Bot) -> botRecognised I' m =
           false)
        \/ (exists m, y = (ReducedN.Orig m, ReducedV.Bot) /\
              Wide.Source.NSet.In (ReducedN.Orig m) (names0 I') /\
              ~ C.PackageSet.In y (C.inst_real I')).
    Proof.
      intros x I' y H; apply mem_liftReal in H.
      destruct H as [H | [H | H]].
      - apply mem_realBase in H; destruct H as [Hy [Hd Hb]]; left.
        split; [exact Hy |]; split; [exact Hd |].
        intros m ->; discriminate Hb.
      - apply mem_keptBots in H; destruct H as [m [-> [Hy E]]]; left.
        split; [exact Hy |]; split; [reflexivity |].
        intros m' E'; injection E' as <-; exact E.
      - right; apply mem_placeholders; exact H.
    Qed.

    Lemma recognised_not_real : forall x I' m,
        botRecognised I' m = true ->
        ~ Wide.PackageSet.In (ReducedN.Orig m, ReducedV.Bot)
          (Wide.inst_real (lift x I')).
    Proof.
      intros x I' m E H; apply real_lift_cases in H.
      destruct H as [[_ [_ H]] | [m' [E' [_ Hn]]]].
      - rewrite (H m eq_refl) in E; discriminate E.
      - injection E' as <-; apply botRecognised_spec in E.
        exact (Hn (proj1 (proj1 E))).
    Qed.

    Lemma names0_lift : forall x I' n,
        Wide.Source.NSet.In n (names0 I') ->
        Wide.Source.NSet.In n (wNames (lift x I')).
    Proof.
      intros x I' n H; unfold names0, wNames in *.
      rewrite Wide.Reduction.mem_instNames, Wide.Reduction.mem_depNames
        in H |- *.
      destruct H as [[u Hu] | [p [psi [Hd Hn]]]].
      - left; exists u; apply mem_liftReal; left; exact Hu.
      - right; exists p, psi; split; [apply mem_liftDeps; left; exact Hd |].
        exact Hn.
    Qed.

    Lemma wNames_lift : forall x I' m,
        Wide.Source.NSet.In (ReducedN.Orig m) (wNames (lift x I')) ->
        Wide.Source.NSet.In (ReducedN.Orig m) (names0 I') \/
        Wide.PackageSet.In (ReducedN.Orig m, ReducedV.Bot) (keptBots I').
    Proof.
      intros x I' m H; unfold wNames, names0 in *.
      rewrite Wide.Reduction.mem_instNames, Wide.Reduction.mem_depNames in H.
      rewrite Wide.Reduction.mem_instNames, Wide.Reduction.mem_depNames.
      destruct H as [[u Hu] | [p [psi [Hd Hn]]]].
      - apply mem_liftReal in Hu; destruct Hu as [Hu | [Hu | Hu]].
        + left; left; exists u; exact Hu.
        + right; apply mem_keptBots in Hu; destruct Hu as [m' [E [Hy Hb]]].
          injection E as <- ->; apply mem_keptBots; exists m; auto.
        + apply mem_placeholders in Hu; destruct Hu as [m' [E [Hn _]]].
          injection E as <- _; unfold names0 in Hn.
          rewrite Wide.Reduction.mem_instNames, Wide.Reduction.mem_depNames
            in Hn.
          left; exact Hn.
      - apply mem_liftDeps in Hd; destruct Hd as [Hd | Hd].
        + left; right; exists p, psi; auto.
        + apply mem_placeholderDeps in Hd; destruct Hd as [Hp ->].
          apply mem_placeholders in Hp; destruct Hp as [m' [-> [Hm _]]].
          cbn [Wide.Reduction.fnames fst] in Hn.
          apply Wide.Source.NSet.singleton_spec in Hn; injection Hn as ->.
          unfold names0 in Hm.
          rewrite Wide.Reduction.mem_instNames, Wide.Reduction.mem_depNames
            in Hm.
          left; exact Hm.
    Qed.

    Lemma padded_rec : forall x I' m,
        Wide.Source.NSet.In (ReducedN.Orig m) (wNames (lift x I')) ->
        ~ Wide.PackageSet.In (ReducedN.Orig m, ReducedV.Bot)
          (Wide.inst_real (lift x I')) ->
        botRecognised I' m = true.
    Proof.
      intros x I' m Hn Hr.
      destruct (wNames_lift x I' m Hn) as [H | H];
        [| exfalso; apply Hr, mem_liftReal; right; left; exact H].
      destruct (botRecognised I' m) eqn:E; [reflexivity | exfalso].
      destruct (C.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                (C.inst_real I'))
        eqn:Em; apply Hr, mem_liftReal; right.
      - left; apply mem_keptBots; exists m; split; [reflexivity |].
        split; [apply C.PackageSet.mem_spec; exact Em | exact E].
      - right; apply mem_placeholders; exists m; split; [reflexivity |].
        split; [exact H |]; intro Hy; apply C.PackageSet.mem_spec in Hy.
        congruence.
    Qed.

    Lemma padded_lift : forall x I' m,
        C.PackageSet.In (ReducedN.Orig m, ReducedV.Bot) (C.inst_real I') ->
        (padded (lift x I') m = true <-> botRecognised I' m = true).
    Proof.
      intros x I' m Hm; unfold padded.
      rewrite andb_true_iff, Wide.Source.NSet.mem_spec, negb_true_iff,
        <- Bool.not_true_iff_false, Wide.PackageSet.mem_spec.
      split.
      - intros [Hn Hr]; exact (padded_rec x I' m Hn Hr).
      - intro E; split; [| exact (recognised_not_real x I' m E)].
        apply names0_lift, botRecognised_spec; exact E.
    Qed.

    (* What the lift's formulas give rise to. *)
    Lemma liftFormula_arising : forall I' h a p y,
        fromWF (liftFormula I' h) = Some a ->
        C.PackageSet.In y (arisingPkgs p a) ->
        exists chis u, fst h = ReducedN.Disjunct chis /\
          dnName I' (ReducedN.Disjunct chis) = true /\ unspineL chis = Some u /\
          a = u /\ liftFormula I' h = embedF u.
    Proof.
      intros I' [[m | chis] ws] a p y Hf Hy; cbn [liftFormula] in Hf |- *.
      - destruct (C.VSet.mem ReducedV.Bot ws && botRec I' m).
        + rewrite fromWF_embedF in Hf; injection Hf as <-.
          cbn [arisingPkgs arisingNeg] in Hy.
          destruct (C.PackageSet.empty_spec Hy).
        + cbn [fromWF] in Hf; destruct (origVS (toWVS ws)); [| discriminate Hf].
          injection Hf as <-; cbn [arisingPkgs] in Hy.
          destruct (C.PackageSet.empty_spec Hy).
      - destruct (dnName I' (ReducedN.Disjunct chis)) eqn:E;
          destruct (unspineL chis) as [u |] eqn:Hu;
          try (cbn [fromWF] in Hf; discriminate Hf).
        rewrite fromWF_embedF in Hf; injection Hf as <-.
        exists chis, u; rewrite E, Hu; auto.
    Qed.

    Lemma recDisj_lift : forall x I' chis,
        recDisj (lift x I') chis = true <->
        dnName I' (ReducedN.Disjunct chis) = true.
    Proof.
      intros x I' chis; rewrite recDisj_spec; split.
      - intros (p & psi & a & q & Hd & Ha & Hq & Eq).
        apply mem_liftDeps in Hd; destruct Hd as [Hd | Hd].
        + apply mem_depsW in Hd; destruct Hd as [h [_ [_ ->]]].
          destruct (liftFormula_arising _ _ _ _ _ Ha Hq)
            as (chis0 & u & _ & Hdn & Hu & -> & _).
          destruct (dn_good _ _ Hdn) as [u' Hg].
          destruct Hg as (Hu' & _ & _ & Hall & _).
          rewrite Hu in Hu'; injection Hu' as <-.
          rewrite <- arisingOf_eq in Hq.
          destruct (Hall q Hq) as (_ & _ & Hdr).
          apply dropped_spec in Hdr; destruct Hdr as [chis' [E Hdn']].
          rewrite Eq in E; injection E as <-; exact Hdn'.
        + apply mem_placeholderDeps in Hd; destruct Hd as [Hp ->].
          apply mem_placeholders in Hp; destruct Hp as [m [-> _]].
          cbn [fst fromWF] in Ha; destruct (origVS Wide.VSet.empty);
            [| discriminate Ha].
          injection Ha as <-; cbn [arisingPkgs] in Hq.
          destruct (C.PackageSet.empty_spec Hq).
      - intro H; destruct (proj1 (dnName_spec _ _) H)
          as (q & chis0 & ws0 & u0 & Hd & Ho & Ha & Hu0 & [v Hv]).
        assert (Hdn0 : dnName I' (ReducedN.Disjunct chis0) = true).
        { apply dnName_spec; exists q, chis0, ws0, u0.
          split; [exact Hd |]; split; [exact Ho |]; split; [exact Ha |].
          split; [exact Hu0 |]; exists (ReducedV.Idx 0).
          destruct Ha as [u0' [Hu0' [Htop _]]].
          rewrite Hu0 in Hu0'; injection Hu0' as <-; exact Htop. }
        exists q, (embedF u0), u0, (ReducedN.Disjunct chis, v).
        split; [| split; [apply fromWF_embedF |]].
        + apply mem_liftDeps; left; apply mem_depsW.
          exists (ReducedN.Disjunct chis0, ws0); split; [exact Hd |].
          split.
          * destruct q as [[m | c] w]; [reflexivity | discriminate Ho].
          * cbn [liftFormula]; rewrite Hdn0, Hu0; reflexivity.
        + split; [rewrite <- arisingOf_eq; exact Hv | reflexivity].
    Qed.

    Lemma decodeW_lift : forall x I' S' y,
        C.PackageSet.Subset S' (C.inst_real I') ->
        (Wide.PackageSet.In y (decodeW (lift x I') S') <->
         C.PackageSet.In y S' /\
         Wide.PackageSet.In y (Wide.inst_real (lift x I'))).
    Proof.
      intros x I' S' y Hsub; unfold decodeW; rewrite SOd'.mem_filterMap.
      split.
      - intros [q [Hq Hf]]; destruct q as [[m | chis] v].
        + destruct v as [v | i |]; cbn beta iota in Hf.
          * injection Hf as <-; split; [exact Hq |].
            apply mem_liftReal; left; apply mem_realBase.
            split; [exact (Hsub _ Hq) |]; split; reflexivity.
          * injection Hf as <-; split; [exact Hq |].
            apply mem_liftReal; left; apply mem_realBase.
            split; [exact (Hsub _ Hq) |]; split; reflexivity.
          * destruct (padded (lift x I') m) eqn:E; [discriminate Hf |].
            injection Hf as <-; split; [exact Hq |].
            apply mem_liftReal; right; left; apply mem_keptBots.
            exists m; split; [reflexivity |]; split; [exact (Hsub _ Hq) |].
            destruct (botRecognised I' m) eqn:Eb; [| reflexivity].
            apply (padded_lift x I' m (Hsub _ Hq)) in Eb; congruence.
        + cbn beta iota in Hf.
          destruct (recDisj (lift x I') chis) eqn:E; [discriminate Hf |].
          injection Hf as <-; split; [exact Hq |].
          apply mem_liftReal; left; apply mem_realBase.
          split; [exact (Hsub _ Hq) |]; split; [| reflexivity].
          unfold dropped, fromCore; cbn [fst].
          destruct (dnName I' (ReducedN.Disjunct chis)) eqn:Ed; [| reflexivity].
          apply (recDisj_lift x) in Ed; congruence.
      - intros [Hy Hr]; exists y; split; [exact Hy |].
        destruct y as [[m | chis] v].
        + destruct v as [v | i |]; cbn beta iota; try reflexivity.
          destruct (padded (lift x I') m) eqn:E; [| reflexivity].
          exfalso; apply (padded_lift x I' m (Hsub _ Hy)) in E.
          exact (recognised_not_real x I' m E Hr).
        + cbn beta iota.
          destruct (recDisj (lift x I') chis) eqn:E; [| reflexivity].
          exfalso; apply recDisj_lift in E.
          destruct (real_lift_cases x I' _ Hr) as [[_ [Hd _]] | [m [Em _]]];
            [| discriminate Em].
          unfold dropped in Hd; cbn [fst] in Hd; congruence.
    Qed.

    Lemma mem_toWVS : forall ws w, Wide.VSet.In w (toWVS ws) <-> C.VSet.In w ws.
    Proof.
      intros ws w; unfold toWVS; rewrite SOcw.mem_map; split.
      - intros [w' [H ->]]; exact H.
      - intro H; exists w; auto.
    Qed.

    (* A recognised label's encoding, from an edge into it, is in I'. *)
    Lemma label_edges : forall I' p chis u ws,
        GoodP I' chis u -> dropped I' p = false ->
        C.DependencyRel.In (p, (ReducedN.Disjunct chis, ws)) (C.inst_deps I') ->
        forall d, C.DependencyRel.In d
                    (encode (liftVq (C.inst_real I')) p u) ->
          C.DependencyRel.In d (C.inst_deps I').
    Proof.
      intros I' p chis u ws Hg Hp Hd [s h] He.
      pose proof Hg as (Hu & [a [b Eu]] & Hs & Hall & Hed & _ & _).
      set (Vq := liftVq (C.inst_real I')) in *.
      assert (Htop : C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx 0)
                       (arisingOf u)).
      { apply (top_arising chis u 0 Hu (ex_intro _ a (ex_intro _ b Eu)) Hs).
        subst u; cbn [spine] in Hs; rewrite <- Hs; cbn [length]; lia. }
      assert (Hws : ws = idxSet (length chis))
        by exact (Hed p _ ws Hd (ex_intro _ (ReducedV.Idx 0) Htop) chis
                  eq_refl).
      assert (Hnot : ~ C.PackageSet.In p (arisingPkgs p u)).
      { intro H; rewrite <- arisingOf_eq in H.
        destruct (Hall p H) as (_ & _ & E); congruence. }
      destruct (proj1 (encode_sources Vq u) p s h He) as [-> | Ha].
      - subst u; cbn [encode] in He; apply C.DependencyRel.add_spec in He.
        destruct He as [E | He].
        + injection E as ->; cbn [spine] in Hs; subst ws.
          rewrite <- Hs in Hd; exact Hd.
        + exfalso; apply Hnot; cbn [arisingPkgs].
          rewrite !C.PackageSet.union_spec.
          apply C.DependencyRel.union_spec in He; destruct He as [He | He].
          * destruct (proj1 (encode_sources Vq a) _ _ _ He) as [-> | H'];
              [left; apply mem_idxPkgs; exists 0; split;
                [cbn; lia | reflexivity]
              | right; left; exact H'].
          * destruct (proj1 (proj2 (proj2 (encode_sources Vq b))) _ _ _ _ He)
              as [H' | [j [-> [Hj1 Hj2]]]]; [right; right; exact H' |].
            left; apply mem_idxPkgs; exists j; split;
              [cbn [length]; lia | reflexivity].
      - assert (Ha' := Ha); rewrite <- arisingOf_eq in Ha'.
        destruct (Hall s Ha') as (_ & (chis' & i & chi & Es & Hc & Hown) & _).
        subst s; apply Hown.
        apply (own_encode Vq p u chis' i chi h Ha Hc).
        + intro E; rewrite <- E in Hp.
          destruct (Hall _ Ha') as (_ & _ & E'); congruence.
        + exact He.
    Qed.

    Lemma root_lift : forall x I',
        C.PackageSet.In (C.inst_root I') (C.inst_real I') ->
        Wide.PackageSet.In (C.inst_root I') (Wide.inst_real (lift x I')).
    Proof.
      intros x I' Hr; apply mem_liftReal.
      destruct (C.inst_root I') as [[m | chis] v] eqn:Er.
      - destruct v as [v | i |].
        + left; apply mem_realBase; split; [exact Hr |]; split; reflexivity.
        + left; apply mem_realBase; split; [exact Hr |]; split; reflexivity.
        + right; left; apply mem_keptBots; exists m; split; [reflexivity |].
          split; [exact Hr |].
          destruct (botRecognised I' m) eqn:E; [| reflexivity].
          apply botRecognised_spec in E; destruct E as [(_ & _ & _ & Hn) _].
          contradiction.
      - left; apply mem_realBase; split; [exact Hr |]; split; [| reflexivity].
        unfold dropped; cbn [fst].
        destruct (dnName I' (ReducedN.Disjunct chis)) eqn:E; [| reflexivity].
        destruct (dn_good _ _ E) as [u Hg].
        destruct Hg as (Hu & [a [b Eu]] & Hs & _ & _ & _ & Hroot).
        exfalso; apply (Hroot (ReducedV.Idx 0)); rewrite Er; cbn [fst].
        apply (top_arising chis u 0 Hu (ex_intro _ a (ex_intro _ b Eu)) Hs).
        subst u; cbn [spine] in Hs; rewrite <- Hs; cbn [length]; lia.
    Qed.

    Theorem lift_complete : forall x I', K.Complete (lift x I') I'.
    Proof.
      intros x I' S' HS'.
      assert (Hsub := C.res_subset _ _ HS').
      assert (HD : forall y,
          Wide.PackageSet.In y (decodeW (lift x I') S') <->
          C.PackageSet.In y S' /\
          Wide.PackageSet.In y (Wide.inst_real (lift x I')))
        by (intro y; apply decodeW_lift; exact Hsub).
      assert (Horig : origPart (decodeW (lift x I') S') =
                      packageFormulaResolution S').
      { apply PF.PackageSet.ext; intros [m v].
        rewrite mem_origPart, HD, mem_packageFormulaResolution; split;
          [tauto |].
        intro H; split; [exact H |]; apply mem_liftReal; left.
        apply mem_realBase; split; [exact (Hsub _ H) |]; split; reflexivity. }
      assert (HS'' : C.IsResolution
                       (C.MkInst (C.inst_real I') (C.inst_deps I')
                          (C.inst_root I')) S')
        by (destruct I'; exact HS').
      constructor.
      - intros y Hy; apply HD in Hy; exact (proj2 Hy).
      - apply HD; change (Wide.inst_root (lift x I')) with (C.inst_root I').
        split; [exact (C.res_root_mem _ _ HS') |].
        apply (root_lift x), Hsub, (C.res_root_mem _ _ HS').
      - intros p Hp psi Hd; apply HD in Hp; destruct Hp as [HpS Hpr].
        apply mem_liftDeps in Hd; destruct Hd as [Hd | Hd].
        + apply mem_depsW in Hd; destruct Hd as [[n ws] [Hd [Hnd ->]]].
          destruct (C.res_dep_closure _ _ HS' p HpS n ws Hd) as [w [Hw Hnw]].
          destruct n as [m | chis]; cbn [liftFormula].
          * destruct (C.VSet.mem ReducedV.Bot ws && botRec I' m) eqn:Eb.
            -- apply andb_true_iff in Eb; destruct Eb as [_ Erec].
               apply botRec_spec in Erec.
               destruct Erec as (_ & _ & Hj & _).
               apply sat_read; rewrite Horig; cbn [PF.Satisfies].
               intros [u [Hu Hm]]; apply PF.VSet.diff_spec in Hu.
               destruct Hu as [_ Hu]; apply Hu.
               apply mem_packageFormulaResolution in Hm.
               apply Lifting.mem_decodeVS.
               destruct w as [u' | i |].
               ++ assert (E := C.res_version_unique _ _ HS' _ _ _ Hm Hnw).
                  injection E as ->; exact Hw.
               ++ exfalso; exact (Hj i (Hsub _ Hnw)).
               ++ assert (E := C.res_version_unique _ _ HS' _ _ _ Hm Hnw).
                  discriminate E.
            -- cbn [Wide.Satisfies]; exists w; split;
                 [apply mem_toWVS; exact Hw |].
               apply HD; split; [exact Hnw |]; apply mem_liftReal.
               destruct w as [u | i |].
               ++ left; apply mem_realBase; split; [exact (Hsub _ Hnw) |].
                  split; reflexivity.
               ++ left; apply mem_realBase; split; [exact (Hsub _ Hnw) |].
                  split; reflexivity.
               ++ right; left; apply mem_keptBots; exists m; split;
                    [reflexivity |]; split; [exact (Hsub _ Hnw) |].
                  assert (Hb : C.VSet.mem ReducedV.Bot ws = true)
                    by (apply C.VSet.mem_spec; exact Hw).
                  rewrite Hb in Eb; cbn [andb] in Eb.
                  unfold botRecognised; rewrite Eb; reflexivity.
          * destruct (dnName I' (ReducedN.Disjunct chis)) eqn:Edn;
              destruct (unspineL chis) as [u |] eqn:Hu.
            -- destruct (dn_good _ _ Edn) as [u' Hg].
               assert (Hu' := proj1 Hg); rewrite Hu in Hu'.
               injection Hu' as <-.
               apply sat_read; rewrite Horig.
               refine (encode_satisfies _ _ _ S' _ HS''
                         (agreesOn_resolution S') (liftVq (C.inst_real I'))
                         p u _ HpS).
               intros d Hd'; exact (label_edges I' p chis u ws Hg Hnd Hd d Hd').
            -- destruct (dn_good _ _ Edn) as [u' Hg].
               assert (Hu' := proj1 Hg); rewrite Hu in Hu'; discriminate Hu'.
            -- cbn [Wide.Satisfies]; exists w; split;
                 [apply mem_toWVS; exact Hw |].
               apply HD; split; [exact Hnw |]; apply mem_liftReal; left.
               apply mem_realBase; split; [exact (Hsub _ Hnw) |].
               split; [unfold dropped; cbn [fst]; exact Edn | reflexivity].
            -- cbn [Wide.Satisfies]; exists w; split;
                 [apply mem_toWVS; exact Hw |].
               apply HD; split; [exact Hnw |]; apply mem_liftReal; left.
               apply mem_realBase; split; [exact (Hsub _ Hnw) |].
               split; [unfold dropped; cbn [fst]; exact Edn | reflexivity].
        + apply mem_placeholderDeps in Hd; destruct Hd as [Hp' _].
          apply mem_placeholders in Hp'; destruct Hp' as [m [-> [_ Hn]]].
          exfalso; exact (Hn (Hsub _ HpS)).
      - intros n v v' Hv Hv'; apply HD in Hv, Hv'.
        exact (C.res_version_unique _ _ HS' n v v' (proj1 Hv) (proj1 Hv')).
    Qed.

    Lemma mem_witnessesW : forall J S y,
        C.PackageSet.In y (witnessesW J S) <->
        exists p psi a, Wide.DependencyRel.In (p, psi) (Wide.inst_deps J) /\
          Wide.PackageSet.In p S /\ fromWF psi = Some a /\
          C.PackageSet.In y (witnessSet (origPart S) a).
    Proof.
      intros J S y; unfold witnessesW; rewrite SOwd.mem_unionMap; split.
      - intros [[p psi] [Hd Hy]]; cbn beta iota in Hy.
        destruct (Wide.PackageSet.mem p S) eqn:Hp;
          [| destruct (C.PackageSet.empty_spec Hy)].
        destruct (fromWF psi) as [a |] eqn:Ha;
          [| destruct (C.PackageSet.empty_spec Hy)].
        exists p, psi, a; split; [exact Hd |].
        split; [apply Wide.PackageSet.mem_spec; exact Hp |]; auto.
      - intros (p & psi & a & Hd & Hp & Ha & Hy); exists (p, psi).
        split; [exact Hd |]; cbn beta iota.
        apply Wide.PackageSet.mem_spec in Hp; rewrite Hp, Ha; exact Hy.
    Qed.

    Lemma spine_fnames : forall u i chi,
        nth_error (spine u) i = Some chi -> NSet.Subset (fnames chi) (fnames u).
    Proof.
      intro u; induction u as [m vs | a _ b _ | a _ b IHb | a _];
        intros i chi H; cbn [spine] in H.
      all: try (destruct i as [| i]; cbn [nth_error] in H;
                [injection H as <-; intros y Hy; exact Hy
                | destruct i; cbn in H; discriminate H]).
      destruct i as [| i]; cbn [nth_error] in H.
      - injection H as <-; sub_tac.
      - intros y Hy; cbn [fnames]; apply NSet.union_spec; right.
        exact (IHb i chi H y Hy).
    Qed.

    (* A witness the encoding adds comes from a recognised label at a chosen
       package, whose formula the resolution satisfies. *)
    Lemma wit_lift : forall x I' S y,
        Wide.IsResolution (lift x I') S ->
        C.PackageSet.In y (witnessesW (lift x I') S) ->
        exists p chis u, Wide.PackageSet.In p S /\ GoodP I' chis u /\
          Wide.DependencyRel.In (p, embedF u) (depsW I') /\
          PF.Satisfies (origPart S) u /\
          C.PackageSet.Subset (witnessSet (origPart S) u)
            (witnessesW (lift x I') S) /\
          C.PackageSet.In y (witnessSet (origPart S) u).
    Proof.
      intros x I' S y HS Hy; apply mem_witnessesW in Hy.
      destruct Hy as (p & psi & a & Hd & Hp & Ha & Hy).
      assert (Hya := witnessSet_subset_arisingPkgs _ p a _ Hy).
      apply mem_liftDeps in Hd; destruct Hd as [Hd | Hd].
      - apply mem_depsW in Hd; destruct Hd as [h [Hd [Hnd ->]]].
        destruct (liftFormula_arising _ _ _ _ _ Ha Hya)
          as (chis & u & _ & Hdn & Hu & -> & Ef).
        destruct (dn_good _ _ Hdn) as [u' Hg].
        assert (Hu' := proj1 Hg); rewrite Hu in Hu'; injection Hu' as <-.
        assert (Hdw : Wide.DependencyRel.In (p, embedF u) (depsW I')).
        { apply mem_depsW; exists h; split; [exact Hd |].
          split; [exact Hnd | symmetry; exact Ef]. }
        exists p, chis, u; split; [exact Hp |]; split; [exact Hg |].
        split; [exact Hdw |]; split.
        + apply sat_read, (Wide.res_formula_closure _ _ HS p Hp).
          apply mem_liftDeps; left; exact Hdw.
        + split; [| exact Hy].
          intros z Hz; apply mem_witnessesW; exists p, (embedF u), u.
          split; [apply mem_liftDeps; left; exact Hdw |].
          split; [exact Hp |]; split; [apply fromWF_embedF | exact Hz].
      - apply mem_placeholderDeps in Hd; destruct Hd as [Hph ->].
        apply mem_placeholders in Hph; destruct Hph as [m [-> _]].
        cbn [fst fromWF] in Ha; destruct (origVS Wide.VSet.empty);
          [| discriminate Ha].
        injection Ha as <-; cbn [arisingPkgs] in Hya.
        destruct (C.PackageSet.empty_spec Hya).
    Qed.

    Lemma wit_dropped : forall x I' S y,
        Wide.IsResolution (lift x I') S ->
        C.PackageSet.In y (witnessesW (lift x I') S) ->
        dropped I' y = true.
    Proof.
      intros x I' S y HS Hy.
      destruct (wit_lift x I' S y HS Hy)
        as (p & chis & u & _ & Hg & _ & _ & _ & Hyu).
      destruct Hg as (_ & _ & _ & Hall & _).
      apply Hall; rewrite (arisingOf_eq p).
      exact (witnessSet_subset_arisingPkgs _ p u _ Hyu).
    Qed.

    Theorem lift_sound : forall x I', K.Sound (lift x I') I'.
    Proof.
      intros x I' S HS.
      set (SP := origPart S).
      set (Vq := liftVq (C.inst_real I')).
      assert (Hph : forall y, Wide.PackageSet.In y S ->
                ~ Wide.PackageSet.In y (placeholders I')).
      { intros y Hy Hp.
        assert (Hd : Wide.DependencyRel.In
                       (y, Wide.FAtom (fst y) Wide.VSet.empty)
                       (Wide.inst_deps (lift x I')))
          by (apply mem_liftDeps; right; apply mem_placeholderDeps; auto).
        destruct (Wide.res_formula_closure _ _ HS y Hy _ Hd) as [v [Hv _]].
        exact (Wide.VSet.empty_spec Hv). }
      assert (HSR : forall y, Wide.PackageSet.In y S ->
                C.PackageSet.In y (C.inst_real I') /\ dropped I' y = false /\
                forall m, y = (ReducedN.Orig m, ReducedV.Bot) ->
                  botRecognised I' m = false).
      { intros y Hy.
        destruct (real_lift_cases x I' y (Wide.res_subset _ _ HS y Hy))
          as [H | [m [-> [Hn Hr]]]]; [exact H |].
        exfalso; apply (Hph _ Hy), mem_placeholders; exists m; auto. }
      assert (Hedge : forall y h, Wide.PackageSet.In y S ->
                C.DependencyRel.In (y, h) (C.inst_deps I') ->
                Wide.Satisfies S (liftFormula I' h)).
      { intros y h Hy Hd; apply (Wide.res_formula_closure _ _ HS y Hy).
        apply mem_liftDeps; left; apply mem_depsW; exists h.
        split; [exact Hd |]; split; [exact (proj1 (proj2 (HSR y Hy))) |].
        reflexivity. }
      assert (Hjunk : forall m w, Wide.PackageSet.In (ReducedN.Orig m, w) S ->
                botRecognised I' m = true -> exists u, w = ReducedV.Orig u).
      { intros m w Hw Hb; destruct w as [u | i |]; [exists u; reflexivity | |].
        - apply botRecognised_spec in Hb; destruct Hb as [(_ & _ & Hj & _) _].
          exfalso; exact (Hj i (proj1 (HSR _ Hw))).
        - rewrite (proj2 (proj2 (HSR _ Hw)) m eq_refl) in Hb.
          discriminate Hb. }
      assert (Hpad : forall m, botRecognised I' m = true ->
                (forall u,
                   ~ Wide.PackageSet.In (ReducedN.Orig m, ReducedV.Orig u) S) ->
                C.PackageSet.In (ReducedN.Orig m, ReducedV.Bot)
                  (paddingW (lift x I') S)).
      { intros m Hb Hn; unfold paddingW; apply SOwn.mem_filterMap.
        exists (ReducedN.Orig m); split.
        - apply Wide.Source.mem_absentIn; split.
          + apply names0_lift, (proj2 (proj1 (botRecognised_spec _ _) Hb)).
          + intros w Hw; destruct (Hjunk m w Hw Hb) as [u ->].
            exact (Hn u Hw).
        - destruct (Wide.PackageSet.mem (ReducedN.Orig m, ReducedV.Bot)
                      (Wide.inst_real (lift x I'))) eqn:E; [| reflexivity].
          apply Wide.PackageSet.mem_spec in E.
          exfalso; exact (recognised_not_real x I' m Hb E). }
      set (Erec := C.PackageSet.union (SOpt.map embedPkg SP)
                     (C.PackageSet.union (witnessesW (lift x I') S)
                        (paddingW (lift x I') S))).
      assert (HErec : C.PackageSet.Subset Erec (encodeW (lift x I') S)).
      { intros y Hy; unfold Erec in Hy; unfold encodeW.
        rewrite !C.PackageSet.union_spec in Hy |- *.
        destruct Hy as [Hy | Hy]; [left | right; exact Hy].
        apply SOpt.mem_map in Hy; destruct Hy as [p [Hp ->]].
        apply SOe.mem_map; exists (embedPkgW p); split; [| reflexivity].
        apply mem_origPart; exact Hp. }
      assert (Hemb : forall p, PF.PackageSet.In p SP ->
                C.PackageSet.In (embedPkg p) Erec).
      { intros p Hp; unfold Erec; apply C.PackageSet.union_spec; left.
        apply SOpt.mem_map; exists p; auto. }
      assert (HVq : forall m u, PF.PackageSet.In (m, u) SP ->
                PF.VSet.In u (Vq m)).
      { intros m u Hm; unfold Vq, liftVq; apply PF.Source.mem_versions.
        apply Lifting.mem_liftReal; apply mem_origPart in Hm.
        exact (proj1 (HSR _ Hm)). }
      assert (Hdisj : forall chs j,
                C.PackageSet.In (ReducedN.Disjunct chs, ReducedV.Idx j) Erec ->
                exists c, nth_error chs j = Some c /\ PF.Satisfies SP c /\
                  C.PackageSet.Subset (witnessSet SP c) Erec).
      { intros chs j Hj; unfold Erec in Hj.
        rewrite !C.PackageSet.union_spec in Hj.
        destruct Hj as [Hj | [Hj | Hj]].
        - apply SOpt.mem_map in Hj; destruct Hj as [[m v] [_ E]].
          discriminate E.
        - destruct (wit_lift x I' S _ HS Hj)
            as (p2 & chis2 & u2 & _ & _ & _ & Hsat2 & Hsub2 & Hj2).
          destruct (proj1 (witnessSet_disj_mono_aux SP u2) Hsat2 chs j Hj2)
            as [c [Hc2 [Hsc Hsubc]]].
          exists c; split; [exact Hc2 |]; split; [exact Hsc |].
          intros z Hz; unfold Erec; apply C.PackageSet.union_spec; right.
          apply C.PackageSet.union_spec; left; exact (Hsub2 _ (Hsubc _ Hz)).
        - unfold paddingW in Hj; apply SOwn.mem_filterMap in Hj.
          destruct Hj as [[m | c] [_ Hf]]; [| discriminate Hf].
          destruct (Wide.PackageSet.mem _ _); discriminate Hf. }
      constructor.
      - intros y Hy; apply mem_encodeW in Hy.
        destruct Hy as [Hy | [Hy | Hy]].
        + exact (proj1 (HSR y Hy)).
        + destruct Hy as (p & psi & a & Hd & Hp & Ha & Hy).
          assert (Hyw : C.PackageSet.In y (witnessesW (lift x I') S))
            by (apply mem_witnessesW; exists p, psi, a; auto).
          destruct (wit_lift x I' S y HS Hyw)
            as (p' & chis & u & _ & Hg & _ & _ & _ & Hyu).
          destruct Hg as (_ & _ & _ & Hall & _).
          apply Hall; rewrite (arisingOf_eq p').
          exact (witnessSet_subset_arisingPkgs _ p' u _ Hyu).
        + destruct Hy as (m & Hn & _ & Hr & ->).
          apply (padded_rec x I' m Hn), botRecognised_spec in Hr.
          exact (proj1 (proj1 Hr)).
      - apply mem_encodeW; left; exact (Wide.res_root_mem _ _ HS).
      - intros y Hy n ws Hd; apply mem_encodeW in Hy.
        destruct Hy as [Hy | [Hy | Hy]].
        + specialize (Hedge y (n, ws) Hy Hd).
          destruct n as [m | chis]; cbn [liftFormula] in Hedge.
          * destruct (C.VSet.mem ReducedV.Bot ws && botRec I' m) eqn:Eb.
            -- assert (Eb' := Eb); apply andb_true_iff in Eb'.
               destruct Eb' as [Ebot Erc]; apply C.VSet.mem_spec in Ebot.
               assert (Hb : botRecognised I' m = true).
               { apply botRecognised_spec; split;
                   [apply botRec_spec; exact Erc |].
                 unfold names0; apply Wide.Reduction.mem_instNames; right.
                 apply Wide.Reduction.mem_depNames.
                 exists y, (liftFormula I' (ReducedN.Orig m, ws)); split.
                 - apply mem_depsW; exists (ReducedN.Orig m, ws); split;
                     [exact Hd |].
                   split; [exact (proj1 (proj2 (HSR y Hy))) | reflexivity].
                 - cbn [liftFormula]; rewrite Eb; apply mem_fnamesW.
                   exists m; split; [reflexivity |].
                   apply NSet.singleton_spec; reflexivity. }
               apply sat_read in Hedge; cbn [PF.Satisfies] in Hedge.
               destruct (Wide.Source.hasNameb S (ReducedN.Orig m)) eqn:Eh.
               ++ apply Wide.Source.hasNameb_true in Eh; destruct Eh as [w Hw].
                  destruct (Hjunk m w Hw Hb) as [u ->].
                  exists (ReducedV.Orig u); split;
                    [| apply mem_encodeW; left; exact Hw].
                  apply Lifting.mem_decodeVS.
                  destruct (PF.VSet.mem u (Lifting.decodeVS ws)) eqn:Ed;
                    [apply PF.VSet.mem_spec; exact Ed |].
                  exfalso; apply Hedge; exists u; split.
                  ** apply PF.VSet.diff_spec; split.
                     --- apply HVq, mem_origPart; exact Hw.
                     --- intro H; apply PF.VSet.mem_spec in H; congruence.
                  ** apply mem_origPart; exact Hw.
               ++ pose proof (proj1 (Wide.Source.hasNameb_false S
                                       (ReducedN.Orig m)) Eh) as Eh'.
                  exists ReducedV.Bot; split; [exact Ebot |].
                  apply mem_encodeW; right; right; exists m.
                  split; [apply names0_lift, (proj2 (proj1
                            (botRecognised_spec _ _) Hb)) |].
                  split; [exact Eh' |].
                  split; [exact (recognised_not_real x I' m Hb) | reflexivity].
            -- cbn [Wide.Satisfies] in Hedge; destruct Hedge as [w [Hw Hnw]].
               exists w; split; [apply mem_toWVS; exact Hw |].
               apply mem_encodeW; left; exact Hnw.
          * destruct (dnName I' (ReducedN.Disjunct chis)) eqn:Edn;
              destruct (unspineL chis) as [u |] eqn:Hu.
            -- destruct (dn_good _ _ Edn) as [u' Hg].
               assert (Hu' := proj1 Hg); rewrite Hu in Hu'.
               injection Hu' as <-.
               pose proof Hg as (_ & [a [b Eu]] & Hs & _ & Hed & _).
               apply sat_read in Hedge.
               assert (Hne : length chis = Datatypes.S (length (spine b)))
                 by (subst u; cbn [spine] in Hs; rewrite <- Hs; reflexivity).
               assert (Htop : C.PackageSet.In
                                (ReducedN.Disjunct chis, ReducedV.Idx 0)
                                (arisingOf u)).
               { apply (top_arising chis u 0 Hu
                          (ex_intro _ a (ex_intro _ b Eu)) Hs); lia. }
               assert (Hws : ws = idxSet (length chis))
                 by exact (Hed y _ ws Hd (ex_intro _ (ReducedV.Idx 0) Htop) chis
                             eq_refl).
               exists (ReducedV.Idx (firstSatIdx SP (a :: spine b))); split.
               ++ rewrite Hws; apply mem_idxSet.
                  exists (firstSatIdx SP (a :: spine b)); split;
                    [| reflexivity].
                  rewrite Hne.
                  assert (Hl := firstSatIdx_lt SP (a :: spine b)
                                  ltac:(discriminate)).
                  cbn [length] in Hl; exact Hl.
               ++ apply mem_encodeW; right; left.
                  exists y, (embedF u), u; split.
                  ** apply mem_liftDeps; left; apply mem_depsW.
                     exists (ReducedN.Disjunct chis, ws); split; [exact Hd |].
                     split; [exact (proj1 (proj2 (HSR y Hy))) |].
                     cbn [liftFormula]; rewrite Edn, Hu; reflexivity.
                  ** split; [exact Hy |]; split; [apply fromWF_embedF |].
                     subst u; rewrite witnessSet_disj_eq.
                     apply C.PackageSet.add_spec; left.
                     cbn [spine] in Hs; rewrite Hs; reflexivity.
            -- destruct (dn_good _ _ Edn) as [u' Hg].
               assert (Hu' := proj1 Hg); rewrite Hu in Hu'; discriminate Hu'.
            -- cbn [Wide.Satisfies] in Hedge; destruct Hedge as [w [Hw Hnw]].
               exists w; split; [apply mem_toWVS; exact Hw |].
               apply mem_encodeW; left; exact Hnw.
            -- cbn [Wide.Satisfies] in Hedge; destruct Hedge as [w [Hw Hnw]].
               exists w; split; [apply mem_toWVS; exact Hw |].
               apply mem_encodeW; left; exact Hnw.
        + destruct Hy as (p & psi & a & Hdp & Hp & Ha & Hy).
          assert (Hyw : C.PackageSet.In y (witnessesW (lift x I') S))
            by (apply mem_witnessesW; exists p, psi, a; auto).
          destruct (wit_lift x I' S y HS Hyw)
            as (p' & chis & u & Hp' & Hg & Hdu & Hsat & Hwsub & Hyu).
          pose proof Hg as (_ & _ & _ & Hall & _ & Hbots & _).
          assert (Hya : C.PackageSet.In y (arisingOf u)).
          { rewrite (arisingOf_eq p').
            exact (witnessSet_subset_arisingPkgs _ p' u _ Hyu). }
          destruct (Hall y Hya) as (_ & (chis' & i & chi & -> & Hc & Hown) & _).
          apply Hown in Hd.
          assert (Hyr : C.PackageSet.In
                          (ReducedN.Disjunct chis', ReducedV.Idx i) Erec)
            by (unfold Erec; rewrite !C.PackageSet.union_spec; right; left;
                exact Hyw).
          destruct (Hdisj _ _ Hyr) as [c [Hc' [Hsc Hsubc]]].
          rewrite Hc in Hc'; injection Hc' as <-.
          assert (Hns : forall m, NSet.In m (fnames chi) ->
                    botRecognised I' m = true).
          { intros m Hm.
            destruct (nest_arisingOf u chis' (ReducedV.Idx i) Hya)
              as (u2 & _ & _ & Hs2 & _ & _ & HN2).
            apply botRecognised_spec; split.
            - apply Hbots, HN2, (spine_fnames u2 i chi); [| exact Hm].
              rewrite Hs2; exact Hc.
            - unfold names0; apply Wide.Reduction.mem_instNames; right.
              apply Wide.Reduction.mem_depNames; exists p', (embedF u).
              split; [exact Hdu |]; apply mem_fnamesW; exists m.
              split; [reflexivity |].
              apply HN2, (spine_fnames u2 i chi); [| exact Hm].
              rewrite Hs2; exact Hc. }
          assert (Hbot : forall m, NSet.In m (fnames chi) ->
                    PF.Absent.hasAbsent m = true ->
                    (forall u, ~ PF.PackageSet.In (m, u) SP) ->
                    C.PackageSet.In (ReducedN.Orig m, ReducedV.Bot) Erec).
          { intros m Hm _ Hnone; unfold Erec; rewrite !C.PackageSet.union_spec.
            right; right; apply Hpad; [exact (Hns m Hm) |].
            intros u0 Hu0; apply (Hnone u0), mem_origPart; exact Hu0. }
          assert (Htot : forall m, NSet.In m (fnames chi) ->
                    PF.Absent.hasAbsent m = false ->
                    exists u, PF.PackageSet.In (m, u) SP).
          { intros m _ Ha'; change (true = false) in Ha'; discriminate Ha'. }
          destruct (proj1 (encode_dep_closure_aux SP Vq (fnames chi) Erec
                             Hemb HVq Hbot Htot Hdisj chi (fun _ H => H))
                      (ReducedN.Disjunct chis', ReducedV.Idx i)
                      (or_intror (conj Hsc Hsubc)) _ n ws Hd Hyr)
            as [v [Hv Hnv]].
          exists v; split; [exact Hv | exact (HErec _ Hnv)].
        + destruct Hy as (m & Hn & _ & Hr & ->).
          apply (padded_rec x I' m Hn), botRecognised_spec in Hr.
          destruct Hr as [(_ & Hne & _) _]; exfalso; exact (Hne _ Hd).
      - intros n v v' Hv Hv'; apply mem_encodeW in Hv, Hv'.
        assert (Hwd : forall w,
                  C.PackageSet.In (n, w) (encodeW (lift x I') S) ->
                  (exists p psi a, Wide.DependencyRel.In (p, psi)
                     (Wide.inst_deps (lift x I')) /\ Wide.PackageSet.In p S /\
                     fromWF psi = Some a /\
                     C.PackageSet.In (n, w) (witnessSet (origPart S) a)) ->
                  dropped I' (n, w) = true /\
                  w = ReducedV.Idx (match n with
                                   | ReducedN.Disjunct chs => firstSatIdx SP chs
                                   | ReducedN.Orig _ => 0 end)).
        { intros w _ Hw.
          assert (Hyw : C.PackageSet.In (n, w) (witnessesW (lift x I') S))
            by (apply mem_witnessesW; exact Hw).
          split; [exact (wit_dropped x I' S _ HS Hyw) |].
          destruct Hw as (p & psi & a & _ & _ & _ & Hw).
          destruct n as [m | chs].
          - exfalso; exact (witnessSet_not_orig _ _ _ _ Hw).
          - exact (witnessSet_disjunct_det _ _ _ _ Hw). }
        destruct Hv as [Hv | [Hv | Hv]]; destruct Hv' as [Hv' | [Hv' | Hv']].
        + exact (Wide.res_version_unique _ _ HS n v v' Hv Hv').
        + exfalso; destruct (Hwd v' (proj2 (mem_encodeW _ _ _)
                               (or_intror (or_introl Hv'))) Hv') as [Hd _].
          assert (E := proj1 (proj2 (HSR _ Hv))); unfold dropped in E, Hd.
          cbn [fst] in E, Hd; congruence.
        + destruct Hv' as (m & _ & Hn & _ & E); injection E as -> ->.
          exfalso; exact (Hn v Hv).
        + exfalso; destruct (Hwd v (proj2 (mem_encodeW _ _ _)
                              (or_intror (or_introl Hv))) Hv) as [Hd _].
          assert (E := proj1 (proj2 (HSR _ Hv'))); unfold dropped in E, Hd.
          cbn [fst] in E, Hd; destruct n; congruence.
        + destruct (Hwd v (proj2 (mem_encodeW _ _ _)
                      (or_intror (or_introl Hv))) Hv) as [_ ->].
          destruct (Hwd v' (proj2 (mem_encodeW _ _ _)
                      (or_intror (or_introl Hv'))) Hv') as [_ ->].
          reflexivity.
        + exfalso; destruct (Hwd v (proj2 (mem_encodeW _ _ _)
                              (or_intror (or_introl Hv))) Hv) as [Hd _].
          destruct Hv' as (m & _ & _ & _ & E); injection E as -> _.
          discriminate Hd.
        + destruct Hv as (m & _ & Hn & _ & E); injection E as -> ->.
          exfalso; exact (Hn v' Hv').
        + exfalso; destruct (Hwd v' (proj2 (mem_encodeW _ _ _)
                               (or_intror (or_introl Hv'))) Hv') as [Hd _].
          destruct Hv as (m & _ & _ & _ & E); injection E as -> _.
          discriminate Hd.
        + destruct Hv as (m & _ & _ & _ & E); injection E as -> ->.
          destruct Hv' as (m' & _ & _ & _ & E'); injection E' as _ ->.
          reflexivity.
    Qed.

    (* Round-Trip: on the reduction's output every disjunct name and every
       absent package is recognised, and the lift is the embedded normal
       form. *)
    Lemma liftVq_reduce : forall I,
        liftVq (C.inst_real (reduce I)) = PF.Source.versions (PF.inst_real I).
    Proof.
      intro I; unfold liftVq, reduce; cbn [C.inst_real].
      rewrite Lifting.liftReal_reduceReal; reflexivity.
    Qed.

    Lemma botRecP_reduce : forall I m,
        NSet.In m (instNames (PF.inst_real I) (PF.inst_deps I)) ->
        BotRecP (reduce I) m.
    Proof.
      intros I m Hm; unfold reduce, BotRecP;
        cbn [C.inst_real C.inst_deps C.inst_root].
      split; [| split; [| split]].
      - apply mem_reduceReal; right; right; exists m.
        split; [exact Hm |]; split; reflexivity.
      - intros h H; apply C.mem_dependees in H.
        assert (H1 := eq_ind _ (fun t => C.DependeeSet.In h t) H _
                        (Locality.dependees_lookupAbsent I m)).
        exact (C.DependeeSet.empty_spec H1).
      - intros i H; apply mem_reduceReal in H.
        destruct H as [[p [_ E]] | [[p [psi [_ H]]] | [n [_ [_ E]]]]].
        + destruct p; discriminate E.
        + exact (arisingPkgs_not_orig _ _ _ _ H).
        + discriminate E.
      - destruct (PF.inst_root I); discriminate.
    Qed.

    Lemma idxP_reduce : forall I p n ws,
        C.DependencyRel.In (p, (n, ws)) (reduceDeps I) -> IdxP n ws.
    Proof.
      intros I p n ws H chis ->; apply mem_reduceDeps in H.
      destruct H as [q [psi [_ H]]].
      exact (proj1 (proj1 (encode_disj_targets _ psi) _ _ _ _ H)).
    Qed.

    Lemma ownP_reduce : forall I chis i,
        C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx i)
          (reduceReal I) ->
        i < length chis ->
        OwnP (liftVq (C.inst_real (reduce I))) (C.inst_deps (reduce I))
          (ReducedN.Disjunct chis, ReducedV.Idx i).
    Proof.
      intros I chis i Hy Hi; rewrite liftVq_reduce.
      destruct (nth_error chis i) as [chi |] eqn:Hc;
        [| apply nth_error_None in Hc; lia].
      exists chis, i, chi; split; [reflexivity |]; split; [exact Hc |].
      assert (E :=
              Locality.dependees_lookupDisjunct I chis (ReducedV.Idx i) Hy).
      cbn [Locality.disjAlt] in E; rewrite Hc in E.
      intro h; unfold reduce; cbn [C.inst_deps]; split; intro H;
        apply C.mem_dependees in H; apply C.mem_dependees.
      - exact (eq_ind _ (fun t => C.DependeeSet.In h t) H _ E).
      - exact (eq_ind _ (fun t => C.DependeeSet.In h t) H _ (eq_sym E)).
    Qed.

    Lemma agree_reduce : forall I p psi chis,
        PF.DependencyRel.In (p, psi) (PF.inst_deps I) ->
        C.PackageSet.In (ReducedN.Disjunct chis, ReducedV.Idx 0)
          (arisingPkgs (embedPkg p) psi) ->
        AgreeP (reduce I) chis.
    Proof.
      intros I p psi chis Hd Ha.
      destruct (proj1 (arising_nest psi) _ _ _ Ha)
        as (u & Hu & [a [b Eu]] & Hs & _ & HX & HN).
      exists u; split; [exact Hu |]; split.
      { apply (top_arising chis u 0 Hu (ex_intro _ a (ex_intro _ b Eu)) Hs).
        subst u; cbn [spine] in Hs; rewrite <- Hs; cbn [length]; lia. }
      split; [| split; [| split]].
      - intros [n v] Hy; split.
        + unfold reduce; cbn [C.inst_real]; apply mem_reduceReal; right; left.
          exists p, psi; split; [exact Hd | exact (HX _ Hy)].
        + destruct (proj1 (arisingPkgs_name_classify_aux u) _ _ _ Hy)
            as [chis2 ->].
          destruct (nest_arisingOf _ _ _ Hy)
            as (_ & _ & _ & _ & [i [-> Hi]] & _).
          apply ownP_reduce; [| exact Hi].
          apply mem_reduceReal; right; left.
          exists p, psi; split; [exact Hd | exact (HX _ Hy)].
      - intros p' n ws Hd' _; unfold reduce in Hd'; cbn [C.inst_deps] in Hd'.
        exact (idxP_reduce I p' n ws Hd').
      - intros m Hm; apply botRecP_reduce, mem_instNames; right.
        apply mem_depNames; exists p, psi; split; [exact Hd | exact (HN _ Hm)].
      - intros v Hv; unfold reduce in Hv; cbn [C.inst_root] in Hv.
        destruct (PF.inst_root I) as [r1 r2]; cbn [embedPkg fst] in Hv.
        exact (arisingPkgs_not_orig _ _ _ _ (HX _ Hv)).
    Qed.

    Lemma dn_reduce : forall I p psi y,
        PF.DependencyRel.In (p, psi) (PF.inst_deps I) ->
        C.PackageSet.In y (arisingPkgs (embedPkg p) psi) ->
        dnName (reduce I) (fst y) = true.
    Proof.
      intros I [m v] psi y Hd Hy.
      set (Vr := PF.Source.versions (PF.inst_real I)).
      apply (arising_atoms Vr) in Hy; destruct Hy as [a [Ha Hy]].
      destruct (proj1 (proj2 (proj2 (Lifting.liftDependee_atoms_aux Vr psi)))
                  m v a Ha) as [h [He Hh]].
      destruct h as [[n | chis] ws].
      - exfalso; cbn [Lifting.liftDependee] in Hh; injection Hh as <-.
        destruct (C.VSet.mem ReducedV.Bot ws);
          cbn [arisingPkgs arisingNeg] in Hy;
          exact (C.PackageSet.empty_spec Hy).
      - destruct chis as [| c cs]; [discriminate Hh |].
        cbn [Lifting.liftDependee] in Hh; injection Hh as <-.
        apply dnName_spec.
        exists (embedPkg (m, v)), (c :: cs), ws, (Lifting.unspine c cs).
        split; [| split; [reflexivity |]; split; [| split; [reflexivity |]]].
        + unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
          exists (m, v), psi; split; [exact Hd | exact He].
        + apply (agree_reduce I (m, v) psi); [exact Hd |].
          exact (proj2 (proj1 (encode_disj_targets Vr psi) _ _ _ _ He)).
        + destruct y as [n w]; exists w.
          rewrite (arisingOf_eq (embedPkg (m, v))).
          exact Hy.
    Qed.

    Lemma dn_target_reduce : forall I s chis ws,
        C.DependencyRel.In (s, (ReducedN.Disjunct chis, ws)) (reduceDeps I) ->
        dnName (reduce I) (ReducedN.Disjunct chis) = true.
    Proof.
      intros I s chis ws H; apply mem_reduceDeps in H.
      destruct H as [p [psi [Hd H]]].
      apply (dn_reduce I p psi (ReducedN.Disjunct chis, ReducedV.Idx 0) Hd).
      exact (proj2 (proj1 (encode_disj_targets _ psi) _ _ _ _ H)).
    Qed.

    Lemma src_reduce : forall I s h,
        C.DependencyRel.In (s, h) (reduceDeps I) ->
        (exists p, s = embedPkg p) \/ dropped (reduce I) s = true.
    Proof.
      intros I s h H; apply mem_reduceDeps in H.
      destruct H as [p [psi [Hd H]]].
      destruct (proj1 (encode_sources _ psi) _ _ _ H) as [-> | Ha];
        [left; exists p; reflexivity | right].
      destruct s as [n v].
      destruct (proj1 (arisingPkgs_name_classify_aux psi) _ _ _ Ha)
        as [chis ->].
      exact (dn_reduce I p psi _ Hd Ha).
    Qed.

    Lemma lf_reduce : forall I p h,
        C.DependencyRel.In (embedPkg p, h) (reduceDeps I) ->
        exists a, Lifting.liftDependee (liftVq (reduceReal I)) h = Some a /\
          liftFormula (reduce I) h = embedF a.
    Proof.
      intros I p [[m | chis] ws] H.
      - apply mem_reduceDeps in H; destruct H as [q [psi [Hd H]]].
        destruct (proj1 (encode_orig_targets _ psi) _ _ _ _ H) as [Hm Hw].
        assert (Hb : botRec (reduce I) m = true).
        { apply botRec_spec, botRecP_reduce, mem_instNames; right.
          apply mem_depNames; exists q, psi; auto. }
        eexists; split; [reflexivity |]; cbn [liftFormula Lifting.liftDependee].
        rewrite Hb; destruct (C.VSet.mem ReducedV.Bot ws) eqn:Eb; cbn [andb].
        + reflexivity.
        + cbn [embedF]; f_equal; apply Wide.VSet.ext; intro w.
          rewrite mem_toWVS, mem_embedVSW; split.
          * intro Hw'; destruct (Hw w Hw') as [-> | [v ->]].
            -- apply C.VSet.mem_spec in Hw'; congruence.
            -- exists v; split; [apply Lifting.mem_decodeVS; exact Hw' |].
               reflexivity.
          * intros [v [Hv ->]]; apply Lifting.mem_decodeVS; exact Hv.
      - assert (Hdn : dnName (reduce I) (ReducedN.Disjunct chis) = true)
          by exact (dn_target_reduce I _ chis ws H).
        destruct chis as [| c cs].
        + destruct (dn_good _ _ Hdn) as [u [Hu _]]; discriminate Hu.
        + exists (Lifting.unspine c cs); split; [reflexivity |].
          cbn [liftFormula]; rewrite Hdn; reflexivity.
    Qed.

    Lemma nfDeps_liftAtoms : forall I,
        PF.inst_deps (Lifting.normalForm I) =
        Lifting.liftAtoms (reduceReal I) (reduceDeps I).
    Proof.
      intro I; rewrite Lifting.liftAtoms_reduceDeps; reflexivity.
    Qed.

    Lemma depsW_reduce : forall I e,
        Wide.DependencyRel.In e (depsW (reduce I)) <->
        Wide.DependencyRel.In e
          (Wide.inst_deps (embedW (Lifting.normalForm I))).
    Proof.
      intros I [s psi]; rewrite mem_embedDeps, nfDeps_liftAtoms; split.
      - intros H; apply mem_depsW in H; destruct H as [h [Hd [Hnd ->]]].
        unfold reduce in Hd, Hnd; cbn [C.inst_deps] in Hd.
        destruct (src_reduce I s h Hd) as [[p ->] | Hdr];
          [| unfold reduce in Hdr; congruence].
        destruct (lf_reduce I p h Hd) as [a [Hla Ef]].
        exists p, a; split; [| split; [reflexivity | exact Ef]].
        unfold Lifting.liftAtoms; apply Lifting.SOdl.mem_filterMap.
        exists (embedPkg p, h); split; [exact Hd |]; cbn beta iota zeta.
        rewrite tryInvPkg_embed; unfold liftVq in Hla; rewrite Hla.
        reflexivity.
      - intros (q & a & Ha & -> & ->).
        unfold Lifting.liftAtoms in Ha; apply Lifting.SOdl.mem_filterMap in Ha.
        destruct Ha as [[q' h] [Hd Hf]]; cbn beta iota zeta in Hf.
        destruct (tryInvPkg q') as [q0 |] eqn:Eq; [| discriminate Hf].
        destruct (Lifting.liftDependee _ h) as [a' |] eqn:Ea;
          [| discriminate Hf].
        injection Hf as <- <-; apply tryInvPkg_some in Eq; subst q'.
        apply mem_depsW; exists h; split;
          [unfold reduce; cbn [C.inst_deps]; exact Hd |].
        split; [destruct q0; reflexivity |].
        destruct (lf_reduce I q0 h Hd) as [a2 [Ha2 Ef]].
        unfold liftVq in Ha2; rewrite Ea in Ha2; injection Ha2 as <-.
        symmetry; exact Ef.
    Qed.

    Lemma realBase_reduce : forall I y,
        Wide.PackageSet.In y (realBase (reduce I)) <->
        Wide.PackageSet.In y (Wide.inst_real (embedW (Lifting.normalForm I))).
    Proof.
      intros I y; rewrite mem_realBase, mem_embedReal; split.
      - intros [Hy [Hd Hb]]; unfold reduce in Hy; cbn [C.inst_real] in Hy.
        apply mem_reduceReal in Hy.
        destruct Hy as [[p [Hp ->]] | [[p [psi [Hdp Ha]]] | [n [_ [_ ->]]]]].
        + exists p; split; [exact Hp | reflexivity].
        + exfalso; destruct y as [n v].
          destruct (proj1 (arisingPkgs_name_classify_aux psi) _ _ _ Ha)
            as [chis ->].
          assert (E := dn_reduce I p psi _ Hdp Ha).
          unfold dropped in Hd; cbn [fst] in Hd, E; congruence.
        + discriminate Hb.
      - intros [q [Hq ->]]; split; [| split; [destruct q; reflexivity |]].
        + unfold reduce; cbn [C.inst_real]; apply mem_reduceReal; left.
          exists q; split; [exact Hq | reflexivity].
        + destruct q; reflexivity.
    Qed.

    Lemma names0_reduce : forall I n,
        Wide.Source.NSet.In n (names0 (reduce I)) <->
        Wide.Source.NSet.In n (wNames (embedW (Lifting.normalForm I))).
    Proof.
      intros I n; unfold names0, wNames.
      rewrite !Wide.Reduction.mem_instNames, !Wide.Reduction.mem_depNames.
      split.
      - intros [[u Hu] | [p [psi [Hd Hn]]]].
        + left; exists u; apply realBase_reduce; exact Hu.
        + right; exists p, psi; split;
            [apply depsW_reduce; exact Hd | exact Hn].
      - intros [[u Hu] | [p [psi [Hd Hn]]]].
        + left; exists u; apply realBase_reduce; exact Hu.
        + right; exists p, psi; split;
            [apply depsW_reduce; exact Hd | exact Hn].
    Qed.

    Lemma names0_reduce_orig : forall I m,
        Wide.Source.NSet.In (ReducedN.Orig m) (names0 (reduce I)) <->
        NSet.In m (instNames (PF.inst_real I) (PF.inst_deps I)).
    Proof.
      intros I m; rewrite names0_reduce, mem_wNames_embed; split.
      - intros [m' [E Hm]]; injection E as <-; apply instNames_nf; exact Hm.
      - intro Hm; exists m; split; [reflexivity |].
        apply instNames_nf; exact Hm.
    Qed.

    Lemma keptBots_reduce : forall I y,
        ~ Wide.PackageSet.In y (keptBots (reduce I)).
    Proof.
      intros I y H; apply mem_keptBots in H; destruct H as [m [-> [Hy E]]].
      unfold reduce in Hy; cbn [C.inst_real] in Hy; apply mem_reduceReal in Hy.
      destruct Hy as [[p [_ Ep]] | [[p [psi [_ Ha]]] | [n [Hn [_ En]]]]].
      - destruct p; discriminate Ep.
      - exact (arisingPkgs_not_orig _ _ _ _ Ha).
      - injection En as <-.
        assert (Hb : botRecognised (reduce I) m = true).
        { apply botRecognised_spec; split; [apply botRecP_reduce; exact Hn |].
          apply names0_reduce_orig; exact Hn. }
        congruence.
    Qed.

    Lemma placeholders_reduce : forall I y,
        ~ Wide.PackageSet.In y (placeholders (reduce I)).
    Proof.
      intros I y H; apply mem_placeholders in H; destruct H as [m [-> [Hn Hy]]].
      apply Hy; unfold reduce; cbn [C.inst_real]; apply mem_reduceReal.
      right; right; exists m; split; [apply names0_reduce_orig; exact Hn |].
      split; reflexivity.
    Qed.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (PF.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros I _.
      change (lift tt (reduce I) = embedW (Lifting.normalForm I)).
      assert (Er : Wide.PackageSet.union (realBase (reduce I))
                     (Wide.PackageSet.union (keptBots (reduce I))
                        (placeholders (reduce I))) =
                   Wide.inst_real (embedW (Lifting.normalForm I))).
      { apply Wide.PackageSet.ext; intro y; rewrite !Wide.PackageSet.union_spec.
        rewrite <- realBase_reduce; split; [| tauto].
        intros [H | [H | H]]; [exact H | | ];
          [destruct (keptBots_reduce I y H)
          | destruct (placeholders_reduce I y H)].
      }
      assert (Ed : Wide.DependencyRel.union (depsW (reduce I))
                     (placeholderDeps (reduce I)) =
                   Wide.inst_deps (embedW (Lifting.normalForm I))).
      { apply Wide.DependencyRel.ext; intros [y psi].
        rewrite Wide.DependencyRel.union_spec, <- depsW_reduce.
        split; [| tauto].
        intros [H | H]; [exact H |].
        apply mem_placeholderDeps in H.
        destruct (placeholders_reduce I y (proj1 H)). }
      unfold lift; rewrite Er, Ed; reflexivity.
    Qed.

    Lemma lift_reduce : forall I,
        lift tt (reduce I) = embedW (Lifting.normalForm I).
    Proof. intro I; exact (lift_round_trip I Logic.I). Qed.

    (* On a reduction output, decode and encode at the lift are the
       reduction's at the input, read in the wider names. *)
    Theorem lift_encode_agrees : forall I T,
        encodeW (lift tt (reduce I)) (SOp.map embedPkgW T) =
        coreResolution I T.
    Proof. intros I T; rewrite lift_reduce; apply encodeW_embedW. Qed.

    Theorem lift_decode_agrees : forall I U,
        C.PackageSet.Subset U (C.inst_real (reduce I)) ->
        decodeW (lift tt (reduce I)) U =
        SOp.map embedPkgW (packageFormulaResolution U).
    Proof.
      intros I U H; rewrite lift_reduce; exact (decodeW_embedW I U H).
    Qed.

    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c I' _; split; [apply lift_sound | apply lift_complete].
    Qed.

    Corollary embedW_correct : forall I,
        K.Sound (embedW (Lifting.normalForm I)) (reduce I) /\
        K.Complete (embedW (Lifting.normalForm I)) (reduce I).
    Proof.
      intro I; rewrite <- lift_reduce.
      split; [apply lift_sound | apply lift_complete].
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryPackageFormula.

Module NatCarry := CarryPackageFormula Nat_as_OT Nat_as_OT.

(* The lift on core instances the reduction never produces.  The
   reduction's output, the resolutions on both sides and the codec between
   them are checked in test/theories/CarryPackageFormulaExamples.v. *)
Module Examples.
  Import NatCarry PF.Reduction Codec.

  Definition o (n v : nat) : C.Package.t := (ReducedN.Orig n, ReducedV.Orig v).
  Definition bot (n : nat) : C.Package.t := (ReducedN.Orig n, ReducedV.Bot).
  Definition dj (chis : list PF.Formula) (i : nat) : C.Package.t :=
    (ReducedN.Disjunct chis, ReducedV.Idx i).

  Definition sameW (J K : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real J) (Wide.inst_real K) &&
    Wide.DependencyRel.equal (Wide.inst_deps J) (Wide.inst_deps K) &&
    match C.Package.compare (Wide.inst_root J) (Wide.inst_root K) with
    | Eq => true | _ => false
    end.

  Definition mkPF Rl Dl r : PF.Inst :=
    PF.MkInst (PF.PackageSet.ofList Rl) (PF.DependencyRel.ofList Dl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl r : Wide.Inst :=
    Wide.MkInst (Wide.PackageSet.ofList Rl) (Wide.DependencyRel.ofList Dl) r.

  Definition cvs (l : list ReducedV.t) := C.VSet.ofList l.
  Definition wvs (l : list ReducedV.t) := Wide.VSet.ofList l.
  Definition at1 (n : nat) := PF.FAtom n (PF.VSet.singleton 1).
  Definition wat (n : ReducedN.t) (l : list ReducedV.t) := Wide.FAtom n (wvs l).
  (* The edge a placeholder absent package has. *)
  Definition ph (n : nat) : Wide.Package.t * Wide.Formula :=
    (bot n, wat (ReducedN.Orig n) []).
  Definition dA := [at1 2; at1 3].

  (* (b) No synthetic name: (1,10) needs 2 at 20.  Neither name has an
     absent package, so the lift holds a placeholder for each, which no
     resolution chooses. *)
  Definition pfB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (ReducedN.Orig 2, cvs [ReducedV.Orig 20]))] (o 1 10).
  Definition liftB := Lift.lift tt pfB.
  Example pfB_lift : sameW liftB
    (mkW [o 1 10; o 2 20; bot 1; bot 2]
       [(o 1 10, wat (ReducedN.Orig 2) [ReducedV.Orig 20]); ph 1; ph 2]
       (o 1 10)) = true.
  Proof. reflexivity. Qed.

  (* (c) The root needs the disjunct name of 2 or 3 at 1 with no version,
     and its alternatives are as the reduction makes them.  An edge into
     the name admits none of its alternatives, so the name is carried, and
     the root's edge with it. *)
  Definition pfC := mkCore
    [o 1 1; o 2 1; o 3 1; dj dA 0; dj dA 1; bot 2; bot 3]
    [(o 1 1, (ReducedN.Disjunct dA, C.VSet.empty));
     (dj dA 0, (ReducedN.Orig 2, cvs [ReducedV.Orig 1]));
     (dj dA 1, (ReducedN.Orig 3, cvs [ReducedV.Orig 1]))] (o 1 1).
  Definition liftC := Lift.lift tt pfC.
  Example pfC_lift : sameW liftC
    (mkW [o 1 1; o 2 1; o 3 1; dj dA 0; dj dA 1; bot 1]
       [(o 1 1, wat (ReducedN.Disjunct dA) []);
        (dj dA 0, wat (ReducedN.Orig 2) [ReducedV.Orig 1]);
        (dj dA 1, wat (ReducedN.Orig 3) [ReducedV.Orig 1]); ph 1]
       (o 1 1)) = true.
  Proof. reflexivity. Qed.

  (* (d) A label the core does not follow: alternative 0 of that name
     needs 5 at 1, not 2.  The name is carried. *)
  Definition pfD := mkCore
    [o 1 1; o 2 1; o 3 1; o 5 1; dj dA 0; dj dA 1; bot 2; bot 3; bot 5]
    [(o 1 1, (ReducedN.Disjunct dA, cvs [ReducedV.Idx 0; ReducedV.Idx 1]));
     (dj dA 0, (ReducedN.Orig 5, cvs [ReducedV.Orig 1]));
     (dj dA 1, (ReducedN.Orig 3, cvs [ReducedV.Orig 1]))] (o 1 1).
  Definition liftD := Lift.lift tt pfD.
  Example pfD_lift : sameW liftD
    (mkW [o 1 1; o 2 1; o 3 1; o 5 1; dj dA 0; dj dA 1; bot 1]
       [(o 1 1, wat (ReducedN.Disjunct dA) [ReducedV.Idx 0; ReducedV.Idx 1]);
        (dj dA 0, wat (ReducedN.Orig 5) [ReducedV.Orig 1]);
        (dj dA 1, wat (ReducedN.Orig 3) [ReducedV.Orig 1]); ph 1]
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
End Examples.
