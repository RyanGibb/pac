From Stdlib Require Import MSets Bool.
From PackageCalculus Require Import Prelude Core Semver ConflictClass.
From PackageCalculus Require Signatures.

Create HintDb cmp_cargo.
Create Rewrite HintDb cmp_cargo.

Module Cargo (N V F G Cfg DependencySource : UsualOrderedType)
  (SemverMatch : SemverMatch V).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Module Semver := Semver V VSet SemverMatch.
  Include Semver.

  Module FSet := FSetUOT F.
  Module Featured := PairUOT Package FSet.AsUOT.
  Module FeaturedSet := FSetUOT Featured.
  Module PackageF := PairUOT Package F.
  Module SupportRel := FSetUOT PackageF.

  Module DependeeFeatureEntry := PairUOT N F.
  Module DependeeFeatureEntryFacts := UOTCompareFacts DependeeFeatureEntry.
  Module NFacts := UOTCompareFacts N.
  Module FFacts := UOTCompareFacts F.
  #[local] Hint Rewrite DependeeFeatureEntryFacts.compare_eq_iff
    NFacts.compare_eq_iff
    FFacts.compare_eq_iff : cmp_cargo.
  #[local] Hint Extern 1 =>
    cmp_by DependeeFeatureEntryFacts.compare_antisym : cmp_cargo.
  #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_cargo.
  #[local] Hint Extern 1 => cmp_by FFacts.compare_antisym : cmp_cargo.
  #[local] Hint Extern 1 =>
    cmp_by DependeeFeatureEntryFacts.compare_lt_trans : cmp_cargo.
  #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_cargo.
  #[local] Hint Extern 1 => cmp_by FFacts.compare_lt_trans : cmp_cargo.

  Module FeatureEntry.
    Inductive fentry : Type :=
    | EFeat (f : F.t)
    | EDep (a : N.t)
    | EDepFeat (a : N.t) (f' : F.t)
    | EWeakFeat (a : N.t) (f' : F.t).
    Definition t := fentry.

    Definition rank (e : t) : nat :=
      match e with
      | EFeat _ => 0 | EDep _ => 1 | EDepFeat _ _ => 2 | EWeakFeat _ _ => 3
      end.

    Definition compare (x y : t) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq =>
          match x, y with
          | EFeat f1, EFeat f2 => F.compare f1 f2
          | EDep a1, EDep a2 => N.compare a1 a2
          | EDepFeat a1 f1, EDepFeat a2 f2 =>
              DependeeFeatureEntry.compare (a1, f1) (a2, f2)
          | EWeakFeat a1 f1, EWeakFeat a2 f2 =>
              DependeeFeatureEntry.compare (a1, f1) (a2, f2)
          | _, _ => Eq
          end
      | c => c
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_cargo. Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_cargo. Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_cargo. Qed.
  End FeatureEntry.
  Module FeatureEntryOT := UOTFromCompare FeatureEntry.

  Module FeatureDefinitionElt := PairUOT PackageF FeatureEntryOT.
  Module FeatureDefinitionRel := FSetUOT FeatureDefinitionElt.

  Module Kind.
    Inductive kind : Type := KNormal | KBuild | KDev.
    Definition t := kind.

    Definition rank (k : t) : nat :=
      match k with KNormal => 0 | KBuild => 1 | KDev => 2 end.

    Definition compare (x y : t) : comparison :=
      Nat.compare (rank x) (rank y).

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_cargo. Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_cargo. Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_cargo. Qed.
  End Kind.
  Module KindOT := UOTFromCompare Kind.

  Module CfgTail := PairUOT Cfg DependencySource.
  Module RequestedFeaturesTail := PairUOT FSet.AsUOT CfgTail.
  Module DefaultTail := PairUOT BoolOT RequestedFeaturesTail.
  Module OptionalTail := PairUOT BoolOT DefaultTail.
  Module KindTail := PairUOT KindOT OptionalTail.
  Module RangeTail := PairUOT RangeOT KindTail.
  Module DependeeNameTail := PairUOT N RangeTail.
  Module DependencyRecord := PairUOT N DependeeNameTail.
  Module SlotElt := PairUOT Package DependencyRecord.
  Module SlotRel := FSetUOT SlotElt.

  Definition sAlias (d : DependencyRecord.t) : N.t := fst d.
  Definition sName (d : DependencyRecord.t) : N.t := fst (snd d).
  Definition sRange (d : DependencyRecord.t) : Range := fst (snd (snd d)).
  Definition sKind (d : DependencyRecord.t) : Kind.t := fst (snd (snd (snd d))).
  Definition sOptional (d : DependencyRecord.t) : bool :=
    fst (snd (snd (snd (snd d)))).
  Definition sDefault (d : DependencyRecord.t) : bool :=
    fst (snd (snd (snd (snd (snd d))))).
  Definition sReqFeats (d : DependencyRecord.t) : FSet.t :=
    fst (snd (snd (snd (snd (snd (snd d)))))).
  Definition sCfg (d : DependencyRecord.t) : Cfg.t :=
    fst (snd (snd (snd (snd (snd (snd (snd d))))))).

  Module SiteTail := PairUOT KindOT Cfg.
  Module Site := PairUOT N SiteTail.
  Definition sSite (d : DependencyRecord.t) : Site.t :=
    (sAlias d, (sKind d, sCfg d)).
  Definition siteAlias (s : Site.t) : N.t := fst s.

  Module LinksElt := PairUOT Package N.
  Module LinksRel := FSetUOT LinksElt.

  Module PackageSite := PairUOT Package Site.
  Module ParentElt := PairUOT PackageSite V.
  Module ParentRel := FSetUOT ParentElt.

  Definition slotActive (r p : Package.t) (d : DependencyRecord.t) : bool :=
    match sKind d with
    | Kind.KDev => if Package.eq_dec p r then true else false
    | _ => true
    end.

  Definition Activated (Df : FeatureDefinitionRel.t) (fs : FSet.t)
      (p : Package.t)
      (a : N.t) : Prop :=
    exists f, FSet.In f fs /\
      (FeatureDefinitionRel.In ((p, f), FeatureEntry.EDep a) Df \/
       (exists f', FeatureDefinitionRel.In
         ((p, f), FeatureEntry.EDepFeat a f') Df) \/
       (exists f', FeatureDefinitionRel.In
         ((p, f), FeatureEntry.EWeakFeat a f') Df)).

  Definition slotRequests (d : DependencyRecord.t) (default : F.t) : FSet.t :=
    if sDefault d then FSet.add default (sReqFeats d) else sReqFeats d.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_slots : SlotRel.t
    ; inst_fdefs : FeatureDefinitionRel.t
    ; inst_links : LinksRel.t
    ; inst_support : SupportRel.t
    ; inst_gran : V.t -> G.t
    ; inst_default : F.t
    ; inst_root : Package.t
    ; inst_rootFeats : FSet.t }.

  #[local] Set Implicit Arguments.
  Record IsResolution (I : Inst)
      (S : PackageSet.t) (FS : FeaturedSet.t) (pi : ParentRel.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_class_unique :
        forall n v v', PackageSet.In (n, v) S -> PackageSet.In (n, v') S ->
        v <> v' -> inst_gran I v <> inst_gran I v'
    ; res_slot_closure :
        forall p fs, PackageSet.In p S -> FeaturedSet.In (p, fs) FS ->
        forall d, SlotRel.In (p, d) (inst_slots I) ->
        slotActive (inst_root I) p d = true ->
        (sOptional d = false \/ Activated (inst_fdefs I) fs p (sAlias d)) ->
        exists u, ParentRel.In ((p, sSite d), u) pi /\
          rgHolds (sRange d) u = true /\ PackageSet.In (sName d, u) S /\
          forall fs', FeaturedSet.In ((sName d, u), fs') FS ->
          FSet.Subset (slotRequests d (inst_default I)) fs'
    ; res_feat_closure :
        (forall p fs f f', FeaturedSet.In (p, fs) FS -> FSet.In f fs ->
         FeatureDefinitionRel.In ((p, f), FeatureEntry.EFeat f')
           (inst_fdefs I) ->
         FSet.In f' fs) /\
        (forall p fs f a f', FeaturedSet.In (p, fs) FS -> FSet.In f fs ->
         (FeatureDefinitionRel.In ((p, f), FeatureEntry.EDepFeat a f')
           (inst_fdefs I) \/
          FeatureDefinitionRel.In ((p, f), FeatureEntry.EWeakFeat a f')
            (inst_fdefs I)) ->
         forall d u, SlotRel.In (p, d) (inst_slots I) -> sAlias d = a ->
         ParentRel.In ((p, sSite d), u) pi ->
         forall fs', FeaturedSet.In ((sName d, u), fs') FS ->
         FSet.In f' fs')
    ; res_links_unique :
        forall p q l, PackageSet.In p S -> PackageSet.In q S ->
        LinksRel.In (p, l) (inst_links I) ->
          LinksRel.In (q, l) (inst_links I) ->
        p = q
    ; res_fs_dom : forall p fs, FeaturedSet.In (p, fs) FS -> PackageSet.In p S
    ; res_fs_total : forall p, PackageSet.In p S ->
        exists fs, FeaturedSet.In (p, fs) FS
    ; res_feature_unification :
        forall p fs fs', FeaturedSet.In (p, fs) FS ->
        FeaturedSet.In (p, fs') FS -> fs = fs'
    ; res_root_feats :
        forall fs, FeaturedSet.In (inst_root I, fs) FS ->
        FSet.Subset (inst_rootFeats I) fs
    ; res_support_mem :
        forall p fs f, FeaturedSet.In (p, fs) FS -> FSet.In f fs ->
        SupportRel.In (p, f) (inst_support I)
    ; res_pi_functional :
        forall p s u u', ParentRel.In ((p, s), u) pi ->
        ParentRel.In ((p, s), u') pi -> u = u'
    ; res_parent_subset :
        forall p s u, ParentRel.In ((p, s), u) pi -> PackageSet.In p S }.
  #[local] Unset Implicit Arguments.

  Definition ParentDependency (I : Inst) (FS : FeaturedSet.t)
      (pi : ParentRel.t) : Prop :=
    forall p s u, ParentRel.In ((p, s), u) pi ->
      exists fs d, FeaturedSet.In (p, fs) FS /\
        SlotRel.In (p, d) (inst_slots I) /\
        sSite d = s /\ slotActive (inst_root I) p d = true /\
        (sOptional d = false \/ Activated (inst_fdefs I) fs p (sAlias d)).

  Module Reduction.
    Module GFacts := UOTCompareFacts G.
    Module VFacts := UOTCompareFacts V.
    Module SlotName := TripleUOT N G DependencyRecord.
    Module SlotNameFacts := UOTCompareFacts SlotName.
    Module DecisionNameTail := TripleUOT F DependencyRecord F.
    Module DecisionName := TripleUOT N G DecisionNameTail.
    Module DecisionNameFacts := UOTCompareFacts DecisionName.
    #[local] Hint Rewrite GFacts.compare_eq_iff VFacts.compare_eq_iff
      SlotNameFacts.compare_eq_iff DecisionNameFacts.compare_eq_iff : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by GFacts.compare_antisym : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by SlotNameFacts.compare_antisym : cmp_cargo.
    #[local] Hint Extern 1 =>
      cmp_by DecisionNameFacts.compare_antisym : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by GFacts.compare_lt_trans : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by SlotNameFacts.compare_lt_trans : cmp_cargo.
    #[local] Hint Extern 1 =>
      cmp_by DecisionNameFacts.compare_lt_trans : cmp_cargo.

    Module NEqb := UOTEqb N.
    Module PackageEqb := UOTEqb Package.
    Module SiteEqb := UOTEqb Site.

    Definition evalReqBy (Vq : N.t -> VSet.t) (m : N.t) (rg : Range) : VSet.t :=
      VSet.filter (rgHolds rg) (Vq m).

    Lemma mem_evalReqBy : forall Vq m rg u,
        VSet.In u (evalReqBy Vq m rg) <->
        VSet.In u (Vq m) /\ rgHolds rg u = true.
    Proof. intros; unfold evalReqBy; apply VSet.filter_spec'. Qed.

    Definition evalReq (R : PackageSet.t) (m : N.t) (rg : Range) : VSet.t :=
      evalReqBy (Source.versions R) m rg.

    Lemma mem_evalReq : forall R m rg u,
        VSet.In u (evalReq R m rg) <->
        PackageSet.In (m, u) R /\ rgHolds rg u = true.
    Proof.
      intros; unfold evalReq; rewrite mem_evalReqBy, Source.mem_versions;
        reflexivity.
    Qed.

    Definition slotsAt (Sigma : SlotRel.t)
        (r : Package.t) (p : Package.t) (a : N.t) : SlotRel.t :=
      SlotRel.filter (fun '(q, d) =>
          andb (if Package.eq_dec q p then true else false)
            (andb (NEqb.eqb (sAlias d) a) (slotActive r q d)))
        Sigma.

    Lemma mem_slotsAt : forall Sigma r p a q d,
        SlotRel.In (q, d) (slotsAt Sigma r p a) <->
        SlotRel.In (q, d) Sigma /\ q = p /\ sAlias d = a /\
        slotActive r q d = true.
    Proof.
      intros Sigma r p a q d; unfold slotsAt.
      rewrite SlotRel.filter_spec'; cbn beta iota.
      rewrite !andb_true_iff, NEqb.eqb_true_iff.
      destruct (Package.eq_dec q p); intuition congruence.
    Qed.

    Definition slotsAtSite (Sigma : SlotRel.t)
        (r : Package.t) (p : Package.t) (s : Site.t) : SlotRel.t :=
      SlotRel.filter (fun '(q, d) =>
          andb (if Package.eq_dec q p then true else false)
            (andb (SiteEqb.eqb (sSite d) s) (slotActive r q d)))
        Sigma.

    Lemma mem_slotsAtSite : forall Sigma r p s q d,
        SlotRel.In (q, d) (slotsAtSite Sigma r p s) <->
        SlotRel.In (q, d) Sigma /\ q = p /\ sSite d = s /\
        slotActive r q d = true.
    Proof.
      intros Sigma r p s q d; unfold slotsAtSite.
      rewrite SlotRel.filter_spec'; cbn beta iota.
      rewrite !andb_true_iff, SiteEqb.eqb_true_iff.
      destruct (Package.eq_dec q p); intuition congruence.
    Qed.

    Definition entryDelivers (e : FeatureEntry.t) : option (N.t * F.t) :=
      match e with
      | FeatureEntry.EDepFeat a f' => Some (a, f')
      | FeatureEntry.EWeakFeat a f' => Some (a, f')
      | _ => None
      end.

    Definition entryActivates (e : FeatureEntry.t) : option N.t :=
      match e with
      | FeatureEntry.EDep a => Some a
      | FeatureEntry.EDepFeat a _ => Some a
      | FeatureEntry.EWeakFeat a _ => Some a
      | _ => None
      end.

    Definition SiteFunctional (Sigma : SlotRel.t) : Prop :=
      forall p d d', SlotRel.In (p, d) Sigma -> SlotRel.In (p, d') Sigma ->
      sSite d = sSite d' -> d = d'.

    Definition activatedb (Df : FeatureDefinitionRel.t) (fs : FSet.t)
        (p : Package.t)
        (a : N.t) : bool :=
      FeatureDefinitionRel.exists_ (fun '((q, f), e) =>
          andb (PackageEqb.eqb q p)
            (andb (FSet.mem f fs)
               (match entryActivates e with
                | Some a' => NEqb.eqb a' a
                | None => false
                end)))
        Df.

    Lemma activatedb_iff : forall Df fs p a,
        activatedb Df fs p a = true <-> Activated Df fs p a.
    Proof.
      intros Df fs p a; unfold activatedb, Activated.
      rewrite FeatureDefinitionRel.exists_spec'.
      split.
      - intros [[[q f] e] [He Hb]]; cbn beta iota in Hb.
        rewrite !andb_true_iff, PackageEqb.eqb_true_iff, FSet.mem_spec in Hb.
        destruct Hb as [-> [Hf Ha]]; exists f; split; [exact Hf |].
        destruct e; cbn in Ha; try discriminate;
          apply NEqb.eqb_true_iff in Ha; subst a; eauto.
      - intros [f [Hf He]]; apply FSet.mem_spec in Hf.
        destruct He as [He | [[f' He] | [f' He]]];
          (eexists; split; [exact He |]);
          cbn [entryActivates]; rewrite PackageEqb.eqb_refl, Hf, NEqb.eqb_refl;
          reflexivity.
    Qed.

    Definition requiredb (Df : FeatureDefinitionRel.t) (fs : FSet.t)
        (p : Package.t)
        (d : DependencyRecord.t) : bool :=
      orb (negb (sOptional d)) (activatedb Df fs p (sAlias d)).

    Lemma requiredb_iff : forall Df fs p d,
        requiredb Df fs p d = true <->
        sOptional d = false \/ Activated Df fs p (sAlias d).
    Proof.
      intros Df fs p d; unfold requiredb.
      rewrite orb_true_iff, negb_true_iff, activatedb_iff; tauto.
    Qed.

    (* The unique feature set FS assigns to p; total via a default so the
       result stays computable, pinned by res_feature_unification in proofs. *)
    Definition fsAt (FS : FeaturedSet.t) (p : Package.t) : FSet.t :=
      match FeaturedSet.choose
              (FeaturedSet.filter (fun '(q, _) => PackageEqb.eqb q p) FS)
      with
      | Some (_, fs) => fs
      | None => FSet.empty
      end.

    Lemma fsAt_in : forall FS p fs,
        (forall q fs1 fs2, FeaturedSet.In (q, fs1) FS ->
           FeaturedSet.In (q, fs2) FS -> fs1 = fs2) ->
        FeaturedSet.In (p, fs) FS -> fsAt FS p = fs.
    Proof.
      intros FS p fs Hfun Hin; unfold fsAt.
      destruct (FeaturedSet.choose
                  (FeaturedSet.filter (fun '(q, _) => PackageEqb.eqb q p) FS))
        as [[q fs'] |] eqn:Hc.
      - apply FeaturedSet.choose_spec1 in Hc.
        apply FeaturedSet.filter_spec' in Hc; destruct Hc as [Hc Hq].
        apply PackageEqb.eqb_true_iff in Hq; subst q.
        exact (Hfun _ _ _ Hc Hin).
      - exfalso; apply FeaturedSet.choose_spec2 in Hc.
        apply (Hc (p, fs)).
        apply FeaturedSet.filter_spec'; split;
          [exact Hin | apply PackageEqb.eqb_refl].
    Qed.

    Definition parentsb (Df : FeatureDefinitionRel.t) (Sigma : SlotRel.t)
        (r : Package.t)
        (S : PackageSet.t) (FS : FeaturedSet.t) (q : Package.t) (s : Site.t)
      : bool :=
      andb (PackageSet.mem q S)
        (SlotRel.exists_ (fun '(q', d) =>
             andb (PackageEqb.eqb q' q)
               (andb (SiteEqb.eqb (sSite d) s)
                  (andb (slotActive r q' d)
                     (requiredb Df (fsAt FS q) q d))))
           Sigma).

    Lemma parentsb_iff : forall Df Sigma r S FS q s,
        parentsb Df Sigma r S FS q s = true <->
        PackageSet.In q S /\
        exists d, SlotRel.In (q, d) Sigma /\ sSite d = s /\
          slotActive r q d = true /\
          (sOptional d = false \/
           Activated Df (fsAt FS q) q (sAlias d)).
    Proof.
      intros Df Sigma r S FS q s; unfold parentsb.
      rewrite andb_true_iff, PackageSet.mem_spec, SlotRel.exists_spec'.
      split.
      - intros [HS [[q' d] [Hd Hb]]]; cbn beta iota in Hb.
        rewrite !andb_true_iff, PackageEqb.eqb_true_iff, SiteEqb.eqb_true_iff,
          requiredb_iff in Hb.
        destruct Hb as [-> Hb]; split; [exact HS |]; exists d; tauto.
      - intros [HS [d [Hd [<- [Hact Hreq]]]]]; split; [exact HS |].
        exists (q, d); split; [exact Hd | cbn beta iota].
        apply requiredb_iff in Hreq.
        rewrite PackageEqb.eqb_refl, SiteEqb.eqb_refl, Hact, Hreq; reflexivity.
    Qed.

    Module GranularName := PairUOT N G.
    Module FeaturePackageName := TripleUOT N F G.
    Module GranularNameFacts := UOTCompareFacts GranularName.
    Module FeaturePackageNameFacts := UOTCompareFacts FeaturePackageName.
    Module GEqb := UOTEqb G.
    Module FEqb := UOTEqb F.
    #[local] Hint Rewrite GranularNameFacts.compare_eq_iff
      FeaturePackageNameFacts.compare_eq_iff : cmp_cargo.
    #[local] Hint Extern 1 =>
      cmp_by GranularNameFacts.compare_antisym : cmp_cargo.
    #[local] Hint Extern 1 =>
      cmp_by FeaturePackageNameFacts.compare_antisym : cmp_cargo.
    #[local] Hint Extern 1 =>
      cmp_by GranularNameFacts.compare_lt_trans : cmp_cargo.
    #[local] Hint Extern 1 =>
      cmp_by FeaturePackageNameFacts.compare_lt_trans : cmp_cargo.

    Module ReducedN.
      Inductive name : Type :=
      | CRoot
      | CGranular (n : N.t) (w : G.t)
      | CFeaturePackage (n : N.t) (f : F.t) (w : G.t)
      | CSlot (n : N.t) (w : G.t) (d : DependencyRecord.t)
      | CDecision (n : N.t) (w : G.t) (f : F.t) (d : DependencyRecord.t)
          (f' : F.t)
      | CClass (l : N.t).
      Definition t := name.

      Definition rank (x : t) : nat :=
        match x with
        | CRoot => 0 | CGranular _ _ => 1 | CFeaturePackage _ _ _ => 2
        | CSlot _ _ _ => 3 | CDecision _ _ _ _ _ => 4 | CClass _ => 5
        end.

      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq =>
            match x, y with
            | CGranular n1 g1, CGranular n2 g2 =>
                GranularName.compare (n1, g1) (n2, g2)
            | CFeaturePackage n1 f1 g1, CFeaturePackage n2 f2 g2 =>
                FeaturePackageName.compare (n1, (f1, g1)) (n2, (f2, g2))
            | CSlot n1 v1 a1, CSlot n2 v2 a2 =>
                SlotName.compare (n1, (v1, a1)) (n2, (v2, a2))
            | CDecision n1 v1 f1 a1 t1, CDecision n2 v2 f2 a2 t2 =>
                DecisionName.compare (n1, (v1, (f1, (a1, t1))))
                  (n2, (v2, (f2, (a2, t2))))
            | CClass l1, CClass l2 => N.compare l1 l2
            | _, _ => Eq
            end
        | c => c
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_cargo. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_cargo. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_cargo. Qed.
    End ReducedN.
    Module ReducedN_OT := UOTFromCompare ReducedN.
    Module ReducedNFacts := UOTCompareFacts ReducedN_OT.
    #[local] Hint Rewrite ReducedNFacts.compare_eq_iff : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by ReducedNFacts.compare_antisym : cmp_cargo.
    #[local] Hint Extern 1 => cmp_by ReducedNFacts.compare_lt_trans : cmp_cargo.

    Module ReducedV.
      Inductive version : Type :=
      | WUnit
      | WOrig (v : V.t)
      | WClass (w : G.t)
      | WName (n : ReducedN.t).
      Definition t := version.

      Definition rank (x : t) : nat :=
        match x with
        | WUnit => 0 | WOrig _ => 1 | WClass _ => 2 | WName _ => 3
        end.

      Definition compare (x y : t) : comparison :=
        match Nat.compare (rank x) (rank y) with
        | Eq =>
            match x, y with
            | WOrig v1, WOrig v2 => V.compare v1 v2
            | WClass g1, WClass g2 => G.compare g1 g2
            | WName n1, WName n2 => ReducedN_OT.compare n1 n2
            | _, _ => Eq
            end
        | c => c
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_cargo. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_cargo. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_cargo. Qed.
    End ReducedV.
    Module ReducedV_OT := UOTFromCompare ReducedV.

    (* Its core shared, so that the conflict class package calculus at the core's own
       sorts states its lookups over this Reduced. *)
    Module ConflictClass := ConflictClass ReducedN_OT ReducedV_OT.
    Module Reduced := ConflictClass.Source.

    Module SOvp := SetOps V Reduced.Package VSet Reduced.PackageSet.
    Module SOpp := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Module SOsp :=
      SetOps PackageF Reduced.Package SupportRel Reduced.PackageSet.
    Module SOslp := SetOps SlotElt Reduced.Package SlotRel Reduced.PackageSet.
    Module SOfp :=
      SetOps FeatureDefinitionElt Reduced.Package FeatureDefinitionRel
      Reduced.PackageSet.
    Module SOlp := SetOps LinksElt Reduced.Package LinksRel Reduced.PackageSet.
    Module SOvv := SetOps V ReducedV_OT VSet Reduced.VSet.

    Definition gransOf (g : V.t -> G.t) (vs : VSet.t) : Reduced.VSet.t :=
      SOvv.map (fun u => ReducedV.WClass (g u)) vs.

    Definition inGran (g : V.t -> G.t) (w : G.t) (vs : VSet.t) :
        Reduced.VSet.t :=
      SOvv.filterMap
        (fun u => if GEqb.eqb (g u) w then Some (ReducedV.WOrig u) else None)
          vs.

    Definition SlotOwned (g : V.t -> G.t) (Sigma : SlotRel.t) (r : Package.t)
        (n : N.t) (w : G.t) (d : DependencyRecord.t) : Prop :=
      exists v, g v = w /\ SlotRel.In ((n, v), d) Sigma /\
        slotActive r (n, v) d = true.

    Definition DecisionOwned (g : V.t -> G.t) (Df : FeatureDefinitionRel.t)
        (Sigma : SlotRel.t)
        (r : Package.t) (n : N.t) (w : G.t) (f : F.t) (d : DependencyRecord.t)
        (f' : F.t) : Prop :=
      exists v e, g v = w /\ FeatureDefinitionRel.In (((n, v), f), e) Df /\
        entryDelivers e = Some (sAlias d, f') /\
        SlotRel.In ((n, v), d) Sigma /\ slotActive r (n, v) d = true.

    Definition rootPkg : Reduced.Package.t := (ReducedN.CRoot, ReducedV.WUnit).

    Definition granularReal (g : V.t -> G.t) (R : PackageSet.t) :
        Reduced.PackageSet.t :=
      SOpp.map (fun '(n, v) => (ReducedN.CGranular n (g v), ReducedV.WOrig v))
        R.

    Definition featurePackageReal (g : V.t -> G.t) (support : SupportRel.t)
      : Reduced.PackageSet.t :=
      SOsp.map (fun '((n, v), f) =>
          (ReducedN.CFeaturePackage n f (g v), ReducedV.WOrig v)) support.

    Definition slotReal (g : V.t -> G.t) (R : PackageSet.t) (Sigma : SlotRel.t)
        (r : Package.t) : Reduced.PackageSet.t :=
      SOslp.unionMap (fun '((n, v), d) =>
          if slotActive r (n, v) d
          then SOvp.map
            (fun u => (ReducedN.CSlot n (g v) d, ReducedV.WClass (g u)))
                 (evalReq R (sName d) (sRange d))
          else Reduced.PackageSet.empty)
        Sigma.

    Definition decisionReal (g : V.t -> G.t) (R : PackageSet.t)
        (Df : FeatureDefinitionRel.t)
        (Sigma : SlotRel.t) (r : Package.t)
      : Reduced.PackageSet.t :=
      SOfp.unionMap (fun '(((n, v), f), e) =>
          match entryDelivers e with
          | Some (a, f') =>
              SOslp.unionMap (fun '(_, d) =>
                  SOvp.map (fun u =>
                      (ReducedN.CDecision n (g v) f d f',
                       ReducedV.WClass (g u)))
                    (evalReq R (sName d) (sRange d)))
                (slotsAt Sigma r (n, v) a)
          | None => Reduced.PackageSet.empty
          end)
        Df.

    Definition classReal (g : V.t -> G.t) (R : PackageSet.t)
        (lambda : LinksRel.t) : Reduced.PackageSet.t :=
      SOlp.filterMap (fun '((n, v), l) =>
          if PackageSet.mem (n, v) R
          then Some (ReducedN.CClass l,
                     ReducedV.WName (ReducedN.CGranular n (g v)))
          else None)
        lambda.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (Reduced.PackageSet.singleton rootPkg)
        (Reduced.PackageSet.union (granularReal (inst_gran I) (inst_real I))
           (Reduced.PackageSet.union
              (featurePackageReal (inst_gran I) (inst_support I))
              (Reduced.PackageSet.union
                 (slotReal (inst_gran I) (inst_real I) (inst_slots I)
                    (inst_root I))
                 (Reduced.PackageSet.union
                    (decisionReal (inst_gran I) (inst_real I) (inst_fdefs I)
                       (inst_slots I) (inst_root I))
                    (classReal (inst_gran I) (inst_real I) (inst_links I)))))).

    Module SOlc :=
      SetOps LinksElt ConflictClass.ConflictClassElt LinksRel
      ConflictClass.ConflictClassRel.
    Definition linkRel (g : V.t -> G.t) (lambda : LinksRel.t)
      : ConflictClass.ConflictClassRel.t :=
      SOlc.map (fun '((n, v), l) =>
          ((ReducedN.CGranular n (g v), ReducedV.WOrig v), ReducedN.CClass l))
        lambda.

    Module SOlv := SetOps LinksElt ReducedV_OT LinksRel Reduced.VSet.
    Module SOpv2 := SetOps Package ReducedV_OT PackageSet Reduced.VSet.
    Module SOspv := SetOps PackageF ReducedV_OT SupportRel Reduced.VSet.
    Module SOsh := SetOps SlotElt Reduced.Dependee SlotRel Reduced.DependeeSet.
    Module SOfh :=
      SetOps FeatureDefinitionElt Reduced.Dependee FeatureDefinitionRel
      Reduced.DependeeSet.
    Module SOlh :=
      SetOps LinksElt Reduced.Dependee LinksRel Reduced.DependeeSet.
    Module SOfsh := SetOps F Reduced.Dependee FSet Reduced.DependeeSet.

    Definition versions (I : Inst) (m : ReducedN.t) : Reduced.VSet.t :=
      match m with
      | ReducedN.CRoot => Reduced.VSet.singleton ReducedV.WUnit
      | ReducedN.CGranular n w =>
          SOpv2.filterMap (fun '(n', v) =>
              if andb (NEqb.eqb n' n) (GEqb.eqb (inst_gran I v) w)
              then Some (ReducedV.WOrig v) else None)
            (inst_real I)
      | ReducedN.CFeaturePackage n f w =>
          SOspv.filterMap (fun '((n', v), f0) =>
              if andb (andb (NEqb.eqb n' n) (FEqb.eqb f0 f))
                   (GEqb.eqb (inst_gran I v) w)
              then Some (ReducedV.WOrig v) else None)
            (inst_support I)
      | ReducedN.CSlot _ _ d | ReducedN.CDecision _ _ _ d _ =>
          gransOf (inst_gran I) (evalReq (inst_real I) (sName d) (sRange d))
      | ReducedN.CClass l =>
          SOlv.filterMap (fun '((n, v), l') =>
              if andb (NEqb.eqb l' l) (PackageSet.mem (n, v) (inst_real I))
              then Some (ReducedV.WName (ReducedN.CGranular n (inst_gran I v)))
                else
                None)
            (inst_links I)
      end.

    Definition dependeesBy (Vq : N.t -> VSet.t) (I : Inst)
        (p : Reduced.Package.t)
      : Reduced.DependeeSet.t :=
      match p with
      | (ReducedN.CRoot, ReducedV.WUnit) =>
          let '(n, v) := inst_root I in
          Reduced.DependeeSet.add
            (ReducedN.CGranular n (inst_gran I v),
              Reduced.VSet.singleton (ReducedV.WOrig v))
            (SOfsh.map (fun f =>
                 (ReducedN.CFeaturePackage n f (inst_gran I v),
                  Reduced.VSet.singleton (ReducedV.WOrig v)))
               (inst_rootFeats I))
      | (ReducedN.CGranular n w, ReducedV.WOrig v) =>
          Reduced.DependeeSet.union
            (SOsh.filterMap (fun '(q, d) =>
                 if andb (PackageEqb.eqb q (n, v))
                      (andb (slotActive (inst_root I) (n, v) d)
                         (negb (sOptional d)))
                 then Some (ReducedN.CSlot n (inst_gran I v) d,
                            gransOf (inst_gran I)
                              (evalReqBy Vq (sName d) (sRange d)))
                 else None)
               (inst_slots I))
            (SOlh.filterMap (fun '(q, l) =>
                 if PackageEqb.eqb q (n, v)
                 then Some (ReducedN.CClass l,
                            Reduced.VSet.singleton
                              (ReducedV.WName (ReducedN.CGranular n w)))
                 else None)
               (inst_links I))
      | (ReducedN.CFeaturePackage n f _, ReducedV.WOrig v) =>
          Reduced.DependeeSet.add
            (ReducedN.CGranular n (inst_gran I v),
              Reduced.VSet.singleton (ReducedV.WOrig v))
            (SOfh.unionMap (fun '(((n', v'), f0), e) =>
                 if negb (andb (PackageEqb.eqb (n', v') (n, v)) (FEqb.eqb f0 f))
                 then Reduced.DependeeSet.empty
                 else
                   Reduced.DependeeSet.union
                     (match e with
                      | FeatureEntry.EFeat f2 =>
                          Reduced.DependeeSet.singleton
                            (ReducedN.CFeaturePackage n f2 (inst_gran I v),
                             Reduced.VSet.singleton (ReducedV.WOrig v))
                      | _ => Reduced.DependeeSet.empty
                      end)
                     (Reduced.DependeeSet.union
                        (match entryActivates e with
                         | Some a =>
                             SOsh.map (fun '(_, d) =>
                                 (ReducedN.CSlot n (inst_gran I v) d,
                                  gransOf (inst_gran I)
                                    (evalReqBy Vq (sName d) (sRange d))))
                               (slotsAt (inst_slots I) (inst_root I) (n, v) a)
                         | None => Reduced.DependeeSet.empty
                         end)
                        (match entryDelivers e with
                         | Some (a, f') =>
                             SOsh.map (fun '(_, d) =>
                                 (ReducedN.CDecision n (inst_gran I v) f d f',
                                  gransOf (inst_gran I)
                                    (evalReqBy Vq (sName d) (sRange d))))
                               (slotsAt (inst_slots I) (inst_root I) (n, v) a)
                         | None => Reduced.DependeeSet.empty
                         end)))
               (inst_fdefs I))
      | (ReducedN.CSlot _ _ d, ReducedV.WClass w) =>
          Reduced.DependeeSet.add
            (ReducedN.CGranular (sName d) w,
             inGran (inst_gran I) w (evalReqBy Vq (sName d) (sRange d)))
            (SOfsh.map (fun f =>
                 (ReducedN.CFeaturePackage (sName d) f w,
                  inGran (inst_gran I) w
                    (evalReqBy Vq (sName d) (sRange d))))
               (slotRequests d (inst_default I)))
      | (ReducedN.CDecision n w0 _ d f', ReducedV.WClass w) =>
          Reduced.DependeeSet.add
            (ReducedN.CSlot n w0 d, Reduced.VSet.singleton (ReducedV.WClass w))
            (Reduced.DependeeSet.singleton
               (ReducedN.CFeaturePackage (sName d) f' w,
                inGran (inst_gran I) w
                  (evalReqBy Vq (sName d) (sRange d))))
      | _ => Reduced.DependeeSet.empty
      end.

    Definition dependees (I : Inst) (p : Reduced.Package.t) :
        Reduced.DependeeSet.t :=
      dependeesBy (Source.versions (inst_real I)) I p.

    Module SOhe :=
      SetOps Reduced.Dependee Reduced.DependencyElt Reduced.DependeeSet
      Reduced.DependencyRel.
    Definition depEdges (p : Reduced.Package.t) (hs : Reduced.DependeeSet.t) :
        Reduced.DependencyRel.t :=
      SOhe.map (fun h => (p, h)) hs.

    Module SOpe :=
      SetOps Reduced.Package Reduced.DependencyElt Reduced.PackageSet
      Reduced.DependencyRel.
    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      SOpe.unionMap (fun p =>
          depEdges p
            (dependees I p))
        (reduceReal I).

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) rootPkg.

    Lemma mem_gransOf : forall g vs v,
        Reduced.VSet.In v (gransOf g vs) <->
        exists u, VSet.In u vs /\ v = ReducedV.WClass (g u).
    Proof.
      intros g vs v; unfold gransOf; rewrite SOvv.mem_map; reflexivity.
    Qed.

    Lemma mem_inGran : forall g w vs v,
        Reduced.VSet.In v (inGran g w vs) <->
        exists u, VSet.In u vs /\ g u = w /\ v = ReducedV.WOrig u.
    Proof.
      intros g w vs v; unfold inGran; rewrite SOvv.mem_filterMap_if.
      cbn beta; setoid_rewrite GEqb.eqb_true_iff; reflexivity.
    Qed.

    Lemma mem_granularReal : forall g R p,
        Reduced.PackageSet.In p (granularReal g R) <->
        exists n v, PackageSet.In (n, v) R /\
          p = (ReducedN.CGranular n (g v), ReducedV.WOrig v).
    Proof.
      intros g R p; unfold granularReal; rewrite SOpp.mem_map; split.
      - intros [[n v] [HR He]]; cbn beta iota in He.
        exists n, v; split; assumption.
      - intros [n [v [HR ->]]]; exists (n, v); split;
          [exact HR | reflexivity].
    Qed.

    Lemma mem_featurePackageReal : forall g support p,
        Reduced.PackageSet.In p (featurePackageReal g support) <->
        exists n v f, SupportRel.In ((n, v), f) support /\
          p = (ReducedN.CFeaturePackage n f (g v), ReducedV.WOrig v).
    Proof.
      intros g support p; unfold featurePackageReal; rewrite SOsp.mem_map;
        split.
      - intros [[[n v] f] [HR He]]; cbn beta iota in He.
        exists n, v, f; split; assumption.
      - intros [n [v [f [HR ->]]]]; exists ((n, v), f); split;
          [exact HR | reflexivity].
    Qed.

    Lemma mem_slotReal : forall g R Sigma r p,
        Reduced.PackageSet.In p (slotReal g R Sigma r) <->
        exists n v d u, SlotRel.In ((n, v), d) Sigma /\
          slotActive r (n, v) d = true /\
          VSet.In u (evalReq R (sName d) (sRange d)) /\
          p = (ReducedN.CSlot n (g v) d, ReducedV.WClass (g u)).
    Proof.
      intros g R Sigma r p; unfold slotReal.
      rewrite SOslp.mem_unionMap; split.
      - intros [[[n v] d] [Hs Hx]]; cbn beta iota in Hx.
        apply SOslp.in_if_empty in Hx as [Ha Hx].
        apply SOvp.mem_map in Hx; destruct Hx as [u [Hu ->]].
        exists n, v, d, u; repeat split; assumption.
      - intros [n [v [d [u [Hs [Ha [Hu ->]]]]]]].
        exists ((n, v), d); split; [exact Hs | cbn beta iota].
        rewrite Ha; apply SOvp.mem_map; exists u; split;
          [exact Hu | reflexivity].
    Qed.

    Lemma mem_decisionReal : forall g R Df Sigma r p,
        Reduced.PackageSet.In p (decisionReal g R Df Sigma r) <->
        exists n v f e a f' d u,
          FeatureDefinitionRel.In (((n, v), f), e) Df /\
          entryDelivers e = Some (a, f') /\
          SlotRel.In ((n, v), d) Sigma /\ sAlias d = a /\
          slotActive r (n, v) d = true /\
          VSet.In u (evalReq R (sName d) (sRange d)) /\
          p = (ReducedN.CDecision n (g v) f d f', ReducedV.WClass (g u)).
    Proof.
      intros g R Df Sigma r p; unfold decisionReal.
      rewrite SOfp.mem_unionMap; split.
      - intros [[[[n v] f] e] [Hf Hx]]; cbn beta iota in Hx.
        destruct (entryDelivers e) as [[a f'] |] eqn:Ee;
          [| exfalso; exact (SOslp.empty_in _ Hx)].
        apply SOslp.mem_unionMap in Hx; destruct Hx as [[q d] [Hq Hx]];
          cbn beta iota in Hx.
        apply mem_slotsAt in Hq; destruct Hq as [Hs [-> [Ha Hact]]].
        apply SOvp.mem_map in Hx; destruct Hx as [u [Hu ->]].
        exists n, v, f, e, a, f', d, u; repeat split; assumption.
      - intros [n [v [f [e [a [f' [d [u
          [Hf [Ee [Hs [Ha [Hact [Hu ->]]]]]]]]]]]]]].
        exists (((n, v), f), e); split; [exact Hf | cbn beta iota].
        rewrite Ee; apply SOslp.mem_unionMap; exists ((n, v), d); split.
        { apply mem_slotsAt; repeat split; assumption. }
        cbn beta iota; apply SOvp.mem_map; exists u; split;
          [exact Hu | reflexivity].
    Qed.

    Lemma mem_classReal : forall g R lambda p,
        Reduced.PackageSet.In p (classReal g R lambda) <->
        exists n v l, LinksRel.In ((n, v), l) lambda /\
          PackageSet.In (n, v) R /\
          p = (ReducedN.CClass l, ReducedV.WName (ReducedN.CGranular n (g v))).
    Proof.
      intros g R lambda p; unfold classReal; rewrite SOlp.mem_filterMap; split.
      - intros [[[n v] l] [Hl He]]; cbn beta iota in He.
        rewrite if_some_iff, PackageSet.mem_spec in He; destruct He as [HR <-].
        exists n, v, l; auto.
      - intros [n [v [l [Hl [HR ->]]]]]; exists ((n, v), l); split;
          [exact Hl | cbn beta iota].
        rewrite (proj2 (PackageSet.mem_spec _ _) HR); reflexivity.
    Qed.

    Lemma mem_linkRel : forall g lambda q k,
        ConflictClass.ConflictClassRel.In (q, k) (linkRel g lambda) <->
        exists n v l, LinksRel.In ((n, v), l) lambda /\
          q = (ReducedN.CGranular n (g v), ReducedV.WOrig v) /\ k =
            ReducedN.CClass l.
    Proof.
      intros g lambda q k; unfold linkRel; rewrite SOlc.mem_map; split.
      - intros [[[n v] l] [Hl He]]; cbn beta iota in He.
        injection He as -> ->; exists n, v, l; repeat split; exact Hl.
      - intros [n [v [l [Hl [-> ->]]]]]; exists ((n, v), l); split;
          [exact Hl | reflexivity].
    Qed.

    Lemma mem_reduceReal :
      forall I p,
        Reduced.PackageSet.In p
          (reduceReal I) <->
        p = rootPkg \/
          Reduced.PackageSet.In p (granularReal (inst_gran I) (inst_real I)) \/
        Reduced.PackageSet.In p
          (featurePackageReal (inst_gran I) (inst_support I)) \/
        Reduced.PackageSet.In p
          (slotReal (inst_gran I) (inst_real I) (inst_slots I) (inst_root I)) \/
        Reduced.PackageSet.In p
          (decisionReal (inst_gran I) (inst_real I) (inst_fdefs I)
             (inst_slots I) (inst_root I)) \/
        Reduced.PackageSet.In p
          (classReal (inst_gran I) (inst_real I) (inst_links I)).
    Proof.
      intros; unfold reduceReal; rewrite !Reduced.PackageSet.union_spec.
      rewrite Reduced.PackageSet.singleton_spec; reflexivity.
    Qed.

    Lemma real_shape :
      forall I m v',
        Reduced.PackageSet.In (m, v') (reduceReal I) <->
        match m with
        | ReducedN.CRoot => v' = ReducedV.WUnit
        | ReducedN.CGranular n w =>
            exists v, v' = ReducedV.WOrig v /\
              PackageSet.In (n, v) (inst_real I) /\
              w = inst_gran I v
        | ReducedN.CFeaturePackage n f w =>
            exists v, v' = ReducedV.WOrig v /\
              SupportRel.In ((n, v), f) (inst_support I) /\ w = inst_gran I v
        | ReducedN.CSlot n w d =>
            SlotOwned (inst_gran I) (inst_slots I) (inst_root I) n w d /\
            exists u, VSet.In u (evalReq (inst_real I) (sName d) (sRange d)) /\
              v' = ReducedV.WClass (inst_gran I u)
        | ReducedN.CDecision n w f d f' =>
            DecisionOwned (inst_gran I) (inst_fdefs I) (inst_slots I)
              (inst_root I) n w f d f' /\
            exists u, VSet.In u (evalReq (inst_real I) (sName d) (sRange d)) /\
              v' = ReducedV.WClass (inst_gran I u)
        | ReducedN.CClass l =>
            exists n v, v' =
              ReducedV.WName (ReducedN.CGranular n (inst_gran I v)) /\
              LinksRel.In ((n, v), l) (inst_links I) /\
              PackageSet.In (n, v) (inst_real I)
        end.
    Proof.
      intros I m v'.
      rewrite mem_reduceReal, mem_granularReal, mem_featurePackageReal,
        mem_slotReal, mem_decisionReal, mem_classReal;
        unfold rootPkg, SlotOwned, DecisionOwned.
      split.
      - intros [He | [He | [He | [He | [He | He]]]]]; mem_destruct; eauto 20.
      - destruct m as [| n w | n f w | n w d | n w f d f' | l];
          cbn beta iota.
        + intros ->; left; reflexivity.
        + intros [v [-> [HR ->]]]; right; left; exists n, v; auto.
        + intros [v [-> [Hs ->]]]; right; right; left; exists n, v, f; auto.
        + intros [[v [<- [Hs Hact]]] [u [Hu ->]]].
          right; right; right; left; exists n, v, d, u; auto.
        + intros [[v [e [<- [Hf [Ee [Hs Hact]]]]]] [u [Hu ->]]].
          right; right; right; right; left.
          exists n, v, f, e, (sAlias d), f', d, u; repeat split; assumption.
        + intros [n [v [-> [Hl HR]]]]; right; right; right; right; right.
          exists n, v, l; auto.
    Qed.

    Lemma mem_versions_class : forall I l u,
        Reduced.VSet.In u (versions I (ReducedN.CClass l))
        <-> exists n v, u =
          ReducedV.WName (ReducedN.CGranular n (inst_gran I v)) /\
          LinksRel.In ((n, v), l) (inst_links I) /\
            PackageSet.In (n, v) (inst_real I).
    Proof.
      intros; cbn [versions]; rewrite SOlv.mem_filterMap; split.
      - intros [[[n v] l'] [Hl He]]; cbn beta iota in He.
        rewrite if_some_iff, andb_true_iff, NEqb.eqb_true_iff,
          PackageSet.mem_spec
          in He.
        destruct He as [[-> HR] <-]; exists n, v; auto.
      - intros [n [v [-> [Hl HR]]]]; exists ((n, v), l); split;
          [exact Hl | cbn beta iota].
        rewrite NEqb.eqb_refl, (proj2 (PackageSet.mem_spec _ _) HR);
          reflexivity.
    Qed.

    Lemma versions_class_reduceReal :
      forall I l v,
        Reduced.VSet.In v
          (versions I (ReducedN.CClass l)) <->
        exists n, v = ReducedV.WName n /\
          ConflictClass.Reduction.Reduced.VSet.In
            (ConflictClass.Reduction.ReducedV.OfName n)
            (ConflictClass.Reduction.Reduced.versions
               (ConflictClass.Reduction.reduceReal
                  (ConflictClass.MkInst
                     (granularReal (inst_gran I) (inst_real I))
                     Reduced.DependencyRel.empty
                     (linkRel (inst_gran I) (inst_links I)) rootPkg))
               (ConflictClass.Reduction.ReducedN.Class (ReducedN.CClass l))).
    Proof.
      intros I l u.
      rewrite mem_versions_class, ConflictClass.Reduction.Locality.versions_cls.
      cbn [ConflictClass.inst_real ConflictClass.inst_cls].
      split.
      - intros [n [v [-> [Hl Em]]]].
        exists (ReducedN.CGranular n (inst_gran I v)); split; [reflexivity |].
        apply ConflictClass.Reduction.Locality.SOpv.mem_map.
        exists (ReducedN.CGranular n (inst_gran I v), ReducedV.WOrig v);
          split; [| reflexivity].
        apply ConflictClass.Reduction.Locality.mem_inClass; split.
        + apply mem_granularReal; exists n, v; split; [exact Em | reflexivity].
        + apply mem_linkRel; exists n, v, l; repeat split; exact Hl.
      - intros [m [-> Hn]];
          apply ConflictClass.Reduction.Locality.SOpv.mem_map in Hn.
        destruct Hn as [[m' w] [Hq E]]; injection E as ->.
        apply ConflictClass.Reduction.Locality.mem_inClass in Hq;
          destruct Hq as [Hq Hc].
        apply mem_linkRel in Hc;
          destruct Hc as [n [v [l' [Hl [[= -> ->] Ek]]]]].
        injection Ek as <-.
        apply mem_granularReal in Hq; destruct Hq as [n' [v' [HR E]]].
        injection E as E1 _ E3; subst n' v'.
        exists n, v; auto.
    Qed.

    Lemma mem_reduceDeps :
      forall I (p : Reduced.Package.t) (h : Reduced.Dependee.t),
        Reduced.DependencyRel.In (p, h)
          (reduceDeps I) <->
        Reduced.PackageSet.In p
          (reduceReal I) /\
        Reduced.DependeeSet.In h
          (dependees I p).
    Proof.
      intros I p
        [n vs]; unfold reduceDeps; rewrite SOpe.mem_unionMap.
      split.
      - intros [q [Hq Hy]]; cbn beta iota in Hy.
        unfold depEdges in Hy; apply SOhe.mem_map in Hy.
        mem_destruct; split; assumption.
      - intros [Hp Hh].
        exists p; split; [exact Hp | cbn beta iota].
        unfold depEdges; apply SOhe.mem_map.
        exists (n, vs); split; [exact Hh | reflexivity].
    Qed.

    Definition Inert (p : Reduced.Package.t) : Prop :=
      match p with
      | (ReducedN.CRoot, ReducedV.WUnit) => False
      | (ReducedN.CGranular _ _, ReducedV.WOrig _) => False
      | (ReducedN.CFeaturePackage _ _ _, ReducedV.WOrig _) => False
      | (ReducedN.CSlot _ _ _, ReducedV.WClass _) => False
      | (ReducedN.CDecision _ _ _ _ _, ReducedV.WClass _) => False
      | _ => True
      end.

    Lemma dep_inert :
      forall I p,
        Inert p ->
        dependees I p = Reduced.DependeeSet.empty.
    Proof.
      intros I [n w] Hi; destruct n; destruct w; try (exfalso; exact Hi);
        reflexivity.
    Qed.

    Lemma mem_dep_root :
      forall g R support Df Sigma lambda default n_r v_r fs_r h,
        Reduced.DependeeSet.In h
          (dependees (MkInst R Sigma Df lambda support g default (n_r, v_r)
                        fs_r) rootPkg) <->
        h = (ReducedN.CGranular n_r (g v_r),
             Reduced.VSet.singleton (ReducedV.WOrig v_r)) \/
        exists f, FSet.In f fs_r /\
          h = (ReducedN.CFeaturePackage n_r f (g v_r),
            Reduced.VSet.singleton (ReducedV.WOrig v_r)).
    Proof.
      intros; cbn [dependees dependeesBy rootPkg inst_gran inst_root
                   inst_rootFeats].
      rewrite Reduced.DependeeSet.add_spec, SOfsh.mem_map.
      split; (intros [Hx | [f [Hf Hx]]];
              [left; exact Hx
               | right; exists f; split; [exact Hf | exact Hx]]).
    Qed.

    Lemma mem_depBy_granular :
      forall Vq I n w v h,
        Reduced.DependeeSet.In h
          (dependeesBy Vq I (ReducedN.CGranular n w, ReducedV.WOrig v)) <->
        ((exists d, SlotRel.In ((n, v), d) (inst_slots I) /\
            slotActive (inst_root I) (n, v) d = true /\
            sOptional d = false /\
            h = (ReducedN.CSlot n (inst_gran I v) d,
                 gransOf (inst_gran I) (evalReqBy Vq (sName d) (sRange d)))) \/
         (exists l, LinksRel.In ((n, v), l) (inst_links I) /\
            h = (ReducedN.CClass l,
                 Reduced.VSet.singleton
                   (ReducedV.WName (ReducedN.CGranular n w))))).
    Proof.
      intros; cbn [dependeesBy].
      rewrite Reduced.DependeeSet.union_spec, SOsh.mem_filterMap,
        SOlh.mem_filterMap.
      split.
      - intros [[[q d] [Hs He]] | [[q l] [Hl He]]]; cbn beta iota in He;
          rewrite if_some_iff in He.
        + rewrite !andb_true_iff, PackageEqb.eqb_true_iff, negb_true_iff in He.
          destruct He as [[-> [Ha Ho]] <-]; left; exists d; auto.
        + rewrite PackageEqb.eqb_true_iff in He; destruct He as [-> <-].
          right; exists l; auto.
      - intros [[d [Hs [Ha [Ho ->]]]] | [l [Hl ->]]].
        + left; exists ((n, v), d); split; [exact Hs | cbn beta iota].
          rewrite PackageEqb.eqb_refl, Ha, Ho; reflexivity.
        + right; exists ((n, v), l); split; [exact Hl | cbn beta iota].
          rewrite PackageEqb.eqb_refl; reflexivity.
    Qed.

    Lemma mem_dep_granular :
      forall I n w v h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.CGranular n w, ReducedV.WOrig v)) <->
        ((exists d, SlotRel.In ((n, v), d) (inst_slots I) /\
            slotActive (inst_root I) (n, v) d = true /\
            sOptional d = false /\
            h = (ReducedN.CSlot n (inst_gran I v) d,
                 gransOf (inst_gran I)
                   (evalReq (inst_real I) (sName d) (sRange d)))) \/
         (exists l, LinksRel.In ((n, v), l) (inst_links I) /\
            h = (ReducedN.CClass l,
                 Reduced.VSet.singleton
                   (ReducedV.WName (ReducedN.CGranular n w))))).
    Proof.
      intros; unfold dependees; apply mem_depBy_granular.
    Qed.

    Lemma mem_depBy_featurePackage :
      forall Vq I n f w v h,
        Reduced.DependeeSet.In h
          (dependeesBy Vq I
           (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v)) <->
        (h =
           (ReducedN.CGranular n (inst_gran I v),
             Reduced.VSet.singleton (ReducedV.WOrig v)) \/
         exists e, FeatureDefinitionRel.In (((n, v), f), e) (inst_fdefs I) /\
           ((exists f', e = FeatureEntry.EFeat f' /\
               h = (ReducedN.CFeaturePackage n f' (inst_gran I v),
                    Reduced.VSet.singleton (ReducedV.WOrig v))) \/
            (exists a d, entryActivates e = Some a /\
               SlotRel.In ((n, v), d) (inst_slots I) /\ sAlias d = a /\
               slotActive (inst_root I) (n, v) d = true /\
               h = (ReducedN.CSlot n (inst_gran I v) d,
                    gransOf (inst_gran I)
                      (evalReqBy Vq (sName d) (sRange d)))) \/
            (exists a f' d, entryDelivers e = Some (a, f') /\
               SlotRel.In ((n, v), d) (inst_slots I) /\ sAlias d = a /\
               slotActive (inst_root I) (n, v) d = true /\
               h = (ReducedN.CDecision n (inst_gran I v) f d f',
                    gransOf (inst_gran I)
                      (evalReqBy Vq (sName d) (sRange d)))))).
    Proof.
      intros; cbn [dependeesBy].
      rewrite Reduced.DependeeSet.add_spec, SOfh.mem_unionMap.
      split.
      - intros [Hh | [[[[n' v'] f0] e] [Hfd Hh]]].
        + left; exact Hh.
        + cbn beta iota in Hh.
          destruct (negb (andb (PackageEqb.eqb (n', v') (n, v))
                           (FEqb.eqb f0 f))) eqn:Ek;
            [exfalso; exact (Reduced.DependeeSet.empty_spec Hh) |].
          rewrite negb_false_iff, andb_true_iff, PackageEqb.eqb_true_iff,
            FEqb.eqb_true_iff in Ek; destruct Ek as [[= -> ->] ->].
          rewrite !Reduced.DependeeSet.union_spec in Hh.
          right; exists e; split; [exact Hfd |].
          destruct Hh as [Hh | [Hh | Hh]].
          * destruct e as [f2 | a0 | a0 f' | a0 f'];
              try (exfalso; exact (Reduced.DependeeSet.empty_spec Hh)).
            apply Reduced.DependeeSet.singleton_spec in Hh; subst h.
            left; exists f2; split; reflexivity.
          * destruct (entryActivates e) as [a |] eqn:Ea;
              [| exfalso; exact (Reduced.DependeeSet.empty_spec Hh)].
            apply SOsh.mem_map in Hh; destruct Hh as [[q d] [Hq ->]].
            apply mem_slotsAt in Hq; destruct Hq as [Hs [-> [Ha Hact]]].
            right; left; exists a, d; repeat split; assumption.
          * destruct (entryDelivers e) as [[a f'] |] eqn:Ea;
              [| exfalso; exact (Reduced.DependeeSet.empty_spec Hh)].
            apply SOsh.mem_map in Hh; destruct Hh as [[q d] [Hq ->]].
            apply mem_slotsAt in Hq; destruct Hq as [Hs [-> [Ha Hact]]].
            right; right; exists a, f', d; repeat split; assumption.
      - intros [Hh | [e [Hfd Hcase]]]; [left; exact Hh | right].
        exists (((n, v), f), e); split; [exact Hfd | cbn beta iota].
        rewrite PackageEqb.eqb_refl, FEqb.eqb_refl; cbn [andb negb].
        rewrite !Reduced.DependeeSet.union_spec.
        destruct Hcase as [[f2 [-> ->]] | [Hc | Hc]].
        + left; cbn [entryActivates entryDelivers].
          apply Reduced.DependeeSet.singleton_spec; reflexivity.
        + destruct Hc as [a [d [Ea [Hs [Ha [Hact ->]]]]]].
          right; left; rewrite Ea; apply SOsh.mem_map.
          exists ((n, v), d); split; [| reflexivity].
          apply mem_slotsAt; repeat split; assumption.
        + destruct Hc as [a [f' [d [Ea [Hs [Ha [Hact ->]]]]]]].
          right; right; rewrite Ea; apply SOsh.mem_map.
          exists ((n, v), d); split; [| reflexivity].
          apply mem_slotsAt; repeat split; assumption.
    Qed.

    Lemma mem_dep_featurePackage :
      forall I n f w v h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v)) <->
        (h =
           (ReducedN.CGranular n (inst_gran I v),
             Reduced.VSet.singleton (ReducedV.WOrig v)) \/
         exists e, FeatureDefinitionRel.In (((n, v), f), e) (inst_fdefs I) /\
           ((exists f', e = FeatureEntry.EFeat f' /\
               h = (ReducedN.CFeaturePackage n f' (inst_gran I v),
                    Reduced.VSet.singleton (ReducedV.WOrig v))) \/
            (exists a d, entryActivates e = Some a /\
               SlotRel.In ((n, v), d) (inst_slots I) /\ sAlias d = a /\
               slotActive (inst_root I) (n, v) d = true /\
               h = (ReducedN.CSlot n (inst_gran I v) d,
                    gransOf (inst_gran I)
                      (evalReq (inst_real I) (sName d) (sRange d)))) \/
            (exists a f' d, entryDelivers e = Some (a, f') /\
               SlotRel.In ((n, v), d) (inst_slots I) /\ sAlias d = a /\
               slotActive (inst_root I) (n, v) d = true /\
               h = (ReducedN.CDecision n (inst_gran I v) f d f',
                    gransOf (inst_gran I)
                      (evalReq (inst_real I) (sName d) (sRange d)))))).
    Proof. intros; unfold dependees; apply mem_depBy_featurePackage. Qed.

    Lemma mem_depBy_slot :
      forall Vq I n w d w' h,
        Reduced.DependeeSet.In h
          (dependeesBy Vq I (ReducedN.CSlot n w d, ReducedV.WClass w')) <->
        h = (ReducedN.CGranular (sName d) w',
             inGran (inst_gran I) w' (evalReqBy Vq (sName d) (sRange d))) \/
        exists f, FSet.In f (slotRequests d (inst_default I)) /\
          h = (ReducedN.CFeaturePackage (sName d) f w',
               inGran (inst_gran I) w' (evalReqBy Vq (sName d) (sRange d))).
    Proof.
      intros; cbn [dependeesBy].
      rewrite Reduced.DependeeSet.add_spec, SOfsh.mem_map; reflexivity.
    Qed.

    Lemma mem_dep_slot :
      forall I n w d w' h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.CSlot n w d, ReducedV.WClass w')) <->
        h = (ReducedN.CGranular (sName d) w',
             inGran (inst_gran I) w'
               (evalReq (inst_real I) (sName d) (sRange d))) \/
        exists f, FSet.In f (slotRequests d (inst_default I)) /\
          h = (ReducedN.CFeaturePackage (sName d) f w',
               inGran (inst_gran I) w'
                 (evalReq (inst_real I) (sName d) (sRange d))).
    Proof. intros; unfold dependees; apply mem_depBy_slot. Qed.

    Lemma mem_depBy_decision :
      forall Vq I n w f d f' w' h,
        Reduced.DependeeSet.In h
          (dependeesBy Vq I
           (ReducedN.CDecision n w f d f', ReducedV.WClass w')) <->
        h = (ReducedN.CSlot n w d,
             Reduced.VSet.singleton (ReducedV.WClass w')) \/
        h = (ReducedN.CFeaturePackage (sName d) f' w',
             inGran (inst_gran I) w' (evalReqBy Vq (sName d) (sRange d))).
    Proof.
      intros; cbn [dependeesBy].
      rewrite Reduced.DependeeSet.add_spec, Reduced.DependeeSet.singleton_spec;
        reflexivity.
    Qed.

    Lemma mem_dep_decision :
      forall I n w f d f' w' h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.CDecision n w f d f', ReducedV.WClass w')) <->
        h = (ReducedN.CSlot n w d,
             Reduced.VSet.singleton (ReducedV.WClass w')) \/
        h = (ReducedN.CFeaturePackage (sName d) f' w',
             inGran (inst_gran I) w'
               (evalReq (inst_real I) (sName d) (sRange d))).
    Proof. intros; unfold dependees; apply mem_depBy_decision. Qed.
    Module SOtp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
    Definition cargoResolution (S : Reduced.PackageSet.t) : PackageSet.t :=
      SOtp.filterMap (fun '(m, u) =>
          match m, u with
          | ReducedN.CGranular n _, ReducedV.WOrig v => Some (n, v)
          | _, _ => None
          end)
        S.

    Lemma mem_cargoResolution : forall S n v,
        PackageSet.In (n, v) (cargoResolution S) <->
        exists w, Reduced.PackageSet.In
          (ReducedN.CGranular n w, ReducedV.WOrig v) S.
    Proof.
      intros S n v; unfold cargoResolution; rewrite SOtp.mem_filterMap; split.
      - intros [[m u] [Hin He]]; cbn beta iota in He.
        destruct m; try discriminate; destruct u; try discriminate.
        injection He as -> ->; exists w; exact Hin.
      - intros [w Hin]; exists (ReducedN.CGranular n w, ReducedV.WOrig v);
        split;
          [exact Hin | reflexivity].
    Qed.

    Module SOtf := SetOps Reduced.Package F Reduced.PackageSet FSet.
    Definition featsAt (S : Reduced.PackageSet.t) (p : Package.t) : FSet.t :=
      SOtf.filterMap (fun '(m, u) =>
          match m, u with
          | ReducedN.CFeaturePackage n f _, ReducedV.WOrig v =>
              if PackageEqb.eqb (n, v) p then Some f else None
          | _, _ => None
          end)
        S.

    Lemma mem_featsAt : forall S n v f,
        FSet.In f (featsAt S (n, v)) <->
        exists w,
          Reduced.PackageSet.In
            (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v) S.
    Proof.
      intros S n v f; unfold featsAt; rewrite SOtf.mem_filterMap; split.
      - intros [[m u] [Hin He]]; cbn beta iota in He.
        destruct m; try discriminate; destruct u; try discriminate.
        rewrite if_some_iff, PackageEqb.eqb_true_iff in He.
        destruct He as [[= -> ->] ->]; exists w; exact Hin.
      - intros [w Hin];
        exists (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v);
          split; [exact Hin | cbn beta iota].
        rewrite PackageEqb.eqb_refl; reflexivity.
    Qed.

    Module SOpf := SetOps Package Featured PackageSet FeaturedSet.
    Definition features (S : Reduced.PackageSet.t) : FeaturedSet.t :=
      SOpf.map (fun p => (p, featsAt S p)) (cargoResolution S).

    Lemma mem_features : forall S p fs,
        FeaturedSet.In (p, fs) (features S) <->
        PackageSet.In p (cargoResolution S) /\ fs = featsAt S p.
    Proof.
      intros S p fs; unfold features; rewrite SOpf.mem_map; split.
      - intros [q [Hq He]]; injection He as -> ->; split;
          [exact Hq | reflexivity].
      - intros [Hp ->]; exists p; split; [exact Hp | reflexivity].
    Qed.

    Module SOtv2 := SetOps Reduced.Package V Reduced.PackageSet VSet.
    Definition versionsAt (S : Reduced.PackageSet.t) (n : N.t)
        (w : G.t) : VSet.t :=
      SOtv2.filterMap (fun '(m, v) =>
          match m, v with
          | ReducedN.CGranular n' w', ReducedV.WOrig u =>
              if andb (NEqb.eqb n' n) (GEqb.eqb w' w) then Some u else None
          | _, _ => None
          end)
        S.

    Lemma mem_versionsAt : forall S n w u,
        VSet.In u (versionsAt S n w) <->
        Reduced.PackageSet.In (ReducedN.CGranular n w, ReducedV.WOrig u) S.
    Proof.
      intros S n w u; unfold versionsAt; rewrite SOtv2.mem_filterMap; split.
      - intros [[m v] [Hin He]]; cbn beta iota in He.
        destruct m; try discriminate; destruct v; try discriminate.
        rewrite if_some_iff, andb_true_iff, NEqb.eqb_true_iff, GEqb.eqb_true_iff
          in He.
        destruct He as [[-> ->] ->]; exact Hin.
      - intro Hin; exists (ReducedN.CGranular n w, ReducedV.WOrig u); split;
          [exact Hin | cbn beta iota].
        rewrite NEqb.eqb_refl, GEqb.eqb_refl; reflexivity.
    Qed.

    Module SOtpar :=
      SetOps Reduced.Package ParentElt Reduced.PackageSet ParentRel.
    Module SOvpar := SetOps V ParentElt VSet ParentRel.
    Definition parents (I : Inst) (S : Reduced.PackageSet.t) : ParentRel.t :=
      SOtpar.unionMap (fun '(m, v') =>
          match m, v' with
          | ReducedN.CSlot n w d, ReducedV.WClass w' =>
              SOvpar.unionMap (fun v =>
                  if andb (SlotRel.mem ((n, v), d) (inst_slots I))
                       (andb (slotActive (inst_root I) (n, v) d)
                          (orb (negb (sOptional d))
                             (activatedb (inst_fdefs I) (featsAt S (n, v))
                                (n, v)
                                (sAlias d))))
                  then SOvpar.map (fun u => (((n, v), sSite d), u))
                         (versionsAt S (sName d) w')
                  else ParentRel.empty)
                (versionsAt S n w)
          | _, _ => ParentRel.empty
          end)
        S.

    Lemma mem_parents : forall I S n v s u,
        ParentRel.In (((n, v), s), u) (parents I S) <->
        exists w w' d,
          Reduced.PackageSet.In (ReducedN.CSlot n w d, ReducedV.WClass w') S /\
          Reduced.PackageSet.In (ReducedN.CGranular n w, ReducedV.WOrig v) S /\
          SlotRel.In ((n, v), d) (inst_slots I) /\ sSite d = s /\
          slotActive (inst_root I) (n, v) d = true /\
          (sOptional d = false \/
           Activated (inst_fdefs I) (featsAt S (n, v)) (n, v) (sAlias d)) /\
          Reduced.PackageSet.In
            (ReducedN.CGranular (sName d) w', ReducedV.WOrig u) S.
    Proof.
      intros I S n v s u; unfold parents.
      rewrite SOtpar.mem_unionMap; split.
      - intros [[m v'] [Hin Hy]]; cbn beta iota in Hy.
        destruct m; try (exfalso; exact (SOvpar.empty_in _ Hy));
          destruct v'; try (exfalso; exact (SOvpar.empty_in _ Hy)).
        rewrite SOvpar.mem_unionMap_if in Hy; cbn beta in Hy.
        destruct Hy as [v0 [Hv0 [Eb Hy]]].
        rewrite !andb_true_iff, SlotRel.mem_spec in Eb.
        destruct Eb as [Hs [Hact Ereq]].
        change (requiredb (inst_fdefs I) (featsAt S (n0, v0)) (n0, v0) d = true)
          in Ereq.
        apply requiredb_iff in Ereq.
        apply SOvpar.mem_map in Hy; destruct Hy as [u' [Hu' He]].
        injection He as -> -> -> ->.
        exists w, w0, d; repeat split; try assumption.
        + apply mem_versionsAt; exact Hv0.
        + apply mem_versionsAt; exact Hu'.
      - intros [w [w' [d [Hslot [Hown [Hs [Ha [Hact [Hreq Hcr]]]]]]]]].
        exists (ReducedN.CSlot n w d, ReducedV.WClass w'); split;
          [exact Hslot | cbn beta iota].
        apply SOvpar.mem_unionMap; exists v; split;
          [apply mem_versionsAt; exact Hown | cbn beta iota].
        rewrite (proj2 (SlotRel.mem_spec _ _) Hs), Hact.
        apply requiredb_iff in Hreq; unfold requiredb in Hreq; rewrite Hreq.
        cbn [andb].
        apply SOvpar.mem_map; exists u; split;
          [apply mem_versionsAt; exact Hcr | rewrite Ha; reflexivity].
    Qed.

    Theorem cargo_soundness :
      forall I (S : Reduced.PackageSet.t),
        SiteFunctional (inst_slots I) ->
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (cargoResolution S) (features S) (parents I S).
    Proof.
      unfold reduce.
      intros [R Sigma Df lambda support g default [n_r v_r] fs_r] S
        Hsite Hres.
      cbn [inst_slots] in Hsite.
      destruct Hres as [Hsub Hroot Hdep Huniq].
      assert (A1 : forall n w v,
          Reduced.PackageSet.In (ReducedN.CGranular n w, ReducedV.WOrig v) S ->
          PackageSet.In (n, v) R /\ w = g v).
      { intros n w v Hin; apply Hsub, real_shape in Hin.
        destruct Hin as [v' [E [HR ->]]]; injection E as <-; auto. }
      assert (A2 : forall n f w v,
          Reduced.PackageSet.In
            (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v) S ->
          SupportRel.In ((n, v), f) support /\ w = g v).
      { intros n f w v Hin; apply Hsub, real_shape in Hin.
        destruct Hin as [v' [E [Hsp ->]]]; injection E as <-; auto. }
      assert (A3 : forall n w d w',
          Reduced.PackageSet.In (ReducedN.CSlot n w d, ReducedV.WClass w') S ->
          exists u, VSet.In u (evalReq R (sName d) (sRange d)) /\ g u = w').
      { intros n w d w' Hin; apply Hsub, real_shape in Hin.
        destruct Hin as [_ [u [Hu E]]]; injection E as ->; eauto. }
      assert (A5 : forall n f w u u',
          Reduced.PackageSet.In
            (ReducedN.CFeaturePackage n f w, ReducedV.WOrig u') S ->
          Reduced.PackageSet.In (ReducedN.CGranular n w, ReducedV.WOrig u) S ->
          u' = u).
      { intros n f w u u' Hf Hc.
        destruct (A2 _ _ _ _ Hf) as [Hsp Egr]; subst w.
        assert (Hed : Reduced.DependencyRel.In
            ((ReducedN.CFeaturePackage n f (g u'), ReducedV.WOrig u'),
             (ReducedN.CGranular n (g u'),
              Reduced.VSet.singleton (ReducedV.WOrig u')))
            (reduceDeps
               (MkInst R Sigma Df lambda support g default (n_r, v_r) fs_r))).
        { apply mem_reduceDeps; split; [exact (Hsub _ Hf) |].
          apply mem_dep_featurePackage; left; reflexivity. }
        destruct (Hdep _ Hf _ _ Hed) as [w [Hw HwS]].
        apply Reduced.VSet.singleton_spec in Hw; subst w.
        assert (E := Huniq _ _ _ HwS Hc); injection E as E; exact E. }
      constructor;
        cbn [inst_real inst_support inst_fdefs inst_slots inst_links inst_gran
           inst_default inst_root inst_rootFeats].
      - intros [n v] Hp; apply mem_cargoResolution in Hp; destruct Hp as [w Hp].
        exact (proj1 (A1 _ _ _ Hp)).
      - assert (Hed : Reduced.DependencyRel.In
            (rootPkg, (ReducedN.CGranular n_r (g v_r),
                         Reduced.VSet.singleton (ReducedV.WOrig v_r)))
            (reduceDeps
               (MkInst R Sigma Df lambda support g default (n_r, v_r) fs_r))).
        { apply mem_reduceDeps; split; [exact (Hsub _ Hroot) |].
          apply mem_dep_root; left; reflexivity. }
        destruct (Hdep _ Hroot _ _ Hed) as [w [Hw HwS]].
        apply Reduced.VSet.singleton_spec in Hw; subst w.
        apply mem_cargoResolution; exists (g v_r); exact HwS.
      - intros n v v' Hv Hv' NE Hg.
        apply mem_cargoResolution in Hv; destruct Hv as [w Hv].
        apply mem_cargoResolution in Hv'; destruct Hv' as [w' Hv'].
        destruct (A1 _ _ _ Hv) as [_ Egr]; subst w.
        destruct (A1 _ _ _ Hv') as [_ Egr']; subst w'.
        rewrite <- Hg in Hv'.
        assert (E := Huniq _ _ _ Hv Hv'); injection E as E.
        contradiction NE.
      - intros [n v] fs Hp Hfs d Hd Hact Hopt.
        apply mem_features in Hfs; destruct Hfs as [_ ->].
        apply mem_cargoResolution in Hp; destruct Hp as [w0 Hp].
        destruct (A1 _ _ _ Hp) as [_ Egr0]; subst w0.
        assert (Achain : forall w,
            Reduced.PackageSet.In (ReducedN.CSlot n (g v) d, ReducedV.WClass w)
              S ->
            exists u, ParentRel.In (((n, v), sSite d), u)
                        (parents
                           (MkInst R Sigma Df lambda support g default
                              (n_r, v_r) fs_r) S) /\
              rgHolds (sRange d) u = true /\
              PackageSet.In (sName d, u) (cargoResolution S) /\
              forall fs', FeaturedSet.In ((sName d, u), fs')
                (features S) ->
              FSet.Subset (slotRequests d default) fs').
        { intros w Hslot.
          destruct (A3 _ _ _ _ Hslot) as [u0 [Hu0 Egr]].
          subst w.
          assert (Hed : Reduced.DependencyRel.In
              ((ReducedN.CSlot n (g v) d, ReducedV.WClass (g u0)),
               (ReducedN.CGranular (sName d) (g u0),
                inGran g (g u0) (evalReq R (sName d) (sRange d))))
              (reduceDeps
                 (MkInst R Sigma Df lambda support g default (n_r, v_r)
                    fs_r))).
          { apply mem_reduceDeps; split; [exact (Hsub _ Hslot) |].
            apply mem_dep_slot; left; reflexivity. }
          destruct (Hdep _ Hslot _ _ Hed) as [w [Hw HwS]].
          apply mem_inGran in Hw; destruct Hw as [u [Hu [Hgu ->]]].
          exists u; repeat split.
          - apply mem_parents; exists (g v), (g u0), d.
            split; [exact Hslot |].
            split; [exact Hp |].
            split; [exact Hd |].
            split; [reflexivity |].
            split; [exact Hact |].
            split; [exact Hopt | exact HwS].
          - apply mem_evalReq in Hu; exact (proj2 Hu).
          - apply mem_cargoResolution; exists (g u0); exact HwS.
          - intros fs' Hfs'; apply mem_features in Hfs';
              destruct Hfs' as [_ ->]; intros f Hf.
            assert (Hef : Reduced.DependencyRel.In
                ((ReducedN.CSlot n (g v) d, ReducedV.WClass (g u0)),
                 (ReducedN.CFeaturePackage (sName d) f (g u0),
                  inGran g (g u0) (evalReq R (sName d) (sRange d))))
                (reduceDeps
                   (MkInst R Sigma Df lambda support g default (n_r, v_r)
                      fs_r))).
            { apply mem_reduceDeps; split; [exact (Hsub _ Hslot) |].
              apply mem_dep_slot; right; exists f; split;
                [exact Hf | reflexivity]. }
            destruct (Hdep _ Hslot _ _ Hef) as [w' [Hw' Hw'S]].
            apply mem_inGran in Hw'; destruct Hw' as [u' [Hu' [Hgu' ->]]].
            assert (u' = u) by (apply (A5 (sName d) f (g u0));
                                assumption).
            subst u'.
            apply mem_featsAt; exists (g u0); exact Hw'S. }
        destruct Hopt as [Hno | Hacted].
        + assert (Hed : Reduced.DependencyRel.In
              ((ReducedN.CGranular n (g v), ReducedV.WOrig v),
               (ReducedN.CSlot n (g v) d,
                gransOf g (evalReq R (sName d) (sRange d))))
              (reduceDeps
                 (MkInst R Sigma Df lambda support g default (n_r, v_r)
                    fs_r))).
          { apply mem_reduceDeps; split; [exact (Hsub _ Hp) |].
            apply mem_dep_granular; left; exists d; repeat split; assumption. }
          destruct (Hdep _ Hp _ _ Hed) as [w [Hw HwS]].
          apply mem_gransOf in Hw; destruct Hw as [u1 [Hu1 ->]].
          exact (Achain _ HwS).
        + destruct Hacted as [f [Hffs Hent]].
          apply mem_featsAt in Hffs; destruct Hffs as [w1 Hffs].
          destruct (A2 _ _ _ _ Hffs) as [_ Egr1]; subst w1.
          assert (Hea : exists e',
            FeatureDefinitionRel.In (((n, v), f), e') Df /\
              entryActivates e' = Some (sAlias d)).
          { destruct Hent as [He | [[f' He] | [f' He]]].
            - exists (FeatureEntry.EDep (sAlias d)); split;
                [exact He | reflexivity].
            - exists (FeatureEntry.EDepFeat (sAlias d) f'); split;
                [exact He | reflexivity].
            - exists (FeatureEntry.EWeakFeat (sAlias d) f'); split;
                [exact He | reflexivity]. }
          destruct Hea as [e' [He' Ea]].
          assert (Hed : Reduced.DependencyRel.In
              ((ReducedN.CFeaturePackage n f (g v), ReducedV.WOrig v),
               (ReducedN.CSlot n (g v) d,
                gransOf g (evalReq R (sName d) (sRange d))))
              (reduceDeps
                 (MkInst R Sigma Df lambda support g default (n_r, v_r)
                    fs_r))).
          { apply mem_reduceDeps; split; [exact (Hsub _ Hffs) |].
            apply mem_dep_featurePackage; right; exists e';
              split; [exact He' |].
            right; left; exists (sAlias d), d; repeat split; assumption. }
          destruct (Hdep _ Hffs _ _ Hed) as [w [Hw HwS]].
          apply mem_gransOf in Hw; destruct Hw as [u1 [Hu1 ->]].
          exact (Achain _ HwS).
      - split.
        + intros [n v] fs f f0 Hfs Hf He.
          apply mem_features in Hfs; destruct Hfs as [_ ->].
          apply mem_featsAt in Hf; destruct Hf as [w Hf].
          destruct (A2 _ _ _ _ Hf) as [_ Egr]; subst w.
          assert (Hed : Reduced.DependencyRel.In
              ((ReducedN.CFeaturePackage n f (g v), ReducedV.WOrig v),
               (ReducedN.CFeaturePackage n f0 (g v),
                 Reduced.VSet.singleton (ReducedV.WOrig v)))
              (reduceDeps
                 (MkInst R Sigma Df lambda support g default (n_r, v_r)
                    fs_r))).
          { apply mem_reduceDeps; split; [exact (Hsub _ Hf) |].
            apply mem_dep_featurePackage; right; exists (FeatureEntry.EFeat f0);
              split; [exact He |].
            left; exists f0; split; reflexivity. }
          destruct (Hdep _ Hf _ _ Hed) as [w [Hw HwS]].
          apply Reduced.VSet.singleton_spec in Hw; subst w.
          apply mem_featsAt; exists (g v); exact HwS.
        + intros [n v] fs f a f' Hfs Hf Hent d u Hd Halias Hpi fs' Hfs'.
          apply mem_features in Hfs; destruct Hfs as [_ ->].
          apply mem_featsAt in Hf; destruct Hf as [w Hf].
          destruct (A2 _ _ _ _ Hf) as [_ Egr]; subst w.
          subst a.
          assert (He' : exists e',
            FeatureDefinitionRel.In (((n, v), f), e') Df /\
              entryDelivers e' = Some (sAlias d, f')).
          { destruct Hent as [He | He].
            - exists (FeatureEntry.EDepFeat (sAlias d) f'); split;
                [exact He | reflexivity].
            - exists (FeatureEntry.EWeakFeat (sAlias d) f'); split;
                [exact He | reflexivity]. }
          destruct He' as [e' [He' Ee]].
          apply mem_parents in Hpi;
            destruct Hpi as [w2 [w2' [d2 [Hslot2 [Hcr2 [Hs2 [Ha2 [Hact2
              [_ Hcr2t]]]]]]]]].
          assert (d2 = d) by exact (Hsite (n, v) d2 d Hs2 Hd Ha2); subst d2.
          destruct (A1 _ _ _ Hcr2) as [_ ->].
          assert (Hed : Reduced.DependencyRel.In
              ((ReducedN.CFeaturePackage n f (g v), ReducedV.WOrig v),
               (ReducedN.CDecision n (g v) f d f',
                gransOf g (evalReq R (sName d) (sRange d))))
              (reduceDeps
                 (MkInst R Sigma Df lambda support g default (n_r, v_r)
                    fs_r))).
          { apply mem_reduceDeps; split; [exact (Hsub _ Hf) |].
            apply mem_dep_featurePackage; right; exists e';
              split; [exact He' |].
            right; right; exists (sAlias d), f', d; repeat split;
              assumption. }
          destruct (Hdep _ Hf _ _ Hed) as [w [Hw HwS]].
          apply mem_gransOf in Hw; destruct Hw as [u1 [Hu1 ->]].
          assert (Hpin : Reduced.DependencyRel.In
              ((ReducedN.CDecision n (g v) f d f', ReducedV.WClass (g u1)),
               (ReducedN.CSlot n (g v) d,
                Reduced.VSet.singleton (ReducedV.WClass (g u1))))
              (reduceDeps
                 (MkInst R Sigma Df lambda support g default (n_r, v_r)
                    fs_r))).
          { apply mem_reduceDeps; split; [exact (Hsub _ HwS) |].
            apply mem_dep_decision; left; reflexivity. }
          destruct (Hdep _ HwS _ _ Hpin) as [w [Hx HxS]].
          apply Reduced.VSet.singleton_spec in Hx; subst w.
          assert (Hdel : Reduced.DependencyRel.In
              ((ReducedN.CDecision n (g v) f d f', ReducedV.WClass (g u1)),
               (ReducedN.CFeaturePackage (sName d) f' (g u1),
                inGran g (g u1) (evalReq R (sName d) (sRange d))))
              (reduceDeps
                 (MkInst R Sigma Df lambda support g default (n_r, v_r)
                    fs_r))).
          { apply mem_reduceDeps; split; [exact (Hsub _ HwS) |].
            apply mem_dep_decision; right; reflexivity. }
          destruct (Hdep _ HwS _ _ Hdel) as [w [Hy HyS]].
          apply mem_inGran in Hy; destruct Hy as [u2 [Hu2 [Hgu2 ->]]].
          assert (Egr : ReducedV.WClass w2' = ReducedV.WClass (g u1))
            by exact (Huniq _ _ _ Hslot2 HxS).
          injection Egr as Egr; subst w2'.
          assert (u2 = u) by (apply (A5 (sName d) f' (g u1)); assumption).
          subst u2.
          apply mem_features in Hfs'; destruct Hfs' as [_ ->].
          apply mem_featsAt; exists (g u1); exact HyS.
      - intros p q l Hp Hq Hlp Hlq.
        destruct p as [n v]; destruct q as [m u].
        apply mem_cargoResolution in Hp; destruct Hp as [w Hp].
        apply mem_cargoResolution in Hq; destruct Hq as [w' Hq].
        destruct (A1 _ _ _ Hp) as [HpR Egp]; subst w.
        destruct (A1 _ _ _ Hq) as [HqR Egq]; subst w'.
        assert (Hep : Reduced.DependencyRel.In
            ((ReducedN.CGranular n (g v), ReducedV.WOrig v),
             (ReducedN.CClass l,
              Reduced.VSet.singleton
                (ReducedV.WName (ReducedN.CGranular n (g v)))))
            (reduceDeps
               (MkInst R Sigma Df lambda support g default (n_r, v_r) fs_r))).
        { apply mem_reduceDeps; split; [exact (Hsub _ Hp) |].
          apply mem_dep_granular; right; exists l; split;
            [exact Hlp | reflexivity]. }
        assert (Heq : Reduced.DependencyRel.In
            ((ReducedN.CGranular m (g u), ReducedV.WOrig u),
             (ReducedN.CClass l,
              Reduced.VSet.singleton
                (ReducedV.WName (ReducedN.CGranular m (g u)))))
            (reduceDeps
               (MkInst R Sigma Df lambda support g default (n_r, v_r) fs_r))).
        { apply mem_reduceDeps; split; [exact (Hsub _ Hq) |].
          apply mem_dep_granular; right; exists l; split;
            [exact Hlq | reflexivity]. }
        destruct (Hdep _ Hp _ _ Hep) as [v' [Hv' Hv'S]].
        destruct (Hdep _ Hq _ _ Heq) as [u' [Hu' Hu'S]].
        apply Reduced.VSet.singleton_spec in Hv'; subst v'.
        apply Reduced.VSet.singleton_spec in Hu'; subst u'.
        assert (E := Huniq _ _ _ Hv'S Hu'S); injection E as E1 E2.
        subst m; rewrite <- E2 in Hq.
        assert (E' := Huniq _ _ _ Hp Hq); injection E' as E'.
        rewrite E'; reflexivity.
      - intros p fs Hfs; apply mem_features in Hfs; exact (proj1 Hfs).
      - intros p Hp; exists (featsAt S p); apply mem_features; split;
          [exact Hp | reflexivity].
      - intros p fs fs' Hfs Hfs'.
        apply mem_features in Hfs; destruct Hfs as [_ ->].
        apply mem_features in Hfs'; destruct Hfs' as [_ ->]; reflexivity.
      - intros fs Hfs; apply mem_features in Hfs;
          destruct Hfs as [_ ->]; intros f Hf.
        assert (Hed : Reduced.DependencyRel.In
            (rootPkg, (ReducedN.CFeaturePackage n_r f (g v_r),
                     Reduced.VSet.singleton (ReducedV.WOrig v_r)))
            (reduceDeps
               (MkInst R Sigma Df lambda support g default (n_r, v_r) fs_r))).
        { apply mem_reduceDeps; split; [exact (Hsub _ Hroot) |].
          apply mem_dep_root; right; exists f; split;
            [exact Hf | reflexivity]. }
        destruct (Hdep _ Hroot _ _ Hed) as [w [Hw HwS]].
        apply Reduced.VSet.singleton_spec in Hw; subst w.
        apply mem_featsAt; exists (g v_r); exact HwS.
      - intros [n v] fs f Hfs Hf.
        apply mem_features in Hfs; destruct Hfs as [_ ->].
        apply mem_featsAt in Hf; destruct Hf as [w Hf].
        exact (proj1 (A2 _ _ _ _ Hf)).
      - intros [n v] a u u' Hu Hu'.
        apply mem_parents in Hu;
          destruct Hu as [w [w1 [d [Hslot [Hown [Hs [Ha [Hact [_ Hcr]]]]]]]]].
        apply mem_parents in Hu';
          destruct Hu' as [w' [w1' [d' [Hslot' [Hown' [Hs' [Ha' [Hact'
            [_ Hcr']]]]]]]]].
        assert (d' = d)
          by exact (Hsite (n, v) d' d Hs' Hs (eq_trans Ha' (eq_sym Ha))).
        subst d'.
        destruct (A1 _ _ _ Hown) as [_ ->].
        destruct (A1 _ _ _ Hown') as [_ ->].
        assert (E := Huniq _ _ _ Hslot Hslot'); injection E as E; subst w1'.
        assert (E2 := Huniq _ _ _ Hcr Hcr'); injection E2 as E2; exact E2.
      - intros [n v] s u Hpi.
        apply mem_parents in Hpi; destruct Hpi as [w [_ [_ [_ [Hown _]]]]].
        apply mem_cargoResolution; exists w; exact Hown.
    Qed.

    Module SOfw2 :=
      SetOps Featured Reduced.Package FeaturedSet Reduced.PackageSet.
    Module SOfsp := SetOps F Reduced.Package FSet Reduced.PackageSet.
    Module SOparp :=
      SetOps ParentElt Reduced.Package ParentRel Reduced.PackageSet.

    Definition wFeats (g : V.t -> G.t) (FS : FeaturedSet.t) :
        Reduced.PackageSet.t :=
      SOfw2.unionMap (fun '((n, v), fs) =>
          SOfsp.map
            (fun f => (ReducedN.CFeaturePackage n f (g v), ReducedV.WOrig v))
              fs)
        FS.

    Lemma mem_wFeats : forall g FS p,
        Reduced.PackageSet.In p (wFeats g FS) <->
        exists n v fs f, FeaturedSet.In ((n, v), fs) FS /\ FSet.In f fs /\
          p = (ReducedN.CFeaturePackage n f (g v), ReducedV.WOrig v).
    Proof.
      intros g FS p; unfold wFeats; rewrite SOfw2.mem_unionMap; split.
      - intros [[[n v] fs] [Hin Hx]]; cbn beta iota in Hx.
        apply SOfsp.mem_map in Hx; destruct Hx as [f [Hf ->]].
        exists n, v, fs, f; repeat split; assumption.
      - intros [n [v [fs [f [Hin [Hf ->]]]]]].
        exists ((n, v), fs); split; [exact Hin | cbn beta iota].
        apply SOfsp.mem_map; exists f; split; [exact Hf | reflexivity].
    Qed.

    Definition wSlots (g : V.t -> G.t) (Df : FeatureDefinitionRel.t)
        (Sigma : SlotRel.t) (r : Package.t)
        (S : PackageSet.t) (FS : FeaturedSet.t) (pi : ParentRel.t) :
          Reduced.PackageSet.t :=
      SOparp.unionMap (fun '(((n, v), s), u) =>
          if parentsb Df Sigma r S FS (n, v) s
          then SOslp.map (fun '(_, d) =>
                   (ReducedN.CSlot n (g v) d, ReducedV.WClass (g u)))
                 (slotsAtSite Sigma r (n, v) s)
          else Reduced.PackageSet.empty)
        pi.

    Lemma mem_wSlots : forall g Df Sigma r S FS pi p,
        Reduced.PackageSet.In p (wSlots g Df Sigma r S FS pi) <->
        exists n v s u d, ParentRel.In (((n, v), s), u) pi /\
          parentsb Df Sigma r S FS (n, v) s = true /\
          SlotRel.In ((n, v), d) Sigma /\ sSite d = s /\
          slotActive r (n, v) d = true /\
          p = (ReducedN.CSlot n (g v) d, ReducedV.WClass (g u)).
    Proof.
      intros g Df Sigma r S FS pi p; unfold wSlots.
      rewrite SOparp.mem_unionMap; split.
      - intros [[[[n v] s] u] [Hin Hx]]; cbn beta iota in Hx.
        apply SOslp.in_if_empty in Hx as [Eb Hx].
        apply SOslp.mem_map in Hx; destruct Hx as [[q d] [Hq ->]].
        apply mem_slotsAtSite in Hq; destruct Hq as [Hs [-> [Ha Hact]]].
        exists n, v, s, u, d; repeat split; assumption.
      - intros [n [v [s [u [d [Hin [Eb [Hs [Ha [Hact ->]]]]]]]]]].
        exists (((n, v), s), u); split; [exact Hin | cbn beta iota].
        rewrite Eb; apply SOslp.mem_map; exists ((n, v), d); split;
          [apply mem_slotsAtSite; repeat split; assumption | reflexivity].
    Qed.

    Definition wDecisions (g : V.t -> G.t) (Df : FeatureDefinitionRel.t)
        (Sigma : SlotRel.t) (r : Package.t)
        (S : PackageSet.t) (FS : FeaturedSet.t) (pi : ParentRel.t) :
          Reduced.PackageSet.t :=
      SOparp.unionMap (fun '(((n, v), s), u) =>
          if parentsb Df Sigma r S FS (n, v) s
          then SOfp.unionMap (fun '((q, f), e) =>
                 match entryDelivers e with
                 | Some (a, f') =>
                     if andb (andb (PackageEqb.eqb q (n, v))
                                (NEqb.eqb a (siteAlias s)))
                          (FSet.mem f (fsAt FS (n, v)))
                     then SOslp.map (fun '(_, d) =>
                              (ReducedN.CDecision n (g v) f d f',
                               ReducedV.WClass (g u)))
                            (slotsAtSite Sigma r (n, v) s)
                     else Reduced.PackageSet.empty
                 | None => Reduced.PackageSet.empty
                 end)
               Df
          else Reduced.PackageSet.empty)
        pi.

    Lemma mem_wDecisions : forall g Df Sigma r S FS pi p,
        Reduced.PackageSet.In p (wDecisions g Df Sigma r S FS pi) <->
        exists n v s u f e f' d, ParentRel.In (((n, v), s), u) pi /\
          parentsb Df Sigma r S FS (n, v) s = true /\
          FeatureDefinitionRel.In (((n, v), f), e) Df /\
          entryDelivers e = Some (siteAlias s, f') /\
          FSet.In f (fsAt FS (n, v)) /\
          SlotRel.In ((n, v), d) Sigma /\ sSite d = s /\
          slotActive r (n, v) d = true /\
          p = (ReducedN.CDecision n (g v) f d f', ReducedV.WClass (g u)).
    Proof.
      intros g Df Sigma r S FS pi p; unfold wDecisions.
      rewrite SOparp.mem_unionMap; split.
      - intros [[[[n v] s] u] [Hin Hx]]; cbn beta iota in Hx.
        apply SOslp.in_if_empty in Hx as [Eb Hx].
        apply SOfp.mem_unionMap in Hx; destruct Hx as [[[q f] e] [Hf Hx]].
        cbn beta iota in Hx.
        destruct (entryDelivers e) as [[a f'] |] eqn:Ee;
          [| exfalso; exact (SOslp.empty_in _ Hx)].
        rewrite SOslp.in_if_empty, !andb_true_iff, PackageEqb.eqb_true_iff,
          NEqb.eqb_true_iff, FSet.mem_spec in Hx.
        destruct Hx as [[[-> ->] Em] Hx].
        apply SOslp.mem_map in Hx; destruct Hx as [[q d] [Hq ->]].
        apply mem_slotsAtSite in Hq; destruct Hq as [Hs [-> [Ha Hact]]].
        exists n, v, s, u, f, e, f', d; repeat split; assumption.
      - intros [n [v [s [u [f [e [f' [d
          [Hin [Eb [Hf [Ee [Em [Hs [Ha [Hact ->]]]]]]]]]]]]]]]].
        exists (((n, v), s), u); split; [exact Hin | cbn beta iota].
        rewrite Eb; apply SOfp.mem_unionMap.
        exists (((n, v), f), e); split; [exact Hf | cbn beta iota].
        rewrite Ee, PackageEqb.eqb_refl, NEqb.eqb_refl,
          (proj2 (FSet.mem_spec _ _) Em); cbn [andb].
        apply SOslp.mem_map; exists ((n, v), d); split;
          [apply mem_slotsAtSite; repeat split; assumption | reflexivity].
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t)
        (FS : FeaturedSet.t) (pi : ParentRel.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.add rootPkg
        (Reduced.PackageSet.union (granularReal (inst_gran I) S)
           (Reduced.PackageSet.union (wFeats (inst_gran I) FS)
              (Reduced.PackageSet.union
                 (wSlots (inst_gran I) (inst_fdefs I) (inst_slots I)
                    (inst_root I)
                    S FS pi)
                 (Reduced.PackageSet.union
                    (wDecisions (inst_gran I) (inst_fdefs I) (inst_slots I)
                       (inst_root I) S FS pi)
                    (classReal (inst_gran I) S (inst_links I)))))).

    Lemma mem_coreResolution :
      forall I S FS pi p,
        Reduced.PackageSet.In p
          (coreResolution I S FS pi) <->
        p = rootPkg \/ Reduced.PackageSet.In p (granularReal (inst_gran I) S) \/
        Reduced.PackageSet.In p (wFeats (inst_gran I) FS) \/
        Reduced.PackageSet.In p
          (wSlots (inst_gran I) (inst_fdefs I) (inst_slots I) (inst_root I)
             S FS pi) \/
        Reduced.PackageSet.In p
          (wDecisions (inst_gran I) (inst_fdefs I) (inst_slots I) (inst_root I)
             S FS pi) \/
        Reduced.PackageSet.In p (classReal (inst_gran I) S (inst_links I)).
    Proof.
      intros; unfold coreResolution.
      rewrite Reduced.PackageSet.add_spec, !Reduced.PackageSet.union_spec;
        reflexivity.
    Qed.

    Lemma core_shape :
      forall I S FS pi m v',
        Reduced.PackageSet.In (m, v')
          (coreResolution I S FS pi) <->
        match m with
        | ReducedN.CRoot => v' = ReducedV.WUnit
        | ReducedN.CGranular n w =>
            exists v, v' = ReducedV.WOrig v /\ PackageSet.In (n, v) S /\
              w = inst_gran I v
        | ReducedN.CFeaturePackage n f w =>
            exists v fs, v' = ReducedV.WOrig v /\
              FeaturedSet.In ((n, v), fs) FS /\
              FSet.In f fs /\ w = inst_gran I v
        | ReducedN.CSlot n w d =>
            exists v u, v' = ReducedV.WClass (inst_gran I u) /\
              w = inst_gran I v /\
              ParentRel.In (((n, v), sSite d), u) pi /\
              parentsb (inst_fdefs I) (inst_slots I) (inst_root I) S FS (n, v)
                (sSite d) = true /\
              SlotRel.In ((n, v), d) (inst_slots I) /\
              slotActive (inst_root I) (n, v) d = true
        | ReducedN.CDecision n w f d f' =>
            exists v u e, v' = ReducedV.WClass (inst_gran I u) /\
              w = inst_gran I v /\
              ParentRel.In (((n, v), sSite d), u) pi /\
              parentsb (inst_fdefs I) (inst_slots I) (inst_root I) S FS (n, v)
                (sSite d) = true /\
              SlotRel.In ((n, v), d) (inst_slots I) /\
              slotActive (inst_root I) (n, v) d = true /\
              FeatureDefinitionRel.In (((n, v), f), e) (inst_fdefs I) /\
              entryDelivers e = Some (sAlias d, f') /\
              FSet.In f (fsAt FS (n, v))
        | ReducedN.CClass l =>
            exists n v, v' =
              ReducedV.WName (ReducedN.CGranular n (inst_gran I v)) /\
              LinksRel.In ((n, v), l) (inst_links I) /\ PackageSet.In (n, v) S
        end.
    Proof.
      intros I S FS pi m v'.
      rewrite mem_coreResolution, mem_granularReal, mem_wFeats, mem_wSlots,
        mem_wDecisions, mem_classReal; unfold rootPkg; split.
      - intros [He | [He | [He | [He | [He | He]]]]]; mem_destruct; eauto 20.
      - destruct m as [| n w | n f w | n w d | n w f d f' | l];
          cbn beta iota.
        + intros ->; left; reflexivity.
        + intros [v [-> [HS ->]]]; right; left; exists n, v; auto.
        + intros [v [fs [-> [Hfs [Hf ->]]]]].
          right; right; left; exists n, v, fs, f; auto.
        + intros [v [u [-> [-> [Hpi [Eb [Hs Hact]]]]]]].
          right; right; right; left; exists n, v, (sSite d), u, d.
          repeat split; assumption.
        + intros [v [u [e [-> [-> [Hpi [Eb [Hs [Hact [Hf [Ee Hfs]]]]]]]]]]].
          right; right; right; right; left.
          exists n, v, (sSite d), u, f, e, f', d; repeat split; assumption.
        + intros [n [v [-> [Hl HS]]]]; right; right; right; right; right.
          exists n, v, l; auto.
    Qed.

    Lemma fsAt_mem
        {I S FS pi} :
        IsResolution I S FS pi ->
        forall p, PackageSet.In p S -> FeaturedSet.In (p, fsAt FS p) FS.
    Proof.
      intros Hres p Hp; destruct (res_fs_total Hres Hp) as [fs Hfs].
      rewrite (fsAt_in FS p fs (res_feature_unification Hres) Hfs); exact Hfs.
    Qed.

    Lemma parent_pick
        {I S FS pi} :
        IsResolution I S FS pi ->
        forall n v d, PackageSet.In (n, v) S ->
        SlotRel.In ((n, v), d) (inst_slots I) ->
        slotActive (inst_root I) (n, v) d = true ->
        (sOptional d = false \/
         Activated (inst_fdefs I) (fsAt FS (n, v)) (n, v) (sAlias d)) ->
        exists u, ParentRel.In (((n, v), sSite d), u) pi /\
          parentsb (inst_fdefs I) (inst_slots I) (inst_root I) S FS (n, v)
            (sSite d) = true /\
          VSet.In u (evalReq (inst_real I) (sName d) (sRange d)) /\
          PackageSet.In (sName d, u) S /\
          FSet.Subset (slotRequests d (inst_default I)) (fsAt FS (sName d, u)).
    Proof.
      intros Hres n v d HS Hd Hact Hopt.
      destruct (res_slot_closure Hres HS (fsAt_mem Hres _ HS) Hd Hact Hopt)
        as [u [Hpi [Hrg [Hname Hsub]]]].
      exists u; repeat split; try assumption.
      - apply parentsb_iff; split; [exact HS |].
        exists d; repeat split; assumption.
      - apply mem_evalReq; split; [exact (res_subset Hres Hname) | exact Hrg].
      - exact (Hsub _ (fsAt_mem Hres _ Hname)).
    Qed.

    Lemma parent_slot
        {I S FS pi} :
        SiteFunctional (inst_slots I) ->
        IsResolution I S FS pi ->
        forall n v s u, ParentRel.In (((n, v), s), u) pi ->
        parentsb (inst_fdefs I) (inst_slots I) (inst_root I) S FS (n, v) s
          = true ->
        exists d, SlotRel.In ((n, v), d) (inst_slots I) /\ sSite d = s /\
          slotActive (inst_root I) (n, v) d = true /\
          VSet.In u (evalReq (inst_real I) (sName d) (sRange d)) /\
          PackageSet.In (sName d, u) S /\
          FSet.Subset (slotRequests d (inst_default I)) (fsAt FS (sName d, u)).
    Proof.
      intros Hsite Hres n v s u Hpi Eb.
      apply parentsb_iff in Eb; destruct Eb as [HS [d [Hd [<- [Hact Hreq]]]]].
      destruct (parent_pick Hres n v d HS Hd Hact Hreq)
        as [u0 [Hpi0 [_ [Hu0 [Hname Hsub]]]]].
      rewrite (res_pi_functional Hres Hpi Hpi0).
      exists d; repeat split; assumption.
    Qed.

    Theorem cargo_completeness :
      forall I S FS pi,
        SiteFunctional (inst_slots I) ->
        IsResolution I S FS pi ->
        Reduced.IsResolution (reduce I)
          (coreResolution I S FS pi).
    Proof.
      unfold reduce.
      intros [R Sigma Df lambda support g default [n_r v_r] fs_r]
        S FS pi Hsite Hres.
      assert (HfsAt := fsAt_mem Hres).
      assert (Hpick := parent_pick Hres).
      assert (Hslot := parent_slot Hsite Hres).
      cbn [inst_real inst_support inst_fdefs inst_slots inst_links inst_gran
           inst_default inst_root inst_rootFeats] in Hsite, Hpick, Hslot.
      destruct Hres as [Hsub Hroot Hclass Hslotc [Hfsame Hfdep] Hlinks
        Hdom Htot Hfun Hrootf Hsupp Hpifun _].
      cbn [inst_real inst_support inst_fdefs inst_slots inst_links inst_gran
           inst_default inst_root inst_rootFeats] in *.
      constructor; cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros [m v'] Hx; apply core_shape in Hx; apply real_shape.
        destruct m as [| n w | n f w | n w d | n w f d f' | l];
          cbn beta iota in Hx |- *.
        + exact Hx.
        + destruct Hx as [v [-> [HS ->]]]; exists v.
          repeat split; exact (Hsub _ HS).
        + destruct Hx as [v [fs [-> [Hfs [Hf ->]]]]]; exists v.
          repeat split; exact (Hsupp _ _ _ Hfs Hf).
        + destruct Hx as [v [u [-> [-> [Hpi [Eb [Hd Hact]]]]]]].
          destruct (Hslot _ _ _ _ Hpi Eb) as [d' [Hd' [Ha' [_ [Hu _]]]]].
          rewrite (Hsite (n, v) d' d Hd' Hd Ha') in Hu.
          split; [exists v | exists u]; auto.
        + destruct Hx
            as [v [u [e [-> [-> [Hpi [Eb [Hd [Hact [Hf [Ee _]]]]]]]]]]].
          destruct (Hslot _ _ _ _ Hpi Eb) as [d' [Hd' [Ha' [_ [Hu _]]]]].
          rewrite (Hsite (n, v) d' d Hd' Hd Ha') in Hu.
          split; [exists v, e; repeat split; assumption | exists u; auto].
        + destruct Hx as [n [v [-> [Hl HS]]]]; exists n, v.
          repeat split; [exact Hl | exact (Hsub _ HS)].
      - apply mem_coreResolution; left; reflexivity.
      - intros p Hp m vs Hed.
        apply mem_reduceDeps in Hed; destruct Hed as [_ Hh].
        destruct p as [[| n w | n f w | n w1 d | n w1 f d f' | l]
                       [| v0 | w0 | n']];
          try (rewrite dep_inert in Hh by exact I;
               exfalso; exact (Reduced.DependeeSet.empty_spec Hh)).
        + apply mem_dep_root in Hh.
          destruct Hh as [He | [f [Hf He]]]; injection He as E1 E2;
            subst m vs; exists (ReducedV.WOrig v_r);
            (split; [apply Reduced.VSet.singleton_spec; reflexivity |]);
            apply core_shape.
          * exists v_r; repeat split; exact Hroot.
          * exists v_r, (fsAt FS (n_r, v_r)); repeat split;
              [exact (HfsAt _ Hroot) | exact (Hrootf _ (HfsAt _ Hroot) f Hf)].
        + apply mem_dep_granular in Hh.
          apply core_shape in Hp; cbn beta iota in Hp.
          destruct Hp as [v1 [Ev [HS ->]]]; injection Ev as Ev; subst v1.
          destruct Hh
            as [[d [Hd [Hact [Hopt He]]]] | [l [Hl He]]];
            injection He as E1 E2; subst m vs.
          * destruct (Hpick _ _ _ HS Hd Hact (or_introl Hopt))
              as [u [Hpi [Eb [Hu [Hname Hss]]]]].
            exists (ReducedV.WClass (g u)); split.
            { apply mem_gransOf; exists u; split;
                [exact Hu | reflexivity]. }
            apply core_shape; exists v0, u; repeat split; assumption.
          * exists (ReducedV.WName (ReducedN.CGranular n (g v0))); split;
              [apply Reduced.VSet.singleton_spec; reflexivity |].
            apply core_shape; exists n, v0; repeat split; assumption.
        + apply mem_dep_featurePackage in Hh.
          apply core_shape in Hp; cbn beta iota in Hp.
          destruct Hp as [v1 [fs [Ev [Hfs [Hf _]]]]].
          injection Ev as Ev; subst v1.
          assert (Efs : fsAt FS (n, v0) = fs)
            by exact (fsAt_in FS (n, v0) fs Hfun Hfs).
          assert (HS : PackageSet.In (n, v0) S) by exact (Hdom _ _ Hfs).
          destruct Hh as [He | [e0 [Hfd Hcase]]].
          * injection He as E1 E2; subst m vs.
            exists (ReducedV.WOrig v0); split;
              [apply Reduced.VSet.singleton_spec; reflexivity |].
            apply core_shape; exists v0; repeat split; exact HS.
          * destruct Hcase as [[f1 [Ee He]] | [Hcase | Hcase]].
            -- injection He as E1 E2; subst m vs e0.
               exists (ReducedV.WOrig v0); split;
                 [apply Reduced.VSet.singleton_spec; reflexivity |].
               apply core_shape; exists v0, fs; repeat split;
                 [exact Hfs | exact (Hfsame _ _ _ _ Hfs Hf Hfd)].
            -- destruct Hcase as [a [d [Ea [Hd [Ha [Hact He]]]]]]; subst a.
               injection He as E1 E2; subst m vs.
               assert (Hactd : Activated Df (fsAt FS (n, v0)) (n, v0)
                   (sAlias d)).
               { rewrite Efs; exists f; split; [exact Hf |].
                 destruct e0 as [f0 | a0 | a0 f' | a0 f'];
                   cbn [entryActivates] in Ea; try discriminate;
                   injection Ea as Ea; subst a0; eauto. }
               destruct (Hpick _ _ _ HS Hd Hact (or_intror Hactd))
                 as [u [Hpi [Eb [Hu [Hname Hss]]]]].
               exists (ReducedV.WClass (g u)); split.
               { apply mem_gransOf; exists u; split;
                   [exact Hu | reflexivity]. }
               apply core_shape; exists v0, u; repeat split; assumption.
            -- destruct Hcase as [a [f' [d [Ea [Hd [Ha [Hact He]]]]]]];
                 subst a.
               injection He as E1 E2; subst m vs.
               assert (Hactd : Activated Df (fsAt FS (n, v0)) (n, v0)
                   (sAlias d)).
               { rewrite Efs; exists f; split; [exact Hf |].
                 destruct e0 as [f0 | a0 | a0 f'' | a0 f''];
                   cbn [entryDelivers] in Ea; try discriminate;
                   injection Ea as Ea1 Ea2; subst a0 f''; eauto. }
               destruct (Hpick _ _ _ HS Hd Hact (or_intror Hactd))
                 as [u [Hpi [Eb [Hu [Hname Hss]]]]].
               exists (ReducedV.WClass (g u)); split.
               { apply mem_gransOf; exists u; split;
                   [exact Hu | reflexivity]. }
               apply core_shape; exists v0, u, e0; repeat split;
                 try assumption.
               rewrite Efs; exact Hf.
        + apply mem_dep_slot in Hh; rename Hh into Hcase.
          apply core_shape in Hp; cbn beta iota in Hp.
          destruct Hp as [v [u [Eu [Egr [Hpi [Eb [Hd Hact]]]]]]].
          injection Eu as ->.
          destruct (Hslot _ _ _ _ Hpi Eb)
            as [d' [Hd' [Ha' [Hact' [Hu' [Hname Hss]]]]]].
          assert (Ed : d' = d) by exact (Hsite (n, v) d' d Hd' Hd Ha').
          subst d'.
          destruct Hcase as [He | [f0 [Hf0 He]]]; injection He as E1 E2;
            subst m vs; exists (ReducedV.WOrig u);
            (split; [apply mem_inGran; exists u; auto |]); apply core_shape.
          * exists u; repeat split; assumption.
          * exists u, (fsAt FS (sName d, u)); repeat split; try assumption;
              [exact (HfsAt _ Hname) | exact (Hss _ Hf0)].
        + apply mem_dep_decision in Hh; rename Hh into Hcase.
          apply core_shape in Hp; cbn beta iota in Hp.
          destruct Hp as [v [u [e [Eu [Egr [Hpi [Eb [Hd [Hact
            [Hfd2 [Ee2 Hf]]]]]]]]]]].
          injection Eu as ->; subst w1.
          assert (HSnv : PackageSet.In (n, v) S)
            by (apply parentsb_iff in Eb; exact (proj1 Eb)).
          destruct (Hslot _ _ _ _ Hpi Eb)
            as [d' [Hd' [Ha' [Hact' [Hu' [Hname Hss]]]]]].
          assert (Ed : d' = d) by exact (Hsite (n, v) d' d Hd' Hd Ha').
          subst d'.
          destruct Hcase as [He | He]; injection He as E1 E2; subst m vs.
          * exists (ReducedV.WClass (g u)); split;
              [apply Reduced.VSet.singleton_spec; reflexivity |].
            apply core_shape; exists v, u; repeat split; assumption.
          * exists (ReducedV.WOrig u); split;
              [apply mem_inGran; exists u; auto |].
            apply core_shape; exists u, (fsAt FS (sName d, u));
              repeat split; try assumption; [exact (HfsAt _ Hname) |].
            assert (Hor :
                FeatureDefinitionRel.In
                  (((n, v), f), FeatureEntry.EDepFeat (sAlias d) f')
                  Df \/
                FeatureDefinitionRel.In
                  (((n, v), f), FeatureEntry.EWeakFeat (sAlias d) f')
                  Df).
            { destruct e as [f0 | a0 | a0 f'' | a0 f''];
                cbn [entryDelivers] in Ee2; try discriminate;
                injection Ee2 as Ee1 Ee3; subst a0 f'';
                [left | right]; exact Hfd2. }
            exact (Hfdep (n, v) (fsAt FS (n, v)) f (sAlias d) f'
                     (HfsAt _ HSnv) Hf Hor d u Hd eq_refl Hpi
                     (fsAt FS (sName d, u)) (HfsAt _ Hname)).
      - intros m w1 w2 Hw Hw'.
        apply core_shape in Hw; apply core_shape in Hw'.
        destruct m as [ | n w | n f w | n w d | n w f d f' | l ];
          cbn [inst_gran inst_fdefs inst_slots inst_root inst_links] in Hw, Hw'.
        + subst w1 w2; reflexivity.
        + destruct Hw as [v [-> [HS Eg]]];
            destruct Hw' as [v' [-> [HS' Eg']]].
          destruct (V.eq_dec v v') as [E | NE];
            [rewrite E; reflexivity |].
          exfalso; apply (Hclass n v v' HS HS' NE); congruence.
        + destruct Hw as [v [fs [-> [Hfs [Hf Eg]]]]];
            destruct Hw' as [v' [fs' [-> [Hfs' [Hf' Eg']]]]].
          destruct (V.eq_dec v v') as [E | NE];
            [rewrite E; reflexivity |].
          exfalso; apply (Hclass n v v' (Hdom _ _ Hfs) (Hdom _ _ Hfs') NE);
            congruence.
        + destruct Hw as [v [u [-> [Egr [Hpi [Eb _]]]]]];
            destruct Hw' as [v' [u' [-> [Egr' [Hpi' [Eb' _]]]]]].
          apply parentsb_iff in Eb; apply parentsb_iff in Eb'.
          destruct (V.eq_dec v v') as [<- | NE];
            [| exfalso; apply (Hclass n v v' (proj1 Eb) (proj1 Eb') NE);
               congruence].
          rewrite (Hpifun (n, v) (sSite d) u u' Hpi Hpi'); reflexivity.
        + destruct Hw as [v [u [e [-> [Egr [Hpi [Eb _]]]]]]];
            destruct Hw' as [v' [u' [e' [-> [Egr' [Hpi' [Eb' _]]]]]]].
          apply parentsb_iff in Eb; apply parentsb_iff in Eb'.
          destruct (V.eq_dec v v') as [<- | NE];
            [| exfalso; apply (Hclass n v v' (proj1 Eb) (proj1 Eb') NE);
               congruence].
          rewrite (Hpifun (n, v) (sSite d) u u' Hpi Hpi'); reflexivity.
        + destruct Hw as [n [v [-> [Hl HS]]]];
            destruct Hw' as [n' [v' [-> [Hl' HS']]]].
          assert (E := Hlinks (n, v) (n', v') l HS HS' Hl Hl').
          injection E as <- <-; reflexivity.
    Qed.

    Module Locality.
      Theorem versions_reduceRealRoot :
        forall I v,
          Reduced.PackageSet.In (ReducedN.CRoot, v)
            (reduceReal I) <->
          Reduced.VSet.In v
            (versions I ReducedN.CRoot).
      Proof.
        intros; rewrite real_shape; cbn [versions].
        rewrite Reduced.VSet.singleton_spec; reflexivity.
      Qed.

      Theorem versions_reduceRealGranular :
        forall I n w v,
          Reduced.PackageSet.In (ReducedN.CGranular n w, v)
            (reduceReal I) <->
          Reduced.VSet.In v
            (versions I
               (ReducedN.CGranular n w)).
      Proof.
        intros I n w u; rewrite real_shape; cbn [versions].
        rewrite SOpv2.mem_filterMap; split.
        - intros [v [-> [HR ->]]]; exists (n, v); split; [exact HR |].
          cbn beta iota; rewrite NEqb.eqb_refl, GEqb.eqb_refl; reflexivity.
        - intros [[n' v] [HR He]]; cbn beta iota in He.
          rewrite if_some_iff, andb_true_iff, NEqb.eqb_true_iff,
            GEqb.eqb_true_iff
            in He.
          destruct He as [[-> <-] <-]; exists v; auto.
      Qed.

      Theorem versions_reduceRealFeaturePackage :
        forall I n f w v,
          Reduced.PackageSet.In (ReducedN.CFeaturePackage n f w, v)
            (reduceReal I) <->
          Reduced.VSet.In v
            (versions I
               (ReducedN.CFeaturePackage n f w)).
      Proof.
        intros I n f w u; rewrite real_shape; cbn [versions].
        rewrite SOspv.mem_filterMap; split.
        - intros [v [-> [Hs ->]]]; exists ((n, v), f); split; [exact Hs |].
          cbn beta iota; rewrite NEqb.eqb_refl, FEqb.eqb_refl, GEqb.eqb_refl;
            reflexivity.
        - intros [[[n' v] f'] [Hs He]]; cbn beta iota in He.
          rewrite if_some_iff, !andb_true_iff, NEqb.eqb_true_iff,
            FEqb.eqb_true_iff, GEqb.eqb_true_iff in He.
          destruct He as [[[-> ->] <-] <-]; exists v; auto.
      Qed.

      Theorem versions_reduceRealSlot :
        forall I n w d v,
          SlotOwned (inst_gran I) (inst_slots I) (inst_root I) n w d ->
          Reduced.PackageSet.In (ReducedN.CSlot n w d, v)
            (reduceReal I) <->
          Reduced.VSet.In v
            (versions I
               (ReducedN.CSlot n w d)).
      Proof.
        intros I n w d v Ho; rewrite real_shape; cbn [versions].
        rewrite mem_gransOf; tauto.
      Qed.

      Theorem versions_reduceRealDecision :
        forall I n w f d f' v,
          DecisionOwned (inst_gran I) (inst_fdefs I) (inst_slots I)
            (inst_root I) n w f d f' ->
          Reduced.PackageSet.In (ReducedN.CDecision n w f d f', v)
            (reduceReal I) <->
          Reduced.VSet.In v
            (versions I
               (ReducedN.CDecision n w f d f')).
      Proof.
        intros I n w f d f' v Ho; rewrite real_shape; cbn [versions].
        rewrite mem_gransOf; tauto.
      Qed.

      Theorem versions_reduceRealClass :
        forall I l v,
          Reduced.PackageSet.In (ReducedN.CClass l, v)
            (reduceReal I) <->
          Reduced.VSet.In v
            (versions I
               (ReducedN.CClass l)).
      Proof. intros; rewrite real_shape, mem_versions_class; reflexivity. Qed.

      Theorem dependees_reduceDeps :
        forall I p,
          Reduced.PackageSet.In p (reduceReal I) ->
          dependees I p =
          Reduced.dependees
            (reduceDeps I) p.
      Proof.
        intros I p Hp; apply Reduced.DependeeSet.ext; intro h.
        rewrite Reduced.mem_dependees, mem_reduceDeps; tauto.
      Qed.

      Theorem dependees_reduceDepsInert :
        forall I p,
          Inert p ->
          dependees I p =
          Reduced.dependees
            (reduceDeps I) p.
      Proof.
        intros I p Hi; apply Reduced.DependeeSet.ext; intro h.
        rewrite Reduced.mem_dependees, mem_reduceDeps, dep_inert by exact Hi.
        split; [intro Hh; destruct (Reduced.DependeeSet.empty_spec Hh) |].
        intros [_ Hh]; exact Hh.
      Qed.

      Module NSet := Source.NSet.
      Module FeatureDefinitionRelPreimage :=
        Preimage FeatureDefinitionElt FeatureDefinitionRel.
      Module SlotRelFibred :=
        FibredRel Package DependencyRecord SlotElt SlotRel.
      Module LinksRelFibred := FibredRel Package N LinksElt LinksRel.
      Module SupportRelFibred := FibredRel Package F PackageF SupportRel.
      Module SOsn := SetOps SlotElt N SlotRel NSet.

      Definition supportAt (support : SupportRel.t) (n : N.t) (f : F.t)
        : SupportRel.t :=
        SupportRel.filter (fun '((m, _), f') =>
            andb (NEqb.eqb m n) (FEqb.eqb f' f))
          support.

      Definition fdefFibre (Df : FeatureDefinitionRel.t) (p : Package.t) :
          FeatureDefinitionRel.t :=
        FeatureDefinitionRelPreimage.preimage (fun '((p', _), _) => p')
          (fun q => PackageEqb.eqb q p) Df.

      Definition reads (Sigma : SlotRel.t) (p : Package.t) : NSet.t :=
        NSet.add (fst p)
          (SOsn.map (fun '(_, d) => sName d) (SlotRelFibred.tailFibre Sigma p)).

      Definition claimants (R : PackageSet.t) (lambda : LinksRel.t) (l : N.t)
        : PackageSet.t :=
        PackageSet.filter (fun q => LinksRel.mem (q, l) lambda) R.

      Lemma evalReq_namePreimage : forall R ns m rg,
          NSet.In m ns ->
          evalReq (Source.namePreimage R ns) m rg = evalReq R m rg.
      Proof.
        intros R ns m rg Hm; apply VSet.ext; intro u.
        rewrite !mem_evalReq, Source.mem_namePreimage; cbn [fst]; tauto.
      Qed.

      Lemma mem_supportAt : forall support n f m v f',
          SupportRel.In ((m, v), f') (supportAt support n f) <->
          SupportRel.In ((m, v), f') support /\ m = n /\ f' = f.
      Proof.
        intros; unfold supportAt; rewrite SupportRel.filter_spec';
          cbn beta iota.
        rewrite andb_true_iff, NEqb.eqb_true_iff, FEqb.eqb_true_iff;
          reflexivity.
      Qed.

      Lemma mem_fdefFibre : forall Df p q f e,
          FeatureDefinitionRel.In ((q, f), e) (fdefFibre Df p) <->
          FeatureDefinitionRel.In ((q, f), e) Df /\ q = p.
      Proof.
        intros; unfold fdefFibre;
          rewrite FeatureDefinitionRelPreimage.mem_preimage; cbn [fst].
        rewrite PackageEqb.eqb_true_iff; reflexivity.
      Qed.

      Lemma mem_claimants : forall R lambda l q,
          PackageSet.In q (claimants R lambda l) <->
          PackageSet.In q R /\ LinksRel.In (q, l) lambda.
      Proof.
        intros; unfold claimants;
          rewrite PackageSet.filter_spec', LinksRel.mem_spec;
          reflexivity.
      Qed.

      Lemma reads_name : forall Sigma p d,
          SlotRel.In (p, d) Sigma -> NSet.In (sName d) (reads Sigma p).
      Proof.
        intros Sigma p d Hs; unfold reads; apply NSet.add_spec; right.
        apply SOsn.mem_map; exists (p, d); split; [| reflexivity].
        apply SlotRelFibred.mem_tailFibre; split; [exact Hs | reflexivity].
      Qed.

      Lemma in_slotFibre : forall Sigma p d,
          SlotRel.In (p, d) Sigma <->
          SlotRel.In (p, d) (SlotRelFibred.tailFibre Sigma p).
      Proof.
        intros; rewrite SlotRelFibred.mem_tailFibre; split;
          [intro H; split; [exact H | reflexivity] | intros [H _]; exact H].
      Qed.

      Lemma in_linkFibre : forall lambda p l,
          LinksRel.In (p, l) lambda <->
          LinksRel.In (p, l) (LinksRelFibred.tailFibre lambda p).
      Proof.
        intros; rewrite LinksRelFibred.mem_tailFibre; split;
          [intro H; split; [exact H | reflexivity] | intros [H _]; exact H].
      Qed.

      Lemma in_fdefFibre : forall Df p f e,
          FeatureDefinitionRel.In ((p, f), e) Df <->
          FeatureDefinitionRel.In ((p, f), e) (fdefFibre Df p).
      Proof.
        intros; rewrite mem_fdefFibre; split;
          [intro H; split; [exact H | reflexivity] | intros [H _]; exact H].
      Qed.

      Theorem versions_lookupRoot :
        forall I,
          versions I ReducedN.CRoot =
          versions
            (MkInst PackageSet.empty SlotRel.empty FeatureDefinitionRel.empty
              LinksRel.empty
               SupportRel.empty (inst_gran I) (inst_default I) (inst_root I)
               (inst_rootFeats I))
            ReducedN.CRoot.
      Proof. reflexivity. Qed.

      Theorem versions_lookupGranular :
        forall I n w,
          versions I (ReducedN.CGranular n w) =
          versions
            (MkInst (Source.namePreimage (inst_real I) (NSet.singleton n))
               SlotRel.empty FeatureDefinitionRel.empty LinksRel.empty
                 SupportRel.empty
               (inst_gran I) (inst_default I) (inst_root I) (inst_rootFeats I))
            (ReducedN.CGranular n w).
      Proof.
        intros; cbn [versions inst_real inst_gran];
          apply Reduced.VSet.ext; intro u; symmetry.
        apply SOpv2.filterMap_restrict;
          [apply Source.PackageSetKeyPreimage.ofKeys_subset |].
        intros [n' v] HR He; cbn beta iota in He.
        rewrite if_some_iff, andb_true_iff, NEqb.eqb_true_iff in He.
        destruct He as [[-> _] _]; apply Source.mem_namePreimage; split;
          [exact HR | apply NSet.singleton_spec; reflexivity].
      Qed.

      Theorem versions_lookupFeaturePackage :
        forall I n f w,
          versions I (ReducedN.CFeaturePackage n f w) =
          versions
            (MkInst (Source.namePreimage (inst_real I) (NSet.singleton n))
               SlotRel.empty FeatureDefinitionRel.empty LinksRel.empty
               (supportAt (inst_support I) n f)
               (inst_gran I) (inst_default I) (inst_root I) (inst_rootFeats I))
            (ReducedN.CFeaturePackage n f w).
      Proof.
        intros; cbn [versions inst_support inst_gran];
          apply Reduced.VSet.ext; intro u; symmetry.
        apply SOspv.filterMap_restrict.
        - intros [[m v] f'] Hs; apply mem_supportAt in Hs; exact (proj1 Hs).
        - intros [[n' v] f'] Hs He; cbn beta iota in He.
          rewrite if_some_iff, !andb_true_iff, NEqb.eqb_true_iff,
            FEqb.eqb_true_iff in He.
          destruct He as [[[-> ->] _] _]; apply mem_supportAt; auto.
      Qed.

      Theorem versions_lookupSlot :
        forall I n w d,
          versions I (ReducedN.CSlot n w d) =
          versions
            (MkInst (Source.namePreimage (inst_real I)
              (NSet.singleton (sName d)))
               SlotRel.empty FeatureDefinitionRel.empty LinksRel.empty
                 SupportRel.empty
               (inst_gran I) (inst_default I) (inst_root I) (inst_rootFeats I))
            (ReducedN.CSlot n w d).
      Proof.
        intros I n w d; cbn [versions inst_real inst_gran].
        rewrite evalReq_namePreimage;
          [reflexivity | apply NSet.singleton_spec; reflexivity].
      Qed.

      Theorem versions_lookupDecision :
        forall I n w f d f',
          versions I (ReducedN.CDecision n w f d f') =
          versions
            (MkInst (Source.namePreimage (inst_real I)
              (NSet.singleton (sName d)))
               SlotRel.empty FeatureDefinitionRel.empty LinksRel.empty
                 SupportRel.empty
               (inst_gran I) (inst_default I) (inst_root I) (inst_rootFeats I))
            (ReducedN.CDecision n w f d f').
      Proof.
        intros I n w f d f'; cbn [versions inst_real inst_gran].
        rewrite evalReq_namePreimage;
          [reflexivity | apply NSet.singleton_spec; reflexivity].
      Qed.

      Lemma granularReal_claimants : forall g R lambda l,
          granularReal g (claimants R lambda l) =
          ConflictClass.Reduction.Locality.inClass (granularReal g R)
            (linkRel g lambda)
            (ReducedN.CClass l).
      Proof.
        intros; apply Reduced.PackageSet.ext; intro p.
        rewrite ConflictClass.Reduction.Locality.mem_inClass, !mem_granularReal.
        split.
        - intros [n [v [Hc ->]]]; apply mem_claimants in Hc.
          destruct Hc as [HR Hl]; split.
          + exists n, v; split; [exact HR | reflexivity].
          + apply mem_linkRel; exists n, v, l; repeat split; exact Hl.
        - intros [[n [v [HR ->]]] Hc].
          apply mem_linkRel in Hc; destruct Hc as [n' [v' [l' [Hl [E Ek]]]]].
          injection E as E1 _ E3; subst n' v'; injection Ek as <-.
          exists n, v; split; [apply mem_claimants; split; assumption
                              | reflexivity].
      Qed.

      Lemma linkRel_headFibre : forall g lambda l,
          linkRel g (LinksRelFibred.headFibre lambda l) =
          ConflictClass.Reduction.Locality.classRelAt (linkRel g lambda)
            (ReducedN.CClass l).
      Proof.
        intros; apply ConflictClass.ConflictClassRel.ext; intros [q k].
        rewrite ConflictClass.Reduction.Locality.mem_classRelAt, !mem_linkRel.
        split.
        - intros [n [v [l' [Hl [-> ->]]]]].
          apply LinksRelFibred.mem_headFibre in Hl; destruct Hl as [Hl ->].
          split; [exists n, v, l; repeat split; exact Hl | reflexivity].
        - intros [[n [v [l' [Hl [-> ->]]]]] Ek]; injection Ek as ->.
          exists n, v, l; repeat split.
          apply LinksRelFibred.mem_headFibre; split; [exact Hl | reflexivity].
      Qed.

      Theorem versions_lookupClass :
        forall I l,
          versions I (ReducedN.CClass l) =
          versions
            (MkInst (claimants (inst_real I) (inst_links I) l) SlotRel.empty
               FeatureDefinitionRel.empty
                 (LinksRelFibred.headFibre (inst_links I) l)
               SupportRel.empty
               (inst_gran I) (inst_default I) (inst_root I) (inst_rootFeats I))
            (ReducedN.CClass l).
      Proof.
        intros; apply Reduced.VSet.ext; intro w.
        rewrite !versions_class_reduceReal;
          cbn [inst_real inst_links inst_gran].
        rewrite granularReal_claimants, linkRel_headFibre.
        rewrite (ConflictClass.Reduction.Locality.versions_lookupClass
                   (ConflictClass.MkInst
                      (granularReal (inst_gran I) (inst_real I))
                      Reduced.DependencyRel.empty
                      (linkRel (inst_gran I) (inst_links I)) rootPkg)).
        cbn [ConflictClass.Reduction.Locality.classSubInst
             ConflictClass.inst_real ConflictClass.inst_cls
             ConflictClass.inst_root].
        reflexivity.
      Qed.

      Lemma versions_class_mono : forall I' I l,
          PackageSet.Subset (inst_real I') (inst_real I) ->
          LinksRel.Subset (inst_links I') (inst_links I) ->
          (forall v, inst_gran I' v = inst_gran I v) ->
          Reduced.VSet.Subset (versions I' (ReducedN.CClass l))
            (versions I (ReducedN.CClass l)).
      Proof.
        intros I' I l HR HL Hg w; rewrite !mem_versions_class.
        intros [n [v [-> [Hl Hv]]]]; exists n, v.
        rewrite Hg; split; [reflexivity |].
        split; [exact (HL _ Hl) | exact (HR _ Hv)].
      Qed.

      Lemma dep_granular_mono :
        forall Vq Vq' g R R' support support' Df Df' Sigma Sigma' lambda
               lambda' default r fs_r fs_r' n w v,
          (forall d, SlotRel.In ((n, v), d) Sigma ->
             SlotRel.In ((n, v), d) Sigma') ->
          (forall d, SlotRel.In ((n, v), d) Sigma ->
             evalReqBy Vq (sName d) (sRange d) =
             evalReqBy Vq' (sName d) (sRange d)) ->
          (forall l, LinksRel.In ((n, v), l) lambda ->
             LinksRel.In ((n, v), l) lambda') ->
          forall h,
            Reduced.DependeeSet.In h
              (dependeesBy Vq
                 (MkInst R Sigma Df lambda support g default r fs_r)
                 (ReducedN.CGranular n w, ReducedV.WOrig v)) ->
            Reduced.DependeeSet.In h
              (dependeesBy Vq'
                 (MkInst R' Sigma' Df' lambda' support' g default r fs_r')
                 (ReducedN.CGranular n w, ReducedV.WOrig v)).
      Proof.
        intros * HS Hev HL h Hh.
        apply mem_depBy_granular in Hh; apply mem_depBy_granular.
        cbn [inst_slots inst_links inst_gran inst_root] in Hh |- *.
        destruct Hh as [[d [Hd [Ha [Ho ->]]]] | [l [Hl ->]]].
        - left; exists d; rewrite <- (Hev d Hd).
          split; [exact (HS d Hd) | split; [exact Ha | split; [exact Ho | reflexivity]]].
        - right; exists l; split; [exact (HL l Hl) | reflexivity].
      Qed.

      Lemma dep_featurePackage_mono :
        forall Vq Vq' g R R' support support' Df Df' Sigma Sigma' lambda
               lambda' default r fs_r fs_r' n f w v,
          (forall d, SlotRel.In ((n, v), d) Sigma ->
             SlotRel.In ((n, v), d) Sigma') ->
          (forall d, SlotRel.In ((n, v), d) Sigma ->
             evalReqBy Vq (sName d) (sRange d) =
             evalReqBy Vq' (sName d) (sRange d)) ->
          (forall e, FeatureDefinitionRel.In (((n, v), f), e) Df ->
             FeatureDefinitionRel.In (((n, v), f), e) Df') ->
          forall h,
            Reduced.DependeeSet.In h
              (dependeesBy Vq
                 (MkInst R Sigma Df lambda support g default r fs_r)
                 (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v)) ->
            Reduced.DependeeSet.In h
              (dependeesBy Vq'
                 (MkInst R' Sigma' Df' lambda' support' g default r fs_r')
                 (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v)).
      Proof.
        intros * HS Hev HF h Hh.
        apply mem_depBy_featurePackage in Hh; apply mem_depBy_featurePackage.
        cbn [inst_support inst_fdefs inst_slots inst_gran inst_root] in Hh |- *.
        destruct Hh as [Hh | [e0 [Hfd Hc]]]; [left; exact Hh | right].
        exists e0; split; [exact (HF e0 Hfd) |].
        destruct Hc as [[f0 [He ->]] | [[a [d [Ha [Hd [Hal [Hact ->]]]]]]
                                      | [a
                                          [f' [d [Ha [Hd [Hal [Hact ->]]]]]]]]].
        - left; exists f0; split; [exact He | reflexivity].
        - right; left; exists a, d; rewrite <- (Hev d Hd).
          split; [exact Ha | split; [exact (HS d Hd) |
            split; [exact Hal | split; [exact Hact | reflexivity]]]].
        - right; right; exists a, f', d; rewrite <- (Hev d Hd).
          split; [exact Ha | split; [exact (HS d Hd) |
            split; [exact Hal | split; [exact Hact | reflexivity]]]].
      Qed.

      Lemma dep_granular_agree :
        forall Vq Vq' g R R' support support' Df Df' Sigma Sigma' lambda
               lambda' default r fs_r fs_r' n w v,
          (forall d, SlotRel.In ((n, v), d) Sigma <->
             SlotRel.In ((n, v), d) Sigma') ->
          (forall d, SlotRel.In ((n, v), d) Sigma ->
             evalReqBy Vq (sName d) (sRange d) =
             evalReqBy Vq' (sName d) (sRange d)) ->
          (forall l, LinksRel.In ((n, v), l) lambda <->
             LinksRel.In ((n, v), l) lambda') ->
          dependeesBy Vq (MkInst R Sigma Df lambda support g default r fs_r)
            (ReducedN.CGranular n w, ReducedV.WOrig v) =
          dependeesBy Vq'
            (MkInst R' Sigma' Df' lambda' support' g default r fs_r')
            (ReducedN.CGranular n w, ReducedV.WOrig v).
      Proof.
        intros * HS Hev HL; apply Reduced.DependeeSet.ext; intro h; split.
        - apply dep_granular_mono;
            [intros d Hd; apply HS; exact Hd | exact Hev
             | intros l Hl; apply HL; exact Hl].
        - apply dep_granular_mono;
            [intros d Hd; apply HS; exact Hd
             | intros d Hd; symmetry; apply Hev; apply HS; exact Hd
             | intros l Hl; apply HL; exact Hl].
      Qed.

      Lemma dep_featurePackage_agree :
        forall Vq Vq' g R R' support support' Df Df' Sigma Sigma' lambda
               lambda' default r fs_r fs_r' n f w v,
          (forall d, SlotRel.In ((n, v), d) Sigma <->
             SlotRel.In ((n, v), d) Sigma') ->
          (forall d, SlotRel.In ((n, v), d) Sigma ->
             evalReqBy Vq (sName d) (sRange d) =
             evalReqBy Vq' (sName d) (sRange d)) ->
          (forall e, FeatureDefinitionRel.In (((n, v), f), e) Df <->
             FeatureDefinitionRel.In (((n, v), f), e) Df') ->
          dependeesBy Vq (MkInst R Sigma Df lambda support g default r fs_r)
            (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v) =
          dependeesBy Vq'
            (MkInst R' Sigma' Df' lambda' support' g default r fs_r')
            (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v).
      Proof.
        intros * HS Hev HF; apply Reduced.DependeeSet.ext; intro h; split.
        - apply dep_featurePackage_mono;
            [intros d Hd; apply HS; exact Hd | exact Hev
             | intros e He; apply HF; exact He].
        - apply dep_featurePackage_mono;
            [intros d Hd; apply HS; exact Hd
             | intros d Hd; symmetry; apply Hev; apply HS; exact Hd
             | intros e He; apply HF; exact He].
      Qed.

      Lemma evalReqBy_reads : forall R Sigma p d Vq,
          (forall m, NSet.In m (reads Sigma p) -> Vq m = Source.versions R m) ->
          SlotRel.In (p, d) Sigma ->
          evalReq R (sName d) (sRange d) = evalReqBy Vq (sName d) (sRange d).
      Proof.
        intros R Sigma p d Vq HVq Hs; unfold evalReq, evalReqBy.
        rewrite (HVq (sName d)); [reflexivity | apply reads_name; exact Hs].
      Qed.

      Theorem dependees_lookupRoot :
        forall I Vq,
          dependees I rootPkg =
          dependeesBy Vq
            (MkInst PackageSet.empty SlotRel.empty FeatureDefinitionRel.empty
              LinksRel.empty
               SupportRel.empty (inst_gran I) (inst_default I) (inst_root I)
               (inst_rootFeats I))
            rootPkg.
      Proof. reflexivity. Qed.

      Theorem dependees_lookupGranular :
        forall I n w v Vq,
          (forall m, NSet.In m (reads (inst_slots I) (n, v)) ->
             Vq m = Source.versions (inst_real I) m) ->
          dependees I (ReducedN.CGranular n w, ReducedV.WOrig v) =
          dependeesBy Vq
            (MkInst PackageSet.empty
              (SlotRelFibred.tailFibre (inst_slots I) (n, v))
               FeatureDefinitionRel.empty
                 (LinksRelFibred.tailFibre (inst_links I) (n, v))
               SupportRel.empty
               (inst_gran I) (inst_default I) (inst_root I) (inst_rootFeats I))
            (ReducedN.CGranular n w, ReducedV.WOrig v).
      Proof.
        intros [R Sigma Df lambda support g default r fs_r] n w v Vq HVq.
        cbn [inst_real inst_slots inst_links inst_gran inst_default inst_root
             inst_rootFeats] in HVq |- *.
        unfold dependees; cbn [inst_real].
        apply dep_granular_agree;
          [intro d; apply in_slotFibre
           | intros d Hd; exact (evalReqBy_reads R Sigma (n, v) d Vq HVq Hd)
           | intro l; apply in_linkFibre].
      Qed.

      Theorem dependees_lookupFeaturePackage :
        forall I n f w v Vq,
          (forall m, NSet.In m (reads (inst_slots I) (n, v)) ->
             Vq m = Source.versions (inst_real I) m) ->
          dependees I (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v) =
          dependeesBy Vq
            (MkInst PackageSet.empty
               (SlotRelFibred.tailFibre (inst_slots I) (n, v))
               (fdefFibre (inst_fdefs I) (n, v)) LinksRel.empty
               (SupportRelFibred.tailFibre (inst_support I) (n, v))
               (inst_gran I) (inst_default I) (inst_root I) (inst_rootFeats I))
            (ReducedN.CFeaturePackage n f w, ReducedV.WOrig v).
      Proof.
        intros [R Sigma Df lambda support g default r fs_r] n f w v Vq HVq.
        cbn [inst_real inst_support inst_fdefs inst_slots inst_gran inst_default
             inst_root inst_rootFeats] in HVq |- *.
        unfold dependees; cbn [inst_real].
        apply dep_featurePackage_agree;
          [intro d; apply in_slotFibre
           | intros d Hd; exact (evalReqBy_reads R Sigma (n, v) d Vq HVq Hd)
           | intro e; apply in_fdefFibre].
      Qed.

      Theorem dependees_lookupSlot :
        forall I n w d w' Vq,
          Vq (sName d) = Source.versions (inst_real I) (sName d) ->
          dependees I (ReducedN.CSlot n w d, ReducedV.WClass w') =
          dependeesBy Vq
            (MkInst PackageSet.empty SlotRel.empty FeatureDefinitionRel.empty
              LinksRel.empty
               SupportRel.empty (inst_gran I) (inst_default I) (inst_root I)
               (inst_rootFeats I))
            (ReducedN.CSlot n w d, ReducedV.WClass w').
      Proof.
        intros I n w d w' Vq HVq.
        unfold dependees; cbn [dependeesBy inst_gran inst_default].
        unfold evalReqBy; rewrite HVq; reflexivity.
      Qed.

      Theorem dependees_lookupDecision :
        forall I n w f d f' w' Vq,
          Vq (sName d) = Source.versions (inst_real I) (sName d) ->
          dependees I (ReducedN.CDecision n w f d f', ReducedV.WClass w') =
          dependeesBy Vq
            (MkInst PackageSet.empty SlotRel.empty FeatureDefinitionRel.empty
              LinksRel.empty
               SupportRel.empty (inst_gran I) (inst_default I) (inst_root I)
               (inst_rootFeats I))
            (ReducedN.CDecision n w f d f', ReducedV.WClass w').
      Proof.
        intros I n w f d f' w' Vq HVq.
        unfold dependees; cbn [dependeesBy inst_gran].
        unfold evalReqBy; rewrite HVq; reflexivity.
      Qed.

    End Locality.

    Lemma cargoResolution_coreResolution :
      forall I S FS pi,
        cargoResolution (coreResolution I S FS pi) = S.
    Proof.
      intros I S FS pi; apply PackageSet.ext; intros [n v].
      rewrite mem_cargoResolution; split.
      - intros [w Hin]; apply core_shape in Hin; cbn beta iota in Hin.
        destruct Hin as [v' [Ev [HS _]]]; injection Ev as <-; exact HS.
      - intro HS; exists (inst_gran I v); apply core_shape; exists v.
        repeat split; exact HS.
    Qed.

    Lemma featsAt_coreResolution
        {I S FS pi} :
        IsResolution I S FS pi ->
        forall p, PackageSet.In p S ->
        featsAt (coreResolution I S FS pi) p = fsAt FS p.
    Proof.
      intros Hres [n v] Hp.
      apply FSet.ext; intro f; rewrite mem_featsAt; split.
      - intros [w Hin]; apply core_shape in Hin; cbn beta iota in Hin.
        destruct Hin as [v' [fs [Ev [Hfs [Hf _]]]]]; injection Ev as <-.
        rewrite (fsAt_in FS (n, v) fs (res_feature_unification Hres) Hfs);
          exact Hf.
      - intro Hf; exists (inst_gran I v); apply core_shape;
          exists v, (fsAt FS (n, v)).
        repeat split; [exact (fsAt_mem Hres _ Hp) | exact Hf].
    Qed.

    Lemma features_coreResolution :
      forall I S FS pi,
        IsResolution I S FS pi ->
        features (coreResolution I S FS pi) = FS.
    Proof.
      intros I S FS pi Hres.
      apply FeaturedSet.ext; intros [p fs].
      rewrite mem_features, cargoResolution_coreResolution; split.
      - intros [Hp ->]; rewrite (featsAt_coreResolution Hres _ Hp).
        exact (fsAt_mem Hres _ Hp).
      - intro Hfs; assert (Hp := res_fs_dom Hres Hfs).
        split; [exact Hp |].
        rewrite (featsAt_coreResolution Hres _ Hp); symmetry.
        exact (fsAt_in FS p fs (res_feature_unification Hres) Hfs).
    Qed.

    Lemma parents_coreResolution_iff :
      forall I S FS pi,
        SiteFunctional (inst_slots I) ->
        IsResolution I S FS pi ->
        forall p s u,
          ParentRel.In ((p, s), u) (parents I (coreResolution I S FS pi))
          <-> ParentRel.In ((p, s), u) pi /\
              exists fs d, FeaturedSet.In (p, fs) FS /\
                SlotRel.In (p, d) (inst_slots I) /\
                sSite d = s /\ slotActive (inst_root I) p d = true /\
                (sOptional d = false \/
                 Activated (inst_fdefs I) fs p (sAlias d)).
    Proof.
      intros I S FS pi Hsite Hres [n v] s u.
      assert (Hslot := parent_slot Hsite Hres).
      rewrite mem_parents; split.
      - intros [w [w' [d [Hsl [Hown [Hd [<- [Hact [Hreq Hcr]]]]]]]]].
        apply core_shape in Hsl; cbn beta iota in Hsl.
        destruct Hsl as [v0 [u' [Eu [Egr [Hpi [Eb _]]]]]]; injection Eu as Eu.
        apply core_shape in Hown; cbn beta iota in Hown.
        destruct Hown as [v1 [Ev [HSv Egv]]]; injection Ev as <-.
        split.
        2:{ exists (fsAt FS (n, v)), d.
            split; [exact (fsAt_mem Hres _ HSv) |].
            split; [exact Hd | split; [reflexivity | split; [exact Hact |]]].
            rewrite (featsAt_coreResolution Hres _ HSv) in Hreq; exact Hreq. }
        assert (Hv0 : PackageSet.In (n, v0) S)
          by (apply parentsb_iff in Eb; exact (proj1 Eb)).
        assert (v0 = v).
        { destruct (V.eq_dec v0 v) as [E | NE]; [exact E |].
          exfalso; apply (res_class_unique Hres Hv0 HSv NE);
            congruence. }
        subst v0.
        destruct (Hslot _ _ _ _ Hpi Eb)
          as [d' [Hd' [Ha' [_ [_ [Hname' _]]]]]].
        assert (d' = d) by exact (Hsite (n, v) d' d Hd' Hd Ha').
        subst d'.
        apply core_shape in Hcr; cbn beta iota in Hcr.
        destruct Hcr as [u'' [Eu'' [Hname Eg]]]; injection Eu'' as <-.
        destruct (V.eq_dec u u') as [-> | NE]; [exact Hpi |].
        exfalso; apply (res_class_unique Hres Hname Hname' NE);
          congruence.
      - intros [Hpi [fs [d [Hfs [Hd [<- [Hact Hreq]]]]]]].
        assert (HS := res_fs_dom Hres Hfs).
        rewrite <- (fsAt_in FS (n, v) fs (res_feature_unification Hres) Hfs)
          in Hreq.
        assert (Eb : parentsb (inst_fdefs I) (inst_slots I) (inst_root I) S FS
                       (n, v) (sSite d) = true).
        { apply parentsb_iff; split; [exact HS |].
          exists d; repeat split; assumption. }
        destruct (Hslot _ _ _ _ Hpi Eb)
          as [d' [Hd' [Ha' [_ [_ [Hname _]]]]]].
        assert (d' = d) by exact (Hsite (n, v) d' d Hd' Hd Ha').
        subst d'.
        exists (inst_gran I v), (inst_gran I u), d; repeat split;
          try assumption;
          [| | rewrite (featsAt_coreResolution Hres _ HS); exact Hreq |];
          apply core_shape.
        + exists v, u; repeat split; assumption.
        + exists v; repeat split; exact HS.
        + exists u; repeat split; exact Hname.
    Qed.

    Theorem cargo_retraction :
      forall I S FS pi,
        SiteFunctional (inst_slots I) ->
        IsResolution I S FS pi -> ParentDependency I FS pi ->
        cargoResolution (coreResolution I S FS pi) = S /\
        features (coreResolution I S FS pi) = FS /\
        parents I (coreResolution I S FS pi) = pi.
    Proof.
      intros I S FS pi Hsite Hres Hdep.
      split; [apply cargoResolution_coreResolution |].
      split; [exact (features_coreResolution _ _ _ _ Hres) |].
      apply ParentRel.ext; intros [[p s] u].
      rewrite (parents_coreResolution_iff _ _ _ _ Hsite Hres).
      split; [intros [H _]; exact H | intro H; exact (conj H (Hdep _ _ _ H))].
    Qed.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := (PackageSet.t * FeaturedSet.t * ParentRel.t)%type.
    Definition IsResolution (I : Inst) (x : Resolution) :=
      IsResolution I (fst (fst x)) (snd (fst x)) (snd x).
    Definition SoundnessHyp (I : Inst) :=
      Reduction.SiteFunctional (inst_slots I).
    Definition CompletenessHyp (I : Inst) :=
      Reduction.SiteFunctional (inst_slots I).
    Definition reduce := Reduction.reduce.
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :
        Resolution :=
      (Reduction.cargoResolution S, Reduction.features S,
       Reduction.parents I S).
    Definition encode (I : Inst) (x : Resolution) :=
      Reduction.coreResolution I (fst (fst x)) (snd (fst x)) (snd x).
    Definition soundness I S (H : SoundnessHyp I) :=
      Reduction.cargo_soundness I S H.
    Definition completeness I x (H : CompletenessHyp I) :=
      Reduction.cargo_completeness I (fst (fst x)) (snd (fst x)) (snd x) H.
  End AsReduction.
End Cargo.
