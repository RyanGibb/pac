From Stdlib Require Import MSets List.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

(* The signature of an application of Core, so that a functor can take the
   core instance a reduction targets: Core is generative, and its own
   application inside a functor would be another core. *)
Module Type CoreOf (N V : UsualOrderedType).
  Include Core N V.
End CoreOf.

Module Type Representative (N V : UsualOrderedType) (C : CoreOf N V)
    (X : Signatures.Reduction C.AsCalculus).
  Parameter Package : Type.
  Parameter dom : X.Resolution -> Package -> Prop.
  Parameter rep : X.Inst -> Package -> C.Package.t.

  Parameter decoded : forall I S p,
      C.IsResolution (X.reduce I) S ->
      C.PackageSet.In (rep I p) S <-> dom (X.decode I S) p.
  Parameter encoded : forall I S_X p,
      X.IsResolution I S_X ->
      dom S_X p <-> C.PackageSet.In (rep I p) (X.encode I S_X).
End Representative.

Module Type Tag (A B : UsualOrderedType).
  Parameter tag : A.t -> B.t.
  Parameter untag : B.t -> option A.t.
  Axiom untag_tag : forall a, untag (tag a) = Some a.
  Axiom untag_some : forall a b, untag b = Some a -> tag a = b.
End Tag.

Module TagL (A B : UsualOrderedType)
    (S : UsualOrderedType with Definition t := (A.t + B.t)%type) <: Tag A S.
  Definition tag (a : A.t) : S.t := inl a.
  Definition untag (s : S.t) : option A.t :=
    match s with inl a => Some a | inr _ => None end.
  Lemma untag_tag : forall a, untag (tag a) = Some a.
  Proof. reflexivity. Qed.
  Lemma untag_some : forall a b, untag b = Some a -> tag a = b.
  Proof.
    intros a [b | b] H; cbn in H; [injection H as ->; reflexivity |
      discriminate H].
  Qed.
End TagL.

Module TagR (A B : UsualOrderedType)
    (S : UsualOrderedType with Definition t := (A.t + B.t)%type) <: Tag B S.
  Definition tag (b : B.t) : S.t := inr b.
  Definition untag (s : S.t) : option B.t :=
    match s with inl _ => None | inr b => Some b end.
  Lemma untag_tag : forall b, untag (tag b) = Some b.
  Proof. reflexivity. Qed.
  Lemma untag_some : forall b s, untag s = Some b -> tag b = s.
  Proof.
    intros b [s | s] H; cbn in H; [discriminate H |
      injection H as ->; reflexivity].
  Qed.
End TagR.

(* One instance's reduction carried into a core C by tagging its names and
   versions. *)
Module Side (Ni Vi : UsualOrderedType) (Ci : CoreOf Ni Vi)
    (N V : UsualOrderedType) (C : CoreOf N V) (TN : Tag Ni N) (TV : Tag Vi V).
  Definition tagPkg (p : Ci.Package.t) : C.Package.t :=
    let '(n, v) := p in (TN.tag n, TV.tag v).

  Definition untagPkg (p : C.Package.t) : option Ci.Package.t :=
    let '(n, v) := p in
    match TN.untag n, TV.untag v with
    | Some n', Some v' => Some (n', v')
    | _, _ => None
    end.

  Lemma untagPkg_tagPkg : forall p, untagPkg (tagPkg p) = Some p.
  Proof.
    intros [n v]; cbn; rewrite TN.untag_tag, TV.untag_tag; reflexivity.
  Qed.

  Lemma untagPkg_some : forall q p, untagPkg q = Some p -> tagPkg p = q.
  Proof.
    intros [m u] [n v]; cbn.
    destruct (TN.untag m) as [n' |] eqn:Em; [| discriminate].
    destruct (TV.untag u) as [v' |] eqn:Eu; [| discriminate].
    intro H; injection H as <- <-.
    rewrite (TN.untag_some _ _ Em), (TV.untag_some _ _ Eu); reflexivity.
  Qed.

  Lemma tagV_injective : forall v v', TV.tag v = TV.tag v' -> v = v'.
  Proof.
    intros v v' E.
    assert (Some v = Some v') as H
      by (rewrite <- !TV.untag_tag, E; reflexivity).
    injection H as ->; reflexivity.
  Qed.

  Module SOr := SetOps C.Package Ci.Package C.PackageSet Ci.PackageSet.
  Lemma tagPkg_injective : forall p q, tagPkg p = tagPkg q -> p = q.
  Proof. exact (SOr.emb_injective untagPkg tagPkg untagPkg_tagPkg). Qed.

  Module SOv := SetOps Vi V Ci.VSet C.VSet.
  Definition tagVS (vs : Ci.VSet.t) : C.VSet.t := SOv.map TV.tag vs.

  Lemma mem_tagVS : forall vs w,
      C.VSet.In w (tagVS vs) <-> exists v, Ci.VSet.In v vs /\ w = TV.tag v.
  Proof. intros vs w; apply SOv.mem_map. Qed.

  Module SOp := SetOps Ci.Package C.Package Ci.PackageSet C.PackageSet.
  Definition tagReal (R : Ci.PackageSet.t) : C.PackageSet.t :=
    SOp.map tagPkg R.

  Lemma mem_tagReal : forall R q,
      C.PackageSet.In q (tagReal R) <->
      exists p, Ci.PackageSet.In p R /\ q = tagPkg p.
  Proof. intros R q; apply SOp.mem_map. Qed.

  Lemma mem_tagReal_tagPkg : forall R p,
      C.PackageSet.In (tagPkg p) (tagReal R) <-> Ci.PackageSet.In p R.
  Proof. intros R p; exact (SOp.mem_map_inj _ R p tagPkg_injective). Qed.

  Definition restrict (S : C.PackageSet.t) : Ci.PackageSet.t :=
    SOr.filterMap untagPkg S.

  Lemma mem_restrict : forall S p,
      Ci.PackageSet.In p (restrict S) <-> C.PackageSet.In (tagPkg p) S.
  Proof.
    exact (SOr.mem_filterMap_inv untagPkg tagPkg untagPkg_tagPkg
             untagPkg_some).
  Qed.

  Definition tagDep (d : Ci.DependencyElt.t) : C.DependencyElt.t :=
    let '(p, (n, vs)) := d in (tagPkg p, (TN.tag n, tagVS vs)).

  Module SOd :=
    SetOps Ci.DependencyElt C.DependencyElt Ci.DependencyRel C.DependencyRel.
  Definition tagDeps (D : Ci.DependencyRel.t) : C.DependencyRel.t :=
    SOd.map tagDep D.

  Lemma mem_tagDeps : forall D d,
      C.DependencyRel.In d (tagDeps D) <->
      exists e, Ci.DependencyRel.In e D /\ d = tagDep e.
  Proof. intros D d; apply SOd.mem_map. Qed.

  Lemma restrict_resolution : forall (I : Ci.Inst) (S : C.PackageSet.t),
      (forall p, C.PackageSet.In (tagPkg p) S ->
         Ci.PackageSet.In p (Ci.inst_real I)) ->
      C.PackageSet.In (tagPkg (Ci.inst_root I)) S ->
      (forall p n vs, C.PackageSet.In (tagPkg p) S ->
         Ci.DependencyRel.In (p, (n, vs)) (Ci.inst_deps I) ->
         exists w, C.VSet.In w (tagVS vs) /\ C.PackageSet.In (TN.tag n, w) S)
      -> C.VersionUnique S ->
      Ci.IsResolution I (restrict S).
  Proof.
    intros I S Hsub Hroot Hdep Huniq; constructor.
    - intros p Hp; apply mem_restrict in Hp; exact (Hsub p Hp).
    - apply mem_restrict; exact Hroot.
    - intros p Hp n vs Hd; apply mem_restrict in Hp.
      destruct (Hdep p n vs Hp Hd) as [w [Hw HS]].
      apply mem_tagVS in Hw; destruct Hw as [v [Hv ->]].
      exists v; split; [exact Hv |]; apply mem_restrict; exact HS.
    - intros n v v' Hv Hv'; apply mem_restrict in Hv, Hv'.
      apply tagV_injective; exact (Huniq _ _ _ Hv Hv').
  Qed.

  (* Closure under the tagged dependencies, from a resolution that holds
     the image of one of Ci's. *)
  Lemma tagDeps_closure : forall (I : Ci.Inst) (E : Ci.PackageSet.t) S,
      Ci.IsResolution I E ->
      (forall p, C.PackageSet.In (tagPkg p) S <-> Ci.PackageSet.In p E) ->
      forall p n vs, C.PackageSet.In p S ->
      C.DependencyRel.In (p, (n, vs)) (tagDeps (Ci.inst_deps I)) ->
      exists w, C.VSet.In w vs /\ C.PackageSet.In (n, w) S.
  Proof.
    intros I E S HE HS p n vs Hp Hd.
    apply mem_tagDeps in Hd; destruct Hd as [[p' [n' vs']] [Hd Ed]].
    cbn [tagDep] in Ed; injection Ed as -> -> ->.
    apply HS in Hp.
    destruct (Ci.res_dep_closure _ _ HE _ Hp _ _ Hd) as [v [Hv HvE]].
    exists (TV.tag v); split;
      [apply mem_tagVS; exists v; split; [exact Hv | reflexivity] |].
    exact (proj2 (HS (n', v)) HvE).
  Qed.
End Side.

(* Two instances side by side, the first root depending on the second.
   Its result is again a reduction with a representative, so k instances
   are k - 1 Sums. *)
Module Sum (N1 V1 : UsualOrderedType) (C1 : CoreOf N1 V1)
    (X : Signatures.Reduction C1.AsCalculus) (RX : Representative N1 V1 C1 X)
    (N2 V2 : UsualOrderedType) (C2 : CoreOf N2 V2)
    (Y : Signatures.Reduction C2.AsCalculus) (RY : Representative N2 V2 C2 Y).
  Module N := SumUOT N1 N2.
  Module V := SumUOT V1 V2.
  Module C := Core N V.

  Module TN1 := TagL N1 N2 N.
  Module TV1 := TagL V1 V2 V.
  Module TN2 := TagR N1 N2 N.
  Module TV2 := TagR V1 V2 V.
  Module S1 := Side N1 V1 C1 N V C TN1 TV1.
  Module S2 := Side N2 V2 C2 N V C TN2 TV2.

  Lemma tagPkg_disjoint : forall p q, S1.tagPkg p <> S2.tagPkg q.
  Proof. intros [n v] [m u]; discriminate. Qed.

  Module AsReduction <: Signatures.Reduction C.AsCalculus.
    Definition Inst := (X.Inst * Y.Inst)%type.
    Definition Resolution := (X.Resolution * Y.Resolution)%type.
    Definition IsResolution (I : Inst) (S : Resolution) : Prop :=
      X.IsResolution (fst I) (fst S) /\ Y.IsResolution (snd I) (snd S).
    Definition SoundnessHyp (I : Inst) : Prop :=
      X.SoundnessHyp (fst I) /\ Y.SoundnessHyp (snd I).
    Definition CompletenessHyp (I : Inst) : Prop :=
      X.CompletenessHyp (fst I) /\ Y.CompletenessHyp (snd I).

    Definition reduce (I : Inst) : C.Inst :=
      C.MkInst
        (C.PackageSet.union (S1.tagReal (C1.inst_real (X.reduce (fst I))))
           (S2.tagReal (C2.inst_real (Y.reduce (snd I)))))
        (C.DependencyRel.add
           (S1.tagPkg (C1.inst_root (X.reduce (fst I))),
            (TN2.tag (fst (C2.inst_root (Y.reduce (snd I)))),
             C.VSet.singleton
               (TV2.tag (snd (C2.inst_root (Y.reduce (snd I)))))))
           (C.DependencyRel.union
              (S1.tagDeps (C1.inst_deps (X.reduce (fst I))))
              (S2.tagDeps (C2.inst_deps (Y.reduce (snd I))))))
        (S1.tagPkg (C1.inst_root (X.reduce (fst I)))).

    Definition decode (I : Inst) (S : C.PackageSet.t) : Resolution :=
      (X.decode (fst I) (S1.restrict S), Y.decode (snd I) (S2.restrict S)).

    Definition encode (I : Inst) (S : Resolution) : C.PackageSet.t :=
      C.PackageSet.union (S1.tagReal (X.encode (fst I) (fst S)))
        (S2.tagReal (Y.encode (snd I) (snd S))).

    Lemma restrict1_resolution : forall I S,
        C.IsResolution (reduce I) S ->
        C1.IsResolution (X.reduce (fst I)) (S1.restrict S).
    Proof.
      intros I S Hres.
      apply S1.restrict_resolution.
      - intros p Hp; apply (C.res_subset _ _ Hres) in Hp.
        cbn [reduce C.inst_real] in Hp.
        apply C.PackageSet.union_spec in Hp; destruct Hp as [Hp | Hp].
        + apply S1.mem_tagReal_tagPkg in Hp; exact Hp.
        + apply S2.mem_tagReal in Hp; destruct Hp as [q [_ E]].
          destruct (tagPkg_disjoint _ _ E).
      - exact (C.res_root_mem _ _ Hres).
      - intros p n vs Hp Hd.
        apply (C.res_dep_closure _ _ Hres _ Hp).
        cbn [reduce C.inst_deps].
        apply C.DependencyRel.add_spec; right.
        apply C.DependencyRel.union_spec; left.
        apply S1.mem_tagDeps; exists (p, (n, vs)); split;
          [exact Hd | reflexivity].
      - exact (C.res_version_unique _ _ Hres).
    Qed.

    Lemma restrict2_resolution : forall I S,
        C.IsResolution (reduce I) S ->
        C2.IsResolution (Y.reduce (snd I)) (S2.restrict S).
    Proof.
      intros I S Hres.
      apply S2.restrict_resolution.
      - intros q Hq; apply (C.res_subset _ _ Hres) in Hq.
        cbn [reduce C.inst_real] in Hq.
        apply C.PackageSet.union_spec in Hq; destruct Hq as [Hq | Hq].
        + apply S1.mem_tagReal in Hq; destruct Hq as [p [_ E]].
          destruct (tagPkg_disjoint _ _ (eq_sym E)).
        + apply S2.mem_tagReal_tagPkg in Hq; exact Hq.
      - assert (Hd : C.DependencyRel.In
            (S1.tagPkg (C1.inst_root (X.reduce (fst I))),
             (TN2.tag (fst (C2.inst_root (Y.reduce (snd I)))),
              C.VSet.singleton
                (TV2.tag (snd (C2.inst_root (Y.reduce (snd I)))))))
            (C.inst_deps (reduce I)))
          by (apply C.DependencyRel.add_spec; left; reflexivity).
        destruct (C.res_dep_closure _ _ Hres _ (C.res_root_mem _ _ Hres)
                    _ _ Hd) as [w [Hw HS]].
        apply C.VSet.singleton_spec in Hw; rewrite Hw in HS.
        destruct (C2.inst_root (Y.reduce (snd I))) as [m u]; exact HS.
      - intros q n vs Hq Hd.
        apply (C.res_dep_closure _ _ Hres _ Hq).
        cbn [reduce C.inst_deps].
        apply C.DependencyRel.add_spec; right.
        apply C.DependencyRel.union_spec; right.
        apply S2.mem_tagDeps; exists (q, (n, vs)); split;
          [exact Hd | reflexivity].
      - exact (C.res_version_unique _ _ Hres).
    Qed.

    Lemma soundness : forall I S, SoundnessHyp I ->
        C.IsResolution (reduce I) S -> IsResolution I (decode I S).
    Proof.
      intros I S [HX HY] Hres; split;
        [exact (X.soundness _ _ HX (restrict1_resolution _ _ Hres))
        | exact (Y.soundness _ _ HY (restrict2_resolution _ _ Hres))].
    Qed.

    Lemma mem_encode1 : forall I S p,
        C.PackageSet.In (S1.tagPkg p) (encode I S) <->
        C1.PackageSet.In p (X.encode (fst I) (fst S)).
    Proof.
      intros I S p; unfold encode.
      rewrite C.PackageSet.union_spec, S1.mem_tagReal_tagPkg, S2.mem_tagReal.
      split; [| intro H; left; exact H].
      intros [H | [q [_ E]]]; [exact H | destruct (tagPkg_disjoint _ _ E)].
    Qed.

    Lemma mem_encode2 : forall I S q,
        C.PackageSet.In (S2.tagPkg q) (encode I S) <->
        C2.PackageSet.In q (Y.encode (snd I) (snd S)).
    Proof.
      intros I S q; unfold encode.
      rewrite C.PackageSet.union_spec, S2.mem_tagReal_tagPkg, S1.mem_tagReal.
      split; [| intro H; right; exact H].
      intros [[p [_ E]] | H]; [destruct (tagPkg_disjoint _ _ (eq_sym E)) |
        exact H].
    Qed.

    Lemma completeness : forall I S, CompletenessHyp I ->
        IsResolution I S -> C.IsResolution (reduce I) (encode I S).
    Proof.
      intros I S [HX HY] [HSX HSY].
      pose proof (X.completeness _ _ HX HSX) as E1.
      pose proof (Y.completeness _ _ HY HSY) as E2.
      constructor.
      - intros p Hp; unfold encode in Hp; cbn [reduce C.inst_real].
        apply C.PackageSet.union_spec in Hp; apply C.PackageSet.union_spec.
        destruct Hp as [Hp | Hp]; [left | right].
        + apply S1.mem_tagReal in Hp; destruct Hp as [p' [Hp' ->]].
          apply S1.mem_tagReal_tagPkg; exact (C1.res_subset _ _ E1 _ Hp').
        + apply S2.mem_tagReal in Hp; destruct Hp as [q' [Hq' ->]].
          apply S2.mem_tagReal_tagPkg; exact (C2.res_subset _ _ E2 _ Hq').
      - cbn [reduce C.inst_root]; apply mem_encode1.
        exact (C1.res_root_mem _ _ E1).
      - intros p Hp n vs Hd; cbn [reduce C.inst_deps] in Hd.
        apply C.DependencyRel.add_spec in Hd; destruct Hd as [Hd | Hd].
        + injection Hd as -> -> ->.
          exists (TV2.tag (snd (C2.inst_root (Y.reduce (snd I))))).
          split; [apply C.VSet.singleton_spec; reflexivity |].
          pose proof (proj2 (mem_encode2 I S _) (C2.res_root_mem _ _ E2))
            as H.
          destruct (C2.inst_root (Y.reduce (snd I))) as [m u]; exact H.
        + apply C.DependencyRel.union_spec in Hd; destruct Hd as [Hd | Hd].
          * exact (S1.tagDeps_closure _ _ _ E1 (mem_encode1 I S)
                     _ _ _ Hp Hd).
          * exact (S2.tagDeps_closure _ _ _ E2 (mem_encode2 I S)
                     _ _ _ Hp Hd).
      - intros n v v' Hv Hv'; unfold encode in Hv, Hv'.
        apply C.PackageSet.union_spec in Hv, Hv'.
        destruct Hv as [Hv | Hv]; destruct Hv' as [Hv' | Hv'].
        + apply S1.mem_tagReal in Hv, Hv'.
          destruct Hv as [[a x] [Ha Ea]], Hv' as [[b y] [Hb Eb]].
          cbn [S1.tagPkg] in Ea, Eb; injection Ea as -> ->.
          injection Eb as En ->; subst b.
          f_equal; exact (C1.res_version_unique _ _ E1 _ _ _ Ha Hb).
        + apply S1.mem_tagReal in Hv; apply S2.mem_tagReal in Hv'.
          destruct Hv as [[a x] [Ha Ea]], Hv' as [[b y] [Hb Eb]].
          cbn [S1.tagPkg S2.tagPkg] in Ea, Eb; injection Ea as -> ->.
          discriminate Eb.
        + apply S2.mem_tagReal in Hv; apply S1.mem_tagReal in Hv'.
          destruct Hv as [[a x] [Ha Ea]], Hv' as [[b y] [Hb Eb]].
          cbn [S1.tagPkg S2.tagPkg] in Ea, Eb; injection Ea as -> ->.
          discriminate Eb.
        + apply S2.mem_tagReal in Hv, Hv'.
          destruct Hv as [[a x] [Ha Ea]], Hv' as [[b y] [Hb Eb]].
          cbn [S2.tagPkg] in Ea, Eb; injection Ea as -> ->.
          injection Eb as En ->; subst b.
          f_equal; exact (C2.res_version_unique _ _ E2 _ _ _ Ha Hb).
    Qed.

    Lemma restrict_encode : forall I S,
        S1.restrict (encode I S) = X.encode (fst I) (fst S) /\
        S2.restrict (encode I S) = Y.encode (snd I) (snd S).
    Proof.
      intros I S; split;
        [apply C1.PackageSet.ext; intro p; rewrite S1.mem_restrict;
         apply mem_encode1
        | apply C2.PackageSet.ext; intro q; rewrite S2.mem_restrict;
         apply mem_encode2].
    Qed.

    Lemma retraction : forall I S,
        X.decode (fst I) (X.encode (fst I) (fst S)) = fst S ->
        Y.decode (snd I) (Y.encode (snd I) (snd S)) = snd S ->
        decode I (encode I S) = S.
    Proof.
      intros I [Sx Sy] H1 H2; unfold decode.
      destruct (restrict_encode I (Sx, Sy)) as [-> ->].
      cbn [fst snd] in *; rewrite H1, H2; reflexivity.
    Qed.
  End AsReduction.

  Module AsRepresentative <: Representative N V C AsReduction.
    Definition Package := (RX.Package + RY.Package)%type.
    Definition dom (S : AsReduction.Resolution) (p : Package) : Prop :=
      match p with
      | inl p => RX.dom (fst S) p
      | inr q => RY.dom (snd S) q
      end.
    Definition rep (I : AsReduction.Inst) (p : Package) : C.Package.t :=
      match p with
      | inl p => S1.tagPkg (RX.rep (fst I) p)
      | inr q => S2.tagPkg (RY.rep (snd I) q)
      end.

    Lemma decoded : forall I S p,
        C.IsResolution (AsReduction.reduce I) S ->
        C.PackageSet.In (rep I p) S <-> dom (AsReduction.decode I S) p.
    Proof.
      intros I S [p | q] Hres; cbn [dom rep AsReduction.decode fst snd].
      - rewrite <- (RX.decoded _ _ _
                      (AsReduction.restrict1_resolution _ _ Hres)).
        symmetry; apply S1.mem_restrict.
      - rewrite <- (RY.decoded _ _ _
                      (AsReduction.restrict2_resolution _ _ Hres)).
        symmetry; apply S2.mem_restrict.
    Qed.

    Lemma encoded : forall I S p,
        AsReduction.IsResolution I S ->
        dom S p <-> C.PackageSet.In (rep I p) (AsReduction.encode I S).
    Proof.
      intros I S [p | q] [HX HY]; cbn [dom rep].
      - rewrite (RX.encoded _ _ _ HX); symmetry; apply AsReduction.mem_encode1.
      - rewrite (RY.encoded _ _ _ HY); symmetry; apply AsReduction.mem_encode2.
    Qed.
  End AsRepresentative.
End Sum.

(* Crossings on shared names N_K, satisfied by provides, over one
   reduction with a representative.  A crossing depends on a selector
   (n, vs) whose versions are its providers, so two crossings of one
   package on one name are satisfied independently. *)
Module Crossing (N V : UsualOrderedType) (C : CoreOf N V)
    (X : Signatures.Reduction C.AsCalculus) (RX : Representative N V C X)
    (NK VK : UsualOrderedType).
  Module VSetK := FSetUOT VK.
  Module NKEqb := UOTEqb NK.
  Module SelectorName := PairUOT NK VSetK.AsUOT.
  (* A package of the calculus has no order, so a provider version is
     keyed by its representative. *)
  Module ProviderVersion := PairUOT C.Package VK.
  Module ReducedN := SumUOT N SelectorName.
  Module ReducedV := SumUOT V ProviderVersion.
  Module Reduced := Core ReducedN ReducedV.

  Module TN := TagL N SelectorName ReducedN.
  Module TV := TagL V ProviderVersion ReducedV.
  Module S := Side N V C ReducedN ReducedV Reduced TN TV.

  Definition Selector (n : NK.t) (vs : VSetK.t) : ReducedN.t := inr (n, vs).
  Definition Provider (q : C.Package.t) (v : VK.t) : ReducedV.t :=
    inr (q, v).

  Lemma tagPkg_not_selector : forall p n vs w,
      S.tagPkg p <> (Selector n vs, w).
  Proof. intros [m u] n vs w; discriminate. Qed.

  Definition IsResolution (I : X.Inst)
      (K : list (RX.Package * (NK.t * VSetK.t)))
      (Pi : list (RX.Package * (NK.t * VK.t))) (S_X : X.Resolution) : Prop :=
    X.IsResolution I S_X /\
    forall p n vs, List.In (p, (n, vs)) K -> RX.dom S_X p ->
      exists q v, RX.dom S_X q /\ VSetK.In v vs /\ List.In (q, (n, v)) Pi.

  Definition selectorVersions (I : X.Inst)
      (Pi : list (RX.Package * (NK.t * VK.t))) (n : NK.t) (vs : VSetK.t) :
      Reduced.VSet.t :=
    Reduced.VSet.ofList (List.flat_map (fun '(q, (n', v)) =>
        if andb (NKEqb.eqb n' n) (VSetK.mem v vs)
        then cons (Provider (RX.rep I q) v) nil else nil) Pi).

  Lemma mem_selectorVersions : forall I Pi n vs w,
      Reduced.VSet.In w (selectorVersions I Pi n vs) <->
      exists q v, List.In (q, (n, v)) Pi /\ VSetK.In v vs /\
        w = Provider (RX.rep I q) v.
  Proof.
    intros I Pi n vs w; unfold selectorVersions.
    rewrite Reduced.VSet.mem_ofList, List.in_flat_map; split.
    - intros [[q [n' v]] [Hq Hw]]; cbn beta iota in Hw.
      destruct (andb (NKEqb.eqb n' n) (VSetK.mem v vs)) eqn:Hb;
        [| destruct Hw].
      apply andb_prop in Hb; destruct Hb as [He Hm].
      apply NKEqb.eqb_true_iff in He; subst n'.
      apply VSetK.mem_spec in Hm.
      destruct Hw as [<- | []]; exists q, v; auto.
    - intros (q & v & Hq & Hv & ->); exists (q, (n, v)).
      split; [exact Hq | cbn beta iota].
      apply VSetK.mem_spec in Hv; rewrite NKEqb.eqb_refl, Hv.
      left; reflexivity.
  Qed.

  Module SOvp := SetOps ReducedV Reduced.Package Reduced.VSet
    Reduced.PackageSet.
  Definition reduceReal (I : X.Inst)
      (K : list (RX.Package * (NK.t * VSetK.t)))
      (Pi : list (RX.Package * (NK.t * VK.t))) : Reduced.PackageSet.t :=
    Reduced.PackageSet.union (S.tagReal (C.inst_real (X.reduce I)))
      (Reduced.PackageSet.unions (List.map (fun '(_, (n, vs)) =>
           SOvp.map (fun w => (Selector n vs, w))
             (selectorVersions I Pi n vs)) K)).

  Lemma mem_reduceReal : forall I K Pi x,
      Reduced.PackageSet.In x (reduceReal I K Pi) <->
      (exists p, C.PackageSet.In p (C.inst_real (X.reduce I)) /\
         x = S.tagPkg p) \/
      (exists p n vs w, List.In (p, (n, vs)) K /\
         Reduced.VSet.In w (selectorVersions I Pi n vs) /\
         x = (Selector n vs, w)).
  Proof.
    intros I K Pi x; unfold reduceReal.
    rewrite Reduced.PackageSet.union_spec, S.mem_tagReal,
      Reduced.PackageSet.mem_unions.
    apply or_iff_compat_l; split.
    - intros [s [Hs Hx]]; apply List.in_map_iff in Hs.
      destruct Hs as [[p [n vs]] [<- Hk]]; cbn beta iota in Hx.
      apply SOvp.mem_map in Hx; destruct Hx as [w [Hw ->]].
      exists p, n, vs, w; auto.
    - intros (p & n & vs & w & Hk & Hw & ->).
      eexists; split; [apply List.in_map_iff; exists (p, (n, vs));
                       split; [reflexivity | exact Hk] |].
      cbn beta iota; apply SOvp.mem_map; exists w; auto.
  Qed.

  Module SOvd := SetOps ReducedV Reduced.DependencyElt Reduced.VSet
    Reduced.DependencyRel.
  Definition reduceDeps (I : X.Inst)
      (K : list (RX.Package * (NK.t * VSetK.t)))
      (Pi : list (RX.Package * (NK.t * VK.t))) : Reduced.DependencyRel.t :=
    Reduced.DependencyRel.union (S.tagDeps (C.inst_deps (X.reduce I)))
      (Reduced.DependencyRel.unions (List.map (fun '(p, (n, vs)) =>
           Reduced.DependencyRel.add
             (S.tagPkg (RX.rep I p), (Selector n vs,
                                       selectorVersions I Pi n vs))
             (SOvd.filterMap (fun w =>
                  match w with
                  | inr ((m, u), _) =>
                      Some ((Selector n vs, w),
                            (TN.tag m, Reduced.VSet.singleton (TV.tag u)))
                  | inl _ => None
                  end)
                (selectorVersions I Pi n vs))) K)).

  Lemma mem_reduceDeps : forall I K Pi d,
      Reduced.DependencyRel.In d (reduceDeps I K Pi) <->
      (exists e, C.DependencyRel.In e (C.inst_deps (X.reduce I)) /\
         d = S.tagDep e) \/
      (exists p n vs, List.In (p, (n, vs)) K /\
         d = (S.tagPkg (RX.rep I p),
              (Selector n vs, selectorVersions I Pi n vs))) \/
      (exists p n vs m u v, List.In (p, (n, vs)) K /\
         Reduced.VSet.In (Provider (m, u) v) (selectorVersions I Pi n vs) /\
         d = ((Selector n vs, Provider (m, u) v),
              (TN.tag m, Reduced.VSet.singleton (TV.tag u)))).
  Proof.
    intros I K Pi d; unfold reduceDeps.
    rewrite Reduced.DependencyRel.union_spec, S.mem_tagDeps,
      Reduced.DependencyRel.mem_unions.
    apply or_iff_compat_l; split.
    - intros [s [Hs Hd]]; apply List.in_map_iff in Hs.
      destruct Hs as [[p [n vs]] [<- Hk]]; cbn beta iota in Hd.
      apply Reduced.DependencyRel.add_spec in Hd; destruct Hd as [Hd | Hd].
      + left; exists p, n, vs; split; [exact Hk | exact Hd].
      + right; apply SOvd.mem_filterMap in Hd.
        destruct Hd as [[w | [[m u] v]] [Hw Hd]]; [discriminate Hd |].
        injection Hd as <-; exists p, n, vs, m, u, v; auto.
    - intros [(p & n & vs & Hk & ->) | (p & n & vs & m & u & v & Hk & Hw & ->)];
        (eexists; split; [apply List.in_map_iff; exists (p, (n, vs));
                          split; [reflexivity | exact Hk] |]);
        cbn beta iota; apply Reduced.DependencyRel.add_spec;
        [left; reflexivity | right].
      apply SOvd.mem_filterMap; exists (Provider (m, u) v); auto.
  Qed.

  Definition reduce (I : X.Inst) (K : list (RX.Package * (NK.t * VSetK.t)))
      (Pi : list (RX.Package * (NK.t * VK.t))) : Reduced.Inst :=
    Reduced.MkInst (reduceReal I K Pi) (reduceDeps I K Pi)
      (S.tagPkg (C.inst_root (X.reduce I))).

  Definition decode (I : X.Inst) (S : Reduced.PackageSet.t) : X.Resolution :=
    X.decode I (S.restrict S).

  (* rep q is tested against X's encoding, not dom, which is a Prop:
     Encoded makes the two agree. *)
  Definition chooseSelector (I : X.Inst)
      (Pi : list (RX.Package * (NK.t * VK.t))) (S_X : X.Resolution)
      (n : NK.t) (vs : VSetK.t) : option ReducedV.t :=
    Reduced.VSet.min_elt (Reduced.VSet.filter (fun w =>
        match w with
        | inr (q, _) => C.PackageSet.mem q (X.encode I S_X)
        | inl _ => false
        end) (selectorVersions I Pi n vs)).

  Lemma chooseSelector_some : forall I Pi S_X n vs c,
      chooseSelector I Pi S_X n vs = Some c ->
      exists q v, c = Provider (RX.rep I q) v /\ List.In (q, (n, v)) Pi /\
        VSetK.In v vs /\ C.PackageSet.In (RX.rep I q) (X.encode I S_X).
  Proof.
    intros I Pi S_X n vs c Ec; unfold chooseSelector in Ec.
    apply Reduced.VSet.min_elt_spec1, Reduced.VSet.filter_spec' in Ec.
    destruct Ec as [Hc Hm]; apply mem_selectorVersions in Hc.
    destruct Hc as (q & v & Hq & Hv & ->); cbn in Hm.
    apply C.PackageSet.mem_spec in Hm; exists q, v; auto.
  Qed.

  Lemma chooseSelector_defined : forall I Pi S_X n vs q v,
      List.In (q, (n, v)) Pi -> VSetK.In v vs ->
      C.PackageSet.In (RX.rep I q) (X.encode I S_X) ->
      exists c, chooseSelector I Pi S_X n vs = Some c.
  Proof.
    intros I Pi S_X n vs q v Hq Hv HqE; unfold chooseSelector.
    match goal with
    | |- context [Reduced.VSet.min_elt ?s] =>
        destruct (Reduced.VSet.min_elt s) as [c |] eqn:Ec
    end; [exists c; reflexivity | exfalso].
    eapply (Reduced.VSet.min_elt_spec3 Ec).
    apply Reduced.VSet.filter_spec'; split.
    - apply mem_selectorVersions; exists q, v; auto.
    - cbn; apply C.PackageSet.mem_spec; exact HqE.
  Qed.

  Definition encode (I : X.Inst) (K : list (RX.Package * (NK.t * VSetK.t)))
      (Pi : list (RX.Package * (NK.t * VK.t))) (S_X : X.Resolution) :
      Reduced.PackageSet.t :=
    Reduced.PackageSet.union (S.tagReal (X.encode I S_X))
      (Reduced.PackageSet.ofList (List.flat_map (fun '(p, (n, vs)) =>
           if C.PackageSet.mem (RX.rep I p) (X.encode I S_X)
           then match chooseSelector I Pi S_X n vs with
                | Some c => cons (Selector n vs, c) nil
                | None => nil
                end
           else nil) K)).

  Lemma mem_encode : forall I K Pi S_X x,
      Reduced.PackageSet.In x (encode I K Pi S_X) <->
      (exists p, C.PackageSet.In p (X.encode I S_X) /\ x = S.tagPkg p) \/
      (exists p n vs c, List.In (p, (n, vs)) K /\
         C.PackageSet.In (RX.rep I p) (X.encode I S_X) /\
         chooseSelector I Pi S_X n vs = Some c /\ x = (Selector n vs, c)).
  Proof.
    intros I K Pi S_X x; unfold encode.
    rewrite Reduced.PackageSet.union_spec, S.mem_tagReal,
      Reduced.PackageSet.mem_ofList, List.in_flat_map.
    apply or_iff_compat_l; split.
    - intros [[p [n vs]] [Hk Hx]]; cbn beta iota in Hx.
      destruct (C.PackageSet.mem (RX.rep I p) (X.encode I S_X)) eqn:Hp;
        [| destruct Hx].
      destruct (chooseSelector I Pi S_X n vs) as [c |] eqn:Ec;
        [| destruct Hx].
      destruct Hx as [<- | []]; apply C.PackageSet.mem_spec in Hp.
      exists p, n, vs, c; auto.
    - intros (p & n & vs & c & Hk & Hp & Ec & ->).
      exists (p, (n, vs)); split; [exact Hk | cbn beta iota].
      apply C.PackageSet.mem_spec in Hp; rewrite Hp, Ec; left; reflexivity.
  Qed.

  Lemma mem_encode_tagPkg : forall I K Pi S_X p,
      Reduced.PackageSet.In (S.tagPkg p) (encode I K Pi S_X) <->
      C.PackageSet.In p (X.encode I S_X).
  Proof.
    intros I K Pi S_X p; rewrite mem_encode; split.
    - intros [(p' & Hp' & E) | (p' & n & vs & c & _ & _ & _ & E)].
      + apply S.tagPkg_injective in E; subst p'; exact Hp'.
      + destruct (tagPkg_not_selector _ _ _ _ E).
    - intro Hp; left; exists p; auto.
  Qed.

  Lemma restrict_resolution : forall I K Pi S,
      Reduced.IsResolution (reduce I K Pi) S ->
      C.IsResolution (X.reduce I) (S.restrict S).
  Proof.
    intros I K Pi S Hres.
    apply S.restrict_resolution.
    - intros p Hp; apply (Reduced.res_subset _ _ Hres) in Hp.
      apply mem_reduceReal in Hp.
      destruct Hp as [(p' & Hp' & E) | (p' & n & vs & w & _ & _ & E)].
      + apply S.tagPkg_injective in E; subst p'; exact Hp'.
      + destruct (tagPkg_not_selector _ _ _ _ E).
    - exact (Reduced.res_root_mem _ _ Hres).
    - intros p n vs Hp Hd.
      apply (Reduced.res_dep_closure _ _ Hres _ Hp).
      apply mem_reduceDeps; left; exists (p, (n, vs)); auto.
    - exact (Reduced.res_version_unique _ _ Hres).
  Qed.

  Theorem crossing_soundness : forall I K Pi S,
      X.SoundnessHyp I ->
      Reduced.IsResolution (reduce I K Pi) S ->
      IsResolution I K Pi (decode I S).
  Proof.
    intros I K Pi S HX Hres.
    pose proof (restrict_resolution _ _ _ _ Hres) as H1.
    split; [exact (X.soundness _ _ HX H1) |].
    intros p n vs Hk Hp.
    apply (RX.decoded _ _ _ H1), S.mem_restrict in Hp.
    assert (Hd : Reduced.DependencyRel.In
              (S.tagPkg (RX.rep I p),
               (Selector n vs, selectorVersions I Pi n vs))
              (Reduced.inst_deps (reduce I K Pi)))
      by (apply mem_reduceDeps; right; left; exists p, n, vs; auto).
    destruct (Reduced.res_dep_closure _ _ Hres _ Hp _ _ Hd)
      as [w [Hw HwS]].
    pose proof Hw as Hw'; apply mem_selectorVersions in Hw'.
    destruct Hw' as (q & v & Hq & Hv & ->).
    destruct (RX.rep I q) as [m u] eqn:Erq.
    assert (Hd' : Reduced.DependencyRel.In
              ((Selector n vs, Provider (m, u) v),
               (TN.tag m, Reduced.VSet.singleton (TV.tag u)))
              (Reduced.inst_deps (reduce I K Pi)))
      by (apply mem_reduceDeps; right; right;
          exists p, n, vs, m, u, v; auto).
    destruct (Reduced.res_dep_closure _ _ Hres _ HwS _ _ Hd')
      as [w' [Hw'' Hw'S]].
    apply Reduced.VSet.singleton_spec in Hw''; rewrite Hw'' in Hw'S.
    exists q, v; split; [| split; [exact Hv | exact Hq]].
    apply (RX.decoded _ _ _ H1), S.mem_restrict; rewrite Erq; exact Hw'S.
  Qed.

  Theorem crossing_completeness : forall I K Pi S_X,
      X.CompletenessHyp I ->
      IsResolution I K Pi S_X ->
      Reduced.IsResolution (reduce I K Pi) (encode I K Pi S_X).
  Proof.
    intros I K Pi S_X HX [HSX HK].
    pose proof (X.completeness _ _ HX HSX) as E.
    constructor.
    - intros x Hx; apply mem_encode in Hx; apply mem_reduceReal.
      destruct Hx as [(p & Hp & ->) | (p & n & vs & c & Hk & _ & Ec & ->)].
      + left; exists p; split; [exact (C.res_subset _ _ E _ Hp) |
          reflexivity].
      + right; exists p, n, vs, c; split; [exact Hk |];
          split; [| reflexivity].
        destruct (chooseSelector_some _ _ _ _ _ _ Ec)
          as (q & v & -> & Hq & Hv & _).
        apply mem_selectorVersions; exists q, v; auto.
    - apply mem_encode_tagPkg; exact (C.res_root_mem _ _ E).
    - intros x Hx m vs' Hd; apply mem_reduceDeps in Hd.
      destruct Hd as [(e & He & Ed) | [(p & n & vs & Hk & Ed)
                     | (p & n & vs & m0 & u & v & Hk & Hw & Ed)]].
      + apply (S.tagDeps_closure _ _ _ E (mem_encode_tagPkg I K Pi S_X)
                 _ _ _ Hx).
        rewrite Ed; apply S.mem_tagDeps; exists e; auto.
      + injection Ed as -> -> ->.
        apply mem_encode_tagPkg in Hx.
        pose proof (proj2 (RX.encoded _ _ _ HSX) Hx) as Hp.
        destruct (HK _ _ _ Hk Hp) as (q & v & Hq & Hv & HPi).
        apply (RX.encoded _ _ _ HSX) in Hq.
        destruct (chooseSelector_defined _ _ _ _ _ _ _ HPi Hv Hq) as [c Ec].
        exists c; split.
        * destruct (chooseSelector_some _ _ _ _ _ _ Ec)
            as (q' & v' & -> & Hq' & Hv' & _).
          apply mem_selectorVersions; exists q', v'; auto.
        * apply mem_encode; right; exists p, n, vs, c.
          split; [exact Hk |]; split; [exact Hx |].
          split; [exact Ec | reflexivity].
      + injection Ed as -> -> ->.
        apply mem_encode in Hx.
        destruct Hx as [(p' & _ & E') | (p' & n' & vs'' & c & _ & _ & Ec & E')].
        * destruct (tagPkg_not_selector _ _ _ _ (eq_sym E')).
        * injection E' as _ _ <-.
          destruct (chooseSelector_some _ _ _ _ _ _ Ec)
            as (q & v' & Eq & _ & _ & HqE).
          unfold Provider in Eq; injection Eq as Erq _.
          exists (TV.tag u); split;
            [apply Reduced.VSet.singleton_spec; reflexivity |].
          apply (mem_encode_tagPkg I K Pi S_X (m0, u)).
          rewrite Erq; exact HqE.
    - intros n v v' Hv Hv'; apply mem_encode in Hv, Hv'.
      destruct Hv as [([a x] & Ha & Ea)
                     | (p1 & n1 & vs1 & c1 & _ & _ & E1 & Ea)];
        destruct Hv' as [([b y] & Hb & Eb)
                        | (p2 & n2 & vs2 & c2 & _ & _ & E2 & Eb)];
        cbn [S.tagPkg] in Ea, Eb; unfold Selector in Ea, Eb.
      + injection Ea as -> ->; injection Eb as <- ->.
        f_equal; exact (C.res_version_unique _ _ E _ _ _ Ha Hb).
      + injection Ea as -> ->; discriminate Eb.
      + injection Ea as -> ->; discriminate Eb.
      + injection Ea as -> ->; injection Eb as En En' ->.
        subst n2 vs2; rewrite E1 in E2; injection E2 as ->; reflexivity.
  Qed.

  Lemma restrict_encode : forall I K Pi S_X,
      S.restrict (encode I K Pi S_X) = X.encode I S_X.
  Proof.
    intros I K Pi S_X; apply C.PackageSet.ext; intro p.
    rewrite S.mem_restrict; apply mem_encode_tagPkg.
  Qed.

  Theorem crossing_retraction : forall I K Pi S_X,
      X.decode I (X.encode I S_X) = S_X ->
      decode I (encode I K Pi S_X) = S_X.
  Proof.
    intros I K Pi S_X H; unfold decode; rewrite restrict_encode; exact H.
  Qed.
End Crossing.
