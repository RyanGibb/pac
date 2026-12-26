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
      dom (X.decode I S) p <-> C.PackageSet.In (rep I p) S.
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

Module Crossing (N1 V1 : UsualOrderedType) (C1 : CoreOf N1 V1)
    (X : Signatures.Reduction C1.AsCalculus) (RX : Representative N1 V1 C1 X)
    (N2 V2 : UsualOrderedType) (C2 : CoreOf N2 V2)
    (Y : Signatures.Reduction C2.AsCalculus) (RY : Representative N2 V2 C2 Y).
  Module N := SumUOT N1 N2.
  Module V := SumUOT V1 V2.
  Module C := Core N V.

  Module Side (Ni Vi : UsualOrderedType) (Ci : CoreOf Ni Vi)
      (TN : Tag Ni N) (TV : Tag Vi V).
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
  End Side.

  Module TN1 := TagL N1 N2 N.
  Module TV1 := TagL V1 V2 V.
  Module TN2 := TagR N1 N2 N.
  Module TV2 := TagR V1 V2 V.
  Module S1 := Side N1 V1 C1 TN1 TV1.
  Module S2 := Side N2 V2 C2 TN2 TV2.

  Lemma tagPkg_disjoint : forall p q, S1.tagPkg p <> S2.tagPkg q.
  Proof. intros [n v] [m u]; discriminate. Qed.

  Definition IsCrossingResolution (I_X : X.Inst) (I_Y : Y.Inst)
      (K : list (RX.Package * RY.Package)) (S_X : X.Resolution)
      (S_Y : Y.Resolution) : Prop :=
    X.IsResolution I_X S_X /\ Y.IsResolution I_Y S_Y /\
    forall p q, List.In (p, q) K -> RX.dom S_X p -> RY.dom S_Y q.

  Definition crossingDep (p : C1.Package.t) (q : C2.Package.t) :
      C.DependencyElt.t :=
    let '(m, u) := q in
    (S1.tagPkg p, (TN2.tag m, C.VSet.singleton (TV2.tag u))).

  Definition crossingDeps (I_X : X.Inst) (I_Y : Y.Inst)
      (K : list (RX.Package * RY.Package)) : C.DependencyRel.t :=
    C.DependencyRel.ofList
      (crossingDep (C1.inst_root (X.reduce I_X)) (C2.inst_root (Y.reduce I_Y))
       :: List.map (fun '(p, q) => crossingDep (RX.rep I_X p) (RY.rep I_Y q))
            K).

  Definition combine (I_X : X.Inst) (I_Y : Y.Inst)
      (K : list (RX.Package * RY.Package)) : C.Inst :=
    C.MkInst
      (C.PackageSet.union (S1.tagReal (C1.inst_real (X.reduce I_X)))
         (S2.tagReal (C2.inst_real (Y.reduce I_Y))))
      (C.DependencyRel.union (S1.tagDeps (C1.inst_deps (X.reduce I_X)))
         (C.DependencyRel.union (S2.tagDeps (C2.inst_deps (Y.reduce I_Y)))
            (crossingDeps I_X I_Y K)))
      (S1.tagPkg (C1.inst_root (X.reduce I_X))).

  Lemma mem_crossingDeps : forall I_X I_Y K d,
      C.DependencyRel.In d (crossingDeps I_X I_Y K) <->
      d = crossingDep (C1.inst_root (X.reduce I_X))
            (C2.inst_root (Y.reduce I_Y)) \/
      exists p q, List.In (p, q) K /\
        d = crossingDep (RX.rep I_X p) (RY.rep I_Y q).
  Proof.
    intros I_X I_Y K d; unfold crossingDeps.
    rewrite C.DependencyRel.mem_ofList; cbn [List.In].
    rewrite List.in_map_iff; split.
    - intros [<- | [[p q] [<- Hpq]]]; [left; reflexivity |].
      right; exists p, q; split; [exact Hpq | reflexivity].
    - intros [-> | [p [q [Hpq ->]]]]; [left; reflexivity |].
      right; exists (p, q); split; [reflexivity | exact Hpq].
  Qed.

  Lemma crossingDep_fst : forall p q,
      fst (crossingDep p q) = S1.tagPkg p.
  Proof. intros p [m u]; reflexivity. Qed.

  Lemma combine_closure_cross : forall I_X I_Y K S p m u,
      C.IsResolution (combine I_X I_Y K) S ->
      C.DependencyRel.In (crossingDep p (m, u)) (crossingDeps I_X I_Y K) ->
      C.PackageSet.In (S1.tagPkg p) S ->
      C.PackageSet.In (S2.tagPkg (m, u)) S.
  Proof.
    intros I_X I_Y K S p m u Hres Hd Hp.
    assert (Hd' : C.DependencyRel.In
              (S1.tagPkg p, (TN2.tag m, C.VSet.singleton (TV2.tag u)))
              (C.inst_deps (combine I_X I_Y K))).
    { cbn [combine C.inst_deps].
      apply C.DependencyRel.union_spec; right.
      apply C.DependencyRel.union_spec; right; exact Hd. }
    destruct (C.res_dep_closure _ _ Hres _ Hp _ _ Hd') as [v [Hv HS]].
    apply C.VSet.singleton_spec in Hv; rewrite Hv in HS; exact HS.
  Qed.

  Lemma restrict1_resolution : forall I_X I_Y K S,
      C.IsResolution (combine I_X I_Y K) S ->
      C1.IsResolution (X.reduce I_X) (S1.restrict S).
  Proof.
    intros I_X I_Y K S Hres.
    apply S1.restrict_resolution.
    - intros p Hp; apply (C.res_subset _ _ Hres) in Hp.
      cbn [combine C.inst_real] in Hp.
      apply C.PackageSet.union_spec in Hp; destruct Hp as [Hp | Hp].
      + apply S1.mem_tagReal_tagPkg in Hp; exact Hp.
      + apply S2.mem_tagReal in Hp; destruct Hp as [q [_ E]].
        destruct (tagPkg_disjoint _ _ E).
    - exact (C.res_root_mem _ _ Hres).
    - intros p n vs Hp Hd.
      apply (C.res_dep_closure _ _ Hres _ Hp).
      cbn [combine C.inst_deps].
      apply C.DependencyRel.union_spec; left.
      apply S1.mem_tagDeps; exists (p, (n, vs)); split;
        [exact Hd | reflexivity].
    - exact (C.res_version_unique _ _ Hres).
  Qed.

  Lemma restrict2_resolution : forall I_X I_Y K S,
      C.IsResolution (combine I_X I_Y K) S ->
      C2.IsResolution (Y.reduce I_Y) (S2.restrict S).
  Proof.
    intros I_X I_Y K S Hres.
    apply S2.restrict_resolution.
    - intros q Hq; apply (C.res_subset _ _ Hres) in Hq.
      cbn [combine C.inst_real] in Hq.
      apply C.PackageSet.union_spec in Hq; destruct Hq as [Hq | Hq].
      + apply S1.mem_tagReal in Hq; destruct Hq as [p [_ E]].
        destruct (tagPkg_disjoint _ _ (eq_sym E)).
      + apply S2.mem_tagReal_tagPkg in Hq; exact Hq.
    - destruct (C2.inst_root (Y.reduce I_Y)) as [m u] eqn:Er.
      apply (combine_closure_cross I_X I_Y K S
               (C1.inst_root (X.reduce I_X)) m u Hres);
        [| exact (C.res_root_mem _ _ Hres)].
      apply mem_crossingDeps; left; rewrite Er; reflexivity.
    - intros q n vs Hq Hd.
      apply (C.res_dep_closure _ _ Hres _ Hq).
      cbn [combine C.inst_deps].
      apply C.DependencyRel.union_spec; right.
      apply C.DependencyRel.union_spec; left.
      apply S2.mem_tagDeps; exists (q, (n, vs)); split;
        [exact Hd | reflexivity].
    - exact (C.res_version_unique _ _ Hres).
  Qed.

  Theorem crossing_soundness : forall I_X I_Y K S,
      X.SoundnessHyp I_X -> Y.SoundnessHyp I_Y ->
      C.IsResolution (combine I_X I_Y K) S ->
      IsCrossingResolution I_X I_Y K (X.decode I_X (S1.restrict S))
        (Y.decode I_Y (S2.restrict S)).
  Proof.
    intros I_X I_Y K S HX HY Hres.
    pose proof (restrict1_resolution _ _ _ _ Hres) as H1.
    pose proof (restrict2_resolution _ _ _ _ Hres) as H2.
    split; [exact (X.soundness _ _ HX H1) |].
    split; [exact (Y.soundness _ _ HY H2) |].
    intros p q Hpq Hp.
    apply (RX.decoded _ _ _ H1), S1.mem_restrict in Hp.
    apply (RY.decoded _ _ _ H2), S2.mem_restrict.
    destruct (RY.rep I_Y q) as [m u] eqn:Erq.
    apply (combine_closure_cross I_X I_Y K S (RX.rep I_X p) m u Hres);
      [| exact Hp].
    apply mem_crossingDeps; right; exists p, q; split;
      [exact Hpq | rewrite Erq; reflexivity].
  Qed.

  Definition encodeBoth (I_X : X.Inst) (I_Y : Y.Inst) (S_X : X.Resolution)
      (S_Y : Y.Resolution) : C.PackageSet.t :=
    C.PackageSet.union (S1.tagReal (X.encode I_X S_X))
      (S2.tagReal (Y.encode I_Y S_Y)).

  Lemma mem_encodeBoth1 : forall I_X I_Y S_X S_Y p,
      C.PackageSet.In (S1.tagPkg p) (encodeBoth I_X I_Y S_X S_Y) <->
      C1.PackageSet.In p (X.encode I_X S_X).
  Proof.
    intros I_X I_Y S_X S_Y p; unfold encodeBoth.
    rewrite C.PackageSet.union_spec, S1.mem_tagReal_tagPkg, S2.mem_tagReal.
    split; [| intro H; left; exact H].
    intros [H | [q [_ E]]]; [exact H | destruct (tagPkg_disjoint _ _ E)].
  Qed.

  Lemma mem_encodeBoth2 : forall I_X I_Y S_X S_Y q,
      C.PackageSet.In (S2.tagPkg q) (encodeBoth I_X I_Y S_X S_Y) <->
      C2.PackageSet.In q (Y.encode I_Y S_Y).
  Proof.
    intros I_X I_Y S_X S_Y q; unfold encodeBoth.
    rewrite C.PackageSet.union_spec, S2.mem_tagReal_tagPkg, S1.mem_tagReal.
    split; [| intro H; right; exact H].
    intros [[p [_ E]] | H]; [destruct (tagPkg_disjoint _ _ (eq_sym E)) |
      exact H].
  Qed.

  Theorem crossing_completeness : forall I_X I_Y K S_X S_Y,
      X.CompletenessHyp I_X -> Y.CompletenessHyp I_Y ->
      IsCrossingResolution I_X I_Y K S_X S_Y ->
      C.IsResolution (combine I_X I_Y K) (encodeBoth I_X I_Y S_X S_Y).
  Proof.
    intros I_X I_Y K S_X S_Y HX HY [HSX [HSY HK]].
    pose proof (X.completeness _ _ HX HSX) as E1.
    pose proof (Y.completeness _ _ HY HSY) as E2.
    constructor.
    - intros p Hp; unfold encodeBoth in Hp; cbn [combine C.inst_real].
      apply C.PackageSet.union_spec in Hp; apply C.PackageSet.union_spec.
      destruct Hp as [Hp | Hp]; [left | right].
      + apply S1.mem_tagReal in Hp; destruct Hp as [p' [Hp' ->]].
        apply S1.mem_tagReal_tagPkg; exact (C1.res_subset _ _ E1 _ Hp').
      + apply S2.mem_tagReal in Hp; destruct Hp as [q' [Hq' ->]].
        apply S2.mem_tagReal_tagPkg; exact (C2.res_subset _ _ E2 _ Hq').
    - cbn [combine C.inst_root]; apply mem_encodeBoth1.
      exact (C1.res_root_mem _ _ E1).
    - intros p Hp n vs Hd; cbn [combine C.inst_deps] in Hd.
      apply C.DependencyRel.union_spec in Hd; destruct Hd as [Hd | Hd].
      + apply S1.mem_tagDeps in Hd; destruct Hd as [[p' [n' vs']] [Hd E]].
        cbn [S1.tagDep] in E; injection E as -> -> ->.
        apply mem_encodeBoth1 in Hp.
        destruct (C1.res_dep_closure _ _ E1 _ Hp _ _ Hd) as [v [Hv HS]].
        exists (TV1.tag v); split;
          [apply S1.mem_tagVS; exists v; split; [exact Hv | reflexivity] |].
        exact (proj2 (mem_encodeBoth1 _ _ _ _ (n', v)) HS).
      + apply C.DependencyRel.union_spec in Hd; destruct Hd as [Hd | Hd].
        * apply S2.mem_tagDeps in Hd; destruct Hd as [[q' [n' vs']] [Hd E]].
          cbn [S2.tagDep] in E; injection E as -> -> ->.
          apply mem_encodeBoth2 in Hp.
          destruct (C2.res_dep_closure _ _ E2 _ Hp _ _ Hd) as [v [Hv HS]].
          exists (TV2.tag v); split;
            [apply S2.mem_tagVS; exists v; split; [exact Hv | reflexivity] |].
          exact (proj2 (mem_encodeBoth2 _ _ _ _ (n', v)) HS).
        * assert (Hq : exists p0 q0, (p, (n, vs)) = crossingDep p0 q0 /\
                    C2.PackageSet.In q0 (Y.encode I_Y S_Y)).
          { apply mem_crossingDeps in Hd.
            destruct Hd as [Hd | [p0 [q0 [Hpq Hd]]]].
            - exists (C1.inst_root (X.reduce I_X)),
                (C2.inst_root (Y.reduce I_Y)).
              split; [exact Hd | exact (C2.res_root_mem _ _ E2)].
            - exists (RX.rep I_X p0), (RY.rep I_Y q0); split; [exact Hd |].
              apply (RY.encoded _ _ _ HSY), (HK p0 q0 Hpq).
              apply (RX.encoded _ _ _ HSX), (mem_encodeBoth1 I_X I_Y _ S_Y).
              pose proof (f_equal fst Hd) as E; rewrite crossingDep_fst in E.
              cbn [fst] in E; rewrite <- E; exact Hp. }
          destruct Hq as [p0 [[m u] [Ed Hq]]].
          cbn [crossingDep] in Ed; injection Ed as _ -> ->.
          exists (TV2.tag u); split;
            [apply C.VSet.singleton_spec; reflexivity |].
          exact (proj2 (mem_encodeBoth2 _ _ _ _ (m, u)) Hq).
    - intros n v v' Hv Hv'; unfold encodeBoth in Hv, Hv'.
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

  Lemma restrict_encodeBoth : forall I_X I_Y S_X S_Y,
      S1.restrict (encodeBoth I_X I_Y S_X S_Y) = X.encode I_X S_X /\
      S2.restrict (encodeBoth I_X I_Y S_X S_Y) = Y.encode I_Y S_Y.
  Proof.
    intros I_X I_Y S_X S_Y; split;
      [apply C1.PackageSet.ext; intro p; rewrite S1.mem_restrict;
       apply mem_encodeBoth1
      | apply C2.PackageSet.ext; intro q; rewrite S2.mem_restrict;
       apply mem_encodeBoth2].
  Qed.
End Crossing.
