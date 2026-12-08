From Stdlib Require Import Orders OrdersEx List Bool PeanoNat MSets.
From PackageCalculus Require Import Prelude Core Virtual.
From PackageCalculus Require Signatures.
Import ListNotations.

(* The carrying variant, for Virtual.  The lift goes into Virtual over the
   reduction's own names and versions, so every core package is a package
   of W as it is.  Decode and encode are the reduction's own on the
   original part of the lift's instance, and the identity on everything
   it carries. *)
Module CarryVirtual (N V : UsualOrderedType).
  Module Vt := Virtual N V.
  Import Vt.Reduction.
  Module C := Vt.Reduction.Reduced.
  Module W := Virtual NameOT VersionOT.
  Module PEqb := UOTEqb Vt.Package.

  Definition toCore (p : W.Package.t) : C.Package.t := p.
  Definition fromCore (q : C.Package.t) : W.Package.t := q.

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
  Proof. reflexivity. Qed.

  Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
  Proof. reflexivity. Qed.

  (* An instance of Virtual, read in the wider names. *)
  Definition embedPkgW (p : Vt.Package.t) : W.Package.t :=
    (Name.Orig (fst p), Version.Orig (snd p)).

  Definition embedTop (v : Vt.VTop) : W.VTop :=
    match v with
    | Vt.VTVal u => W.VTVal (Version.Orig u)
    | Vt.VTTop => W.VTTop
    end.

  Module SOsw := SetOps Vt.Package W.Package Vt.PackageSet W.PackageSet.
  Module SOvw := SetOps V VersionOT Vt.VSet W.VSet.
  Module SOdw := SetOps Vt.Source.DependencyElt W.Source.DependencyElt
    Vt.Source.DependencyRel W.Source.DependencyRel.
  Module SOpw := SetOps Vt.ProvidesElt W.ProvidesElt Vt.ProvidesRel
    W.ProvidesRel.
  Module SOrw := SetOps Vt.ProviderElt W.ProviderElt Vt.ProviderRel
    W.ProviderRel.

  Definition embedSW (S : Vt.PackageSet.t) : W.PackageSet.t :=
    SOsw.map embedPkgW S.
  Definition embedVSW (vs : Vt.VSet.t) : W.VSet.t := SOvw.map Version.Orig vs.
  Definition embedDepsW (D : Vt.Source.DependencyRel.t) :
      W.Source.DependencyRel.t :=
    SOdw.map (fun '(p, (n, vs)) => (embedPkgW p, (Name.Orig n, embedVSW vs)))
      D.
  Definition embedProvW (Pi : Vt.ProvidesRel.t) : W.ProvidesRel.t :=
    SOpw.map (fun '(q, (n, v)) => (embedPkgW q, (Name.Orig n, embedTop v)))
      Pi.
  Definition embedRhoW (rho : Vt.ProviderRel.t) : W.ProviderRel.t :=
    SOrw.map (fun '(q, (n, p)) => (embedPkgW q, (Name.Orig n, embedPkgW p)))
      rho.

  Definition embedW (I : Vt.Inst) : W.Inst :=
    W.MkInst (embedSW (Vt.inst_real I)) (embedDepsW (Vt.inst_deps I))
      (embedProvW (Vt.inst_prov I)) (embedPkgW (Vt.inst_root I)).

  (* The original part of an instance of W, read back as Virtual over N
     and V: what the reduction's encode and decode act on. *)
  Module SOws := SetOps W.Package Vt.Package W.PackageSet Vt.PackageSet.
  Module SOwv := SetOps VersionOT V W.VSet Vt.VSet.
  Module SOwd := SetOps W.Source.DependencyElt Vt.Source.DependencyElt
    W.Source.DependencyRel Vt.Source.DependencyRel.
  Module SOwp := SetOps W.ProvidesElt Vt.ProvidesElt W.ProvidesRel
    Vt.ProvidesRel.
  Module SOwr := SetOps W.ProviderElt Vt.ProviderElt W.ProviderRel
    Vt.ProviderRel.

  Definition backS (S : W.PackageSet.t) : Vt.PackageSet.t :=
    SOws.filterMap tryInvPkg S.

  Definition backVS (ws : W.VSet.t) : Vt.VSet.t :=
    SOwv.filterMap (fun w =>
        match w with Version.Orig u => Some u | _ => None end) ws.

  Definition backTop (v : W.VTop) : option Vt.VTop :=
    match v with
    | W.VTVal (Version.Orig u) => Some (Vt.VTVal u)
    | W.VTTop => Some Vt.VTTop
    | _ => None
    end.

  Definition backDeps (D : W.Source.DependencyRel.t) :
      Vt.Source.DependencyRel.t :=
    SOwd.filterMap (fun '(p, (n, ws)) =>
        match tryInvPkg p, n with
        | Some p', Name.Orig m => Some (p', (m, backVS ws))
        | _, _ => None
        end) D.

  Definition backProv (Pi : W.ProvidesRel.t) : Vt.ProvidesRel.t :=
    SOwp.filterMap (fun '(q, (n, v)) =>
        match tryInvPkg q, n, backTop v with
        | Some q', Name.Orig m, Some v' => Some (q', (m, v'))
        | _, _, _ => None
        end) Pi.

  Definition backRho (rho : W.ProviderRel.t) : Vt.ProviderRel.t :=
    SOwr.filterMap (fun '(q, (n, p)) =>
        match tryInvPkg q, n, tryInvPkg p with
        | Some q', Name.Orig m, Some p' => Some (q', (m, p'))
        | _, _, _ => None
        end) rho.

  (* The parts of the reduction's encode and decode that read the
     instance: the selector packages chosen, and the providers read back
     from them. *)
  Definition selectorsOf (D : Vt.Source.DependencyRel.t)
      (Pi : Vt.ProvidesRel.t) (S : Vt.PackageSet.t) (rho : Vt.ProviderRel.t) :
      C.PackageSet.t :=
    SOdp.filterMap (fun '(p, (n, vs)) =>
        if andb (Vt.PackageSet.mem p S) (provb Pi n vs)
        then Some (Name.Selector p n, chooseSelector S rho Pi p n vs)
        else None) D.

  Definition providersOf (D : Vt.Source.DependencyRel.t)
      (Pi : Vt.ProvidesRel.t) (S : C.PackageSet.t) : Vt.ProviderRel.t :=
    SOdr.unionMap (fun '(p, (n, vs)) => rhoBlock Pi S p n vs) D.

  Module SOe := SetOps W.Package C.Package W.PackageSet C.PackageSet.

  (* The reduction's encode on J's original part: a chosen package with a
     provided dependency brings its selector.  Every chosen package maps
     to itself. *)
  Definition encodeW (J : W.Inst) (S : W.PackageSet.t)
      (rho : W.ProviderRel.t) : C.PackageSet.t :=
    C.PackageSet.union (SOe.map toCore S)
      (selectorsOf (backDeps (W.inst_deps J)) (backProv (W.inst_prov J))
         (backS S) (backRho rho)).

  (* A selector the lift recognises: J's original part has the provided
     dependency the reduction makes it from. *)
  Definition recognised (J : W.Inst) (p : Vt.Package.t) (n : N.t) : bool :=
    Vt.Source.DependencyRel.exists_ (fun '(p', (n', vs)) =>
        PEqb.eqb p' p && NEqb.eqb n' n &&
        provb (backProv (W.inst_prov J)) n vs)
      (backDeps (W.inst_deps J)).

  Module SOd' := SetOps C.Package W.Package C.PackageSet W.PackageSet.

  (* The reduction's decode drops the recognised selector packages and
     reads the providers off them; every other core package maps to
     itself. *)
  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) :
      W.PackageSet.t * W.ProviderRel.t :=
    (SOd'.filterMap (fun q =>
         match q with
         | (Name.Selector p n, _) =>
             if recognised J p n then None else Some (fromCore q)
         | _ => Some (fromCore q)
         end) S',
     embedRhoW (providersOf (backDeps (W.inst_deps J))
                  (backProv (W.inst_prov J)) S')).

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S rho, W.IsResolution J S rho ->
      C.IsResolution I' (encodeW J S rho).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' ->
      W.IsResolution J (fst (decodeW J S')) (snd (decodeW J S')).

  Definition Liftable (x : Vt.AsLift.LiftInput) (I' : C.Inst) : Prop :=
    exists J, W.inst_root J = embedPkgW x /\ Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : Vt.AsLift.LiftInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, Vt.AsLift.RoundTripHyp I ->
        lift (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I) =
        embedW (Vt.AsLift.normalForm I).

    Parameter StructuralHyp : Vt.AsLift.LiftInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        Vt.AsReduction.SoundnessHyp I -> Vt.AsReduction.CompletenessHyp I ->
        Vt.AsLift.RoundTripHyp I ->
        StructuralHyp (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I).

    Parameter lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
  End IsCarryingLift.

  (* The codec on the reduction's output. *)

  Lemma coreResolution_selectorsOf : forall I S rho,
      coreResolution I S rho =
      C.PackageSet.union (embedSet S)
        (selectorsOf (Vt.inst_deps I) (Vt.inst_prov I) S rho).
  Proof. reflexivity. Qed.

  Lemma providers_providersOf : forall I S,
      providers I S = providersOf (Vt.inst_deps I) (Vt.inst_prov I) S.
  Proof. reflexivity. Qed.

  Lemma tryInvPkg_embedW : forall p, tryInvPkg (embedPkgW p) = Some p.
  Proof. intros [n v]; reflexivity. Qed.

  Lemma embedPkgW_embedPkg : forall p, embedPkgW p = embedPkg p.
  Proof. intros [n v]; reflexivity. Qed.

  Lemma mem_backVS : forall ws u,
      Vt.VSet.In u (backVS ws) <-> W.VSet.In (Version.Orig u) ws.
  Proof.
    intros ws u; unfold backVS; rewrite SOwv.mem_filterMap; split.
    - intros [[u0 | m w v] [H E]]; cbn beta iota in E; [| discriminate E].
      injection E as ->; exact H.
    - intro H; exists (Version.Orig u); split; [exact H | reflexivity].
  Qed.

  Lemma backVS_embed : forall vs, backVS (embedVSW vs) = vs.
  Proof.
    intro vs; apply Vt.VSet.ext; intro u; rewrite mem_backVS.
    unfold embedVSW; rewrite SOvw.mem_map; split.
    - intros [u0 [Hu E]]; injection E as E; subst; exact Hu.
    - intro Hu; exists u; split; [exact Hu | reflexivity].
  Qed.

  Lemma backTop_embed : forall v, backTop (embedTop v) = Some v.
  Proof. intros [u |]; reflexivity. Qed.

  Lemma backS_embed : forall S, backS (embedSW S) = S.
  Proof.
    intro S; apply Vt.PackageSet.ext; intro p.
    unfold backS, embedSW; rewrite SOws.mem_filterMap; split.
    - intros [q [Hq E]]; apply SOsw.mem_map in Hq.
      destruct Hq as [p0 [Hp0 ->]]; rewrite tryInvPkg_embedW in E.
      injection E as <-; exact Hp0.
    - intro Hp; exists (embedPkgW p); split; [| apply tryInvPkg_embedW].
      apply SOsw.mem_map; exists p; split; [exact Hp | reflexivity].
  Qed.

  Lemma backDeps_embed : forall D, backDeps (embedDepsW D) = D.
  Proof.
    intro D; apply Vt.Source.DependencyRel.ext; intros [p [n vs]].
    unfold backDeps, embedDepsW; rewrite SOwd.mem_filterMap; split.
    - intros [[p' [n' ws]] [Hin Hf]]; apply SOdw.mem_map in Hin.
      destruct Hin as [[p0 [n0 vs0]] [Hin E]]; cbn beta iota in E.
      injection E as E1 E2 E3; subst p' n' ws.
      cbn beta iota in Hf; rewrite tryInvPkg_embedW in Hf.
      injection Hf as E1 E2 E3; rewrite backVS_embed in E3; subst.
      exact Hin.
    - intro Hin; exists (embedPkgW p, (Name.Orig n, embedVSW vs)); split.
      + apply SOdw.mem_map; exists (p, (n, vs)); split;
          [exact Hin | reflexivity].
      + cbn beta iota; rewrite tryInvPkg_embedW, backVS_embed; reflexivity.
  Qed.

  Lemma backProv_embed : forall Pi, backProv (embedProvW Pi) = Pi.
  Proof.
    intro Pi; apply Vt.ProvidesRel.ext; intros [q [n v]].
    unfold backProv, embedProvW; rewrite SOwp.mem_filterMap; split.
    - intros [[q' [n' v']] [Hin Hf]]; apply SOpw.mem_map in Hin.
      destruct Hin as [[q0 [n0 v0]] [Hin E]]; cbn beta iota in E.
      injection E as E1 E2 E3; subst q' n' v'.
      cbn beta iota in Hf; rewrite tryInvPkg_embedW, backTop_embed in Hf.
      injection Hf as E1 E2 E3; subst; exact Hin.
    - intro Hin; exists (embedPkgW q, (Name.Orig n, embedTop v)); split.
      + apply SOpw.mem_map; exists (q, (n, v)); split;
          [exact Hin | reflexivity].
      + cbn beta iota; rewrite tryInvPkg_embedW, backTop_embed; reflexivity.
  Qed.

  Lemma backRho_embed : forall rho, backRho (embedRhoW rho) = rho.
  Proof.
    intro rho; apply Vt.ProviderRel.ext; intros [q [n p]].
    unfold backRho, embedRhoW; rewrite SOwr.mem_filterMap; split.
    - intros [[q' [n' p']] [Hin Hf]]; apply SOrw.mem_map in Hin.
      destruct Hin as [[q0 [n0 p0]] [Hin E]]; cbn beta iota in E.
      injection E as E1 E2 E3; subst q' n' p'.
      cbn beta iota in Hf; rewrite !tryInvPkg_embedW in Hf.
      injection Hf as E1 E2 E3; subst; exact Hin.
    - intro Hin; exists (embedPkgW q, (Name.Orig n, embedPkgW p)); split.
      + apply SOrw.mem_map; exists (q, (n, p)); split;
          [exact Hin | reflexivity].
      + cbn beta iota; rewrite !tryInvPkg_embedW; reflexivity.
  Qed.

  Lemma toCore_embedSW : forall S, SOe.map toCore (embedSW S) = embedSet S.
  Proof.
    intro S; apply C.PackageSet.ext; intro q; unfold embedSW, embedSet.
    rewrite SOe.mem_map, SOsp.mem_map; split.
    - intros [p [Hp ->]]; apply SOsw.mem_map in Hp.
      destruct Hp as [p0 [Hp0 ->]]; exists p0.
      split; [exact Hp0 | exact (embedPkgW_embedPkg p0)].
    - intros [p0 [Hp0 ->]]; exists (embedPkgW p0); split.
      + apply SOsw.mem_map; exists p0; split; [exact Hp0 | reflexivity].
      + symmetry; exact (embedPkgW_embedPkg p0).
  Qed.

  Lemma chooseSelector_normalForm : forall I S rho p n vs,
      Vt.PackageSet.Subset S (Vt.inst_real I) ->
      Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
      chooseSelector S rho
        (Lifting.restrictRead (Vt.inst_deps I) (Vt.inst_prov I)) p n
        (Lifting.restrictVS (Vt.inst_real I) (Vt.inst_prov I) n vs) =
      chooseSelector S rho (Vt.inst_prov I) p n vs.
  Proof.
    intros I S rho p n vs Hsub HD; unfold chooseSelector; cbv zeta.
    assert (E1 :
      rhoProvides S rho
        (Lifting.restrictRead (Vt.inst_deps I) (Vt.inst_prov I)) p n
        (Lifting.restrictVS (Vt.inst_real I) (Vt.inst_prov I) n vs) =
      rhoProvides S rho (Vt.inst_prov I) p n vs).
    { apply Vt.ProvidesRel.ext; intros [q [n' v]].
      rewrite !mem_rhoProvides; split.
      - intros (HP & HqS & -> & Hm & Hr).
        apply Lifting.mem_restrictRead in HP; destruct HP as [HP _].
        split; [exact HP |]; split; [exact HqS |]; split; [reflexivity |].
        split; [exact (Lifting.restrictVS_memTop _ _ _ _ _ Hm) | exact Hr].
      - intros (HP & HqS & -> & Hm & Hr).
        split;
          [apply Lifting.mem_restrictRead; split;
             [exact HP | exists p, vs; split; assumption] |].
        split; [exact HqS |]; split; [reflexivity |].
        split; [exact (Lifting.restrictVS_provided _ _ _ _ _ _ HP Hm)
               | exact Hr]. }
    assert (E2 :
      Vt.VSet.filter (fun u => Vt.PackageSet.mem (n, u) S)
        (Lifting.restrictVS (Vt.inst_real I) (Vt.inst_prov I) n vs) =
      Vt.VSet.filter (fun u => Vt.PackageSet.mem (n, u) S) vs).
    { apply Vt.VSet.ext; intro u; rewrite !Vt.VSet.filter_spec'; split.
      - intros [Hu Hm]; split;
          [exact (Lifting.restrictVS_subset _ _ _ _ _ Hu) | exact Hm].
      - intros [Hu Hm]; split; [| exact Hm].
        apply Lifting.restrictVS_real; [exact Hu |].
        apply Hsub; apply Vt.PackageSet.mem_spec; exact Hm. }
    rewrite E1, E2; reflexivity.
  Qed.

  Lemma coreResolution_normalForm : forall I S rho,
      Vt.PackageSet.Subset S (Vt.inst_real I) ->
      coreResolution (Lifting.normalForm I) S rho = coreResolution I S rho.
  Proof.
    intros I S rho Hsub; apply C.PackageSet.ext; intro q.
    rewrite !mem_coreResolution.
    cbn [Lifting.normalForm Vt.inst_deps Vt.inst_prov Vt.inst_real].
    split; intro H.
    - destruct H as [n v HS | p n vs HD HpS Hb]; [constructor; exact HS |].
      apply Lifting.mem_restrictProvided in HD.
      destruct HD as (vs0 & HD & ->).
      rewrite (chooseSelector_normalForm I S rho p n vs0 Hsub HD).
      apply CoreSelector; [exact HD | exact HpS |].
      exact (proj1 (Lifting.prov_restrict _ _ _ _ _ _ HD) Hb).
    - destruct H as [n v HS | p n vs HD HpS Hb]; [constructor; exact HS |].
      rewrite <- (chooseSelector_normalForm I S rho p n vs Hsub HD).
      apply CoreSelector;
        [apply Lifting.mem_restrictProvided; exists vs; auto | exact HpS |].
      exact (proj2 (Lifting.prov_restrict _ _ _ _ _ _ HD) Hb).
  Qed.

  Lemma providers_normalForm : forall I S,
      providers (Lifting.normalForm I) S = providers I S.
  Proof.
    intros I S; apply Vt.ProviderRel.ext; intros [[m w] [n p]].
    rewrite !mem_providers;
      cbn [Lifting.normalForm Vt.inst_deps Vt.inst_prov Vt.inst_real].
    split.
    - intros (vs & HD & v & Hm & HP & HpS & HsS).
      apply Lifting.mem_restrictProvided in HD.
      destruct HD as (vs0 & HD & ->).
      apply Lifting.mem_restrictRead in HP; destruct HP as [HP _].
      exists vs0; split; [exact HD |]; exists v.
      split; [exact (Lifting.restrictVS_memTop _ _ _ _ _ Hm) |].
      split; [exact HP |]; split; assumption.
    - intros (vs & HD & v & Hm & HP & HpS & HsS).
      exists (Lifting.restrictVS (Vt.inst_real I) (Vt.inst_prov I) n vs).
      split; [apply Lifting.mem_restrictProvided; exists vs; auto |].
      exists v;
        split; [exact (Lifting.restrictVS_provided _ _ _ _ _ _ HP Hm) |].
      split;
        [apply Lifting.mem_restrictRead; split;
           [exact HP | exists p, vs; split; assumption] |].
      split; assumption.
  Qed.

  (* Encode at the lift's instance on a reduction output is the
     reduction's at the normal form, and at I on every resolution's
     packages. *)
  Theorem encodeW_embedW_nf : forall I S rho,
      encodeW (embedW (Lifting.normalForm I)) (embedSW S) (embedRhoW rho) =
      coreResolution (Lifting.normalForm I) S rho.
  Proof.
    intros I S rho; unfold encodeW, embedW; cbn [W.inst_deps W.inst_prov].
    rewrite backDeps_embed, backProv_embed, backS_embed, backRho_embed,
      toCore_embedSW.
    reflexivity.
  Qed.

  Theorem encodeW_embedW : forall I S rho,
      Vt.PackageSet.Subset S (Vt.inst_real I) ->
      encodeW (embedW (Lifting.normalForm I)) (embedSW S) (embedRhoW rho) =
      coreResolution I S rho.
  Proof.
    intros I S rho Hsub; rewrite encodeW_embedW_nf.
    exact (coreResolution_normalForm I S rho Hsub).
  Qed.

  Lemma recognised_spec : forall J p n,
      recognised J p n = true <->
      exists vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) (backDeps (W.inst_deps J)) /\
        Prov (backProv (W.inst_prov J)) n vs.
  Proof.
    intros J p n; unfold recognised.
    rewrite Vt.Source.DependencyRel.exists_spec'; split.
    - intros [[p' [n' vs]] [Hin Hb]]; cbn beta iota in Hb.
      rewrite !andb_true_iff, PEqb.eqb_true_iff, NEqb.eqb_true_iff,
        provb_iff in Hb.
      destruct Hb as [[-> ->] Hb]; exists vs; split; assumption.
    - intros [vs [Hin Hb]]; exists (p, (n, vs)); split; [exact Hin |].
      cbn beta iota; rewrite PEqb.eqb_refl, NEqb.eqb_refl; cbn [andb].
      apply provb_iff; exact Hb.
  Qed.

  Lemma recognised_embedW_nf : forall I p n vs,
      Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
      Prov (Vt.inst_prov I) n vs ->
      recognised (embedW (Lifting.normalForm I)) p n = true.
  Proof.
    intros I p n vs HD Hb; apply recognised_spec.
    unfold embedW; cbn [W.inst_deps W.inst_prov].
    rewrite backDeps_embed, backProv_embed.
    cbn [Lifting.normalForm Vt.inst_deps Vt.inst_prov Vt.inst_real].
    exists (Lifting.restrictVS (Vt.inst_real I) (Vt.inst_prov I) n vs).
    split; [apply Lifting.mem_restrictProvided; exists vs; auto |].
    exact (proj2 (Lifting.prov_restrict _ _ _ _ _ _ HD) Hb).
  Qed.

  (* Decode at the lift's instance on a reduction output is the embedding
     of the reduction's decode at I, on every set of the output's
     packages. *)
  Theorem decodeW_embedW : forall I S',
      C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
      decodeW (embedW (Lifting.normalForm I)) S' =
      (embedSW (virtualResolution S'), embedRhoW (providers I S')).
  Proof.
    intros I S' Hsub; unfold decodeW; f_equal.
    - apply W.PackageSet.ext; intro p.
      rewrite SOd'.mem_filterMap; unfold embedSW; rewrite SOsw.mem_map.
      split.
      + intros [q [Hq Hf]].
        pose proof (Hsub _ Hq) as Hr; unfold reduce in Hr;
          cbn [C.inst_real] in Hr.
        apply mem_reduceReal in Hr.
        inversion Hr as [n v HR | p0 n vs m w v HD HP Hm
                        | p0 n vs u HD Hb Hu HR]; subst;
          cbn beta iota in Hf.
        * injection Hf as <-; exists (n, v); split; [| reflexivity].
          apply mem_virtualResolution; exact Hq.
        * exfalso.
          assert (Hpr : Prov (Vt.inst_prov I) n vs)
            by (exists (m, w), v; split; assumption).
          rewrite (recognised_embedW_nf I p0 n vs HD Hpr) in Hf.
          discriminate Hf.
        * exfalso; rewrite (recognised_embedW_nf I p0 n vs HD Hb) in Hf.
          discriminate Hf.
      + intros [[n v] [Hp ->]]; apply mem_virtualResolution in Hp.
        exists (embedPkg (n, v)); split; [exact Hp | reflexivity].
    - unfold embedW; cbn [W.inst_deps W.inst_prov].
      rewrite backDeps_embed, backProv_embed, <- providers_providersOf,
        providers_normalForm.
      reflexivity.
  Qed.

  (* An instance's resolutions, read in the wider names, are resolutions
     of its embedding. *)
  Lemma embedPkgW_inj : forall p q, embedPkgW p = embedPkgW q -> p = q.
  Proof.
    intros [a b] [c d] E; unfold embedPkgW in E; cbn [fst snd] in E.
    injection E as -> ->; reflexivity.
  Qed.

  Theorem embedW_resolution : forall I S rho,
      Vt.IsResolution I S rho ->
      W.IsResolution (embedW I) (embedSW S) (embedRhoW rho).
  Proof.
    intros I S rho [Hsub Hroot Hclo Huniq Hps Hfun].
    unfold embedW; constructor;
      cbn [W.inst_real W.inst_deps W.inst_prov W.inst_root].
    - intros p Hp; unfold embedSW in *; apply SOsw.mem_map in Hp.
      destruct Hp as [p0 [Hp0 ->]]; apply SOsw.mem_map.
      exists p0; split; [exact (Hsub _ Hp0) | reflexivity].
    - unfold embedSW; apply SOsw.mem_map; exists (Vt.inst_root I); auto.
    - intros p Hp n' ws Hd; unfold embedSW in Hp; apply SOsw.mem_map in Hp.
      destruct Hp as [[a b] [Hp0 ->]].
      unfold embedDepsW in Hd; apply SOdw.mem_map in Hd.
      destruct Hd as [[[c d] [n vs]] [Hd E]]; cbn beta iota in E.
      unfold embedPkgW in E; cbn [fst snd] in E.
      injection E; intros; subst.
      destruct (Hclo _ Hp0 _ _ Hd)
        as [(u & Hu & HuS) | (m & w & HqS & v & Hm & HP & Hr)].
      + left; exists (Version.Orig u); split.
        * unfold embedVSW; apply SOvw.mem_map; exists u; auto.
        * unfold embedSW; apply SOsw.mem_map; exists (n, u); auto.
      + right; exists (Name.Orig m), (Version.Orig w); split;
          [unfold embedSW; apply SOsw.mem_map; exists (m, w); auto |].
        exists (embedTop v); split.
        * destruct v as [u |]; cbn [embedTop W.MemTop Vt.MemTop] in *;
            [| exact Logic.I].
          unfold embedVSW; apply SOvw.mem_map; exists u; auto.
        * split.
          -- unfold embedProvW; apply SOpw.mem_map.
             exists ((m, w), (n, v)); auto.
          -- unfold embedRhoW; apply SOrw.mem_map.
             exists ((m, w), (n, (c, d))); auto.
    - intros n' v1 v2 H1 H2; unfold embedSW in *.
      apply SOsw.mem_map in H1, H2.
      destruct H1 as [[a b] [H1 E1]]; destruct H2 as [[c d] [H2 E2]].
      unfold embedPkgW in E1, E2; cbn [fst snd] in E1, E2.
      injection E1 as -> ->; injection E2 as E ->; subst c.
      rewrite (Huniq _ _ _ H1 H2); reflexivity.
    - intros m w n' p Hr; unfold embedRhoW in Hr; apply SOrw.mem_map in Hr.
      destruct Hr as [[[m0 w0] [n0 [a b]]] [Hr E]]; cbn beta iota in E.
      unfold embedPkgW in E; cbn [fst snd] in E.
      injection E; intros; subst.
      destruct (Hps _ _ _ _ Hr) as [Hq Hp]; unfold embedSW; split;
        apply SOsw.mem_map; [exists (m0, w0) | exists (a, b)]; auto.
    - intros m w m' w' n' p H1 H2; unfold embedRhoW in H1, H2.
      apply SOrw.mem_map in H1, H2.
      destruct H1 as [[[m1 w1] [n1 [a1 b1]]] [H1 E1]].
      destruct H2 as [[[m2 w2] [n2 [a2 b2]]] [H2 E2]].
      cbn beta iota in E1, E2; unfold embedPkgW in E1, E2;
        cbn [fst snd] in E1, E2.
      injection E1; intros; subst m w n' p.
      injection E2; intros; subst.
      pose proof (Hfun _ _ _ _ _ _ H1 H2) as E; injection E; intros; subst.
      reflexivity.
  Qed.

  (* The lift.  Every edge into a package's own selector becomes the
     dependency the reduction made it from, and its provider versions
     become provides; its selector packages and their edges are dropped.
     This is done only when every part of the core instance has the
     shape the reduction produces; otherwise the lift carries the core
     instance as it is. *)
  Module VEqb := UOTEqb V.

  Definition origVS (ws : C.VSet.t) : Vt.VSet.t :=
    Lifting.SOtv.filterMap (fun w =>
        match w with Version.Orig u => Some u | _ => None end) ws.

  Module SOcp := SetOps VersionOT Vt.ProvidesElt C.VSet Vt.ProvidesRel.
  Definition provsOf (n : N.t) (ws : C.VSet.t) : Vt.ProvidesRel.t :=
    SOcp.filterMap (fun w =>
        match w with
        | Version.Provider m u v => Some ((m, u), (n, v))
        | _ => None
        end) ws.

  Definition liftProv (D' : C.DependencyRel.t) : Vt.ProvidesRel.t :=
    Lifting.SOlp.unionMap (fun e =>
        match e with
        | ((Name.Orig a, Version.Orig b), (Name.Selector p n, ws)) =>
            if PEqb.eqb p (a, b) then provsOf n ws
            else Vt.ProvidesRel.empty
        | _ => Vt.ProvidesRel.empty
        end) D'.

  Definition hasOwnb (D' : C.DependencyRel.t) (p : Vt.Package.t)
      (n : N.t) : bool :=
    C.DependencyRel.exists_ (fun '(q, (h, _)) =>
        match q, h with
        | (Name.Orig a, Version.Orig b), Name.Selector p' n' =>
            PEqb.eqb (a, b) p && PEqb.eqb p' p && NEqb.eqb n' n
        | _, _ => false
        end) D'.

  Definition droppedb (D' : C.DependencyRel.t) (q : C.Package.t) : bool :=
    match q with
    | (Name.Selector p n, _) => hasOwnb D' p n
    | _ => false
    end.

  Definition selTarget (n : N.t) (w : Version.t) : Vt.Package.t :=
    match w with
    | Version.Orig u => (n, u)
    | Version.Provider m u _ => (m, u)
    end.

  Definition cpeqb (a b : C.Package.t) : bool :=
    match C.Package.compare a b with Eq => true | _ => false end.
  Definition nameIsb (h : Name.t) (a : N.t) : bool :=
    match h with Name.Orig a' => NEqb.eqb a' a | _ => false end.
  Definition verIsb (w : Version.t) (b : V.t) : bool :=
    match w with Version.Orig b' => VEqb.eqb b' b | _ => false end.

  (* A selector package with the reduction's edges: each needs the
     package it selects, and one needs nothing else that is real. *)
  Definition selOKb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (s : C.Package.t) (t : Vt.Package.t) : bool :=
    C.DependencyRel.for_all (fun '(q, (h, ws)) =>
        negb (cpeqb q s) ||
        (nameIsb h (fst t) && C.VSet.mem (Version.Orig (snd t)) ws)) D' &&
    C.DependencyRel.exists_ (fun '(q, (h, ws)) =>
        cpeqb q s && nameIsb h (fst t) &&
        C.VSet.for_all (fun w =>
            negb (C.PackageSet.mem (Name.Orig (fst t), w) R') ||
            verIsb w (snd t)) ws) D'.

  (* An own selector edge offers what the dependency would in Virtual:
     every real provider and real version of n it admits there has its
     selector package, of the reduction's shape. *)
  Definition ownOKb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (Pi : Vt.ProvidesRel.t) (p : Vt.Package.t) (n : N.t)
      (ws : C.VSet.t) : bool :=
    Vt.ProvidesRel.for_all (fun '((m, u), (n', v)) =>
        negb (NEqb.eqb n' n && Vt.memTopb v (Lifting.liftVS ws) &&
              C.PackageSet.mem (embedPkg (m, u)) R') ||
        (C.VSet.mem (Version.Provider m u v) ws &&
         C.PackageSet.mem (Name.Selector p n, Version.Provider m u v) R'))
      Pi &&
    Vt.VSet.for_all (fun u =>
        negb (C.PackageSet.mem (embedPkg (n, u)) R') ||
        (C.VSet.mem (Version.Orig u) ws &&
         C.PackageSet.mem (Name.Selector p n, Version.Orig u) R'))
      (Lifting.liftVS ws) &&
    C.VSet.for_all (fun w =>
        negb (C.PackageSet.mem (Name.Selector p n, w) R') ||
        selOKb R' D' (Name.Selector p n, w) (selTarget n w)) ws.

  Definition hasProvb (ws : C.VSet.t) : bool :=
    C.VSet.exists_ (fun w =>
        match w with Version.Provider _ _ _ => true | _ => false end) ws.

  (* An edge into a selector name is its source's own, admits a provider,
     and, from a real source, offers what Virtual would.  An edge into an
     original name, from a package the lift keeps, is met by no provide:
     in Virtual a provide could meet it. *)
  Definition edgeOKb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (Pi : Vt.ProvidesRel.t) (e : C.DependencyElt.t) : bool :=
    match e with
    | (q, (Name.Selector p n, ws)) =>
        match q with
        | (Name.Orig a, Version.Orig b) => PEqb.eqb (a, b) p
        | _ => false
        end &&
        hasProvb ws &&
        (negb (C.PackageSet.mem (embedPkg p) R') || ownOKb R' D' Pi p n ws)
    | (q, (Name.Orig m, ws)) =>
        droppedb D' q || negb (provb Pi m (origVS ws))
    end.

  Definition recognisesb (I' : C.Inst) : bool :=
    C.DependencyRel.for_all
      (edgeOKb (C.inst_real I') (C.inst_deps I') (liftProv (C.inst_deps I')))
      (C.inst_deps I') &&
    negb (droppedb (C.inst_deps I') (C.inst_root I')).

  Module SOcv := SetOps VersionOT VersionOT C.VSet W.VSet.
  Definition cvW (ws : C.VSet.t) : W.VSet.t := SOcv.map (fun w => w) ws.

  Module SOcd := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.

  Definition carryEdge (e : C.DependencyElt.t) : W.Source.DependencyElt.t :=
    let '(q, (h, ws)) := e in (fromCore q, (h, cvW ws)).

  Definition liftDepsW (D' : C.DependencyRel.t) : W.Source.DependencyRel.t :=
    SOcd.filterMap (fun e =>
        match e with
        | ((Name.Orig a, Version.Orig b), (Name.Selector p n, ws)) =>
            if PEqb.eqb p (a, b)
            then Some (embedPkgW p,
                       (Name.Orig n, embedVSW (Lifting.liftVS ws)))
            else Some (carryEdge e)
        | (q, _) => if droppedb D' q then None else Some (carryEdge e)
        end) D'.

  Definition liftRec (I' : C.Inst) : W.Inst :=
    W.MkInst
      (SOd'.filterMap (fun q =>
          if droppedb (C.inst_deps I') q then None else Some (fromCore q))
         (C.inst_real I'))
      (liftDepsW (C.inst_deps I'))
      (embedProvW (liftProv (C.inst_deps I')))
      (fromCore (C.inst_root I')).

  Definition carryAll (I' : C.Inst) : W.Inst :=
    W.MkInst (SOd'.map fromCore (C.inst_real I'))
      (SOcd.map carryEdge (C.inst_deps I')) W.ProvidesRel.empty
      (fromCore (C.inst_root I')).

  Definition lift (_ : Vt.Package.t) (I' : C.Inst) : W.Inst :=
    if recognisesb I' then liftRec I' else carryAll I'.

  (* The reduction's completeness hypothesis, read on the core: a real
     original package's edges into its own selector at one name agree. *)
  Definition OwnFIN (I' : C.Inst) : Prop :=
    forall p n ws ws', C.PackageSet.In (embedPkg p) (C.inst_real I') ->
      C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws))
        (C.inst_deps I') ->
      C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws'))
        (C.inst_deps I') ->
      ws = ws'.

  Definition StructuralHyp (_ : Vt.Package.t) (I' : C.Inst) : Prop :=
    recognisesb I' = true -> OwnFIN I'.
End CarryVirtual.

Module NatCarry := CarryVirtual Nat_as_OT Nat_as_OT.

(* Attack 3's H1, in the carrying form.  The source instance below has a
   resolution and its reduction has none, since the root's selector would
   need two versions.  Round-Trip makes the lift on that reduction the
   embedded normal form, which keeps the resolution, so no carrying lift
   for Virtual can have StructuralHyp True. *)
Module VirtualNoTrue.
  Module Vt := NatCarry.Vt.
  Module R := NatCarry.Vt.Reduction.
  Module C := R.Reduced.
  Module Wt := NatCarry.W.

  Definition p0 : Vt.Package.t := (0, 0).
  Definition q0 : Vt.Package.t := (2, 0).

  (* p0 needs name 1 at {1} and at {2}; q0 provides 1 at 1 and at 2. *)
  Definition Ibad : Vt.Inst :=
    Vt.MkInst (Vt.PackageSet.ofList [p0; q0])
      (Vt.Source.DependencyRel.ofList
         [(p0, (1, Vt.VSet.singleton 1)); (p0, (1, Vt.VSet.singleton 2))])
      (Vt.ProvidesRel.ofList [(q0, (1, Vt.VTVal 1)); (q0, (1, Vt.VTVal 2))])
      p0.

  Definition S0 := Vt.PackageSet.ofList [p0; q0].
  Definition rho0 := Vt.ProviderRel.ofList [(q0, (1, p0))].

  Lemma src_res : Vt.IsResolution Ibad S0 rho0.
  Proof.
    unfold Ibad, S0, rho0; constructor;
      cbn [Vt.inst_real Vt.inst_deps Vt.inst_prov Vt.inst_root].
    - intros x Hx; exact Hx.
    - apply Vt.PackageSet.mem_ofList; simpl; auto.
    - intros p Hp n vs HD; apply Vt.Source.DependencyRel.mem_ofList in HD.
      right; exists 2, 0; split;
        [apply Vt.PackageSet.mem_ofList; simpl; auto |].
      destruct HD as [E | [E | []]]; unfold p0 in E; inversion E; subst.
      + exists (Vt.VTVal 1); split;
          [cbn; apply Vt.VSet.mem_spec; reflexivity |].
        split; [apply Vt.ProvidesRel.mem_ofList; simpl; auto |].
        apply Vt.ProviderRel.mem_ofList; simpl; auto.
      + exists (Vt.VTVal 2); split;
          [cbn; apply Vt.VSet.mem_spec; reflexivity |].
        split; [apply Vt.ProvidesRel.mem_ofList; simpl; auto |].
        apply Vt.ProviderRel.mem_ofList; simpl; auto.
    - intros n v v' Hv Hv'; apply Vt.PackageSet.mem_ofList in Hv, Hv'.
      unfold p0, q0 in *; simpl in *.
      destruct Hv as [E | [E | []]]; destruct Hv' as [E' | [E' | []]];
        congruence.
    - intros m w n p H; apply Vt.ProviderRel.mem_ofList in H.
      destruct H as [E | []]; unfold q0, p0 in E; inversion E; subst.
      split; apply Vt.PackageSet.mem_ofList; simpl; auto.
    - intros m w m' w' n p H H'; apply Vt.ProviderRel.mem_ofList in H, H'.
      destruct H as [E | []]; destruct H' as [E' | []].
      unfold q0, p0 in *; congruence.
  Qed.

  Lemma edge : forall a, a = 1 \/ a = 2 ->
    C.DependencyRel.In
      (R.embedPkg p0,
       (R.Name.Selector p0 1,
        R.selectorVersions (Vt.inst_real Ibad) (Vt.inst_prov Ibad) 1
          (Vt.VSet.singleton a)))
      (R.reduceDeps Ibad).
  Proof.
    intros a Ha; apply R.mem_reduceDeps.
    apply (R.DepsSelector _ _ _ 0 0 1 (Vt.VSet.singleton a)).
    - apply Vt.Source.DependencyRel.mem_ofList.
      destruct Ha; subst; simpl; auto.
    - exists q0, (Vt.VTVal a); split.
      + apply Vt.ProvidesRel.mem_ofList; destruct Ha; subst; simpl; auto.
      + cbn; apply Vt.VSet.singleton_spec; reflexivity.
  Qed.

  Lemma sel : forall a u, a = 1 \/ a = 2 ->
    C.VSet.In u
      (R.selectorVersions (Vt.inst_real Ibad) (Vt.inst_prov Ibad) 1
         (Vt.VSet.singleton a)) ->
    u = R.Version.Provider 2 0 (Vt.VTVal a).
  Proof.
    intros a u Ha Hu; apply R.mem_selectorVersions in Hu.
    destruct Hu as [(m & w & v & HP & Hm & ->) | (u' & Hu' & HR & ->)].
    - apply Vt.ProvidesRel.mem_ofList in HP.
      destruct HP as [E | [E | []]]; unfold q0 in E; inversion E; subst;
        cbn in Hm; apply Vt.VSet.singleton_spec in Hm; subst; reflexivity.
    - apply Vt.PackageSet.mem_ofList in HR.
      destruct HR as [E | [E | []]]; unfold p0, q0 in E; inversion E.
  Qed.

  Lemma core_unsat : forall S, ~ C.IsResolution (R.reduce Ibad) S.
  Proof.
    intros S [Hsub Hroot Hdep Huniq].
    cbn [R.reduce C.inst_real C.inst_deps C.inst_root] in *.
    destruct (Hdep _ Hroot _ _ (edge 1 (or_introl eq_refl)))
      as [u1 [Hu1 HS1]].
    destruct (Hdep _ Hroot _ _ (edge 2 (or_intror eq_refl)))
      as [u2 [Hu2 HS2]].
    apply sel in Hu1; [| left; reflexivity].
    apply sel in Hu2; [| right; reflexivity].
    subst u1 u2; pose proof (Huniq _ _ _ HS1 HS2) as E; discriminate E.
  Qed.

  Module NoTrue (M : NatCarry.IsCarryingLift).
    Lemma liftable : NatCarry.Liftable p0 (R.reduce Ibad).
    Proof.
      exists (Wt.MkInst Wt.PackageSet.empty Wt.Source.DependencyRel.empty
                Wt.ProvidesRel.empty (NatCarry.embedPkgW p0)).
      split; [reflexivity |]; split.
      - intros S rho H; exfalso; destruct H as [Hsub Hroot].
        cbn [Wt.inst_real Wt.inst_root] in Hsub, Hroot.
        exact (Wt.PackageSet.empty_spec (Hsub _ Hroot)).
      - intros S' HS'; exfalso; exact (core_unsat S' HS').
    Qed.

    Theorem excluded : ~ M.StructuralHyp p0 (R.reduce Ibad).
    Proof.
      intro H; destruct (M.lift_correct _ _ liftable H) as [Hs _].
      pose proof (M.lift_round_trip Ibad Logic.I) as Hrt.
      change (M.lift p0 (R.reduce Ibad) =
              NatCarry.embedW (R.Lifting.normalForm Ibad)) in Hrt.
      rewrite Hrt in Hs.
      apply (core_unsat _ (Hs _ _ (NatCarry.embedW_resolution _ _ _
        (proj2 (R.Lifting.virtual_lift_resolutions Ibad S0 rho0) src_res)))).
    Qed.

    Theorem not_true : ~ (forall x I', M.StructuralHyp x I').
    Proof. intro H; exact (excluded (H _ _)). Qed.
  End NoTrue.
End VirtualNoTrue.

(* encodeW_embedW needs the chosen packages to be real in I: with (5,1)
   chosen but not real, the normal form's choice for (1,10)'s selector at
   5 differs from the reduction's at I. *)
Module EncodeNeedsReal.
  Module Vt := NatCarry.Vt.
  Module R := NatCarry.Vt.Reduction.
  Module C := R.Reduced.

  Definition I0 : Vt.Inst :=
    Vt.MkInst (Vt.PackageSet.ofList [(1, 10)])
      (Vt.Source.DependencyRel.ofList [((1, 10), (5, Vt.VSet.ofList [1; 2]))])
      (Vt.ProvidesRel.ofList [((2, 20), (5, Vt.VTVal 2))]) (1, 10).
  Definition S0 := Vt.PackageSet.ofList [(1, 10); (5, 1)].
  Definition sel1 : C.Package.t :=
    (R.Name.Selector (1, 10) 5, R.Version.Orig 1).

  Example at_I :
    C.PackageSet.mem sel1 (R.coreResolution I0 S0 Vt.ProviderRel.empty) =
    true.
  Proof. vm_compute; reflexivity. Qed.

  Example at_normal_form :
    C.PackageSet.mem sel1
      (NatCarry.encodeW (NatCarry.embedW (R.Lifting.normalForm I0))
         (NatCarry.embedSW S0) (NatCarry.embedRhoW Vt.ProviderRel.empty)) =
    false.
  Proof. vm_compute; reflexivity. Qed.
End EncodeNeedsReal.

(* Before any proof: the lift on the reduction's output, on core instances
   it never produces, and on either side of StructuralHyp. *)
Module Examples.
  Module S := NatCarry.
  Module Vt := NatCarry.Vt.
  Module R := NatCarry.Vt.Reduction.
  Module C := R.Reduced.
  Module Wt := NatCarry.W.

  Definition o (n v : nat) : C.Package.t := (R.Name.Orig n, R.Version.Orig v).
  Definition sel (p : nat * nat) (n : nat) (w : R.Version.t) : C.Package.t :=
    (R.Name.Selector p n, w).
  Definition ov (u : nat) : R.Version.t := R.Version.Orig u.
  Definition pv (m w v : nat) : R.Version.t :=
    R.Version.Provider m w (Vt.VTVal v).

  Definition nameEq (n m : R.Name.t) : bool :=
    match R.Name.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : R.Version.t) : bool :=
    match R.Version.compare v w with Eq => true | _ => false end.
  Definition pkgEq (p q : C.Package.t) : bool :=
    nameEq (fst p) (fst q) && verEq (snd p) (snd q).

  (* Core's and W's resolution conditions as booleans, by membership. *)
  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  Definition wOK (J : Wt.Inst) (Sl : list C.Package.t)
      (rl : list (C.Package.t * (R.Name.t * C.Package.t))) : bool :=
    let SS := Wt.PackageSet.ofList Sl in
    forallb (fun p => Wt.PackageSet.mem p (Wt.inst_real J)) Sl &&
    Wt.PackageSet.mem (Wt.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (Wt.PackageSet.mem p SS) ||
        existsb (fun q => nameEq n (fst q) && Wt.VSet.mem (snd q) vs) Sl ||
        existsb (fun '((q, (n', p'))) =>
            nameEq n' n && pkgEq p' p && Wt.PackageSet.mem q SS &&
            Wt.ProvidesRel.exists_ (fun '((q', (n'', v))) =>
                pkgEq q' q && nameEq n'' n && Wt.memTopb v vs)
              (Wt.inst_prov J)) rl)
      (Wt.Source.DependencyRel.elements (Wt.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (nameEq (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl &&
    forallb (fun '((q, (_, p))) =>
        Wt.PackageSet.mem q SS && Wt.PackageSet.mem p SS) rl &&
    forallb (fun '((q, (n, p))) => forallb (fun '((q', (n', p'))) =>
        negb (nameEq n n' && pkgEq p p') || pkgEq q q') rl) rl.

  Definition sameW (I J : Wt.Inst) : bool :=
    Wt.PackageSet.equal (Wt.inst_real I) (Wt.inst_real J) &&
    Wt.Source.DependencyRel.equal (Wt.inst_deps I) (Wt.inst_deps J) &&
    Wt.ProvidesRel.equal (Wt.inst_prov I) (Wt.inst_prov J) &&
    pkgEq (Wt.inst_root I) (Wt.inst_root J).

  (* A W resolution's encoding is a core resolution, and a core
     resolution's decoding is a W resolution. *)
  Definition encOK (J : Wt.Inst) (I' : C.Inst) (Sl : list C.Package.t)
      (rl : list (C.Package.t * (R.Name.t * C.Package.t))) : bool :=
    coreOK I' (C.PackageSet.elements
      (S.encodeW J (Wt.PackageSet.ofList Sl) (Wt.ProviderRel.ofList rl))).
  Definition decOK (J : Wt.Inst) (Sl : list C.Package.t) : bool :=
    let d := S.decodeW J (C.PackageSet.ofList Sl) in
    wOK J (Wt.PackageSet.elements (fst d)) (Wt.ProviderRel.elements (snd d)).

  Definition mkV Rl Dl Pl r : Vt.Inst :=
    Vt.MkInst (Vt.PackageSet.ofList Rl) (Vt.Source.DependencyRel.ofList Dl)
      (Vt.ProvidesRel.ofList Pl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition vs (l : list nat) := Vt.VSet.ofList l.
  Definition cvs (l : list R.Version.t) := C.VSet.ofList l.

  (* (a) A reduction: (1,10) needs 5 at 1, provided by (2,20) and also real
     as (5,1), and needs 3 at 30, which nothing provides.  The lift
     recognises it and gives the embedded instance back.  Each side has
     two resolutions, by the provider and by (5,1), and they correspond
     through encodeW and decodeW; neither has one without name 5. *)
  Definition Ia := mkV [(1, 10); (2, 20); (5, 1); (3, 30)]
    [((1, 10), (5, vs [1])); ((1, 10), (3, vs [30]))]
    [((2, 20), (5, Vt.VTVal 1))] (1, 10).
  Definition aCore := R.reduce Ia.
  Definition aJ := S.lift (1, 10) aCore.
  Definition aProv := [o 1 10; o 2 20; o 3 30; sel (1, 10) 5 (pv 2 20 1)].
  Definition aDir := [o 1 10; o 5 1; o 3 30; sel (1, 10) 5 (ov 1)].
  Definition aProvW := [o 1 10; o 2 20; o 3 30].
  Definition aDirW := [o 1 10; o 5 1; o 3 30].
  Definition aRho := [(o 2 20, (R.Name.Orig 5, o 1 10))].

  Example a_recognised : S.recognisesb aCore = true.
  Proof. reflexivity. Qed.
  Example a_lift : sameW aJ (S.embedW Ia) = true.
  Proof. reflexivity. Qed.
  Example a_w_prov : wOK aJ aProvW aRho = true.
  Proof. reflexivity. Qed.
  Example a_w_dir : wOK aJ aDirW [] = true.
  Proof. reflexivity. Qed.
  Example a_w_excl : wOK aJ [o 1 10; o 3 30] [] = false.
  Proof. reflexivity. Qed.
  Example a_core_prov : coreOK aCore aProv = true.
  Proof. reflexivity. Qed.
  Example a_core_dir : coreOK aCore aDir = true.
  Proof. reflexivity. Qed.
  Example a_core_excl :
    coreOK aCore [o 1 10; o 3 30; sel (1, 10) 5 (pv 2 20 1)] = false.
  Proof. reflexivity. Qed.
  Example a_enc_prov : encOK aJ aCore aProvW aRho = true.
  Proof. reflexivity. Qed.
  Example a_enc_dir : encOK aJ aCore aDirW [] = true.
  Proof. reflexivity. Qed.
  Example a_dec_prov : decOK aJ aProv = true.
  Proof. reflexivity. Qed.
  Example a_dec_dir : decOK aJ aDir = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  Recognised, and the
     lift is the embedded instance with no provide; both sides have
     {(1,10), (2,20)}. *)
  Definition bCore := mkCore [o 1 10; o 2 20]
    [(o 1 10, (R.Name.Orig 2, cvs [ov 20]))] (o 1 10).
  Definition bJ := S.lift (1, 10) bCore.

  Example b_recognised : S.recognisesb bCore = true.
  Proof. reflexivity. Qed.
  Example b_lift : sameW bJ
    (S.embedW (mkV [(1, 10); (2, 20)] [((1, 10), (2, vs [20]))] []
       (1, 10))) = true.
  Proof. reflexivity. Qed.
  Example b_core : coreOK bCore [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example b_w : wOK bJ [o 1 10; o 2 20] [] = true.
  Proof. reflexivity. Qed.
  Example b_w_excl : wOK bJ [o 1 10] [] = false.
  Proof. reflexivity. Qed.

  (* (c) A selector the reduction never makes: the root needs another
     package's selector, of which nothing is real.  Not recognised, so
     carried as it is: neither side has a resolution.  The first design
     left the root out to the same effect. *)
  Definition cCore := mkCore [o 1 10; o 5 1]
    [(o 1 10, (R.Name.Selector (2, 20) 5, cvs [ov 1]))] (o 1 10).
  Definition cJ := S.lift (1, 10) cCore.

  Example c_recognised : S.recognisesb cCore = false.
  Proof. reflexivity. Qed.
  Example c_lift : sameW cJ (S.carryAll cCore) = true.
  Proof. reflexivity. Qed.
  Example c_core : coreOK cCore [o 1 10; o 5 1] = false.
  Proof. reflexivity. Qed.
  Example c_w : wOK cJ [o 1 10; o 5 1] [] = false.
  Proof. reflexivity. Qed.

  (* (d) The first design's instance outside its hypothesis: the root's
     own selector at 5 admits only (5,1) itself, which no provide stands
     behind.  Not recognised, so carried: both sides have {(1,10), the
     selector, (5,1)}, where the first design's lift had no resolution. *)
  Definition dCore := mkCore [o 1 10; o 5 1; sel (1, 10) 5 (ov 1)]
    [(o 1 10, (R.Name.Selector (1, 10) 5, cvs [ov 1]));
     (sel (1, 10) 5 (ov 1), (R.Name.Orig 5, cvs [ov 1]))] (o 1 10).
  Definition dJ := S.lift (1, 10) dCore.
  Definition dRes := [o 1 10; o 5 1; sel (1, 10) 5 (ov 1)].

  Example d_recognised : S.recognisesb dCore = false.
  Proof. reflexivity. Qed.
  Example d_core : coreOK dCore dRes = true.
  Proof. reflexivity. Qed.
  Example d_w : wOK dJ dRes [] = true.
  Proof. reflexivity. Qed.
  Example d_w_excl : wOK dJ [o 1 10; o 5 1] [] = false.
  Proof. reflexivity. Qed.
  Example d_enc : encOK dJ dCore dRes [] = true.
  Proof. reflexivity. Qed.
  Example d_dec : decOK dJ dRes = true.
  Proof. reflexivity. Qed.

  (* (e) Attack 3's H1: the reduction of VirtualNoTrue.Ibad, where (0,0)
     needs 1 at 1 and 1 at 2, both provided by (2,0).  Recognised, as
     Round-Trip demands, and the lift is the embedded normal form, which
     has a resolution; the core has none.  StructuralHyp excludes it, as
     VirtualNoTrue shows every carrying lift must. *)
  Definition eCore := R.reduce VirtualNoTrue.Ibad.
  Definition eJ := S.lift (0, 0) eCore.

  Example e_recognised : S.recognisesb eCore = true.
  Proof. reflexivity. Qed.
  Example e_lift :
    sameW eJ (S.embedW (R.Lifting.normalForm VirtualNoTrue.Ibad)) = true.
  Proof. reflexivity. Qed.
  Example e_w : wOK eJ [o 0 0; o 2 0] [(o 2 0, (R.Name.Orig 1, o 0 0))] =
    true.
  Proof. reflexivity. Qed.
  Example e_core_1 :
    coreOK eCore [o 0 0; o 2 0; sel (0, 0) 1 (pv 2 0 1)] = false.
  Proof. reflexivity. Qed.
  Example e_core_2 :
    coreOK eCore [o 0 0; o 2 0; sel (0, 0) 1 (pv 2 0 2)] = false.
  Proof. reflexivity. Qed.

  (* (f) The same, with one more edge the reduction never makes: (2,0)
     needs another package's selector.  Not recognised, so carried; W
     then has no resolution either, and StructuralHyp holds. *)
  Definition fCore := C.MkInst (C.inst_real eCore)
    (C.DependencyRel.add
       (o 2 0, (R.Name.Selector (7, 7) 3, cvs []))
       (C.inst_deps eCore)) (C.inst_root eCore).
  Definition fJ := S.lift (0, 0) fCore.

  Example f_recognised : S.recognisesb fCore = false.
  Proof. reflexivity. Qed.
  Example f_w_1 :
    wOK fJ [o 0 0; o 2 0; sel (0, 0) 1 (pv 2 0 1)] [] = false.
  Proof. reflexivity. Qed.
  Example f_w_2 :
    wOK fJ [o 0 0; o 2 0; sel (0, 0) 1 (pv 2 0 2)] [] = false.
  Proof. reflexivity. Qed.
End Examples.
