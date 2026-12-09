From Stdlib Require Import Orders OrdersEx List Bool PeanoNat MSets Lia.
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

  (* Membership, and the recogniser's booleans read as Props. *)

  Module CPF := UOTCompareFacts C.Package.

  Lemma cpeqb_iff : forall a b, cpeqb a b = true <-> a = b.
  Proof.
    intros a b; unfold cpeqb.
    destruct (C.Package.compare a b) eqn:E; split; intro H;
      try reflexivity; try discriminate H.
    1: apply CPF.compare_eq_iff; exact E.
    all: subst b; assert (Ea : C.Package.compare a a = Eq)
      by (apply CPF.compare_eq_iff; reflexivity);
      rewrite Ea in E; discriminate E.
  Qed.

  Lemma nameIsb_iff : forall h a, nameIsb h a = true <-> h = Name.Orig a.
  Proof.
    intros [a' | p n] a; cbn [nameIsb].
    - rewrite NEqb.eqb_true_iff; split; intro E;
        [rewrite E; reflexivity | injection E as E; exact E].
    - split; intro E; discriminate E.
  Qed.

  Lemma verIsb_iff : forall w b, verIsb w b = true <-> w = Version.Orig b.
  Proof.
    intros [b' | m u v] b; cbn [verIsb].
    - rewrite VEqb.eqb_true_iff; split; intro E;
        [rewrite E; reflexivity | injection E as E; exact E].
    - split; intro E; discriminate E.
  Qed.

  Lemma mem_origVS : forall ws u,
      Vt.VSet.In u (origVS ws) <-> C.VSet.In (Version.Orig u) ws.
  Proof.
    intros ws u; unfold origVS; rewrite Lifting.SOtv.mem_filterMap; split.
    - intros [[u0 | m w v] [H E]]; cbn beta iota in E; [| discriminate E].
      injection E as ->; exact H.
    - intro H; exists (Version.Orig u); split; [exact H | reflexivity].
  Qed.

  Lemma origVS_embedVS : forall vs, origVS (embedVS vs) = vs.
  Proof.
    intro vs; apply Vt.VSet.ext; intro u; rewrite mem_origVS.
    unfold embedVS; rewrite SOvv.mem_map; split.
    - intros [u0 [Hu E]]; injection E as E; subst; exact Hu.
    - intro Hu; exists u; split; [exact Hu | reflexivity].
  Qed.

  Lemma mem_cvW : forall ws w, W.VSet.In w (cvW ws) <-> C.VSet.In w ws.
  Proof.
    intros ws w; unfold cvW; rewrite SOcv.mem_map; split;
      [intros [x [H ->]]; exact H | intro H; exists w; auto].
  Qed.

  Lemma cvW_embedVS : forall vs, cvW (embedVS vs) = embedVSW vs.
  Proof.
    intro vs; apply W.VSet.ext; intro w; rewrite mem_cvW.
    unfold embedVS, embedVSW; rewrite SOvv.mem_map, SOvw.mem_map.
    reflexivity.
  Qed.

  Lemma backVS_cvW : forall ws, backVS (cvW ws) = origVS ws.
  Proof.
    intro ws; apply Vt.VSet.ext; intro u.
    rewrite mem_backVS, mem_cvW, mem_origVS; reflexivity.
  Qed.

  Lemma mem_embedVSW : forall vs w,
      W.VSet.In w (embedVSW vs) <-> exists u, Vt.VSet.In u vs /\
        w = Version.Orig u.
  Proof. intros; unfold embedVSW; apply SOvw.mem_map. Qed.

  Lemma memTop_embed : forall v vs,
      W.MemTop (embedTop v) (embedVSW vs) <-> Vt.MemTop v vs.
  Proof.
    intros [u |] vs; cbn [embedTop W.MemTop Vt.MemTop];
      [| split; intros _; exact Logic.I].
    rewrite mem_embedVSW; split.
    - intros [u0 [Hu E]]; injection E as E; subst; exact Hu.
    - intro Hu; exists u; split; [exact Hu | reflexivity].
  Qed.

  Lemma memTop_cvW : forall v ws,
      W.MemTop (embedTop v) (cvW ws) <-> Vt.MemTop v (origVS ws).
  Proof.
    intros [u |] ws; cbn [embedTop W.MemTop Vt.MemTop];
      [| split; intros _; exact Logic.I].
    rewrite mem_cvW, mem_origVS; reflexivity.
  Qed.

  Lemma mem_provsOf : forall n ws m u n' v,
      Vt.ProvidesRel.In ((m, u), (n', v)) (provsOf n ws) <->
      n' = n /\ C.VSet.In (Version.Provider m u v) ws.
  Proof.
    intros n ws m u n' v; unfold provsOf; rewrite SOcp.mem_filterMap; split.
    - intros [[u0 | m0 w0 v0] [H E]]; cbn beta iota in E; [discriminate E |].
      injection E as E1 E2 E3 E4; subst; split; [reflexivity | exact H].
    - intros [-> H]; exists (Version.Provider m u v); split;
        [exact H | reflexivity].
  Qed.

  Lemma mem_liftProv : forall D' m u n v,
      Vt.ProvidesRel.In ((m, u), (n, v)) (liftProv D') <->
      exists p ws,
        C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' /\
        C.VSet.In (Version.Provider m u v) ws.
  Proof.
    intros D' m u n v; unfold liftProv; rewrite Lifting.SOlp.mem_unionMap.
    split.
    - intros [[[[a | q k] [b | k1 k2 k3]] [[a' | p n'] ws]] [He Hin]];
        cbn beta iota in Hin;
        try (destruct (Lifting.SOlp.empty_in _ Hin)).
      destruct (PEqb.eqb p (a, b)) eqn:Ep;
        [| destruct (Lifting.SOlp.empty_in _ Hin)].
      apply PEqb.eqb_true_iff in Ep; subst p.
      apply mem_provsOf in Hin; destruct Hin as [-> Hw].
      exists (a, b), ws; split; [exact He | exact Hw].
    - intros [[a b] [ws [He Hw]]].
      exists (embedPkg (a, b), (Name.Selector (a, b) n, ws)).
      split; [exact He |].
      cbn beta iota delta [embedPkg]; rewrite PEqb.eqb_refl.
      apply mem_provsOf; auto.
  Qed.

  Lemma mem_embedProvW : forall Pi q n v,
      W.ProvidesRel.In (q, (n, v)) (embedProvW Pi) <->
      exists m u n0 v0, Vt.ProvidesRel.In ((m, u), (n0, v0)) Pi /\
        q = embedPkgW (m, u) /\ n = Name.Orig n0 /\ v = embedTop v0.
  Proof.
    intros Pi q n v; unfold embedProvW; rewrite SOpw.mem_map; split.
    - intros [[[m u] [n0 v0]] [Hin E]]; cbn beta iota in E.
      injection E as E1 E2 E3; subst; exists m, u, n0, v0; auto.
    - intros (m & u & n0 & v0 & Hin & -> & -> & ->).
      exists ((m, u), (n0, v0)); auto.
  Qed.

  Lemma mem_embedRhoW : forall X q n p,
      W.ProviderRel.In (q, (n, p)) (embedRhoW X) <->
      exists m u n0 p0, Vt.ProviderRel.In ((m, u), (n0, p0)) X /\
        q = embedPkgW (m, u) /\ n = Name.Orig n0 /\ p = embedPkgW p0.
  Proof.
    intros X q n p; unfold embedRhoW; rewrite SOrw.mem_map; split.
    - intros [[[m u] [n0 p0]] [Hin E]]; cbn beta iota in E.
      injection E as E1 E2 E3; subst; exists m, u, n0, p0; auto.
    - intros (m & u & n0 & p0 & Hin & -> & -> & ->).
      exists ((m, u), (n0, p0)); auto.
  Qed.

  Lemma mem_backS : forall S p,
      Vt.PackageSet.In p (backS S) <-> W.PackageSet.In (embedPkg p) S.
  Proof.
    unfold backS.
    exact (SOws.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
             tryInvPkg_some).
  Qed.

  Lemma mem_backRho : forall rho m u n p,
      Vt.ProviderRel.In ((m, u), (n, p)) (backRho rho) <->
      W.ProviderRel.In (embedPkg (m, u), (Name.Orig n, embedPkg p)) rho.
  Proof.
    intros rho m u n p; unfold backRho; rewrite SOwr.mem_filterMap; split.
    - intros [[q [n' p']] [Hin Hf]]; cbn beta iota in Hf.
      destruct (tryInvPkg q) as [q0 |] eqn:E1; [| discriminate Hf].
      destruct n' as [m' | k1 k2]; [| discriminate Hf].
      destruct (tryInvPkg p') as [p0 |] eqn:E2; [| discriminate Hf].
      injection Hf as E3 E4 E5; subst.
      apply tryInvPkg_some in E1; apply tryInvPkg_some in E2; subst.
      exact Hin.
    - intro Hin; exists (embedPkg (m, u), (Name.Orig n, embedPkg p)).
      split; [exact Hin |]; cbn beta iota.
      rewrite !tryInvPkg_embed; reflexivity.
  Qed.

  Lemma mem_selectorsOf : forall D Pi S rho q,
      C.PackageSet.In q (selectorsOf D Pi S rho) <->
      exists p n vs, Vt.Source.DependencyRel.In (p, (n, vs)) D /\
        Vt.PackageSet.In p S /\ Prov Pi n vs /\
        q = (Name.Selector p n, chooseSelector S rho Pi p n vs).
  Proof.
    intros D Pi S rho q; unfold selectorsOf; rewrite SOdp.mem_filterMap.
    split.
    - intros [[p [n vs]] [HD Hf]]; cbn beta iota in Hf.
      apply if_some_iff in Hf; destruct Hf as [Hc <-].
      rewrite andb_true_iff, Vt.PackageSet.mem_spec, provb_iff in Hc.
      destruct Hc as [Hp Hb]; exists p, n, vs.
      split; [exact HD | split; [exact Hp | split; [exact Hb | reflexivity]]].
    - intros (p & n & vs & HD & Hp & Hb & ->); exists (p, (n, vs)).
      split; [exact HD | cbn beta iota].
      apply if_some_iff; rewrite andb_true_iff, Vt.PackageSet.mem_spec,
        provb_iff; auto.
  Qed.

  Lemma mem_providersOf : forall D Pi S m w p n,
      Vt.ProviderRel.In ((m, w), (n, p)) (providersOf D Pi S) <->
      exists vs, Vt.Source.DependencyRel.In (p, (n, vs)) D /\
        exists v, Vt.MemTop v vs /\ Vt.ProvidesRel.In ((m, w), (n, v)) Pi /\
          C.PackageSet.In (embedPkg p) S /\
          C.PackageSet.In (Name.Selector p n, Version.Provider m w v) S.
  Proof.
    intros D Pi S m w p n; unfold providersOf; rewrite SOdr.mem_unionMap.
    split.
    - intros [[p0 [n0 vs]] [HD He]]; cbn beta iota in He.
      apply mem_rhoBlock in He.
      destruct He as [v [Hin [Hm [HpS [HselS [-> ->]]]]]].
      exists vs; split; [exact HD |]; exists v; auto.
    - intros [vs [HD [v [Hm [HP [HpS HselS]]]]]].
      exists (p, (n, vs)); split; [exact HD | cbn beta iota].
      apply mem_rhoBlock; exists v; auto 8.
  Qed.

  Definition HasOwn (D' : C.DependencyRel.t) (p : Vt.Package.t) (n : N.t) :
      Prop :=
    exists ws, C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D'.

  Lemma hasOwnb_iff : forall D' p n, hasOwnb D' p n = true <-> HasOwn D' p n.
  Proof.
    intros D' [a b] n; unfold hasOwnb, HasOwn.
    rewrite C.DependencyRel.exists_spec'; split.
    - intros [[[[a' | q k] [b' | k1 k2 k3]] [[m | p' n'] ws]] [He Hb]];
        cbn beta iota in Hb; try discriminate Hb.
      rewrite !andb_true_iff, !PEqb.eqb_true_iff, NEqb.eqb_true_iff in Hb.
      destruct Hb as [[E1 ->] ->]; injection E1 as -> ->.
      exists ws; exact He.
    - intros [ws He]; exists (embedPkg (a, b), (Name.Selector (a, b) n, ws)).
      split; [exact He |]; cbn beta iota delta [embedPkg].
      rewrite !PEqb.eqb_refl, NEqb.eqb_refl; reflexivity.
  Qed.

  Lemma droppedb_iff : forall D' q,
      droppedb D' q = true <->
      exists p n w, q = (Name.Selector p n, w) /\ HasOwn D' p n.
  Proof.
    intros D' [[a | p n] w]; cbn [droppedb].
    - split; [intro E; discriminate E |].
      intros (p & n & w' & E & _); discriminate E.
    - rewrite hasOwnb_iff; split; [intro H; exists p, n, w; auto |].
      intros (p' & n' & w' & E & H); injection E as -> -> ->; exact H.
  Qed.

  Lemma droppedb_embed : forall D' p, droppedb D' (embedPkg p) = false.
  Proof. intros D' [a b]; reflexivity. Qed.

  Lemma embed_fst_snd : forall t : Vt.Package.t,
      embedPkg t = (Name.Orig (fst t), Version.Orig (snd t)).
  Proof. intros [a b]; reflexivity. Qed.

  Definition SelectorOK (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (s : C.Package.t) (t : Vt.Package.t) : Prop :=
    (forall h ws, C.DependencyRel.In (s, (h, ws)) D' ->
       h = Name.Orig (fst t) /\ C.VSet.In (Version.Orig (snd t)) ws) /\
    (exists ws, C.DependencyRel.In (s, (Name.Orig (fst t), ws)) D' /\
       forall w, C.VSet.In w ws ->
         C.PackageSet.In (Name.Orig (fst t), w) R' ->
         w = Version.Orig (snd t)).

  Lemma selOKb_iff : forall R' D' s t,
      selOKb R' D' s t = true <-> SelectorOK R' D' s t.
  Proof.
    intros R' D' s t; unfold selOKb, SelectorOK.
    rewrite andb_true_iff, C.DependencyRel.for_all_spec',
      C.DependencyRel.exists_spec'.
    split; intros [H1 H2]; split.
    - intros h ws He; specialize (H1 _ He); cbv beta iota in H1.
      rewrite (proj2 (cpeqb_iff s s) eq_refl) in H1; cbn [negb orb] in H1.
      rewrite andb_true_iff, nameIsb_iff, C.VSet.mem_spec in H1; exact H1.
    - destruct H2 as [[q [h ws]] [He Hb]]; cbv beta iota in Hb.
      rewrite !andb_true_iff, cpeqb_iff, nameIsb_iff,
        C.VSet.for_all_spec' in Hb.
      destruct Hb as [[-> ->] Hall]; exists ws; split; [exact He |].
      intros w Hw Hr; specialize (Hall w Hw); cbv beta in Hall.
      rewrite (proj2 (C.PackageSet.mem_spec _ _) Hr) in Hall.
      cbn [negb orb] in Hall; apply verIsb_iff in Hall; exact Hall.
    - intros [q [h ws]] He; cbv beta iota; apply orb_true_iff.
      destruct (cpeqb q s) eqn:E;
        [right | left; first [reflexivity | apply negb_true_iff; assumption]].
      apply cpeqb_iff in E; subst q.
      destruct (H1 h ws He) as [-> Hw].
      rewrite andb_true_iff, nameIsb_iff, C.VSet.mem_spec; auto.
    - destruct H2 as [ws [He Hp]].
      exists (s, (Name.Orig (fst t), ws)); split; [exact He |]; cbv beta iota.
      rewrite (proj2 (cpeqb_iff s s) eq_refl),
        (proj2 (nameIsb_iff _ _) eq_refl); cbn [andb].
      apply C.VSet.for_all_spec'; intros w Hw; cbv beta; apply orb_true_iff.
      destruct (C.PackageSet.mem (Name.Orig (fst t), w) R') eqn:E;
        [right | left; first [reflexivity | apply negb_true_iff; assumption]].
      apply verIsb_iff; apply Hp; [exact Hw | apply C.PackageSet.mem_spec;
                                     exact E].
  Qed.

  Definition OwnOK (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (Pi : Vt.ProvidesRel.t) (p : Vt.Package.t) (n : N.t)
      (ws : C.VSet.t) : Prop :=
    (forall m u v, Vt.ProvidesRel.In ((m, u), (n, v)) Pi ->
       Vt.MemTop v (Lifting.liftVS ws) ->
       C.PackageSet.In (embedPkg (m, u)) R' ->
       C.VSet.In (Version.Provider m u v) ws /\
       C.PackageSet.In (Name.Selector p n, Version.Provider m u v) R') /\
    (forall u, Vt.VSet.In u (Lifting.liftVS ws) ->
       C.PackageSet.In (embedPkg (n, u)) R' ->
       C.VSet.In (Version.Orig u) ws /\
       C.PackageSet.In (Name.Selector p n, Version.Orig u) R') /\
    (forall w, C.VSet.In w ws ->
       C.PackageSet.In (Name.Selector p n, w) R' ->
       SelectorOK R' D' (Name.Selector p n, w) (selTarget n w)).

  Lemma ownOKb_iff : forall R' D' Pi p n ws,
      ownOKb R' D' Pi p n ws = true <-> OwnOK R' D' Pi p n ws.
  Proof.
    intros R' D' Pi p n ws; unfold ownOKb, OwnOK.
    rewrite !andb_true_iff, Vt.ProvidesRel.for_all_spec',
      Vt.VSet.for_all_spec', C.VSet.for_all_spec'.
    split.
    - intros [[H1 H2] H3]; split; [| split].
      + intros m u v HP Hm Hr; specialize (H1 _ HP); cbv beta iota in H1.
        rewrite NEqb.eqb_refl, (proj2 (Vt.memTopb_iff _ _) Hm),
          (proj2 (C.PackageSet.mem_spec _ _) Hr) in H1.
        cbn [andb negb orb] in H1.
        rewrite andb_true_iff, C.VSet.mem_spec, C.PackageSet.mem_spec in H1.
        exact H1.
      + intros u Hu Hr; specialize (H2 _ Hu); cbv beta in H2.
        rewrite (proj2 (C.PackageSet.mem_spec _ _) Hr) in H2.
        cbn [negb orb] in H2.
        rewrite andb_true_iff, C.VSet.mem_spec, C.PackageSet.mem_spec in H2.
        exact H2.
      + intros w Hw Hr; specialize (H3 _ Hw); cbv beta in H3.
        rewrite (proj2 (C.PackageSet.mem_spec _ _) Hr) in H3.
        cbn [negb orb] in H3; apply selOKb_iff; exact H3.
    - intros [H1 [H2 H3]]; split; [split |].
      + intros [[m u] [n' v]] HP; cbv beta iota; apply orb_true_iff.
        destruct (NEqb.eqb n' n && Vt.memTopb v (Lifting.liftVS ws) &&
                  C.PackageSet.mem (embedPkg (m, u)) R') eqn:E;
          [right | left; first [reflexivity | apply negb_true_iff; assumption]].
        rewrite !andb_true_iff, NEqb.eqb_true_iff, Vt.memTopb_iff,
          C.PackageSet.mem_spec in E.
        destruct E as [[-> Hm] Hr].
        destruct (H1 m u v HP Hm Hr) as [Hw Hs].
        rewrite andb_true_iff, C.VSet.mem_spec, C.PackageSet.mem_spec.
        split; assumption.
      + intros u Hu; cbv beta; apply orb_true_iff.
        destruct (C.PackageSet.mem (embedPkg (n, u)) R') eqn:E;
          [right | left; first [reflexivity | apply negb_true_iff; assumption]].
        apply C.PackageSet.mem_spec in E.
        destruct (H2 u Hu E) as [Hw Hs].
        rewrite andb_true_iff, C.VSet.mem_spec, C.PackageSet.mem_spec.
        split; assumption.
      + intros w Hw; cbv beta; apply orb_true_iff.
        destruct (C.PackageSet.mem (Name.Selector p n, w) R') eqn:E;
          [right | left; first [reflexivity | apply negb_true_iff; assumption]].
        apply selOKb_iff; apply H3;
          [exact Hw | apply C.PackageSet.mem_spec; exact E].
  Qed.

  Lemma hasProvb_iff : forall ws,
      hasProvb ws = true <->
      exists m u v, C.VSet.In (Version.Provider m u v) ws.
  Proof.
    intro ws; unfold hasProvb; rewrite C.VSet.exists_spec'; split.
    - intros [[u | m u v] [Hw Hb]]; cbv beta iota in Hb;
        [discriminate Hb | exists m, u, v; exact Hw].
    - intros (m & u & v & Hw); exists (Version.Provider m u v).
      split; [exact Hw | reflexivity].
  Qed.

  Definition EdgeOK (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (Pi : Vt.ProvidesRel.t) (e : C.DependencyElt.t) : Prop :=
    match e with
    | (q, (Name.Selector p n, ws)) =>
        q = embedPkg p /\
        (exists m u v, C.VSet.In (Version.Provider m u v) ws) /\
        (C.PackageSet.In (embedPkg p) R' -> OwnOK R' D' Pi p n ws)
    | (q, (Name.Orig m, ws)) =>
        droppedb D' q = false -> ~ Prov Pi m (origVS ws)
    end.

  Lemma isEmbedb_iff : forall (q : C.Package.t) p,
      match q with
      | (Name.Orig a, Version.Orig b) => PEqb.eqb (a, b) p
      | _ => false
      end = true <-> q = embedPkg p.
  Proof.
    intros [[a | k1 k2] [b | j1 j2 j3]] [c d]; cbn [embedPkg];
      try (split; intro E; discriminate E).
    rewrite PEqb.eqb_true_iff; split; intro E;
      [injection E as -> ->; reflexivity | injection E as -> ->; reflexivity].
  Qed.

  Lemma edgeOKb_iff : forall R' D' Pi e,
      edgeOKb R' D' Pi e = true <-> EdgeOK R' D' Pi e.
  Proof.
    intros R' D' Pi [q [[m | p n] ws]]; cbn [edgeOKb EdgeOK].
    - rewrite orb_true_iff, negb_true_iff.
      destruct (droppedb D' q); split.
      + intros _ H; discriminate H.
      + intros _; left; reflexivity.
      + intros [H | H]; [discriminate H |].
        intros _ Hp; apply provb_iff in Hp; congruence.
      + intro H; right.
        destruct (provb Pi m (origVS ws)) eqn:E; [| reflexivity].
        exfalso; apply (H eq_refl); apply provb_iff; exact E.
    - rewrite !andb_true_iff, isEmbedb_iff, hasProvb_iff, orb_true_iff,
        negb_true_iff, ownOKb_iff.
      split.
      + intros [[Hq Hp] Ho]; split; [exact Hq | split; [exact Hp |]].
        intro Hr; destruct Ho as [Ho | Ho]; [| exact Ho].
        apply C.PackageSet.mem_spec in Hr; congruence.
      + intros [Hq [Hp Ho]]; split; [split; assumption |].
        destruct (C.PackageSet.mem (embedPkg p) R') eqn:E;
          [right; apply Ho; apply C.PackageSet.mem_spec; exact E
          | left; reflexivity].
  Qed.

  Definition Recognises (I' : C.Inst) : Prop :=
    (forall e, C.DependencyRel.In e (C.inst_deps I') ->
       EdgeOK (C.inst_real I') (C.inst_deps I')
         (liftProv (C.inst_deps I')) e) /\
    droppedb (C.inst_deps I') (C.inst_root I') = false.

  Lemma recognises_iff : forall I', recognisesb I' = true <-> Recognises I'.
  Proof.
    intro I'; unfold recognisesb, Recognises.
    rewrite andb_true_iff, C.DependencyRel.for_all_spec', negb_true_iff.
    setoid_rewrite edgeOKb_iff; reflexivity.
  Qed.

  (* The lift's instance, by membership. *)

  Lemma mem_liftRecReal : forall R' D' q,
      W.PackageSet.In q
        (SOd'.filterMap (fun q =>
           if droppedb D' q then None else Some (fromCore q)) R') <->
      C.PackageSet.In q R' /\ droppedb D' q = false.
  Proof.
    intros R' D' q; rewrite SOd'.mem_filterMap; split.
    - intros [q0 [Hq Hf]]; cbv beta in Hf.
      destruct (droppedb D' q0) eqn:E; [discriminate Hf |].
      injection Hf as <-; split; assumption.
    - intros [Hq Hd]; exists q; split; [exact Hq |]; cbv beta.
      rewrite Hd; reflexivity.
  Qed.

  Lemma mem_liftDepsW : forall D' q h ws,
      W.Source.DependencyRel.In (q, (h, ws)) (liftDepsW D') <->
      (exists p n ws0,
         C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws0)) D' /\
         q = embedPkgW p /\ h = Name.Orig n /\
         ws = embedVSW (Lifting.liftVS ws0)) \/
      (exists ws0, C.DependencyRel.In (q, (h, ws0)) D' /\ ws = cvW ws0 /\
         droppedb D' q = false /\
         (forall p n, q = embedPkg p -> h <> Name.Selector p n)).
  Proof.
    intros D' q h ws; unfold liftDepsW; rewrite SOcd.mem_filterMap; split.
    - intros [[q0 [h0 ws0]] [He Hf]].
      destruct q0 as [[a | k1 k2] [b | j1 j2 j3]];
        [destruct h0 as [m | p n] | | |];
        cbn [droppedb carryEdge] in Hf.
      + injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [reflexivity |]]].
        intros p n _ E; discriminate E.
      + destruct (PEqb.eqb p (a, b)) eqn:Ep.
        * apply PEqb.eqb_true_iff in Ep; subst p.
          injection Hf; intros; subst; left; exists (a, b), n, ws0.
          split; [exact He | split; [reflexivity | split; reflexivity]].
        * injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [reflexivity |]]].
          intros [c d] n' E E'; cbn [embedPkg fromCore] in E.
          injection E; intros; subst; injection E'; intros; subst.
          rewrite PEqb.eqb_refl in Ep; discriminate Ep.
      + injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [reflexivity |]]].
        intros [c d] n' E _; discriminate E.
      + destruct (hasOwnb D' k1 k2) eqn:Eh; [discriminate Hf |].
        injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [exact Eh |]]].
        intros [c d] n' E _; discriminate E.
      + destruct (hasOwnb D' k1 k2) eqn:Eh; [discriminate Hf |].
        injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [exact Eh |]]].
        intros [c d] n' E _; discriminate E.
    - intros [(p & n & ws0 & He & -> & -> & ->)
             | (ws0 & He & -> & Hd & Hown)].
      + exists (embedPkg p, (Name.Selector p n, ws0)); split; [exact He |].
        destruct p as [a b]; cbn beta iota delta [embedPkg].
        rewrite PEqb.eqb_refl; reflexivity.
      + exists (q, (h, ws0)); split; [exact He |].
        destruct q as [[a | k1 k2] [b | j1 j2 j3]];
          [destruct h as [m | p n] | | |];
          cbn [droppedb carryEdge] in Hd |- *; try reflexivity.
        * destruct (PEqb.eqb p (a, b)) eqn:Ep; [| reflexivity].
          apply PEqb.eqb_true_iff in Ep; subst p.
          exfalso; exact (Hown (a, b) n eq_refl eq_refl).
        * rewrite Hd; reflexivity.
        * rewrite Hd; reflexivity.
  Qed.

  Lemma mem_backDeps_liftDepsW : forall D' p n vs,
      Vt.Source.DependencyRel.In (p, (n, vs)) (backDeps (liftDepsW D')) <->
      (exists ws0,
         C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws0)) D' /\
         vs = Lifting.liftVS ws0) \/
      (exists ws, C.DependencyRel.In (embedPkg p, (Name.Orig n, ws)) D' /\
         vs = origVS ws).
  Proof.
    intros D' p n vs; unfold backDeps; rewrite SOwd.mem_filterMap; split.
    - intros [[q [h ws]] [Hin Hg]]; cbn beta iota in Hg.
      destruct (tryInvPkg q) as [p0 |] eqn:Eq; [| discriminate Hg].
      destruct h as [m | k1 k2]; [| discriminate Hg].
      injection Hg as E1 E2 E3; subst p0 m vs.
      apply tryInvPkg_some in Eq; subst q.
      apply mem_liftDepsW in Hin.
      destruct Hin as [(p' & n' & ws0 & He & E1 & E2 & E3)
                      | (ws0 & He & E1 & _ & _)].
      + rewrite embedPkgW_embedPkg in E1.
        apply embedPkg_injective in E1; injection E2 as E2; subst.
        left; exists ws0; split; [exact He | apply backVS_embed].
      + subst ws; right; exists ws0; split; [exact He | apply backVS_cvW].
    - intros [(ws0 & He & ->) | (ws & He & ->)].
      + exists (embedPkgW p, (Name.Orig n, embedVSW (Lifting.liftVS ws0))).
        split; [apply mem_liftDepsW; left; exists p, n, ws0; auto |].
        cbn beta iota; rewrite tryInvPkg_embedW, backVS_embed; reflexivity.
      + exists (embedPkg p, (Name.Orig n, cvW ws)); split.
        * apply mem_liftDepsW; right; exists ws.
          split; [exact He | split; [reflexivity |]].
          split; [apply droppedb_embed | intros p' n' _ E; discriminate E].
        * cbn beta iota; rewrite tryInvPkg_embed, backVS_cvW; reflexivity.
  Qed.

  Lemma encode_liftRec : forall R' D' r' S rho,
      encodeW (liftRec (C.MkInst R' D' r')) S rho =
      C.PackageSet.union (SOe.map toCore S)
        (selectorsOf (backDeps (liftDepsW D')) (liftProv D') (backS S)
           (backRho rho)).
  Proof.
    intros; unfold encodeW, liftRec; cbn [W.inst_deps W.inst_prov
      C.inst_deps]; rewrite backProv_embed; reflexivity.
  Qed.

  (* The provides an edge admits make it a provided dependency. *)
  Lemma prov_own : forall D' p n ws m u v,
      C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' ->
      C.VSet.In (Version.Provider m u v) ws ->
      Prov (liftProv D') n (Lifting.liftVS ws).
  Proof.
    intros D' p n ws m u v He Hw; exists (m, u), v; split.
    - apply mem_liftProv; exists p, ws; split; assumption.
    - destruct v as [x |]; [cbn [Vt.MemTop] | exact Logic.I].
      apply Lifting.mem_liftVS; right; exists m, u; exact Hw.
  Qed.

  Lemma recognised_liftRec : forall I' p n, Recognises I' ->
      recognised (liftRec I') p n = true <-> HasOwn (C.inst_deps I') p n.
  Proof.
    intros [R' D' r'] p n [Hedge _]; cbn [C.inst_deps C.inst_real] in *.
    rewrite recognised_spec; unfold liftRec;
      cbn [W.inst_deps W.inst_prov C.inst_deps]; rewrite backProv_embed.
    split.
    - intros [vs [Hd Hb]]; apply mem_backDeps_liftDepsW in Hd.
      destruct Hd as [(ws0 & He & _) | (ws & He & ->)];
        [exists ws0; exact He |].
      exfalso; exact (Hedge _ He (droppedb_embed D' p) Hb).
    - intros [ws He]; exists (Lifting.liftVS ws); split.
      + apply mem_backDeps_liftDepsW; left; exists ws; auto.
      + destruct (Hedge _ He) as [_ [(m & u & v & Hw) _]].
        exact (prov_own D' p n ws m u v He Hw).
  Qed.

  Lemma mem_decode_liftRec : forall I' S' q, Recognises I' ->
      W.PackageSet.In q (fst (decodeW (liftRec I') S')) <->
      C.PackageSet.In q S' /\ droppedb (C.inst_deps I') q = false.
  Proof.
    intros I' S' q HR; unfold decodeW; cbn [fst].
    rewrite SOd'.mem_filterMap; split.
    - intros [q0 [Hq Hf]]; cbv beta in Hf.
      destruct q0 as [[a | p n] w].
      + injection Hf as <-; split; [exact Hq | reflexivity].
      + destruct (recognised (liftRec I') p n) eqn:Er; [discriminate Hf |].
        injection Hf as <-; split; [exact Hq |]; cbn [droppedb fromCore].
        destruct (hasOwnb (C.inst_deps I') p n) eqn:Eh; [| reflexivity].
        apply hasOwnb_iff, (recognised_liftRec I' p n HR) in Eh.
        congruence.
    - intros [Hq Hd]; exists q; split; [exact Hq |]; cbv beta.
      destruct q as [[a | p n] w]; [reflexivity |].
      cbn [droppedb] in Hd.
      destruct (recognised (liftRec I') p n) eqn:Er; [| reflexivity].
      apply (recognised_liftRec I' p n HR), hasOwnb_iff in Er.
      congruence.
  Qed.

  Lemma snd_decode_liftRec : forall R' D' r' S',
      snd (decodeW (liftRec (C.MkInst R' D' r')) S') =
      embedRhoW (providersOf (backDeps (liftDepsW D')) (liftProv D') S').
  Proof.
    intros; unfold decodeW, liftRec; cbn [snd W.inst_deps W.inst_prov
      C.inst_deps]; rewrite backProv_embed; reflexivity.
  Qed.

  (* The recognised lift is sound where own selector edges agree. *)
  Theorem liftRec_sound : forall I', Recognises I' -> OwnFIN I' ->
      forall S rho, W.IsResolution (liftRec I') S rho ->
      C.IsResolution I' (encodeW (liftRec I') S rho).
  Proof.
    intros [R' D' r'] [Hedge Hroot] Hfin S rho Hres.
    cbn [C.inst_real C.inst_deps C.inst_root] in Hedge, Hroot, Hfin.
    rewrite encode_liftRec.
    destruct Hres as [Hsub HrS Hclo Huniq _ _].
    cbn [liftRec W.inst_real W.inst_deps W.inst_prov W.inst_root
         C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hclo.
    assert (Hreal : forall q, W.PackageSet.In q S ->
              C.PackageSet.In q R' /\ droppedb D' q = false)
      by (intros q Hq; apply mem_liftRecReal; exact (Hsub _ Hq)).
    assert (HbS : forall p, Vt.PackageSet.In p (backS S) ->
              C.PackageSet.In (embedPkg p) R')
      by (intros p Hp; apply mem_backS in Hp; exact (proj1 (Hreal _ Hp))).
    (* What the reduction's encode chooses for an own selector edge. *)
    assert (Hown : forall p n ws, W.PackageSet.In (embedPkg p) S ->
        C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' ->
        forall c, c = chooseSelector (backS S) (backRho rho) (liftProv D')
                        p n (Lifting.liftVS ws) ->
        C.VSet.In c ws /\ C.PackageSet.In (Name.Selector p n, c) R' /\
        SelectorOK R' D' (Name.Selector p n, c) (selTarget n c) /\
        W.PackageSet.In (embedPkg (selTarget n c)) S).
    { intros p n ws Hp He c Ec.
      destruct (Hedge _ He) as [_ [_ Ho]].
      destruct (Ho (proj1 (Hreal _ Hp))) as [HoP [HoO HoS]].
      assert (Hd : W.Source.DependencyRel.In
                (embedPkgW p, (Name.Orig n, embedVSW (Lifting.liftVS ws)))
                (liftDepsW D'))
        by (apply mem_liftDepsW; left; exists p, n, ws; auto).
      assert (HpW : W.PackageSet.In (embedPkgW p) S)
        by (rewrite embedPkgW_embedPkg; exact Hp).
      assert (Hpre :
        (exists m w, Vt.PackageSet.In (m, w) (backS S) /\
           exists v, Vt.MemTop v (Lifting.liftVS ws) /\
             Vt.ProvidesRel.In ((m, w), (n, v)) (liftProv D') /\
             Vt.ProviderRel.In ((m, w), (n, p)) (backRho rho)) \/
        (exists u, Vt.VSet.In u (Lifting.liftVS ws) /\
           Vt.PackageSet.In (n, u) (backS S))).
      { destruct (Hclo _ HpW _ _ Hd)
          as [(v & Hv & HvS) | (m' & w' & HqS & v' & Hm & HP & Hr)].
        - apply mem_embedVSW in Hv; destruct Hv as [u [Hu ->]].
          right; exists u; split; [exact Hu |]; apply mem_backS; exact HvS.
        - apply mem_embedProvW in HP.
          destruct HP as (m & u & n0 & v & HP & E1 & E2 & ->).
          injection E2 as <-.
          left; exists m, u; split.
          + apply mem_backS; rewrite <- embedPkgW_embedPkg, <- E1; exact HqS.
          + exists v; split; [apply memTop_embed; exact Hm |].
            split; [exact HP |]; apply mem_backRho.
            rewrite <- !embedPkgW_embedPkg, <- E1; exact Hr. }
      destruct (chooseSelector_spec _ _ _ _ _ _ Hpre)
        as [(m & u & v & Ec' & HmS & Hm & HP)
           | (u & Ec' & Hu & HuS)];
        rewrite <- Ec in Ec'; clear Ec; subst c.
      - destruct (HoP m u v HP Hm (HbS _ HmS)) as [Hw Hs].
        split; [exact Hw | split; [exact Hs | split; [exact (HoS _ Hw Hs) |]]].
        apply mem_backS; exact HmS.
      - destruct (HoO u Hu (HbS _ HuS)) as [Hw Hs].
        split; [exact Hw | split; [exact Hs | split; [exact (HoS _ Hw Hs) |]]].
        apply mem_backS; exact HuS. }
    (* Every selector encode adds comes from an own edge. *)
    assert (Hsel : forall p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) (backDeps (liftDepsW D')) ->
        Prov (liftProv D') n vs ->
        exists ws, C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D'
          /\ vs = Lifting.liftVS ws).
    { intros p n vs Hd Hb; apply mem_backDeps_liftDepsW in Hd.
      destruct Hd as [H | (ws & He & ->)]; [exact H |].
      exfalso; exact (Hedge _ He (droppedb_embed D' p) Hb). }
    assert (Hmem : forall q, C.PackageSet.In q
        (C.PackageSet.union (SOe.map toCore S)
           (selectorsOf (backDeps (liftDepsW D')) (liftProv D') (backS S)
              (backRho rho))) <->
        W.PackageSet.In q S \/
        exists p n ws,
          C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' /\
          W.PackageSet.In (embedPkg p) S /\
          q = (Name.Selector p n,
               chooseSelector (backS S) (backRho rho) (liftProv D') p n
                 (Lifting.liftVS ws))).
    { intro q; rewrite C.PackageSet.union_spec, SOe.mem_map,
        mem_selectorsOf; split.
      - intros [[x [Hx ->]] | (p & n & vs & Hd & Hp & Hb & ->)];
          [left; exact Hx |].
        destruct (Hsel p n vs Hd Hb) as [ws [He ->]].
        right; exists p, n, ws; split; [exact He |].
        split; [apply mem_backS; exact Hp | reflexivity].
      - intros [Hq | (p & n & ws & He & Hp & ->)];
          [left; exists q; split; [exact Hq | reflexivity] |].
        right; exists p, n, (Lifting.liftVS ws).
        split; [apply mem_backDeps_liftDepsW; left; exists ws; auto |].
        split; [apply mem_backS; exact Hp |].
        destruct (Hedge _ He) as [_ [(m & u & v & Hw) _]].
        split; [exact (prov_own D' p n ws m u v He Hw) | reflexivity]. }
    constructor; cbn [C.inst_real C.inst_deps C.inst_root].
    - intros q Hq; apply Hmem in Hq.
      destruct Hq as [Hq | (p & n & ws & He & Hp & ->)];
        [exact (proj1 (Hreal _ Hq)) |].
      exact (proj1 (proj2 (Hown p n ws Hp He _ eq_refl))).
    - apply Hmem; left; exact HrS.
    - intros q Hq h ws He; apply Hmem in Hq.
      destruct Hq as [Hq | (p & n & ws0 & He0 & Hp & ->)].
      + destruct h as [m | p n].
        * assert (Hd : W.Source.DependencyRel.In (q, (Name.Orig m, cvW ws))
                    (liftDepsW D')).
          { apply mem_liftDepsW; right; exists ws.
            split; [exact He | split; [reflexivity |]].
            split; [exact (proj2 (Hreal _ Hq)) |].
            intros p n _ E; discriminate E. }
          destruct (Hclo _ Hq _ _ Hd)
            as [(v & Hv & HvS) | (m' & w' & _ & v' & Hm & HP & _)].
          -- exists v; split; [apply mem_cvW; exact Hv |].
             apply Hmem; left; exact HvS.
          -- exfalso; apply mem_embedProvW in HP.
             destruct HP as (m0 & u0 & n0 & v0 & HP & _ & E2 & ->).
             injection E2 as <-.
             apply (Hedge _ He (proj2 (Hreal _ Hq))).
             exists (m0, u0), v0; split; [exact HP |].
             apply memTop_cvW; exact Hm.
        * destruct (Hedge _ He) as [-> [(m & u & v & Hw) _]].
          destruct (Hown p n ws Hq He _ eq_refl) as [Hc _].
          eexists; split; [exact Hc |].
          apply Hmem; right; exists p, n, ws; auto.
      + destruct (Hown p n ws0 Hp He0 _ eq_refl)
          as [_ [_ [[Hall _] HtS]]].
        destruct (Hall h ws He) as [-> Hw].
        exists (Version.Orig (snd (selTarget n
          (chooseSelector (backS S) (backRho rho) (liftProv D') p n
             (Lifting.liftVS ws0))))); split; [exact Hw |].
        apply Hmem; left; rewrite <- embed_fst_snd; exact HtS.
    - intros nm w w' H1 H2; apply Hmem in H1, H2.
      destruct H1 as [H1 | (p1 & n1 & ws1 & He1 & Hp1 & E1)];
        destruct H2 as [H2 | (p2 & n2 & ws2 & He2 & Hp2 & E2)].
      + exact (Huniq _ _ _ H1 H2).
      + exfalso; injection E2 as -> _.
        assert (Hd : droppedb D' (Name.Selector p2 n2, w) = true)
          by (apply droppedb_iff; exists p2, n2, w; split;
              [reflexivity | exists ws2; exact He2]).
        pose proof (proj2 (Hreal _ H1)) as Hf; cbn [droppedb] in Hd, Hf.
        congruence.
      + exfalso; injection E1 as -> _.
        assert (Hd : droppedb D' (Name.Selector p1 n1, w') = true)
          by (apply droppedb_iff; exists p1, n1, w'; split;
              [reflexivity | exists ws1; exact He1]).
        pose proof (proj2 (Hreal _ H2)) as Hf; cbn [droppedb] in Hd, Hf.
        congruence.
      + injection E1 as -> ->; injection E2 as Ep En ->; subst p2 n2.
        rewrite (Hfin _ _ _ _ (proj1 (Hreal _ Hp1)) He1 He2).
        reflexivity.
  Qed.

  Lemma memTop_liftVS : forall ws m u v,
      C.VSet.In (Version.Provider m u v) ws ->
      Vt.MemTop v (Lifting.liftVS ws).
  Proof.
    intros ws m u [x |] Hw; [cbn [Vt.MemTop] | exact Logic.I].
    apply Lifting.mem_liftVS; right; exists m, u; exact Hw.
  Qed.

  (* The recognised lift is complete on every core instance it
     recognises. *)
  Theorem liftRec_complete : forall I', Recognises I' ->
      forall S', C.IsResolution I' S' ->
      W.IsResolution (liftRec I') (fst (decodeW (liftRec I') S'))
        (snd (decodeW (liftRec I') S')).
  Proof.
    intros [R' D' r'] HR S' HS'.
    pose proof (fun q => mem_decode_liftRec _ S' q HR) as Hfst.
    destruct HR as [Hedge Hroot].
    cbn [C.inst_real C.inst_deps C.inst_root] in Hedge, Hroot, Hfst.
    rewrite snd_decode_liftRec.
    set (F := fst (decodeW (liftRec (C.MkInst R' D' r')) S')) in *.
    clearbody F.
    destruct HS' as [Hsub HrS Hdep Huniq].
    cbn [C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hdep.
    assert (Hsel : forall p n ws, C.PackageSet.In (embedPkg p) S' ->
        C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' ->
        exists w, C.VSet.In w ws /\
          C.PackageSet.In (Name.Selector p n, w) S' /\
          C.PackageSet.In (embedPkg (selTarget n w)) S').
    { intros p n ws Hp He.
      destruct (Hdep _ Hp _ _ He) as [w [Hw HwS]].
      destruct (Hedge _ He) as [_ [_ Ho]].
      destruct (Ho (Hsub _ Hp)) as [_ [_ HoS]].
      destruct (HoS w Hw (Hsub _ HwS)) as [_ [ws' [He' Hpin]]].
      destruct (Hdep _ HwS _ _ He') as [w' [Hw' Hw'S]].
      exists w; split; [exact Hw |]; split; [exact HwS |].
      rewrite embed_fst_snd, <- (Hpin w' Hw' (Hsub _ Hw'S)); exact Hw'S. }
    constructor; cbn [liftRec W.inst_real W.inst_deps W.inst_prov W.inst_root
      C.inst_real C.inst_deps C.inst_root].
    - intros q Hq; apply mem_liftRecReal; apply Hfst in Hq.
      destruct Hq as [Hq Hd]; split; [exact (Hsub _ Hq) | exact Hd].
    - apply Hfst; split; [exact HrS | exact Hroot].
    - intros q Hq h ws Hd; apply Hfst in Hq; destruct Hq as [HqS Hqd].
      apply mem_liftDepsW in Hd.
      destruct Hd as [(p & n & ws0 & He & -> & -> & ->)
                     | (ws0 & He & -> & _ & Hnown)].
      + rewrite embedPkgW_embedPkg in HqS.
        destruct (Hsel p n ws0 HqS He) as [w [Hw [HwS Ht]]].
        destruct w as [u | m u v]; cbn [selTarget] in Ht.
        * left; exists (Version.Orig u); split.
          -- apply mem_embedVSW; exists u; split; [| reflexivity].
             apply Lifting.mem_liftVS; left; exact Hw.
          -- apply Hfst; split; [exact Ht | reflexivity].
        * right; exists (Name.Orig m), (Version.Orig u).
          split; [apply Hfst; split; [exact Ht | reflexivity] |].
          assert (HP : Vt.ProvidesRel.In ((m, u), (n, v)) (liftProv D'))
            by (apply mem_liftProv; exists p, ws0; split; assumption).
          exists (embedTop v); split;
            [apply memTop_embed; exact (memTop_liftVS _ _ _ _ Hw) |].
          split.
          -- apply mem_embedProvW; exists m, u, n, v; auto.
          -- apply mem_embedRhoW; exists m, u, n, p.
             split; [| split; [reflexivity | split; reflexivity]].
             apply mem_providersOf; exists (Lifting.liftVS ws0).
             split; [apply mem_backDeps_liftDepsW; left; exists ws0; auto |].
             exists v; split; [exact (memTop_liftVS _ _ _ _ Hw) |].
             split; [exact HP | split; [exact HqS | exact HwS]].
      + destruct h as [m | p n].
        * destruct (Hdep _ HqS _ _ He) as [w [Hw HwS]].
          left; exists w; split; [apply mem_cvW; exact Hw |].
          apply Hfst; split; [exact HwS | reflexivity].
        * exfalso; destruct (Hedge _ He) as [Eq _].
          exact (Hnown p n Eq eq_refl).
    - intros n v v' H1 H2; apply Hfst in H1, H2.
      exact (Huniq _ _ _ (proj1 H1) (proj1 H2)).
    - intros mm ww nn pp Hr; apply mem_embedRhoW in Hr.
      destruct Hr as (m & u & n & p & Hr & -> & -> & ->).
      apply mem_providersOf in Hr.
      destruct Hr as (vs & Hd & v & Hm & HP & HpS & HsS).
      apply mem_backDeps_liftDepsW in Hd.
      destruct Hd as [(ws0 & He & ->) | (ws & He & ->)].
      + destruct (Hsel p n ws0 HpS He) as [w' [_ [Hw'S Ht]]].
        pose proof (Huniq _ _ _ Hw'S HsS) as E; subst w'.
        cbn [selTarget] in Ht.
        split; apply Hfst; split.
        * exact Ht.
        * reflexivity.
        * rewrite embedPkgW_embedPkg; exact HpS.
        * rewrite embedPkgW_embedPkg; apply droppedb_embed.
      + exfalso; apply (Hedge _ He (droppedb_embed D' p)).
        exists (m, u), v; split; assumption.
    - intros mm ww mm' ww' nn pp H1 H2.
      apply mem_embedRhoW in H1, H2.
      destruct H1 as (m1 & u1 & n1 & p1 & H1 & E1 & -> & ->).
      destruct H2 as (m2 & u2 & n2 & p2 & H2 & E2 & E3 & E4).
      injection E3 as E3; subst n2.
      apply embedPkgW_inj in E4; subst p2.
      apply mem_providersOf in H1, H2.
      destruct H1 as (vs1 & _ & v1 & _ & _ & _ & Hs1).
      destruct H2 as (vs2 & _ & v2 & _ & _ & _ & Hs2).
      pose proof (Huniq _ _ _ Hs1 Hs2) as E; injection E as <- <- _.
      rewrite E1, E2; reflexivity.
  Qed.

  (* Carrying everything is sound and complete on every core
     instance. *)
  Lemma backProv_empty : backProv W.ProvidesRel.empty = Vt.ProvidesRel.empty.
  Proof.
    apply Vt.ProvidesRel.ext; intros x; unfold backProv.
    rewrite SOwp.mem_filterMap; split.
    - intros [y [Hy _]]; destruct (W.ProvidesRel.empty_spec Hy).
    - intro H; destruct (Vt.ProvidesRel.empty_spec H).
  Qed.

  Lemma not_prov_empty : forall n vs, ~ Prov Vt.ProvidesRel.empty n vs.
  Proof. intros n vs (q & v & H & _); exact (Vt.ProvidesRel.empty_spec H). Qed.

  Lemma mem_carryReal : forall R' q,
      W.PackageSet.In q (SOd'.map fromCore R') <-> C.PackageSet.In q R'.
  Proof.
    intros R' q; rewrite SOd'.mem_map; split;
      [intros [x [Hx ->]]; exact Hx | intro H; exists q; auto].
  Qed.

  Lemma mem_carryDeps : forall D' q h ws,
      W.Source.DependencyRel.In (q, (h, ws)) (SOcd.map carryEdge D') <->
      exists ws0, C.DependencyRel.In (q, (h, ws0)) D' /\ ws = cvW ws0.
  Proof.
    intros D' q h ws; rewrite SOcd.mem_map; split.
    - intros [[q0 [h0 ws0]] [He E]]; cbn [carryEdge] in E.
      injection E; intros; subst; exists ws0; auto.
    - intros [ws0 [He ->]]; exists (q, (h, ws0)); auto.
  Qed.

  Lemma recognised_carryAll : forall I' p n,
      recognised (carryAll I') p n = false.
  Proof.
    intros I' p n; destruct (recognised (carryAll I') p n) eqn:E;
      [| reflexivity].
    apply recognised_spec in E; destruct E as [vs [_ Hb]].
    unfold carryAll in Hb; cbn [W.inst_prov] in Hb.
    rewrite backProv_empty in Hb; destruct (not_prov_empty _ _ Hb).
  Qed.

  Theorem carryAll_sound : forall I' S rho,
      W.IsResolution (carryAll I') S rho ->
      C.IsResolution I' (encodeW (carryAll I') S rho).
  Proof.
    intros [R' D' r'] S rho [Hsub HrS Hclo Huniq _ _].
    assert (Hmem : forall q, C.PackageSet.In q
               (encodeW (carryAll (C.MkInst R' D' r')) S rho) <->
             W.PackageSet.In q S).
    { intro q; unfold encodeW, carryAll; cbn [W.inst_deps W.inst_prov].
      rewrite backProv_empty, C.PackageSet.union_spec, SOe.mem_map,
        mem_selectorsOf; split.
      - intros [[x [Hx ->]] | (p & n & vs & _ & _ & Hb & _)];
          [exact Hx | destruct (not_prov_empty _ _ Hb)].
      - intro Hq; left; exists q; auto. }
    cbn [carryAll W.inst_real W.inst_deps W.inst_prov W.inst_root
         C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hclo.
    constructor; cbn [C.inst_real C.inst_deps C.inst_root].
    - intros q Hq; apply Hmem in Hq; apply mem_carryReal; exact (Hsub _ Hq).
    - apply Hmem; exact HrS.
    - intros q Hq h ws He; apply Hmem in Hq.
      assert (Hd : W.Source.DependencyRel.In (q, (h, cvW ws))
                     (SOcd.map carryEdge D'))
        by (apply mem_carryDeps; exists ws; auto).
      destruct (Hclo _ Hq _ _ Hd)
        as [(v & Hv & HvS) | (m & w & _ & v & _ & HP & _)].
      + exists v; split; [apply mem_cvW; exact Hv | apply Hmem; exact HvS].
      + destruct (W.ProvidesRel.empty_spec HP).
    - intros n v v' H1 H2; apply Hmem in H1, H2; exact (Huniq _ _ _ H1 H2).
  Qed.

  Theorem carryAll_complete : forall I' S', C.IsResolution I' S' ->
      W.IsResolution (carryAll I') (fst (decodeW (carryAll I') S'))
        (snd (decodeW (carryAll I') S')).
  Proof.
    intros [R' D' r'] S' [Hsub HrS Hdep Huniq].
    cbn [C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hdep.
    assert (Hfst : forall q, W.PackageSet.In q
               (fst (decodeW (carryAll (C.MkInst R' D' r')) S')) <->
             C.PackageSet.In q S').
    { intro q; unfold decodeW; cbn [fst]; rewrite SOd'.mem_filterMap.
      split.
      - intros [q0 [Hq Hf]]; cbv beta in Hf.
        destruct q0 as [[a | p n] w];
          [| rewrite recognised_carryAll in Hf];
          injection Hf as <-; exact Hq.
      - intro Hq; exists q; split; [exact Hq |]; cbv beta.
        destruct q as [[a | p n] w]; [reflexivity |].
        rewrite recognised_carryAll; reflexivity. }
    assert (Hsnd : forall x, ~ W.ProviderRel.In x
               (snd (decodeW (carryAll (C.MkInst R' D' r')) S'))).
    { intros [q [n p]] H; unfold decodeW in H; cbn [snd] in H.
      apply mem_embedRhoW in H; destruct H as (m & u & n0 & p0 & H & _).
      apply mem_providersOf in H; destruct H as (vs & _ & v & _ & HP & _).
      unfold carryAll in HP; cbn [W.inst_prov] in HP.
      rewrite backProv_empty in HP; exact (Vt.ProvidesRel.empty_spec HP). }
    set (F := fst (decodeW (carryAll (C.MkInst R' D' r')) S')) in *.
    set (G := snd (decodeW (carryAll (C.MkInst R' D' r')) S')) in *.
    clearbody F G.
    constructor; cbn [carryAll W.inst_real W.inst_deps W.inst_prov
      W.inst_root C.inst_real C.inst_deps C.inst_root].
    - intros q Hq; apply mem_carryReal; apply Hfst in Hq; exact (Hsub _ Hq).
    - apply Hfst; exact HrS.
    - intros q Hq h ws Hd; apply Hfst in Hq.
      apply mem_carryDeps in Hd; destruct Hd as [ws0 [He ->]].
      destruct (Hdep _ Hq _ _ He) as [w [Hw HwS]].
      left; exists w; split; [apply mem_cvW; exact Hw | apply Hfst; exact HwS].
    - intros n v v' H1 H2; apply Hfst in H1, H2; exact (Huniq _ _ _ H1 H2).
    - intros m w n p H; destruct (Hsnd _ H).
    - intros m w m' w' n p H; destruct (Hsnd _ H).
  Qed.

  Theorem lift_correct_hyp : forall x I', StructuralHyp x I' ->
      Sound (lift x I') I' /\ Complete (lift x I') I'.
  Proof.
    intros x I' H; unfold lift.
    destruct (recognisesb I') eqn:E.
    - pose proof (H E) as Hfin; apply recognises_iff in E; split.
      + intros S rho Hr; exact (liftRec_sound I' E Hfin S rho Hr).
      + intros S' HS'; exact (liftRec_complete I' E S' HS').
    - split.
      + intros S rho Hr; exact (carryAll_sound I' S rho Hr).
      + intros S' HS'; exact (carryAll_complete I' S' HS').
  Qed.

  (* Round-Trip. *)

  Lemma own_reduce : forall I p n ws,
      C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws))
        (reduceDeps I) <->
      exists vs, Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) /\
        Prov (Vt.inst_prov I) n vs /\
        ws = selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs.
  Proof.
    intros I [a b] n ws; rewrite mem_reduceDeps; cbn [embedPkg]; split.
    - intro H; inversion H as [| a0 b0 n0 vs HD Hb | |]; subst.
      exists vs; auto.
    - intros (vs & HD & Hb & ->); apply DepsSelector; assumption.
  Qed.

  Lemma orig_reduce : forall I p n ws,
      C.DependencyRel.In (embedPkg p, (Name.Orig n, ws)) (reduceDeps I) <->
      exists vs, Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) /\
        ~ Prov (Vt.inst_prov I) n vs /\ ws = embedVS vs.
  Proof.
    intros I [a b] n ws; rewrite mem_reduceDeps; cbn [embedPkg]; split.
    - intro H; inversion H as [a0 b0 n0 vs HD Hb | | |]; subst.
      exists vs; auto.
    - intros (vs & HD & Hb & ->); apply DepsOrig; assumption.
  Qed.

  Lemma hasOwn_reduce : forall I p n vs,
      Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
      Prov (Vt.inst_prov I) n vs -> hasOwnb (reduceDeps I) p n = true.
  Proof.
    intros I p n vs HD Hb; apply hasOwnb_iff.
    exists (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
    apply own_reduce; exists vs; auto.
  Qed.

  Lemma liftProv_reduce : forall I,
      liftProv (reduceDeps I) =
      Lifting.restrictRead (Vt.inst_deps I) (Vt.inst_prov I).
  Proof.
    intro I; apply Vt.ProvidesRel.ext; intros [[m u] [n v]].
    rewrite mem_liftProv, Lifting.mem_restrictRead; split.
    - intros [p [ws [He Hw]]]; apply own_reduce in He.
      destruct He as (vs & HD & _ & ->).
      apply mem_selectorVersions in Hw.
      destruct Hw as [(m0 & w0 & v0 & HP & Hm & E) | (u0 & _ & _ & E)];
        [| discriminate E].
      injection E; intros; subst.
      split; [exact HP | exists p, vs; split; assumption].
    - intros [HP (p & vs & HD & Hm)].
      exists p, (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
      split.
      + apply own_reduce; exists vs; split; [exact HD |].
        split; [exists (m, u), v; split; assumption | reflexivity].
      + apply mem_selectorVersions; left; exists m, u, v; auto.
  Qed.

  Lemma ownOK_reduce : forall I p n vs,
      Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
      Prov (Vt.inst_prov I) n vs ->
      OwnOK (reduceReal I) (reduceDeps I) (liftProv (reduceDeps I)) p n
        (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
  Proof.
    intros I p n vs HD Hb; split; [| split].
    - intros m u v HPi Hm _.
      rewrite liftProv_reduce in HPi.
      apply Lifting.mem_restrictRead in HPi; destruct HPi as [HPi _].
      assert (Hm' : Vt.MemTop v vs).
      { destruct v as [x |]; [| exact Logic.I].
        cbn [Vt.MemTop] in Hm |- *.
        rewrite Lifting.liftVS_selectorVersions, Vt.VSet.inter_spec in Hm.
        exact (proj1 Hm). }
      split; [apply mem_selectorVersions; left; exists m, u, v; auto |].
      apply mem_reduceReal; eapply RealProvider; eassumption.
    - intros u Hu Hr.
      rewrite Lifting.liftVS_selectorVersions, Vt.VSet.inter_spec in Hu.
      destruct Hu as [Hu _]; apply embedPkg_mem_real in Hr.
      split; [apply mem_selectorVersions; right; exists u; auto |].
      apply mem_reduceReal; eapply RealDirect; eassumption.
    - intros w Hw Hs; apply mem_reduceReal in Hs.
      destruct w as [u | m u v]; cbn [selTarget fst snd]; split.
      + intros h ws He; apply mem_reduceDeps in He.
        inversion He; subst.
        split; [reflexivity | apply C.VSet.singleton_spec; reflexivity].
      + inversion Hs as [| | p0 n0 vs0 u0 HD0 Hb0 Hu0 HR0]; subst.
        exists (C.VSet.singleton (Version.Orig u)); split.
        * apply mem_reduceDeps; eapply DepsDirect; eassumption.
        * intros w' Hw' _; apply C.VSet.singleton_spec in Hw'; exact Hw'.
      + intros h ws He; apply mem_reduceDeps in He.
        inversion He; subst.
        split; [reflexivity | apply C.VSet.singleton_spec; reflexivity].
      + inversion Hs as [| p0 n0 vs0 m0 u0 v0 HD0 HP0 Hm0 |]; subst.
        exists (C.VSet.singleton (Version.Orig u)); split.
        * apply mem_reduceDeps; eapply DepsProvider; eassumption.
        * intros w' Hw' _; apply C.VSet.singleton_spec in Hw'; exact Hw'.
  Qed.

  Theorem recognises_reduce : forall I, recognisesb (reduce I) = true.
  Proof.
    intro I; apply recognises_iff; unfold Recognises, reduce;
      cbn [C.inst_real C.inst_deps C.inst_root]; split.
    - intros [q [h ws]] He; apply mem_reduceDeps in He.
      inversion He as [a b n vs HD Hb | a b n vs HD Hb
                      | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR];
        subst; cbn [EdgeOK].
      + intros _ Hp; apply Hb.
        rewrite origVS_embedVS, liftProv_reduce in Hp.
        destruct Hp as (q & v & Hq & Hm).
        apply Lifting.mem_restrictRead in Hq.
        exists q, v; split; [exact (proj1 Hq) | exact Hm].
      + split; [reflexivity |]; split.
        * destruct Hb as ([m w] & v & HP & Hm); exists m, w, v.
          apply mem_selectorVersions; left; exists m, w, v; auto.
        * intros _; apply ownOK_reduce; assumption.
      + intro Hd; exfalso; cbn [droppedb] in Hd.
        assert (Hb : Prov (Vt.inst_prov I) n vs)
          by (exists (m, w), v; split; assumption).
        rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
      + intro Hd; exfalso; cbn [droppedb] in Hd.
        rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
    - destruct (Vt.inst_root I) as [a b]; reflexivity.
  Qed.

  Theorem liftRec_reduce : forall I,
      liftRec (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intro I; unfold liftRec, reduce, embedW.
    cbn [C.inst_real C.inst_deps C.inst_root Lifting.normalForm
         Vt.inst_real Vt.inst_deps Vt.inst_prov Vt.inst_root].
    f_equal.
    - apply W.PackageSet.ext; intro q; rewrite mem_liftRecReal.
      unfold embedSW; rewrite SOsw.mem_map; split.
      + intros [Hq Hd]; apply mem_reduceReal in Hq.
        inversion Hq as [a b HR | p n vs m w v HD HP Hm
                        | p n vs u HD Hb Hu HR]; subst.
        * exists (a, b); split; [exact HR | reflexivity].
        * exfalso; cbn [droppedb] in Hd.
          assert (Hb : Prov (Vt.inst_prov I) n vs)
            by (exists (m, w), v; split; assumption).
          rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
        * exfalso; cbn [droppedb] in Hd.
          rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
      + intros [[a b] [Hp ->]]; split; [| reflexivity].
        apply mem_reduceReal; constructor; exact Hp.
    - apply W.Source.DependencyRel.ext; intros [q [h ws]].
      rewrite mem_liftDepsW; unfold embedDepsW; rewrite SOdw.mem_map.
      split.
      + intros [(p & n & ws0 & He & -> & -> & ->)
               | (ws0 & He & -> & Hd & Hnown)].
        * apply own_reduce in He; destruct He as (vs & HD & Hb & ->).
          exists (p, (n, Lifting.restrictVS (Vt.inst_real I)
                         (Vt.inst_prov I) n vs)).
          split; [apply Lifting.mem_restrictProvided; exists vs; auto |].
          cbn beta iota; unfold Lifting.restrictVS.
          rewrite (proj2 (provb_iff _ _ _) Hb),
            Lifting.liftVS_selectorVersions; reflexivity.
        * apply mem_reduceDeps in He.
          inversion He as [a b n vs HD Hb | a b n vs HD Hb
                          | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR];
            subst.
          -- exists ((a, b), (n, Lifting.restrictVS (Vt.inst_real I)
                                   (Vt.inst_prov I) n vs)).
             split; [apply Lifting.mem_restrictProvided; exists vs; auto |].
             cbn beta iota.
             rewrite (Lifting.restrictVS_unprovided _ _ _ _ Hb),
               cvW_embedVS; reflexivity.
          -- exfalso; exact (Hnown (a, b) n eq_refl eq_refl).
          -- exfalso; cbn [droppedb] in Hd.
             assert (Hb : Prov (Vt.inst_prov I) n vs)
               by (exists (m, w), v; split; assumption).
             rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
          -- exfalso; cbn [droppedb] in Hd.
             rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
      + intros [[p [n vs']] [Hin E]].
        apply Lifting.mem_restrictProvided in Hin.
        destruct Hin as (vs & HD & ->); cbn beta iota in E.
        injection E; intros; subst.
        destruct (provb (Vt.inst_prov I) n vs) eqn:Hb.
        * left; exists p, n,
            (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
          split; [apply own_reduce; exists vs; split; [exact HD |];
                  split; [apply provb_iff; exact Hb | reflexivity] |].
          split; [reflexivity | split; [reflexivity |]].
          unfold Lifting.restrictVS; rewrite Hb,
            Lifting.liftVS_selectorVersions; reflexivity.
        * right; exists (embedVS vs); split.
          -- rewrite embedPkgW_embedPkg; apply orig_reduce; exists vs.
             split; [exact HD | split; [| reflexivity]].
             rewrite <- provb_iff, Hb; discriminate.
          -- split; [unfold Lifting.restrictVS; rewrite Hb, cvW_embedVS;
                     reflexivity |].
             split; [rewrite embedPkgW_embedPkg; apply droppedb_embed |].
             intros p' n' _ E'; discriminate E'.
    - rewrite liftProv_reduce; reflexivity.
    - rewrite embedPkgW_embedPkg; reflexivity.
  Qed.

  Theorem lift_round_trip : forall I,
      lift (Vt.inst_root I) (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intro I; unfold lift; rewrite recognises_reduce; apply liftRec_reduce.
  Qed.

  Theorem structural_hyp_reduce : forall I,
      Vt.Source.FunctionalInName (Vt.inst_deps I) ->
      StructuralHyp (Vt.inst_root I) (reduce I).
  Proof.
    intros I Hfn _ p n ws ws' _ He He'.
    unfold reduce in He, He'; cbn [C.inst_deps] in He, He'.
    apply own_reduce in He, He'.
    destruct He as (vs & HD & _ & ->); destruct He' as (vs' & HD' & _ & ->).
    rewrite (Hfn _ _ _ _ HD HD'); reflexivity.
  Qed.

  Module AsCarryingLift <: IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip I (_ : Vt.AsLift.RoundTripHyp I) :
        lift (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I) =
        embedW (Vt.AsLift.normalForm I) := lift_round_trip I.
    Definition StructuralHyp := StructuralHyp.
    Definition structural_hyp_reduce I (_ : Vt.AsReduction.SoundnessHyp I)
        (H : Vt.AsReduction.CompletenessHyp I)
        (_ : Vt.AsLift.RoundTripHyp I) :
        StructuralHyp (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I) :=
      structural_hyp_reduce I H.
    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ H; exact (lift_correct_hyp x I' H). Qed.
  End AsCarryingLift.

  (* Per-name recognition.  A name n is recognised when the edges into
     its selectors and the edges into Orig n have the reduction's shape,
     given which other names are recognised: a carried selector of
     another name with an edge into Orig n must not meet a provide of n.
     The set of recognised names is the greatest fixpoint, reached by
     removing names from all the selector names of the instance. *)
  Definition droppedX (rec : N.t -> bool) (D' : C.DependencyRel.t)
      (q : C.Package.t) : bool :=
    match q with
    | (Name.Selector p n, _) => rec n && hasOwnb D' p n
    | _ => false
    end.

  Definition liftProvX (rec : N.t -> bool) (D' : C.DependencyRel.t) :
      Vt.ProvidesRel.t :=
    Vt.ProvidesRel.filter (fun '(_, (n, _)) => rec n) (liftProv D').

  Definition liftDepsX (rec : N.t -> bool) (D' : C.DependencyRel.t) :
      W.Source.DependencyRel.t :=
    SOcd.filterMap (fun e =>
        match e with
        | ((Name.Orig a, Version.Orig b), (Name.Selector p n, ws)) =>
            if PEqb.eqb p (a, b) && rec n
            then Some (embedPkgW p,
                       (Name.Orig n, embedVSW (Lifting.liftVS ws)))
            else Some (carryEdge e)
        | (q, _) => if droppedX rec D' q then None else Some (carryEdge e)
        end) D'.

  Definition liftX (rec : N.t -> bool) (I' : C.Inst) : W.Inst :=
    W.MkInst
      (SOd'.filterMap (fun q =>
          if droppedX rec (C.inst_deps I') q then None
          else Some (fromCore q))
         (C.inst_real I'))
      (liftDepsX rec (C.inst_deps I'))
      (embedProvW (liftProvX rec (C.inst_deps I')))
      (fromCore (C.inst_root I')).

  Module NS := Vt.Source.NSet.
  Module NSP := MSetProperties.WPropertiesOn N NS.
  Module SOdn := SetOps C.DependencyElt N C.DependencyRel NS.

  Definition selNames (D' : C.DependencyRel.t) : NS.t :=
    SOdn.filterMap (fun e =>
        match e with
        | (_, (Name.Selector _ n, _)) => Some n
        | _ => None
        end) D'.

  (* What does not depend on the other names: the edges into n's
     selectors, and the root. *)
  Definition localb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
      (r' : C.Package.t) (n : N.t) : bool :=
    C.DependencyRel.for_all (fun e =>
        match e with
        | (_, (Name.Selector _ n', _)) =>
            negb (NEqb.eqb n' n) || edgeOKb R' D' (liftProv D') e
        | _ => true
        end) D' &&
    match r' with
    | (Name.Selector p n', _) => negb (NEqb.eqb n' n && hasOwnb D' p n')
    | _ => true
    end.

  (* What does: the edges into Orig n from what the lift keeps. *)
  Definition origOKb (rec : N.t -> bool) (D' : C.DependencyRel.t)
      (n : N.t) : bool :=
    C.DependencyRel.for_all (fun e =>
        match e with
        | (q, (Name.Orig m, ws)) =>
            negb (NEqb.eqb m n) || droppedX rec D' q ||
            negb (provb (liftProv D') m (origVS ws))
        | _ => true
        end) D'.

  Definition step (D' : C.DependencyRel.t) (X : NS.t) : NS.t :=
    NS.filter (fun n => origOKb (fun m => NS.mem m X) D' n) X.

  Fixpoint iter (D' : C.DependencyRel.t) (k : nat) (X : NS.t) : NS.t :=
    match k with
    | O => X
    | S k' => iter D' k' (step D' X)
    end.

  Definition recSet (I' : C.Inst) : NS.t :=
    let X0 := NS.filter
                (localb (C.inst_real I') (C.inst_deps I') (C.inst_root I'))
                (selNames (C.inst_deps I')) in
    iter (C.inst_deps I') (S (NS.cardinal X0)) X0.

  Definition recN (I' : C.Inst) (n : N.t) : bool := NS.mem n (recSet I').

  Definition liftPN (_ : Vt.Package.t) (I' : C.Inst) : W.Inst :=
    liftX (recN I') I'.

  Definition OwnFINX (rec : N.t -> bool) (I' : C.Inst) : Prop :=
    forall p n ws ws', rec n = true ->
      C.PackageSet.In (embedPkg p) (C.inst_real I') ->
      C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws))
        (C.inst_deps I') ->
      C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws'))
        (C.inst_deps I') ->
      ws = ws'.

  Definition StructuralHypPN (_ : Vt.Package.t) (I' : C.Inst) : Prop :=
    OwnFINX (recN I') I'.

  (* What a set of recognised names must satisfy. *)
  Definition GoodX (rec : N.t -> bool) (I' : C.Inst) : Prop :=
    forall n, rec n = true ->
      (forall q p ws,
         C.DependencyRel.In (q, (Name.Selector p n, ws)) (C.inst_deps I') ->
         EdgeOK (C.inst_real I') (C.inst_deps I')
           (liftProv (C.inst_deps I')) (q, (Name.Selector p n, ws))) /\
      (forall p w, C.inst_root I' = (Name.Selector p n, w) ->
         hasOwnb (C.inst_deps I') p n = false) /\
      (forall q ws,
         C.DependencyRel.In (q, (Name.Orig n, ws)) (C.inst_deps I') ->
         droppedX rec (C.inst_deps I') q = false ->
         ~ Prov (liftProv (C.inst_deps I')) n (origVS ws)).

  Lemma mem_liftProvX : forall rec D' m u n v,
      Vt.ProvidesRel.In ((m, u), (n, v)) (liftProvX rec D') <->
      rec n = true /\ Vt.ProvidesRel.In ((m, u), (n, v)) (liftProv D').
  Proof.
    intros; unfold liftProvX; rewrite Vt.ProvidesRel.filter_spec'.
    cbv beta iota; tauto.
  Qed.

  Lemma provX_iff : forall rec D' n vs,
      Prov (liftProvX rec D') n vs <->
      rec n = true /\ Prov (liftProv D') n vs.
  Proof.
    intros rec D' n vs; split.
    - intros ([m u] & v & Hin & Hm); apply mem_liftProvX in Hin.
      destruct Hin as [Hr Hin]; split; [exact Hr | exists (m, u), v; auto].
    - intros [Hr ([m u] & v & Hin & Hm)]; exists (m, u), v; split;
        [apply mem_liftProvX; auto | exact Hm].
  Qed.

  Lemma droppedX_iff : forall rec D' q,
      droppedX rec D' q = true <->
      exists p n w, q = (Name.Selector p n, w) /\ rec n = true /\
        HasOwn D' p n.
  Proof.
    intros rec D' [[a | p n] w]; cbn [droppedX].
    - split; [intro E; discriminate E |].
      intros (p & n & w' & E & _); discriminate E.
    - rewrite andb_true_iff, hasOwnb_iff; split;
        [intros [Hr H]; exists p, n, w; auto |].
      intros (p' & n' & w' & E & Hr & H); injection E as -> -> ->; auto.
  Qed.

  Lemma droppedX_embed : forall rec D' p, droppedX rec D' (embedPkg p) = false.
  Proof. intros rec D' [a b]; reflexivity. Qed.

  Lemma mem_liftRealX : forall rec R' D' q,
      W.PackageSet.In q
        (SOd'.filterMap (fun q =>
           if droppedX rec D' q then None else Some (fromCore q)) R') <->
      C.PackageSet.In q R' /\ droppedX rec D' q = false.
  Proof.
    intros rec R' D' q; rewrite SOd'.mem_filterMap; split.
    - intros [q0 [Hq Hf]]; cbv beta in Hf.
      destruct (droppedX rec D' q0) eqn:E; [discriminate Hf |].
      injection Hf as <-; split; assumption.
    - intros [Hq Hd]; exists q; split; [exact Hq |]; cbv beta.
      rewrite Hd; reflexivity.
  Qed.

  Lemma mem_liftDepsX : forall rec D' q h ws,
      W.Source.DependencyRel.In (q, (h, ws)) (liftDepsX rec D') <->
      (exists p n ws0,
         C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws0)) D' /\
         rec n = true /\ q = embedPkgW p /\ h = Name.Orig n /\
         ws = embedVSW (Lifting.liftVS ws0)) \/
      (exists ws0, C.DependencyRel.In (q, (h, ws0)) D' /\ ws = cvW ws0 /\
         droppedX rec D' q = false /\
         (forall p n, q = embedPkg p -> h = Name.Selector p n ->
            rec n = false)).
  Proof.
    intros rec D' q h ws; unfold liftDepsX; rewrite SOcd.mem_filterMap.
    split.
    - intros [[q0 [h0 ws0]] [He Hf]].
      destruct q0 as [[a | k1 k2] [b | j1 j2 j3]];
        [destruct h0 as [m | p n] | | |];
        cbn [droppedX carryEdge] in Hf.
      + injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [reflexivity |]]].
        intros p n _ E; discriminate E.
      + destruct (PEqb.eqb p (a, b)) eqn:Ep;
          destruct (rec n) eqn:Er; cbn [andb] in Hf.
        * apply PEqb.eqb_true_iff in Ep; subst p.
          injection Hf; intros; subst; left; exists (a, b), n, ws0.
          split; [exact He | split; [exact Er |]].
          split; [reflexivity | split; reflexivity].
        * injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [reflexivity |]]].
          intros p' n' _ E'; injection E'; intros; subst; exact Er.
        * injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [reflexivity |]]].
          intros [c d] n' E E'; cbn [embedPkg fromCore] in E.
          injection E; intros; subst; injection E'; intros; subst.
          rewrite PEqb.eqb_refl in Ep; discriminate Ep.
        * injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [reflexivity |]]].
          intros p' n' _ E'; injection E'; intros; subst; exact Er.
      + injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [reflexivity |]]].
        intros [c d] n' E _; discriminate E.
      + destruct (rec k2 && hasOwnb D' k1 k2) eqn:Eh; [discriminate Hf |].
        injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [exact Eh |]]].
        intros [c d] n' E _; discriminate E.
      + destruct (rec k2 && hasOwnb D' k1 k2) eqn:Eh; [discriminate Hf |].
        injection Hf; intros; subst; right; exists ws0.
        split; [exact He | split; [reflexivity | split; [exact Eh |]]].
        intros [c d] n' E _; discriminate E.
    - intros [(p & n & ws0 & He & Hr & -> & -> & ->)
             | (ws0 & He & -> & Hd & Hown)].
      + exists (embedPkg p, (Name.Selector p n, ws0)); split; [exact He |].
        destruct p as [a b]; cbn beta iota delta [embedPkg].
        rewrite PEqb.eqb_refl, Hr; reflexivity.
      + exists (q, (h, ws0)); split; [exact He |].
        destruct q as [[a | k1 k2] [b | j1 j2 j3]];
          [destruct h as [m | p n] | | |];
          cbn [droppedX carryEdge] in Hd |- *; try reflexivity.
        * destruct (PEqb.eqb p (a, b)) eqn:Ep; [| reflexivity].
          apply PEqb.eqb_true_iff in Ep; subst p.
          rewrite (Hown (a, b) n eq_refl eq_refl); reflexivity.
        * rewrite Hd; reflexivity.
        * rewrite Hd; reflexivity.
  Qed.

  Lemma mem_backDeps_liftDepsX : forall rec D' p n vs,
      Vt.Source.DependencyRel.In (p, (n, vs))
        (backDeps (liftDepsX rec D')) <->
      (exists ws0,
         C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws0)) D' /\
         rec n = true /\ vs = Lifting.liftVS ws0) \/
      (exists ws, C.DependencyRel.In (embedPkg p, (Name.Orig n, ws)) D' /\
         vs = origVS ws).
  Proof.
    intros rec D' p n vs; unfold backDeps; rewrite SOwd.mem_filterMap.
    split.
    - intros [[q [h ws]] [Hin Hg]]; cbn beta iota in Hg.
      destruct (tryInvPkg q) as [p0 |] eqn:Eq; [| discriminate Hg].
      destruct h as [m | k1 k2]; [| discriminate Hg].
      injection Hg as E1 E2 E3; subst p0 m vs.
      apply tryInvPkg_some in Eq; subst q.
      apply mem_liftDepsX in Hin.
      destruct Hin as [(p' & n' & ws0 & He & Hr & E1 & E2 & E3)
                      | (ws0 & He & E1 & _ & _)].
      + rewrite embedPkgW_embedPkg in E1.
        apply embedPkg_injective in E1; injection E2 as E2; subst.
        left; exists ws0; split; [exact He | split; [exact Hr |]].
        apply backVS_embed.
      + subst ws; right; exists ws0; split; [exact He | apply backVS_cvW].
    - intros [(ws0 & He & Hr & ->) | (ws & He & ->)].
      + exists (embedPkgW p, (Name.Orig n, embedVSW (Lifting.liftVS ws0))).
        split; [apply mem_liftDepsX; left; exists p, n, ws0; auto |].
        cbn beta iota; rewrite tryInvPkg_embedW, backVS_embed; reflexivity.
      + exists (embedPkg p, (Name.Orig n, cvW ws)); split.
        * apply mem_liftDepsX; right; exists ws.
          split; [exact He | split; [reflexivity |]].
          split; [apply droppedX_embed | intros p' n' _ E; discriminate E].
        * cbn beta iota; rewrite tryInvPkg_embed, backVS_cvW; reflexivity.
  Qed.

  Lemma encode_liftX : forall rec R' D' r' S rho,
      encodeW (liftX rec (C.MkInst R' D' r')) S rho =
      C.PackageSet.union (SOe.map toCore S)
        (selectorsOf (backDeps (liftDepsX rec D')) (liftProvX rec D')
           (backS S) (backRho rho)).
  Proof.
    intros; unfold encodeW, liftX; cbn [W.inst_deps W.inst_prov
      C.inst_deps]; rewrite backProv_embed; reflexivity.
  Qed.

  Lemma snd_decode_liftX : forall rec R' D' r' S',
      snd (decodeW (liftX rec (C.MkInst R' D' r')) S') =
      embedRhoW (providersOf (backDeps (liftDepsX rec D'))
                   (liftProvX rec D') S').
  Proof.
    intros; unfold decodeW, liftX; cbn [snd W.inst_deps W.inst_prov
      C.inst_deps]; rewrite backProv_embed; reflexivity.
  Qed.

  Lemma prov_ownX : forall rec D' p n ws m u v, rec n = true ->
      C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' ->
      C.VSet.In (Version.Provider m u v) ws ->
      Prov (liftProvX rec D') n (Lifting.liftVS ws).
  Proof.
    intros rec D' p n ws m u v Hr He Hw; apply provX_iff.
    split; [exact Hr | exact (prov_own D' p n ws m u v He Hw)].
  Qed.

  Lemma recognised_liftX : forall rec I' p n, GoodX rec I' ->
      recognised (liftX rec I') p n = true <->
      rec n = true /\ HasOwn (C.inst_deps I') p n.
  Proof.
    intros rec [R' D' r'] p n HG; cbn [C.inst_deps C.inst_real] in *.
    rewrite recognised_spec; unfold liftX;
      cbn [W.inst_deps W.inst_prov C.inst_deps]; rewrite backProv_embed.
    split.
    - intros [vs [Hd Hb]]; apply mem_backDeps_liftDepsX in Hd.
      destruct Hd as [(ws0 & He & Hr & _) | (ws & He & ->)];
        [split; [exact Hr | exists ws0; exact He] |].
      apply provX_iff in Hb; destruct Hb as [Hr Hb]; exfalso.
      destruct (HG n Hr) as [_ [_ H2]].
      exact (H2 _ _ He (droppedX_embed rec D' p) Hb).
    - intros [Hr [ws He]]; exists (Lifting.liftVS ws); split.
      + apply mem_backDeps_liftDepsX; left; exists ws; auto.
      + destruct (HG n Hr) as [H1 _].
        destruct (H1 _ _ _ He) as [_ [(m & u & v & Hw) _]].
        exact (prov_ownX rec D' p n ws m u v Hr He Hw).
  Qed.

  Lemma mem_decode_liftX : forall rec I' S' q, GoodX rec I' ->
      W.PackageSet.In q (fst (decodeW (liftX rec I') S')) <->
      C.PackageSet.In q S' /\ droppedX rec (C.inst_deps I') q = false.
  Proof.
    intros rec I' S' q HG; unfold decodeW; cbn [fst].
    rewrite SOd'.mem_filterMap; split.
    - intros [q0 [Hq Hf]]; cbv beta in Hf.
      destruct q0 as [[a | p n] w].
      + injection Hf as <-; split; [exact Hq | reflexivity].
      + destruct (recognised (liftX rec I') p n) eqn:Er;
          [discriminate Hf |].
        injection Hf as <-; split; [exact Hq |]; cbn [droppedX fromCore].
        destruct (rec n && hasOwnb (C.inst_deps I') p n) eqn:Eh;
          [| reflexivity].
        apply andb_true_iff in Eh; destruct Eh as [Hr Eh].
        apply hasOwnb_iff in Eh.
        pose proof (proj2 (recognised_liftX rec I' p n HG) (conj Hr Eh)).
        congruence.
    - intros [Hq Hd]; exists q; split; [exact Hq |]; cbv beta.
      destruct q as [[a | p n] w]; [reflexivity |].
      cbn [droppedX] in Hd.
      destruct (recognised (liftX rec I') p n) eqn:Er; [| reflexivity].
      apply (recognised_liftX rec I' p n HG) in Er.
      destruct Er as [Hr Eh]; apply hasOwnb_iff in Eh.
      rewrite Hr, Eh in Hd; discriminate Hd.
  Qed.

  Lemma goodX_root : forall rec I', GoodX rec I' ->
      droppedX rec (C.inst_deps I') (C.inst_root I') = false.
  Proof.
    intros rec I' HG.
    destruct (C.inst_root I') as [[a | p n] w] eqn:Er; [reflexivity |].
    cbn [droppedX]; destruct (rec n) eqn:Hr; [| reflexivity].
    destruct (HG n Hr) as [_ [H3 _]]; rewrite (H3 p w Er); reflexivity.
  Qed.

  Theorem liftX_sound : forall rec I', GoodX rec I' -> OwnFINX rec I' ->
      forall S rho, W.IsResolution (liftX rec I') S rho ->
      C.IsResolution I' (encodeW (liftX rec I') S rho).
  Proof.
    intros rec [R' D' r'] HG Hfin S rho Hres.
    unfold GoodX in HG; cbn [C.inst_real C.inst_deps C.inst_root] in HG, Hfin.
    rewrite encode_liftX.
    destruct Hres as [Hsub HrS Hclo Huniq _ _].
    cbn [liftX W.inst_real W.inst_deps W.inst_prov W.inst_root
         C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hclo.
    assert (Hreal : forall q, W.PackageSet.In q S ->
              C.PackageSet.In q R' /\ droppedX rec D' q = false)
      by (intros q Hq; apply mem_liftRealX; exact (Hsub _ Hq)).
    assert (HbS : forall p, Vt.PackageSet.In p (backS S) ->
              C.PackageSet.In (embedPkg p) R')
      by (intros p Hp; apply mem_backS in Hp; exact (proj1 (Hreal _ Hp))).
    assert (Hown : forall p n ws, rec n = true ->
        W.PackageSet.In (embedPkg p) S ->
        C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' ->
        forall c, c = chooseSelector (backS S) (backRho rho)
                        (liftProvX rec D') p n (Lifting.liftVS ws) ->
        C.VSet.In c ws /\ C.PackageSet.In (Name.Selector p n, c) R' /\
        SelectorOK R' D' (Name.Selector p n, c) (selTarget n c) /\
        W.PackageSet.In (embedPkg (selTarget n c)) S).
    { intros p n ws Hr Hp He c Ec.
      destruct (HG n Hr) as [H1 _].
      destruct (H1 _ _ _ He) as [_ [_ Ho]].
      destruct (Ho (proj1 (Hreal _ Hp))) as [HoP [HoO HoS]].
      assert (Hd : W.Source.DependencyRel.In
                (embedPkgW p, (Name.Orig n, embedVSW (Lifting.liftVS ws)))
                (liftDepsX rec D'))
        by (apply mem_liftDepsX; left; exists p, n, ws; auto).
      assert (HpW : W.PackageSet.In (embedPkgW p) S)
        by (rewrite embedPkgW_embedPkg; exact Hp).
      assert (Hpre :
        (exists m w, Vt.PackageSet.In (m, w) (backS S) /\
           exists v, Vt.MemTop v (Lifting.liftVS ws) /\
             Vt.ProvidesRel.In ((m, w), (n, v)) (liftProvX rec D') /\
             Vt.ProviderRel.In ((m, w), (n, p)) (backRho rho)) \/
        (exists u, Vt.VSet.In u (Lifting.liftVS ws) /\
           Vt.PackageSet.In (n, u) (backS S))).
      { destruct (Hclo _ HpW _ _ Hd)
          as [(v & Hv & HvS) | (m' & w' & HqS & v' & Hm & HP & Hr')].
        - apply mem_embedVSW in Hv; destruct Hv as [u [Hu ->]].
          right; exists u; split; [exact Hu |]; apply mem_backS; exact HvS.
        - apply mem_embedProvW in HP.
          destruct HP as (m & u & n0 & v & HP & E1 & E2 & ->).
          injection E2 as <-.
          left; exists m, u; split.
          + apply mem_backS; rewrite <- embedPkgW_embedPkg, <- E1; exact HqS.
          + exists v; split; [apply memTop_embed; exact Hm |].
            split; [exact HP |]; apply mem_backRho.
            rewrite <- !embedPkgW_embedPkg, <- E1; exact Hr'. }
      destruct (chooseSelector_spec _ _ _ _ _ _ Hpre)
        as [(m & u & v & Ec' & HmS & Hm & HP)
           | (u & Ec' & Hu & HuS)];
        rewrite <- Ec in Ec'; clear Ec; subst c.
      - apply mem_liftProvX in HP; destruct HP as [_ HP].
        destruct (HoP m u v HP Hm (HbS _ HmS)) as [Hw Hs].
        split; [exact Hw | split; [exact Hs | split; [exact (HoS _ Hw Hs) |]]].
        apply mem_backS; exact HmS.
      - destruct (HoO u Hu (HbS _ HuS)) as [Hw Hs].
        split; [exact Hw | split; [exact Hs | split; [exact (HoS _ Hw Hs) |]]].
        apply mem_backS; exact HuS. }
    assert (Hsel : forall p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) (backDeps (liftDepsX rec D')) ->
        Prov (liftProvX rec D') n vs ->
        exists ws, C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D'
          /\ rec n = true /\ vs = Lifting.liftVS ws).
    { intros p n vs Hd Hb; apply mem_backDeps_liftDepsX in Hd.
      destruct Hd as [H | (ws & He & ->)]; [exact H |].
      apply provX_iff in Hb; destruct Hb as [Hr Hb]; exfalso.
      destruct (HG n Hr) as [_ [_ H2]].
      exact (H2 _ _ He (droppedX_embed rec D' p) Hb). }
    assert (Hmem : forall q, C.PackageSet.In q
        (C.PackageSet.union (SOe.map toCore S)
           (selectorsOf (backDeps (liftDepsX rec D')) (liftProvX rec D')
              (backS S) (backRho rho))) <->
        W.PackageSet.In q S \/
        exists p n ws,
          C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' /\
          rec n = true /\ W.PackageSet.In (embedPkg p) S /\
          q = (Name.Selector p n,
               chooseSelector (backS S) (backRho rho) (liftProvX rec D') p n
                 (Lifting.liftVS ws))).
    { intro q; rewrite C.PackageSet.union_spec, SOe.mem_map,
        mem_selectorsOf; split.
      - intros [[x [Hx ->]] | (p & n & vs & Hd & Hp & Hb & ->)];
          [left; exact Hx |].
        destruct (Hsel p n vs Hd Hb) as [ws [He [Hr ->]]].
        right; exists p, n, ws; split; [exact He | split; [exact Hr |]].
        split; [apply mem_backS; exact Hp | reflexivity].
      - intros [Hq | (p & n & ws & He & Hr & Hp & ->)];
          [left; exists q; split; [exact Hq | reflexivity] |].
        right; exists p, n, (Lifting.liftVS ws).
        split; [apply mem_backDeps_liftDepsX; left; exists ws; auto |].
        split; [apply mem_backS; exact Hp |].
        destruct (HG n Hr) as [H1 _].
        destruct (H1 _ _ _ He) as [_ [(m & u & v & Hw) _]].
        split; [exact (prov_ownX rec D' p n ws m u v Hr He Hw)
               | reflexivity]. }
    constructor; cbn [C.inst_real C.inst_deps C.inst_root].
    - intros q Hq; apply Hmem in Hq.
      destruct Hq as [Hq | (p & n & ws & He & Hr & Hp & ->)];
        [exact (proj1 (Hreal _ Hq)) |].
      exact (proj1 (proj2 (Hown p n ws Hr Hp He _ eq_refl))).
    - apply Hmem; left; exact HrS.
    - intros q Hq h ws He; apply Hmem in Hq.
      destruct Hq as [Hq | (p & n & ws0 & He0 & Hr0 & Hp & ->)].
      + destruct h as [m | p n].
        * assert (Hd : W.Source.DependencyRel.In (q, (Name.Orig m, cvW ws))
                    (liftDepsX rec D')).
          { apply mem_liftDepsX; right; exists ws.
            split; [exact He | split; [reflexivity |]].
            split; [exact (proj2 (Hreal _ Hq)) |].
            intros p n _ E; discriminate E. }
          destruct (Hclo _ Hq _ _ Hd)
            as [(v & Hv & HvS) | (m' & w' & _ & v' & Hm & HP & _)].
          -- exists v; split; [apply mem_cvW; exact Hv |].
             apply Hmem; left; exact HvS.
          -- exfalso; apply mem_embedProvW in HP.
             destruct HP as (m0 & u0 & n0 & v0 & HP & _ & E2 & ->).
             injection E2 as <-.
             apply mem_liftProvX in HP; destruct HP as [Hr HP].
             destruct (HG m Hr) as [_ [_ H2]].
             apply (H2 _ _ He (proj2 (Hreal _ Hq))).
             exists (m0, u0), v0; split; [exact HP |].
             apply memTop_cvW; exact Hm.
        * destruct (rec n) eqn:Hr.
          -- destruct (HG n Hr) as [H1 _].
             destruct (H1 _ _ _ He) as [-> [(m & u & v & Hw) _]].
             destruct (Hown p n ws Hr Hq He _ eq_refl) as [Hc _].
             eexists; split; [exact Hc |].
             apply Hmem; right; exists p, n, ws; auto.
          -- assert (Hd : W.Source.DependencyRel.In
                      (q, (Name.Selector p n, cvW ws)) (liftDepsX rec D')).
             { apply mem_liftDepsX; right; exists ws.
               split; [exact He | split; [reflexivity |]].
               split; [exact (proj2 (Hreal _ Hq)) |].
               intros p' n' _ E; injection E as _ <-; exact Hr. }
             destruct (Hclo _ Hq _ _ Hd)
               as [(v & Hv & HvS) | (m' & w' & _ & v' & _ & HP & _)].
             ++ exists v; split; [apply mem_cvW; exact Hv |].
                apply Hmem; left; exact HvS.
             ++ exfalso; apply mem_embedProvW in HP.
                destruct HP as (m0 & u0 & n0 & v0 & _ & _ & E2 & _).
                discriminate E2.
      + destruct (Hown p n ws0 Hr0 Hp He0 _ eq_refl)
          as [_ [_ [[Hall _] HtS]]].
        destruct (Hall h ws He) as [-> Hw].
        exists (Version.Orig (snd (selTarget n
          (chooseSelector (backS S) (backRho rho) (liftProvX rec D') p n
             (Lifting.liftVS ws0))))); split; [exact Hw |].
        apply Hmem; left; rewrite <- embed_fst_snd; exact HtS.
    - intros nm w w' H1 H2; apply Hmem in H1, H2.
      destruct H1 as [H1 | (p1 & n1 & ws1 & He1 & Hr1 & Hp1 & E1)];
        destruct H2 as [H2 | (p2 & n2 & ws2 & He2 & Hr2 & Hp2 & E2)].
      + exact (Huniq _ _ _ H1 H2).
      + exfalso; injection E2 as -> _.
        assert (Hd : droppedX rec D' (Name.Selector p2 n2, w) = true)
          by (apply droppedX_iff; exists p2, n2, w; split;
              [reflexivity | split; [exact Hr2 | exists ws2; exact He2]]).
        pose proof (proj2 (Hreal _ H1)) as Hf.
        cbn [droppedX] in Hd, Hf; congruence.
      + exfalso; injection E1 as -> _.
        assert (Hd : droppedX rec D' (Name.Selector p1 n1, w') = true)
          by (apply droppedX_iff; exists p1, n1, w'; split;
              [reflexivity | split; [exact Hr1 | exists ws1; exact He1]]).
        pose proof (proj2 (Hreal _ H2)) as Hf.
        cbn [droppedX] in Hd, Hf; congruence.
      + injection E1 as -> ->; injection E2 as Ep En ->; subst p2 n2.
        rewrite (Hfin _ _ _ _ Hr1 (proj1 (Hreal _ Hp1)) He1 He2).
        reflexivity.
  Qed.

  Theorem liftX_complete : forall rec I', GoodX rec I' ->
      forall S', C.IsResolution I' S' ->
      W.IsResolution (liftX rec I') (fst (decodeW (liftX rec I') S'))
        (snd (decodeW (liftX rec I') S')).
  Proof.
    intros rec [R' D' r'] HG S' HS'.
    pose proof (fun q => mem_decode_liftX rec _ S' q HG) as Hfst.
    pose proof (goodX_root rec _ HG) as Hroot.
    unfold GoodX in HG.
    cbn [C.inst_real C.inst_deps C.inst_root] in HG, Hroot, Hfst.
    rewrite snd_decode_liftX.
    set (F := fst (decodeW (liftX rec (C.MkInst R' D' r')) S')) in *.
    clearbody F.
    destruct HS' as [Hsub HrS Hdep Huniq].
    cbn [C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hdep.
    assert (Hsel : forall p n ws, rec n = true ->
        C.PackageSet.In (embedPkg p) S' ->
        C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' ->
        exists w, C.VSet.In w ws /\
          C.PackageSet.In (Name.Selector p n, w) S' /\
          C.PackageSet.In (embedPkg (selTarget n w)) S').
    { intros p n ws Hr Hp He.
      destruct (Hdep _ Hp _ _ He) as [w [Hw HwS]].
      destruct (HG n Hr) as [H1 _].
      destruct (H1 _ _ _ He) as [_ [_ Ho]].
      destruct (Ho (Hsub _ Hp)) as [_ [_ HoS]].
      destruct (HoS w Hw (Hsub _ HwS)) as [_ [ws' [He' Hpin]]].
      destruct (Hdep _ HwS _ _ He') as [w' [Hw' Hw'S]].
      exists w; split; [exact Hw |]; split; [exact HwS |].
      rewrite embed_fst_snd, <- (Hpin w' Hw' (Hsub _ Hw'S)); exact Hw'S. }
    constructor; cbn [liftX W.inst_real W.inst_deps W.inst_prov W.inst_root
      C.inst_real C.inst_deps C.inst_root].
    - intros q Hq; apply mem_liftRealX; apply Hfst in Hq.
      destruct Hq as [Hq Hd]; split; [exact (Hsub _ Hq) | exact Hd].
    - apply Hfst; split; [exact HrS | exact Hroot].
    - intros q Hq h ws Hd; apply Hfst in Hq; destruct Hq as [HqS Hqd].
      apply mem_liftDepsX in Hd.
      destruct Hd as [(p & n & ws0 & He & Hr & -> & -> & ->)
                     | (ws0 & He & -> & _ & Hnown)].
      + rewrite embedPkgW_embedPkg in HqS.
        destruct (Hsel p n ws0 Hr HqS He) as [w [Hw [HwS Ht]]].
        destruct w as [u | m u v]; cbn [selTarget] in Ht.
        * left; exists (Version.Orig u); split.
          -- apply mem_embedVSW; exists u; split; [| reflexivity].
             apply Lifting.mem_liftVS; left; exact Hw.
          -- apply Hfst; split; [exact Ht | reflexivity].
        * right; exists (Name.Orig m), (Version.Orig u).
          split; [apply Hfst; split; [exact Ht | reflexivity] |].
          assert (HP : Vt.ProvidesRel.In ((m, u), (n, v)) (liftProvX rec D')).
          { apply mem_liftProvX; split; [exact Hr |].
            apply mem_liftProv; exists p, ws0; split; assumption. }
          exists (embedTop v); split;
            [apply memTop_embed; exact (memTop_liftVS _ _ _ _ Hw) |].
          split.
          -- apply mem_embedProvW; exists m, u, n, v; auto.
          -- apply mem_embedRhoW; exists m, u, n, p.
             split; [| split; [reflexivity | split; reflexivity]].
             apply mem_providersOf; exists (Lifting.liftVS ws0).
             split; [apply mem_backDeps_liftDepsX; left; exists ws0; auto |].
             exists v; split; [exact (memTop_liftVS _ _ _ _ Hw) |].
             split; [exact HP | split; [exact HqS | exact HwS]].
      + destruct h as [m | p n].
        * destruct (Hdep _ HqS _ _ He) as [w [Hw HwS]].
          left; exists w; split; [apply mem_cvW; exact Hw |].
          apply Hfst; split; [exact HwS | reflexivity].
        * destruct (rec n) eqn:Hr.
          -- exfalso; destruct (HG n Hr) as [H1 _].
             destruct (H1 _ _ _ He) as [Eq _].
             rewrite (Hnown p n Eq eq_refl) in Hr; discriminate Hr.
          -- destruct (Hdep _ HqS _ _ He) as [w [Hw HwS]].
             left; exists w; split; [apply mem_cvW; exact Hw |].
             apply Hfst; split; [exact HwS |].
             cbn [droppedX]; rewrite Hr; reflexivity.
    - intros n v v' H1 H2; apply Hfst in H1, H2.
      exact (Huniq _ _ _ (proj1 H1) (proj1 H2)).
    - intros mm ww nn pp Hr; apply mem_embedRhoW in Hr.
      destruct Hr as (m & u & n & p & Hr & -> & -> & ->).
      apply mem_providersOf in Hr.
      destruct Hr as (vs & Hd & v & Hm & HP & HpS & HsS).
      apply mem_backDeps_liftDepsX in Hd.
      destruct Hd as [(ws0 & He & Hrn & ->) | (ws & He & ->)].
      + destruct (Hsel p n ws0 Hrn HpS He) as [w' [_ [Hw'S Ht]]].
        pose proof (Huniq _ _ _ Hw'S HsS) as E; subst w'.
        cbn [selTarget] in Ht.
        split; apply Hfst; split.
        * exact Ht.
        * reflexivity.
        * rewrite embedPkgW_embedPkg; exact HpS.
        * rewrite embedPkgW_embedPkg; apply droppedX_embed.
      + exfalso; apply mem_liftProvX in HP; destruct HP as [Hrn HP].
        destruct (HG n Hrn) as [_ [_ H2]].
        apply (H2 _ _ He (droppedX_embed rec D' p)).
        exists (m, u), v; split; assumption.
    - intros mm ww mm' ww' nn pp H1 H2.
      apply mem_embedRhoW in H1, H2.
      destruct H1 as (m1 & u1 & n1 & p1 & H1 & E1 & -> & ->).
      destruct H2 as (m2 & u2 & n2 & p2 & H2 & E2 & E3 & E4).
      injection E3 as E3; subst n2.
      apply embedPkgW_inj in E4; subst p2.
      apply mem_providersOf in H1, H2.
      destruct H1 as (vs1 & _ & v1 & _ & _ & _ & Hs1).
      destruct H2 as (vs2 & _ & v2 & _ & _ & _ & Hs2).
      pose proof (Huniq _ _ _ Hs1 Hs2) as E; injection E as <- <- _.
      rewrite E1, E2; reflexivity.
  Qed.

  (* The fixpoint. *)

  Lemma mem_selNames : forall D' n,
      NS.In n (selNames D') <->
      exists q p ws, C.DependencyRel.In (q, (Name.Selector p n, ws)) D'.
  Proof.
    intros D' n; unfold selNames; rewrite SOdn.mem_filterMap; split.
    - intros [[q [[m | p n'] ws]] [He Hf]]; cbn beta iota in Hf;
        [discriminate Hf |].
      injection Hf as ->; exists q, p, ws; exact He.
    - intros (q & p & ws & He); exists (q, (Name.Selector p n, ws)).
      split; [exact He | reflexivity].
  Qed.

  Lemma localb_iff : forall R' D' r' n,
      localb R' D' r' n = true <->
      (forall q p ws, C.DependencyRel.In (q, (Name.Selector p n, ws)) D' ->
         EdgeOK R' D' (liftProv D') (q, (Name.Selector p n, ws))) /\
      (forall p w, r' = (Name.Selector p n, w) -> hasOwnb D' p n = false).
  Proof.
    intros R' D' r' n; unfold localb.
    rewrite andb_true_iff, C.DependencyRel.for_all_spec'.
    split; intros [H1 H2]; split.
    - intros q p ws He; specialize (H1 _ He); cbv beta iota in H1.
      rewrite NEqb.eqb_refl in H1; cbn [negb orb] in H1.
      apply edgeOKb_iff; exact H1.
    - intros p w Er; rewrite Er in H2; cbv beta iota in H2.
      rewrite NEqb.eqb_refl in H2; cbn [andb] in H2.
      apply negb_true_iff in H2; exact H2.
    - intros [q [[m | p n'] ws]] He; cbv beta iota; [reflexivity |].
      destruct (NEqb.eqb n' n) eqn:E; cbn [negb orb]; [| reflexivity].
      apply NEqb.eqb_true_iff in E; subst n'.
      apply edgeOKb_iff; exact (H1 _ _ _ He).
    - destruct r' as [[a | p n'] w]; cbv beta iota; [reflexivity |].
      destruct (NEqb.eqb n' n) eqn:E; cbn [andb negb]; [| reflexivity].
      apply NEqb.eqb_true_iff in E; subst n'.
      rewrite (H2 p w eq_refl); reflexivity.
  Qed.

  Lemma origOKb_iff : forall rec D' n,
      origOKb rec D' n = true <->
      (forall q ws, C.DependencyRel.In (q, (Name.Orig n, ws)) D' ->
         droppedX rec D' q = false -> ~ Prov (liftProv D') n (origVS ws)).
  Proof.
    intros rec D' n; unfold origOKb; rewrite C.DependencyRel.for_all_spec'.
    split.
    - intros H q ws He Hd Hp; specialize (H _ He); cbv beta iota in H.
      rewrite NEqb.eqb_refl, Hd in H; cbn [negb orb] in H.
      apply provb_iff in Hp; rewrite Hp in H; discriminate H.
    - intros H [q [[m | p n'] ws]] He; cbv beta iota; [| reflexivity].
      destruct (NEqb.eqb m n) eqn:E; cbn [negb orb]; [| reflexivity].
      apply NEqb.eqb_true_iff in E; subst m.
      destruct (droppedX rec D' q) eqn:Ed; cbn [orb]; [reflexivity |].
      apply negb_true_iff.
      destruct (provb (liftProv D') n (origVS ws)) eqn:Ep; [| reflexivity].
      exfalso; apply (H q ws He Ed); apply provb_iff; exact Ep.
  Qed.

  Lemma step_sub : forall D' X, NS.Subset (step D' X) X.
  Proof.
    intros D' X n Hn; unfold step in Hn; apply NS.filter_spec' in Hn.
    exact (proj1 Hn).
  Qed.

  Lemma iter_sub : forall D' k X, NS.Subset (iter D' k X) X.
  Proof.
    intros D' k; induction k as [| k IH]; intros X n Hn; cbn [iter] in Hn;
      [exact Hn |].
    apply (step_sub D' X); apply (IH (step D' X)); exact Hn.
  Qed.

  Lemma fix_iter : forall D' k X, step D' X = X -> iter D' k X = X.
  Proof.
    intros D' k; induction k as [| k IH]; intros X Hs; cbn [iter];
      [reflexivity |].
    rewrite Hs; apply IH; exact Hs.
  Qed.

  Lemma step_all : forall D' X,
      (forall n, NS.In n X -> origOKb (fun m => NS.mem m X) D' n = true) ->
      step D' X = X.
  Proof.
    intros D' X H; apply NS.ext; intro n; unfold step.
    rewrite NS.filter_spec'; split; [tauto |].
    intro Hn; split; [exact Hn | apply H; exact Hn].
  Qed.

  Lemma iter_fix : forall D' k X, NS.cardinal X < k ->
      step D' (iter D' k X) = iter D' k X.
  Proof.
    intros D' k; induction k as [| k IH]; intros X Hc; [lia |].
    cbn [iter].
    destruct (NS.exists_ (fun n => negb (origOKb (fun m => NS.mem m X) D' n))
                X) eqn:Ex.
    - apply NS.exists_spec' in Ex; destruct Ex as [n [Hn Hb]].
      apply negb_true_iff in Hb.
      assert (Hlt : NS.cardinal (step D' X) < NS.cardinal X).
      { apply NSP.subset_cardinal_lt with (x := n);
          [apply step_sub | exact Hn |].
        intro H; unfold step in H; apply NS.filter_spec' in H.
        destruct H as [_ H]; congruence. }
      apply IH; lia.
    - assert (Hs : step D' X = X).
      { apply step_all; intros n Hn.
        destruct (origOKb (fun m => NS.mem m X) D' n) eqn:E; [reflexivity |].
        exfalso.
        assert (Ht : NS.exists_ (fun n =>
                       negb (origOKb (fun m => NS.mem m X) D' n)) X = true).
        { apply NS.exists_spec'; exists n; split; [exact Hn |].
          rewrite E; reflexivity. }
        congruence. }
      rewrite Hs, (fix_iter D' k X Hs); exact Hs.
  Qed.

  Theorem recN_good : forall I', GoodX (recN I') I'.
  Proof.
    intros I' n Hr; unfold recN in Hr; apply NS.mem_spec in Hr.
    assert (Hfix : step (C.inst_deps I') (recSet I') = recSet I')
      by (unfold recSet; cbv zeta; apply iter_fix; lia).
    assert (Hn : NS.In n (step (C.inst_deps I') (recSet I')))
      by (rewrite Hfix; exact Hr).
    unfold step in Hn; apply NS.filter_spec' in Hn.
    destruct Hn as [_ Hc]; pose proof (proj1 (origOKb_iff _ _ _) Hc) as Hc'.
    unfold recSet in Hr; cbv zeta in Hr.
    apply iter_sub in Hr; apply NS.filter_spec' in Hr.
    destruct Hr as [_ Hl]; apply localb_iff in Hl.
    destruct Hl as [H1 H3]; split; [exact H1 | split; [exact H3 |]].
    exact Hc'.
  Qed.

  Theorem liftPN_correct : forall x I', StructuralHypPN x I' ->
      Sound (liftPN x I') I' /\ Complete (liftPN x I') I'.
  Proof.
    intros x I' H; unfold liftPN; split.
    - intros S rho Hr; exact (liftX_sound _ _ (recN_good I') H S rho Hr).
    - intros S' HS'; exact (liftX_complete _ _ (recN_good I') S' HS').
  Qed.

  (* Round-Trip: on a reduction output every selector name is
     recognised. *)
  Theorem recN_reduce : forall I p n, HasOwn (reduceDeps I) p n ->
      recN (reduce I) n = true.
  Proof.
    intros I p n Hown.
    pose proof (proj1 (recognises_iff (reduce I)) (recognises_reduce I))
      as [Hedge _].
    unfold reduce in Hedge |- *; unfold recN, recSet;
      cbn [C.inst_real C.inst_deps C.inst_root] in Hedge |- *; cbv zeta.
    set (X0 := NS.filter (localb (reduceReal I) (reduceDeps I)
                            (embedPkg (Vt.inst_root I)))
                 (selNames (reduceDeps I))).
    assert (Hloc : forall m, NS.In m (selNames (reduceDeps I)) ->
              NS.In m X0).
    { intros m Hm; unfold X0; apply NS.filter_spec'; split; [exact Hm |].
      apply localb_iff; split.
      - intros q p' ws He; exact (Hedge _ He).
      - intros p' w E; destruct (Vt.inst_root I); discriminate E. }
    assert (Hs : step (reduceDeps I) X0 = X0).
    { apply step_all; intros m Hm; apply origOKb_iff.
      intros q ws He Hd; apply (Hedge _ He).
      destruct q as [[a | p' n'] w]; [reflexivity |].
      cbn [droppedX] in Hd; cbn [droppedb].
      destruct (hasOwnb (reduceDeps I) p' n') eqn:Eh; [| reflexivity].
      exfalso.
      assert (Hn' : NS.In n' X0).
      { apply Hloc, mem_selNames; apply hasOwnb_iff in Eh.
        destruct Eh as [ws' He']; exists (embedPkg p'), p', ws'; exact He'. }
      apply NS.mem_spec in Hn'; rewrite Hn' in Hd; discriminate Hd. }
    rewrite (fix_iter _ _ X0 Hs); apply NS.mem_spec, Hloc.
    apply mem_selNames; destruct Hown as [ws He].
    exists (embedPkg p), p, ws; exact He.
  Qed.

  Theorem liftX_reduce : forall rec I,
      (forall p n, HasOwn (reduceDeps I) p n -> rec n = true) ->
      liftX rec (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intros rec I Hrec; unfold liftX, reduce, embedW.
    cbn [C.inst_real C.inst_deps C.inst_root Lifting.normalForm
         Vt.inst_real Vt.inst_deps Vt.inst_prov Vt.inst_root].
    assert (Hdrop : forall p n vs w,
        Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
        Prov (Vt.inst_prov I) n vs ->
        droppedX rec (reduceDeps I) (Name.Selector p n, w) = true).
    { intros p n vs w HD Hb; cbn [droppedX].
      pose proof (hasOwn_reduce I p n vs HD Hb) as Eh; rewrite Eh.
      rewrite (Hrec p n (proj1 (hasOwnb_iff _ _ _) Eh)); reflexivity. }
    f_equal.
    - apply W.PackageSet.ext; intro q; rewrite mem_liftRealX.
      unfold embedSW; rewrite SOsw.mem_map; split.
      + intros [Hq Hd]; apply mem_reduceReal in Hq.
        inversion Hq as [a b HR | p n vs m w v HD HP Hm
                        | p n vs u HD Hb Hu HR]; subst.
        * exists (a, b); split; [exact HR | reflexivity].
        * exfalso.
          assert (Hb : Prov (Vt.inst_prov I) n vs)
            by (exists (m, w), v; split; assumption).
          rewrite (Hdrop _ _ _ _ HD Hb) in Hd; discriminate Hd.
        * exfalso; rewrite (Hdrop _ _ _ _ HD Hb) in Hd; discriminate Hd.
      + intros [[a b] [Hp ->]]; split; [| reflexivity].
        apply mem_reduceReal; constructor; exact Hp.
    - apply W.Source.DependencyRel.ext; intros [q [h ws]].
      rewrite mem_liftDepsX; unfold embedDepsW; rewrite SOdw.mem_map.
      split.
      + intros [(p & n & ws0 & He & Hr & -> & -> & ->)
               | (ws0 & He & -> & Hd & Hnown)].
        * apply own_reduce in He; destruct He as (vs & HD & Hb & ->).
          exists (p, (n, Lifting.restrictVS (Vt.inst_real I)
                         (Vt.inst_prov I) n vs)).
          split; [apply Lifting.mem_restrictProvided; exists vs; auto |].
          cbn beta iota; unfold Lifting.restrictVS.
          rewrite (proj2 (provb_iff _ _ _) Hb),
            Lifting.liftVS_selectorVersions; reflexivity.
        * apply mem_reduceDeps in He.
          inversion He as [a b n vs HD Hb | a b n vs HD Hb
                          | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR];
            subst.
          -- exists ((a, b), (n, Lifting.restrictVS (Vt.inst_real I)
                                   (Vt.inst_prov I) n vs)).
             split; [apply Lifting.mem_restrictProvided; exists vs; auto |].
             cbn beta iota.
             rewrite (Lifting.restrictVS_unprovided _ _ _ _ Hb),
               cvW_embedVS; reflexivity.
          -- exfalso.
             assert (Hr : rec n = true).
             { apply (Hrec (a, b)); apply hasOwnb_iff.
               exact (hasOwn_reduce I (a, b) n vs HD Hb). }
             rewrite (Hnown (a, b) n eq_refl eq_refl) in Hr; discriminate Hr.
          -- exfalso.
             assert (Hb : Prov (Vt.inst_prov I) n vs)
               by (exists (m, w), v; split; assumption).
             rewrite (Hdrop _ _ _ _ HD Hb) in Hd; discriminate Hd.
          -- exfalso; rewrite (Hdrop _ _ _ _ HD Hb) in Hd; discriminate Hd.
      + intros [[p [n vs']] [Hin E]].
        apply Lifting.mem_restrictProvided in Hin.
        destruct Hin as (vs & HD & ->); cbn beta iota in E.
        injection E; intros; subst.
        destruct (provb (Vt.inst_prov I) n vs) eqn:Hb.
        * left; exists p, n,
            (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
          split; [apply own_reduce; exists vs; split; [exact HD |];
                  split; [apply provb_iff; exact Hb | reflexivity] |].
          split; [apply (Hrec p); apply hasOwnb_iff;
                  exact (hasOwn_reduce I p n vs HD (proj1 (provb_iff _ _ _)
                           Hb)) |].
          split; [reflexivity | split; [reflexivity |]].
          unfold Lifting.restrictVS; rewrite Hb,
            Lifting.liftVS_selectorVersions; reflexivity.
        * right; exists (embedVS vs); split.
          -- rewrite embedPkgW_embedPkg; apply orig_reduce; exists vs.
             split; [exact HD | split; [| reflexivity]].
             rewrite <- provb_iff, Hb; discriminate.
          -- split; [unfold Lifting.restrictVS; rewrite Hb, cvW_embedVS;
                     reflexivity |].
             split; [rewrite embedPkgW_embedPkg; apply droppedX_embed |].
             intros p' n' _ E'; discriminate E'.
    - assert (E : liftProvX rec (reduceDeps I) = liftProv (reduceDeps I)).
      { apply Vt.ProvidesRel.ext; intros [[m u] [n v]].
        rewrite mem_liftProvX; split; [intros [_ H]; exact H |].
        intro H; split; [| exact H].
        apply mem_liftProv in H; destruct H as [p [ws [He _]]].
        apply (Hrec p); exists ws; exact He. }
      rewrite E, liftProv_reduce; reflexivity.
    - rewrite embedPkgW_embedPkg; reflexivity.
  Qed.

  Theorem liftPN_round_trip : forall I,
      liftPN (Vt.inst_root I) (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intro I; unfold liftPN; apply liftX_reduce.
    intros p n H; exact (recN_reduce I p n H).
  Qed.

  Theorem structural_hyp_reduce_PN : forall I,
      Vt.Source.FunctionalInName (Vt.inst_deps I) ->
      StructuralHypPN (Vt.inst_root I) (reduce I).
  Proof.
    intros I Hfn p n ws ws' _ _ He He'.
    unfold reduce in He, He'; cbn [C.inst_deps] in He, He'.
    apply own_reduce in He, He'.
    destruct He as (vs & HD & _ & ->); destruct He' as (vs' & HD' & _ & ->).
    rewrite (Hfn _ _ _ _ HD HD'); reflexivity.
  Qed.

  Module AsCarryingLiftPN <: IsCarryingLift.
    Definition lift := liftPN.
    Definition lift_round_trip I (_ : Vt.AsLift.RoundTripHyp I) :
        lift (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I) =
        embedW (Vt.AsLift.normalForm I) := liftPN_round_trip I.
    Definition StructuralHyp := StructuralHypPN.
    Definition structural_hyp_reduce I (_ : Vt.AsReduction.SoundnessHyp I)
        (H : Vt.AsReduction.CompletenessHyp I)
        (_ : Vt.AsLift.RoundTripHyp I) :
        StructuralHyp (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I) :=
      structural_hyp_reduce_PN I H.
    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ H; exact (liftPN_correct x I' H). Qed.
  End AsCarryingLiftPN.

  (* Where the all-or-nothing lift recognises the instance, the per-name
     lift recognises every selector name; so its restriction is at least
     as strong. *)
  Theorem recN_recognised : forall I' p n, recognisesb I' = true ->
      HasOwn (C.inst_deps I') p n -> recN I' n = true.
  Proof.
    intros [R' D' r'] p n HR Hown.
    apply recognises_iff in HR; destruct HR as [Hedge Hroot].
    unfold recN, recSet;
      cbn [C.inst_real C.inst_deps C.inst_root] in Hedge, Hroot, Hown |- *.
    cbv zeta.
    set (X0 := NS.filter (localb R' D' r') (selNames D')).
    assert (Hloc : forall m, NS.In m (selNames D') -> NS.In m X0).
    { intros m Hm; unfold X0; apply NS.filter_spec'; split; [exact Hm |].
      apply localb_iff; split.
      - intros q p' ws He; exact (Hedge _ He).
      - intros p' w E; rewrite E in Hroot; exact Hroot. }
    assert (Hs : step D' X0 = X0).
    { apply step_all; intros m Hm; apply origOKb_iff.
      intros q ws He Hd; apply (Hedge _ He).
      destruct q as [[a | p' n'] w]; [reflexivity |].
      cbn [droppedX] in Hd; cbn [droppedb].
      destruct (hasOwnb D' p' n') eqn:Eh; [| reflexivity].
      exfalso.
      assert (Hn' : NS.In n' X0).
      { apply Hloc, mem_selNames; apply hasOwnb_iff in Eh.
        destruct Eh as [ws' He']; exists (embedPkg p'), p', ws'; exact He'. }
      apply NS.mem_spec in Hn'; rewrite Hn' in Hd; discriminate Hd. }
    rewrite (fix_iter _ _ X0 Hs); apply NS.mem_spec, Hloc.
    apply mem_selNames; destruct Hown as [ws He].
    exists (embedPkg p), p, ws; exact He.
  Qed.

  Theorem hypPN_hyp : forall x I', StructuralHypPN x I' -> StructuralHyp x I'.
  Proof.
    intros x I' H HR p n ws ws' Hp He He'.
    apply (H p n ws ws'); [| exact Hp | exact He | exact He'].
    apply (recN_recognised I' p n HR); exists ws; exact He.
  Qed.

  (* The merged lift: the per-name lift on the core instance with each
     package's edges at one name intersected.  Merging keeps the core
     resolutions, so correctness transfers, and own selector edges then
     agree.  A reduction of a source functional in name is already
     merged.  Core's merge, by comparison rather than eq_dec, so that it
     reduces on examples. *)
  Module SOcdd := SetOps C.DependencyElt C.DependencyElt C.DependencyRel
    C.DependencyRel.
  Module SOcdv := SetOps C.DependencyElt VersionOT C.DependencyRel C.VSet.
  Module HEqb := UOTEqb NameOT.

  Definition atb (p : C.Package.t) (n : Name.t) (e : C.DependencyElt.t) :
      bool :=
    cpeqb (fst e) p && HEqb.eqb (fst (snd e)) n.

  Definition mergedVSc (D : C.DependencyRel.t) (p : C.Package.t)
      (n : Name.t) : C.VSet.t :=
    C.VSet.filter (fun v => C.DependencyRel.for_all
        (fun e => negb (atb p n e) || C.VSet.mem v (snd (snd e))) D)
      (SOcdv.unionMap (fun e => if atb p n e then snd (snd e)
                                else C.VSet.empty) D).

  Definition mergeC (D : C.DependencyRel.t) : C.DependencyRel.t :=
    SOcdd.map (fun e =>
        (fst e, (fst (snd e), mergedVSc D (fst e) (fst (snd e))))) D.

  Definition mergeCore (I' : C.Inst) : C.Inst :=
    C.MkInst (C.inst_real I') (mergeC (C.inst_deps I')) (C.inst_root I').

  Definition liftM (x : Vt.Package.t) (I' : C.Inst) : W.Inst :=
    liftPN x (mergeCore I').

  Lemma atb_iff : forall p n e,
      atb p n e = true <-> fst e = p /\ fst (snd e) = n.
  Proof.
    intros p n e; unfold atb.
    rewrite andb_true_iff, cpeqb_iff, HEqb.eqb_true_iff; reflexivity.
  Qed.

  Lemma mergedVSc_eq : forall D p n,
      mergedVSc D p n = C.Merge.mergedVS D p n.
  Proof.
    intros D p n; apply C.VSet.ext; intro v.
    rewrite C.Merge.mem_mergedVS; unfold mergedVSc.
    rewrite C.VSet.filter_spec',
      (SOcdv.mem_unionMap_if (atb p n) (fun e => snd (snd e))).
    cbn beta; rewrite C.DependencyRel.for_all_spec'.
    split.
    - intros [([q [m vs]] & He & Ha & Hv) Hall].
      apply atb_iff in Ha; cbn [fst snd] in Ha, Hv; destruct Ha as [-> ->].
      split; [exists vs; exact He |].
      intros vs' H'; specialize (Hall _ H'); cbn beta in Hall.
      assert (Ea : atb p n (p, (n, vs')) = true) by (apply atb_iff; auto).
      rewrite Ea in Hall; cbn [negb orb fst snd] in Hall.
      apply C.VSet.mem_spec; exact Hall.
    - intros [[vs0 H0] Hall]; split.
      + exists (p, (n, vs0)); split; [exact H0 |].
        split; [apply atb_iff; auto | exact (Hall _ H0)].
      + intros [q [m vs]] He; cbn beta.
        destruct (atb p n (q, (m, vs))) eqn:Ea; [| reflexivity].
        apply atb_iff in Ea; cbn [fst snd] in Ea; destruct Ea as [-> ->].
        cbn [negb orb fst snd]; apply C.VSet.mem_spec; exact (Hall _ He).
  Qed.

  Lemma mergeC_eq : forall D, mergeC D = C.Merge.merge D.
  Proof.
    intro D; apply C.DependencyRel.ext; intros [p [n vs]].
    rewrite C.Merge.mem_merge; unfold mergeC; rewrite SOcdd.mem_map; split.
    - intros [[q [m vs0]] [He E]]; cbn [fst snd] in E.
      injection E as -> -> ->.
      split; [exists vs0; exact He | apply mergedVSc_eq].
    - intros [[vs0 H0] ->]; exists (p, (n, vs0)); split; [exact H0 |].
      cbn [fst snd]; rewrite mergedVSc_eq; reflexivity.
  Qed.

  Lemma merge_fin : forall D, C.FunctionalInName D -> C.Merge.merge D = D.
  Proof.
    intros D Hfn; apply C.DependencyRel.ext; intros [p [n vs]].
    rewrite C.Merge.mem_merge; split.
    - intros [[vs0 H0] ->].
      replace (C.Merge.mergedVS D p n) with vs0; [exact H0 |].
      apply C.VSet.ext; intro v; rewrite C.Merge.mem_mergedVS; split.
      + intro Hv; split; [exists vs0; exact H0 |].
        intros vs' H'; rewrite <- (Hfn _ _ _ _ H0 H'); exact Hv.
      + intros [_ Hall]; exact (Hall _ H0).
    - intro H; split; [exists vs; exact H |].
      apply C.VSet.ext; intro v; rewrite C.Merge.mem_mergedVS; split.
      + intro Hv; split; [exists vs; exact H |].
        intros vs' H'; rewrite <- (Hfn _ _ _ _ H H'); exact Hv.
      + intros [_ Hall]; exact (Hall _ H).
  Qed.

  Lemma reduceDeps_fin : forall I,
      Vt.Source.FunctionalInName (Vt.inst_deps I) ->
      C.FunctionalInName (reduceDeps I).
  Proof.
    intros I Hfn q h ws ws' H1 H2.
    apply mem_reduceDeps in H1, H2.
    inversion H1; subst; inversion H2; subst; try reflexivity;
      match goal with
      | A : Vt.Source.DependencyRel.In (?p, (?n, ?a)) _,
        B : Vt.Source.DependencyRel.In (?p, (?n, ?b)) _ |- _ =>
          rewrite (Hfn _ _ _ _ A B); reflexivity
      end.
  Qed.

  Theorem liftM_round_trip : forall I,
      Vt.Source.FunctionalInName (Vt.inst_deps I) ->
      liftM (Vt.inst_root I) (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intros I Hfn; unfold liftM, mergeCore.
    change (C.inst_deps (reduce I)) with (reduceDeps I).
    rewrite mergeC_eq, (merge_fin _ (reduceDeps_fin I Hfn)).
    exact (liftPN_round_trip I).
  Qed.

  Lemma mergeCore_resolution : forall I' S,
      C.IsResolution (mergeCore I') S <-> C.IsResolution I' S.
  Proof.
    intros I' S; unfold mergeCore; rewrite mergeC_eq.
    exact (C.Merge.merge_resolution_iff I' S).
  Qed.

  Theorem liftM_correct : forall x I',
      Sound (liftM x I') I' /\ Complete (liftM x I') I'.
  Proof.
    intros x I'; unfold liftM.
    assert (H : StructuralHypPN x (mergeCore I')).
    { intros p n ws ws' _ _ He He'.
      unfold mergeCore in He, He'; cbn [C.inst_deps] in He, He'.
      rewrite mergeC_eq in He, He'.
      exact (C.Merge.merge_functionalInName _ _ _ _ _ He He'). }
    destruct (liftPN_correct x _ H) as [Hs Hc]; split.
    - intros S rho Hr; apply mergeCore_resolution; exact (Hs S rho Hr).
    - intros S' HS'; apply Hc, mergeCore_resolution; exact HS'.
  Qed.

  Module AsCarryingLiftMerged <: IsCarryingLift.
    Definition lift := liftM.
    Definition lift_round_trip I (H : Vt.AsLift.RoundTripHyp I) :
        lift (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I) =
        embedW (Vt.AsLift.normalForm I) := liftM_round_trip I H.
    Definition StructuralHyp (_ : Vt.AsLift.LiftInput) (_ : C.Inst) : Prop :=
      True.
    Definition structural_hyp_reduce I (_ : Vt.AsReduction.SoundnessHyp I)
        (_ : Vt.AsReduction.CompletenessHyp I)
        (_ : Vt.AsLift.RoundTripHyp I) :
        StructuralHyp (Vt.AsLift.liftInput I) (Vt.AsReduction.reduce I) :=
      Logic.I.
    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ _; exact (liftM_correct x I'). Qed.
  End AsCarryingLiftMerged.
End CarryVirtual.

Module NatCarry := CarryVirtual Nat_as_OT Nat_as_OT.

(* Attack 3's H1.  The source instance below is not functional in name:
   it has a resolution and its reduction has none, since the root's
   selector would need two versions.  Round-Trip no longer covers it. *)
Module BadSource.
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
End BadSource.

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

  (* (e) Attack 3's H1: the reduction of BadSource.Ibad, where (0,0)
     needs 1 at 1 and 1 at 2, both provided by (2,0).  The
     all-or-nothing lift recognises it and is the embedded normal form,
     which has a resolution; the core has none.  Its StructuralHyp
     excludes it. *)
  Definition eCore := R.reduce BadSource.Ibad.
  Definition eJ := S.lift (0, 0) eCore.

  Example e_recognised : S.recognisesb eCore = true.
  Proof. reflexivity. Qed.
  Example e_lift :
    sameW eJ (S.embedW (R.Lifting.normalForm BadSource.Ibad)) = true.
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

(* StructuralHyp on either side, and what the lift does there. *)
Module Liftability.
  Import Examples.
  Module L := NatCarry.AsCarryingLift.

  (* (e), outside: liftable and recognised, and the root's own selector
     edges disagree. *)
  Definition e_liftable : NatCarry.Liftable (0, 0) eCore :=
    BadSource.liftable.

  Theorem e_not_fin : ~ NatCarry.OwnFIN eCore.
  Proof.
    intro H.
    assert (Hreal : C.PackageSet.In (R.embedPkg (0, 0)) (C.inst_real eCore))
      by (apply C.PackageSet.mem_spec; reflexivity).
    pose proof (H _ _ _ _ Hreal (BadSource.edge 1 (or_introl eq_refl))
                  (BadSource.edge 2 (or_intror eq_refl))) as E.
    assert (X := f_equal (C.VSet.mem (pv 2 0 1)) E).
    vm_compute in X; discriminate X.
  Qed.

  Theorem e_not_hyp : ~ L.StructuralHyp (0, 0) eCore.
  Proof. intro H; exact (e_not_fin (H e_recognised)). Qed.

  (* (c), (d), (f), inside: not recognised, so carried as they are. *)
  Theorem c_hyp : L.StructuralHyp (1, 10) cCore.
  Proof. intro H; rewrite c_recognised in H; discriminate H. Qed.
  Theorem d_hyp : L.StructuralHyp (1, 10) dCore.
  Proof. intro H; rewrite d_recognised in H; discriminate H. Qed.
  Theorem f_hyp : L.StructuralHyp (0, 0) fCore.
  Proof. intro H; rewrite f_recognised in H; discriminate H. Qed.

  (* (g), inside and recognised, and not a reduction output: (a) with a
     real package the reduction never makes. *)
  Definition gCore := C.MkInst
    (C.PackageSet.add (R.Name.Orig 9, R.Version.Provider 9 9 Vt.VTTop)
       (C.inst_real aCore))
    (C.inst_deps aCore) (C.inst_root aCore).

  Example g_recognised : S.recognisesb gCore = true.
  Proof. reflexivity. Qed.

  Theorem g_hyp : L.StructuralHyp (1, 10) gCore.
  Proof.
    intros _ p n ws ws' _ He He'.
    change (C.DependencyRel.In (R.embedPkg p, (R.Name.Selector p n, ws))
              (R.reduceDeps Ia)) in He.
    change (C.DependencyRel.In (R.embedPkg p, (R.Name.Selector p n, ws'))
              (R.reduceDeps Ia)) in He'.
    apply NatCarry.own_reduce in He, He'.
    destruct He as (vs1 & HD & _ & ->); destruct He' as (vs2 & HD' & _ & ->).
    apply Vt.Source.DependencyRel.mem_ofList in HD, HD'.
    destruct HD as [E1 | [E1 | []]]; destruct HD' as [E2 | [E2 | []]];
      congruence.
  Qed.

  Example g_w : wOK (S.lift (1, 10) gCore) aProvW aRho = true.
  Proof. reflexivity. Qed.
  Example g_core : coreOK gCore aProv = true.
  Proof. reflexivity. Qed.
End Liftability.

(* The per-name lift: one name recognised and another carried in the same
   instance, and StructuralHypPN on either side. *)
Module LiftabilityPN.
  Import Examples.
  Module L := NatCarry.AsCarryingLiftPN.

  (* (h) The root needs 5 at 1, provided by (2,20), through its own
     selector, as the reduction makes it; and it needs another package's
     selector at 3, which only (3,4) meets.  Name 5 is recognised and name
     3 is carried; the all-or-nothing lift carries both.  Each side has
     one resolution, and they correspond. *)
  Definition hCore := mkCore
    [o 1 10; o 2 20; o 3 4; sel (1, 10) 5 (pv 2 20 1); sel (7, 7) 3 (ov 4)]
    [(o 1 10, (R.Name.Selector (1, 10) 5, cvs [pv 2 20 1]));
     (sel (1, 10) 5 (pv 2 20 1), (R.Name.Orig 2, cvs [ov 20]));
     (o 1 10, (R.Name.Selector (7, 7) 3, cvs [ov 4]));
     (sel (7, 7) 3 (ov 4), (R.Name.Orig 3, cvs [ov 4]))] (o 1 10).
  Definition hJ := S.liftPN (1, 10) hCore.
  Definition hExpected : Wt.Inst :=
    Wt.MkInst
      (Wt.PackageSet.ofList [o 1 10; o 2 20; o 3 4; sel (7, 7) 3 (ov 4)])
      (Wt.Source.DependencyRel.ofList
         [(o 1 10, (R.Name.Orig 5, Wt.VSet.ofList [ov 1]));
          (o 1 10, (R.Name.Selector (7, 7) 3, Wt.VSet.ofList [ov 4]));
          (sel (7, 7) 3 (ov 4), (R.Name.Orig 3, Wt.VSet.ofList [ov 4]))])
      (Wt.ProvidesRel.ofList [(o 2 20, (R.Name.Orig 5, Wt.VTVal (ov 1)))])
      (o 1 10).
  Definition hRes :=
    [o 1 10; o 2 20; o 3 4; sel (1, 10) 5 (pv 2 20 1); sel (7, 7) 3 (ov 4)].
  Definition hResW := [o 1 10; o 2 20; o 3 4; sel (7, 7) 3 (ov 4)].
  Definition hRho := [(o 2 20, (R.Name.Orig 5, o 1 10))].

  Example h_rec_5 : S.recN hCore 5 = true.
  Proof. reflexivity. Qed.
  Example h_rec_3 : S.recN hCore 3 = false.
  Proof. reflexivity. Qed.
  Example h_all_or_nothing : S.recognisesb hCore = false.
  Proof. reflexivity. Qed.
  Example h_lift : sameW hJ hExpected = true.
  Proof. reflexivity. Qed.
  Example h_core : coreOK hCore hRes = true.
  Proof. reflexivity. Qed.
  Example h_core_excl :
    coreOK hCore [o 1 10; o 2 20; sel (1, 10) 5 (pv 2 20 1)] = false.
  Proof. reflexivity. Qed.
  Example h_w : wOK hJ hResW hRho = true.
  Proof. reflexivity. Qed.
  Example h_w_excl : wOK hJ [o 1 10; o 2 20] hRho = false.
  Proof. reflexivity. Qed.
  Example h_enc : encOK hJ hCore hResW hRho = true.
  Proof. reflexivity. Qed.
  Example h_dec : decOK hJ hRes = true.
  Proof. reflexivity. Qed.

  (* (h) is inside StructuralHypPN: name 5's one own edge agrees with
     itself. *)
  Theorem h_hyp : L.StructuralHyp (1, 10) hCore.
  Proof.
    intros p n ws ws' _ _ He He'.
    apply C.DependencyRel.mem_ofList in He, He'.
    destruct He as [E1 | [E1 | [E1 | [E1 | []]]]];
      destruct He' as [E2 | [E2 | [E2 | [E2 | []]]]]; congruence.
  Qed.

  (* (e) is outside. *)
  Definition e_liftable : NatCarry.Liftable (0, 0) eCore :=
    BadSource.liftable.
  Theorem e_not_hyp : ~ L.StructuralHyp (0, 0) eCore.
  Proof. intro H; exact (Liftability.e_not_hyp (NatCarry.hypPN_hyp _ _ H)).
  Qed.

  (* (f) is outside too, where the all-or-nothing lift had it inside
     (Liftability.f_hyp): name 1 is still recognised, and the root's two
     edges into its selector at 1 disagree.  With hypPN_hyp, the
     all-or-nothing restriction is strictly weaker. *)
  Example f_rec_1 : S.recN fCore 1 = true.
  Proof. reflexivity. Qed.

  Theorem f_not_hyp : ~ L.StructuralHyp (0, 0) fCore.
  Proof.
    intro H.
    assert (Hreal : C.PackageSet.In (R.embedPkg (0, 0)) (C.inst_real fCore))
      by (apply C.PackageSet.mem_spec; reflexivity).
    assert (He : forall a, a = 1 \/ a = 2 ->
      C.DependencyRel.In
        (R.embedPkg (0, 0),
         (R.Name.Selector (0, 0) 1,
          R.selectorVersions (Vt.inst_real BadSource.Ibad)
            (Vt.inst_prov BadSource.Ibad) 1 (Vt.VSet.singleton a)))
        (C.inst_deps fCore)).
    { intros a Ha; apply C.DependencyRel.add_spec; right.
      exact (BadSource.edge a Ha). }
    pose proof (H _ _ _ _ f_rec_1 Hreal (He 1 (or_introl eq_refl))
                  (He 2 (or_intror eq_refl))) as E.
    assert (X := f_equal (C.VSet.mem (pv 2 0 1)) E).
    vm_compute in X; discriminate X.
  Qed.
End LiftabilityPN.

(* The merged lift on (e): merging intersects the root's two edges into
   its selector at 1 to an empty set, so name 1 is not recognised and the
   instance is carried.  The root's edge then admits nothing and nothing
   is provided, so W has no resolution, as the core has none. *)
Module LiftabilityMerged.
  Import Examples.
  Module L := NatCarry.AsCarryingLiftMerged.

  Definition eMJ := L.lift (0, 0) eCore.

  Example e_merged :
    negb (S.recN (S.mergeCore eCore) 1) &&
    sameW eMJ (S.carryAll (S.mergeCore eCore)) &&
    Wt.Source.DependencyRel.mem
      (o 0 0, (R.Name.Selector (0, 0) 1, Wt.VSet.empty)) (Wt.inst_deps eMJ) &&
    Wt.ProvidesRel.is_empty (Wt.inst_prov eMJ) &&
    negb (wOK eMJ [o 0 0; o 2 0] [(o 2 0, (R.Name.Orig 1, o 0 0))]) = true.
  Proof. reflexivity. Qed.
End LiftabilityMerged.
