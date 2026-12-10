From Stdlib Require Import Orders OrdersEx List Bool PeanoNat MSets Lia.
From PackageCalculus Require Import Prelude Core Virtual.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Virtual's carrying lift.  W is Virtual over the reduction's own names
   and versions, so every core package is a package of W as it is.
   Decode and encode are the reduction's own on the original part of the
   lift's instance, and the identity on everything it carries. *)
Module CarryVirtual (N V : UsualOrderedType).
  Module Vt := Virtual N V.
  Module C := Vt.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus Vt.AsReduction.
    Import Vt.Reduction.
    Module Wide := Virtual NameOT VersionOT.
    Module W := Wide.AsReduction.
    Module PEqb := UOTEqb Vt.Package.


    Definition toCore (p : Wide.Package.t) : C.Package.t := p.
    Definition fromCore (q : C.Package.t) : Wide.Package.t := q.

    (* An instance of Virtual, read in the wider names. *)
    Definition embedPkgW (p : Vt.Package.t) : Wide.Package.t :=
      (Name.Orig (fst p), Version.Orig (snd p)).

    Definition embedTop (v : Vt.VTop) : Wide.VTop :=
      match v with
      | Vt.VTVal u => Wide.VTVal (Version.Orig u)
      | Vt.VTTop => Wide.VTTop
      end.

    Module SOsw := SetOps Vt.Package Wide.Package Vt.PackageSet Wide.PackageSet.
    Module SOvw := SetOps V VersionOT Vt.VSet Wide.VSet.
    Module SOdw := SetOps Vt.Source.DependencyElt Wide.Source.DependencyElt
      Vt.Source.DependencyRel Wide.Source.DependencyRel.
    Module SOpw := SetOps Vt.ProvidesElt Wide.ProvidesElt Vt.ProvidesRel
      Wide.ProvidesRel.
    Module SOrw := SetOps Vt.ProviderElt Wide.ProviderElt Vt.ProviderRel
      Wide.ProviderRel.

    Definition embedSW (S : Vt.PackageSet.t) : Wide.PackageSet.t :=
      SOsw.map embedPkgW S.
    Definition embedVSW (vs : Vt.VSet.t) : Wide.VSet.t :=
      SOvw.map Version.Orig vs.
    Definition embedDepsW (D : Vt.Source.DependencyRel.t) :
        Wide.Source.DependencyRel.t :=
      SOdw.map (fun '(p, (n, vs)) => (embedPkgW p, (Name.Orig n, embedVSW vs)))
        D.
    Definition embedProvW (Pi : Vt.ProvidesRel.t) : Wide.ProvidesRel.t :=
      SOpw.map (fun '(q, (n, v)) => (embedPkgW q, (Name.Orig n, embedTop v)))
        Pi.
    Definition embedRhoW (rho : Vt.ProviderRel.t) : Wide.ProviderRel.t :=
      SOrw.map (fun '(q, (n, p)) => (embedPkgW q, (Name.Orig n, embedPkgW p)))
        rho.

    Definition embedW (I : Vt.Inst) : Wide.Inst :=
      Wide.MkInst (embedSW (Vt.inst_real I)) (embedDepsW (Vt.inst_deps I))
        (embedProvW (Vt.inst_prov I)) (embedPkgW (Vt.inst_root I)).

    (* The original part of an instance of W, read back as Virtual over N
       and V: what the reduction's encode and decode act on. *)
    Module SOws := SetOps Wide.Package Vt.Package Wide.PackageSet Vt.PackageSet.
    Module SOwv := SetOps VersionOT V Wide.VSet Vt.VSet.
    Module SOwd := SetOps Wide.Source.DependencyElt Vt.Source.DependencyElt
      Wide.Source.DependencyRel Vt.Source.DependencyRel.
    Module SOwp := SetOps Wide.ProvidesElt Vt.ProvidesElt Wide.ProvidesRel
      Vt.ProvidesRel.
    Module SOwr := SetOps Wide.ProviderElt Vt.ProviderElt Wide.ProviderRel
      Vt.ProviderRel.

    Definition backS (S : Wide.PackageSet.t) : Vt.PackageSet.t :=
      SOws.filterMap tryInvPkg S.

    Definition backVS (ws : Wide.VSet.t) : Vt.VSet.t :=
      SOwv.filterMap (fun w =>
          match w with Version.Orig u => Some u | _ => None end) ws.

    Definition backTop (v : Wide.VTop) : option Vt.VTop :=
      match v with
      | Wide.VTVal (Version.Orig u) => Some (Vt.VTVal u)
      | Wide.VTTop => Some Vt.VTTop
      | _ => None
      end.

    Definition backDeps (D : Wide.Source.DependencyRel.t) :
        Vt.Source.DependencyRel.t :=
      SOwd.filterMap (fun '(p, (n, ws)) =>
          match tryInvPkg p, n with
          | Some p', Name.Orig m => Some (p', (m, backVS ws))
          | _, _ => None
          end) D.

    Definition backProv (Pi : Wide.ProvidesRel.t) : Vt.ProvidesRel.t :=
      SOwp.filterMap (fun '(q, (n, v)) =>
          match tryInvPkg q, n, backTop v with
          | Some q', Name.Orig m, Some v' => Some (q', (m, v'))
          | _, _, _ => None
          end) Pi.

    Definition backRho (rho : Wide.ProviderRel.t) : Vt.ProviderRel.t :=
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

    Module SOe := SetOps Wide.Package C.Package Wide.PackageSet C.PackageSet.

    (* The reduction's encode on J's original part: a chosen package with a
       provided dependency brings its selector.  Every chosen package maps
       to itself. *)
    Definition encodeW' (J : Wide.Inst) (S : Wide.PackageSet.t)
        (rho : Wide.ProviderRel.t) : C.PackageSet.t :=
      C.PackageSet.union (SOe.map toCore S)
        (selectorsOf (backDeps (Wide.inst_deps J))
           (backProv (Wide.inst_prov J)) (backS S) (backRho rho)).

    Definition encodeW (J : W.Inst) (x : W.Resolution) : C.PackageSet.t :=
      encodeW' J (fst x) (snd x).

    (* A selector the lift recognises: J's original part has the provided
       dependency the reduction makes it from. *)
    Definition recognised (J : Wide.Inst) (p : Vt.Package.t) (n : N.t) :
        bool :=
      Vt.Source.DependencyRel.exists_ (fun '(p', (n', vs)) =>
          PEqb.eqb p' p && NEqb.eqb n' n &&
          provb (backProv (Wide.inst_prov J)) n vs)
        (backDeps (Wide.inst_deps J)).

    Module SOd' := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.

    (* The reduction's decode drops the recognised selector packages and
       reads the providers off them; every other core package maps to
       itself. *)
    Definition decodeW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.PackageSet.t * Wide.ProviderRel.t :=
      (SOd'.filterMap (fun q =>
           match q with
           | (Name.Selector p n, _) =>
               if recognised J p n then None else Some (fromCore q)
           | _ => Some (fromCore q)
           end) S',
       embedRhoW (providersOf (backDeps (Wide.inst_deps J))
                    (backProv (Wide.inst_prov J)) S')).

    (* The lift takes only what the reduction erases, here nothing: the
       root it reads off the core. *)
    Definition CarryInput := unit.
    Definition carryInput (_ : Vt.Inst) : CarryInput := tt.

    (* The codec on the reduction's output. *)

    Lemma providers_providersOf : forall I S,
        providers I S = providersOf (Vt.inst_deps I) (Vt.inst_prov I) S.
    Proof. reflexivity. Qed.

    Lemma tryInvPkg_embedW : forall p, tryInvPkg (embedPkgW p) = Some p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma embedPkgW_embedPkg : forall p, embedPkgW p = embedPkg p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma mem_backVS : forall ws u,
        Vt.VSet.In u (backVS ws) <-> Wide.VSet.In (Version.Orig u) ws.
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
        encodeW' (embedW (Lifting.normalForm I)) (embedSW S) (embedRhoW rho) =
        coreResolution (Lifting.normalForm I) S rho.
    Proof.
      intros I S rho; unfold encodeW', embedW;
        cbn [Wide.inst_deps Wide.inst_prov].
      rewrite backDeps_embed, backProv_embed, backS_embed, backRho_embed,
        toCore_embedSW.
      reflexivity.
    Qed.

    Theorem encodeW_embedW : forall I S rho,
        Vt.PackageSet.Subset S (Vt.inst_real I) ->
        encodeW' (embedW (Lifting.normalForm I)) (embedSW S) (embedRhoW rho) =
        coreResolution I S rho.
    Proof.
      intros I S rho Hsub; rewrite encodeW_embedW_nf.
      exact (coreResolution_normalForm I S rho Hsub).
    Qed.

    Lemma recognised_spec : forall J p n,
        recognised J p n = true <->
        exists vs,
          Vt.Source.DependencyRel.In (p, (n, vs))
            (backDeps (Wide.inst_deps J)) /\
          Prov (backProv (Wide.inst_prov J)) n vs.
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
      unfold embedW; cbn [Wide.inst_deps Wide.inst_prov].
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
      - apply Wide.PackageSet.ext; intro p.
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
      - unfold embedW; cbn [Wide.inst_deps Wide.inst_prov].
        rewrite backDeps_embed, backProv_embed, <- providers_providersOf,
          providers_normalForm.
        reflexivity.
    Qed.

    Lemma embedPkgW_inj : forall p q, embedPkgW p = embedPkgW q -> p = q.
    Proof.
      intros [a b] [c d] E; unfold embedPkgW in E; cbn [fst snd] in E.
      injection E as -> ->; reflexivity.
    Qed.

  End Codec.

  Module K := Signatures.Carrying C.AsCalculus Vt.AsReduction Vt.AsLift
    Codec.

  Module Lift <: K.IsCarryingLift.
    Import Vt.Reduction Codec.

    (* The lift.  Every edge into a package's own selector, at a recognised
       name, becomes the dependency the reduction made it from, and its
       provider versions become provides; those selector packages and their
       edges are dropped.  Everything else is carried as it is. *)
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

    Module SOcv := SetOps VersionOT VersionOT C.VSet Wide.VSet.
    Definition cvW (ws : C.VSet.t) : Wide.VSet.t := SOcv.map (fun w => w) ws.

    Module SOcd := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel Wide.Source.DependencyRel.

    Definition carryEdge (e : C.DependencyElt.t) :
        Wide.Source.DependencyElt.t :=
      let '(q, (h, ws)) := e in (fromCore q, (h, cvW ws)).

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

    Lemma mem_cvW : forall ws w, Wide.VSet.In w (cvW ws) <-> C.VSet.In w ws.
    Proof.
      intros ws w; unfold cvW; rewrite SOcv.mem_map; split;
        [intros [x [H ->]]; exact H | intro H; exists w; auto].
    Qed.

    Lemma cvW_embedVS : forall vs, cvW (embedVS vs) = embedVSW vs.
    Proof.
      intro vs; apply Wide.VSet.ext; intro w; rewrite mem_cvW.
      unfold embedVS, embedVSW; rewrite SOvv.mem_map, SOvw.mem_map.
      reflexivity.
    Qed.

    Lemma backVS_cvW : forall ws, backVS (cvW ws) = origVS ws.
    Proof.
      intro ws; apply Vt.VSet.ext; intro u.
      rewrite mem_backVS, mem_cvW, mem_origVS; reflexivity.
    Qed.

    Lemma mem_embedVSW : forall vs w,
        Wide.VSet.In w (embedVSW vs) <-> exists u, Vt.VSet.In u vs /\
          w = Version.Orig u.
    Proof. intros; unfold embedVSW; apply SOvw.mem_map. Qed.

    Lemma memTop_embed : forall v vs,
        Wide.MemTop (embedTop v) (embedVSW vs) <-> Vt.MemTop v vs.
    Proof.
      intros [u |] vs; cbn [embedTop Wide.MemTop Vt.MemTop];
        [| split; intros _; exact Logic.I].
      rewrite mem_embedVSW; split.
      - intros [u0 [Hu E]]; injection E as E; subst; exact Hu.
      - intro Hu; exists u; split; [exact Hu | reflexivity].
    Qed.

    Lemma memTop_cvW : forall v ws,
        Wide.MemTop (embedTop v) (cvW ws) <-> Vt.MemTop v (origVS ws).
    Proof.
      intros [u |] ws; cbn [embedTop Wide.MemTop Vt.MemTop];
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
        Wide.ProvidesRel.In (q, (n, v)) (embedProvW Pi) <->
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
        Wide.ProviderRel.In (q, (n, p)) (embedRhoW X) <->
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
        Vt.PackageSet.In p (backS S) <-> Wide.PackageSet.In (embedPkg p) S.
    Proof.
      unfold backS.
      exact (SOws.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Lemma mem_backRho : forall rho m u n p,
        Vt.ProviderRel.In ((m, u), (n, p)) (backRho rho) <->
        Wide.ProviderRel.In (embedPkg (m, u), (Name.Orig n, embedPkg p)) rho.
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
            [right
            | left; first [reflexivity | apply negb_true_iff; assumption]].
          rewrite !andb_true_iff, NEqb.eqb_true_iff, Vt.memTopb_iff,
            C.PackageSet.mem_spec in E.
          destruct E as [[-> Hm] Hr].
          destruct (H1 m u v HP Hm Hr) as [Hw Hs].
          rewrite andb_true_iff, C.VSet.mem_spec, C.PackageSet.mem_spec.
          split; assumption.
        + intros u Hu; cbv beta; apply orb_true_iff.
          destruct (C.PackageSet.mem (embedPkg (n, u)) R') eqn:E;
            [right
            | left; first [reflexivity | apply negb_true_iff; assumption]].
          apply C.PackageSet.mem_spec in E.
          destruct (H2 u Hu E) as [Hw Hs].
          rewrite andb_true_iff, C.VSet.mem_spec, C.PackageSet.mem_spec.
          split; assumption.
        + intros w Hw; cbv beta; apply orb_true_iff.
          destruct (C.PackageSet.mem (Name.Selector p n, w) R') eqn:E;
            [right
            | left; first [reflexivity | apply negb_true_iff; assumption]].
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

    Lemma memTop_liftVS : forall ws m u v,
        C.VSet.In (Version.Provider m u v) ws ->
        Vt.MemTop v (Lifting.liftVS ws).
    Proof.
      intros ws m u [x |] Hw; [cbn [Vt.MemTop] | exact Logic.I].
      apply Lifting.mem_liftVS; right; exists m, u; exact Hw.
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

    (* Every edge of a reduction output has the reduction's shape. *)
    Theorem edgeOK_reduce : forall I e,
        C.DependencyRel.In e (reduceDeps I) ->
        EdgeOK (reduceReal I) (reduceDeps I) (liftProv (reduceDeps I)) e.
    Proof.
      intros I [q [h ws]] He; apply mem_reduceDeps in He.
      inversion He as [a b n vs HD Hb | a b n vs HD Hb
                      | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR];
        subst; cbn [EdgeOK].
      - intros _ Hp; apply Hb.
        rewrite origVS_embedVS, liftProv_reduce in Hp.
        destruct Hp as (q & v & Hq & Hm).
        apply Lifting.mem_restrictRead in Hq.
        exists q, v; split; [exact (proj1 Hq) | exact Hm].
      - split; [reflexivity |]; split.
        + destruct Hb as ([m w] & v & HP & Hm); exists m, w, v.
          apply mem_selectorVersions; left; exists m, w, v; auto.
        + intros _; apply ownOK_reduce; assumption.
      - intro Hd; exfalso; cbn [droppedb] in Hd.
        assert (Hb : Prov (Vt.inst_prov I) n vs)
          by (exists (m, w), v; split; assumption).
        rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
      - intro Hd; exfalso; cbn [droppedb] in Hd.
        rewrite (hasOwn_reduce I p n vs HD Hb) in Hd; discriminate Hd.
    Qed.

    (* A name n is recognised when the edges into its selectors and the
       edges into Orig n have the reduction's shape, given which other
       names are recognised: a carried selector of another name with an
       edge into Orig n must not meet a provide of n.  The set of
       recognised names is the greatest fixpoint, reached by removing
       names from all the selector names of the instance. *)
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
        Wide.Source.DependencyRel.t :=
      SOcd.filterMap (fun e =>
          match e with
          | ((Name.Orig a, Version.Orig b), (Name.Selector p n, ws)) =>
              if PEqb.eqb p (a, b) && rec n
              then Some (embedPkgW p,
                         (Name.Orig n, embedVSW (Lifting.liftVS ws)))
              else Some (carryEdge e)
          | (q, _) => if droppedX rec D' q then None else Some (carryEdge e)
          end) D'.

    Definition liftX (rec : N.t -> bool) (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst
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

    Definition OwnFINX (rec : N.t -> bool) (I' : C.Inst) : Prop :=
      forall p n ws ws', rec n = true ->
        C.PackageSet.In (embedPkg p) (C.inst_real I') ->
        C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws))
          (C.inst_deps I') ->
        C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws'))
          (C.inst_deps I') ->
        ws = ws'.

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

    Lemma droppedX_embed : forall rec D' p,
        droppedX rec D' (embedPkg p) = false.
    Proof. intros rec D' [a b]; reflexivity. Qed.

    Lemma mem_liftRealX : forall rec R' D' q,
        Wide.PackageSet.In q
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
        Wide.Source.DependencyRel.In (q, (h, ws)) (liftDepsX rec D') <->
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
        encodeW' (liftX rec (C.MkInst R' D' r')) S rho =
        C.PackageSet.union (SOe.map toCore S)
          (selectorsOf (backDeps (liftDepsX rec D')) (liftProvX rec D')
             (backS S) (backRho rho)).
    Proof.
      intros; unfold encodeW', liftX; cbn [Wide.inst_deps Wide.inst_prov
        C.inst_deps]; rewrite backProv_embed; reflexivity.
    Qed.

    Lemma snd_decode_liftX : forall rec R' D' r' S',
        snd (decodeW (liftX rec (C.MkInst R' D' r')) S') =
        embedRhoW (providersOf (backDeps (liftDepsX rec D'))
                     (liftProvX rec D') S').
    Proof.
      intros; unfold decodeW, liftX; cbn [snd Wide.inst_deps Wide.inst_prov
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
        cbn [Wide.inst_deps Wide.inst_prov C.inst_deps]; rewrite backProv_embed.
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
        Wide.PackageSet.In q (fst (decodeW (liftX rec I') S')) <->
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
        forall S rho, Wide.IsResolution (liftX rec I') S rho ->
        C.IsResolution I' (encodeW' (liftX rec I') S rho).
    Proof.
      intros rec [R' D' r'] HG Hfin S rho Hres.
      unfold GoodX in HG; cbn [C.inst_real C.inst_deps C.inst_root] in HG, Hfin.
      rewrite encode_liftX.
      destruct Hres as [Hsub HrS Hclo Huniq _ _].
      cbn [liftX Wide.inst_real Wide.inst_deps Wide.inst_prov Wide.inst_root
           C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hclo.
      assert (Hreal : forall q, Wide.PackageSet.In q S ->
                C.PackageSet.In q R' /\ droppedX rec D' q = false)
        by (intros q Hq; apply mem_liftRealX; exact (Hsub _ Hq)).
      assert (HbS : forall p, Vt.PackageSet.In p (backS S) ->
                C.PackageSet.In (embedPkg p) R')
        by (intros p Hp; apply mem_backS in Hp; exact (proj1 (Hreal _ Hp))).
      assert (Hown : forall p n ws, rec n = true ->
          Wide.PackageSet.In (embedPkg p) S ->
          C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' ->
          forall c, c = chooseSelector (backS S) (backRho rho)
                          (liftProvX rec D') p n (Lifting.liftVS ws) ->
          C.VSet.In c ws /\ C.PackageSet.In (Name.Selector p n, c) R' /\
          SelectorOK R' D' (Name.Selector p n, c) (selTarget n c) /\
          Wide.PackageSet.In (embedPkg (selTarget n c)) S).
      { intros p n ws Hr Hp He c Ec.
        destruct (HG n Hr) as [H1 _].
        destruct (H1 _ _ _ He) as [_ [_ Ho]].
        destruct (Ho (proj1 (Hreal _ Hp))) as [HoP [HoO HoS]].
        assert (Hd : Wide.Source.DependencyRel.In
                  (embedPkgW p, (Name.Orig n, embedVSW (Lifting.liftVS ws)))
                  (liftDepsX rec D'))
          by (apply mem_liftDepsX; left; exists p, n, ws; auto).
        assert (HpW : Wide.PackageSet.In (embedPkgW p) S)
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
          split; [exact Hw | split; [exact Hs |]].
          split; [exact (HoS _ Hw Hs) |].
          apply mem_backS; exact HmS.
        - destruct (HoO u Hu (HbS _ HuS)) as [Hw Hs].
          split; [exact Hw | split; [exact Hs |]].
          split; [exact (HoS _ Hw Hs) |].
          apply mem_backS; exact HuS. }
      assert (Hsel : forall p n vs,
          Vt.Source.DependencyRel.In (p, (n, vs))
            (backDeps (liftDepsX rec D')) ->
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
          Wide.PackageSet.In q S \/
          exists p n ws,
            C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws)) D' /\
            rec n = true /\ Wide.PackageSet.In (embedPkg p) S /\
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
          * assert (Hd : Wide.Source.DependencyRel.In (q, (Name.Orig m, cvW ws))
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
            -- assert (Hd : Wide.Source.DependencyRel.In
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
        Wide.IsResolution (liftX rec I') (fst (decodeW (liftX rec I') S'))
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
      constructor;
        cbn [liftX Wide.inst_real Wide.inst_deps Wide.inst_prov Wide.inst_root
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

    (* Round-Trip: on a reduction output every selector name is
       recognised. *)
    Theorem recN_reduce : forall I p n, HasOwn (reduceDeps I) p n ->
        recN (reduce I) n = true.
    Proof.
      intros I p n Hown; pose proof (edgeOK_reduce I) as Hedge.
      unfold reduce, recN, recSet;
        cbn [C.inst_real C.inst_deps C.inst_root]; cbv zeta.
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
      - apply Wide.PackageSet.ext; intro q; rewrite mem_liftRealX.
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
      - apply Wide.Source.DependencyRel.ext; intros [q [h ws]].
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

    (* The lift merges each package's edges at one name first.  Merging
       keeps the core resolutions, so correctness transfers, and own
       selector edges then agree.  A reduction of a source functional in
       name is already merged. *)
    Definition mergeCore (I' : C.Inst) : C.Inst :=
      C.MkInst (C.inst_real I') (C.Merge.merge (C.inst_deps I'))
        (C.inst_root I').

    Definition lift (_ : CarryInput) (I' : C.Inst) : Wide.Inst :=
      liftX (recN (mergeCore I')) (mergeCore I').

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

    Lemma mergeCore_resolution : forall I' S,
        C.IsResolution (mergeCore I') S <-> C.IsResolution I' S.
    Proof. intros I' S; exact (C.Merge.merge_resolution_iff I' S). Qed.

    Theorem lift_correct : forall c I',
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c I'; unfold lift.
      assert (Hfin : OwnFINX (recN (mergeCore I')) (mergeCore I')).
      { intros p n ws ws' _ _ He He'.
        exact (C.Merge.merge_functionalInName _ _ _ _ _ He He'). }
      split.
      - intros [S rho] Hr; apply mergeCore_resolution.
        exact (liftX_sound _ _ (recN_good _) Hfin S rho Hr).
      - intros S' HS'; apply (liftX_complete _ _ (recN_good _)).
        apply mergeCore_resolution; exact HS'.
    Qed.

    Theorem lift_round_trip : forall I,
        Vt.Source.FunctionalInName (Vt.inst_deps I) ->
        lift tt (reduce I) = embedW (Lifting.normalForm I).
    Proof.
      intros I Hfn; unfold lift, mergeCore.
      change (C.inst_deps (reduce I)) with (reduceDeps I).
      rewrite (merge_fin _ (reduceDeps_fin I Hfn)).
      apply liftX_reduce; intros p n H; exact (recN_reduce I p n H).
    Qed.

    Lemma goodX_orig_mono : forall (X Y : N.t -> bool) I' n,
        (forall m, X m = true -> Y m = true) ->
        (forall q ws,
           C.DependencyRel.In (q, (Name.Orig n, ws)) (C.inst_deps I') ->
           droppedX X (C.inst_deps I') q = false ->
           ~ Prov (liftProv (C.inst_deps I')) n (origVS ws)) ->
        forall q ws,
          C.DependencyRel.In (q, (Name.Orig n, ws)) (C.inst_deps I') ->
          droppedX Y (C.inst_deps I') q = false ->
          ~ Prov (liftProv (C.inst_deps I')) n (origVS ws).
    Proof.
      intros X Y I' n Hxy H q ws He Hd; apply (H q ws He).
      destruct q as [[a | p m] w]; [reflexivity |]; cbn [droppedX] in *.
      destruct (X m) eqn:Ex; [| reflexivity].
      rewrite (Hxy m Ex) in Hd; exact Hd.
    Qed.

    Theorem recN_greatest : forall I' n,
        recN I' n = true <->
        exists X : N.t -> bool, X n = true /\ GoodX X I' /\
          forall m, X m = true ->
            exists q p ws,
              C.DependencyRel.In (q, (Name.Selector p m, ws))
                (C.inst_deps I').
    Proof.
      intros I' n; split.
      - intro Hn; exists (recN I'); split; [exact Hn |].
        split; [apply recN_good |].
        intros m Hm; unfold recN, recSet in Hm; cbv zeta in Hm.
        apply NS.mem_spec, iter_sub, NS.filter_spec' in Hm.
        apply mem_selNames; exact (proj1 Hm).
      - intros (X & Hn & HG & Hsel).
        assert (Hit : forall k Y, (forall m, X m = true -> NS.In m Y) ->
                  forall m, X m = true ->
                    NS.In m (iter (C.inst_deps I') k Y)).
        { intro k; induction k as [| k IH]; intros Y HY m Hm; cbn [iter];
            [exact (HY m Hm) |].
          apply IH; [| exact Hm]; intros m' Hm'.
          unfold step; apply NS.filter_spec'; split; [exact (HY m' Hm') |].
          apply origOKb_iff.
          destruct (HG m' Hm') as [_ [_ Ho]].
          apply (goodX_orig_mono X _ I' m'); [| exact Ho].
          intros m0 Hm0; cbv beta; apply NS.mem_spec, HY, Hm0. }
        unfold recN, recSet; cbv zeta; apply NS.mem_spec, Hit; [| exact Hn].
        intros m Hm; apply NS.filter_spec'; split.
        + apply mem_selNames, Hsel, Hm.
        + apply localb_iff; destruct (HG m Hm) as [H1 [H2 _]].
          split; assumption.
    Qed.

    Lemma mem_lift_real : forall c I' q,
        Wide.PackageSet.In q (Wide.inst_real (lift c I')) <->
        C.PackageSet.In q (C.inst_real I') /\
        ~ (exists p n w, q = (Name.Selector p n, w) /\
             recN (mergeCore I') n = true /\
             HasOwn (C.Merge.merge (C.inst_deps I')) p n).
    Proof.
      intros c I' q; unfold lift, liftX; cbn [Wide.inst_real].
      change (C.inst_real (mergeCore I')) with (C.inst_real I').
      change (C.inst_deps (mergeCore I')) with
        (C.Merge.merge (C.inst_deps I')).
      rewrite mem_liftRealX; apply and_iff_compat_l.
      rewrite <- not_true_iff_false, droppedX_iff; reflexivity.
    Qed.

    Lemma mem_lift_deps : forall c I' q h ws,
        Wide.Source.DependencyRel.In (q, (h, ws))
          (Wide.inst_deps (lift c I')) <->
        (exists p n ws0,
           C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws0))
             (C.Merge.merge (C.inst_deps I')) /\
           recN (mergeCore I') n = true /\ q = embedPkgW p /\
           h = Name.Orig n /\ ws = embedVSW (Lifting.liftVS ws0)) \/
        (exists ws0,
           C.DependencyRel.In (q, (h, ws0))
             (C.Merge.merge (C.inst_deps I')) /\
           ws = cvW ws0 /\
           ~ (exists p n w, q = (Name.Selector p n, w) /\
                recN (mergeCore I') n = true /\
                HasOwn (C.Merge.merge (C.inst_deps I')) p n) /\
           ~ (exists p n, h = Name.Selector p n /\
                recN (mergeCore I') n = true)).
    Proof.
      intros c I' q h ws; unfold lift, liftX; cbn [Wide.inst_deps].
      change (C.inst_deps (mergeCore I')) with
        (C.Merge.merge (C.inst_deps I')).
      pose proof (recN_good (mergeCore I')) as HG.
      rewrite mem_liftDepsX; apply or_iff_compat_l; split.
      - intros (ws0 & He & -> & Hd & Hown); exists ws0.
        split; [exact He | split; [reflexivity |]].
        split; [rewrite <- droppedX_iff, Hd; discriminate |].
        intros (p & n & -> & Hr).
        destruct (HG n Hr) as [H1 _].
        destruct (H1 _ _ _ He) as [Eq _].
        rewrite (Hown p n Eq eq_refl) in Hr; discriminate Hr.
      - intros (ws0 & He & -> & Hd & Hs); exists ws0.
        split; [exact He | split; [reflexivity |]].
        split; [apply not_true_iff_false; rewrite droppedX_iff; exact Hd |].
        intros p n _ Eh; destruct (recN (mergeCore I') n) eqn:Hr;
          [| reflexivity].
        exfalso; apply Hs; exists p, n; split; [exact Eh | exact Hr].
    Qed.

    Lemma mem_lift_prov : forall c I' q h v,
        Wide.ProvidesRel.In (q, (h, v)) (Wide.inst_prov (lift c I')) <->
        exists p n ws m u v0,
          C.DependencyRel.In (embedPkg p, (Name.Selector p n, ws))
            (C.Merge.merge (C.inst_deps I')) /\
          C.VSet.In (Version.Provider m u v0) ws /\
          recN (mergeCore I') n = true /\
          q = embedPkgW (m, u) /\ h = Name.Orig n /\ v = embedTop v0.
    Proof.
      intros c I' q h v; unfold lift, liftX; cbn [Wide.inst_prov].
      change (C.inst_deps (mergeCore I')) with
        (C.Merge.merge (C.inst_deps I')).
      rewrite mem_embedProvW; split.
      - intros (m & u & n & v0 & Hin & -> & -> & ->).
        apply mem_liftProvX in Hin; destruct Hin as [Hr Hin].
        apply mem_liftProv in Hin; destruct Hin as (p & ws & He & Hw).
        exists p, n, ws, m, u, v0; auto 7.
      - intros (p & n & ws & m & u & v0 & He & Hw & Hr & -> & -> & ->).
        exists m, u, n, v0; split; [| auto].
        apply mem_liftProvX; split; [exact Hr |].
        apply mem_liftProv; exists p, ws; auto.
    Qed.
  End Lift.
End CarryVirtual.

Module NatCarry := CarryVirtual Nat_as_OT Nat_as_OT.

(* Why Round-Trip needs functional in name: this source instance is not,
   has a resolution, and its reduction has none, since the root's selector
   would need two versions. *)
Module BadSource.
  Module Vt := NatCarry.Vt.
  Module R := NatCarry.Vt.Reduction.
  Module C := R.Reduced.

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
End BadSource.

Module Examples.
  Import NatCarry Vt.Reduction Codec.

  Definition o (n v : nat) : C.Package.t := (Name.Orig n, Version.Orig v).
  Definition sel (p : nat * nat) (n : nat) (w : Version.t) : C.Package.t :=
    (Name.Selector p n, w).
  Definition ov (u : nat) : Version.t := Version.Orig u.
  Definition pv (m w v : nat) : Version.t :=
    Version.Provider m w (Vt.VTVal v).

  Definition nameEq (n m : Name.t) : bool :=
    match Name.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : Version.t) : bool :=
    match Version.compare v w with Eq => true | _ => false end.
  Definition pkgEq (p q : C.Package.t) : bool :=
    nameEq (fst p) (fst q) && verEq (snd p) (snd q).

  Definition sameW (I J : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real I) (Wide.inst_real J) &&
    Wide.Source.DependencyRel.equal (Wide.inst_deps I) (Wide.inst_deps J) &&
    Wide.ProvidesRel.equal (Wide.inst_prov I) (Wide.inst_prov J) &&
    pkgEq (Wide.inst_root I) (Wide.inst_root J).

  Definition mkV Rl Dl Pl r : Vt.Inst :=
    Vt.MkInst (Vt.PackageSet.ofList Rl) (Vt.Source.DependencyRel.ofList Dl)
      (Vt.ProvidesRel.ofList Pl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition vs (l : list nat) := Vt.VSet.ofList l.
  Definition cvs (l : list Version.t) := C.VSet.ofList l.

  (* (a) A reduction: (1,10) needs 5 at 1, provided by (2,20) and also real
     as (5,1), and needs 3 at 30, which nothing provides.  The lift gives
     the embedded instance back. *)
  Definition Ia := mkV [(1, 10); (2, 20); (5, 1); (3, 30)]
    [((1, 10), (5, vs [1])); ((1, 10), (3, vs [30]))]
    [((2, 20), (5, Vt.VTVal 1))] (1, 10).
  Definition aCore := reduce Ia.
  Definition aJ := Lift.lift tt aCore.
  Example a_lift : sameW aJ (embedW Ia) = true.
  Proof. reflexivity. Qed.

  (* (h) The root needs 5 at 1, provided by (2,20), through its own
     selector, as the reduction makes it; and it needs another package's
     selector at 3, which only (3,4) meets.  Name 5 is recognised and name
     3 is carried. *)
  Definition hCore := mkCore
    [o 1 10; o 2 20; o 3 4; sel (1, 10) 5 (pv 2 20 1); sel (7, 7) 3 (ov 4)]
    [(o 1 10, (Name.Selector (1, 10) 5, cvs [pv 2 20 1]));
     (sel (1, 10) 5 (pv 2 20 1), (Name.Orig 2, cvs [ov 20]));
     (o 1 10, (Name.Selector (7, 7) 3, cvs [ov 4]));
     (sel (7, 7) 3 (ov 4), (Name.Orig 3, cvs [ov 4]))] (o 1 10).
  Definition hJ := Lift.lift tt hCore.
  Definition hExpected : Wide.Inst :=
    Wide.MkInst
      (Wide.PackageSet.ofList [o 1 10; o 2 20; o 3 4; sel (7, 7) 3 (ov 4)])
      (Wide.Source.DependencyRel.ofList
         [(o 1 10, (Name.Orig 5, Wide.VSet.ofList [ov 1]));
          (o 1 10, (Name.Selector (7, 7) 3, Wide.VSet.ofList [ov 4]));
          (sel (7, 7) 3 (ov 4), (Name.Orig 3, Wide.VSet.ofList [ov 4]))])
      (Wide.ProvidesRel.ofList [(o 2 20, (Name.Orig 5, Wide.VTVal (ov 1)))])
      (o 1 10).
  Example h_lift : sameW hJ hExpected = true.
  Proof. reflexivity. Qed.

  (* (e) The reduction of BadSource.Ibad.  Merging intersects the root's
     two edges into its selector at 1 to the empty set, so name 1 is not
     recognised and the instance is carried: the root's edge admits
     nothing and nothing is provided. *)
  Definition eCore := reduce BadSource.Ibad.
  Definition eJ := Lift.lift tt eCore.
  Example e_lift :
    negb (Lift.recN (Lift.mergeCore eCore) 1) &&
    Wide.Source.DependencyRel.mem
      (o 0 0, (Name.Selector (0, 0) 1, Wide.VSet.empty)) (Wide.inst_deps eJ) &&
    Wide.ProvidesRel.is_empty (Wide.inst_prov eJ) = true.
  Proof. reflexivity. Qed.
End Examples.
