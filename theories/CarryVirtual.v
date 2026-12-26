From Stdlib Require Import Orders OrdersEx List Bool PeanoNat MSets Lia.
From PackageCalculus Require Import Prelude Core Virtual.
From PackageCalculus Require Signatures.
Import ListNotations.

(* W is Virtual over the reduction's own names and versions, so every
   core package is a package of W as it is.  The codec is the reduction's
   on the original part of the lift's instance, and the identity on
   everything it carries. *)
Module CarryVirtual (N V : UsualOrderedType).
  Module Vt := Virtual N V.
  Module C := Vt.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus Vt.AsReduction.
    Import Vt.Reduction.
    Module Wide := Virtual ReducedN_OT ReducedV_OT.
    Module W := Wide.AsReduction.
    Module DEqb := UOTEqb Vt.Source.Dependee.

    Definition toCore (p : Wide.Package.t) : C.Package.t := p.
    Definition fromCore (q : C.Package.t) : Wide.Package.t := q.

    Definition embedPkgW (p : Vt.Package.t) : Wide.Package.t :=
      (ReducedN.Orig (fst p), ReducedV.Orig (snd p)).

    Definition embedTop (v : Vt.VTop) : Wide.VTop :=
      match v with
      | Vt.VTVal u => Wide.VTVal (ReducedV.Orig u)
      | Vt.VTTop => Wide.VTTop
      end.

    Module SOsw := SetOps Vt.Package Wide.Package Vt.PackageSet Wide.PackageSet.
    Module SOvw := SetOps V ReducedV_OT Vt.VSet Wide.VSet.
    Module SOdw := SetOps Vt.Source.DependencyElt Wide.Source.DependencyElt
      Vt.Source.DependencyRel Wide.Source.DependencyRel.
    Module SOpw := SetOps Vt.ProvidesElt Wide.ProvidesElt Vt.ProvidesRel
      Wide.ProvidesRel.

    Definition embedSW (S : Vt.PackageSet.t) : Wide.PackageSet.t :=
      SOsw.map embedPkgW S.
    Definition embedVSW (vs : Vt.VSet.t) : Wide.VSet.t :=
      SOvw.map ReducedV.Orig vs.
    Definition embedDepsW (D : Vt.Source.DependencyRel.t) :
        Wide.Source.DependencyRel.t :=
      SOdw.map (fun '(p, (n, vs)) =>
                (embedPkgW p, (ReducedN.Orig n, embedVSW vs)))
        D.
    Definition embedProvW (Pi : Vt.ProvidesRel.t) : Wide.ProvidesRel.t :=
      SOpw.map (fun '(q, (n, v)) =>
                (embedPkgW q, (ReducedN.Orig n, embedTop v)))
        Pi.

    Definition embedW (I : Vt.Inst) : Wide.Inst :=
      Wide.MkInst (embedSW (Vt.inst_real I)) (embedDepsW (Vt.inst_deps I))
        (embedProvW (Vt.inst_prov I)) (embedPkgW (Vt.inst_root I)).

    (* The original part of an instance of W, read back as Virtual over N
       and V: what the reduction's encode and decode act on. *)
    Module SOws := SetOps Wide.Package Vt.Package Wide.PackageSet Vt.PackageSet.
    Module SOwv := SetOps ReducedV_OT V Wide.VSet Vt.VSet.
    Module SOwd := SetOps Wide.Source.DependencyElt Vt.Source.DependencyElt
      Wide.Source.DependencyRel Vt.Source.DependencyRel.
    Module SOwp := SetOps Wide.ProvidesElt Vt.ProvidesElt Wide.ProvidesRel
      Vt.ProvidesRel.

    Definition backS (S : Wide.PackageSet.t) : Vt.PackageSet.t :=
      SOws.filterMap tryInvPkg S.

    Definition backVS (ws : Wide.VSet.t) : Vt.VSet.t :=
      SOwv.filterMap (fun w =>
          match w with ReducedV.Orig u => Some u | _ => None end) ws.

    Definition backTop (v : Wide.VTop) : option Vt.VTop :=
      match v with
      | Wide.VTVal (ReducedV.Orig u) => Some (Vt.VTVal u)
      | Wide.VTTop => Some Vt.VTTop
      | _ => None
      end.

    Definition backDeps (D : Wide.Source.DependencyRel.t) :
        Vt.Source.DependencyRel.t :=
      SOwd.filterMap (fun '(p, (n, ws)) =>
          match tryInvPkg p, n with
          | Some p', ReducedN.Orig m => Some (p', (m, backVS ws))
          | _, _ => None
          end) D.

    Definition backProv (Pi : Wide.ProvidesRel.t) : Vt.ProvidesRel.t :=
      SOwp.filterMap (fun '(q, (n, v)) =>
          match tryInvPkg q, n, backTop v with
          | Some q', ReducedN.Orig m, Some v' => Some (q', (m, v'))
          | _, _, _ => None
          end) Pi.

    (* The part of the reduction's encode that reads the instance: the
       selector packages chosen. *)
    Definition selectorsOf (D : Vt.Source.DependencyRel.t)
        (Pi : Vt.ProvidesRel.t) (S : Vt.PackageSet.t) : C.PackageSet.t :=
      SOdp.filterMap (fun '(p, (n, vs)) =>
          if andb (Vt.PackageSet.mem p S) (provb Pi n vs)
          then option_map (fun c => (ReducedN.Selector n vs, c))
                 (chooseSelector S Pi n vs)
          else None) D.

    Module SOe := SetOps Wide.Package C.Package Wide.PackageSet C.PackageSet.

    (* The reduction's encode on J's original part: a chosen package with a
       provided dependency brings its selector.  Every chosen package maps
       to itself. *)
    Definition encodeW (J : W.Inst) (S : W.Resolution) : C.PackageSet.t :=
      C.PackageSet.union (SOe.map toCore S)
        (selectorsOf (backDeps (Wide.inst_deps J))
           (backProv (Wide.inst_prov J)) (backS S)).

    (* A selector the lift recognises: J's original part has the provided
       dependency the reduction makes it from. *)
    Definition recognised (J : Wide.Inst) (n : N.t) (vs : Vt.VSet.t) :
        bool :=
      Vt.Source.DependencyRel.exists_ (fun '(_, h) => DEqb.eqb h (n, vs))
        (backDeps (Wide.inst_deps J)) &&
      provb (backProv (Wide.inst_prov J)) n vs.

    Module SOd' := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.

    (* The reduction's decode drops the recognised selector packages; every
       other core package maps to itself. *)
    Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) : W.Resolution :=
      SOd'.filterMap (fun q =>
          match q with
          | (ReducedN.Selector n vs, _) =>
              if recognised J n vs then None else Some (fromCore q)
          | _ => Some (fromCore q)
          end) S'.

    Definition CarryInput := unit.
    Definition carryInput (_ : Vt.Inst) : CarryInput := tt.

    Lemma tryInvPkg_embedW : forall p, tryInvPkg (embedPkgW p) = Some p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma embedPkgW_embedPkg : forall p, embedPkgW p = embedPkg p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma mem_backVS : forall ws u,
        Vt.VSet.In u (backVS ws) <-> Wide.VSet.In (ReducedV.Orig u) ws.
    Proof.
      intros ws u; unfold backVS; rewrite SOwv.mem_filterMap; split.
      - intros [[u0 | m w v] [H E]]; cbn beta iota in E; [| discriminate E].
        injection E as ->; exact H.
      - intro H; exists (ReducedV.Orig u); split; [exact H | reflexivity].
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
      - intro Hin; exists (embedPkgW p, (ReducedN.Orig n, embedVSW vs)); split.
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
      - intro Hin; exists (embedPkgW q, (ReducedN.Orig n, embedTop v)); split.
        + apply SOpw.mem_map; exists (q, (n, v)); split;
            [exact Hin | reflexivity].
        + cbn beta iota; rewrite tryInvPkg_embedW, backTop_embed; reflexivity.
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

    Lemma prov_restrictRead : forall D Pi p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) D ->
        Prov (Lifting.restrictRead D Pi) n vs <-> Prov Pi n vs.
    Proof.
      intros D Pi p n vs HD; unfold Prov; split.
      - intros (q & v & HP & Hm); apply Lifting.mem_restrictRead in HP.
        exists q, v; split; [exact (proj1 HP) | exact Hm].
      - intros (q & v & HP & Hm); exists q, v; split; [| exact Hm].
        apply Lifting.mem_restrictRead; split; [exact HP | exists p, vs; auto].
    Qed.

    Lemma chooseSelector_restrictRead : forall S D Pi p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) D ->
        chooseSelector S (Lifting.restrictRead D Pi) n vs =
        chooseSelector S Pi n vs.
    Proof.
      intros S D Pi p n vs HD; unfold chooseSelector.
      assert (E : candidateProvides S (Lifting.restrictRead D Pi) n vs =
                  candidateProvides S Pi n vs).
      { apply Vt.ProvidesRel.ext; intros [q [n' v]].
        rewrite !mem_candidateProvides; split.
        - intros (HP & HqS & -> & Hm).
          apply Lifting.mem_restrictRead in HP; destruct HP as [HP _].
          auto.
        - intros (HP & HqS & -> & Hm); split; [| auto].
          apply Lifting.mem_restrictRead; split; [exact HP |].
          exists p, vs; auto. }
      rewrite E; reflexivity.
    Qed.

    Lemma coreResolution_normalForm : forall I S,
        coreResolution (Lifting.normalForm I) S = coreResolution I S.
    Proof.
      intros I S; apply C.PackageSet.ext; intro q.
      rewrite !mem_coreResolution.
      cbn [Lifting.normalForm Vt.inst_deps Vt.inst_prov Vt.inst_real].
      split; intro H; destruct H as [n v HS | p n vs c HD HpS Hb Ec];
        try (constructor; exact HS).
      - rewrite (chooseSelector_restrictRead _ _ (Vt.inst_prov I) _ _ _ HD)
          in Ec.
        apply (prov_restrictRead _ (Vt.inst_prov I) _ _ _ HD) in Hb.
        exact (CoreSelector _ _ _ p n vs c HD HpS Hb Ec).
      - rewrite <- (chooseSelector_restrictRead _ _ (Vt.inst_prov I) _ _ _ HD)
          in Ec.
        apply (prov_restrictRead _ (Vt.inst_prov I) _ _ _ HD) in Hb.
        exact (CoreSelector _ _ _ p n vs c HD HpS Hb Ec).
    Qed.

    Theorem encodeW_embedW_nf : forall I S,
        encodeW (embedW (Lifting.normalForm I)) (embedSW S) =
        coreResolution (Lifting.normalForm I) S.
    Proof.
      intros I S; unfold encodeW, embedW;
        cbn [Wide.inst_deps Wide.inst_prov].
      rewrite backDeps_embed, backProv_embed, backS_embed, toCore_embedSW.
      reflexivity.
    Qed.

    Theorem encodeW_embedW : forall I S,
        encodeW (embedW (Lifting.normalForm I)) (embedSW S) =
        coreResolution I S.
    Proof.
      intros I S; rewrite encodeW_embedW_nf.
      exact (coreResolution_normalForm I S).
    Qed.

    Lemma recognised_spec : forall J n vs,
        recognised J n vs = true <->
        (exists p, Vt.Source.DependencyRel.In (p, (n, vs))
                     (backDeps (Wide.inst_deps J))) /\
        Prov (backProv (Wide.inst_prov J)) n vs.
    Proof.
      intros J n vs; unfold recognised.
      rewrite andb_true_iff, Vt.Source.DependencyRel.exists_spec', provb_iff.
      apply and_iff_compat_r; split.
      - intros [[p h] [Hin Hb]]; cbn beta iota in Hb.
        apply DEqb.eqb_true_iff in Hb; subst h; exists p; exact Hin.
      - intros [p Hin]; exists (p, (n, vs)); split; [exact Hin |].
        cbn beta iota; apply DEqb.eqb_refl.
    Qed.

    Lemma recognised_embedW_nf : forall I p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
        Prov (Vt.inst_prov I) n vs ->
        recognised (embedW (Lifting.normalForm I)) n vs = true.
    Proof.
      intros I p n vs HD Hb; apply recognised_spec.
      unfold embedW; cbn [Wide.inst_deps Wide.inst_prov].
      rewrite backDeps_embed, backProv_embed.
      cbn [Lifting.normalForm Vt.inst_deps Vt.inst_prov Vt.inst_real].
      split; [exists p; exact HD |].
      exact (proj2 (prov_restrictRead _ _ _ _ _ HD) Hb).
    Qed.

    Theorem decodeW_embedW : forall I S',
        C.PackageSet.Subset S' (C.inst_real (reduce I)) ->
        decodeW (embedW (Lifting.normalForm I)) S' =
        embedSW (virtualResolution S').
    Proof.
      intros I S' Hsub; unfold decodeW.
      apply Wide.PackageSet.ext; intro p.
      rewrite SOd'.mem_filterMap; unfold embedSW; rewrite SOsw.mem_map.
      split.
      - intros [q [Hq Hf]].
        pose proof (Hsub _ Hq) as Hr; unfold reduce in Hr;
          cbn [C.inst_real] in Hr.
        apply mem_reduceReal in Hr.
        inversion Hr as [n v HR | p0 n vs m w v HD HP Hm
                        | p0 n vs u HD Hb Hu HR]; subst;
          cbn beta iota in Hf.
        + injection Hf as <-; exists (n, v); split; [| reflexivity].
          apply mem_virtualResolution; exact Hq.
        + exfalso.
          assert (Hpr : Prov (Vt.inst_prov I) n vs)
            by (exists (m, w), v; split; assumption).
          rewrite (recognised_embedW_nf I p0 n vs HD Hpr) in Hf.
          discriminate Hf.
        + exfalso; rewrite (recognised_embedW_nf I p0 n vs HD Hb) in Hf.
          discriminate Hf.
      - intros [[n v] [Hp ->]]; apply mem_virtualResolution in Hp.
        exists (embedPkg (n, v)); split; [exact Hp | reflexivity].
    Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus Vt.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import Vt.Reduction Codec.

    Definition RoundTripHyp (_ : Vt.AsReduction.Inst) := True.
    Definition ResolutionsHyp (_ : Vt.AsReduction.Inst)
        (_ : Vt.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      Lifting.virtual_lift_resolutions I S.
    Definition lift_idempotent := Lifting.virtual_lift_idempotent.

    (* The lift.  Every edge from an original package into a selector, at
       a recognised name, becomes the dependency the selector is keyed by,
       and its provider versions become provides; those selector packages
       and their edges are dropped.  Everything else is carried as it
       is. *)
    Module VEqb := UOTEqb V.

    Module SOtv := SetOps ReducedV_OT V C.VSet Vt.VSet.
    Definition origVS (ws : C.VSet.t) : Vt.VSet.t :=
      SOtv.filterMap (fun w =>
          match w with ReducedV.Orig u => Some u | _ => None end) ws.

    Module SOcp := SetOps ReducedV_OT Vt.ProvidesElt C.VSet Vt.ProvidesRel.
    Definition provsOf (n : N.t) (ws : C.VSet.t) : Vt.ProvidesRel.t :=
      SOcp.filterMap (fun u =>
          match u with
          | ReducedV.Provider m w v => Some ((m, w), (n, v))
          | _ => None
          end) ws.

    Module SOlp :=
      SetOps C.DependencyElt Vt.ProvidesElt C.DependencyRel Vt.ProvidesRel.
    Definition liftProv (D' : C.DependencyRel.t) : Vt.ProvidesRel.t :=
      SOlp.unionMap (fun e =>
          match e with
          | ((ReducedN.Orig _, ReducedV.Orig _),
             (ReducedN.Selector n _, ws)) => provsOf n ws
          | _ => Vt.ProvidesRel.empty
          end) D'.

    Definition hasSelectorb (D' : C.DependencyRel.t) (n : N.t)
        (vs : Vt.VSet.t) : bool :=
      C.DependencyRel.exists_ (fun '(q, (h, _)) =>
          match q, h with
          | (ReducedN.Orig _, ReducedV.Orig _), ReducedN.Selector n' vs' =>
              DEqb.eqb (n', vs') (n, vs)
          | _, _ => false
          end) D'.

    Definition droppedb (D' : C.DependencyRel.t) (q : C.Package.t) : bool :=
      match q with
      | (ReducedN.Selector n vs, _) => hasSelectorb D' n vs
      | _ => false
      end.

    Definition selTarget (n : N.t) (u : ReducedV.t) : Vt.Package.t :=
      match u with
      | ReducedV.Orig u => (n, u)
      | ReducedV.Provider m w _ => (m, w)
      end.

    Definition cpeqb (a b : C.Package.t) : bool :=
      match C.Package.compare a b with Eq => true | _ => false end.
    Definition nameIsb (h : ReducedN.t) (a : N.t) : bool :=
      match h with ReducedN.Orig a' => NEqb.eqb a' a | _ => false end.
    Definition verIsb (w : ReducedV.t) (b : V.t) : bool :=
      match w with ReducedV.Orig b' => VEqb.eqb b' b | _ => false end.

    (* A selector package with the reduction's edges: each needs the
       package it selects, and one needs nothing else that is real. *)
    Definition selOKb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (s : C.Package.t) (t : Vt.Package.t) : bool :=
      C.DependencyRel.for_all (fun '(q, (h, ws)) =>
          negb (cpeqb q s) ||
          (nameIsb h (fst t) && C.VSet.mem (ReducedV.Orig (snd t)) ws)) D' &&
      C.DependencyRel.exists_ (fun '(q, (h, ws)) =>
          cpeqb q s && nameIsb h (fst t) &&
          C.VSet.for_all (fun w =>
              negb (C.PackageSet.mem (ReducedN.Orig (fst t), w) R') ||
              verIsb w (snd t)) ws) D'.

    (* A selector version the dependency (n, vs) allows: a real
       version in vs, or a provider version at one in vs. *)
    Definition allowedb (vs : Vt.VSet.t) (u : ReducedV.t) : bool :=
      match u with
      | ReducedV.Orig u => Vt.VSet.mem u vs
      | ReducedV.Provider _ _ v => Vt.memTopb v vs
      end.

    (* The selector versions of an edge into the selector of (n, vs) offer
       what the dependency would in Virtual: every real provider and real
       version of n that vs allows has its selector package, of the
       reduction's shape. *)
    Definition versionsOKb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (Pi : Vt.ProvidesRel.t) (n : N.t) (vs : Vt.VSet.t)
        (ws : C.VSet.t) : bool :=
      Vt.ProvidesRel.for_all (fun '((m, w), (n', v)) =>
          negb (NEqb.eqb n' n && Vt.memTopb v vs &&
                C.PackageSet.mem (embedPkg (m, w)) R') ||
          (C.VSet.mem (ReducedV.Provider m w v) ws &&
           C.PackageSet.mem (ReducedN.Selector n vs, ReducedV.Provider m w v)
             R'))
        Pi &&
      Vt.VSet.for_all (fun u =>
          negb (C.PackageSet.mem (embedPkg (n, u)) R') ||
          (C.VSet.mem (ReducedV.Orig u) ws &&
           C.PackageSet.mem (ReducedN.Selector n vs, ReducedV.Orig u) R'))
        vs &&
      C.VSet.for_all (fun u =>
          negb (C.PackageSet.mem (ReducedN.Selector n vs, u) R') ||
          selOKb R' D' (ReducedN.Selector n vs, u) (selTarget n u)) ws.

    Definition hasProvb (ws : C.VSet.t) : bool :=
      C.VSet.exists_ (fun u =>
          match u with ReducedV.Provider _ _ _ => true | _ => false end) ws.

    Definition origPkgb (q : C.Package.t) : bool :=
      match q with
      | (ReducedN.Orig _, ReducedV.Orig _) => true
      | _ => false
      end.

    (* An edge into a selector is from an original package, offers a
       provider, has only selector versions that the selector's dependency
       allows, and, from a real source, offers what Virtual would.  An edge
       into an original name, from a package the lift keeps, is met by no
       provide: in Virtual a provide could meet it. *)
    Definition edgeOKb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (Pi : Vt.ProvidesRel.t) (e : C.DependencyElt.t) : bool :=
      match e with
      | (q, (ReducedN.Selector n vs, ws)) =>
          origPkgb q && hasProvb ws && C.VSet.for_all (allowedb vs) ws &&
          (negb (C.PackageSet.mem q R') || versionsOKb R' D' Pi n vs ws)
      | (q, (ReducedN.Orig m, ws)) =>
          droppedb D' q || negb (provb Pi m (origVS ws))
      end.

    Module SOcv := SetOps ReducedV_OT ReducedV_OT C.VSet Wide.VSet.
    Definition cvW (ws : C.VSet.t) : Wide.VSet.t := SOcv.map (fun w => w) ws.

    Module SOcd := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel Wide.Source.DependencyRel.

    Definition carryEdge (e : C.DependencyElt.t) :
        Wide.Source.DependencyElt.t :=
      let '(q, (h, ws)) := e in (fromCore q, (h, cvW ws)).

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

    Lemma nameIsb_iff : forall h a, nameIsb h a = true <-> h = ReducedN.Orig a.
    Proof.
      intros [a' | n vs] a; cbn [nameIsb].
      - rewrite NEqb.eqb_true_iff; split; intro E;
          [rewrite E; reflexivity | injection E as E; exact E].
      - split; intro E; discriminate E.
    Qed.

    Lemma verIsb_iff : forall w b, verIsb w b = true <-> w = ReducedV.Orig b.
    Proof.
      intros [b' | m u v] b; cbn [verIsb].
      - rewrite VEqb.eqb_true_iff; split; intro E;
          [rewrite E; reflexivity | injection E as E; exact E].
      - split; intro E; discriminate E.
    Qed.

    Lemma mem_origVS : forall ws u,
        Vt.VSet.In u (origVS ws) <-> C.VSet.In (ReducedV.Orig u) ws.
    Proof.
      intros ws u; unfold origVS; rewrite SOtv.mem_filterMap; split.
      - intros [[u0 | m w v] [H E]]; cbn beta iota in E; [| discriminate E].
        injection E as ->; exact H.
      - intro H; exists (ReducedV.Orig u); split; [exact H | reflexivity].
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
          w = ReducedV.Orig u.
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

    Lemma mem_provsOf : forall n ws m w n' v,
        Vt.ProvidesRel.In ((m, w), (n', v)) (provsOf n ws) <->
        n' = n /\ C.VSet.In (ReducedV.Provider m w v) ws.
    Proof.
      intros n ws m w n' v; unfold provsOf; rewrite SOcp.mem_filterMap; split.
      - intros [[u0 | m0 w0 v0] [H E]]; cbn beta iota in E; [discriminate E |].
        injection E as E1 E2 E3 E4; subst; split; [reflexivity | exact H].
      - intros [-> H]; exists (ReducedV.Provider m w v); split;
          [exact H | reflexivity].
    Qed.

    Lemma mem_liftProv : forall D' m w n v,
        Vt.ProvidesRel.In ((m, w), (n, v)) (liftProv D') <->
        exists p vs ws,
          C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws)) D' /\
          C.VSet.In (ReducedV.Provider m w v) ws.
    Proof.
      intros D' m w n v; unfold liftProv; rewrite SOlp.mem_unionMap.
      split.
      - intros [[[[a | k1 k2] [b | j1 j2 j3]] [[a' | n' vs] ws]] [He Hin]];
          cbn beta iota in Hin;
          try (destruct (SOlp.empty_in _ Hin)).
        apply mem_provsOf in Hin; destruct Hin as [-> Hw].
        exists (a, b), vs, ws; split; [exact He | exact Hw].
      - intros [[a b] [vs [ws [He Hw]]]].
        exists (embedPkg (a, b), (ReducedN.Selector n vs, ws)).
        split; [exact He |].
        cbn beta iota delta [embedPkg]; apply mem_provsOf; auto.
    Qed.

    Lemma mem_embedProvW : forall Pi q n v,
        Wide.ProvidesRel.In (q, (n, v)) (embedProvW Pi) <->
        exists m u n0 v0, Vt.ProvidesRel.In ((m, u), (n0, v0)) Pi /\
          q = embedPkgW (m, u) /\ n = ReducedN.Orig n0 /\ v = embedTop v0.
    Proof.
      intros Pi q n v; unfold embedProvW; rewrite SOpw.mem_map; split.
      - intros [[[m u] [n0 v0]] [Hin E]]; cbn beta iota in E.
        injection E as E1 E2 E3; subst; exists m, u, n0, v0; auto.
      - intros (m & u & n0 & v0 & Hin & -> & -> & ->).
        exists ((m, u), (n0, v0)); auto.
    Qed.

    Lemma mem_backS : forall S p,
        Vt.PackageSet.In p (backS S) <-> Wide.PackageSet.In (embedPkg p) S.
    Proof.
      unfold backS.
      exact (SOws.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Lemma mem_selectorsOf : forall D Pi S q,
        C.PackageSet.In q (selectorsOf D Pi S) <->
        exists p n vs c, Vt.Source.DependencyRel.In (p, (n, vs)) D /\
          Vt.PackageSet.In p S /\ Prov Pi n vs /\
          chooseSelector S Pi n vs = Some c /\
          q = (ReducedN.Selector n vs, c).
    Proof.
      intros D Pi S q; unfold selectorsOf; rewrite SOdp.mem_filterMap.
      split.
      - intros [[p [n vs]] [HD Hf]]; cbn beta iota in Hf.
        destruct (Vt.PackageSet.mem p S && provb Pi n vs) eqn:Hc;
          [| discriminate Hf].
        rewrite andb_true_iff, Vt.PackageSet.mem_spec, provb_iff in Hc.
        destruct (chooseSelector S Pi n vs) as [c |] eqn:Ec;
          [| discriminate Hf].
        injection Hf as <-; destruct Hc as [Hp Hb].
        exists p, n, vs, c; auto 6.
      - intros (p & n & vs & c & HD & Hp & Hb & Ec & ->); exists (p, (n, vs)).
        split; [exact HD | cbn beta iota].
        apply Vt.PackageSet.mem_spec in Hp; apply provb_iff in Hb.
        rewrite Hp, Hb, Ec; reflexivity.
    Qed.

    Definition HasSelector (D' : C.DependencyRel.t) (n : N.t)
        (vs : Vt.VSet.t) : Prop :=
      exists p ws,
        C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws)) D'.

    Lemma hasSelectorb_iff : forall D' n vs,
        hasSelectorb D' n vs = true <-> HasSelector D' n vs.
    Proof.
      intros D' n vs; unfold hasSelectorb, HasSelector.
      rewrite C.DependencyRel.exists_spec'; split.
      - intros [[[[a | k1 k2] [b | j1 j2 j3]] [[m | n' vs'] ws]] [He Hb]];
          cbn beta iota in Hb; try discriminate Hb.
        apply DEqb.eqb_true_iff in Hb; injection Hb as -> ->.
        exists (a, b), ws; exact He.
      - intros [[a b] [ws He]];
        exists (embedPkg (a, b), (ReducedN.Selector n vs, ws)).
        split; [exact He |]; cbn beta iota delta [embedPkg].
        apply DEqb.eqb_refl.
    Qed.

    Lemma embed_fst_snd : forall t : Vt.Package.t,
        embedPkg t = (ReducedN.Orig (fst t), ReducedV.Orig (snd t)).
    Proof. intros [a b]; reflexivity. Qed.

    Definition SelectorOK (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (s : C.Package.t) (t : Vt.Package.t) : Prop :=
      (forall h ws, C.DependencyRel.In (s, (h, ws)) D' ->
         h = ReducedN.Orig (fst t) /\ C.VSet.In (ReducedV.Orig (snd t)) ws) /\
      (exists ws, C.DependencyRel.In (s, (ReducedN.Orig (fst t), ws)) D' /\
         forall w, C.VSet.In w ws ->
           C.PackageSet.In (ReducedN.Orig (fst t), w) R' ->
           w = ReducedV.Orig (snd t)).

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
        exists (s, (ReducedN.Orig (fst t), ws)); split; [exact He |];
          cbv beta iota.
        rewrite (proj2 (cpeqb_iff s s) eq_refl),
          (proj2 (nameIsb_iff _ _) eq_refl); cbn [andb].
        apply C.VSet.for_all_spec'; intros w Hw; cbv beta; apply orb_true_iff.
        destruct (C.PackageSet.mem (ReducedN.Orig (fst t), w) R') eqn:E;
          [right | left; first [reflexivity | apply negb_true_iff; assumption]].
        apply verIsb_iff; apply Hp; [exact Hw | apply C.PackageSet.mem_spec;
                                       exact E].
    Qed.

    Definition Allowed (vs : Vt.VSet.t) (u : ReducedV.t) : Prop :=
      match u with
      | ReducedV.Orig u => Vt.VSet.In u vs
      | ReducedV.Provider _ _ v => Vt.MemTop v vs
      end.

    Lemma allowedb_iff : forall vs u, allowedb vs u = true <-> Allowed vs u.
    Proof.
      intros vs [u | m w v]; cbn [allowedb Allowed];
        [apply Vt.VSet.mem_spec | apply Vt.memTopb_iff].
    Qed.

    Definition VersionsOK (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (Pi : Vt.ProvidesRel.t) (n : N.t) (vs : Vt.VSet.t)
        (ws : C.VSet.t) : Prop :=
      (forall m w v, Vt.ProvidesRel.In ((m, w), (n, v)) Pi ->
         Vt.MemTop v vs -> C.PackageSet.In (embedPkg (m, w)) R' ->
         C.VSet.In (ReducedV.Provider m w v) ws /\
         C.PackageSet.In (ReducedN.Selector n vs, ReducedV.Provider m w v)
           R') /\
      (forall u, Vt.VSet.In u vs -> C.PackageSet.In (embedPkg (n, u)) R' ->
         C.VSet.In (ReducedV.Orig u) ws /\
         C.PackageSet.In (ReducedN.Selector n vs, ReducedV.Orig u) R') /\
      (forall u, C.VSet.In u ws ->
         C.PackageSet.In (ReducedN.Selector n vs, u) R' ->
         SelectorOK R' D' (ReducedN.Selector n vs, u) (selTarget n u)).

    Lemma versionsOKb_iff : forall R' D' Pi n vs ws,
        versionsOKb R' D' Pi n vs ws = true <-> VersionsOK R' D' Pi n vs ws.
    Proof.
      intros R' D' Pi n vs ws; unfold versionsOKb, VersionsOK.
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
          destruct (NEqb.eqb n' n && Vt.memTopb v vs &&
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
          destruct (C.PackageSet.mem (ReducedN.Selector n vs, w) R') eqn:E;
            [right
            | left; first [reflexivity | apply negb_true_iff; assumption]].
          apply selOKb_iff; apply H3;
            [exact Hw | apply C.PackageSet.mem_spec; exact E].
    Qed.

    Lemma hasProvb_iff : forall ws,
        hasProvb ws = true <->
        exists m w v, C.VSet.In (ReducedV.Provider m w v) ws.
    Proof.
      intro ws; unfold hasProvb; rewrite C.VSet.exists_spec'; split.
      - intros [[u | m u v] [Hw Hb]]; cbv beta iota in Hb;
          [discriminate Hb | exists m, u, v; exact Hw].
      - intros (m & u & v & Hw); exists (ReducedV.Provider m u v).
        split; [exact Hw | reflexivity].
    Qed.

    Lemma origPkgb_iff : forall q,
        origPkgb q = true <-> exists p, q = embedPkg p.
    Proof.
      intros [[a | k1 k2] [b | j1 j2 j3]]; cbn [origPkgb].
      - split; [intros _; exists (a, b); reflexivity | intros _; reflexivity].
      - split; [discriminate | intros [[c d] E]; discriminate E].
      - split; [discriminate | intros [[c d] E]; discriminate E].
      - split; [discriminate | intros [[c d] E]; discriminate E].
    Qed.

    Definition EdgeOK (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (Pi : Vt.ProvidesRel.t) (e : C.DependencyElt.t) : Prop :=
      match e with
      | (q, (ReducedN.Selector n vs, ws)) =>
          (exists p, q = embedPkg p) /\
          (exists m w v, C.VSet.In (ReducedV.Provider m w v) ws) /\
          (forall u, C.VSet.In u ws -> Allowed vs u) /\
          (C.PackageSet.In q R' -> VersionsOK R' D' Pi n vs ws)
      | (q, (ReducedN.Orig m, ws)) =>
          droppedb D' q = false -> ~ Prov Pi m (origVS ws)
      end.

    Lemma edgeOKb_iff : forall R' D' Pi e,
        edgeOKb R' D' Pi e = true <-> EdgeOK R' D' Pi e.
    Proof.
      intros R' D' Pi [q [[m | n vs] ws]]; cbn [edgeOKb EdgeOK].
      - rewrite orb_true_iff, negb_true_iff.
        destruct (droppedb D' q); split.
        + intros _ H; discriminate H.
        + intros _; left; reflexivity.
        + intros [H | H]; [discriminate H |].
          intros _ Hp; apply provb_iff in Hp; congruence.
        + intro H; right.
          destruct (provb Pi m (origVS ws)) eqn:E; [| reflexivity].
          exfalso; apply (H eq_refl); apply provb_iff; exact E.
      - rewrite !andb_true_iff, origPkgb_iff, hasProvb_iff, orb_true_iff,
          negb_true_iff, versionsOKb_iff, C.VSet.for_all_spec'.
        setoid_rewrite allowedb_iff.
        split.
        + intros [[[Hq Hp] Ha] Ho]; split; [exact Hq |].
          split; [exact Hp | split; [exact Ha |]].
          intro Hr; destruct Ho as [Ho | Ho]; [| exact Ho].
          apply C.PackageSet.mem_spec in Hr; congruence.
        + intros [Hq [Hp [Ha Ho]]]; split; [split; [split |] |];
            try assumption.
          destruct (C.PackageSet.mem q R') eqn:E;
            [right; apply Ho; apply C.PackageSet.mem_spec; exact E
            | left; reflexivity].
    Qed.

    Lemma own_reduce : forall I p n vs ws,
        C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws))
          (reduceDeps I) <->
        Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) /\
          Prov (Vt.inst_prov I) n vs /\
          ws = selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs.
    Proof.
      intros I [a b] n vs ws; rewrite mem_reduceDeps; cbn [embedPkg]; split.
      - intro H; inversion H as [| a0 b0 n0 vs0 HD Hb | |]; subst; auto.
      - intros (HD & Hb & ->); apply DepsSelector; assumption.
    Qed.

    Lemma orig_reduce : forall I p n ws,
        C.DependencyRel.In (embedPkg p, (ReducedN.Orig n, ws))
          (reduceDeps I) <->
        exists vs, Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) /\
          ~ Prov (Vt.inst_prov I) n vs /\ ws = embedVS vs.
    Proof.
      intros I [a b] n ws; rewrite mem_reduceDeps; cbn [embedPkg]; split.
      - intro H; inversion H as [a0 b0 n0 vs HD Hb | | |]; subst.
        exists vs; auto.
      - intros (vs & HD & Hb & ->); apply DepsOrig; assumption.
    Qed.

    Lemma hasSelector_reduce : forall I p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
        Prov (Vt.inst_prov I) n vs -> hasSelectorb (reduceDeps I) n vs = true.
    Proof.
      intros I p n vs HD Hb; apply hasSelectorb_iff.
      exists p, (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
      apply own_reduce; auto.
    Qed.

    Lemma liftProv_reduce : forall I,
        liftProv (reduceDeps I) =
        Lifting.restrictRead (Vt.inst_deps I) (Vt.inst_prov I).
    Proof.
      intro I; apply Vt.ProvidesRel.ext; intros [[m u] [n v]].
      rewrite mem_liftProv, Lifting.mem_restrictRead; split.
      - intros (p & vs & ws & He & Hw); apply own_reduce in He.
        destruct He as (HD & _ & ->).
        apply mem_selectorVersions in Hw.
        destruct Hw as [(m0 & w0 & v0 & HP & Hm & E) | (u0 & _ & _ & E)];
          [| discriminate E].
        injection E; intros; subst.
        split; [exact HP | exists p, vs; split; assumption].
      - intros [HP (p & vs & HD & Hm)].
        exists p, vs,
          (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
        split.
        + apply own_reduce; split; [exact HD |].
          split; [exists (m, u), v; split; assumption | reflexivity].
        + apply mem_selectorVersions; left; exists m, u, v; auto.
    Qed.

    Lemma versionsOK_reduce : forall I p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
        Prov (Vt.inst_prov I) n vs ->
        VersionsOK (reduceReal I) (reduceDeps I) (liftProv (reduceDeps I))
          n vs (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
    Proof.
      intros I p n vs HD Hb; split; [| split].
      - intros m u v HPi Hm _.
        rewrite liftProv_reduce in HPi.
        apply Lifting.mem_restrictRead in HPi; destruct HPi as [HPi _].
        split; [apply mem_selectorVersions; left; exists m, u, v; auto |].
        apply mem_reduceReal; eapply RealProvider; eassumption.
      - intros u Hu Hr; apply embedPkg_mem_real in Hr.
        split; [apply mem_selectorVersions; right; exists u; auto |].
        apply mem_reduceReal; eapply RealDirect; eassumption.
      - intros w Hw Hs; apply mem_reduceReal in Hs.
        destruct w as [u | m u v]; cbn [selTarget fst snd]; split.
        + intros h ws He; apply mem_reduceDeps in He.
          inversion He; subst.
          split; [reflexivity | apply C.VSet.singleton_spec; reflexivity].
        + inversion Hs as [| | p0 n0 vs0 u0 HD0 Hb0 Hu0 HR0]; subst.
          exists (C.VSet.singleton (ReducedV.Orig u)); split.
          * apply mem_reduceDeps; eapply DepsDirect; eassumption.
          * intros w' Hw' _; apply C.VSet.singleton_spec in Hw'; exact Hw'.
        + intros h ws He; apply mem_reduceDeps in He.
          inversion He; subst.
          split; [reflexivity | apply C.VSet.singleton_spec; reflexivity].
        + inversion Hs as [| p0 n0 vs0 m0 u0 v0 HD0 HP0 Hm0 |]; subst.
          exists (C.VSet.singleton (ReducedV.Orig u)); split.
          * apply mem_reduceDeps; eapply DepsProvider; eassumption.
          * intros w' Hw' _; apply C.VSet.singleton_spec in Hw'; exact Hw'.
    Qed.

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
      - split; [exists (a, b); reflexivity |]; split; [| split].
        + destruct Hb as ([m w] & v & HP & Hm); exists m, w, v.
          apply mem_selectorVersions; left; exists m, w, v; auto.
        + intros u Hu; apply mem_selectorVersions in Hu.
          destruct Hu as [(m & w & v & _ & Hm & ->) | (u0 & Hu & _ & ->)];
            exact Hm || exact Hu.
        + intros _; eapply versionsOK_reduce; eassumption.
      - intro Hd; exfalso; cbn [droppedb] in Hd.
        assert (Hb : Prov (Vt.inst_prov I) n vs)
          by (exists (m, w), v; split; assumption).
        rewrite (hasSelector_reduce I p n vs HD Hb) in Hd; discriminate Hd.
      - intro Hd; exfalso; cbn [droppedb] in Hd.
        rewrite (hasSelector_reduce I p n vs HD Hb) in Hd; discriminate Hd.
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
      | (ReducedN.Selector n vs, _) => rec n && hasSelectorb D' n vs
      | _ => false
      end.

    Definition liftProvX (rec : N.t -> bool) (D' : C.DependencyRel.t) :
        Vt.ProvidesRel.t :=
      Vt.ProvidesRel.filter (fun '(_, (n, _)) => rec n) (liftProv D').

    Definition liftDepsX (rec : N.t -> bool) (D' : C.DependencyRel.t) :
        Wide.Source.DependencyRel.t :=
      SOcd.filterMap (fun e =>
          match e with
          | ((ReducedN.Orig a, ReducedV.Orig b), (ReducedN.Selector n vs, _)) =>
              if rec n
              then Some (embedPkgW (a, b), (ReducedN.Orig n, embedVSW vs))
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
          | (_, (ReducedN.Selector n _, _)) => Some n
          | _ => None
          end) D'.

    (* What does not depend on the other names: the edges into n's
       selectors, and the root. *)
    Definition localb (R' : C.PackageSet.t) (D' : C.DependencyRel.t)
        (r' : C.Package.t) (n : N.t) : bool :=
      C.DependencyRel.for_all (fun e =>
          match e with
          | (_, (ReducedN.Selector n' _, _)) =>
              negb (NEqb.eqb n' n) || edgeOKb R' D' (liftProv D') e
          | _ => true
          end) D' &&
      match r' with
      | (ReducedN.Selector n' vs, _) =>
          negb (NEqb.eqb n' n && hasSelectorb D' n' vs)
      | _ => true
      end.

    (* What does: the edges into Orig n from what the lift keeps. *)
    Definition origOKb (rec : N.t -> bool) (D' : C.DependencyRel.t)
        (n : N.t) : bool :=
      C.DependencyRel.for_all (fun e =>
          match e with
          | (q, (ReducedN.Orig m, ws)) =>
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

    (* What a set of recognised names must satisfy. *)
    Definition GoodX (rec : N.t -> bool) (I' : C.Inst) : Prop :=
      forall n, rec n = true ->
        (forall q vs ws,
           C.DependencyRel.In (q, (ReducedN.Selector n vs, ws))
             (C.inst_deps I') ->
           EdgeOK (C.inst_real I') (C.inst_deps I')
             (liftProv (C.inst_deps I')) (q, (ReducedN.Selector n vs, ws))) /\
        (forall vs w, C.inst_root I' = (ReducedN.Selector n vs, w) ->
           hasSelectorb (C.inst_deps I') n vs = false) /\
        (forall q ws,
           C.DependencyRel.In (q, (ReducedN.Orig n, ws)) (C.inst_deps I') ->
           droppedX rec (C.inst_deps I') q = false ->
           ~ Prov (liftProv (C.inst_deps I')) n (origVS ws)).

    Lemma mem_liftProvX : forall rec D' m w n v,
        Vt.ProvidesRel.In ((m, w), (n, v)) (liftProvX rec D') <->
        rec n = true /\ Vt.ProvidesRel.In ((m, w), (n, v)) (liftProv D').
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
        exists n vs w, q = (ReducedN.Selector n vs, w) /\ rec n = true /\
          HasSelector D' n vs.
    Proof.
      intros rec D' [[a | n vs] w]; cbn [droppedX].
      - split; [intro E; discriminate E |].
        intros (n & vs & w' & E & _); discriminate E.
      - rewrite andb_true_iff, hasSelectorb_iff; split;
          [intros [Hr H]; exists n, vs, w; auto |].
        intros (n' & vs' & w' & E & Hr & H); injection E as -> -> ->; auto.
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
        (exists p n vs ws0,
           C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws0)) D' /\
           rec n = true /\ q = embedPkgW p /\ h = ReducedN.Orig n /\
           ws = embedVSW vs) \/
        (exists ws0, C.DependencyRel.In (q, (h, ws0)) D' /\ ws = cvW ws0 /\
           droppedX rec D' q = false /\
           (forall p n vs, q = embedPkg p -> h = ReducedN.Selector n vs ->
              rec n = false)).
    Proof.
      intros rec D' q h ws; unfold liftDepsX; rewrite SOcd.mem_filterMap.
      split.
      - intros [[q0 [h0 ws0]] [He Hf]].
        destruct q0 as [[a | k1 k2] [b | j1 j2 j3]];
          [destruct h0 as [m | n vs] | | |];
          cbn [droppedX carryEdge] in Hf.
        + injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [reflexivity |]]].
          intros p n vs _ E; discriminate E.
        + destruct (rec n) eqn:Er.
          * injection Hf; intros; subst; left; exists (a, b), n, vs, ws0.
            split; [exact He | split; [exact Er |]].
            split; [reflexivity | split; reflexivity].
          * injection Hf; intros; subst; right; exists ws0.
            split; [exact He | split; [reflexivity | split; [reflexivity |]]].
            intros p' n' vs' _ E'; injection E'; intros; subst; exact Er.
        + injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [reflexivity |]]].
          intros [c d] n' vs' E _; discriminate E.
        + destruct (rec k1 && hasSelectorb D' k1 k2) eqn:Eh;
            [discriminate Hf |].
          injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [exact Eh |]]].
          intros [c d] n' vs' E _; discriminate E.
        + destruct (rec k1 && hasSelectorb D' k1 k2) eqn:Eh;
            [discriminate Hf |].
          injection Hf; intros; subst; right; exists ws0.
          split; [exact He | split; [reflexivity | split; [exact Eh |]]].
          intros [c d] n' vs' E _; discriminate E.
      - intros [(p & n & vs & ws0 & He & Hr & -> & -> & ->)
               | (ws0 & He & -> & Hd & Hown)].
        + exists (embedPkg p, (ReducedN.Selector n vs, ws0)); split;
          [exact He |].
          destruct p as [a b]; cbn beta iota delta [embedPkg].
          rewrite Hr; reflexivity.
        + exists (q, (h, ws0)); split; [exact He |].
          destruct q as [[a | k1 k2] [b | j1 j2 j3]];
            [destruct h as [m | n vs] | | |];
            cbn [droppedX carryEdge] in Hd |- *; try reflexivity.
          * rewrite (Hown (a, b) n vs eq_refl eq_refl); reflexivity.
          * rewrite Hd; reflexivity.
          * rewrite Hd; reflexivity.
    Qed.

    Lemma mem_backDeps_liftDepsX : forall rec D' p n vs,
        Vt.Source.DependencyRel.In (p, (n, vs))
          (backDeps (liftDepsX rec D')) <->
        (exists ws0,
           C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws0)) D' /\
           rec n = true) \/
        (exists ws, C.DependencyRel.In (embedPkg p, (ReducedN.Orig n, ws)) D' /\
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
        destruct Hin as [(p' & n' & vs' & ws0 & He & Hr & E1 & E2 & E3)
                        | (ws0 & He & E1 & _ & _)].
        + rewrite embedPkgW_embedPkg in E1.
          apply embedPkg_injective in E1; injection E2 as E2; subst.
          rewrite backVS_embed.
          left; exists ws0; split; [exact He | exact Hr].
        + subst ws; right; exists ws0; split; [exact He | apply backVS_cvW].
      - intros [(ws0 & He & Hr) | (ws & He & ->)].
        + exists (embedPkgW p, (ReducedN.Orig n, embedVSW vs)).
          split; [apply mem_liftDepsX; left; exists p, n, vs, ws0; auto |].
          cbn beta iota; rewrite tryInvPkg_embedW, backVS_embed; reflexivity.
        + exists (embedPkg p, (ReducedN.Orig n, cvW ws)); split.
          * apply mem_liftDepsX; right; exists ws.
            split; [exact He | split; [reflexivity |]].
            split;
              [apply droppedX_embed | intros p' n' vs' _ E; discriminate E].
          * cbn beta iota; rewrite tryInvPkg_embed, backVS_cvW; reflexivity.
    Qed.

    Lemma encode_liftX : forall rec R' D' r' S,
        encodeW (liftX rec (C.MkInst R' D' r')) S =
        C.PackageSet.union (SOe.map toCore S)
          (selectorsOf (backDeps (liftDepsX rec D')) (liftProvX rec D')
             (backS S)).
    Proof.
      intros; unfold encodeW, liftX; cbn [Wide.inst_deps Wide.inst_prov
        C.inst_deps]; rewrite backProv_embed; reflexivity.
    Qed.

    Lemma prov_selectorX : forall rec D' p n vs ws m w v, rec n = true ->
        C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws)) D' ->
        C.VSet.In (ReducedV.Provider m w v) ws -> Vt.MemTop v vs ->
        Prov (liftProvX rec D') n vs.
    Proof.
      intros rec D' p n vs ws m w v Hr He Hw Hm; apply provX_iff.
      split; [exact Hr |]; exists (m, w), v; split; [| exact Hm].
      apply mem_liftProv; exists p, vs, ws; split; assumption.
    Qed.

    Lemma recognised_liftX : forall rec I' n vs, GoodX rec I' ->
        recognised (liftX rec I') n vs = true <->
        rec n = true /\ HasSelector (C.inst_deps I') n vs.
    Proof.
      intros rec [R' D' r'] n vs HG; cbn [C.inst_deps C.inst_real] in *.
      rewrite recognised_spec; unfold liftX;
        cbn [Wide.inst_deps Wide.inst_prov C.inst_deps]; rewrite backProv_embed.
      split.
      - intros [[p Hd] Hb]; apply mem_backDeps_liftDepsX in Hd.
        destruct Hd as [(ws0 & He & Hr) | (ws & He & ->)];
          [split; [exact Hr | exists p, ws0; exact He] |].
        apply provX_iff in Hb; destruct Hb as [Hr Hb]; exfalso.
        destruct (HG n Hr) as [_ [_ H2]].
        exact (H2 _ _ He (droppedX_embed rec D' p) Hb).
      - intros [Hr [p [ws He]]]; split.
        + exists p; apply mem_backDeps_liftDepsX; left; exists ws; auto.
        + destruct (HG n Hr) as [H1 _].
          destruct (H1 _ _ _ He) as [_ [(m & u & v & Hw) [Ha _]]].
          exact (prov_selectorX rec D' p n vs ws m u v Hr He Hw (Ha _ Hw)).
    Qed.

    Lemma mem_decode_liftX : forall rec I' S' q, GoodX rec I' ->
        Wide.PackageSet.In q (decodeW (liftX rec I') S') <->
        C.PackageSet.In q S' /\ droppedX rec (C.inst_deps I') q = false.
    Proof.
      intros rec I' S' q HG; unfold decodeW.
      rewrite SOd'.mem_filterMap; split.
      - intros [q0 [Hq Hf]]; cbv beta in Hf.
        destruct q0 as [[a | n vs] w].
        + injection Hf as <-; split; [exact Hq | reflexivity].
        + destruct (recognised (liftX rec I') n vs) eqn:Er;
            [discriminate Hf |].
          injection Hf as <-; split; [exact Hq |]; cbn [droppedX fromCore].
          destruct (rec n && hasSelectorb (C.inst_deps I') n vs) eqn:Eh;
            [| reflexivity].
          apply andb_true_iff in Eh; destruct Eh as [Hr Eh].
          apply hasSelectorb_iff in Eh.
          pose proof (proj2 (recognised_liftX rec I' n vs HG) (conj Hr Eh)).
          congruence.
      - intros [Hq Hd]; exists q; split; [exact Hq |]; cbv beta.
        destruct q as [[a | n vs] w]; [reflexivity |].
        cbn [droppedX] in Hd.
        destruct (recognised (liftX rec I') n vs) eqn:Er; [| reflexivity].
        apply (recognised_liftX rec I' n vs HG) in Er.
        destruct Er as [Hr Eh]; apply hasSelectorb_iff in Eh.
        rewrite Hr, Eh in Hd; discriminate Hd.
    Qed.

    Lemma goodX_root : forall rec I', GoodX rec I' ->
        droppedX rec (C.inst_deps I') (C.inst_root I') = false.
    Proof.
      intros rec I' HG.
      destruct (C.inst_root I') as [[a | n vs] w] eqn:Er; [reflexivity |].
      cbn [droppedX]; destruct (rec n) eqn:Hr; [| reflexivity].
      destruct (HG n Hr) as [_ [H3 _]]; rewrite (H3 vs w Er); reflexivity.
    Qed.

    Theorem liftX_sound : forall rec I', GoodX rec I' ->
        forall S, Wide.IsResolution (liftX rec I') S ->
        C.IsResolution I' (encodeW (liftX rec I') S).
    Proof.
      intros rec [R' D' r'] HG S Hres.
      unfold GoodX in HG; cbn [C.inst_real C.inst_deps C.inst_root] in HG.
      rewrite encode_liftX.
      destruct Hres as [Hsub HrS Hclo Huniq].
      cbn [liftX Wide.inst_real Wide.inst_deps Wide.inst_prov Wide.inst_root
           C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hclo.
      assert (Hreal : forall q, Wide.PackageSet.In q S ->
                C.PackageSet.In q R' /\ droppedX rec D' q = false)
        by (intros q Hq; apply mem_liftRealX; exact (Hsub _ Hq)).
      assert (HbS : forall p, Vt.PackageSet.In p (backS S) ->
                C.PackageSet.In (embedPkg p) R')
        by (intros p Hp; apply mem_backS in Hp; exact (proj1 (Hreal _ Hp))).
      assert (Hown : forall p n vs ws c, rec n = true ->
          Wide.PackageSet.In (embedPkg p) S ->
          C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws)) D' ->
          chooseSelector (backS S) (liftProvX rec D') n vs = Some c ->
          C.VSet.In c ws /\ C.PackageSet.In (ReducedN.Selector n vs, c) R' /\
          SelectorOK R' D' (ReducedN.Selector n vs, c) (selTarget n c) /\
          Wide.PackageSet.In (embedPkg (selTarget n c)) S).
      { intros p n vs ws c Hr Hp He Ec.
        destruct (HG n Hr) as [H1 _].
        destruct (H1 _ _ _ He) as [_ [_ [_ Ho]]].
        destruct (Ho (proj1 (Hreal _ Hp))) as [HoP [HoO HoS]].
        destruct (chooseSelector_some _ _ _ _ _ Ec)
          as [(m & u & v & -> & HmS & Hm & HP) | (u & -> & Hu & HuS)].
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
          exists ws, C.DependencyRel.In
            (embedPkg p, (ReducedN.Selector n vs, ws)) D' /\ rec n = true).
      { intros p n vs Hd Hb; apply mem_backDeps_liftDepsX in Hd.
        destruct Hd as [H | (ws & He & ->)]; [exact H |].
        apply provX_iff in Hb; destruct Hb as [Hr Hb]; exfalso.
        destruct (HG n Hr) as [_ [_ H2]].
        exact (H2 _ _ He (droppedX_embed rec D' p) Hb). }
      assert (Hmem : forall q, C.PackageSet.In q
          (C.PackageSet.union (SOe.map toCore S)
             (selectorsOf (backDeps (liftDepsX rec D')) (liftProvX rec D')
                (backS S))) <->
          Wide.PackageSet.In q S \/
          exists p n vs ws c,
            C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws)) D' /\
            rec n = true /\ Wide.PackageSet.In (embedPkg p) S /\
            chooseSelector (backS S) (liftProvX rec D') n vs = Some c /\
            q = (ReducedN.Selector n vs, c)).
      { intro q; rewrite C.PackageSet.union_spec, SOe.mem_map,
          mem_selectorsOf; split.
        - intros [[x [Hx ->]] | (p & n & vs & c & Hd & Hp & Hb & Ec & ->)];
            [left; exact Hx |].
          destruct (Hsel p n vs Hd Hb) as [ws [He Hr]].
          right; exists p, n, vs, ws, c.
          split; [exact He | split; [exact Hr |]].
          split; [apply mem_backS; exact Hp | split; [exact Ec | reflexivity]].
        - intros [Hq | (p & n & vs & ws & c & He & Hr & Hp & Ec & ->)];
            [left; exists q; split; [exact Hq | reflexivity] |].
          right; exists p, n, vs, c.
          split; [apply mem_backDeps_liftDepsX; left; exists ws; auto |].
          split; [apply mem_backS; exact Hp |].
          destruct (HG n Hr) as [H1 _].
          destruct (H1 _ _ _ He) as [_ [(m & u & v & Hw) [Ha _]]].
          split; [exact (prov_selectorX rec D' p n vs ws m u v Hr He Hw
                           (Ha _ Hw)) |].
          split; [exact Ec | reflexivity]. }
      constructor; cbn [C.inst_real C.inst_deps C.inst_root].
      - intros q Hq; apply Hmem in Hq.
        destruct Hq as [Hq | (p & n & vs & ws & c & He & Hr & Hp & Ec & ->)];
          [exact (proj1 (Hreal _ Hq)) |].
        exact (proj1 (proj2 (Hown p n vs ws c Hr Hp He Ec))).
      - apply Hmem; left; exact HrS.
      - intros q Hq h ws He; apply Hmem in Hq.
        destruct Hq as [Hq | (p & n & vs & ws0 & c & He0 & Hr0 & Hp & Ec & ->)].
        + destruct h as [m | n vs].
          * assert (Hd :
                    Wide.Source.DependencyRel.In (q, (ReducedN.Orig m, cvW ws))
                      (liftDepsX rec D')).
            { apply mem_liftDepsX; right; exists ws.
              split; [exact He | split; [reflexivity |]].
              split; [exact (proj2 (Hreal _ Hq)) |].
              intros p n vs _ E; discriminate E. }
            destruct (Hclo _ Hq _ _ Hd)
              as [(v & Hv & HvS) | (m' & w' & _ & v' & Hm & HP)].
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
               destruct (H1 _ _ _ He) as [[p ->] _].
               assert (Hd : Wide.Source.DependencyRel.In
                         (embedPkgW p, (ReducedN.Orig n, embedVSW vs))
                         (liftDepsX rec D'))
                 by (apply mem_liftDepsX; left; exists p, n, vs, ws; auto).
               assert (HpW : Wide.PackageSet.In (embedPkgW p) S)
                 by (rewrite embedPkgW_embedPkg; exact Hq).
               assert (Hc : exists c,
                         chooseSelector (backS S) (liftProvX rec D') n vs =
                         Some c).
               { apply chooseSelector_spec.
                 destruct (Hclo _ HpW _ _ Hd)
                   as [(v & Hv & HvS) | (m' & w' & HqS & v' & Hm & HP)].
                 - apply mem_embedVSW in Hv; destruct Hv as [u [Hu ->]].
                   right; exists u; split; [exact Hu |].
                   apply mem_backS; exact HvS.
                 - apply mem_embedProvW in HP.
                   destruct HP as (m & u & n0 & v & HP & E1 & E2 & ->).
                   injection E2 as <-.
                   left; exists m, u; split.
                   + apply mem_backS; rewrite <- embedPkgW_embedPkg, <- E1.
                     exact HqS.
                   + exists v; split; [apply memTop_embed; exact Hm |].
                     exact HP. }
               destruct Hc as [c Ec].
               destruct (Hown p n vs ws c Hr Hq He Ec) as [Hc _].
               exists c; split; [exact Hc |].
               apply Hmem; right; exists p, n, vs, ws, c; auto.
            -- assert (Hd : Wide.Source.DependencyRel.In
                        (q, (ReducedN.Selector n vs, cvW ws))
                          (liftDepsX rec D')).
               { apply mem_liftDepsX; right; exists ws.
                 split; [exact He | split; [reflexivity |]].
                 split; [exact (proj2 (Hreal _ Hq)) |].
                 intros p' n' vs' _ E; injection E as <- _; exact Hr. }
               destruct (Hclo _ Hq _ _ Hd)
                 as [(v & Hv & HvS) | (m' & w' & _ & v' & _ & HP)].
               ++ exists v; split; [apply mem_cvW; exact Hv |].
                  apply Hmem; left; exact HvS.
               ++ exfalso; apply mem_embedProvW in HP.
                  destruct HP as (m0 & u0 & n0 & v0 & _ & _ & E2 & _).
                  discriminate E2.
        + destruct (Hown p n vs ws0 c Hr0 Hp He0 Ec)
            as [_ [_ [[Hall _] HtS]]].
          destruct (Hall h ws He) as [-> Hw].
          exists (ReducedV.Orig (snd (selTarget n c))); split; [exact Hw |].
          apply Hmem; left; rewrite <- embed_fst_snd; exact HtS.
      - intros nm w w' H1 H2; apply Hmem in H1, H2.
        destruct H1 as [H1 | (p1 & n1 & vs1 & ws1 & c1 & He1 & Hr1 & Hp1
                              & Ec1 & E1)];
          destruct H2 as [H2 | (p2 & n2 & vs2 & ws2 & c2 & He2 & Hr2 & Hp2
                                & Ec2 & E2)].
        + exact (Huniq _ _ _ H1 H2).
        + exfalso; injection E2 as -> _.
          assert (Hd : droppedX rec D' (ReducedN.Selector n2 vs2, w) = true)
            by (apply droppedX_iff; exists n2, vs2, w; split;
                [reflexivity | split; [exact Hr2 | exists p2, ws2; exact He2]]).
          pose proof (proj2 (Hreal _ H1)) as Hf.
          cbn [droppedX] in Hd, Hf; congruence.
        + exfalso; injection E1 as -> _.
          assert (Hd : droppedX rec D' (ReducedN.Selector n1 vs1, w') = true)
            by (apply droppedX_iff; exists n1, vs1, w'; split;
                [reflexivity | split; [exact Hr1 | exists p1, ws1; exact He1]]).
          pose proof (proj2 (Hreal _ H2)) as Hf.
          cbn [droppedX] in Hd, Hf; congruence.
        + injection E1 as -> ->; injection E2 as En Evs ->; subst n2 vs2.
          rewrite Ec1 in Ec2; injection Ec2 as E; exact E.
    Qed.

    Theorem liftX_complete : forall rec I', GoodX rec I' ->
        forall S', C.IsResolution I' S' ->
        Wide.IsResolution (liftX rec I') (decodeW (liftX rec I') S').
    Proof.
      intros rec [R' D' r'] HG S' HS'.
      pose proof (fun q => mem_decode_liftX rec _ S' q HG) as Hfst.
      pose proof (goodX_root rec _ HG) as Hroot.
      unfold GoodX in HG.
      cbn [C.inst_real C.inst_deps C.inst_root] in HG, Hroot, Hfst.
      set (F := decodeW (liftX rec (C.MkInst R' D' r')) S') in *.
      clearbody F.
      destruct HS' as [Hsub HrS Hdep Huniq].
      cbn [C.inst_real C.inst_deps C.inst_root] in Hsub, HrS, Hdep.
      assert (Hsel : forall p n vs ws, rec n = true ->
          C.PackageSet.In (embedPkg p) S' ->
          C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws)) D' ->
          exists w, C.VSet.In w ws /\ Allowed vs w /\
            C.PackageSet.In (ReducedN.Selector n vs, w) S' /\
            C.PackageSet.In (embedPkg (selTarget n w)) S').
      { intros p n vs ws Hr Hp He.
        destruct (Hdep _ Hp _ _ He) as [w [Hw HwS]].
        destruct (HG n Hr) as [H1 _].
        destruct (H1 _ _ _ He) as [_ [_ [Ha Ho]]].
        destruct (Ho (Hsub _ Hp)) as [_ [_ HoS]].
        destruct (HoS w Hw (Hsub _ HwS)) as [_ [ws' [He' Hpin]]].
        destruct (Hdep _ HwS _ _ He') as [w' [Hw' Hw'S]].
        exists w; split; [exact Hw | split; [exact (Ha _ Hw) |]].
        split; [exact HwS |].
        rewrite embed_fst_snd, <- (Hpin w' Hw' (Hsub _ Hw'S)); exact Hw'S. }
      constructor;
        cbn [liftX Wide.inst_real Wide.inst_deps Wide.inst_prov Wide.inst_root
             C.inst_real C.inst_deps C.inst_root].
      - intros q Hq; apply mem_liftRealX; apply Hfst in Hq.
        destruct Hq as [Hq Hd]; split; [exact (Hsub _ Hq) | exact Hd].
      - apply Hfst; split; [exact HrS | exact Hroot].
      - intros q Hq h ws Hd; apply Hfst in Hq; destruct Hq as [HqS Hqd].
        apply mem_liftDepsX in Hd.
        destruct Hd as [(p & n & vs & ws0 & He & Hr & -> & -> & ->)
                       | (ws0 & He & -> & _ & Hnown)].
        + rewrite embedPkgW_embedPkg in HqS.
          destruct (Hsel p n vs ws0 Hr HqS He) as [w [Hw [Ha [HwS Ht]]]].
          destruct w as [u | m u v]; cbn [selTarget Allowed] in Ht, Ha.
          * left; exists (ReducedV.Orig u); split.
            -- apply mem_embedVSW; exists u; split; [exact Ha | reflexivity].
            -- apply Hfst; split; [exact Ht | reflexivity].
          * right; exists (ReducedN.Orig m), (ReducedV.Orig u).
            split; [apply Hfst; split; [exact Ht | reflexivity] |].
            exists (embedTop v); split; [apply memTop_embed; exact Ha |].
            apply mem_embedProvW; exists m, u, n, v.
            split; [| auto].
            apply mem_liftProvX; split; [exact Hr |].
            apply mem_liftProv; exists p, vs, ws0; split; assumption.
        + destruct h as [m | n vs].
          * destruct (Hdep _ HqS _ _ He) as [w [Hw HwS]].
            left; exists w; split; [apply mem_cvW; exact Hw |].
            apply Hfst; split; [exact HwS | reflexivity].
          * destruct (rec n) eqn:Hr.
            -- exfalso; destruct (HG n Hr) as [H1 _].
               destruct (H1 _ _ _ He) as [[p Eq] _].
               rewrite (Hnown p n vs Eq eq_refl) in Hr; discriminate Hr.
            -- destruct (Hdep _ HqS _ _ He) as [w [Hw HwS]].
               left; exists w; split; [apply mem_cvW; exact Hw |].
               apply Hfst; split; [exact HwS |].
               cbn [droppedX]; rewrite Hr; reflexivity.
      - intros n v v' H1 H2; apply Hfst in H1, H2.
        exact (Huniq _ _ _ (proj1 H1) (proj1 H2)).
    Qed.

    Lemma mem_selNames : forall D' n,
        NS.In n (selNames D') <->
        exists q vs ws,
          C.DependencyRel.In (q, (ReducedN.Selector n vs, ws)) D'.
    Proof.
      intros D' n; unfold selNames; rewrite SOdn.mem_filterMap; split.
      - intros [[q [[m | n' vs] ws]] [He Hf]]; cbn beta iota in Hf;
          [discriminate Hf |].
        injection Hf as ->; exists q, vs, ws; exact He.
      - intros (q & vs & ws & He); exists (q, (ReducedN.Selector n vs, ws)).
        split; [exact He | reflexivity].
    Qed.

    Lemma localb_iff : forall R' D' r' n,
        localb R' D' r' n = true <->
        (forall q vs ws,
         C.DependencyRel.In (q, (ReducedN.Selector n vs, ws)) D' ->
           EdgeOK R' D' (liftProv D') (q, (ReducedN.Selector n vs, ws))) /\
        (forall vs w, r' = (ReducedN.Selector n vs, w) ->
           hasSelectorb D' n vs = false).
    Proof.
      intros R' D' r' n; unfold localb.
      rewrite andb_true_iff, C.DependencyRel.for_all_spec'.
      split; intros [H1 H2]; split.
      - intros q vs ws He; specialize (H1 _ He); cbv beta iota in H1.
        rewrite NEqb.eqb_refl in H1; cbn [negb orb] in H1.
        apply edgeOKb_iff; exact H1.
      - intros vs w Er; rewrite Er in H2; cbv beta iota in H2.
        rewrite NEqb.eqb_refl in H2; cbn [andb] in H2.
        apply negb_true_iff in H2; exact H2.
      - intros [q [[m | n' vs] ws]] He; cbv beta iota; [reflexivity |].
        destruct (NEqb.eqb n' n) eqn:E; cbn [negb orb]; [| reflexivity].
        apply NEqb.eqb_true_iff in E; subst n'.
        apply edgeOKb_iff; exact (H1 _ _ _ He).
      - destruct r' as [[a | n' vs] w]; cbv beta iota; [reflexivity |].
        destruct (NEqb.eqb n' n) eqn:E; cbn [andb negb]; [| reflexivity].
        apply NEqb.eqb_true_iff in E; subst n'.
        rewrite (H2 vs w eq_refl); reflexivity.
    Qed.

    Lemma origOKb_iff : forall rec D' n,
        origOKb rec D' n = true <->
        (forall q ws, C.DependencyRel.In (q, (ReducedN.Orig n, ws)) D' ->
           droppedX rec D' q = false -> ~ Prov (liftProv D') n (origVS ws)).
    Proof.
      intros rec D' n; unfold origOKb; rewrite C.DependencyRel.for_all_spec'.
      split.
      - intros H q ws He Hd Hp; specialize (H _ He); cbv beta iota in H.
        rewrite NEqb.eqb_refl, Hd in H; cbn [negb orb] in H.
        apply provb_iff in Hp; rewrite Hp in H; discriminate H.
      - intros H [q [[m | n' vs] ws]] He; cbv beta iota; [| reflexivity].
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

    Theorem recN_reduce : forall I n vs, HasSelector (reduceDeps I) n vs ->
        recN (reduce I) n = true.
    Proof.
      intros I n vs Hown; pose proof (edgeOK_reduce I) as Hedge.
      unfold reduce, recN, recSet;
        cbn [C.inst_real C.inst_deps C.inst_root]; cbv zeta.
      set (X0 := NS.filter (localb (reduceReal I) (reduceDeps I)
                              (embedPkg (Vt.inst_root I)))
                   (selNames (reduceDeps I))).
      assert (Hloc : forall m, NS.In m (selNames (reduceDeps I)) ->
                NS.In m X0).
      { intros m Hm; unfold X0; apply NS.filter_spec'; split; [exact Hm |].
        apply localb_iff; split.
        - intros q vs' ws He; exact (Hedge _ He).
        - intros vs' w E; destruct (Vt.inst_root I); discriminate E. }
      assert (Hs : step (reduceDeps I) X0 = X0).
      { apply step_all; intros m Hm; apply origOKb_iff.
        intros q ws He Hd; apply (Hedge _ He).
        destruct q as [[a | n' vs'] w]; [reflexivity |].
        cbn [droppedX] in Hd; cbn [droppedb].
        destruct (hasSelectorb (reduceDeps I) n' vs') eqn:Eh; [| reflexivity].
        exfalso.
        assert (Hn' : NS.In n' X0).
        { apply Hloc, mem_selNames; apply hasSelectorb_iff in Eh.
          destruct Eh as [p' [ws' He']]; exists (embedPkg p'), vs', ws'.
          exact He'. }
        apply NS.mem_spec in Hn'; rewrite Hn' in Hd; discriminate Hd. }
      rewrite (fix_iter _ _ X0 Hs); apply NS.mem_spec, Hloc.
      apply mem_selNames; destruct Hown as [p [ws He]].
      exists (embedPkg p), vs, ws; exact He.
    Qed.

    Theorem liftX_reduce : forall rec I,
        (forall n vs, HasSelector (reduceDeps I) n vs -> rec n = true) ->
        liftX rec (reduce I) = embedW (Lifting.normalForm I).
    Proof.
      intros rec I Hrec; unfold liftX, reduce, embedW.
      cbn [C.inst_real C.inst_deps C.inst_root Lifting.normalForm
           Vt.inst_real Vt.inst_deps Vt.inst_prov Vt.inst_root].
      assert (Hdrop : forall p n vs w,
          Vt.Source.DependencyRel.In (p, (n, vs)) (Vt.inst_deps I) ->
          Prov (Vt.inst_prov I) n vs ->
          droppedX rec (reduceDeps I) (ReducedN.Selector n vs, w) = true).
      { intros p n vs w HD Hb; cbn [droppedX].
        pose proof (hasSelector_reduce I p n vs HD Hb) as Eh; rewrite Eh.
        rewrite (Hrec n vs (proj1 (hasSelectorb_iff _ _ _) Eh)).
        reflexivity. }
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
        + intros [(p & n & vs & ws0 & He & Hr & -> & -> & ->)
                 | (ws0 & He & -> & Hd & Hnown)].
          * apply own_reduce in He; destruct He as (HD & Hb & ->).
            exists (p, (n, vs)); split; [exact HD | reflexivity].
          * apply mem_reduceDeps in He.
            inversion He as [a b n vs HD Hb | a b n vs HD Hb
                            | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR];
              subst.
            -- exists ((a, b), (n, vs)); split; [exact HD |].
               cbn beta iota; rewrite cvW_embedVS; reflexivity.
            -- exfalso.
               assert (Hr : rec n = true).
               { apply (Hrec n vs); apply hasSelectorb_iff.
                 exact (hasSelector_reduce I (a, b) n vs HD Hb). }
               rewrite (Hnown (a, b) n vs eq_refl eq_refl) in Hr.
               discriminate Hr.
            -- exfalso.
               assert (Hb : Prov (Vt.inst_prov I) n vs)
                 by (exists (m, w), v; split; assumption).
               rewrite (Hdrop _ _ _ _ HD Hb) in Hd; discriminate Hd.
            -- exfalso; rewrite (Hdrop _ _ _ _ HD Hb) in Hd; discriminate Hd.
        + intros [[p [n vs]] [HD E]]; cbn beta iota in E.
          injection E; intros; subst.
          destruct (provb (Vt.inst_prov I) n vs) eqn:Hb.
          * apply provb_iff in Hb.
            left; exists p, n, vs,
              (selectorVersions (Vt.inst_real I) (Vt.inst_prov I) n vs).
            split; [apply own_reduce; auto |].
            split; [apply (Hrec n vs); apply hasSelectorb_iff;
                    exact (hasSelector_reduce I p n vs HD Hb) |].
            split; [reflexivity | split; reflexivity].
          * right; exists (embedVS vs); split.
            -- rewrite embedPkgW_embedPkg; apply orig_reduce; exists vs.
               split; [exact HD | split; [| reflexivity]].
               rewrite <- provb_iff, Hb; discriminate.
            -- split; [rewrite cvW_embedVS; reflexivity |].
               split; [rewrite embedPkgW_embedPkg; apply droppedX_embed |].
               intros p' n' vs' _ E'; discriminate E'.
      - assert (E : liftProvX rec (reduceDeps I) = liftProv (reduceDeps I)).
        { apply Vt.ProvidesRel.ext; intros [[m u] [n v]].
          rewrite mem_liftProvX; split; [intros [_ H]; exact H |].
          intro H; split; [| exact H].
          apply mem_liftProv in H; destruct H as (p & vs & ws & He & _).
          apply (Hrec n vs); exists p, ws; exact He. }
        rewrite E, liftProv_reduce; reflexivity.
      - rewrite embedPkgW_embedPkg; reflexivity.
    Qed.

    Definition lift (_ : CarryInput) (I' : C.Inst) : Wide.Inst :=
      liftX (recN I') I'.

    Theorem lift_correct : forall z I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift z I') I' /\ K.Complete (lift z I') I'.
    Proof.
      intros z I' _; unfold lift; split.
      - intros S Hr; exact (liftX_sound _ _ (recN_good _) S Hr).
      - intros S' HS'; apply (liftX_complete _ _ (recN_good _)); exact HS'.
    Qed.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift tt (reduce I) = embedW (Lifting.normalForm I).
    Proof.
      intros I _; unfold lift.
      apply liftX_reduce; intros n vs H; exact (recN_reduce I n vs H).
    Qed.

    Lemma goodX_orig_mono : forall (X Y : N.t -> bool) I' n,
        (forall m, X m = true -> Y m = true) ->
        (forall q ws,
           C.DependencyRel.In (q, (ReducedN.Orig n, ws)) (C.inst_deps I') ->
           droppedX X (C.inst_deps I') q = false ->
           ~ Prov (liftProv (C.inst_deps I')) n (origVS ws)) ->
        forall q ws,
          C.DependencyRel.In (q, (ReducedN.Orig n, ws)) (C.inst_deps I') ->
          droppedX Y (C.inst_deps I') q = false ->
          ~ Prov (liftProv (C.inst_deps I')) n (origVS ws).
    Proof.
      intros X Y I' n Hxy H q ws He Hd; apply (H q ws He).
      destruct q as [[a | m vs] w]; [reflexivity |]; cbn [droppedX] in *.
      destruct (X m) eqn:Ex; [| reflexivity].
      rewrite (Hxy m Ex) in Hd; exact Hd.
    Qed.

    Theorem recN_greatest : forall I' n,
        recN I' n = true <->
        exists X : N.t -> bool, X n = true /\ GoodX X I' /\
          forall m, X m = true ->
            exists q vs ws,
              C.DependencyRel.In (q, (ReducedN.Selector m vs, ws))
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

    Lemma mem_lift_real : forall z I' q,
        Wide.PackageSet.In q (Wide.inst_real (lift z I')) <->
        C.PackageSet.In q (C.inst_real I') /\
        ~ (exists n vs w, q = (ReducedN.Selector n vs, w) /\
             recN I' n = true /\
             HasSelector (C.inst_deps I') n vs).
    Proof.
      intros z I' q; unfold lift, liftX; cbn [Wide.inst_real].
      rewrite mem_liftRealX; apply and_iff_compat_l.
      rewrite <- not_true_iff_false, droppedX_iff; reflexivity.
    Qed.

    Lemma mem_lift_deps : forall z I' q h ws,
        Wide.Source.DependencyRel.In (q, (h, ws))
          (Wide.inst_deps (lift z I')) <->
        (exists p n vs ws0,
           C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws0))
             (C.inst_deps I') /\
           recN I' n = true /\ q = embedPkgW p /\
           h = ReducedN.Orig n /\ ws = embedVSW vs) \/
        (exists ws0,
           C.DependencyRel.In (q, (h, ws0)) (C.inst_deps I') /\
           ws = cvW ws0 /\
           ~ (exists n vs w, q = (ReducedN.Selector n vs, w) /\
                recN I' n = true /\
                HasSelector (C.inst_deps I') n vs) /\
           ~ (exists n vs, h = ReducedN.Selector n vs /\ recN I' n = true)).
    Proof.
      intros z I' q h ws; unfold lift, liftX; cbn [Wide.inst_deps].
      pose proof (recN_good I') as HG.
      rewrite mem_liftDepsX; apply or_iff_compat_l; split.
      - intros (ws0 & He & -> & Hd & Hown); exists ws0.
        split; [exact He | split; [reflexivity |]].
        split; [rewrite <- droppedX_iff, Hd; discriminate |].
        intros (n & vs & -> & Hr).
        destruct (HG n Hr) as [H1 _].
        destruct (H1 _ _ _ He) as [[p Eq] _].
        rewrite (Hown p n vs Eq eq_refl) in Hr; discriminate Hr.
      - intros (ws0 & He & -> & Hd & Hs); exists ws0.
        split; [exact He | split; [reflexivity |]].
        split; [apply not_true_iff_false; rewrite droppedX_iff; exact Hd |].
        intros p n vs _ Eh; destruct (recN I' n) eqn:Hr; [| reflexivity].
        exfalso; apply Hs; exists n, vs; split; [exact Eh | exact Hr].
    Qed.

    Lemma mem_lift_prov : forall z I' q h v,
        Wide.ProvidesRel.In (q, (h, v)) (Wide.inst_prov (lift z I')) <->
        exists p n vs ws m w v0,
          C.DependencyRel.In (embedPkg p, (ReducedN.Selector n vs, ws))
            (C.inst_deps I') /\
          C.VSet.In (ReducedV.Provider m w v0) ws /\
          recN I' n = true /\
          q = embedPkgW (m, w) /\ h = ReducedN.Orig n /\ v = embedTop v0.
    Proof.
      intros z I' q h v; unfold lift, liftX; cbn [Wide.inst_prov].
      rewrite mem_embedProvW; split.
      - intros (m & u & n & v0 & Hin & -> & -> & ->).
        apply mem_liftProvX in Hin; destruct Hin as [Hr Hin].
        apply mem_liftProv in Hin; destruct Hin as (p & vs & ws & He & Hw).
        exists p, n, vs, ws, m, u, v0; auto 8.
      - intros (p & n & vs & ws & m & u & v0 & He & Hw & Hr & -> & -> & ->).
        exists m, u, n, v0; split; [| auto].
        apply mem_liftProvX; split; [exact Hr |].
        apply mem_liftProv; exists p, vs, ws; auto.
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryVirtual.

Module NatCarry := CarryVirtual Nat_as_OT Nat_as_OT.

Module Examples.
  Import NatCarry Vt.Reduction Codec.

  Definition o (n v : nat) : C.Package.t := (ReducedN.Orig n, ReducedV.Orig v).
  Definition vs (l : list nat) := Vt.VSet.ofList l.
  Definition sel (n : nat) (l : list nat) (w : ReducedV.t) : C.Package.t :=
    (ReducedN.Selector n (vs l), w).
  Definition ov (u : nat) : ReducedV.t := ReducedV.Orig u.
  Definition pv (m w v : nat) : ReducedV.t :=
    ReducedV.Provider m w (Vt.VTVal v).

  Definition nameEq (n m : ReducedN.t) : bool :=
    match ReducedN.compare n m with Eq => true | _ => false end.
  Definition verEq (v w : ReducedV.t) : bool :=
    match ReducedV.compare v w with Eq => true | _ => false end.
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
  Definition cvs (l : list ReducedV.t) := C.VSet.ofList l.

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

  (* (h) The root needs 5 at 1, provided by (2,20), through the selector
     of that dependency, as the reduction makes it; and it needs a selector
     of 3 that allows no provider, which only (3,4) meets.  Name 5 is
     recognised and name 3 is carried. *)
  Definition hCore := mkCore
    [o 1 10; o 2 20; o 3 4; sel 5 [1] (pv 2 20 1); sel 3 [4] (ov 4)]
    [(o 1 10, (ReducedN.Selector 5 (vs [1]), cvs [pv 2 20 1]));
     (sel 5 [1] (pv 2 20 1), (ReducedN.Orig 2, cvs [ov 20]));
     (o 1 10, (ReducedN.Selector 3 (vs [4]), cvs [ov 4]));
     (sel 3 [4] (ov 4), (ReducedN.Orig 3, cvs [ov 4]))] (o 1 10).
  Definition hJ := Lift.lift tt hCore.
  Definition hExpected : Wide.Inst :=
    Wide.MkInst
      (Wide.PackageSet.ofList [o 1 10; o 2 20; o 3 4; sel 3 [4] (ov 4)])
      (Wide.Source.DependencyRel.ofList
         [(o 1 10, (ReducedN.Orig 5, Wide.VSet.ofList [ov 1]));
          (o 1 10, (ReducedN.Selector 3 (vs [4]), Wide.VSet.ofList [ov 4]));
          (sel 3 [4] (ov 4), (ReducedN.Orig 3, Wide.VSet.ofList [ov 4]))])
      (Wide.ProvidesRel.ofList [(o 2 20, (ReducedN.Orig 5, Wide.VTVal (ov 1)))])
      (o 1 10).
  Example h_lift : sameW hJ hExpected = true.
  Proof. reflexivity. Qed.

  (* (e) An instance not functional in name: the root needs 1 at {1} and
     at {2}, and (2,0) provides 1 at both.  Its two dependencies have two
     selectors, and the lift of its reduction is the embedded instance. *)
  Definition Ie := mkV [(0, 0); (2, 0)]
    [((0, 0), (1, vs [1])); ((0, 0), (1, vs [2]))]
    [((2, 0), (1, Vt.VTVal 1)); ((2, 0), (1, Vt.VTVal 2))] (0, 0).
  Definition eJ := Lift.lift tt (reduce Ie).
  Example e_lift : sameW eJ (embedW Ie) = true.
  Proof. reflexivity. Qed.
End Examples.
