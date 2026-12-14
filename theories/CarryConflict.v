From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Conflict.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Conflict's lift.  W is Conflict over the reduction's own
   versions, Orig v and ⊥, so every core package is a package of the wider
   instance.  The reduction's synthetic structure is the absent package
   (n, ⊥) of each name it mentions.  The lift recognises
   a name by not using ⊥ at it anywhere: encode then pads it when it is
   absent and decode drops its ⊥, as the reduction does.  A name at which
   the lift uses ⊥ is carried: its ⊥ is an ordinary version, and encode and
   decode map it to itself. *)
Module CarryConflict (N V : UsualOrderedType).
  Module Cf := Conflict N V.
  Module C := Cf.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus Cf.AsReduction.
    Import Cf.Reduction.
    Module Wide := Conflict N Cf.Reduction.ReducedV_OT.
    Module W := Wide.AsReduction.

    (* The lift takes only what the reduction erases, here nothing: the
       root it reads off the core. *)
    Definition CarryInput := unit.
    Definition carryInput (_ : Cf.Inst) : CarryInput := tt.

    Definition toCore (p : Wide.Package.t) : C.Package.t := (fst p, snd p).
    Definition fromCore (q : C.Package.t) : Wide.Package.t := (fst q, snd q).

    Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
    Proof. intros [n w]; reflexivity. Qed.

    Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
    Proof. intros [n w]; reflexivity. Qed.

    (* An instance of Conflict, read with every version original. *)
    Definition embedPkgW (p : Cf.Package.t) : Wide.Package.t :=
      (fst p, ReducedV.Orig (snd p)).

    Module SOp := SetOps Cf.Package Wide.Package Cf.PackageSet Wide.PackageSet.
    Module SOv := SetOps V ReducedV_OT Cf.VSet Wide.VSet.
    Module SOd := SetOps Cf.Source.DependencyElt Wide.Source.DependencyElt
      Cf.Source.DependencyRel Wide.Source.DependencyRel.
    Module SOg := SetOps Cf.ConflictElt Wide.ConflictElt Cf.ConflictRel
      Wide.ConflictRel.

    Definition embedW (I : Cf.Inst) : Wide.Inst :=
      Wide.MkInst (SOp.map embedPkgW (Cf.inst_real I))
        (SOd.map (fun '(p, (n, vs)) =>
                    (embedPkgW p, (n, SOv.map ReducedV.Orig vs)))
           (Cf.inst_deps I))
        (SOg.map (fun '(p, (n, vs)) =>
                    (embedPkgW p, (n, SOv.map ReducedV.Orig vs)))
           (Cf.inst_conf I))
        (embedPkgW (Cf.inst_root I)).

    (* A name the lift carries: one at which its instance uses ⊥, as a
       package, an edge's source, or a version an edge admits. *)
    Definition botAt (n : N.t) (p : Wide.Package.t) : bool :=
      match p with
      | (m, ReducedV.Bot) => if N.eq_dec m n then true else false
      | _ => false
      end.

    Definition botEdge (n : N.t) (p : Wide.Package.t) (m : N.t)
        (vs : Wide.VSet.t) : bool :=
      botAt n p ||
      (if N.eq_dec m n then true else false) && Wide.VSet.mem ReducedV.Bot vs.

    Definition carried (J : Wide.Inst) (n : N.t) : bool :=
      Wide.PackageSet.mem (n, ReducedV.Bot) (Wide.inst_real J) ||
      Wide.Source.DependencyRel.exists_ (fun '(p, (m, vs)) => botEdge n p m vs)
        (Wide.inst_deps J) ||
      Wide.ConflictRel.exists_ (fun '(p, (m, vs)) => botEdge n p m vs)
        (Wide.inst_conf J).

    Module SOe := SetOps Wide.Package C.Package Wide.PackageSet C.PackageSet.
    Module SOn := SetOps N C.Package Wide.Reduction.NSet C.PackageSet.

    (* The reduction's encode on recognised names: an absent name the
       instance mentions is padded with ⊥.  Chosen packages map to
       themselves. *)
    Definition encodeW (J : Wide.Inst) (S : Wide.PackageSet.t) :
        C.PackageSet.t :=
      C.PackageSet.union (SOe.map toCore S)
        (SOn.filterMap (fun n =>
            if carried J n || Wide.Source.hasNameb S n then None
            else Some (n, ReducedV.Bot))
          (Wide.Reduction.instNames J)).

    Module SOd' := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.

    (* The reduction's decode drops ⊥ at recognised names; every other core
       package maps to itself. *)
    Definition decodeW (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.PackageSet.t :=
      SOd'.filterMap (fun q =>
          match q with
          | (n, ReducedV.Bot) =>
              if carried J n then Some (fromCore q) else None
          | _ => Some (fromCore q)
          end) S'.

    Lemma toCore_embedPkgW : forall p, toCore (embedPkgW p) = embedPkg p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma fromCore_embedPkg : forall p, fromCore (embedPkg p) = embedPkgW p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma carried_embedW : forall I n, carried (embedW I) n = false.
    Proof.
      intros I n; unfold carried, embedW;
        cbn [Wide.inst_real Wide.inst_deps Wide.inst_conf].
      assert (Hvs : forall vs, Wide.VSet.mem ReducedV.Bot
                      (SOv.map ReducedV.Orig vs) = false).
      { intro vs; apply not_true_iff_false; rewrite Wide.VSet.mem_spec,
          SOv.mem_map; intros [v [_ E]]; discriminate E. }
      assert (Hp : forall p, botAt n (embedPkgW p) = false)
        by (intros [m v]; reflexivity).
      apply orb_false_iff; split; [apply orb_false_iff; split |].
      - apply not_true_iff_false; rewrite Wide.PackageSet.mem_spec, SOp.mem_map.
        intros [[m v] [_ E]]; discriminate E.
      - apply not_true_iff_false;
          rewrite Wide.Source.DependencyRel.exists_spec'.
        intros [e [He Hf]]; apply SOd.mem_map in He.
        destruct He as [[p [m vs]] [_ ->]]; cbv beta iota in Hf.
        unfold botEdge in Hf; rewrite Hp, Hvs, andb_false_r in Hf.
        discriminate Hf.
      - apply not_true_iff_false; rewrite Wide.ConflictRel.exists_spec'.
        intros [e [He Hf]]; apply SOg.mem_map in He.
        destruct He as [[p [m vs]] [_ ->]]; cbv beta iota in Hf.
        unfold botEdge in Hf; rewrite Hp, Hvs, andb_false_r in Hf.
        discriminate Hf.
    Qed.

    Lemma instNames_embedW : forall I n,
        Wide.Reduction.NSet.In n (Wide.Reduction.instNames (embedW I)) <->
        NSet.In n (instNames I).
    Proof.
      intros I n; rewrite Wide.Reduction.mem_instNames, mem_instNames.
      unfold embedW; cbn [Wide.inst_real Wide.inst_deps Wide.inst_conf].
      split; intros [[u Hu] | [[p [vs H]] | [p [vs H]]]].
      - apply SOp.mem_map in Hu; destruct Hu as [[m v] [Hp E]].
        injection E as -> _; left; exists v; exact Hp.
      - apply SOd.mem_map in H; destruct H as [[q [m us]] [Hq E]].
        injection E as _ -> _; right; left; exists q, us; exact Hq.
      - apply SOg.mem_map in H; destruct H as [[q [m us]] [Hq E]].
        injection E as _ -> _; right; right; exists q, us; exact Hq.
      - left; exists (ReducedV.Orig u); apply SOp.mem_map.
        exists (n, u); split; [exact Hu | reflexivity].
      - right; left; exists (embedPkgW p), (SOv.map ReducedV.Orig vs).
        apply SOd.mem_map; exists (p, (n, vs)); split; [exact H | reflexivity].
      - right; right; exists (embedPkgW p), (SOv.map ReducedV.Orig vs).
        apply SOg.mem_map; exists (p, (n, vs)); split; [exact H | reflexivity].
    Qed.

    Lemma instNames_normalForm : forall I n,
        NSet.In n (instNames (Lifting.normalForm I)) <->
        NSet.In n (instNames I).
    Proof.
      intros I n.
      pose proof (proj1 (Lifting.conflict_reduce_lift_reduce I)) as E.
      assert (H : forall J, NSet.In n (instNames J) <->
                    C.PackageSet.In (n, ReducedV.Bot) (reduceReal J)).
      { intro J; rewrite mem_reduceReal; split.
        - intro H; right; exists n; auto.
        - intros [[[n' v'] [_ Ep]] | [m [Hm Ep]]];
            unfold embedPkg in Ep; cbn [fst snd] in Ep;
            [discriminate Ep | injection Ep as ->; exact Hm]. }
      rewrite !H, E; reflexivity.
    Qed.

    Theorem encodeW_embedW : forall I (S : Cf.PackageSet.t),
        encodeW (embedW (Lifting.normalForm I)) (SOp.map embedPkgW S) =
        coreResolution I S.
    Proof.
      intros I S; apply C.PackageSet.ext; intro q.
      unfold encodeW; rewrite C.PackageSet.union_spec, SOe.mem_map,
        SOn.mem_filterMap, mem_coreResolution.
      assert (Habs : forall n, Wide.Source.hasNameb (SOp.map embedPkgW S) n =
                       false <-> forall u, ~ Cf.PackageSet.In (n, u) S).
      { intro n; rewrite Wide.Source.hasNameb_false; split.
        - intros H u Hu; apply (H (ReducedV.Orig u)), SOp.mem_map.
          exists (n, u); split; [exact Hu | reflexivity].
        - intros H w Hw; apply SOp.mem_map in Hw.
          destruct Hw as [[m u] [Hu E]]; injection E as -> _.
          exact (H u Hu). }
      split.
      - intros [[p [Hp ->]] | [n [Hn Hf]]].
        + apply SOp.mem_map in Hp; destruct Hp as [p' [Hp' ->]].
          left; exists p'; split; [exact Hp' | apply toCore_embedPkgW].
        + rewrite carried_embedW in Hf; cbn [orb] in Hf.
          destruct (Wide.Source.hasNameb (SOp.map embedPkgW S) n) eqn:Hh;
            [discriminate Hf |].
          injection Hf as <-; right; exists n.
          split; [| split; [apply Habs; exact Hh | reflexivity]].
          apply instNames_normalForm, instNames_embedW; exact Hn.
      - intros [[p [Hp ->]] | [n [Hn [Hnone ->]]]].
        + left; exists (embedPkgW p); split;
            [apply SOp.mem_map; exists p; auto
            | symmetry; apply toCore_embedPkgW].
        + right; exists n; split;
            [apply instNames_embedW, instNames_normalForm; exact Hn |].
          rewrite carried_embedW; cbn [orb].
          apply Habs in Hnone; rewrite Hnone; reflexivity.
    Qed.

    Theorem decodeW_embedW : forall I (U : C.PackageSet.t),
        decodeW (embedW I) U = SOp.map embedPkgW (conflictResolution U).
    Proof.
      intros I U; apply Wide.PackageSet.ext; intro p.
      unfold decodeW; rewrite SOd'.mem_filterMap, SOp.mem_map; split.
      - intros [[n [v | ]] [Hq Hf]].
        + injection Hf as <-; exists (n, v); split; [| reflexivity].
          apply mem_conflictResolution; exact Hq.
        + rewrite carried_embedW in Hf; discriminate Hf.
      - intros [p' [Hp ->]]; apply mem_conflictResolution in Hp.
        exists (embedPkg p'); split; [exact Hp |].
        destruct p' as [n v]; reflexivity.
    Qed.

    Lemma mem_embedSet : forall T n w,
        Wide.PackageSet.In (n, w) (SOp.map embedPkgW T) <->
        exists v, w = ReducedV.Orig v /\ Cf.PackageSet.In (n, v) T.
    Proof.
      intros T n w; rewrite SOp.mem_map; split.
      - intros [[m v] [Hp E]]; injection E as -> ->; exists v; auto.
      - intros [v [-> Hp]]; exists (n, v); auto.
    Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus Cf.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import Cf.Reduction Codec.

    Definition RoundTripHyp (_ : Cf.AsReduction.Inst) := True.
    Definition ResolutionsHyp (_ : Cf.AsReduction.Inst)
        (_ : Cf.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      Lifting.conflict_lift_resolutions I S.
    Definition lift_idempotent := Lifting.conflict_lift_idempotent.

    (* A name the lift recognises: its absent package is real, has no edge,
       and is not the root, as at every name the reduction pads.  Any other
       name is carried as it is. *)
    Definition recog (I' : C.Inst) (n : N.t) : bool :=
      C.PackageSet.mem (n, ReducedV.Bot) (C.inst_real I') &&
      negb (C.DependencyRel.exists_ (fun '(q, _) => botAt n q)
              (C.inst_deps I')) &&
      negb (botAt n (C.inst_root I')).

    Definition keepPkg (I' : C.Inst) (q : C.Package.t) :
        option Wide.Package.t :=
      match q with
      | (n, ReducedV.Bot) => if recog I' n then None else Some (fromCore q)
      | _ => Some (fromCore q)
      end.

    Definition liftReal (I' : C.Inst) : Wide.PackageSet.t :=
      SOd'.filterMap (keepPkg I') (C.inst_real I').

    Module SOvw := SetOps ReducedV_OT ReducedV_OT C.VSet Wide.VSet.
    Definition toWVS (ws : C.VSet.t) : Wide.VSet.t := SOvw.map (fun w => w) ws.

    (* An edge that admits ⊥ at a recognised name is the reduction's
       conflict edge: the name is absent, or at an admitted version. *)
    Definition isConfE (I' : C.Inst) (m : N.t) (ws : C.VSet.t) : bool :=
      recog I' m && C.VSet.mem ReducedV.Bot ws.

    Module SOcd := SetOps C.DependencyElt Wide.Source.DependencyElt
      C.DependencyRel Wide.Source.DependencyRel.
    Module SOcg := SetOps C.DependencyElt Wide.ConflictElt C.DependencyRel
      Wide.ConflictRel.

    Definition tryDepW (I' : C.Inst) (e : C.DependencyElt.t) :
        option Wide.Source.DependencyElt.t :=
      let '(q, (m, ws)) := e in
      if isConfE I' m ws then None else Some (fromCore q, (m, toWVS ws)).

    Definition tryConfW (I' : C.Inst) (e : C.DependencyElt.t) :
        option Wide.ConflictElt.t :=
      let '(q, (m, ws)) := e in
      if isConfE I' m ws
      then Some (fromCore q,
                 (m, Wide.VSet.diff (Wide.Source.versions (liftReal I') m)
                       (toWVS ws)))
      else None.

    (* The inert marker: an edge from an absent package that is not real.
       It tells encode not to pad a name whose ⊥ the core does not have;
       no resolution can contain its source. *)
    Definition marker (I' : C.Inst) (n : N.t) :
        option Wide.Source.DependencyElt.t :=
      if C.PackageSet.mem (n, ReducedV.Bot) (C.inst_real I') then None
      else Some ((n, ReducedV.Bot), (n, Wide.VSet.empty)).

    Module SOpm := SetOps C.Package Wide.Source.DependencyElt C.PackageSet
      Wide.Source.DependencyRel.
    Definition markers (I' : C.Inst) : Wide.Source.DependencyRel.t :=
      Wide.Source.DependencyRel.union
        (SOpm.filterMap (fun q => marker I' (fst q)) (C.inst_real I'))
        (SOcd.filterMap (fun '(_, (m, _)) => marker I' m) (C.inst_deps I')).

    Definition liftDeps (I' : C.Inst) : Wide.Source.DependencyRel.t :=
      Wide.Source.DependencyRel.union
        (SOcd.filterMap (tryDepW I') (C.inst_deps I')) (markers I').

    Definition liftConf (I' : C.Inst) : Wide.ConflictRel.t :=
      SOcg.filterMap (tryConfW I') (C.inst_deps I').

    Definition lift (_ : CarryInput) (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst (liftReal I') (liftDeps I') (liftConf I')
        (fromCore (C.inst_root I')).

    Lemma fromCore_id : forall q : C.Package.t, fromCore q = q.
    Proof. intros [n w]; reflexivity. Qed.

    Lemma botAt_true : forall n p, botAt n p = true <-> p = (n, ReducedV.Bot).
    Proof.
      intros n [m [v | ]]; unfold botAt; cbv beta iota;
        [split; intro H; discriminate H |].
      destruct (N.eq_dec m n) as [-> | E]; [split; reflexivity |].
      change (m <> n) in E; split; intro H; congruence.
    Qed.

    Lemma botEdge_true : forall n p m vs, botEdge n p m vs = true <->
        p = (n, ReducedV.Bot) \/ (m = n /\ Wide.VSet.In ReducedV.Bot vs).
    Proof.
      intros n p m vs; unfold botEdge.
      rewrite orb_true_iff, andb_true_iff, botAt_true, Wide.VSet.mem_spec.
      destruct (N.eq_dec m n) as [-> | E].
      - split; intros [H | [_ H]];
          solve [left; exact H | right; split; [reflexivity | exact H]].
      - change (m <> n) in E; split; intros [H | [H1 H2]];
          solve [left; exact H | discriminate H1 | contradiction].
    Qed.

    Lemma carried_true : forall J n, carried J n = true <->
        Wide.PackageSet.In (n, ReducedV.Bot) (Wide.inst_real J) \/
        (exists p m vs,
           Wide.Source.DependencyRel.In (p, (m, vs)) (Wide.inst_deps J) /\
           (p = (n, ReducedV.Bot) \/
            (m = n /\ Wide.VSet.In ReducedV.Bot vs))) \/
        (exists p m vs, Wide.ConflictRel.In (p, (m, vs)) (Wide.inst_conf J) /\
           (p = (n, ReducedV.Bot) \/ (m = n /\ Wide.VSet.In ReducedV.Bot vs))).
    Proof.
      intros J n; unfold carried.
      rewrite !orb_true_iff, Wide.PackageSet.mem_spec,
        Wide.Source.DependencyRel.exists_spec', Wide.ConflictRel.exists_spec'.
      split.
      - intros [[H | [[p [m vs]] [Hd Hb]]] | [[p [m vs]] [Hc Hb]]];
          [left; exact H | right; left | right; right];
          cbv beta iota in Hb; apply botEdge_true in Hb; exists p, m, vs; auto.
      - intros [H | [[p [m [vs [Hd Hb]]]] | [p [m [vs [Hc Hb]]]]]];
          [left; left; exact H | left; right | right];
          [exists (p, (m, vs)) | exists (p, (m, vs))];
          split; try assumption; cbv beta iota; apply botEdge_true; exact Hb.
    Qed.

    Lemma recog_spec : forall I' n, recog I' n = true <->
        C.PackageSet.In (n, ReducedV.Bot) (C.inst_real I') /\
        (forall h, ~ C.DependencyRel.In ((n, ReducedV.Bot), h)
                       (C.inst_deps I')) /\
        C.inst_root I' <> (n, ReducedV.Bot).
    Proof.
      intros I' n; unfold recog.
      rewrite !andb_true_iff, !negb_true_iff, C.PackageSet.mem_spec,
        <- !not_true_iff_false, C.DependencyRel.exists_spec', botAt_true.
      split.
      - intros [[HR Hd] Hr]; split; [exact HR | split; [| exact Hr]].
        intros h Hh; apply Hd; exists ((n, ReducedV.Bot), h); split;
          [exact Hh | apply botAt_true; reflexivity].
      - intros [HR [Hd Hr]]; split; [split; [exact HR |] | exact Hr].
        intros [[q h] [Hq Hb]]; cbv beta iota in Hb.
        apply botAt_true in Hb; subst q; exact (Hd h Hq).
    Qed.

    Lemma isConfE_true : forall I' m ws, isConfE I' m ws = true <->
        recog I' m = true /\ C.VSet.In ReducedV.Bot ws.
    Proof.
      intros; unfold isConfE; rewrite andb_true_iff, C.VSet.mem_spec;
        reflexivity.
    Qed.

    Lemma mem_liftReal : forall I' (p : Wide.Package.t),
        Wide.PackageSet.In p (liftReal I') <->
        C.PackageSet.In p (C.inst_real I') /\
        (forall n, p = (n, ReducedV.Bot) -> recog I' n = false).
    Proof.
      intros I' p; unfold liftReal; rewrite SOd'.mem_filterMap; split.
      - intros [[n [v | ]] [Hq Hf]]; unfold keepPkg, fromCore in Hf;
          cbn [fst snd] in Hf.
        + injection Hf as <-; split; [exact Hq | intros n' E; discriminate E].
        + destruct (recog I' n) eqn:Hr; [discriminate Hf |].
          injection Hf as <-; split; [exact Hq |].
          intros n' E; injection E as <-; exact Hr.
      - intros [Hq Hr]; exists p; split; [exact Hq |].
        destruct p as [n [v | ]]; unfold keepPkg; [reflexivity |].
        rewrite (Hr n eq_refl); reflexivity.
    Qed.

    Lemma mem_decodeW : forall J S' (p : Wide.Package.t),
        Wide.PackageSet.In p (decodeW J S') <->
        C.PackageSet.In p S' /\
        (forall n, p = (n, ReducedV.Bot) -> carried J n = true).
    Proof.
      intros J S' p; unfold decodeW; rewrite SOd'.mem_filterMap; split.
      - intros [[n [v | ]] [Hq Hf]]; unfold fromCore in Hf;
          cbn [fst snd] in Hf.
        + injection Hf as <-; split; [exact Hq | intros n' E; discriminate E].
        + destruct (carried J n) eqn:Hc; [| discriminate Hf].
          injection Hf as <-; split; [exact Hq |].
          intros n' E; injection E as <-; exact Hc.
      - intros [Hq Hc]; exists p; split; [exact Hq |].
        destruct p as [n [v | ]]; [reflexivity |].
        rewrite (Hc n eq_refl); reflexivity.
    Qed.

    Lemma mem_encodeW : forall J S (q : C.Package.t),
        C.PackageSet.In q (encodeW J S) <->
        Wide.PackageSet.In q S \/
        (exists n, q = (n, ReducedV.Bot) /\
           Wide.Reduction.NSet.In n (Wide.Reduction.instNames J) /\
           carried J n = false /\ (forall w, ~ Wide.PackageSet.In (n, w) S)).
    Proof.
      intros J S q; unfold encodeW.
      rewrite C.PackageSet.union_spec, SOe.mem_map, SOn.mem_filterMap.
      split.
      - intros [[[n w] [Hp ->]] | [n [Hn Hf]]]; [left; exact Hp | right].
        exists n.
        destruct (carried J n) eqn:Hc; [discriminate Hf |].
        destruct (Wide.Source.hasNameb S n) eqn:Hh; [discriminate Hf |].
        injection Hf as <-; split; [reflexivity |].
        split; [exact Hn | split; [reflexivity |]].
        exact (proj1 (Wide.Source.hasNameb_false S n) Hh).
      - intros [Hq | [n [-> [Hn [Hc Hnone]]]]].
        + left; exists q; split; [exact Hq | destruct q; reflexivity].
        + right; exists n; split; [exact Hn |].
          rewrite Hc, (proj2 (Wide.Source.hasNameb_false S n) Hnone).
          reflexivity.
    Qed.

    Lemma mem_toWVS : forall ws w, Wide.VSet.In w (toWVS ws) <-> C.VSet.In w ws.
    Proof.
      intros ws w; unfold toWVS; rewrite SOvw.mem_map; split;
        [intros [w' [H ->]]; exact H | intro H; exists w; auto].
    Qed.

    Lemma mem_tryDeps : forall I' p m ws',
        Wide.Source.DependencyRel.In (p, (m, ws'))
          (SOcd.filterMap (tryDepW I') (C.inst_deps I')) <->
        exists ws, C.DependencyRel.In (p, (m, ws)) (C.inst_deps I') /\
          isConfE I' m ws = false /\ ws' = toWVS ws.
    Proof.
      intros I' p m ws'; rewrite SOcd.mem_filterMap; split.
      - intros [[[n w] [m' ws]] [He Hf]]; unfold tryDepW, fromCore in Hf;
          cbn [fst snd] in Hf.
        destruct (isConfE I' m' ws) eqn:Hc; [discriminate Hf |].
        injection Hf as <- <- <-; exists ws; auto.
      - intros [ws [He [Hc ->]]]; exists (p, (m, ws)); split; [exact He |].
        destruct p as [n w]; unfold tryDepW; rewrite Hc; reflexivity.
    Qed.

    Lemma mem_tryConfs : forall I' p m ws',
        Wide.ConflictRel.In (p, (m, ws'))
          (SOcg.filterMap (tryConfW I') (C.inst_deps I')) <->
        exists ws, C.DependencyRel.In (p, (m, ws)) (C.inst_deps I') /\
          isConfE I' m ws = true /\
          ws' = Wide.VSet.diff (Wide.Source.versions (liftReal I') m)
                  (toWVS ws).
    Proof.
      intros I' p m ws'; rewrite SOcg.mem_filterMap; split.
      - intros [[[n w] [m' ws]] [He Hf]]; unfold tryConfW, fromCore in Hf;
          cbn [fst snd] in Hf.
        destruct (isConfE I' m' ws) eqn:Hc; [| discriminate Hf].
        injection Hf as <- <- <-; exists ws; auto.
      - intros [ws [He [Hc ->]]]; exists (p, (m, ws)); split; [exact He |].
        destruct p as [n w]; unfold tryConfW; rewrite Hc; reflexivity.
    Qed.

    Lemma mem_markers : forall I' e,
        Wide.Source.DependencyRel.In e (markers I') <->
        exists n, e = ((n, ReducedV.Bot), (n, Wide.VSet.empty)) /\
          ~ C.PackageSet.In (n, ReducedV.Bot) (C.inst_real I') /\
          ((exists w, C.PackageSet.In (n, w) (C.inst_real I')) \/
           (exists q ws, C.DependencyRel.In (q, (n, ws)) (C.inst_deps I'))).
    Proof.
      intros I' e; unfold markers; rewrite Wide.Source.DependencyRel.union_spec,
        SOpm.mem_filterMap, SOcd.mem_filterMap.
      assert (Hm : forall n, marker I' n = Some e <->
                e = ((n, ReducedV.Bot), (n, Wide.VSet.empty)) /\
                ~ C.PackageSet.In (n, ReducedV.Bot) (C.inst_real I')).
      { intro n; unfold marker.
        destruct (C.PackageSet.mem (n, ReducedV.Bot) (C.inst_real I')) eqn:E.
        - apply C.PackageSet.mem_spec in E; split;
            [intro H; discriminate H | intros [_ H]; contradiction].
        - split; [intro H; injection H as <-; split; [reflexivity |]
                 | intros [-> _]; reflexivity].
          intro H; apply C.PackageSet.mem_spec in H; congruence. }
      split.
      - intros [[[n w] [Hq Hf]] | [[q [m ws]] [He Hf]]]; cbv beta iota in Hf;
          cbn [fst] in Hf; apply Hm in Hf; destruct Hf as [-> Hn].
        + exists n; split; [reflexivity |].
          split; [exact Hn | left; exists w; exact Hq].
        + exists m; split; [reflexivity |].
          split; [exact Hn | right; exists q, ws; exact He].
      - intros [n [-> [Hn [[w Hq] | [q [ws He]]]]]]; [left | right].
        + exists (n, w); split; [exact Hq | apply Hm; auto].
        + exists (q, (n, ws)); split; [exact He | apply Hm; auto].
    Qed.

    Lemma mem_lift_deps : forall x I' p m ws',
        Wide.Source.DependencyRel.In (p, (m, ws'))
          (Wide.inst_deps (lift x I')) <->
        (exists ws, C.DependencyRel.In (p, (m, ws)) (C.inst_deps I') /\
           ~ (recog I' m = true /\ C.VSet.In ReducedV.Bot ws) /\
           ws' = toWVS ws) \/
        (p = (m, ReducedV.Bot) /\ ws' = Wide.VSet.empty /\
         ~ C.PackageSet.In (m, ReducedV.Bot) (C.inst_real I') /\
         ((exists w, C.PackageSet.In (m, w) (C.inst_real I')) \/
          (exists q ws, C.DependencyRel.In (q, (m, ws)) (C.inst_deps I')))).
    Proof.
      intros x I' p m ws'; cbn [lift Wide.inst_deps]; unfold liftDeps.
      rewrite Wide.Source.DependencyRel.union_spec, mem_tryDeps, mem_markers.
      split.
      - intros [[ws [He [Hc ->]]] | [n [E [Hn Hu]]]].
        + left; exists ws; split; [exact He |]; split; [| reflexivity].
          rewrite <- isConfE_true, Hc; discriminate.
        + injection E as -> <- ->; right.
          split; [reflexivity |]; split; [reflexivity |]; split; assumption.
      - intros [[ws [He [Hc ->]]] | [-> [-> [Hn Hu]]]].
        + left; exists ws; split; [exact He |]; split; [| reflexivity].
          destruct (isConfE I' m ws) eqn:E; [| reflexivity].
          apply isConfE_true in E; contradiction.
        + right; exists m; split; [reflexivity | split; assumption].
    Qed.

    Lemma mem_lift_conf : forall x I' p m ws',
        Wide.ConflictRel.In (p, (m, ws')) (Wide.inst_conf (lift x I')) <->
        exists ws, C.DependencyRel.In (p, (m, ws)) (C.inst_deps I') /\
          recog I' m = true /\ C.VSet.In ReducedV.Bot ws /\
          (forall w, Wide.VSet.In w ws' <->
             C.PackageSet.In (m, w) (C.inst_real I') /\ w <> ReducedV.Bot /\
             ~ C.VSet.In w ws).
    Proof.
      intros x I' p m ws'; cbn [lift Wide.inst_conf]; unfold liftConf.
      rewrite mem_tryConfs.
      assert (Hv : forall ws w, recog I' m = true ->
                (Wide.VSet.In w (Wide.VSet.diff
                   (Wide.Source.versions (liftReal I') m) (toWVS ws)) <->
                 C.PackageSet.In (m, w) (C.inst_real I') /\
                 w <> ReducedV.Bot /\ ~ C.VSet.In w ws)).
      { intros ws w Hr.
        rewrite Wide.VSet.diff_spec, Wide.Source.mem_versions, mem_liftReal,
          mem_toWVS.
        split.
        - intros [[Hw Hn] Hws]; split; [exact Hw | split; [| exact Hws]].
          intros ->; rewrite (Hn m eq_refl) in Hr; discriminate Hr.
        - intros [Hw [Hn Hws]]; split; [| exact Hws]; split; [exact Hw |].
          intros n E; injection E as -> ->; contradiction (Hn eq_refl). }
      split.
      - intros [ws [He [Hc ->]]]; apply isConfE_true in Hc.
        destruct Hc as [Hr Hb]; exists ws; split; [exact He |].
        split; [exact Hr | split; [exact Hb |]]; intro w; exact (Hv ws w Hr).
      - intros [ws [He [Hr [Hb Hset]]]]; exists ws; split; [exact He |].
        split; [apply isConfE_true; auto |].
        apply Wide.VSet.ext; intro w; rewrite Hset; symmetry.
        exact (Hv ws w Hr).
    Qed.

    Lemma mem_normalForm_conf : forall I p m vs,
        Cf.ConflictRel.In (p, (m, vs)) (Cf.inst_conf (Lifting.normalForm I))
        <->
        exists vs0, Cf.ConflictRel.In (p, (m, vs0)) (Cf.inst_conf I) /\
          (forall v, Cf.VSet.In v vs <->
             Cf.VSet.In v vs0 /\ Cf.PackageSet.In (m, v) (Cf.inst_real I)).
    Proof.
      intros I p m vs; cbn [Lifting.normalForm Cf.inst_conf Cf.inst_real].
      unfold Lifting.restrictReal; rewrite Lifting.SOcc.mem_map; split.
      - intros [[q [n vs0]] [H E]]; cbv beta iota in E.
        injection E as -> -> ->; exists vs0; split; [exact H |].
        intro v; rewrite Cf.VSet.inter_spec, Cf.Source.mem_versions.
        reflexivity.
      - intros [vs0 [H Hv]]; exists (p, (m, vs0)); split; [exact H |].
        cbv beta iota; f_equal; f_equal; apply Cf.VSet.ext; intro v.
        rewrite Hv, Cf.VSet.inter_spec, Cf.Source.mem_versions; reflexivity.
    Qed.

    Lemma carried_recog : forall x I' n, recog I' n = true ->
        carried (lift x I') n = false.
    Proof.
      intros x I' n Hr; pose proof Hr as Hr'.
      apply recog_spec in Hr'; destruct Hr' as [HR [Hno _]].
      apply not_true_iff_false; rewrite carried_true;
        cbn [lift Wide.inst_real Wide.inst_deps Wide.inst_conf].
      intros [H | [[p [m [vs [Hd Hb]]]] | [p [m [vs [Hc Hb]]]]]].
      - apply mem_liftReal in H; rewrite (proj2 H n eq_refl) in Hr.
        discriminate Hr.
      - unfold liftDeps in Hd; apply Wide.Source.DependencyRel.union_spec in Hd.
        destruct Hd as [Hd | Hd].
        + apply mem_tryDeps in Hd; destruct Hd as [ws [He [Hc ->]]].
          destruct Hb as [-> | [-> HB]]; [exact (Hno _ He) |].
          apply mem_toWVS in HB.
          assert (isConfE I' n ws = true) by (apply isConfE_true; auto).
          congruence.
        + apply mem_markers in Hd; destruct Hd as [k [E [Hk _]]].
          injection E as -> <- ->.
          destruct Hb as [E | [_ HB]];
            [injection E as ->; exact (Hk HR)
            | exact (Wide.Source.SOpv.empty_in _ HB)].
      - unfold liftConf in Hc; apply mem_tryConfs in Hc.
        destruct Hc as [ws [He [_ ->]]].
        destruct Hb as [-> | [-> HB]]; [exact (Hno _ He) |].
        apply Wide.VSet.diff_spec in HB; destruct HB as [HB _].
        apply Wide.Source.mem_versions, mem_liftReal in HB.
        rewrite (proj2 HB n eq_refl) in Hr; discriminate Hr.
    Qed.

    Lemma carried_notrecog : forall x I' n, recog I' n = false ->
        C.PackageSet.In (n, ReducedV.Bot) (C.inst_real I') \/
        Wide.Reduction.NSet.In n (Wide.Reduction.instNames (lift x I')) ->
        carried (lift x I') n = true.
    Proof.
      intros x I' n Hr Hn; apply carried_true;
        cbn [lift Wide.inst_real Wide.inst_deps Wide.inst_conf].
      destruct (C.PackageSet.mem (n, ReducedV.Bot) (C.inst_real I')) eqn:E.
      - apply C.PackageSet.mem_spec in E; left; apply mem_liftReal.
        split; [exact E | intros n' E'; injection E' as <-; exact Hr].
      - assert (HnR : ~ C.PackageSet.In (n, ReducedV.Bot) (C.inst_real I'))
          by (intro H; apply C.PackageSet.mem_spec in H; congruence).
        destruct Hn as [Hn | Hn]; [contradiction |].
        assert (Hu : (exists w, C.PackageSet.In (n, w) (C.inst_real I')) \/
                     (exists q ws,
                        C.DependencyRel.In (q, (n, ws)) (C.inst_deps I'))).
        { apply Wide.Reduction.mem_instNames in Hn;
            cbn [lift Wide.inst_real Wide.inst_deps Wide.inst_conf] in Hn.
          destruct Hn as [[w Hw] | [[p [vs Hd]] | [p [vs Hc]]]].
          - left; exists w; apply mem_liftReal in Hw; exact (proj1 Hw).
          - unfold liftDeps in Hd;
              apply Wide.Source.DependencyRel.union_spec in Hd.
            destruct Hd as [Hd | Hd].
            + apply mem_tryDeps in Hd; destruct Hd as [ws [He _]].
              right; exists p, ws; exact He.
            + apply mem_markers in Hd; destruct Hd as [k [Ek [_ Hk]]].
              injection Ek as _ <- _; exact Hk.
          - unfold liftConf in Hc; apply mem_tryConfs in Hc.
            destruct Hc as [ws [He _]]; right; exists p, ws; exact He. }
        right; left; exists (n, ReducedV.Bot), n, Wide.VSet.empty.
        split; [| left; reflexivity].
        unfold liftDeps; apply Wide.Source.DependencyRel.union_spec; right.
        apply mem_markers; exists n; auto.
    Qed.

    Theorem lift_sound : forall x I', K.Sound (lift x I') I'.
    Proof.
      intros x I' S [[Hsub Hroot Hdep Huniq] Hav].
      cbn [lift Wide.inst_real Wide.inst_deps Wide.inst_conf Wide.inst_root
           Wide.Source.inst_real Wide.Source.inst_deps Wide.Source.inst_root]
        in Hsub, Hroot, Hdep, Hav.
      assert (Hpad : forall n,
                Wide.Reduction.NSet.In n
                  (Wide.Reduction.instNames (lift x I')) ->
                carried (lift x I') n = false -> recog I' n = true).
      { intros n Hn Hc; destruct (recog I' n) eqn:Hr; [reflexivity |].
        rewrite (carried_notrecog x I' n Hr (or_intror Hn)) in Hc.
        discriminate Hc. }
      constructor.
      - intros q Hq; apply mem_encodeW in Hq.
        destruct Hq as [Hq | [n [-> [Hn [Hc _]]]]].
        + apply Hsub, mem_liftReal in Hq; exact (proj1 Hq).
        + exact (proj1 (proj1 (recog_spec I' n) (Hpad n Hn Hc))).
      - apply mem_encodeW; left; rewrite fromCore_id in Hroot; exact Hroot.
      - intros q Hq m ws He; apply mem_encodeW in Hq.
        destruct Hq as [Hq | [n [-> [Hn [Hc Hnone]]]]].
        + destruct (isConfE I' m ws) eqn:Hce.
          * pose proof Hce as Hce'; apply isConfE_true in Hce'.
            destruct Hce' as [Hrm HwB].
            assert (Hg : Wide.ConflictRel.In (q, (m,
                      Wide.VSet.diff (Wide.Source.versions (liftReal I') m)
                        (toWVS ws))) (liftConf I')).
            { unfold liftConf; apply mem_tryConfs; exists ws; auto. }
            destruct (Wide.Source.hasNameb S m) eqn:Hh.
            -- apply Wide.Source.hasNameb_true in Hh; destruct Hh as [w Hw].
               destruct (Wide.VSet.mem w (toWVS ws)) eqn:Hm.
               ++ apply Wide.VSet.mem_spec, mem_toWVS in Hm.
                  exists w; split; [exact Hm |].
                  apply mem_encodeW; left; exact Hw.
               ++ exfalso; apply (Hav q Hq m _ Hg); exists w; split;
                    [| exact Hw].
                  apply Wide.VSet.diff_spec; split;
                    [apply Wide.Source.mem_versions; exact (Hsub _ Hw) |].
                  intro H; apply Wide.VSet.mem_spec in H; congruence.
            -- exists ReducedV.Bot; split; [exact HwB |].
               apply mem_encodeW; right; exists m; split; [reflexivity |].
               split.
               ++ apply Wide.Reduction.mem_instNames; right; right.
                  exists q; eexists; exact Hg.
               ++ split; [apply carried_recog; exact Hrm |].
                  exact (proj1 (Wide.Source.hasNameb_false S m) Hh).
          * destruct (Hdep q Hq m (toWVS ws)) as [w [Hw HwS]].
            { unfold liftDeps; apply Wide.Source.DependencyRel.union_spec; left.
              apply mem_tryDeps; exists ws; auto. }
            exists w; split; [apply mem_toWVS; exact Hw |].
            apply mem_encodeW; left; exact HwS.
        + exfalso.
          destruct (proj1 (recog_spec I' n) (Hpad n Hn Hc)) as [_ [Hno _]].
          exact (Hno _ He).
      - intros n w w' Hw Hw'; apply mem_encodeW in Hw, Hw'.
        destruct Hw as [Hw | [m [E [_ [_ Hnone]]]]];
          destruct Hw' as [Hw' | [m' [E' [_ [_ Hnone']]]]].
        + exact (Huniq n w w' Hw Hw').
        + injection E' as -> ->; destruct (Hnone' w Hw).
        + injection E as -> ->; destruct (Hnone w' Hw').
        + injection E as -> ->; injection E' as -> ->; reflexivity.
    Qed.

    Theorem lift_complete : forall x I', K.Complete (lift x I') I'.
    Proof.
      intros x I' S' [Hsub' Hroot' Hdep' Huniq'].
      assert (Hcar : forall n,
                C.PackageSet.In (n, ReducedV.Bot) (C.inst_real I') ->
                carried (lift x I') n = true <-> recog I' n = false).
      { intros n HR; split.
        - intro Hc; destruct (recog I' n) eqn:Hr; [| reflexivity].
          rewrite (carried_recog x I' n Hr) in Hc; discriminate Hc.
        - intro Hr; exact (carried_notrecog x I' n Hr (or_introl HR)). }
      assert (HT : forall p,
                Wide.PackageSet.In p (decodeW (lift x I') S') <->
                C.PackageSet.In p S' /\
                (forall n, p = (n, ReducedV.Bot) -> recog I' n = false)).
      { intro p; rewrite mem_decodeW; split; intros [Hp H];
          split; try exact Hp; intros n E; subst p;
          apply (Hcar n (Hsub' _ Hp)); apply H; reflexivity. }
      constructor; [constructor |];
        cbn [lift Wide.inst_real Wide.inst_deps Wide.inst_conf Wide.inst_root
             Wide.Source.inst_real Wide.Source.inst_deps Wide.Source.inst_root].
      - intros p Hp; apply HT in Hp; destruct Hp as [Hp Hr].
        apply mem_liftReal; split; [exact (Hsub' _ Hp) | exact Hr].
      - rewrite fromCore_id; apply HT; split; [exact Hroot' |].
        intros n E; destruct (recog I' n) eqn:Hr; [| reflexivity].
        apply recog_spec in Hr; destruct Hr as [_ [_ Hne]].
        contradiction (Hne E).
      - intros p Hp m vs Hd; apply HT in Hp; destruct Hp as [Hp Hr].
        unfold liftDeps in Hd; apply Wide.Source.DependencyRel.union_spec in Hd.
        destruct Hd as [Hd | Hd].
        + apply mem_tryDeps in Hd; destruct Hd as [ws [He [Hc ->]]].
          destruct (Hdep' _ Hp _ _ He) as [w [Hw HwS]].
          exists w; split; [apply mem_toWVS; exact Hw |].
          apply HT; split; [exact HwS |].
          intros n E; injection E as <- ->.
          destruct (recog I' m) eqn:Hrm; [| reflexivity].
          assert (isConfE I' m ws = true) by (apply isConfE_true; auto).
          congruence.
        + apply mem_markers in Hd; destruct Hd as [n [E [Hn _]]].
          injection E as Ep _ _; subst p.
          exfalso; exact (Hn (Hsub' _ Hp)).
      - intros n w w' Hw Hw'; apply HT in Hw, Hw'.
        exact (Huniq' n w w' (proj1 Hw) (proj1 Hw')).
      - intros p Hp m vs Hc [w [Hw HwT]]; apply HT in Hp, HwT.
        destruct Hp as [Hp _]; destruct HwT as [HwS _].
        unfold liftConf in Hc; apply mem_tryConfs in Hc.
        destruct Hc as [ws [He [_ ->]]].
        apply Wide.VSet.diff_spec in Hw; destruct Hw as [_ Hw].
        destruct (Hdep' _ Hp _ _ He) as [w' [Hw' Hw'S]].
        assert (w' = w) as -> by exact (Huniq' m _ _ Hw'S HwS).
        apply Hw, mem_toWVS; exact Hw'.
    Qed.

    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c I' _; split; [apply lift_sound | apply lift_complete].
    Qed.

    (* Round-Trip.  On a reduction output every name it pads is
       recognised, and no other name has a ⊥. *)
    Lemma recog_reduce : forall I n,
        recog (reduce I) n = true <-> NSet.In n (instNames I).
    Proof.
      intros I n; rewrite recog_spec; unfold reduce;
        cbn [C.inst_real C.inst_deps C.inst_root].
      split.
      - intros [HR _]; apply mem_reduceReal in HR.
        destruct HR as [[[m v] [_ E]] | [m [Hm E]]];
          unfold embedPkg in E; cbn [fst snd] in E;
          [discriminate E | injection E as ->; exact Hm].
      - intro Hn; split; [apply mem_reduceReal; right; exists n; auto |].
        split.
        + intros h Hh; apply mem_reduceDeps in Hh.
          destruct Hh as [[[m v] [k [vs [_ E]]]] | [[m v] [k [vs [_ E]]]]];
            unfold embedPkg in E; cbn [fst snd] in E; discriminate E.
        + destruct (Cf.inst_root I); unfold embedPkg; cbn [fst snd];
            discriminate.
    Qed.

    Lemma liftReal_reduce : forall I,
        liftReal (reduce I) = SOp.map embedPkgW (Cf.inst_real I).
    Proof.
      intro I; apply Wide.PackageSet.ext; intro p.
      rewrite mem_liftReal, SOp.mem_map; unfold reduce;
        cbn [C.inst_real C.inst_deps C.inst_root].
      split.
      - intros [HR Hr]; apply mem_reduceReal in HR.
        destruct HR as [[p0 [Hp0 E]] | [n [Hn E]]].
        + exists p0; split; [exact Hp0 | rewrite E; destruct p0; reflexivity].
        + exfalso; specialize (Hr n E).
          assert (H : recog (reduce I) n = true) by (apply recog_reduce; auto).
          unfold reduce in H; congruence.
      - intros [p0 [Hp0 ->]]; split.
        + apply mem_reduceReal; left; exists p0; split; [exact Hp0 |].
          destruct p0; reflexivity.
        + intros n E; destruct p0; discriminate E.
    Qed.

    Lemma toWVS_embedVS : forall vs,
        toWVS (embedVS vs) = SOv.map ReducedV.Orig vs.
    Proof.
      intro vs; apply Wide.VSet.ext; intro w.
      rewrite mem_toWVS; unfold embedVS; rewrite SOvt.mem_map, SOv.mem_map.
      reflexivity.
    Qed.

    Lemma conf_set : forall I m vs,
        Wide.VSet.diff (Wide.Source.versions (liftReal (reduce I)) m)
          (toWVS (complementVS (Cf.inst_real I) m vs)) =
        SOv.map ReducedV.Orig
          (Cf.VSet.inter vs (Cf.Source.versions (Cf.inst_real I) m)).
    Proof.
      intros I m vs; apply Wide.VSet.ext; intro w.
      rewrite Wide.VSet.diff_spec, Wide.Source.mem_versions, liftReal_reduce,
        mem_embedSet, mem_toWVS, mem_complementVS, SOv.mem_map.
      split.
      - intros [[v [-> Hv]] Hn]; exists v; split; [| reflexivity].
        apply Cf.VSet.inter_spec;
          split; [| apply Cf.Source.mem_versions; exact Hv].
        destruct (Cf.VSet.mem v vs) eqn:E; [apply Cf.VSet.mem_spec; exact E |].
        exfalso; apply Hn; right; exists v; split; [exact Hv |].
        split; [| reflexivity].
        intro H; apply Cf.VSet.mem_spec in H; congruence.
      - intros [v [Hv ->]]; apply Cf.VSet.inter_spec in Hv.
        destruct Hv as [Hv Hv']; apply Cf.Source.mem_versions in Hv'.
        split; [exists v; auto |].
        intros [E | [u [_ [Hu E]]]]; [discriminate E |].
        injection E as ->; exact (Hu Hv).
    Qed.

    Lemma isConfE_reduce : forall I p m ws,
        C.DependencyRel.In (p, (m, ws)) (reduceDeps I) ->
        (isConfE (reduce I) m ws = true <->
         exists p0 vs, Cf.ConflictRel.In (p0, (m, vs)) (Cf.inst_conf I) /\
           p = embedPkg p0 /\ ws = complementVS (Cf.inst_real I) m vs).
    Proof.
      intros I p m ws He; pose proof He as He'.
      apply mem_reduceDeps in He'.
      destruct He' as [[p0 [m0 [vs [HD E]]]] | [p0 [m0 [vs [HG E]]]]];
        injection E as -> <- ->.
      - split.
        + intro H; apply isConfE_true in H; destruct H as [_ H].
          unfold embedVS in H; apply SOvt.mem_map in H.
          destruct H as [v [_ E]]; discriminate E.
        + intros [p1 [vs1 [_ [_ E]]]].
          exfalso; assert (H : C.VSet.In ReducedV.Bot (embedVS vs))
            by (rewrite E; apply mem_complementVS; left; reflexivity).
          unfold embedVS in H; apply SOvt.mem_map in H.
          destruct H as [v [_ E']]; discriminate E'.
      - split; [intros _; exists p0, vs; auto |]; intros _.
        apply isConfE_true; split;
          [| apply mem_complementVS; left; reflexivity].
        apply recog_reduce, mem_instNames; right; right; exists p0, vs.
        exact HG.
    Qed.

    Lemma no_markers_reduce : forall I e,
        ~ Wide.Source.DependencyRel.In e (markers (reduce I)).
    Proof.
      intros I e H; apply mem_markers in H.
      destruct H as [n [_ [Hn Hu]]]; apply Hn.
      unfold reduce in *; cbn [C.inst_real C.inst_deps] in *.
      apply mem_reduceReal; right; exists n; split; [| reflexivity].
      destruct Hu as [[w Hw] | [q [ws He]]].
      - apply mem_reduceReal in Hw.
        destruct Hw as [[[m v] [Hp E]] | [m [Hm E]]];
          unfold embedPkg in E; cbn [fst snd] in E; injection E as <- _.
        + apply mem_instNames; left; exists v; exact Hp.
        + exact Hm.
      - apply Locality.reachable_instNames; exists q, ws; exact He.
    Qed.

    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (Cf.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros I _.
      change (lift tt (reduce I) = embedW (Lifting.normalForm I)).
      unfold lift, embedW.
      cbn [Lifting.normalForm Cf.inst_real Cf.inst_deps Cf.inst_conf
           Cf.inst_root].
      f_equal.
      - apply liftReal_reduce.
      - apply Wide.Source.DependencyRel.ext; intros [p [m ws']].
        unfold liftDeps; rewrite Wide.Source.DependencyRel.union_spec,
          mem_tryDeps, SOd.mem_map.
        split.
        + intros [[ws [He [Hc ->]]] | Hm];
            [| destruct (no_markers_reduce I _ Hm)].
          pose proof He as He'; unfold reduce in He'.
          cbn [C.inst_deps] in He'; apply mem_reduceDeps in He'.
          destruct He' as [[p0 [m0 [vs [HD E]]]] | [p0 [m0 [vs [HG E]]]]];
            injection E as -> <- ->.
          * exists (p0, (m, vs)); split; [exact HD |].
            rewrite toWVS_embedVS; destruct p0; reflexivity.
          * exfalso; assert (H : isConfE (reduce I) m
                                   (complementVS (Cf.inst_real I) m vs) = true)
              by (apply (isConfE_reduce I (embedPkg p0)); [exact He |];
                  exists p0, vs; auto).
            congruence.
        + intros [[p0 [m0 vs]] [HD E]]; cbv beta iota in E.
          injection E as -> -> ->; left.
          exists (embedVS vs); split; [| split].
          * unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps; left.
            exists p0, m0, vs; split; [exact HD | destruct p0; reflexivity].
          * apply not_true_iff_false; intro H.
            apply isConfE_true in H; destruct H as [_ H].
            unfold embedVS in H; apply SOvt.mem_map in H.
            destruct H as [v [_ E]]; discriminate E.
          * symmetry; apply toWVS_embedVS.
      - apply Wide.ConflictRel.ext; intros [p [m ws']].
        unfold liftConf; rewrite mem_tryConfs, SOg.mem_map.
        split.
        + intros [ws [He [Hc ->]]].
          apply (isConfE_reduce I p m ws He) in Hc.
          destruct Hc as [p0 [vs [HG [-> ->]]]].
          exists (p0, (m, Cf.VSet.inter vs
                         (Cf.Source.versions (Cf.inst_real I) m))).
          split.
          * unfold Lifting.restrictReal; apply Lifting.SOcc.mem_map.
            exists (p0, (m, vs)); split; [exact HG | reflexivity].
          * cbv beta iota; rewrite conf_set; destruct p0; reflexivity.
        + intros [[p0 [m0 vs']] [HG E]]; cbv beta iota in E.
          injection E as -> -> ->.
          unfold Lifting.restrictReal in HG; apply Lifting.SOcc.mem_map in HG.
          destruct HG as [[p1 [m1 vs]] [HG E]]; cbv beta iota in E.
          injection E as -> -> ->.
          exists (complementVS (Cf.inst_real I) m1 vs).
          assert (He : C.DependencyRel.In
                    (embedPkg p1, (m1, complementVS (Cf.inst_real I) m1 vs))
                    (C.inst_deps (reduce I))).
          { unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps; right.
            exists p1, m1, vs; auto. }
          split; [destruct p1; exact He |].
          split.
          * apply (isConfE_reduce I _ _ _ He); exists p1, vs; auto.
          * rewrite conf_set; destruct p1; reflexivity.
    Qed.

    Corollary embedW_correct : forall I,
        K.Sound (embedW (Lifting.normalForm I)) (reduce I) /\
        K.Complete (embedW (Lifting.normalForm I)) (reduce I).
    Proof.
      intro I; pose proof (lift_round_trip I Logic.I) as E.
      change (lift tt (reduce I) = embedW (Lifting.normalForm I)) in E.
      rewrite <- E; split; [apply lift_sound | apply lift_complete].
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryConflict.

Module NatCarry := CarryConflict Nat_as_OT Nat_as_OT.

(* The lift on the reduction's output and on core instances it never
   produces.  The resolutions on both sides and the codec between them are
   checked in test/theories/CarryConflictExamples.v. *)
Module Examples.
  Import NatCarry Cf.Reduction Codec.

  Definition o (n v : nat) : C.Package.t := (n, ReducedV.Orig v).
  Definition b (n : nat) : C.Package.t := (n, ReducedV.Bot).
  Definition O := ReducedV.Orig.
  Definition B := ReducedV.Bot.

  Definition verEq (v w : ReducedV.t) : bool :=
    match ReducedV.compare v w with Eq => true | _ => false end.

  Definition sameW (I J : Wide.Inst) : bool :=
    Wide.PackageSet.equal (Wide.inst_real I) (Wide.inst_real J) &&
    Wide.Source.DependencyRel.equal (Wide.inst_deps I) (Wide.inst_deps J) &&
    Wide.ConflictRel.equal (Wide.inst_conf I) (Wide.inst_conf J) &&
    (let '(n, v) := Wide.inst_root I in let '(m, u) := Wide.inst_root J in
     Nat.eqb n m && verEq v u).

  Definition mkCf Rl Dl Gl r : Cf.Inst :=
    Cf.MkInst (Cf.PackageSet.ofList Rl) (Cf.Source.DependencyRel.ofList Dl)
      (Cf.ConflictRel.ofList Gl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl Gl r : Wide.Inst :=
    Wide.MkInst (Wide.PackageSet.ofList Rl)
      (Wide.Source.DependencyRel.ofList Dl) (Wide.ConflictRel.ofList Gl) r.

  Definition vs (l : list nat) := Cf.VSet.ofList l.
  Definition cvs (l : list ReducedV.t) := C.VSet.ofList l.
  Definition wvs (l : list ReducedV.t) := Wide.VSet.ofList l.

  (* A carried name's marker. *)
  Definition mk (n : nat) := (b n, (n, wvs [])).

  (* (a) The reduction of a small instance: (2,20) needs 1 at 10 or 11 and
     conflicts with (1,11); (1,10) conflicts with 3 at 30, which is not
     real.  Every name is recognised, and the lift is the normal form read
     in W. *)
  Definition cfI := mkCf [(1, 10); (1, 11); (2, 20)]
    [((2, 20), (1, vs [10; 11]))]
    [((2, 20), (1, vs [11])); ((1, 10), (3, vs [30]))] (2, 20).
  Definition cfA := reduce cfI.
  Definition cfA_lift := Lift.lift tt cfA.
  Example cfA_round :
    sameW cfA_lift (embedW (Lifting.normalForm cfI)) = true.
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  No name has its ⊥, so
     both are carried, each with its marker. *)
  Definition cfB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (2, cvs [O 20]))] (o 1 10).
  Example cfB_lift : sameW (Lift.lift tt cfB)
    (mkW [o 1 10; o 2 20] [(o 1 10, (2, wvs [O 20])); mk 1; mk 2] []
       (o 1 10)) = true.
  Proof. reflexivity. Qed.

  (* (c) ⊥ used as the reduction never does: (1,10) needs 2 at ⊥, and ⊥2
     is not real.  2 is carried, and so is the edge. *)
  Definition cfC := mkCore [o 1 10; o 2 20]
    [(o 1 10, (2, cvs [B]))] (o 1 10).
  Example cfC_lift : sameW (Lift.lift tt cfC)
    (mkW [o 1 10; o 2 20] [(o 1 10, (2, wvs [B])); mk 1; mk 2] []
       (o 1 10)) = true.
  Proof. reflexivity. Qed.

  (* (d) An absent package with an edge: (1,1) needs 2 at ⊥, and ⊥2 needs
     (3,1).  2 is carried with its edge; 3 is recognised; 1 has no ⊥ and
     is carried. *)
  Definition cfD := mkCore [o 1 1; b 2; o 3 1; b 3]
    [(o 1 1, (2, cvs [B])); (b 2, (3, cvs [O 1]))] (o 1 1).
  Example cfD_lift : sameW (Lift.lift tt cfD)
    (mkW [o 1 1; b 2; o 3 1]
       [(o 1 1, (2, wvs [B])); (b 2, (3, wvs [O 1])); mk 1] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
End Examples.
