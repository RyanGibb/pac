From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core Conflict.

(* The carrying variant, for Conflict.  The lift goes into Conflict over
   the reduction's own versions, Orig v and ⊥, so every core package is a
   package of the wider instance.  The reduction's synthetic structure is
   the absent package (n, ⊥) of each name it mentions.  The lift recognises
   a name by not using ⊥ at it anywhere: encode then pads it when it is
   absent and decode drops its ⊥, as the reduction does.  A name at which
   the lift uses ⊥ is carried: its ⊥ is an ordinary version, and encode and
   decode map it to itself. *)
Module CarryConflict (N V : UsualOrderedType).
  Module Cf := Conflict N V.
  Import Cf.Reduction.
  Module C := Cf.Reduction.Reduced.
  Module W := Conflict N Cf.Reduction.VersionOT.

  Definition toCore (p : W.Package.t) : C.Package.t := (fst p, snd p).
  Definition fromCore (q : C.Package.t) : W.Package.t := (fst q, snd q).

  Lemma toCore_fromCore : forall q, toCore (fromCore q) = q.
  Proof. intros [n w]; reflexivity. Qed.

  Lemma fromCore_toCore : forall p, fromCore (toCore p) = p.
  Proof. intros [n w]; reflexivity. Qed.

  (* An instance of Conflict, read with every version original. *)
  Definition embedPkgW (p : Cf.Package.t) : W.Package.t :=
    (fst p, Version.Orig (snd p)).

  Module SOp := SetOps Cf.Package W.Package Cf.PackageSet W.PackageSet.
  Module SOv := SetOps V VersionOT Cf.VSet W.VSet.
  Module SOd := SetOps Cf.Source.DependencyElt W.Source.DependencyElt
    Cf.Source.DependencyRel W.Source.DependencyRel.
  Module SOg := SetOps Cf.ConflictElt W.ConflictElt Cf.ConflictRel
    W.ConflictRel.

  Definition embedW (I : Cf.Inst) : W.Inst :=
    W.MkInst (SOp.map embedPkgW (Cf.inst_real I))
      (SOd.map (fun '(p, (n, vs)) =>
                  (embedPkgW p, (n, SOv.map Version.Orig vs)))
         (Cf.inst_deps I))
      (SOg.map (fun '(p, (n, vs)) =>
                  (embedPkgW p, (n, SOv.map Version.Orig vs)))
         (Cf.inst_conf I))
      (embedPkgW (Cf.inst_root I)).

  (* A name the lift carries: one at which its instance uses ⊥, as a
     package, an edge's source, or a version an edge admits. *)
  Definition botAt (n : N.t) (p : W.Package.t) : bool :=
    match p with
    | (m, Version.Bot) => if N.eq_dec m n then true else false
    | _ => false
    end.

  Definition botEdge (n : N.t) (p : W.Package.t) (m : N.t)
      (vs : W.VSet.t) : bool :=
    botAt n p ||
    (if N.eq_dec m n then true else false) && W.VSet.mem Version.Bot vs.

  Definition carried (J : W.Inst) (n : N.t) : bool :=
    W.PackageSet.mem (n, Version.Bot) (W.inst_real J) ||
    W.Source.DependencyRel.exists_ (fun '(p, (m, vs)) => botEdge n p m vs)
      (W.inst_deps J) ||
    W.ConflictRel.exists_ (fun '(p, (m, vs)) => botEdge n p m vs)
      (W.inst_conf J).

  Module SOe := SetOps W.Package C.Package W.PackageSet C.PackageSet.
  Module SOn := SetOps N C.Package W.Reduction.NSet C.PackageSet.

  (* The reduction's encode on recognised names: an absent name the
     instance mentions is padded with ⊥.  Chosen packages map to
     themselves. *)
  Definition encodeW (J : W.Inst) (S : W.PackageSet.t) : C.PackageSet.t :=
    C.PackageSet.union (SOe.map toCore S)
      (SOn.filterMap (fun n =>
          if carried J n || W.Source.hasNameb S n then None
          else Some (n, Version.Bot))
        (W.Reduction.instNames J)).

  Module SOd' := SetOps C.Package W.Package C.PackageSet W.PackageSet.

  (* The reduction's decode drops ⊥ at recognised names; every other core
     package maps to itself. *)
  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) : W.PackageSet.t :=
    SOd'.filterMap (fun q =>
        match q with
        | (n, Version.Bot) =>
            if carried J n then Some (fromCore q) else None
        | _ => Some (fromCore q)
        end) S'.

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S, W.IsResolution J S -> C.IsResolution I' (encodeW J S).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' -> W.IsResolution J (decodeW J S').

  (* The lift takes only what the reduction erases, here nothing: the
     root it reads off the core. *)
  Definition CarryInput := unit.
  Definition carryInput (_ : Cf.Inst) : CarryInput := tt.

  Definition Liftable (I' : C.Inst) : Prop :=
    exists J, Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : CarryInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, Cf.AsLift.RoundTripHyp I ->
        lift (carryInput I) (Cf.AsReduction.reduce I) =
        embedW (Cf.AsLift.normalForm I).

    Parameter StructuralHyp : CarryInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        Cf.AsReduction.SoundnessHyp I -> Cf.AsReduction.CompletenessHyp I ->
        Cf.AsLift.RoundTripHyp I ->
        StructuralHyp (carryInput I) (Cf.AsReduction.reduce I).

    Parameter lift_correct : forall c I', Liftable I' ->
        StructuralHyp c I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsCarryingLift.

  (* The codec on the reduction's output. *)

  Lemma toCore_embedPkgW : forall p, toCore (embedPkgW p) = embedPkg p.
  Proof. intros [n v]; reflexivity. Qed.

  Lemma fromCore_embedPkg : forall p, fromCore (embedPkg p) = embedPkgW p.
  Proof. intros [n v]; reflexivity. Qed.

  Lemma carried_embedW : forall I n, carried (embedW I) n = false.
  Proof.
    intros I n; unfold carried, embedW;
      cbn [W.inst_real W.inst_deps W.inst_conf].
    assert (Hvs : forall vs, W.VSet.mem Version.Bot
                    (SOv.map Version.Orig vs) = false).
    { intro vs; apply not_true_iff_false; rewrite W.VSet.mem_spec,
        SOv.mem_map; intros [v [_ E]]; discriminate E. }
    assert (Hp : forall p, botAt n (embedPkgW p) = false)
      by (intros [m v]; reflexivity).
    apply orb_false_iff; split; [apply orb_false_iff; split |].
    - apply not_true_iff_false; rewrite W.PackageSet.mem_spec, SOp.mem_map.
      intros [[m v] [_ E]]; discriminate E.
    - apply not_true_iff_false;
        rewrite W.Source.DependencyRel.exists_spec'.
      intros [e [He Hf]]; apply SOd.mem_map in He.
      destruct He as [[p [m vs]] [_ ->]]; cbv beta iota in Hf.
      unfold botEdge in Hf; rewrite Hp, Hvs, andb_false_r in Hf.
      discriminate Hf.
    - apply not_true_iff_false; rewrite W.ConflictRel.exists_spec'.
      intros [e [He Hf]]; apply SOg.mem_map in He.
      destruct He as [[p [m vs]] [_ ->]]; cbv beta iota in Hf.
      unfold botEdge in Hf; rewrite Hp, Hvs, andb_false_r in Hf.
      discriminate Hf.
  Qed.

  Lemma instNames_embedW : forall I n,
      W.Reduction.NSet.In n (W.Reduction.instNames (embedW I)) <->
      NSet.In n (instNames I).
  Proof.
    intros I n; rewrite W.Reduction.mem_instNames, mem_instNames.
    unfold embedW; cbn [W.inst_real W.inst_deps W.inst_conf].
    split; intros [[u Hu] | [[p [vs H]] | [p [vs H]]]].
    - apply SOp.mem_map in Hu; destruct Hu as [[m v] [Hp E]].
      injection E as -> _; left; exists v; exact Hp.
    - apply SOd.mem_map in H; destruct H as [[q [m us]] [Hq E]].
      injection E as _ -> _; right; left; exists q, us; exact Hq.
    - apply SOg.mem_map in H; destruct H as [[q [m us]] [Hq E]].
      injection E as _ -> _; right; right; exists q, us; exact Hq.
    - left; exists (Version.Orig u); apply SOp.mem_map.
      exists (n, u); split; [exact Hu | reflexivity].
    - right; left; exists (embedPkgW p), (SOv.map Version.Orig vs).
      apply SOd.mem_map; exists (p, (n, vs)); split; [exact H | reflexivity].
    - right; right; exists (embedPkgW p), (SOv.map Version.Orig vs).
      apply SOg.mem_map; exists (p, (n, vs)); split; [exact H | reflexivity].
  Qed.

  Lemma instNames_normalForm : forall I n,
      NSet.In n (instNames (Lifting.normalForm I)) <-> NSet.In n (instNames I).
  Proof.
    intros I n.
    pose proof (proj1 (Lifting.conflict_reduce_lift_reduce I)) as E.
    assert (H : forall J, NSet.In n (instNames J) <->
                  C.PackageSet.In (n, Version.Bot) (reduceReal J)).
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
    assert (Habs : forall n, W.Source.hasNameb (SOp.map embedPkgW S) n =
                     false <-> forall u, ~ Cf.PackageSet.In (n, u) S).
    { intro n; rewrite W.Source.hasNameb_false; split.
      - intros H u Hu; apply (H (Version.Orig u)), SOp.mem_map.
        exists (n, u); split; [exact Hu | reflexivity].
      - intros H w Hw; apply SOp.mem_map in Hw.
        destruct Hw as [[m u] [Hu E]]; injection E as -> _.
        exact (H u Hu). }
    split.
    - intros [[p [Hp ->]] | [n [Hn Hf]]].
      + apply SOp.mem_map in Hp; destruct Hp as [p' [Hp' ->]].
        left; exists p'; split; [exact Hp' | apply toCore_embedPkgW].
      + rewrite carried_embedW in Hf; cbn [orb] in Hf.
        destruct (W.Source.hasNameb (SOp.map embedPkgW S) n) eqn:Hh;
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
    intros I U; apply W.PackageSet.ext; intro p.
    unfold decodeW; rewrite SOd'.mem_filterMap, SOp.mem_map; split.
    - intros [[n [v | ]] [Hq Hf]].
      + injection Hf as <-; exists (n, v); split; [| reflexivity].
        apply mem_conflictResolution; exact Hq.
      + rewrite carried_embedW in Hf; discriminate Hf.
    - intros [p' [Hp ->]]; apply mem_conflictResolution in Hp.
      exists (embedPkg p'); split; [exact Hp |].
      destruct p' as [n v]; reflexivity.
  Qed.

  (* So the normal form, read in the wider names, is sound and complete
     for the reduction's output: Round-Trip and lift_correct agree there. *)
  Lemma embedPkgW_inj : forall p q, embedPkgW p = embedPkgW q -> p = q.
  Proof. intros [a b] [c d] E; injection E as -> ->; reflexivity. Qed.

  Lemma mem_embedSet : forall T n w,
      W.PackageSet.In (n, w) (SOp.map embedPkgW T) <->
      exists v, w = Version.Orig v /\ Cf.PackageSet.In (n, v) T.
  Proof.
    intros T n w; rewrite SOp.mem_map; split.
    - intros [[m v] [Hp E]]; injection E as -> ->; exists v; auto.
    - intros [v [-> Hp]]; exists (n, v); auto.
  Qed.

  Lemma mem_embedVS : forall vs w,
      W.VSet.In w (SOv.map Version.Orig vs) <->
      exists v, w = Version.Orig v /\ Cf.VSet.In v vs.
  Proof.
    intros vs w; rewrite SOv.mem_map; split;
      [intros [v [Hv ->]] | intros [v [-> Hv]]]; exists v; auto.
  Qed.

  Lemma mem_embedDeps : forall J q m ws,
      W.Source.DependencyRel.In (q, (m, ws)) (W.inst_deps (embedW J)) <->
      exists p vs,
        Cf.Source.DependencyRel.In (p, (m, vs)) (Cf.inst_deps J) /\
        q = embedPkgW p /\ ws = SOv.map Version.Orig vs.
  Proof.
    intros J q m ws; unfold embedW; cbn [W.inst_deps]; rewrite SOd.mem_map.
    split.
    - intros [[p [m' vs]] [Hp E]]; injection E as -> -> ->.
      exists p, vs; auto.
    - intros [p [vs [Hp [-> ->]]]]; exists (p, (m, vs)); auto.
  Qed.

  Lemma mem_embedConf : forall J q m ws,
      W.ConflictRel.In (q, (m, ws)) (W.inst_conf (embedW J)) <->
      exists p vs, Cf.ConflictRel.In (p, (m, vs)) (Cf.inst_conf J) /\
        q = embedPkgW p /\ ws = SOv.map Version.Orig vs.
  Proof.
    intros J q m ws; unfold embedW; cbn [W.inst_conf]; rewrite SOg.mem_map.
    split.
    - intros [[p [m' vs]] [Hp E]]; injection E as -> -> ->.
      exists p, vs; auto.
    - intros [p [vs [Hp [-> ->]]]]; exists (p, (m, vs)); auto.
  Qed.

  Lemma embedW_res : forall J T,
      Cf.IsResolution J T <->
      W.IsResolution (embedW J) (SOp.map embedPkgW T).
  Proof.
    intros J T; split.
    - intros [[Hsub Hroot Hdep Huniq] Hav];
        cbn [Cf.Source.inst_real Cf.Source.inst_deps Cf.Source.inst_root]
          in Hsub, Hroot, Hdep, Huniq.
      constructor; [constructor |];
        cbn [W.Source.inst_real W.Source.inst_deps W.Source.inst_root].
      + intros [n w] Hp; apply mem_embedSet in Hp.
        destruct Hp as [v [-> Hp]].
        unfold embedW; cbn [W.inst_real]; apply mem_embedSet.
        exists v; split; [reflexivity | exact (Hsub _ Hp)].
      + unfold embedW; cbn [W.inst_root]; apply SOp.mem_map.
        exists (Cf.inst_root J); auto.
      + intros [n w] Hp m ws Hd; apply mem_embedSet in Hp.
        destruct Hp as [v [-> Hp]].
        apply mem_embedDeps in Hd; destruct Hd as [p0 [vs [Hd [E ->]]]].
        change (embedPkgW (n, v) = embedPkgW p0) in E.
        apply embedPkgW_inj in E; subst p0.
        destruct (Hdep _ Hp _ _ Hd) as [u [Hu HuT]].
        exists (Version.Orig u); split;
          [apply mem_embedVS | apply mem_embedSet]; exists u; auto.
      + intros n w w' Hw Hw'; apply mem_embedSet in Hw, Hw'.
        destruct Hw as [v [-> Hv]]; destruct Hw' as [v' [-> Hv']].
        rewrite (Huniq n v v' Hv Hv'); reflexivity.
      + intros [n w] Hp m ws Hc [w' [Hw HwT]]; apply mem_embedSet in Hp.
        destruct Hp as [v [-> Hp]].
        apply mem_embedConf in Hc; destruct Hc as [p0 [vs [Hc [E ->]]]].
        change (embedPkgW (n, v) = embedPkgW p0) in E.
        apply embedPkgW_inj in E; subst p0.
        apply mem_embedVS in Hw; destruct Hw as [u [-> Hu]].
        apply mem_embedSet in HwT; destruct HwT as [u' [E HuT]].
        injection E as <-.
        exact (Hav _ Hp _ _ Hc (ex_intro _ u (conj Hu HuT))).
    - intros [[Hsub Hroot Hdep Huniq] Hav];
        cbn [W.Source.inst_real W.Source.inst_deps W.Source.inst_root]
          in Hsub, Hroot, Hdep, Huniq.
      assert (Hin : forall p, Cf.PackageSet.In p T ->
                W.PackageSet.In (embedPkgW p) (SOp.map embedPkgW T))
        by (intros p Hp; apply SOp.mem_map; exists p; auto).
      constructor; [constructor |];
        cbn [Cf.Source.inst_real Cf.Source.inst_deps Cf.Source.inst_root].
      + intros p Hp; pose proof (Hsub _ (Hin p Hp)) as H.
        unfold embedW in H; cbn [W.inst_real] in H; apply SOp.mem_map in H.
        destruct H as [p0 [H E]]; apply embedPkgW_inj in E; subst p0.
        exact H.
      + unfold embedW in Hroot; cbn [W.inst_root] in Hroot.
        apply SOp.mem_map in Hroot; destruct Hroot as [p [Hp E]].
        apply embedPkgW_inj in E; rewrite E; exact Hp.
      + intros p Hp m vs Hd.
        destruct (Hdep _ (Hin p Hp) m (SOv.map Version.Orig vs))
          as [w [Hw HwT]].
        * apply mem_embedDeps; exists p, vs; auto.
        * apply mem_embedVS in Hw; destruct Hw as [u [-> Hu]].
          apply mem_embedSet in HwT; destruct HwT as [u' [E HuT]].
          injection E as <-; exists u; auto.
      + intros n v v' Hv Hv'.
        assert (E : Version.Orig v = Version.Orig v').
        { apply (Huniq n); apply mem_embedSet;
            [exists v | exists v']; auto. }
        injection E as E; exact E.
      + intros p Hp m vs Hc [u [Hu HuT]].
        apply (Hav (embedPkgW p) (Hin p Hp) m (SOv.map Version.Orig vs)).
        * apply mem_embedConf; exists p, vs; auto.
        * exists (Version.Orig u); split;
            [apply mem_embedVS | apply mem_embedSet]; exists u; auto.
  Qed.

  Module SOw := SetOps W.Package Cf.Package W.PackageSet Cf.PackageSet.

  Lemma embedW_res_inv : forall J S, W.IsResolution (embedW J) S ->
      exists T, S = SOp.map embedPkgW T.
  Proof.
    intros J S [[Hsub _ _ _] _]; cbn [W.Source.inst_real] in Hsub.
    exists (SOw.filterMap (fun p => match p with
                                 | (n, Version.Orig v) => Some (n, v)
                                 | _ => None
                                 end) S).
    apply W.PackageSet.ext; intros [n w]; rewrite SOp.mem_map; split.
    - intro Hp; pose proof (Hsub _ Hp) as H.
      unfold embedW in H; cbn [W.inst_real] in H; apply mem_embedSet in H.
      destruct H as [v [-> _]]; exists (n, v); split; [| reflexivity].
      apply SOw.mem_filterMap; exists (n, Version.Orig v); auto.
    - intros [p [Hp E]]; apply SOw.mem_filterMap in Hp.
      destruct Hp as [[m [u | ]] [Hp Hf]]; [| discriminate Hf].
      injection Hf as <-; rewrite E; exact Hp.
  Qed.

  Theorem embedW_correct : forall I,
      Sound (embedW (Lifting.normalForm I)) (reduce I) /\
      Complete (embedW (Lifting.normalForm I)) (reduce I).
  Proof.
    intro I; split.
    - intros S HS; destruct (embedW_res_inv _ _ HS) as [T ->].
      apply embedW_res in HS; rewrite encodeW_embedW.
      apply conflict_completeness, Lifting.conflict_lift_resolutions.
      exact HS.
    - intros S' HS'; rewrite decodeW_embedW; apply embedW_res.
      apply Lifting.conflict_lift_resolutions, conflict_soundness.
      exact HS'.
  Qed.
End CarryConflict.

Module NatCarry := CarryConflict Nat_as_OT Nat_as_OT.
