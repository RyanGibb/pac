From Stdlib Require Import Orders OrdersEx List Bool PeanoNat.
From PackageCalculus Require Import Prelude Core Conflict CarryConflict.
Import ListNotations.

Module StructuralCarryConflict (N V : UsualOrderedType).
  Module S := CarryConflict N V.
  Import S.
  Import Cf.Reduction.

  (* A name the lift recognises: its absent package is real, has no edge,
     and is not the root, as at every name the reduction pads.  Any other
     name is carried as it is. *)
  Definition recog (I' : C.Inst) (n : N.t) : bool :=
    C.PackageSet.mem (n, Version.Bot) (C.inst_real I') &&
    negb (C.DependencyRel.exists_ (fun '(q, _) => botAt n q)
            (C.inst_deps I')) &&
    negb (botAt n (C.inst_root I')).

  Definition keepPkg (I' : C.Inst) (q : C.Package.t) : option W.Package.t :=
    match q with
    | (n, Version.Bot) => if recog I' n then None else Some (fromCore q)
    | _ => Some (fromCore q)
    end.

  Definition liftReal (I' : C.Inst) : W.PackageSet.t :=
    SOd'.filterMap (keepPkg I') (C.inst_real I').

  Module SOvw := SetOps VersionOT VersionOT C.VSet W.VSet.
  Definition toWVS (ws : C.VSet.t) : W.VSet.t := SOvw.map (fun w => w) ws.

  (* An edge that admits ⊥ at a recognised name is the reduction's
     conflict edge: the name is absent, or at an admitted version. *)
  Definition isConfE (I' : C.Inst) (m : N.t) (ws : C.VSet.t) : bool :=
    recog I' m && C.VSet.mem Version.Bot ws.

  Module SOcd := SetOps C.DependencyElt W.Source.DependencyElt
    C.DependencyRel W.Source.DependencyRel.
  Module SOcg := SetOps C.DependencyElt W.ConflictElt C.DependencyRel
    W.ConflictRel.

  Definition tryDepW (I' : C.Inst) (e : C.DependencyElt.t) :
      option W.Source.DependencyElt.t :=
    let '(q, (m, ws)) := e in
    if isConfE I' m ws then None else Some (fromCore q, (m, toWVS ws)).

  Definition tryConfW (I' : C.Inst) (e : C.DependencyElt.t) :
      option W.ConflictElt.t :=
    let '(q, (m, ws)) := e in
    if isConfE I' m ws
    then Some (fromCore q,
               (m, W.VSet.diff (W.Source.versions (liftReal I') m)
                     (toWVS ws)))
    else None.

  (* The inert marker: an edge from an absent package that is not real.
     It tells encode not to pad a name whose ⊥ the core does not have;
     no resolution can contain its source. *)
  Definition marker (I' : C.Inst) (n : N.t) :
      option W.Source.DependencyElt.t :=
    if C.PackageSet.mem (n, Version.Bot) (C.inst_real I') then None
    else Some ((n, Version.Bot), (n, W.VSet.empty)).

  Module SOpm := SetOps C.Package W.Source.DependencyElt C.PackageSet
    W.Source.DependencyRel.
  Definition markers (I' : C.Inst) : W.Source.DependencyRel.t :=
    W.Source.DependencyRel.union
      (SOpm.filterMap (fun q => marker I' (fst q)) (C.inst_real I'))
      (SOcd.filterMap (fun '(_, (m, _)) => marker I' m) (C.inst_deps I')).

  Definition liftDeps (I' : C.Inst) : W.Source.DependencyRel.t :=
    W.Source.DependencyRel.union
      (SOcd.filterMap (tryDepW I') (C.inst_deps I')) (markers I').

  Definition liftConf (I' : C.Inst) : W.ConflictRel.t :=
    SOcg.filterMap (tryConfW I') (C.inst_deps I').

  Definition lift (_ : Cf.Package.t) (I' : C.Inst) : W.Inst :=
    W.MkInst (liftReal I') (liftDeps I') (liftConf I')
      (fromCore (C.inst_root I')).

  Lemma fromCore_id : forall q : C.Package.t, fromCore q = q.
  Proof. intros [n w]; reflexivity. Qed.

  Lemma botAt_true : forall n p, botAt n p = true <-> p = (n, Version.Bot).
  Proof.
    intros n [m [v | ]]; unfold botAt; cbv beta iota;
      [split; intro H; discriminate H |].
    destruct (N.eq_dec m n) as [-> | E]; [split; reflexivity |].
    change (m <> n) in E; split; intro H; congruence.
  Qed.

  Lemma botEdge_true : forall n p m vs, botEdge n p m vs = true <->
      p = (n, Version.Bot) \/ (m = n /\ W.VSet.In Version.Bot vs).
  Proof.
    intros n p m vs; unfold botEdge.
    rewrite orb_true_iff, andb_true_iff, botAt_true, W.VSet.mem_spec.
    destruct (N.eq_dec m n) as [-> | E].
    - split; intros [H | [_ H]];
        solve [left; exact H | right; split; [reflexivity | exact H]].
    - change (m <> n) in E; split; intros [H | [H1 H2]];
        solve [left; exact H | discriminate H1 | contradiction].
  Qed.

  Lemma carried_true : forall J n, carried J n = true <->
      W.PackageSet.In (n, Version.Bot) (W.inst_real J) \/
      (exists p m vs,
         W.Source.DependencyRel.In (p, (m, vs)) (W.inst_deps J) /\
         (p = (n, Version.Bot) \/ (m = n /\ W.VSet.In Version.Bot vs))) \/
      (exists p m vs, W.ConflictRel.In (p, (m, vs)) (W.inst_conf J) /\
         (p = (n, Version.Bot) \/ (m = n /\ W.VSet.In Version.Bot vs))).
  Proof.
    intros J n; unfold carried.
    rewrite !orb_true_iff, W.PackageSet.mem_spec,
      W.Source.DependencyRel.exists_spec', W.ConflictRel.exists_spec'.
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
      C.PackageSet.In (n, Version.Bot) (C.inst_real I') /\
      (forall h, ~ C.DependencyRel.In ((n, Version.Bot), h)
                     (C.inst_deps I')) /\
      C.inst_root I' <> (n, Version.Bot).
  Proof.
    intros I' n; unfold recog.
    rewrite !andb_true_iff, !negb_true_iff, C.PackageSet.mem_spec,
      <- !not_true_iff_false, C.DependencyRel.exists_spec', botAt_true.
    split.
    - intros [[HR Hd] Hr]; split; [exact HR | split; [| exact Hr]].
      intros h Hh; apply Hd; exists ((n, Version.Bot), h); split;
        [exact Hh | apply botAt_true; reflexivity].
    - intros [HR [Hd Hr]]; split; [split; [exact HR |] | exact Hr].
      intros [[q h] [Hq Hb]]; cbv beta iota in Hb.
      apply botAt_true in Hb; subst q; exact (Hd h Hq).
  Qed.

  Lemma isConfE_true : forall I' m ws, isConfE I' m ws = true <->
      recog I' m = true /\ C.VSet.In Version.Bot ws.
  Proof.
    intros; unfold isConfE; rewrite andb_true_iff, C.VSet.mem_spec;
      reflexivity.
  Qed.

  Lemma mem_liftReal : forall I' (p : W.Package.t),
      W.PackageSet.In p (liftReal I') <->
      C.PackageSet.In p (C.inst_real I') /\
      (forall n, p = (n, Version.Bot) -> recog I' n = false).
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

  Lemma mem_decodeW : forall J S' (p : W.Package.t),
      W.PackageSet.In p (decodeW J S') <->
      C.PackageSet.In p S' /\
      (forall n, p = (n, Version.Bot) -> carried J n = true).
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
      W.PackageSet.In q S \/
      (exists n, q = (n, Version.Bot) /\
         W.Reduction.NSet.In n (W.Reduction.instNames J) /\
         carried J n = false /\ (forall w, ~ W.PackageSet.In (n, w) S)).
  Proof.
    intros J S q; unfold encodeW.
    rewrite C.PackageSet.union_spec, SOe.mem_map, SOn.mem_filterMap.
    split.
    - intros [[[n w] [Hp ->]] | [n [Hn Hf]]]; [left; exact Hp | right].
      exists n.
      destruct (carried J n) eqn:Hc; [discriminate Hf |].
      destruct (W.Source.hasNameb S n) eqn:Hh; [discriminate Hf |].
      injection Hf as <-; split; [reflexivity |].
      split; [exact Hn | split; [reflexivity |]].
      exact (proj1 (W.Source.hasNameb_false S n) Hh).
    - intros [Hq | [n [-> [Hn [Hc Hnone]]]]].
      + left; exists q; split; [exact Hq | destruct q; reflexivity].
      + right; exists n; split; [exact Hn |].
        rewrite Hc, (proj2 (W.Source.hasNameb_false S n) Hnone).
        reflexivity.
  Qed.

  Lemma mem_toWVS : forall ws w, W.VSet.In w (toWVS ws) <-> C.VSet.In w ws.
  Proof.
    intros ws w; unfold toWVS; rewrite SOvw.mem_map; split;
      [intros [w' [H ->]]; exact H | intro H; exists w; auto].
  Qed.

  Lemma mem_tryDeps : forall I' p m ws',
      W.Source.DependencyRel.In (p, (m, ws'))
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
      W.ConflictRel.In (p, (m, ws'))
        (SOcg.filterMap (tryConfW I') (C.inst_deps I')) <->
      exists ws, C.DependencyRel.In (p, (m, ws)) (C.inst_deps I') /\
        isConfE I' m ws = true /\
        ws' = W.VSet.diff (W.Source.versions (liftReal I') m) (toWVS ws).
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
      W.Source.DependencyRel.In e (markers I') <->
      exists n, e = ((n, Version.Bot), (n, W.VSet.empty)) /\
        ~ C.PackageSet.In (n, Version.Bot) (C.inst_real I') /\
        ((exists w, C.PackageSet.In (n, w) (C.inst_real I')) \/
         (exists q ws, C.DependencyRel.In (q, (n, ws)) (C.inst_deps I'))).
  Proof.
    intros I' e; unfold markers; rewrite W.Source.DependencyRel.union_spec,
      SOpm.mem_filterMap, SOcd.mem_filterMap.
    assert (Hm : forall n, marker I' n = Some e <->
              e = ((n, Version.Bot), (n, W.VSet.empty)) /\
              ~ C.PackageSet.In (n, Version.Bot) (C.inst_real I')).
    { intro n; unfold marker.
      destruct (C.PackageSet.mem (n, Version.Bot) (C.inst_real I')) eqn:E.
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

  Lemma carried_recog : forall x I' n, recog I' n = true ->
      carried (lift x I') n = false.
  Proof.
    intros x I' n Hr; pose proof Hr as Hr'.
    apply recog_spec in Hr'; destruct Hr' as [HR [Hno _]].
    apply not_true_iff_false; rewrite carried_true;
      cbn [lift W.inst_real W.inst_deps W.inst_conf].
    intros [H | [[p [m [vs [Hd Hb]]]] | [p [m [vs [Hc Hb]]]]]].
    - apply mem_liftReal in H; rewrite (proj2 H n eq_refl) in Hr.
      discriminate Hr.
    - unfold liftDeps in Hd; apply W.Source.DependencyRel.union_spec in Hd.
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
          | exact (W.Source.SOpv.empty_in _ HB)].
    - unfold liftConf in Hc; apply mem_tryConfs in Hc.
      destruct Hc as [ws [He [_ ->]]].
      destruct Hb as [-> | [-> HB]]; [exact (Hno _ He) |].
      apply W.VSet.diff_spec in HB; destruct HB as [HB _].
      apply W.Source.mem_versions, mem_liftReal in HB.
      rewrite (proj2 HB n eq_refl) in Hr; discriminate Hr.
  Qed.

  Lemma carried_notrecog : forall x I' n, recog I' n = false ->
      C.PackageSet.In (n, Version.Bot) (C.inst_real I') \/
      W.Reduction.NSet.In n (W.Reduction.instNames (lift x I')) ->
      carried (lift x I') n = true.
  Proof.
    intros x I' n Hr Hn; apply carried_true;
      cbn [lift W.inst_real W.inst_deps W.inst_conf].
    destruct (C.PackageSet.mem (n, Version.Bot) (C.inst_real I')) eqn:E.
    - apply C.PackageSet.mem_spec in E; left; apply mem_liftReal.
      split; [exact E | intros n' E'; injection E' as <-; exact Hr].
    - assert (HnR : ~ C.PackageSet.In (n, Version.Bot) (C.inst_real I'))
        by (intro H; apply C.PackageSet.mem_spec in H; congruence).
      destruct Hn as [Hn | Hn]; [contradiction |].
      assert (Hu : (exists w, C.PackageSet.In (n, w) (C.inst_real I')) \/
                   (exists q ws,
                      C.DependencyRel.In (q, (n, ws)) (C.inst_deps I'))).
      { apply W.Reduction.mem_instNames in Hn;
          cbn [lift W.inst_real W.inst_deps W.inst_conf] in Hn.
        destruct Hn as [[w Hw] | [[p [vs Hd]] | [p [vs Hc]]]].
        - left; exists w; apply mem_liftReal in Hw; exact (proj1 Hw).
        - unfold liftDeps in Hd;
            apply W.Source.DependencyRel.union_spec in Hd.
          destruct Hd as [Hd | Hd].
          + apply mem_tryDeps in Hd; destruct Hd as [ws [He _]].
            right; exists p, ws; exact He.
          + apply mem_markers in Hd; destruct Hd as [k [Ek [_ Hk]]].
            injection Ek as _ <- _; exact Hk.
        - unfold liftConf in Hc; apply mem_tryConfs in Hc.
          destruct Hc as [ws [He _]]; right; exists p, ws; exact He. }
      right; left; exists (n, Version.Bot), n, W.VSet.empty.
      split; [| left; reflexivity].
      unfold liftDeps; apply W.Source.DependencyRel.union_spec; right.
      apply mem_markers; exists n; auto.
  Qed.

  Theorem lift_sound : forall x I', Sound (lift x I') I'.
  Proof.
    intros x I' S [[Hsub Hroot Hdep Huniq] Hav].
    cbn [lift W.inst_real W.inst_deps W.inst_conf W.inst_root
         W.Source.inst_real W.Source.inst_deps W.Source.inst_root]
      in Hsub, Hroot, Hdep, Hav.
    assert (Hpad : forall n,
              W.Reduction.NSet.In n (W.Reduction.instNames (lift x I')) ->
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
          assert (Hg : W.ConflictRel.In (q, (m,
                    W.VSet.diff (W.Source.versions (liftReal I') m)
                      (toWVS ws))) (liftConf I')).
          { unfold liftConf; apply mem_tryConfs; exists ws; auto. }
          destruct (W.Source.hasNameb S m) eqn:Hh.
          -- apply W.Source.hasNameb_true in Hh; destruct Hh as [w Hw].
             destruct (W.VSet.mem w (toWVS ws)) eqn:Hm.
             ++ apply W.VSet.mem_spec, mem_toWVS in Hm.
                exists w; split; [exact Hm | apply mem_encodeW; left; exact Hw].
             ++ exfalso; apply (Hav q Hq m _ Hg); exists w; split;
                  [| exact Hw].
                apply W.VSet.diff_spec; split;
                  [apply W.Source.mem_versions; exact (Hsub _ Hw) |].
                intro H; apply W.VSet.mem_spec in H; congruence.
          -- exists Version.Bot; split; [exact HwB |].
             apply mem_encodeW; right; exists m; split; [reflexivity |].
             split.
             ++ apply W.Reduction.mem_instNames; right; right.
                exists q; eexists; exact Hg.
             ++ split; [apply carried_recog; exact Hrm |].
                exact (proj1 (W.Source.hasNameb_false S m) Hh).
        * destruct (Hdep q Hq m (toWVS ws)) as [w [Hw HwS]].
          { unfold liftDeps; apply W.Source.DependencyRel.union_spec; left.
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

  Theorem lift_complete : forall x I', Complete (lift x I') I'.
  Proof.
    intros x I' S' [Hsub' Hroot' Hdep' Huniq'].
    assert (Hcar : forall n,
              C.PackageSet.In (n, Version.Bot) (C.inst_real I') ->
              carried (lift x I') n = true <-> recog I' n = false).
    { intros n HR; split.
      - intro Hc; destruct (recog I' n) eqn:Hr; [| reflexivity].
        rewrite (carried_recog x I' n Hr) in Hc; discriminate Hc.
      - intro Hr; exact (carried_notrecog x I' n Hr (or_introl HR)). }
    assert (HT : forall p,
              W.PackageSet.In p (decodeW (lift x I') S') <->
              C.PackageSet.In p S' /\
              (forall n, p = (n, Version.Bot) -> recog I' n = false)).
    { intro p; rewrite mem_decodeW; split; intros [Hp H];
        split; try exact Hp; intros n E; subst p;
        apply (Hcar n (Hsub' _ Hp)); apply H; reflexivity. }
    constructor; [constructor |];
      cbn [lift W.inst_real W.inst_deps W.inst_conf W.inst_root
           W.Source.inst_real W.Source.inst_deps W.Source.inst_root].
    - intros p Hp; apply HT in Hp; destruct Hp as [Hp Hr].
      apply mem_liftReal; split; [exact (Hsub' _ Hp) | exact Hr].
    - rewrite fromCore_id; apply HT; split; [exact Hroot' |].
      intros n E; destruct (recog I' n) eqn:Hr; [| reflexivity].
      apply recog_spec in Hr; destruct Hr as [_ [_ Hne]].
      contradiction (Hne E).
    - intros p Hp m vs Hd; apply HT in Hp; destruct Hp as [Hp Hr].
      unfold liftDeps in Hd; apply W.Source.DependencyRel.union_spec in Hd.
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
      apply W.VSet.diff_spec in Hw; destruct Hw as [_ Hw].
      destruct (Hdep' _ Hp _ _ He) as [w' [Hw' Hw'S]].
      assert (w' = w) as -> by exact (Huniq' m _ _ Hw'S HwS).
      apply Hw, mem_toWVS; exact Hw'.
  Qed.

  (* Liftable whenever the core root is the input's: the lift itself is
     the witness. *)
  Lemma liftable_root : forall x I', C.inst_root I' = embedPkg x ->
      Liftable x I'.
  Proof.
    intros x I' Hr; exists (lift x I'); split;
      [| split; [apply lift_sound | apply lift_complete]].
    cbn [lift W.inst_root]; rewrite Hr; destruct x; reflexivity.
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
    intro I; apply W.PackageSet.ext; intro p.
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
      toWVS (embedVS vs) = SOv.map Version.Orig vs.
  Proof.
    intro vs; apply W.VSet.ext; intro w.
    rewrite mem_toWVS; unfold embedVS; rewrite SOvt.mem_map, SOv.mem_map.
    reflexivity.
  Qed.

  Lemma conf_set : forall I m vs,
      W.VSet.diff (W.Source.versions (liftReal (reduce I)) m)
        (toWVS (complementVS (Cf.inst_real I) m vs)) =
      SOv.map Version.Orig
        (Cf.VSet.inter vs (Cf.Source.versions (Cf.inst_real I) m)).
  Proof.
    intros I m vs; apply W.VSet.ext; intro w.
    rewrite W.VSet.diff_spec, W.Source.mem_versions, liftReal_reduce,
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
        exfalso; assert (H : C.VSet.In Version.Bot (embedVS vs))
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
      ~ W.Source.DependencyRel.In e (markers (reduce I)).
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

  Theorem lift_round_trip : forall I,
      lift (Cf.inst_root I) (reduce I) = embedW (Lifting.normalForm I).
  Proof.
    intro I; unfold lift, embedW.
    cbn [Lifting.normalForm Cf.inst_real Cf.inst_deps Cf.inst_conf
         Cf.inst_root].
    f_equal.
    - apply liftReal_reduce.
    - apply W.Source.DependencyRel.ext; intros [p [m ws']].
      unfold liftDeps; rewrite W.Source.DependencyRel.union_spec,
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
    - apply W.ConflictRel.ext; intros [p [m ws']].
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

  Module AsCarryingLift <: S.IsCarryingLift.
    Definition lift := lift.
    Definition lift_round_trip I (_ : Cf.AsLift.RoundTripHyp I) :
        lift (Cf.AsLift.liftInput I) (Cf.AsReduction.reduce I) =
        embedW (Cf.AsLift.normalForm I) := lift_round_trip I.
    Definition StructuralHyp (_ : Cf.AsLift.LiftInput) (_ : C.Inst) : Prop :=
      True.
    Definition structural_hyp_reduce I (_ : Cf.AsReduction.SoundnessHyp I)
        (_ : Cf.AsReduction.CompletenessHyp I)
        (_ : Cf.AsLift.RoundTripHyp I) :
        StructuralHyp (Cf.AsLift.liftInput I) (Cf.AsReduction.reduce I) :=
      Logic.I.
    Theorem lift_correct : forall x I', Liftable x I' ->
        StructuralHyp x I' ->
        Sound (lift x I') I' /\ Complete (lift x I') I'.
    Proof. intros x I' _ _; split; [apply lift_sound | apply lift_complete].
    Qed.
  End AsCarryingLift.
End StructuralCarryConflict.

Module NatCarry := StructuralCarryConflict Nat_as_OT Nat_as_OT.

(* Before any proof: the lift on the reduction's output and on core
   instances it never produces, with the resolutions on both sides and the
   codec between them. *)
Module Examples.
  Module L := NatCarry.
  Module S := L.S.
  Module Cf := S.Cf.
  Module R := NatCarry.S.Cf.Reduction.
  Module C := S.C.
  Module W := S.W.

  Definition o (n v : nat) : C.Package.t := (n, R.Version.Orig v).
  Definition b (n : nat) : C.Package.t := (n, R.Version.Bot).
  Definition O := R.Version.Orig.
  Definition B := R.Version.Bot.

  Definition verEq (v w : R.Version.t) : bool :=
    match R.Version.compare v w with Eq => true | _ => false end.

  (* Core's, Conflict's and W's resolution conditions as booleans, by
     membership alone, as in StructuralExamples.v. *)
  Definition coreOK (I' : C.Inst) (Sl : list C.Package.t) : bool :=
    let SS := C.PackageSet.ofList Sl in
    forallb (fun p => C.PackageSet.mem p (C.inst_real I')) Sl &&
    C.PackageSet.mem (C.inst_root I') SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (C.PackageSet.mem p SS) ||
        existsb (fun q => Nat.eqb n (fst q) && C.VSet.mem (snd q) vs) Sl)
      (C.DependencyRel.elements (C.inst_deps I')) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl.

  Definition hitsW (Sl : list W.Package.t) (n : nat) (vs : W.VSet.t) :=
    existsb (fun q => Nat.eqb n (fst q) && W.VSet.mem (snd q) vs) Sl.

  Definition wOK (J : W.Inst) (Sl : list W.Package.t) : bool :=
    let SS := W.PackageSet.ofList Sl in
    forallb (fun p => W.PackageSet.mem p (W.inst_real J)) Sl &&
    W.PackageSet.mem (W.inst_root J) SS &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) || hitsW Sl n vs)
      (W.Source.DependencyRel.elements (W.inst_deps J)) &&
    forallb (fun p => forallb (fun q =>
        negb (Nat.eqb (fst p) (fst q)) || verEq (snd p) (snd q)) Sl) Sl &&
    forallb (fun '((p, (n, vs))) =>
        negb (W.PackageSet.mem p SS) || negb (hitsW Sl n vs))
      (W.ConflictRel.elements (W.inst_conf J)).

  Definition sameW (I J : W.Inst) : bool :=
    W.PackageSet.equal (W.inst_real I) (W.inst_real J) &&
    W.Source.DependencyRel.equal (W.inst_deps I) (W.inst_deps J) &&
    W.ConflictRel.equal (W.inst_conf I) (W.inst_conf J) &&
    (let '(n, v) := W.inst_root I in let '(m, u) := W.inst_root J in
     Nat.eqb n m && verEq v u).

  Definition mkCf Rl Dl Gl r : Cf.Inst :=
    Cf.MkInst (Cf.PackageSet.ofList Rl) (Cf.Source.DependencyRel.ofList Dl)
      (Cf.ConflictRel.ofList Gl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition mkW Rl Dl Gl r : W.Inst :=
    W.MkInst (W.PackageSet.ofList Rl) (W.Source.DependencyRel.ofList Dl)
      (W.ConflictRel.ofList Gl) r.

  Definition vs (l : list nat) := Cf.VSet.ofList l.
  Definition cvs (l : list R.Version.t) := C.VSet.ofList l.
  Definition wvs (l : list R.Version.t) := W.VSet.ofList l.

  (* The codec on lists. *)
  Definition enc (J : W.Inst) (Sl : list W.Package.t) :=
    C.PackageSet.elements (S.encodeW J (W.PackageSet.ofList Sl)).
  Definition dec (J : W.Inst) (Sl : list C.Package.t) :=
    W.PackageSet.elements (S.decodeW J (C.PackageSet.ofList Sl)).

  Definition mk (n : nat) := (b n, (n, wvs [])).

  (* (a) The reduction of a small instance: (2,20) needs 1 at 10 or 11 and
     conflicts with (1,11); (1,10) conflicts with 3 at 30, which is not
     real.  Every name is recognised, and the lift is the normal form read
     in W.  W's one resolution is {(2,20), (1,10)}; the core's adds ⊥3. *)
  Definition cfI := mkCf [(1, 10); (1, 11); (2, 20)]
    [((2, 20), (1, vs [10; 11]))]
    [((2, 20), (1, vs [11])); ((1, 10), (3, vs [30]))] (2, 20).
  Definition cfA := R.reduce cfI.
  Definition cfA_lift := L.lift (2, 20) cfA.
  Example cfA_round :
    sameW cfA_lift (S.embedW (R.Lifting.normalForm cfI)) = true.
  Proof. reflexivity. Qed.
  Example cfA_w : wOK cfA_lift [o 2 20; o 1 10] = true.
  Proof. reflexivity. Qed.
  Example cfA_w_conf : wOK cfA_lift [o 2 20; o 1 11] = false.
  Proof. reflexivity. Qed.
  Example cfA_core : coreOK cfA [o 2 20; o 1 10; b 3] = true.
  Proof. reflexivity. Qed.
  Example cfA_core_conf : coreOK cfA [o 2 20; o 1 11; b 3] = false.
  Proof. reflexivity. Qed.
  Example cfA_enc :
    enc cfA_lift [o 2 20; o 1 10] = [o 1 10; o 2 20; b 3].
  Proof. reflexivity. Qed.
  Example cfA_dec : dec cfA_lift [o 2 20; o 1 10; b 3] = [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (b) No synthetic name: (1,10) needs 2 at 20.  No name has its ⊥, so
     both are carried, each with its marker.  Both sides have
     {(1,10), (2,20)}, and encode adds nothing. *)
  Definition cfB := mkCore [o 1 10; o 2 20]
    [(o 1 10, (2, cvs [O 20]))] (o 1 10).
  Example cfB_lift : sameW (L.lift (1, 10) cfB)
    (mkW [o 1 10; o 2 20] [(o 1 10, (2, wvs [O 20])); mk 1; mk 2] []
       (o 1 10)) = true.
  Proof. reflexivity. Qed.
  Example cfB_core : coreOK cfB [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfB_w : wOK (L.lift (1, 10) cfB) [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfB_enc : enc (L.lift (1, 10) cfB) [o 1 10; o 2 20] =
    [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (b') The first design's G1, not liftable there: (3,30) is optional.
     Carried, both sides have it optional. *)
  Definition cfG := mkCore [o 1 10; o 2 20; o 3 30]
    [(o 1 10, (2, cvs [O 20]))] (o 1 10).
  Example cfG_core : coreOK cfG [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfG_core_3 : coreOK cfG [o 1 10; o 2 20; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example cfG_w : wOK (L.lift (1, 10) cfG) [o 1 10; o 2 20] = true.
  Proof. reflexivity. Qed.
  Example cfG_w_3 :
    wOK (L.lift (1, 10) cfG) [o 1 10; o 2 20; o 3 30] = true.
  Proof. reflexivity. Qed.
  Example cfG_enc : enc (L.lift (1, 10) cfG) [o 1 10; o 2 20] =
    [o 1 10; o 2 20].
  Proof. reflexivity. Qed.

  (* (c) ⊥ used as the reduction never does: (1,10) needs 2 at ⊥, and ⊥2
     is not real.  2 is carried, and so is the edge.  Neither side has a
     resolution. *)
  Definition cfC := mkCore [o 1 10; o 2 20]
    [(o 1 10, (2, cvs [B]))] (o 1 10).
  Example cfC_lift : sameW (L.lift (1, 10) cfC)
    (mkW [o 1 10; o 2 20] [(o 1 10, (2, wvs [B])); mk 1; mk 2] []
       (o 1 10)) = true.
  Proof. reflexivity. Qed.
  Example cfC_core : coreOK cfC [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example cfC_core_2 : coreOK cfC [o 1 10; o 2 20] = false.
  Proof. reflexivity. Qed.
  Example cfC_w : wOK (L.lift (1, 10) cfC) [o 1 10] = false.
  Proof. reflexivity. Qed.
  Example cfC_w_2 : wOK (L.lift (1, 10) cfC) [o 1 10; o 2 20] = false.
  Proof. reflexivity. Qed.

  (* (d) An absent package with an edge: (1,1) needs 2 at ⊥, and ⊥2 needs
     (3,1).  2 is carried with its edge; 3 is recognised; 1 has no ⊥ and
     is carried.  Both sides have {(1,1), ⊥2, (3,1)}. *)
  Definition cfD := mkCore [o 1 1; b 2; o 3 1; b 3]
    [(o 1 1, (2, cvs [B])); (b 2, (3, cvs [O 1]))] (o 1 1).
  Example cfD_lift : sameW (L.lift (1, 1) cfD)
    (mkW [o 1 1; b 2; o 3 1]
       [(o 1 1, (2, wvs [B])); (b 2, (3, wvs [O 1])); mk 1] []
       (o 1 1)) = true.
  Proof. reflexivity. Qed.
  Example cfD_core : coreOK cfD [o 1 1; b 2; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example cfD_w : wOK (L.lift (1, 1) cfD) [o 1 1; b 2; o 3 1] = true.
  Proof. reflexivity. Qed.
  Example cfD_w_no3 : wOK (L.lift (1, 1) cfD) [o 1 1; b 2] = false.
  Proof. reflexivity. Qed.
  Example cfD_enc : enc (L.lift (1, 1) cfD) [o 1 1; b 2; o 3 1] =
    [o 1 1; b 2; o 3 1].
  Proof. reflexivity. Qed.

  (* (u) A dead package of a name without ⊥: (2,1) needs a version of 2
     that does not exist.  Carried, no resolution of either side has it,
     and encode does not pad 2. *)
  Definition cfU := mkCore [o 1 1; o 2 1] [(o 2 1, (2, cvs [O 2]))] (o 1 1).
  Example cfU_core : coreOK cfU [o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfU_w : wOK (L.lift (1, 1) cfU) [o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfU_w_2 : wOK (L.lift (1, 1) cfU) [o 1 1; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example cfU_enc : enc (L.lift (1, 1) cfU) [o 1 1] = [o 1 1].
  Proof. reflexivity. Qed.

  (* (r) The core root is an absent package.  Its name is carried; both
     sides have {⊥2, (1,1)}. *)
  Definition cfR := mkCore [b 2; o 1 1] [(b 2, (1, cvs [O 1]))] (b 2).
  Example cfR_core : coreOK cfR [b 2; o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfR_w : wOK (L.lift (1, 1) cfR) [b 2; o 1 1] = true.
  Proof. reflexivity. Qed.
  Example cfR_enc : enc (L.lift (1, 1) cfR) [b 2; o 1 1] = [o 1 1; b 2].
  Proof. reflexivity. Qed.

  (* (qa), (qb) The first design's impossibility pair: ⊥2 is not real; in
     qa every resolution has (2,1), in qb none has.  Carried, 2 is never
     padded, so nothing has to decide which branch is dead.  4 is
     recognised and padded on both. *)
  Definition qEdges (dead : nat) :=
    [(o 1 1, (3, cvs [O 1; O 2])); (o 3 1, (2, cvs [O 1]));
     (o 2 1, (3, cvs [O 1])); (o 3 dead, (4, cvs [O 1]))].
  Definition qa := mkCore [o 1 1; o 2 1; o 3 1; o 3 2; b 4]
    (qEdges 2) (o 1 1).
  Definition qb := mkCore [o 1 1; o 2 1; o 3 1; o 3 2; b 4]
    (qEdges 1) (o 1 1).
  Example qa_core : coreOK qa [o 1 1; o 3 1; o 2 1; b 4] = true.
  Proof. reflexivity. Qed.
  Example qa_w : wOK (L.lift (1, 1) qa) [o 1 1; o 3 1; o 2 1] = true.
  Proof. reflexivity. Qed.
  Example qa_w_32 : wOK (L.lift (1, 1) qa) [o 1 1; o 3 2] = false.
  Proof. reflexivity. Qed.
  Example qa_enc : enc (L.lift (1, 1) qa) [o 1 1; o 3 1; o 2 1] =
    [o 1 1; o 2 1; o 3 1; b 4].
  Proof. reflexivity. Qed.
  Example qb_core : coreOK qb [o 1 1; o 3 2; b 4] = true.
  Proof. reflexivity. Qed.
  Example qb_w : wOK (L.lift (1, 1) qb) [o 1 1; o 3 2] = true.
  Proof. reflexivity. Qed.
  Example qb_w_31 : wOK (L.lift (1, 1) qb) [o 1 1; o 3 1; o 2 1] = false.
  Proof. reflexivity. Qed.
  Example qb_enc : enc (L.lift (1, 1) qb) [o 1 1; o 3 2] =
    [o 1 1; o 3 2; b 4].
  Proof. reflexivity. Qed.
  Example qb_dec : dec (L.lift (1, 1) qb) [o 1 1; o 3 2; b 4] =
    [o 1 1; o 3 2].
  Proof. reflexivity. Qed.
End Examples.
