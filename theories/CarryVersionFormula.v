From Stdlib Require Import Orders OrdersEx List Sorted.
From PackageCalculus Require Import Prelude Core VersionFormula.
From PackageCalculus Require Signatures.
Import ListNotations.

(* Version Formula's lift.  The reduction keeps the names and
   versions, so no core package is synthetic and W is Version Formula
   itself.  What the reduction never produces is a version set naming a
   version that is not real. *)
Module CarryVersionFormula (N V : UsualOrderedType).
  Module VF := VersionFormula N V.
  Module C := VF.Source.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus VF.AsReduction.
    Module W := VF.AsReduction.

    (* The reduction erases nothing but the root, which the core keeps. *)
    Definition CarryInput := unit.
    Definition carryInput (_ : VF.Inst) : CarryInput := tt.

    Definition embedW (I : VF.Inst) : W.Inst := I.
    Definition encodeW := VF.AsReduction.encode.
    Definition decodeW := VF.AsReduction.decode.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus VF.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import VF.Reduction Codec.

    Definition RoundTripHyp (_ : VF.AsReduction.Inst) := True.
    Definition ResolutionsHyp (_ : VF.AsReduction.Inst)
        (_ : VF.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I S (_ : ResolutionsHyp I S) :=
      Lifting.version_formula_lift_resolutions I S.
    Definition lift_idempotent := Lifting.version_formula_lift_idempotent.

    (* Version Formula's lift, rooted at the core's root. *)
    Definition lift (_ : CarryInput) (I' : C.Inst) : VF.Inst :=
      Lifting.lift (C.inst_root I') I'.

    Lemma mem_liftDeps : forall R D p n phi,
        VF.DependencyRel.In (p, (n, phi)) (Lifting.liftDeps R D) <->
        exists vs, C.DependencyRel.In (p, (n, vs)) D /\
          phi = Lifting.rangesFormula (C.versions R n) vs.
    Proof.
      intros R D p n phi; unfold Lifting.liftDeps;
        rewrite Lifting.SOld.mem_map; split.
      - intros [[q [m vs]] [Hd E]]; cbn beta iota in E.
        injection E as E1 E2 E3; subst q m phi.
        exists vs; split; [exact Hd | reflexivity].
      - intros [vs [Hd ->]]; exists (p, (n, vs)); split;
          [exact Hd | reflexivity].
    Qed.

    Lemma mem_normalForm : forall I p n phi',
        VF.DependencyRel.In (p, (n, phi'))
          (VF.inst_deps (Lifting.normalForm I)) <->
        exists phi, VF.DependencyRel.In (p, (n, phi)) (VF.inst_deps I) /\
          phi' = Lifting.rangesFormula (C.versions (VF.inst_real I) n)
                   (VF.eval phi (C.versions (VF.inst_real I) n)).
    Proof.
      intros I p n phi'; unfold Lifting.normalForm; cbn [VF.inst_deps].
      rewrite Lifting.SOdd.mem_map; split.
      - intros [[q [m phi]] [Hd E]]; cbn beta iota in E.
        injection E as E1 E2 E3; subst q m phi'.
        exists phi; split; [exact Hd | reflexivity].
      - intros [phi [Hd ->]]; exists (p, (n, phi)); split;
          [exact Hd | reflexivity].
    Qed.

    (* The ranges rangesFormula joins are the maximal runs of Vn in vs:
       every element of Vn from lo to hi is in vs, and an element of Vn
       below lo or above hi is cut off from it by one that is not. *)
    Definition LeftB (Rep : V.t -> Prop) (vs : C.VSet.t) (lo : V.t) :=
      forall w, Rep w -> V.lt w lo ->
        exists x, Rep x /\ ~ C.VSet.In x vs /\ ~ V.lt x w /\ V.lt x lo.

    Lemma ranges_bounds : forall vs (Rep : V.t -> Prop) l cur,
        Sorted V.lt l ->
        (forall x, List.In x l -> Rep x) ->
        (forall w x, Rep w -> List.In x l -> ~ V.lt w x -> List.In w l) ->
        match cur with
        | Some (c, h) =>
            Rep c /\ Rep h /\ C.VSet.In c vs /\ C.VSet.In h vs /\
            ~ V.lt h c /\ (forall x, List.In x l -> V.lt h x) /\
            LeftB Rep vs c /\
            (forall w, Rep w -> ~ List.In w l -> ~ V.lt h w)
        | None =>
            forall w, Rep w -> ~ List.In w l ->
              exists x, Rep x /\ ~ C.VSet.In x vs /\ ~ V.lt x w /\
                ~ List.In x l
        end ->
        forall lo hi, List.In (lo, hi) (Lifting.ranges vs l cur) ->
        Rep lo /\ Rep hi /\ ~ V.lt hi lo /\ LeftB Rep vs lo /\
        (forall w, Rep w -> V.lt hi w ->
           exists x, Rep x /\ ~ C.VSet.In x vs /\ V.lt hi x /\ ~ V.lt w x).
    Proof.
      intros vs Rep l; induction l as [| v l IH];
        intros cur Hs Hrep Hup Hcur lo hi Hin.
      - destruct cur as [[c h] |]; cbn in Hin; [| destruct Hin].
        destruct Hin as [E | []]; injection E as <- <-.
        destruct Hcur as [Hc [Hh [_ [_ [Hhc [_ [Hl Hpr]]]]]]].
        split; [exact Hc | split; [exact Hh | split; [exact Hhc |]]].
        split; [exact Hl |].
        intros w Hw Hhw; exfalso; exact (Hpr w Hw (fun H => H) Hhw).
      - assert (Hlt := Lifting.sorted_head v l Hs).
        apply Sorted_inv in Hs; destruct Hs as [Hs _].
        assert (Hv : Rep v) by (apply Hrep; left; reflexivity).
        assert (Hrep' : forall x, List.In x l -> Rep x)
          by (intros x Hx; apply Hrep; right; exact Hx).
        assert (Hup' : forall w x, Rep w -> List.In x l -> ~ V.lt w x ->
                         List.In w l).
        { intros w x Hw Hx Hwx.
          destruct (Hup w x Hw (or_intror Hx) Hwx) as [<- | H]; [| exact H].
          exfalso; exact (Hwx (Hlt x Hx)). }
        assert (Habove : forall w, Rep w -> V.lt v w -> List.In w l).
        { intros w Hw Hvw.
          assert (Hwv : ~ V.lt w v)
            by (intro H; exact (Lifting.VOrd.lt_irrefl
                                  (Lifting.VOrd.lt_trans H Hvw))).
          destruct (Hup w v Hw (or_introl eq_refl) Hwv) as [<- | H];
            [exfalso; exact (Lifting.VOrd.lt_irrefl Hvw) | exact H]. }
        assert (Hvl : ~ List.In v l)
          by (intro H; exact (Lifting.VOrd.lt_irrefl (Hlt v H))).
        assert (Hnone : ~ C.VSet.In v vs ->
                  forall w, Rep w -> ~ List.In w l ->
                    exists x, Rep x /\ ~ C.VSet.In x vs /\ ~ V.lt x w /\
                      ~ List.In x l).
        { intros Hnv w Hw Hwl; exists v.
          split; [exact Hv | split; [exact Hnv | split; [| exact Hvl]]].
          intro H; exact (Hwl (Habove w Hw H)). }
        cbn [Lifting.ranges] in Hin; destruct (C.VSet.mem v vs) eqn:Hm.
        + apply C.VSet.mem_spec in Hm.
          refine (IH _ Hs Hrep' Hup' _ lo hi Hin).
          assert (Hpr : forall w, Rep w -> ~ List.In w l -> ~ V.lt v w)
            by (intros w Hw Hwl H; exact (Hwl (Habove w Hw H))).
          destruct cur as [[c h] |].
          * destruct Hcur as [Hc [_ [Hcv [_ [Hhc [Hhx [Hl _]]]]]]].
            assert (Hhv := Hhx v (or_introl eq_refl)).
            split; [exact Hc | split; [exact Hv | split; [exact Hcv |]]].
            split; [exact Hm |].
            split; [| split; [exact Hlt | split; [exact Hl | exact Hpr]]].
            intro H; destruct (V.compare_spec h c) as [E | H' | H'].
            -- change (h = c) in E; subst c.
               exact (Lifting.VOrd.lt_irrefl (Lifting.VOrd.lt_trans H Hhv)).
            -- exact (Hhc H').
            -- exact (Lifting.VOrd.lt_irrefl (Lifting.VOrd.lt_trans
                        (Lifting.VOrd.lt_trans H H') Hhv)).
          * split; [exact Hv | split; [exact Hv | split; [exact Hm |]]].
            split; [exact Hm | split; [apply Lifting.VOrd.lt_irrefl |]].
            split; [exact Hlt | split; [| exact Hpr]].
            intros w Hw Hwv.
            assert (Hwl : ~ List.In w (v :: l)).
            { intros [E | H]; [subst w; exact (Lifting.VOrd.lt_irrefl Hwv) |].
              exact (Lifting.VOrd.lt_irrefl
                       (Lifting.VOrd.lt_trans Hwv (Hlt w H))). }
            destruct (Hcur w Hw Hwl) as [x [Hx [Hnx [Hxw Hxl]]]].
            exists x; split; [exact Hx | split; [exact Hnx |]].
            split; [exact Hxw |].
            destruct (Lifting.VOrd.lt_dec x v) as [H | H]; [exact H |].
            exfalso; exact (Hxl (Hup x v Hx (or_introl eq_refl) H)).
        + assert (Hnv : ~ C.VSet.In v vs)
            by (intro H; apply C.VSet.mem_spec in H; congruence).
          destruct cur as [[c h] |].
          * destruct Hin as [E | Hin];
              [| exact (IH None Hs Hrep' Hup' (Hnone Hnv) lo hi Hin)].
            injection E as <- <-.
            destruct Hcur as [Hc [Hh [_ [_ [Hhc [Hhx [Hl Hpr]]]]]]].
            split; [exact Hc | split; [exact Hh | split; [exact Hhc |]]].
            split; [exact Hl |].
            intros w Hw Hhw; exists v.
            split; [exact Hv | split; [exact Hnv |]].
            split; [exact (Hhx v (or_introl eq_refl)) |].
            destruct (Lifting.VOrd.lt_dec w v) as [H | H]; [| exact H].
            exfalso; apply (Hpr w Hw); [| exact Hhw].
            intros [E | Hwl]; [subst w; exact (Lifting.VOrd.lt_irrefl H) |].
            exact (Lifting.VOrd.lt_irrefl
                     (Lifting.VOrd.lt_trans H (Hlt w Hwl))).
          * exact (IH None Hs Hrep' Hup' (Hnone Hnv) lo hi Hin).
    Qed.

    Lemma in_elements : forall Vn w,
        List.In w (C.VSet.elements Vn) <-> C.VSet.In w Vn.
    Proof.
      intros Vn w; rewrite <- C.VSet.elements_spec1, SetoidList.InA_alt.
      split; [intro H; exists w; split; [reflexivity | exact H] |].
      intros [y [E H]]; assert (w = y) as -> by exact E; exact H.
    Qed.

    Theorem mem_ranges : forall Vn vs lo hi,
        List.In (lo, hi) (Lifting.ranges vs (C.VSet.elements Vn) None) <->
        C.VSet.In lo Vn /\ C.VSet.In hi Vn /\ ~ V.lt hi lo /\
        (forall w, C.VSet.In w Vn -> ~ V.lt w lo -> ~ V.lt hi w ->
           C.VSet.In w vs) /\
        (forall w, C.VSet.In w Vn -> V.lt w lo ->
           exists x, C.VSet.In x Vn /\ ~ C.VSet.In x vs /\ ~ V.lt x w /\
             V.lt x lo) /\
        (forall w, C.VSet.In w Vn -> V.lt hi w ->
           exists x, C.VSet.In x Vn /\ ~ C.VSet.In x vs /\ V.lt hi x /\
             ~ V.lt w x).
    Proof.
      intros Vn vs.
      assert (Hs := C.VSet.elements_spec2 Vn).
      assert (Hup : forall w x, List.In w (C.VSet.elements Vn) ->
                      List.In x (C.VSet.elements Vn) ->
                      ~ V.lt w x -> List.In w (C.VSet.elements Vn))
        by (intros w x Hw _ _; exact Hw).
      assert (Fwd : forall lo hi,
                 List.In (lo, hi) (Lifting.ranges vs (C.VSet.elements Vn) None)
                 -> C.VSet.In lo Vn /\ C.VSet.In hi Vn /\ ~ V.lt hi lo /\
                    (forall w, C.VSet.In w Vn -> ~ V.lt w lo ->
                       ~ V.lt hi w -> C.VSet.In w vs) /\
                    (forall w, C.VSet.In w Vn -> V.lt w lo ->
                       exists x, C.VSet.In x Vn /\ ~ C.VSet.In x vs /\
                         ~ V.lt x w /\ V.lt x lo) /\
                    (forall w, C.VSet.In w Vn -> V.lt hi w ->
                       exists x, C.VSet.In x Vn /\ ~ C.VSet.In x vs /\
                         V.lt hi x /\ ~ V.lt w x)).
      { intros lo hi Hin.
        destruct (ranges_bounds vs (fun w => List.In w (C.VSet.elements Vn))
                    _ None Hs (fun x H => H) Hup
                    (fun w Hw Hn => False_ind _ (Hn Hw)) lo hi Hin)
          as [Hlo [Hhi [Hhl [Hl Hr]]]].
        cbv beta in Hlo, Hhi; rewrite in_elements in Hlo, Hhi.
        split; [exact Hlo | split; [exact Hhi | split; [exact Hhl |]]].
        split; [| split].
        - intros w Hw H1 H2; rewrite <- in_elements in Hw.
          exact (Lifting.ranges_good vs
                   (fun w => List.In w (C.VSet.elements Vn)) _ None Hs Hup I
                   lo hi Hin w Hw (conj H1 H2)).
        - intros w Hw Hwl; rewrite <- in_elements in Hw.
          destruct (Hl w Hw Hwl) as [x [Hx H]]; exists x.
          split; [apply in_elements; exact Hx | exact H].
        - intros w Hw Hhw; rewrite <- in_elements in Hw.
          destruct (Hr w Hw Hhw) as [x [Hx H]]; exists x.
          split; [apply in_elements; exact Hx | exact H]. }
      intros lo hi; split; [apply Fwd |].
      intros [Hlo [Hhi [Hhl [Hin [Hl Hr]]]]].
      assert (Hlv : C.VSet.In lo vs)
        by (apply Hin; [exact Hlo | apply Lifting.VOrd.lt_irrefl | exact Hhl]).
      destruct (proj1 (Lifting.ranges_complete vs _ None Hs I) lo
                  (proj2 (in_elements Vn lo) Hlo) Hlv)
        as [a [b [Hab [Ha1 Ha2]]]].
      destruct (Fwd a b Hab) as [Ha [Hb [Hba [Hin' [Hl' Hr']]]]].
      (* Two maximal runs that share lo are one. *)
      assert (Ea : a = lo).
      { destruct (V.compare_spec a lo) as [E | H | H];
          [exact E | | exfalso; exact (Ha1 H)].
        destruct (Hl a Ha H) as [x [Hx [Hxv [Hxa Hxl]]]].
        exfalso; apply Hxv, Hin'; [exact Hx | exact Hxa |].
        intro Hbx; exact (Ha2 (Lifting.VOrd.lt_trans Hbx Hxl)). }
      subst a.
      assert (Eb : b = hi).
      { destruct (V.compare_spec b hi) as [E | H | H]; [exact E | |].
        - destruct (Hr' hi Hhi H) as [x [Hx [Hxv [Hbx Hxh]]]].
          exfalso; apply Hxv, Hin; [exact Hx | | exact Hxh].
          intro Hxl; exact (Ha2 (Lifting.VOrd.lt_trans Hbx Hxl)).
        - destruct (Hr b Hb H) as [x [Hx [Hxv [Hhx Hxb]]]].
          exfalso; apply Hxv, Hin'; [exact Hx | | exact Hxb].
          intro Hxl.
          destruct (V.compare_spec hi lo) as [E | H' | H'].
          + change (hi = lo) in E; subst hi.
            exact (Lifting.VOrd.lt_irrefl (Lifting.VOrd.lt_trans Hxl Hhx)).
          + exact (Hhl H').
          + exact (Lifting.VOrd.lt_irrefl (Lifting.VOrd.lt_trans
                     (Lifting.VOrd.lt_trans Hxl H') Hhx)). }
      subst b; exact Hab.
    Qed.

    Lemma ranges_starts : forall vs l cur,
        Sorted V.lt l ->
        forall lo hi, List.In (lo, hi) (Lifting.ranges vs l cur) ->
        List.In lo l \/ (exists h, cur = Some (lo, h)).
    Proof.
      intros vs l; induction l as [| v l IH]; intros cur Hs lo hi Hin.
      - destruct cur as [[c h] |]; cbn in Hin; [| destruct Hin].
        destruct Hin as [E | []]; injection E as <- <-; right; exists h;
          reflexivity.
      - apply Sorted_inv in Hs; destruct Hs as [Hs _].
        cbn [Lifting.ranges] in Hin; destruct (C.VSet.mem v vs).
        + destruct (IH _ Hs lo hi Hin) as [H | [h E]];
            [left; right; exact H |].
          destruct cur as [[c h'] |]; injection E as <- _;
            [right; exists h'; reflexivity | left; left; reflexivity].
        + destruct cur as [[c h] |].
          * destruct Hin as [E | Hin];
              [injection E as <- <-; right; exists h; reflexivity |].
            destruct (IH None Hs lo hi Hin) as [H | [h' E]];
              [left; right; exact H | discriminate E].
          * destruct (IH None Hs lo hi Hin) as [H | [h' E]];
              [left; right; exact H | discriminate E].
    Qed.

    (* The ranges come in ascending order, each above the last. *)
    Theorem ranges_sorted : forall vs l cur,
        Sorted V.lt l ->
        (match cur with
         | Some (_, h) => forall x, List.In x l -> V.lt h x
         | None => True
         end) ->
        Sorted (fun a b => V.lt (snd a) (fst b)) (Lifting.ranges vs l cur).
    Proof.
      intros vs l; induction l as [| v l IH]; intros cur Hs Hcur.
      - destruct cur as [r |]; cbn; repeat constructor.
      - assert (Hlt := Lifting.sorted_head v l Hs).
        apply Sorted_inv in Hs; destruct Hs as [Hs _].
        cbn [Lifting.ranges]; destruct (C.VSet.mem v vs).
        + apply IH; [exact Hs |].
          destruct cur as [[c h] |]; exact Hlt.
        + destruct cur as [[c h] |]; [| exact (IH None Hs I)].
          constructor; [exact (IH None Hs I) |].
          destruct (Lifting.ranges vs l None) as [| [a b] rs] eqn:E;
            constructor; cbn [fst snd].
          assert (Ha : List.In (a, b) (Lifting.ranges vs l None))
            by (rewrite E; left; reflexivity).
          destruct (ranges_starts vs l None Hs a b Ha) as [H | [h' E']];
            [| discriminate E'].
          exact (Lifting.VOrd.lt_trans (Hcur v (or_introl eq_refl))
                   (Hlt a H)).
    Qed.

    (* The lift reads a version set at the real versions, which are the
       only ones a resolution can choose. *)
    Lemma sat_liftEdge : forall R n vs v, C.PackageSet.In (n, v) R ->
        VF.Satisfies v (Lifting.rangesFormula (C.versions R n) vs) <->
        C.VSet.In v vs.
    Proof.
      intros R n vs v Hv.
      assert (Hm : C.VSet.In v (C.versions R n))
        by (apply C.mem_versions; exact Hv).
      split.
      - intro Hs.
        assert (H : C.VSet.In v
                  (VF.eval (Lifting.rangesFormula (C.versions R n) vs)
                     (C.versions R n)))
          by (apply VF.mem_eval; split; assumption).
        rewrite Lifting.eval_rangesFormula, C.VSet.inter_spec in H.
        apply H.
      - intro Hin.
        assert (H : C.VSet.In v (C.VSet.inter vs (C.versions R n)))
          by (apply C.VSet.inter_spec; split; assumption).
        rewrite <- Lifting.eval_rangesFormula, VF.mem_eval in H; apply H.
    Qed.

    Theorem lift_sound : forall c I', K.Sound (lift c I') I'.
    Proof.
      intros c [R' D' r'] S [Hsub Hroot Hdep Huniq].
      cbn [lift Lifting.lift VF.inst_real VF.inst_deps VF.inst_root
           C.inst_real C.inst_deps C.inst_root] in Hsub, Hroot, Hdep.
      constructor; cbn [C.inst_real C.inst_deps C.inst_root].
      - exact Hsub.
      - exact Hroot.
      - intros p Hp n vs Hd.
        destruct (Hdep p Hp n (Lifting.rangesFormula (C.versions R' n) vs))
          as [v [Hv HvS]].
        + apply mem_liftDeps; exists vs; split; [exact Hd | reflexivity].
        + exists v; split; [| exact HvS].
          exact (proj1 (sat_liftEdge R' n vs v (Hsub _ HvS)) Hv).
      - exact Huniq.
    Qed.

    Theorem lift_complete : forall c I', K.Complete (lift c I') I'.
    Proof.
      intros c [R' D' r'] S [Hsub Hroot Hdep Huniq].
      cbn [C.inst_real C.inst_deps C.inst_root] in Hsub, Hroot, Hdep.
      constructor;
        cbn [lift Lifting.lift VF.inst_real VF.inst_deps VF.inst_root
             C.inst_real C.inst_deps C.inst_root].
      - exact Hsub.
      - exact Hroot.
      - intros p Hp n phi Hin.
        apply mem_liftDeps in Hin; destruct Hin as [vs [Hd ->]].
        destruct (Hdep p Hp n vs Hd) as [v [Hv HvS]].
        exists v; split; [| exact HvS].
        exact (proj2 (sat_liftEdge R' n vs v (Hsub _ HvS)) Hv).
      - exact Huniq.
    Qed.

    Theorem lift_correct : forall c I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift c I') I' /\ K.Complete (lift c I') I'.
    Proof.
      intros c I' _; split; [apply lift_sound | apply lift_complete].
    Qed.

    (* The reduction keeps the root as it is. *)
    Theorem lift_round_trip : forall I, RoundTripHyp I ->
        lift (carryInput I) (VF.AsReduction.reduce I) =
        embedW (normalForm I).
    Proof.
      intros I _; exact (Lifting.version_formula_lift_round_trip I).
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryVersionFormula.

Module NatCarry := CarryVersionFormula Nat_as_OT Nat_as_OT.

(* The lift on core instances the reduction never produces.  The
   reduction's own instances, and the resolutions on both sides, are
   checked in test/theories/CarryVersionFormulaExamples.v. *)
Module Examples.
  Import NatCarry VF.Reduction.

  Definition sameInst (I J : VF.Inst) : bool :=
    VF.PackageSet.equal (VF.inst_real I) (VF.inst_real J) &&
    VF.DependencyRel.equal (VF.inst_deps I) (VF.inst_deps J) &&
    (let '(n, v) := VF.inst_root I in let '(m, u) := VF.inst_root J in
     Nat.eqb n m && Nat.eqb v u).

  Definition mkVF Rl Dl r : VF.Inst :=
    VF.MkInst (VF.PackageSet.ofList Rl) (VF.DependencyRel.ofList Dl) r.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.
  Definition vs (l : list nat) := C.VSet.ofList l.
  Definition veq (v : nat) := VF.FCmp OpEq v.

  (* (c) A version set naming 21, which is not real: the lift reads it at
     the real versions, as =20. *)
  Definition vfC := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20; 21]))] (1, 10).
  Example vfC_lift : sameInst (Lift.lift tt vfC)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (1, 10)) = true.
  Proof. reflexivity. Qed.

  (* (r) The root is read off the core: (2,20), which (1,10) depends on. *)
  Definition vfR := mkCore [(1, 10); (2, 20)]
    [((1, 10), (2, vs [20]))] (2, 20).
  Example vfR_lift : sameInst (Lift.lift tt vfR)
    (mkVF [(1, 10); (2, 20)] [((1, 10), (2, veq 20))] (2, 20)) = true.
  Proof. reflexivity. Qed.
End Examples.
