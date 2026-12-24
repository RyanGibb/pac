From Stdlib Require Import MSets MSetRBT Sorted.
From PackageCalculus Require Import Prelude.
From PackageCalculus Require Signatures.

(* Outside the functor, so that extraction gives the drivers one type to
   report, not one per instantiation. *)
Inductive CheckFailure (P H : Type) : Type :=
| CheckSubset (p : P)
| CheckVersionUnique (p : P)
| CheckRootMem (h : H)
| CheckDepClosure (p : P) (h : H)
| CheckReached (p : P).
Arguments CheckSubset {P H}.
Arguments CheckVersionUnique {P H}.
Arguments CheckRootMem {P H}.
Arguments CheckDepClosure {P H}.
Arguments CheckReached {P H}.

(* Module application is generative: two instantiations of Core at equal
   parameters have incompatible types. Instantiate once and share. *)
Module Core (N V : UsualOrderedType).
  Module Package := PairUOT N V.
  Module PackageSet := FSetUOT Package.
  Module VSet := FSetUOT V.
  Module Dependee := PairUOT N VSet.AsUOT.
  Module DependeeSet := FSetUOT Dependee.
  Module DependencyElt := PairUOT Package Dependee.
  Module DependencyRel := FSetUOT DependencyElt.

  Definition dependees (D : DependencyRel.t) (p : Package.t) : DependeeSet.t :=
    DependencyRel.fold (fun '(q, h) acc =>
        if Package.eq_dec q p then DependeeSet.add h acc else acc)
      D DependeeSet.empty.

  Module SOdh := SetOps DependencyElt Dependee DependencyRel DependeeSet.
  Lemma mem_dependees : forall D (p : Package.t) (h : Dependee.t),
      DependeeSet.In h (dependees D p) <-> DependencyRel.In (p, h) D.
  Proof.
    intros D p h; unfold dependees.
    rewrite (SOdh.in_fold _
      (fun e => if Package.eq_dec (fst e) p
                then DependeeSet.singleton (snd e) else DependeeSet.empty)).
    2:{ intros [q h'] acc h''; simpl; pose proof (SOdh.empty_in h'').
        destruct (Package.eq_dec q p); rewrite ?SOdh.add_in, ?SOdh.singleton_in;
          tauto. }
    pose proof (SOdh.empty_in h) as E0; split.
    - intros [H | [[q h'] [HeD He]]]; [tauto | simpl in He].
      destruct (Package.eq_dec q p) as [-> | _]; [| tauto].
      apply SOdh.singleton_in in He; subst h'; exact HeD.
    - intro H; right; exists (p, h); simpl.
      rewrite dec_refl, SOdh.singleton_in; auto.
  Qed.

  Lemma dependees_ext : forall D D' (p : Package.t),
      (forall h, DependencyRel.In (p, h) D <-> DependencyRel.In (p, h) D') ->
      dependees D p = dependees D' p.
  Proof.
    intros D D' p H; apply DependeeSet.ext; intro h.
    rewrite !mem_dependees; exact (H h).
  Qed.

  Lemma dependees_empty_iff : forall D (p : Package.t),
      dependees D p = DependeeSet.empty <->
      forall h, ~ DependencyRel.In (p, h) D.
  Proof.
    intros D p; split.
    - intros He h Hin; rewrite <- mem_dependees, He in Hin.
      exact (DependeeSet.empty_spec Hin).
    - intro H; apply DependeeSet.ext; intro h.
      rewrite mem_dependees; split;
        [intro Hin; destruct (H h Hin) | intro Hin;
         destruct (DependeeSet.empty_spec Hin)].
  Qed.

  Module SOpv := SetOps Package V PackageSet VSet.
  Definition versions (R : PackageSet.t) (n : N.t) : VSet.t :=
    SOpv.filterMap (fun '(m, v) => if N.eq_dec m n then Some v else None) R.

  Lemma mem_versions : forall R (n : N.t) (v : V.t),
      VSet.In v (versions R n) <-> PackageSet.In (n, v) R.
  Proof.
    intros R n v; unfold versions; rewrite SOpv.mem_filterMap.
    split.
    - intros [[m u] [HR Hm]]; cbn beta iota in Hm.
      destruct (N.eq_dec m n) as [-> | NE]; [| discriminate].
      injection Hm as <-; exact HR.
    - intro H; exists (n, v); split; [exact H | cbn beta iota].
      rewrite dec_refl; reflexivity.
  Qed.

  Lemma versions_ext : forall R R' (n : N.t),
      (forall v, PackageSet.In (n, v) R <-> PackageSet.In (n, v) R') ->
      versions R n = versions R' n.
  Proof.
    intros R R' n H; apply VSet.ext; intro v.
    rewrite !mem_versions; exact (H v).
  Qed.

  Module NSet := FSetUOT N.

  Definition hasNameb (S : PackageSet.t) (n : N.t) : bool :=
    PackageSet.exists_ (fun '(m, _) => if N.eq_dec m n then true else false) S.

  Lemma hasNameb_true : forall S n,
      hasNameb S n = true <-> exists v, PackageSet.In (n, v) S.
  Proof.
    intros S n; unfold hasNameb; rewrite PackageSet.exists_spec'.
    split.
    - intros [[m v] [Hm Ht]]; cbn [fst] in Ht.
      destruct (N.eq_dec m n) as [-> | ]; [| discriminate].
      exists v; exact Hm.
    - intros [v Hv]; exists (n, v); split; [exact Hv |].
      cbn [fst]; apply dec_refl.
  Qed.

  Lemma hasNameb_false : forall S n,
      hasNameb S n = false <-> forall v, ~ PackageSet.In (n, v) S.
  Proof.
    intros S n; split.
    - intros E v Hv.
      assert (Ht : hasNameb S n = true)
        by (apply hasNameb_true; exists v; exact Hv).
      congruence.
    - intro Hnone; destruct (hasNameb S n) eqn:E; [| reflexivity].
      apply hasNameb_true in E; destruct E as [v Hv]; destruct (Hnone v Hv).
  Qed.

  Definition absentIn (S : PackageSet.t) (ns : NSet.t) : NSet.t :=
    NSet.filter (fun n => negb (hasNameb S n)) ns.

  Lemma mem_absentIn : forall S ns n,
      NSet.In n (absentIn S ns) <->
      NSet.In n ns /\ forall v, ~ PackageSet.In (n, v) S.
  Proof.
    intros S ns n; unfold absentIn; rewrite NSet.filter_spec'.
    rewrite Bool.negb_true_iff, hasNameb_false; reflexivity.
  Qed.

  Module PackageSetKeyPreimage := PreimageOfKeys N Package NSet PackageSet.
  Definition namePreimage (R : PackageSet.t) (ns : NSet.t) : PackageSet.t :=
    PackageSetKeyPreimage.ofKeys fst ns R.

  Lemma mem_namePreimage : forall R ns n v,
      PackageSet.In (n, v) (namePreimage R ns) <->
      PackageSet.In (n, v) R /\ NSet.In n ns.
  Proof. intros R ns n v; apply PackageSetKeyPreimage.mem_ofKeys. Qed.

  Lemma versions_namePreimage : forall R ns n,
      NSet.In n ns -> versions (namePreimage R ns) n = versions R n.
  Proof.
    intros R ns n Hn; apply versions_ext; intro v.
    rewrite mem_namePreimage; cbn [fst]; tauto.
  Qed.

  Definition VersionUnique (S : PackageSet.t) : Prop :=
    forall (n : N.t) (v v' : V.t),
      PackageSet.In (n, v) S -> PackageSet.In (n, v') S -> v = v'.

  Definition FunctionalInName (D : DependencyRel.t) : Prop :=
    forall (p : Package.t) (n : N.t) (vs vs' : VSet.t),
      DependencyRel.In (p, (n, vs)) D ->
        DependencyRel.In (p, (n, vs')) D -> vs = vs'.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : DependencyRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_dep_closure :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (vs : VSet.t),
          DependencyRel.In (p, (n, vs)) (inst_deps I) ->
          exists v, VSet.In v vs /\ PackageSet.In (n, v) S
    ; res_version_unique : VersionUnique S }.

  Inductive Reached (dependees : Package.t -> DependeeSet.t) (Q : DependeeSet.t)
      (S : PackageSet.t) : Package.t -> Prop :=
  | reached_query : forall (n : N.t) (vs : VSet.t) (v : V.t),
      DependeeSet.In (n, vs) Q -> VSet.In v vs -> PackageSet.In (n, v) S ->
      Reached dependees Q S (n, v)
  | reached_dependee : forall p (n : N.t) (vs : VSet.t) (v : V.t),
      Reached dependees Q S p -> DependeeSet.In (n, vs) (dependees p) ->
      VSet.In v vs -> PackageSet.In (n, v) S -> Reached dependees Q S (n, v).

  Definition rootQuery '((n, v) : Package.t) : DependeeSet.t :=
    DependeeSet.singleton (n, VSet.singleton v).

  Definition CheckFailure := CheckFailure Package.t Dependee.t.

  (* PackageSet is a sorted list, so a membership test walks it; the check asks
     one per dependee version, which a tree answers in logarithmic time. *)
  Module PackageTree := MSetRBT.Make Package.
  Module PackageTreeProperties := WPropertiesOn Package PackageTree.

  Definition subsetFailure (versions : N.t -> VSet.t) (S : PackageSet.t)
    : option Package.t :=
    List.find (fun '(n, v) => negb (VSet.mem v (versions n)))
      (PackageSet.elements S).

  Fixpoint adjacentFailure (ps : list Package.t) : option Package.t :=
    match ps with
    | (n, _) :: (((m, w) :: _) as ps') =>
        if N.eq_dec n m then Some (m, w) else adjacentFailure ps'
    | _ => None
    end.

  Definition treeOf (S : PackageSet.t) : PackageTree.t :=
    PackageSet.fold PackageTree.add S PackageTree.empty.

  Definition witness (S : PackageTree.t) '((n, vs) : Dependee.t) :
      option Package.t :=
    match List.find (fun v => PackageTree.mem (n, v) S) (VSet.elements vs) with
    | Some v => Some (n, v)
    | None => None
    end.

  Definition rootFailure (S : PackageTree.t) (Q : DependeeSet.t)
    : option Dependee.t :=
    List.find
      (fun h => match witness S h with Some _ => false | None => true end)
      (DependeeSet.elements Q).

  Fixpoint edgesOf (S : PackageTree.t) (hs : list Dependee.t)
    : Dependee.t + list Package.t :=
    match hs with
    | nil => inr nil
    | h :: hs' =>
        match witness S h with
        | None => inl h
        | Some q =>
            match edgesOf S hs' with
            | inl h' => inl h'
            | inr qs => inr (q :: qs)
            end
        end
    end.

  Fixpoint closureFailure (S : PackageTree.t)
      (dependees : Package.t -> DependeeSet.t)
      (ps : list Package.t) :
        (Package.t * Dependee.t) + list (Package.t * Package.t) :=
    match ps with
    | nil => inr nil
    | p :: ps' =>
        match edgesOf S (DependeeSet.elements (dependees p)) with
        | inl h => inl (p, h)
        | inr qs =>
            match closureFailure S dependees ps' with
            | inl f => inl f
            | inr es => inr (List.map (fun q => (p, q)) qs ++ es)
            end
        end
    end.

  Fixpoint step (es : list (Package.t * Package.t)) (seen : PackageTree.t)
      (changed : bool)
    : PackageTree.t * bool :=
    match es with
    | nil => (seen, changed)
    | (p, q) :: es' =>
        if andb (PackageTree.mem p seen) (negb (PackageTree.mem q seen))
        then step es' (PackageTree.add q seen) true
        else step es' seen changed
    end.

  Fixpoint closeUnder (fuel : nat) (es : list (Package.t * Package.t))
      (seen : PackageTree.t) : PackageTree.t :=
    match fuel with
    | O => seen
    | Datatypes.S k =>
        let '(seen', changed) := step es seen false in
        if changed then closeUnder k es seen' else seen'
    end.

  Definition queryWitnesses (S : PackageTree.t) (Q : DependeeSet.t) :
      PackageTree.t :=
    DependeeSet.fold
      (fun h acc =>
         match witness S h with Some q => PackageTree.add q acc |
           None => acc end)
      Q PackageTree.empty.

  Definition check (versions : N.t -> VSet.t)
      (dependees : Package.t -> DependeeSet.t) (Q : DependeeSet.t)
      (S : PackageSet.t) : option CheckFailure :=
    match subsetFailure versions S with
    | Some p => Some (CheckSubset p)
    | None =>
        match adjacentFailure (PackageSet.elements S) with
        | Some p => Some (CheckVersionUnique p)
        | None =>
            let S' := treeOf S in
            match rootFailure S' Q with
            | Some h => Some (CheckRootMem h)
            | None =>
                match closureFailure S' dependees (PackageSet.elements S) with
                | inl (p, h) => Some (CheckDepClosure p h)
                | inr es =>
                    let seen :=
                      closeUnder (PackageSet.cardinal S + 1) es
                        (queryWitnesses S' Q) in
                    match List.find (fun p => negb (PackageTree.mem p seen))
                            (PackageSet.elements S) with
                    | Some p => Some (CheckReached p)
                    | None => None
                    end
                end
            end
        end
    end.

  Section CheckProofs.
    Lemma find_none_iff : forall {A} (f : A -> bool) l,
        List.find f l = None <-> forall x, List.In x l -> f x = false.
    Proof.
      intros A f l; split; [apply List.find_none |].
      induction l as [| a l IH]; intro H; [reflexivity |]; cbn.
      rewrite (H a (or_introl eq_refl)).
      apply IH; intros x Hx; apply H; right; exact Hx.
    Qed.

    Lemma in_elements_pkg : forall S p,
        List.In p (PackageSet.elements S) <-> PackageSet.In p S.
    Proof. intros S p; apply SOpv.elements_in. Qed.

    Lemma in_elements_vset : forall vs v,
        List.In v (VSet.elements vs) <-> VSet.In v vs.
    Proof.
      intros vs v; rewrite <- VSet.elements_spec1, SetoidList.InA_alt.
      split; [intro H; exists v; auto | intros [w [-> H]]; exact H].
    Qed.

    Lemma in_elements_hset : forall hs h,
        List.In h (DependeeSet.elements hs) <-> DependeeSet.In h hs.
    Proof.
      intros hs h; rewrite <- DependeeSet.elements_spec1, SetoidList.InA_alt.
      split; [intro H; exists h; auto | intros [h' [-> H]]; exact H].
    Qed.

    Lemma in_elements_tree : forall S p,
        List.In p (PackageTree.elements S) <-> PackageTree.In p S.
    Proof.
      intros S p; rewrite <- PackageTree.elements_spec1, SetoidList.InA_alt.
      split; [intro H; exists p; auto | intros [q [-> H]]; exact H].
    Qed.

    Lemma mem_tree : forall S p, PackageTree.mem p S = true <->
        PackageTree.In p S.
    Proof. intros S p; apply PackageTree.mem_spec. Qed.

    Lemma mem_tree_false : forall S p,
        PackageTree.mem p S = false <-> ~ PackageTree.In p S.
    Proof.
      intros S p; rewrite <- mem_tree; destruct (PackageTree.mem p S);
        split; congruence.
    Qed.

    Lemma in_add_tree : forall S p q,
        PackageTree.In q (PackageTree.add p S) <-> q = p \/ PackageTree.In q S.
    Proof. intros S p q; apply PackageTree.add_spec. Qed.

    Lemma mem_treeOf : forall S p, PackageTree.In p (treeOf S) <->
        PackageSet.In p S.
    Proof.
      intros S p; unfold treeOf;
        rewrite PackageSet.fold_spec, <- in_elements_pkg.
      assert (H : forall ps S',
          PackageTree.In p
            (List.fold_left (fun acc p' => PackageTree.add p' acc) ps S') <->
          PackageTree.In p S' \/ List.In p ps).
      { induction ps as [| p' ps IH]; intro S'; cbn; [tauto |].
        rewrite IH, in_add_tree; split;
          [intros [[-> | H] | H]; auto | intros [H | [-> | H]]; auto]. }
      rewrite H; pose proof (PackageTree.empty_spec (a := p)); tauto.
    Qed.

    Lemma witness_some : forall S (n : N.t) (vs : VSet.t) q,
        witness S (n, vs) = Some q ->
        exists v, q = (n, v) /\ VSet.In v vs /\ PackageTree.In (n, v) S.
    Proof.
      intros S n vs q; unfold witness; cbn beta iota.
      destruct (List.find _ _) as [v |] eqn:E; [| discriminate].
      intro H; injection H as <-; apply List.find_some in E.
      destruct E as [Hv Hm]; exists v; split; [reflexivity |].
      split; [apply in_elements_vset; exact Hv | apply mem_tree; exact Hm].
    Qed.

    Lemma witness_none : forall S (n : N.t) (vs : VSet.t),
        witness S (n, vs) = None ->
        forall v, VSet.In v vs -> ~ PackageTree.In (n, v) S.
    Proof.
      intros S n vs; unfold witness; cbn beta iota.
      destruct (List.find _ _) as [v |] eqn:E; [discriminate |].
      intros _ v Hv Ht; rewrite find_none_iff in E.
      apply in_elements_vset in Hv; specialize (E v Hv); cbn beta in E.
      apply mem_tree_false in E; exact (E Ht).
    Qed.

    Lemma witness_met : forall S (n : N.t) (vs : VSet.t) (v : V.t),
        VSet.In v vs -> PackageTree.In (n, v) S ->
        exists q, witness S (n, vs) = Some q.
    Proof.
      intros S n vs v Hv Ht; destruct (witness S (n, vs)) as [q |] eqn:E;
        [exists q; reflexivity |].
      destruct (witness_none S n vs E v Hv Ht).
    Qed.

    Lemma adjacentFailure_none : forall ps, Sorted Package.lt ps ->
        adjacentFailure ps = None <->
        (forall (n : N.t) (v v' : V.t),
            List.In (n, v) ps -> List.In (n, v') ps -> v = v').
    Proof.
      intros ps Hs; apply Sorted_StronglySorted in Hs;
        [| intros x y z; apply StrictOrder_Transitive].
      induction Hs as [| [n v] ps Hs IH Hall]; [cbn; split; [tauto | reflexivity] |].
      destruct ps as [| [m w] ps].
      - cbn; split; [| reflexivity].
        intros _ n' u u' [Hu | []] [Hu' | []]; congruence.
      - pose proof (List.Forall_inv Hall) as Hlt.
        destruct Hlt as [Hlt | [Heq Hlt]]; cbn [fst snd] in *.
        + assert (Hne : n <> m)
            by (intros ->; exact (StrictOrder_Irreflexive m Hlt)).
          cbn [adjacentFailure]; destruct (N.eq_dec n m) as [| _];
            [contradiction |].
          rewrite IH; split.
          * intros Hu n' u u' Hu1 Hu2.
            assert (Hh : forall u'', List.In (n', u'') ((m, w) :: ps) ->
                       n' <> n).
            { intros u'' Hin ->.
              apply Sorted.StronglySorted_inv in Hs; destruct Hs as [_ Hs'].
              destruct Hin as [Hin | Hin]; [congruence |].
              rewrite List.Forall_forall in Hs'.
              destruct (Hs' _ Hin) as [Hc | [Hc _]]; cbn [fst] in Hc;
                [exact (StrictOrder_Irreflexive n
                          (StrictOrder_Transitive _ _ _ Hlt Hc)) | congruence]. }
            destruct Hu1 as [Hu1 | Hu1]; destruct Hu2 as [Hu2 | Hu2].
            -- congruence.
            -- injection Hu1 as -> ->; destruct (Hh u' Hu2 eq_refl).
            -- injection Hu2 as -> ->; destruct (Hh u Hu1 eq_refl).
            -- exact (Hu n' u u' Hu1 Hu2).
          * intros Hu n' u u' Hu1 Hu2; apply (Hu n' u u'); right; assumption.
        + subst m; cbn [adjacentFailure]; rewrite dec_refl; split;
            [discriminate |].
          intro Hu; assert (v = w) as ->
            by (apply (Hu n); [left | right; left]; reflexivity).
          destruct (StrictOrder_Irreflexive w Hlt).
    Qed.

    Lemma adjacentFailure_unique : forall S,
        adjacentFailure (PackageSet.elements S) = None <-> VersionUnique S.
    Proof.
      intro S; rewrite adjacentFailure_none by exact
        (PackageSet.elements_spec2 S).
      unfold VersionUnique; setoid_rewrite in_elements_pkg; reflexivity.
    Qed.

    Lemma edgesOf_inl : forall S hs h,
        edgesOf S hs = inl h -> List.In h hs /\ witness S h = None.
    Proof.
      intros S hs; induction hs as [| h'' hs IH]; intros h; cbn;
        [discriminate |].
      destruct (witness S h'') as [q |] eqn:Eh''.
      - destruct (edgesOf S hs) as [h' | qs] eqn:E; [| discriminate].
        intro H; injection H as ->; destruct (IH h eq_refl) as [Hin Hw].
        split; [right; exact Hin | exact Hw].
      - intro H; injection H as ->; split; [left; reflexivity | exact Eh''].
    Qed.

    Lemma edgesOf_inr : forall S hs qs,
        edgesOf S hs = inr qs ->
        (forall h, List.In h hs -> exists q, witness S h = Some q /\ List.In q qs)
        /\ (forall q, List.In q qs ->
            exists h, List.In h hs /\ witness S h = Some q).
    Proof.
      intros S hs; induction hs as [| h' hs IH]; intros qs; cbn.
      - intro H; injection H as <-; split; [intros _ [] | intros _ []].
      - destruct (witness S h') as [q |] eqn:Eh'; [| discriminate].
        destruct (edgesOf S hs) as [h'' | qs'] eqn:E; [discriminate |].
        intro H; injection H as <-; destruct (IH qs' eq_refl) as [H1 H2].
        split.
        + intros h Hh; destruct Hh as [Hh' | Hh];
            [subst h; exists q; split; [exact Eh' | left; reflexivity] |].
          destruct (H1 h Hh) as [q' [Hq' Hin]]; exists q'.
          split; [exact Hq' | right; exact Hin].
        + intros q' Hq'; destruct Hq' as [Hq | Hq'];
            [subst q'; exists h'; split; [left; reflexivity | exact Eh'] |].
          destruct (H2 q' Hq') as [h [Hh Hw]]; exists h.
          split; [right; exact Hh | exact Hw].
    Qed.

    Lemma closureFailure_inl : forall S dependees ps p h,
        closureFailure S dependees ps = inl (p, h) ->
        List.In p ps /\ DependeeSet.In h (dependees p) /\ witness S h = None.
    Proof.
      intros S dependees ps; induction ps as [| p0 ps IH]; intros p h; cbn;
        [discriminate |].
      destruct (edgesOf S _) as [h0 | qs] eqn:E.
      - intro H; injection H as Hp Hh; subst p h; apply edgesOf_inl in E.
        destruct E as [Hin Hw]; apply in_elements_hset in Hin.
        split; [left; reflexivity | split; [exact Hin | exact Hw]].
      - destruct (closureFailure S dependees ps) as [[p' h'] | es] eqn:E';
          [| discriminate].
        intro H; injection H as Hp Hh; subst p' h'.
        destruct (IH p h eq_refl) as [Hp [Hd Hw]].
        split; [right; exact Hp | split; [exact Hd | exact Hw]].
    Qed.

    Lemma closureFailure_inr : forall S dependees ps es,
        closureFailure S dependees ps = inr es ->
        (forall p h, List.In p ps -> DependeeSet.In h (dependees p) ->
         exists q, witness S h = Some q /\ List.In (p, q) es) /\
        (forall p q, List.In (p, q) es ->
         exists h, DependeeSet.In h (dependees p) /\ witness S h = Some q).
    Proof.
      intros S dependees ps; induction ps as [| p0 ps IH]; intros es; cbn.
      - intro H; injection H as <-; split; [intros _ _ [] | intros _ _ []].
      - destruct (edgesOf S _) as [h0 | qs] eqn:E; [discriminate |].
        destruct (closureFailure S dependees ps) as [f | es'] eqn:E';
          [discriminate |].
        intro H; injection H as <-; destruct (IH es' eq_refl) as [H1 H2].
        destruct (edgesOf_inr S _ qs E) as [G1 G2]; split.
        + intros p h Hp Hh; destruct Hp as [Hp | Hp].
          * subst p; apply in_elements_hset in Hh.
            destruct (G1 h Hh) as [q [Hw Hq]].
            exists q; split; [exact Hw |].
            apply List.in_or_app; left; apply List.in_map_iff.
            exists q; split; [reflexivity | exact Hq].
          * destruct (H1 p h Hp Hh) as [q [Hw Hq]]; exists q; split;
              [exact Hw | apply List.in_or_app; right; exact Hq].
        + intros p q Hpq; apply List.in_app_or in Hpq; destruct Hpq as [Hpq | Hpq].
          * apply List.in_map_iff in Hpq; destruct Hpq as [q' [Heq Hq']].
            injection Heq as Hp Hq; subst p q.
            destruct (G2 q' Hq') as [h [Hh Hw]].
            apply in_elements_hset in Hh; exists h; split; [exact Hh | exact Hw].
          * exact (H2 p q Hpq).
    Qed.

    Lemma step_true : forall es seen,
        let '(_, changed) := step es seen true in changed = true.
    Proof.
      intro es; induction es as [| [p q] es IH]; intro seen; cbn; [reflexivity |].
      destruct (andb _ _); apply IH.
    Qed.

    Lemma step_mono : forall es seen changed p,
        PackageTree.In p seen ->
        let '(seen', _) := step es seen changed in PackageTree.In p seen'.
    Proof.
      intro es; induction es as [| [p q] es IH]; intros seen changed p' Hp';
        cbn; [exact Hp' |].
      destruct (andb _ _); apply IH; [apply in_add_tree; right |]; exact Hp'.
    Qed.

    Lemma step_sound : forall (P : Package.t -> Prop) es seen changed,
        (forall p q, List.In (p, q) es -> P p -> P q) ->
        (forall p, PackageTree.In p seen -> P p) ->
        let '(seen', _) := step es seen changed in
        forall p, PackageTree.In p seen' -> P p.
    Proof.
      intros P es; induction es as [| [p q] es IH]; intros seen changed Hes Hs;
        cbn; [exact Hs |].
      destruct (andb _ _) eqn:E; apply IH;
        try (intros p' q' Hin; apply Hes; right; exact Hin); [| exact Hs].
      apply Bool.andb_true_iff in E; destruct E as [Hp _].
      apply mem_tree in Hp.
      intros p' Hp'; apply in_add_tree in Hp'; destruct Hp' as [-> | Hp'];
        [exact (Hes p q (or_introl eq_refl) (Hs p Hp)) | exact (Hs p' Hp')].
    Qed.

    Lemma step_false : forall es seen changed,
        let '(seen', changed') := step es seen changed in
        changed' = false ->
        changed = false /\ seen' = seen /\
        (forall p q, List.In (p, q) es ->
         PackageTree.In p seen -> PackageTree.In q seen).
    Proof.
      intro es; induction es as [| [p q] es IH]; intros seen changed; cbn.
      - intros ->; split; [reflexivity | split; [reflexivity | intros _ _ []]].
      - destruct (andb _ _) eqn:E.
        { pose proof (step_true es (PackageTree.add q seen)) as Ht.
          destruct (step es (PackageTree.add q seen) true) as [seen' changed'].
          cbn in Ht |- *.
          intro H; congruence. }
        pose proof (IH seen changed) as IHchanged;
          destruct (step es seen changed) as [seen' changed'].
        cbn in IHchanged |- *; intro H;
          destruct (IHchanged H) as [Hchanged [Hf Hcl]].
        split; [exact Hchanged | split; [exact Hf |]].
        intros p' q' [Heq | Hin] Hp'; [| exact (Hcl p' q' Hin Hp')].
        injection Heq as <- <-.
        apply mem_tree in Hp'; rewrite Hp' in E; cbn in E.
        apply Bool.negb_false_iff, mem_tree in E; exact E.
    Qed.

    Lemma step_card : forall es seen changed,
        let '(seen', changed') := step es seen changed in
        PackageTree.cardinal seen <= PackageTree.cardinal seen' /\
        (changed = false -> changed' = true ->
         PackageTree.cardinal seen < PackageTree.cardinal seen').
    Proof.
      intro es; induction es as [| [p q] es IH]; intros seen changed; cbn.
      - split; [reflexivity | intros -> H; discriminate].
      - destruct (andb _ _) eqn:E; [| exact (IH seen changed)].
        apply Bool.andb_true_iff in E; destruct E as [_ Hq].
        apply Bool.negb_true_iff, mem_tree_false in Hq.
        pose proof (IH (PackageTree.add q seen) true) as IHq.
        destruct (step es (PackageTree.add q seen) true) as [seen' changed'].
        cbv beta iota in IHq |- *.
        destruct IHq as [Hle _].
        rewrite (PackageTreeProperties.add_cardinal_2 Hq) in Hle.
        split; [| intros _ _]; Lia.lia.
    Qed.

    Lemma nodup_tree : forall S, List.NoDup (PackageTree.elements S).
    Proof.
      intro S; pose proof (PackageTree.elements_spec2w S) as H.
      induction H as [| p ps Hp _ IH]; constructor; [| exact IH].
      intro Hin; apply Hp; apply SetoidList.In_InA; [exact eq_equivalence |].
      exact Hin.
    Qed.

    Lemma cardinal_within : forall (S' : PackageTree.t) S,
        (forall p, PackageTree.In p S' -> PackageSet.In p S) ->
        PackageTree.cardinal S' <= PackageSet.cardinal S.
    Proof.
      intros S' S H;
        rewrite PackageTree.cardinal_spec, PackageSet.cardinal_spec.
      apply List.NoDup_incl_length; [apply nodup_tree |].
      intros p Hp; apply in_elements_pkg, H, in_elements_tree; exact Hp.
    Qed.

    Lemma closeUnder_mono : forall fuel es seen p,
        PackageTree.In p seen -> PackageTree.In p (closeUnder fuel es seen).
    Proof.
      intro fuel; induction fuel as [| k IH]; intros es seen p Hp; cbn;
        [exact Hp |].
      pose proof (step_mono es seen false p Hp) as Hm.
      destruct (step es seen false) as [seen' changed]; cbn in Hm.
      destruct changed; [apply IH |]; exact Hm.
    Qed.

    Lemma closeUnder_sound : forall (P : Package.t -> Prop) fuel es seen,
        (forall p q, List.In (p, q) es -> P p -> P q) ->
        (forall p, PackageTree.In p seen -> P p) ->
        forall p, PackageTree.In p (closeUnder fuel es seen) -> P p.
    Proof.
      intros P fuel; induction fuel as [| k IH]; intros es seen Hes Hs; cbn;
        [exact Hs |].
      pose proof (step_sound P es seen false Hes Hs) as Hst.
      destruct (step es seen false) as [seen' changed]; cbn in Hst.
      destruct changed; [apply IH; assumption | exact Hst].
    Qed.

    Lemma closeUnder_closed : forall S fuel es seen,
        (forall p q, List.In (p, q) es -> PackageSet.In q S) ->
        (forall p, PackageTree.In p seen -> PackageSet.In p S) ->
        PackageSet.cardinal S < PackageTree.cardinal seen + fuel ->
        forall p q, List.In (p, q) es ->
        PackageTree.In p (closeUnder fuel es seen) ->
        PackageTree.In q (closeUnder fuel es seen).
    Proof.
      intros S fuel; induction fuel as [| k IH]; intros es seen Hes Hs Hc.
      - pose proof (cardinal_within seen S Hs); Lia.lia.
      - cbn.
        pose proof (step_sound (fun p => PackageSet.In p S) es seen false
                      (fun p q Hin _ => Hes p q Hin) Hs) as Hst.
        pose proof (step_card es seen false) as Hcard.
        pose proof (step_false es seen false) as Hf.
        destruct (step es seen false) as [seen' changed]; cbn in Hst, Hcard, Hf.
        destruct Hcard as [_ Hlt].
        destruct changed.
        + apply IH; [exact Hes | exact Hst |].
          specialize (Hlt eq_refl eq_refl); Lia.lia.
        + destruct (Hf eq_refl) as [_ [-> Hcl]]; exact Hcl.
    Qed.

    Lemma mem_queryWitnesses : forall S Q q,
        PackageTree.In q (queryWitnesses S Q) <->
        exists h, DependeeSet.In h Q /\ witness S h = Some q.
    Proof.
      intros S Q q; unfold queryWitnesses; rewrite DependeeSet.fold_spec.
      setoid_rewrite <- in_elements_hset.
      assert (H : forall hs acc,
          PackageTree.In q
            (List.fold_left
               (fun acc' h => match witness S h with
                              | Some q' => PackageTree.add q' acc'
                              | None => acc'
                              end) hs acc) <->
          PackageTree.In q acc \/ exists h, List.In h hs /\
            witness S h = Some q).
      { induction hs as [| h hs IH]; intro acc; cbn.
        - split; [tauto | intros [H | [_ [[] _]]]; exact H].
        - rewrite IH; destruct (witness S h) as [q' |] eqn:E.
          + rewrite in_add_tree; split.
            * intros [[Hq | H] | [h' [Hh' Hw]]].
              -- subst q'; right; exists h; split; [left; reflexivity | exact E].
              -- left; exact H.
              -- right; exists h'; split; [right; exact Hh' | exact Hw].
            * intros [H | [h' [[Hh | Hh'] Hw]]].
              -- left; right; exact H.
              -- subst h'; rewrite E in Hw; injection Hw as ->.
                 left; left; reflexivity.
              -- right; exists h'; split; [exact Hh' | exact Hw].
          + split.
            * intros [H | [h' [Hh' Hw]]]; [left; exact H |].
              right; exists h'; split; [right; exact Hh' | exact Hw].
            * intros [H | [h' [[Hh | Hh'] Hw]]].
              -- left; exact H.
              -- subst h'; rewrite E in Hw; discriminate.
              -- right; exists h'; split; [exact Hh' | exact Hw]. }
      rewrite H; pose proof (PackageTree.empty_spec (a := q)); split;
        [intros [? | ?]; tauto | intro; right; assumption].
    Qed.

    Lemma reached_in : forall dependees Q S p,
        Reached dependees Q S p -> PackageSet.In p S.
    Proof. intros dependees Q S p H; destruct H; assumption. Qed.

    Lemma witness_unique : forall S (n : N.t) (vs : VSet.t) (v : V.t) q,
        VersionUnique S -> PackageSet.In (n, v) S ->
        witness (treeOf S) (n, vs) = Some q -> q = (n, v).
    Proof.
      intros S n vs v q Hu Hv Hw; apply witness_some in Hw.
      destruct Hw as [v' [-> [_ Hv']]]; apply mem_treeOf in Hv'.
      rewrite (Hu n v' v Hv' Hv); reflexivity.
    Qed.
  End CheckProofs.

  Theorem check_spec : forall versions dependees Q S,
      check versions dependees Q S = None <->
      (forall (n : N.t) (v : V.t), PackageSet.In (n, v) S -> VSet.In v (versions n)) /\
      VersionUnique S /\
      (forall (n : N.t) (vs : VSet.t), DependeeSet.In (n, vs) Q ->
       exists v, VSet.In v vs /\ PackageSet.In (n, v) S) /\
      (forall p, PackageSet.In p S ->
       forall (n : N.t) (vs : VSet.t), DependeeSet.In (n, vs) (dependees p) ->
       exists v, VSet.In v vs /\ PackageSet.In (n, v) S) /\
      (forall p, PackageSet.In p S -> Reached dependees Q S p).
  Proof.
    intros versions dependees Q S; unfold check.
    set (S' := treeOf S).
    assert (Hsub : subsetFailure versions S = None <->
                   forall (n : N.t) (v : V.t), PackageSet.In (n, v) S ->
                   VSet.In v (versions n)).
    { unfold subsetFailure; rewrite find_none_iff; split.
      - intros H n v Hin; apply in_elements_pkg in Hin; specialize (H _ Hin).
        apply Bool.negb_false_iff, VSet.mem_spec in H; exact H.
      - intros H [n v] Hin; apply in_elements_pkg in Hin.
        apply Bool.negb_false_iff, VSet.mem_spec, H; exact Hin. }
    assert (Hroot : rootFailure S' Q = None <->
                    forall (n : N.t) (vs : VSet.t), DependeeSet.In (n, vs) Q ->
                    exists v, VSet.In v vs /\ PackageSet.In (n, v) S).
    { unfold rootFailure; rewrite find_none_iff; split.
      - intros H n vs Hin; apply in_elements_hset in Hin; specialize (H _ Hin).
        destruct (witness S' (n, vs)) as [q |] eqn:E; [| discriminate].
        apply witness_some in E; destruct E as [v [_ [Hv Ht]]].
        exists v; split; [exact Hv | apply mem_treeOf; exact Ht].
      - intros H [n vs] Hin; apply in_elements_hset in Hin.
        destruct (H n vs Hin) as [v [Hv HS]].
        apply mem_treeOf in HS; fold S' in HS.
        destruct (witness_met S' n vs v Hv HS) as [q ->]; reflexivity. }
    split.
    - destruct (subsetFailure versions S) eqn:Es; [discriminate |].
      destruct (adjacentFailure (PackageSet.elements S)) eqn:Eu;
        [discriminate |].
      fold S'; destruct (rootFailure S' Q) eqn:Er; [discriminate |].
      destruct (closureFailure S' dependees (PackageSet.elements S))
        as [[p h] | es] eqn:Ec; [discriminate |].
      destruct (List.find _ _) as [p |] eqn:Ef; [discriminate |].
      intros _.
      apply adjacentFailure_unique in Eu.
      destruct (closureFailure_inr _ _ _ _ Ec) as [Hc1 Hc2].
      split; [apply Hsub; reflexivity |]; split; [exact Eu |].
      split; [apply Hroot; reflexivity |]; split.
      + intros p Hp n vs Hd; apply in_elements_pkg in Hp.
        destruct (Hc1 p (n, vs) Hp Hd) as [q [Hw _]].
        apply witness_some in Hw; destruct Hw as [v [_ [Hv Ht]]].
        exists v; split; [exact Hv | apply mem_treeOf; exact Ht].
      + intros p Hp; rewrite find_none_iff in Ef.
        apply in_elements_pkg in Hp as Hp'; specialize (Ef p Hp').
        apply Bool.negb_false_iff, mem_tree in Ef.
        refine (closeUnder_sound (Reached dependees Q S) _ es _ _ _ p Ef).
        * intros p' q Hin Hr; destruct (Hc2 p' q Hin) as [[n vs] [Hd Hw]].
          apply witness_some in Hw; destruct Hw as [v [-> [Hv Ht]]].
          apply mem_treeOf in Ht.
          exact (reached_dependee dependees Q S p' n vs v Hr Hd Hv Ht).
        * intros p' Hp''; apply mem_queryWitnesses in Hp''.
          destruct Hp'' as [[n vs] [HQ Hw]].
          apply witness_some in Hw; destruct Hw as [v [-> [Hv Ht]]].
          apply mem_treeOf in Ht; exact (reached_query dependees Q S n vs v HQ Hv Ht).
    - intros [Hv [Hu [HQ [Hclo Hreach]]]].
      rewrite (proj2 Hsub Hv), (proj2 (adjacentFailure_unique S) Hu).
      fold S'; rewrite (proj2 Hroot HQ).
      destruct (closureFailure S' dependees (PackageSet.elements S))
        as [[p h] | es] eqn:Ec.
      + apply closureFailure_inl in Ec; destruct Ec as [Hp [Hd Hw]].
        destruct h as [n vs]; apply in_elements_pkg in Hp.
        destruct (Hclo p Hp n vs Hd) as [v [Hvs HS]].
        apply mem_treeOf in HS; destruct (witness_none S' n vs Hw v Hvs HS).
      + destruct (closureFailure_inr _ _ _ _ Ec) as [Hc1 Hc2].
        assert (Hes : forall p q, List.In (p, q) es -> PackageSet.In q S).
        { intros p q Hin; destruct (Hc2 p q Hin) as [[n vs] [_ Hw]].
          apply witness_some in Hw; destruct Hw as [v [-> [_ Ht]]].
          apply mem_treeOf; exact Ht. }
        assert (H0 : forall p, PackageTree.In p (queryWitnesses S' Q) ->
                     PackageSet.In p S).
        { intros p Hp; apply mem_queryWitnesses in Hp.
          destruct Hp as [[n vs] [_ Hw]]; apply witness_some in Hw.
          destruct Hw as [v [-> [_ Ht]]]; apply mem_treeOf; exact Ht. }
        set (seen := closeUnder _ es (queryWitnesses S' Q)).
        assert (Hcl : forall p q, List.In (p, q) es -> PackageTree.In p seen ->
                      PackageTree.In q seen).
        { apply (closeUnder_closed S); [exact Hes | exact H0 | Lia.lia]. }
        assert (Hall : forall p, Reached dependees Q S p ->
          PackageTree.In p seen).
        { intros p Hr; induction Hr as [n vs v HQn Hvs HS | p n vs v Hr IH Hd Hvs HS].
          - apply closeUnder_mono, mem_queryWitnesses.
            exists (n, vs); split; [exact HQn |].
            apply mem_treeOf in HS as Ht.
            destruct (witness_met S' n vs v Hvs Ht) as [q Hw].
            rewrite (witness_unique S n vs v q Hu HS Hw) in Hw; exact Hw.
          - destruct (Hc1 p (n, vs)) as [q [Hw Hin]];
              [apply in_elements_pkg; exact (reached_in _ _ _ _ Hr) | exact Hd |].
            rewrite (witness_unique S n vs v q Hu HS Hw) in Hin.
            exact (Hcl p (n, v) Hin IH). }
        destruct (List.find _ _) as [p |] eqn:Ef; [| reflexivity].
        apply List.find_some in Ef; destruct Ef as [Hp Hn].
        apply in_elements_pkg in Hp.
        apply Bool.negb_true_iff, mem_tree_false in Hn.
        destruct (Hn (Hall p (Hreach p Hp))).
  Qed.

  Theorem check_resolution : forall R D versions dependees Q S,
      (forall p h, PackageSet.In p R ->
       DependencyRel.In (p, h) D <-> DependeeSet.In h (dependees p)) ->
      (forall (n : N.t) (vs : VSet.t) (v : V.t), DependeeSet.In (n, vs) Q ->
       VSet.In v vs -> VSet.In v (versions n) -> PackageSet.In (n, v) R) ->
      (forall p (n : N.t) (vs : VSet.t) (v : V.t), PackageSet.In p R ->
       DependeeSet.In (n, vs) (dependees p) -> VSet.In v vs ->
       VSet.In v (versions n) -> PackageSet.In (n, v) R) ->
      check versions dependees Q S = None ->
      PackageSet.Subset S R /\
      (forall (n : N.t) (vs : VSet.t), DependeeSet.In (n, vs) Q ->
       exists v, VSet.In v vs /\ PackageSet.In (n, v) S) /\
      (forall r, PackageSet.In r S -> IsResolution (MkInst R D r) S).
  Proof.
    intros R D versions dependees Q S HD HQ Hstep Hc.
    apply check_spec in Hc; destruct Hc as [Hv [Hu [Hroot [Hclo Hreach]]]].
    assert (Hsub : PackageSet.Subset S R).
    { intros p Hp; specialize (Hreach p Hp); clear Hp.
      induction Hreach as [n vs v Hn Hvs HS | p n vs v _ IH Hd Hvs HS].
      - exact (HQ n vs v Hn Hvs (Hv n v HS)).
      - exact (Hstep p n vs v IH Hd Hvs (Hv n v HS)). }
    split; [exact Hsub |]; split; [exact Hroot |].
    intros r Hr; constructor; [exact Hsub | exact Hr | | exact Hu].
    intros p Hp n vs Hd; apply (HD p _ (Hsub p Hp)) in Hd.
    exact (Hclo p Hp n vs Hd).
  Qed.

  Theorem check_iff : forall I versions dependees S,
      (forall p h, PackageSet.In p (inst_real I) ->
       DependencyRel.In (p, h) (inst_deps I) <->
       DependeeSet.In h (dependees p)) ->
      (forall (n : N.t) (v : V.t), PackageSet.In (n, v) (inst_real I) ->
       VSet.In v (versions n)) ->
      (forall p (n : N.t) (vs : VSet.t) (v : V.t),
       PackageSet.In p (inst_real I) ->
       DependeeSet.In (n, vs) (dependees p) -> VSet.In v vs ->
       VSet.In v (versions n) -> PackageSet.In (n, v) (inst_real I)) ->
      PackageSet.In (inst_root I) (inst_real I) ->
      check versions dependees (rootQuery (inst_root I)) S = None <->
      IsResolution I S /\
      (forall p, PackageSet.In p S ->
       Reached dependees (rootQuery (inst_root I)) S p).
  Proof.
    intros [R D [n_r v_r]] versions dependees S HD HR Hstep Hr.
    cbn [inst_real inst_deps inst_root] in *.
    assert (Hq : forall (n : N.t) (vs : VSet.t),
               DependeeSet.In (n, vs) (rootQuery (n_r, v_r)) ->
               n = n_r /\ forall v, VSet.In v vs <-> v = v_r).
    { intros n vs H; cbn [rootQuery] in H; apply DependeeSet.singleton_spec in H.
      injection H as -> ->; split; [reflexivity |].
      intro v; apply VSet.singleton_spec. }
    split.
    - intro Hc; pose proof Hc as Hc'.
      apply check_spec in Hc'; destruct Hc' as [_ [_ [Hroot [_ Hreach]]]].
      apply (check_resolution R D) in Hc; [| exact HD | | exact Hstep].
      + destruct Hc as [_ [_ Hres]]; split; [| exact Hreach].
        apply Hres.
        destruct (Hroot n_r (VSet.singleton v_r)) as [v [Hv HS]];
          [apply DependeeSet.singleton_spec; reflexivity |].
        apply VSet.singleton_spec in Hv; subst v; exact HS.
      + intros n vs v Hn Hvs _; destruct (Hq n vs Hn) as [-> Hvs'].
        apply Hvs' in Hvs; subst v; exact Hr.
    - intros [[Hsub Hroot Hclo Hu] Hreach]; apply check_spec.
      split; [intros n v HS; exact (HR n v (Hsub _ HS)) |].
      split; [exact Hu |]; split.
      + intros n vs Hn; destruct (Hq n vs Hn) as [-> Hvs].
        exists v_r; split; [apply Hvs; reflexivity | exact Hroot].
      + split; [| exact Hreach].
        intros p Hp n vs Hd; apply (HD p _ (Hsub p Hp)) in Hd.
        exact (Hclo p Hp n vs Hd).
  Qed.

  Theorem check_agree : forall versions dependees versions' dependees' Q S,
      (forall (n : N.t) (v : V.t), PackageSet.In (n, v) S ->
       VSet.In v (versions' n) -> VSet.In v (versions n)) ->
      (forall p, PackageSet.In p S -> dependees' p = dependees p) ->
      check versions' dependees' Q S = None ->
      check versions dependees Q S = None.
  Proof.
    intros versions dependees versions' dependees' Q S HV HD Hc.
    apply check_spec in Hc; destruct Hc as [Hv [Hu [Hroot [Hclo Hreach]]]].
    apply check_spec.
    split; [intros n v HS; exact (HV n v HS (Hv n v HS)) |].
    split; [exact Hu |]; split; [exact Hroot |]; split.
    - intros p Hp n vs Hd; rewrite <- (HD p Hp) in Hd; exact (Hclo p Hp n vs Hd).
    - intros p Hp; specialize (Hreach p Hp); clear Hp.
      induction Hreach as [n vs v Hn Hvs HS | p n vs v Hr IH Hd Hvs HS].
      + exact (reached_query dependees Q S n vs v Hn Hvs HS).
      + rewrite (HD p (reached_in _ _ _ _ Hr)) in Hd.
        exact (reached_dependee dependees Q S p n vs v IH Hd Hvs HS).
  Qed.

  Corollary check_iff_sets : forall I S,
      check (versions (inst_real I)) (dependees (inst_deps I))
        (rootQuery (inst_root I)) S = None <->
      IsResolution I S /\
      (forall p, PackageSet.In p S ->
       Reached (dependees (inst_deps I)) (rootQuery (inst_root I)) S p).
  Proof.
    intros [R D [n_r v_r]] S; cbn [inst_real inst_deps inst_root].
    assert (HD : forall p h, PackageSet.In p R ->
                 DependencyRel.In (p, h) D <-> DependeeSet.In h (dependees D p))
      by (intros p h _; rewrite mem_dependees; reflexivity).
    assert (HR : forall (n : N.t) (v : V.t),
                 PackageSet.In (n, v) R -> VSet.In v (versions R n))
      by (intros n v H; apply mem_versions; exact H).
    assert (Hstep : forall p (n : N.t) (vs : VSet.t) (v : V.t),
      PackageSet.In p R ->
                    DependeeSet.In (n, vs) (dependees D p) -> VSet.In v vs ->
                    VSet.In v (versions R n) -> PackageSet.In (n, v) R)
      by (intros p n vs v _ _ _ H; apply mem_versions; exact H).
    split.
    - intro Hc; pose proof Hc as Hc'; apply check_spec in Hc'.
      destruct Hc' as [Hv [_ [Hroot _]]].
      destruct (Hroot n_r (VSet.singleton v_r)) as [v [Hvs HS]];
        [apply DependeeSet.singleton_spec; reflexivity |].
      apply VSet.singleton_spec in Hvs; subst v.
      refine (proj1 (check_iff (MkInst R D (n_r, v_r)) _ _ S HD HR Hstep _)
                Hc).
      apply mem_versions, Hv; exact HS.
    - intros [Hres Hreach].
      refine (proj2 (check_iff (MkInst R D (n_r, v_r)) _ _ S HD HR Hstep
                       (res_subset _ _ Hres _ (res_root_mem _ _ Hres)))
                _).
      split; [exact Hres | exact Hreach].
  Qed.

  Module Merge.
    Definition mergedVS (D : DependencyRel.t) (p : Package.t)
        (n : N.t) : VSet.t :=
      VSet.filter
        (fun v => DependencyRel.for_all
            (fun '(q, (n', vs')) =>
                      if Package.eq_dec q p
                      then if N.eq_dec n' n then VSet.mem v vs' else true
                      else true)
            D)
        (DependencyRel.fold (fun '(q, (n', vs')) acc =>
             if Package.eq_dec q p
             then if N.eq_dec n' n then VSet.union vs' acc else acc
             else acc)
           D VSet.empty).

    Module SOdv := SetOps DependencyElt V DependencyRel VSet.
    Lemma mergedVS_union_spec : forall D p n v,
        VSet.In v
          (DependencyRel.fold (fun '(q, (m, vs)) acc =>
               if Package.eq_dec q p
               then if N.eq_dec m n then VSet.union vs acc else acc
               else acc)
             D VSet.empty) <->
        exists vs, DependencyRel.In (p, (n, vs)) D /\ VSet.In v vs.
    Proof.
      intros D p n v.
      rewrite (SOdv.in_fold _
        (fun e => if Package.eq_dec (fst e) p
                  then if N.eq_dec (fst (snd e)) n
                       then snd (snd e) else VSet.empty
                  else VSet.empty)).
      2:{ intros [q [m vs]] acc v'; simpl; pose proof (SOdv.empty_in v').
          destruct (Package.eq_dec q p); [destruct (N.eq_dec m n) |];
            rewrite ?VSet.union_spec; tauto. }
      pose proof (SOdv.empty_in v) as E0; split.
      - intros [H | [[q [m vs]] [HeD He]]]; [tauto | simpl in He].
        destruct (Package.eq_dec q p) as [-> | _];
          [destruct (N.eq_dec m n) as [-> | _] |]; [| tauto | tauto].
        exists vs; split; assumption.
      - intros [vs [HD Hv]].
        right; exists (p, (n, vs)); simpl; rewrite !dec_refl; auto.
    Qed.

    Lemma mem_mergedVS : forall D p n v,
        VSet.In v (mergedVS D p n) <->
        (exists vs, DependencyRel.In (p, (n, vs)) D) /\
        (forall vs, DependencyRel.In (p, (n, vs)) D -> VSet.In v vs).
    Proof.
      intros D p n v; unfold mergedVS.
      rewrite VSet.filter_spec'.
      rewrite mergedVS_union_spec.
      rewrite DependencyRel.for_all_spec'.
      split.
      - intros [[vs [HD Hv]] Hall].
        split; [exists vs; exact HD |].
        intros vs' HD'.
        specialize (Hall _ HD'); simpl in Hall; rewrite !dec_refl in Hall.
        apply VSet.mem_spec; exact Hall.
      - intros [[vs0 H0] Hall].
        split.
        + exists vs0; split; [exact H0 | apply Hall; exact H0].
        + intros [q [m vs]] He; simpl.
          destruct (Package.eq_dec q p) as [-> | NE]; [| reflexivity].
          destruct (N.eq_dec m n) as [-> | NE]; [| reflexivity].
          apply VSet.mem_spec; apply Hall; exact He.
    Qed.

    Definition merge (D : DependencyRel.t) : DependencyRel.t :=
      DependencyRel.fold (fun '(p, (n, _)) acc =>
          DependencyRel.add (p, (n, mergedVS D p n)) acc)
        D DependencyRel.empty.

    Module SOdd :=
      SetOps DependencyElt DependencyElt DependencyRel DependencyRel.
    Lemma mem_merge : forall D p n vs,
        DependencyRel.In (p, (n, vs)) (merge D) <->
        (exists vs0, DependencyRel.In (p, (n, vs0)) D) /\ vs = mergedVS D p n.
    Proof.
      intros D p n vs; unfold merge.
      rewrite (SOdd.in_fold _
        (fun e => DependencyRel.singleton
                    (fst e, (fst (snd e), mergedVS D (fst e) (fst (snd e)))))).
      2:{ intros [q [m vs']] acc y; simpl.
          rewrite SOdd.add_in, SOdd.singleton_in; tauto. }
      split.
      - intros [H | [e [HeD He]]].
        + exfalso; exact (SOdd.empty_in _ H).
        + destruct e as [q [m vs']]; rewrite SOdd.singleton_in in He;
            simpl in He.
          injection He as -> -> ->.
          split; [exists vs'; exact HeD | reflexivity].
      - intros [[vs0 H0] ->].
        right; exists (p, (n, vs0)); split; [exact H0 | simpl].
        rewrite SOdd.singleton_in; reflexivity.
    Qed.

    Theorem merge_functionalInName : forall D, FunctionalInName (merge D).
    Proof.
      intros D p n vs1 vs2 H1 H2.
      apply mem_merge in H1; apply mem_merge in H2.
      destruct H1 as [_ ->]; destruct H2 as [_ ->]; reflexivity.
    Qed.

    Lemma merge_fin : forall D, FunctionalInName D -> merge D = D.
    Proof.
      intros D Hfn; apply DependencyRel.ext; intros [p [n vs]].
      rewrite mem_merge; split.
      - intros [[vs0 H0] ->].
        replace (mergedVS D p n) with vs0; [exact H0 |].
        apply VSet.ext; intro v; rewrite mem_mergedVS; split.
        + intro Hv; split; [exists vs0; exact H0 |].
          intros vs' H'; rewrite <- (Hfn _ _ _ _ H0 H'); exact Hv.
        + intros [_ Hall]; exact (Hall _ H0).
      - intro H; split; [exists vs; exact H |].
        apply VSet.ext; intro v; rewrite mem_mergedVS; split.
        + intro Hv; split; [exists vs; exact H |].
          intros vs' H'; rewrite <- (Hfn _ _ _ _ H H'); exact Hv.
        + intros [_ Hall]; exact (Hall _ H).
    Qed.

    Theorem merge_resolution_iff : forall I S,
        IsResolution
          {| inst_real := inst_real I
           ; inst_deps := merge (inst_deps I)
           ; inst_root := inst_root I |} S <->
        IsResolution I S.
    Proof.
      intros [R D r] S; cbn [inst_real inst_deps inst_root].
      split; intros [Hsub Hroot Hdep Huniq]; constructor;
        try assumption.
      - intros p Hp m vs HD.
        destruct (Hdep p Hp m (mergedVS D p m)) as [v [Hv HvS]].
        + apply mem_merge; split; [exists vs; exact HD | reflexivity].
        + apply mem_mergedVS in Hv; destruct Hv as [_ Hall].
          exists v; split; [apply Hall; exact HD | exact HvS].
      - intros p Hp m vs Hmem.
        apply mem_merge in Hmem; destruct Hmem as [[vs0 H0] ->].
        destruct (Hdep p Hp m vs0 H0) as [v [Hv HvS]].
        exists v; split; [| exact HvS].
        apply mem_mergedVS; split; [exists vs0; exact H0 |].
        intros vs' HD'.
        destruct (Hdep p Hp m vs' HD') as [v' [Hv' Hv'S]].
        assert (v = v') as -> by (apply (Huniq m); assumption).
        exact Hv'.
    Qed.
  End Merge.

  Module AsCalculus <: Signatures.CoreCalculus.
    Definition Inst := Inst.
    Definition Resolution := PackageSet.t.
    Definition IsResolution := IsResolution.
    Definition FunctionalInName (I : Inst) : Prop :=
      FunctionalInName (inst_deps I).
    Definition merge (I : Inst) : Inst :=
      MkInst (inst_real I) (Merge.merge (inst_deps I)) (inst_root I).
    Definition merge_functionalInName (I : Inst) :
        FunctionalInName (merge I) :=
      Merge.merge_functionalInName (inst_deps I).
    Definition merge_resolution_iff (I : Inst) (S : Resolution) :
        IsResolution (merge I) S <-> IsResolution I S :=
      Merge.merge_resolution_iff I S.
  End AsCalculus.
End Core.
