From Stdlib Require Import MSets.
From PackageCalculus Require Import Prelude Core.
From PackageCalculus Require Signatures.

Create HintDb cmp_virt.
Create Rewrite HintDb cmp_virt.

Module Virtual (N V : UsualOrderedType).
  Module Source := Core N V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Inductive VTop : Type :=
  | VTVal (v : V.t)
  | VTTop.

  Module VFacts := UOTCompareFacts V.
  #[local] Hint Rewrite VFacts.compare_eq_iff : cmp_virt.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_virt.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_virt.

  Module ProvidedVersionComp <: ComparableType.
    Definition t := VTop.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | VTVal v1, VTVal v2 => V.compare v1 v2
      | VTVal _, VTTop => Lt
      | VTTop, VTVal _ => Gt
      | VTTop, VTTop => Eq
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_virt. Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_virt. Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_virt. Qed.
  End ProvidedVersionComp.
  Module ProvidedVersionOT := UOTFromCompare ProvidedVersionComp.

  Module Provided := PairUOT N ProvidedVersionOT.
  Module ProvidesElt := PairUOT Package Provided.
  Module ProvidesRel := FSetUOT ProvidesElt.

  Definition MemTop (v : VTop) (vs : VSet.t) : Prop :=
    match v with
    | VTTop => True
    | VTVal v' => VSet.In v' vs
    end.

  Definition memTopb (v : VTop) (vs : VSet.t) : bool :=
    match v with
    | VTTop => true
    | VTVal v' => VSet.mem v' vs
    end.

  Lemma memTopb_iff : forall v vs, memTopb v vs = true <-> MemTop v vs.
  Proof.
    intros [v' |] vs; simpl.
    - apply VSet.mem_spec.
    - split; [intros _; exact I | reflexivity].
  Qed.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : Source.DependencyRel.t
    ; inst_prov : ProvidesRel.t
    ; inst_root : Package.t }.

  (* Each dependency is met on its own: one package's dependencies on one
     name may be met by different providers. *)
  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_virtual_dep_closure :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (vs : VSet.t),
          Source.DependencyRel.In (p, (n, vs)) (inst_deps I) ->
          (exists v, VSet.In v vs /\ PackageSet.In (n, v) S) \/
          (exists m w, PackageSet.In (m, w) S /\
             exists v, MemTop v vs /\
               ProvidesRel.In ((m, w), (n, v)) (inst_prov I))
    ; res_version_unique : Source.VersionUnique S }.

  Module Reduction.

    Module SelectorName := Source.Dependee.
    Module SelectorNameFacts := UOTCompareFacts SelectorName.
    Module NFacts := UOTCompareFacts N.
    #[local] Hint Rewrite SelectorNameFacts.compare_eq_iff
      NFacts.compare_eq_iff : cmp_virt.
    #[local] Hint Extern 1 =>
      cmp_by SelectorNameFacts.compare_antisym : cmp_virt.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_virt.
    #[local] Hint Extern 1 =>
      cmp_by SelectorNameFacts.compare_lt_trans : cmp_virt.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_virt.

    (* A selector is keyed by the dependency (n, vs) alone, so every
       package with that dependency shares it. *)
    Module ReducedN.
      Inductive name : Type :=
      | Orig (n : N.t)
      | Selector (n : N.t) (vs : VSet.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, Selector _ _ => Lt
        | Selector _ _, Orig _ => Gt
        | Selector n1 vs1, Selector n2 vs2 =>
            SelectorName.compare (n1, vs1) (n2, vs2)
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_virt. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_virt. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_virt. Qed.
    End ReducedN.

    Module ProviderVersion := PairUOT Package ProvidedVersionOT.
    Module ProviderVersionFacts := UOTCompareFacts ProviderVersion.
    #[local] Hint Rewrite ProviderVersionFacts.compare_eq_iff : cmp_virt.
    #[local] Hint Extern 1 =>
      cmp_by ProviderVersionFacts.compare_antisym : cmp_virt.
    #[local] Hint Extern 1 =>
      cmp_by ProviderVersionFacts.compare_lt_trans : cmp_virt.

    Module ReducedV.
      Inductive version : Type :=
      | Orig (v : V.t)
      | Provider (m : N.t) (w : V.t) (v : VTop).
      Definition t := version.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig v1, Orig v2 => V.compare v1 v2
        | Orig _, Provider _ _ _ => Lt
        | Provider _ _ _, Orig _ => Gt
        | Provider n1 w1 v1, Provider n2 w2 v2 =>
            ProviderVersion.compare ((n1, w1), v1) ((n2, w2), v2)
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_virt. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_virt. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_virt. Qed.
    End ReducedV.

    Module ReducedN_OT := UOTFromCompare ReducedN.
    Module ReducedV_OT := UOTFromCompare ReducedV.
    Module Reduced := Core ReducedN_OT ReducedV_OT.

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
      let '(n, v) := p in (ReducedN.Orig n, ReducedV.Orig v).

    Module SOsp := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition embedSet (S : PackageSet.t) : Reduced.PackageSet.t :=
      SOsp.map embedPkg S.

    Module SOvv := SetOps V ReducedV_OT VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvv.map ReducedV.Orig vs.

    Definition Prov
        (Pi : ProvidesRel.t) (n : N.t) (vs : VSet.t) : Prop :=
      exists q v, ProvidesRel.In (q, (n, v)) Pi /\ MemTop v vs.

    Module NEqb := UOTEqb N.

    Definition provb
        (Pi : ProvidesRel.t) (n : N.t) (vs : VSet.t) : bool :=
      ProvidesRel.exists_ (fun '(_, (n', v)) =>
          andb (NEqb.eqb n' n) (memTopb v vs))
        Pi.

    Lemma provb_iff : forall Pi n vs,
        provb Pi n vs = true <-> Prov Pi n vs.
    Proof.
      intros Pi n vs; unfold provb, Prov.
      rewrite ProvidesRel.exists_spec'.
      unfold ProvidesRel.Exists; split.
      - intros [t [Ht Hb]]; destruct t as [q [n' v]]; cbn beta iota in Hb.
        apply andb_prop in Hb; destruct Hb as [He Hm].
        apply NEqb.eqb_true_iff in He as ->.
        exists q, v; split; [exact Ht | apply memTopb_iff; exact Hm].
      - intros [q [v [Hin Hm]]].
        exists (q, (n, v)); split; [exact Hin | cbn beta iota].
        rewrite NEqb.eqb_refl; cbn [andb]; apply memTopb_iff; exact Hm.
    Qed.

    Module SOpp :=
      SetOps ProvidesElt Reduced.Package ProvidesRel Reduced.PackageSet.
    Definition realProviderBlock (Pi : ProvidesRel.t) (n : N.t)
        (vs : VSet.t) : Reduced.PackageSet.t :=
      SOpp.filterMap (fun '((m, w), (n', v)) =>
          if andb (NEqb.eqb n' n) (memTopb v vs)
          then Some (ReducedN.Selector n vs, ReducedV.Provider m w v)
          else None)
        Pi.

    Lemma mem_realProviderBlock :
      forall Pi (n : N.t) (vs : VSet.t) q,
        Reduced.PackageSet.In q (realProviderBlock Pi n vs) <->
        exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\ MemTop v vs /\
          q = (ReducedN.Selector n vs, ReducedV.Provider m w v).
    Proof.
      intros Pi n vs q; unfold realProviderBlock.
      rewrite SOpp.mem_filterMap.
      split.
      - intros [[[m w] [m0 v]] [Ht Hq]]; cbn [fst snd] in Hq.
        apply if_some_iff in Hq; destruct Hq as [Hc <-].
        rewrite Bool.andb_true_iff, NEqb.eqb_true_iff, memTopb_iff in Hc.
        destruct Hc as [-> Hm]; exists m, w, v; auto.
      - intros (m & w & v & Hin & Hm & ->).
        exists ((m, w), (n, v)); split; [exact Hin | cbn [fst snd]].
        apply if_some_iff; rewrite Bool.andb_true_iff, NEqb.eqb_true_iff,
          memTopb_iff; auto.
    Qed.

    Module SOvp := SetOps V Reduced.Package VSet Reduced.PackageSet.
    Definition realDirectBlock (R : PackageSet.t) (n : N.t) (vs : VSet.t) :
        Reduced.PackageSet.t :=
      SOvp.filterMap (fun u =>
          if PackageSet.mem (n, u) R
          then Some (ReducedN.Selector n vs, ReducedV.Orig u)
          else None)
        vs.

    Lemma mem_realDirectBlock :
      forall R (n : N.t) (vs : VSet.t) q,
        Reduced.PackageSet.In q (realDirectBlock R n vs) <->
        exists u, VSet.In u vs /\ PackageSet.In (n, u) R /\
          q = (ReducedN.Selector n vs, ReducedV.Orig u).
    Proof.
      intros R n vs q; unfold realDirectBlock.
      rewrite SOvp.mem_filterMap_if; cbn beta.
      setoid_rewrite PackageSet.mem_spec; reflexivity.
    Qed.

    Module SOdp :=
      SetOps Source.DependencyElt Reduced.Package Source.DependencyRel
      Reduced.PackageSet.
    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (inst_real I))
        (Reduced.PackageSet.union
           (SOdp.unionMap (fun '(_, (n, vs)) =>
                realProviderBlock (inst_prov I) n vs)
              (inst_deps I))
           (SOdp.unionMap (fun '(_, (n, vs)) =>
                if provb (inst_prov I) n vs
                then realDirectBlock (inst_real I) n vs
                else Reduced.PackageSet.empty)
              (inst_deps I))).

    Inductive RealSpec (R : PackageSet.t) (D : Source.DependencyRel.t)
        (Pi : ProvidesRel.t)
        : Reduced.Package.t -> Prop :=
    | RealOrig : forall n v,
        PackageSet.In (n, v) R ->
          RealSpec R D Pi (ReducedN.Orig n, ReducedV.Orig v)
    | RealProvider : forall p n vs m w v,
        Source.DependencyRel.In (p, (n, vs)) D ->
          ProvidesRel.In ((m, w), (n, v)) Pi ->
        MemTop v vs ->
        RealSpec R D Pi (ReducedN.Selector n vs, ReducedV.Provider m w v)
    | RealDirect : forall p n vs u,
        Source.DependencyRel.In (p, (n, vs)) D -> Prov Pi n vs ->
          VSet.In u vs ->
        PackageSet.In (n, u) R ->
        RealSpec R D Pi (ReducedN.Selector n vs, ReducedV.Orig u).

    Lemma mem_reduceReal : forall I q,
        Reduced.PackageSet.In q (reduceReal I) <->
        RealSpec (inst_real I) (inst_deps I) (inst_prov I) q.
    Proof.
      intros I q; unfold reduceReal, embedSet.
      rewrite !Reduced.PackageSet.union_spec, SOsp.mem_map, !SOdp.mem_unionMap.
      split.
      - intros [([n v] & HR & ->) | [([p [n vs]] & HD & He)
                                   | ([p [n vs]] & HD & He)]].
        + exact (RealOrig _ _ _ n v HR).
        + cbn beta iota in He; apply mem_realProviderBlock in He.
          mem_destruct; eapply RealProvider; eassumption.
        + cbn beta iota in He; apply SOdp.in_if_empty in He.
          destruct He as [Hb He]; apply provb_iff in Hb.
          apply mem_realDirectBlock in He; mem_destruct.
          eapply RealDirect; eassumption.
      - destruct 1 as [n v HR | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR].
        + left; exists (n, v); auto.
        + right; left; exists (p, (n, vs)); split; [exact HD | cbn beta iota].
          apply mem_realProviderBlock; exists m, w, v; auto.
        + right; right; exists (p, (n, vs)); split; [exact HD | cbn beta iota].
          apply SOdp.in_if_empty; rewrite provb_iff.
          split; [exact Hb | apply mem_realDirectBlock; exists u; auto].
    Qed.

    Module SOpv := SetOps ProvidesElt ReducedV_OT ProvidesRel Reduced.VSet.
    Definition selectorVersions (R : PackageSet.t) (Pi : ProvidesRel.t)
        (n : N.t) (vs : VSet.t) : Reduced.VSet.t :=
      Reduced.VSet.union
        (SOpv.filterMap (fun '((m, w), (n', v)) =>
             if andb (NEqb.eqb n' n) (memTopb v vs)
             then Some (ReducedV.Provider m w v)
             else None)
           Pi)
        (SOvv.filterMap (fun u =>
             if PackageSet.mem (n, u) R
             then Some (ReducedV.Orig u)
             else None)
           vs).

    Lemma mem_selectorVersions : forall R Pi n vs u',
        Reduced.VSet.In u' (selectorVersions R Pi n vs) <->
        (exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\ MemTop v vs /\
           u' = ReducedV.Provider m w v) \/
        (exists u,
           VSet.In u vs /\ PackageSet.In (n, u) R /\ u' = ReducedV.Orig u).
    Proof.
      intros R Pi n vs u'; unfold selectorVersions.
      rewrite Reduced.VSet.union_spec, SOpv.mem_filterMap,
        SOvv.mem_filterMap_if.
      cbn beta; setoid_rewrite PackageSet.mem_spec; apply or_iff_compat_r.
      split.
      - intros [[[m w] [n' v]] [Ht Hu']]; cbn [fst snd] in Hu'.
        apply if_some_iff in Hu'; destruct Hu' as [Hc <-].
        rewrite Bool.andb_true_iff, NEqb.eqb_true_iff, memTopb_iff in Hc.
        destruct Hc as [-> Hm]; exists m, w, v; auto.
      - intros (m & w & v & Hin & Hm & ->).
        exists ((m, w), (n, v)); split; [exact Hin | cbn [fst snd]].
        apply if_some_iff; rewrite Bool.andb_true_iff, NEqb.eqb_true_iff,
          memTopb_iff; auto.
    Qed.

    Module SOpd :=
      SetOps ProvidesElt Reduced.DependencyElt ProvidesRel
      Reduced.DependencyRel.
    Definition depsProviderBlock (Pi : ProvidesRel.t) (n : N.t)
        (vs : VSet.t) : Reduced.DependencyRel.t :=
      SOpd.filterMap (fun '((m, w), (n', v)) =>
          if andb (NEqb.eqb n' n) (memTopb v vs)
          then Some ((ReducedN.Selector n vs, ReducedV.Provider m w v),
                     (ReducedN.Orig m,
                      Reduced.VSet.singleton (ReducedV.Orig w)))
          else None)
        Pi.

    Lemma mem_depsProviderBlock :
      forall Pi (n : N.t) (vs : VSet.t) y,
        Reduced.DependencyRel.In y (depsProviderBlock Pi n vs) <->
        exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\ MemTop v vs /\
          y = ((ReducedN.Selector n vs, ReducedV.Provider m w v),
               (ReducedN.Orig m, Reduced.VSet.singleton (ReducedV.Orig w))).
    Proof.
      intros Pi n vs y; unfold depsProviderBlock.
      rewrite SOpd.mem_filterMap.
      split.
      - intros [[[m w] [m0 v]] [Ht Hy]]; cbn [fst snd] in Hy.
        apply if_some_iff in Hy; destruct Hy as [Hc <-].
        rewrite Bool.andb_true_iff, NEqb.eqb_true_iff, memTopb_iff in Hc.
        destruct Hc as [-> Hm]; exists m, w, v; auto.
      - intros (m & w & v & Hin & Hm & ->).
        exists ((m, w), (n, v)); split; [exact Hin | cbn [fst snd]].
        apply if_some_iff; rewrite Bool.andb_true_iff, NEqb.eqb_true_iff,
          memTopb_iff; auto.
    Qed.

    Module SOvd := SetOps V Reduced.DependencyElt VSet Reduced.DependencyRel.
    Definition depsDirectBlock (R : PackageSet.t) (n : N.t) (vs : VSet.t) :
        Reduced.DependencyRel.t :=
      SOvd.filterMap (fun u =>
          if PackageSet.mem (n, u) R
          then Some ((ReducedN.Selector n vs, ReducedV.Orig u),
                     (ReducedN.Orig n,
                      Reduced.VSet.singleton (ReducedV.Orig u)))
          else None)
        vs.

    Lemma mem_depsDirectBlock :
      forall R (n : N.t) (vs : VSet.t) y,
        Reduced.DependencyRel.In y (depsDirectBlock R n vs) <->
        exists u, VSet.In u vs /\ PackageSet.In (n, u) R /\
          y = ((ReducedN.Selector n vs, ReducedV.Orig u),
               (ReducedN.Orig n, Reduced.VSet.singleton (ReducedV.Orig u))).
    Proof.
      intros R n vs y; unfold depsDirectBlock.
      rewrite SOvd.mem_filterMap_if; cbn beta.
      setoid_rewrite PackageSet.mem_spec; reflexivity.
    Qed.

    Module SOdd :=
      SetOps Source.DependencyElt Reduced.DependencyElt Source.DependencyRel
      Reduced.DependencyRel.
    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union
        (SOdd.filterMap (fun '(p, (n, vs)) =>
             if provb (inst_prov I) n vs then None
             else Some (embedPkg p, (ReducedN.Orig n, embedVS vs)))
           (inst_deps I))
        (Reduced.DependencyRel.union
           (SOdd.filterMap (fun '(p, (n, vs)) =>
                if provb (inst_prov I) n vs
                then Some (embedPkg p,
                           (ReducedN.Selector n vs,
                            selectorVersions (inst_real I) (inst_prov I) n vs))
                else None)
              (inst_deps I))
           (Reduced.DependencyRel.union
              (SOdd.unionMap (fun '(_, (n, vs)) =>
                   depsProviderBlock (inst_prov I) n vs)
                 (inst_deps I))
              (SOdd.unionMap (fun '(_, (n, vs)) =>
                   if provb (inst_prov I) n vs
                   then depsDirectBlock (inst_real I) n vs
                   else Reduced.DependencyRel.empty)
                 (inst_deps I)))).

    (* Embedded packages are written as pairs of constructors so that
       inversion can tell the four kinds of edge apart by their source. *)
    Inductive DepsSpec (R : PackageSet.t) (D : Source.DependencyRel.t)
        (Pi : ProvidesRel.t)
        : Reduced.DependencyElt.t -> Prop :=
    | DepsOrig : forall n' v n vs,
        Source.DependencyRel.In ((n', v), (n, vs)) D -> ~ Prov Pi n vs ->
        DepsSpec R D Pi
          ((ReducedN.Orig n', ReducedV.Orig v), (ReducedN.Orig n, embedVS vs))
    | DepsSelector : forall n' v n vs,
        Source.DependencyRel.In ((n', v), (n, vs)) D -> Prov Pi n vs ->
        DepsSpec R D Pi
          ((ReducedN.Orig n', ReducedV.Orig v),
           (ReducedN.Selector n vs, selectorVersions R Pi n vs))
    | DepsProvider : forall p n vs m w v,
        Source.DependencyRel.In (p, (n, vs)) D ->
          ProvidesRel.In ((m, w), (n, v)) Pi ->
        MemTop v vs ->
        DepsSpec R D Pi
          ((ReducedN.Selector n vs, ReducedV.Provider m w v),
           (ReducedN.Orig m, Reduced.VSet.singleton (ReducedV.Orig w)))
    | DepsDirect : forall p n vs u,
        Source.DependencyRel.In (p, (n, vs)) D -> Prov Pi n vs ->
          VSet.In u vs ->
        PackageSet.In (n, u) R ->
        DepsSpec R D Pi
          ((ReducedN.Selector n vs, ReducedV.Orig u),
           (ReducedN.Orig n, Reduced.VSet.singleton (ReducedV.Orig u))).

    Lemma mem_reduceDeps : forall I y,
        Reduced.DependencyRel.In y (reduceDeps I) <->
        DepsSpec (inst_real I) (inst_deps I) (inst_prov I) y.
    Proof.
      intros I y; unfold reduceDeps.
      rewrite !Reduced.DependencyRel.union_spec, !SOdd.mem_filterMap,
        !SOdd.mem_unionMap.
      split.
      - intros [([[n' v] [n vs]] & HD & He)
               | [([[n' v] [n vs]] & HD & He)
                 | [([p [n vs]] & HD & He) | ([p [n vs]] & HD & He)]]];
          cbn beta iota in He.
        + destruct (provb (inst_prov I) n vs) eqn:Hb; [discriminate |].
          injection He as <-; apply DepsOrig; [exact HD |].
          rewrite <- provb_iff, Hb; discriminate.
        + destruct (provb (inst_prov I) n vs) eqn:Hb; [| discriminate].
          injection He as <-; apply provb_iff in Hb.
          apply DepsSelector; assumption.
        + apply mem_depsProviderBlock in He; mem_destruct.
          eapply DepsProvider; eassumption.
        + apply SOdd.in_if_empty in He; destruct He as [Hb He].
          apply provb_iff in Hb; apply mem_depsDirectBlock in He.
          mem_destruct; eapply DepsDirect; eassumption.
      - destruct 1 as [n' v n vs HD Hb | n' v n vs HD Hb
                      | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR].
        + left; exists ((n', v), (n, vs)); split; [exact HD | cbn beta iota].
          destruct (provb (inst_prov I) n vs) eqn:Hb'; [| reflexivity].
          apply provb_iff in Hb'; contradiction.
        + right; left; exists ((n', v), (n, vs)).
          split; [exact HD | cbn beta iota].
          apply provb_iff in Hb; rewrite Hb; reflexivity.
        + right; right; left; exists (p, (n, vs)).
          split; [exact HD | cbn beta iota].
          apply mem_depsProviderBlock; exists m, w, v; auto.
        + right; right; right; exists (p, (n, vs)).
          split; [exact HD | cbn beta iota].
          apply SOdd.in_if_empty; rewrite provb_iff.
          split; [exact Hb | apply mem_depsDirectBlock; exists u; auto].
    Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedPkg (inst_root I)).

    Definition tryInvPkg (p' : Reduced.Package.t) : option Package.t :=
      match p' with
      | (ReducedN.Orig n, ReducedV.Orig v) => Some (n, v)
      | _ => None
      end.

    Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
    Proof. intros [n v]; reflexivity. Qed.

    Lemma tryInvPkg_some : forall (p' : Reduced.Package.t) (p : Package.t),
        tryInvPkg p' = Some p -> embedPkg p = p'.
    Proof.
      intros [n' v'] p H; destruct n', v'; cbn [tryInvPkg] in H;
        try discriminate.
      injection H as <-; reflexivity.
    Qed.

    Module SOtp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.
    Lemma embedPkg_injective : forall p q : Package.t,
        embedPkg p = embedPkg q -> p = q.
    Proof. exact (SOtp.emb_injective tryInvPkg embedPkg tryInvPkg_embed). Qed.

    Definition virtualResolution (S : Reduced.PackageSet.t) : PackageSet.t :=
      SOtp.filterMap tryInvPkg S.

    Lemma mem_virtualResolution :
        forall (S : Reduced.PackageSet.t) (p : Package.t),
        PackageSet.In p (virtualResolution S) <->
          Reduced.PackageSet.In (embedPkg p) S.
    Proof.
      unfold virtualResolution.
      exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Lemma embedPkg_mem_real : forall (p : Package.t) I,
        Reduced.PackageSet.In (embedPkg p) (reduceReal I) ->
          PackageSet.In p (inst_real I).
    Proof.
      intros [n v] I H; apply mem_reduceReal in H.
      cbn [embedPkg] in H; inversion H; assumption.
    Qed.

    Theorem virtual_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (virtualResolution S).
    Proof.
      intros I S [Hsub Hroot Hdep Huniq].
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      constructor.
      - intros p Hp; apply mem_virtualResolution in Hp.
        exact (embedPkg_mem_real _ _ (Hsub _ Hp)).
      - apply mem_virtualResolution; exact Hroot.
      - intros [n' v'] Hp n vs HD.
        apply mem_virtualResolution in Hp.
        destruct (provb (inst_prov I) n vs) eqn:Hb.
        + apply provb_iff in Hb.
          assert (Hd2 : Reduced.DependencyRel.In
              (embedPkg (n', v'),
               (ReducedN.Selector n vs,
                selectorVersions (inst_real I) (inst_prov I) n vs))
              (reduceDeps I))
            by (apply mem_reduceDeps; apply DepsSelector; assumption).
          destruct (Hdep _ Hp _ _ Hd2) as [u' [Hu' Hu'S]].
          apply mem_selectorVersions in Hu'.
          destruct Hu' as [[m [w [v [HP [Hm Hu']]]]] | [u [Hu [HuR Hu']]]].
          * subst u'; right.
            assert (Hd3 : Reduced.DependencyRel.In
                ((ReducedN.Selector n vs, ReducedV.Provider m w v),
                 (ReducedN.Orig m, Reduced.VSet.singleton (ReducedV.Orig w)))
                (reduceDeps I))
              by (apply mem_reduceDeps; eapply DepsProvider; eassumption).
            destruct (Hdep _ Hu'S _ _ Hd3) as [w' [Hw HwS]].
            apply Reduced.VSet.singleton_spec in Hw; rewrite Hw in HwS.
            exists m, w.
            split; [apply mem_virtualResolution; exact HwS |].
            exists v; split; assumption.
          * subst u'.
            assert (Hd4 : Reduced.DependencyRel.In
                ((ReducedN.Selector n vs, ReducedV.Orig u),
                 (ReducedN.Orig n, Reduced.VSet.singleton (ReducedV.Orig u)))
                (reduceDeps I))
              by (apply mem_reduceDeps; eapply DepsDirect; eassumption).
            destruct (Hdep _ Hu'S _ _ Hd4) as [w [Hw HwS]].
            apply Reduced.VSet.singleton_spec in Hw; rewrite Hw in HwS.
            left; exists u; split;
              [exact Hu | apply mem_virtualResolution; exact HwS].
        + assert (Hd1 : Reduced.DependencyRel.In
              (embedPkg (n', v'), (ReducedN.Orig n, embedVS vs))
              (reduceDeps I)).
          { apply mem_reduceDeps; apply DepsOrig; [exact HD |].
            rewrite <- provb_iff, Hb; discriminate. }
          destruct (Hdep _ Hp _ _ Hd1) as [w [Hw HwS]].
          unfold embedVS in Hw; apply SOvv.mem_map in Hw;
            destruct Hw as [u [Hu ->]].
          left; exists u; split;
            [exact Hu | apply mem_virtualResolution; exact HwS].
      - intros n v v' Hv Hv'.
        apply mem_virtualResolution in Hv; apply mem_virtualResolution in Hv'.
        assert (H := Huniq (ReducedN.Orig n)
                       (ReducedV.Orig v) (ReducedV.Orig v') Hv Hv').
        injection H as H; exact H.
    Qed.

    Definition candidateProvides (S_Pi : PackageSet.t) (Pi : ProvidesRel.t)
        (n : N.t) (vs : VSet.t) : ProvidesRel.t :=
      ProvidesRel.filter (fun '(q, (n', v)) =>
          andb (PackageSet.mem q S_Pi)
            (andb (NEqb.eqb n' n) (memTopb v vs)))
        Pi.

    Lemma mem_candidateProvides :
      forall S_Pi Pi (n : N.t) vs (q : Package.t) (n' : N.t) (v : VTop),
        ProvidesRel.In (q, (n', v)) (candidateProvides S_Pi Pi n vs) <->
        ProvidesRel.In (q, (n', v)) Pi /\ PackageSet.In q S_Pi /\ n' = n /\
          MemTop v vs.
    Proof.
      intros S_Pi Pi n vs q n' v; unfold candidateProvides.
      rewrite ProvidesRel.filter_spec', !Bool.andb_true_iff,
        PackageSet.mem_spec, NEqb.eqb_true_iff, memTopb_iff.
      reflexivity.
    Qed.

    (* The choice is a function of the selector's name alone, so a selector
       shared by several dependers is given one version.  Any element of the
       first nonempty candidate class works; min_elt makes it computable. *)
    Definition chooseSelector (S_Pi : PackageSet.t) (Pi : ProvidesRel.t)
        (n : N.t) (vs : VSet.t) : option ReducedV.t :=
      match ProvidesRel.min_elt (candidateProvides S_Pi Pi n vs) with
      | Some ((m, w), (_, v)) => Some (ReducedV.Provider m w v)
      | None =>
          option_map ReducedV.Orig
            (VSet.min_elt
               (VSet.filter (fun u => PackageSet.mem (n, u) S_Pi) vs))
      end.

    Lemma chooseSelector_some :
      forall S_Pi Pi (n : N.t) vs c,
        chooseSelector S_Pi Pi n vs = Some c ->
        (exists m w v, c = ReducedV.Provider m w v /\
           PackageSet.In (m, w) S_Pi /\ MemTop v vs /\
           ProvidesRel.In ((m, w), (n, v)) Pi) \/
        (exists u, c = ReducedV.Orig u /\
           VSet.In u vs /\ PackageSet.In (n, u) S_Pi).
    Proof.
      intros S_Pi Pi n vs c; unfold chooseSelector.
      match goal with
      | |- context [ProvidesRel.min_elt ?c] =>
          destruct (ProvidesRel.min_elt c) as [[[m1 w1] [n1 v1]] |] eqn:H1
      end.
      - intro E; injection E as <-.
        apply ProvidesRel.min_elt_spec1, mem_candidateProvides in H1.
        destruct H1 as (HP & Hq1S & -> & Hm).
        left; exists m1, w1, v1; auto.
      - match goal with
        | |- context [VSet.min_elt ?c] =>
            destruct (VSet.min_elt c) as [u1 |] eqn:H2
        end; intro E; [| discriminate E].
        injection E as <-.
        apply VSet.min_elt_spec1 in H2.
        rewrite VSet.filter_spec' in H2.
        destruct H2 as [Hu1 Hmem]; apply PackageSet.mem_spec in Hmem.
        right; exists u1; auto.
    Qed.

    Lemma chooseSelector_spec :
      forall S_Pi Pi (n : N.t) vs,
        ((exists m w, PackageSet.In (m, w) S_Pi /\ exists v, MemTop v vs /\
            ProvidesRel.In ((m, w), (n, v)) Pi) \/
         (exists u, VSet.In u vs /\ PackageSet.In (n, u) S_Pi)) ->
        exists c, chooseSelector S_Pi Pi n vs = Some c.
    Proof.
      intros S_Pi Pi n vs Hcase; unfold chooseSelector.
      match goal with
      | |- context [ProvidesRel.min_elt ?c] =>
          destruct (ProvidesRel.min_elt c) as [[[m1 w1] [n1 v1]] |] eqn:H1
      end; [eexists; reflexivity |].
      match goal with
      | |- context [VSet.min_elt ?c] =>
          destruct (VSet.min_elt c) as [u1 |] eqn:H2
      end; [eexists; reflexivity |].
      exfalso.
      destruct Hcase as [[m [w [HqS [v [Hm HP]]]]] | [u [Hu HuS]]].
      - pose proof (ProvidesRel.min_elt_spec3 H1) as Hemp.
        apply (Hemp ((m, w), (n, v))), mem_candidateProvides; auto.
      - pose proof (VSet.min_elt_spec3 H2) as Hemp.
        apply (Hemp u).
        rewrite VSet.filter_spec'.
        split; [exact Hu | apply PackageSet.mem_spec; exact HuS].
    Qed.

    Definition coreResolution (I : Inst) (S_Pi : PackageSet.t) :
        Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet S_Pi)
        (SOdp.filterMap (fun '(p, (n, vs)) =>
             if andb (PackageSet.mem p S_Pi) (provb (inst_prov I) n vs)
             then option_map (fun c => (ReducedN.Selector n vs, c))
                    (chooseSelector S_Pi (inst_prov I) n vs)
             else None)
           (inst_deps I)).

    Inductive CoreSpec (D : Source.DependencyRel.t) (Pi : ProvidesRel.t)
        (S_Pi : PackageSet.t) : Reduced.Package.t -> Prop :=
    | CoreOrig : forall n v,
        PackageSet.In (n, v) S_Pi ->
        CoreSpec D Pi S_Pi (ReducedN.Orig n, ReducedV.Orig v)
    | CoreSelector : forall p n vs c,
        Source.DependencyRel.In (p, (n, vs)) D -> PackageSet.In p S_Pi ->
        Prov Pi n vs -> chooseSelector S_Pi Pi n vs = Some c ->
        CoreSpec D Pi S_Pi (ReducedN.Selector n vs, c).

    Lemma mem_coreResolution : forall I S_Pi (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution I S_Pi) <->
        CoreSpec (inst_deps I) (inst_prov I) S_Pi q.
    Proof.
      intros I S_Pi q; unfold coreResolution, embedSet.
      rewrite Reduced.PackageSet.union_spec, SOsp.mem_map, SOdp.mem_filterMap.
      split.
      - intros [([n v] & HS & ->) | ([p [n vs]] & HD & He)].
        + exact (CoreOrig _ _ S_Pi n v HS).
        + cbn beta iota in He.
          destruct (andb (PackageSet.mem p S_Pi) (provb (inst_prov I) n vs))
            eqn:Hc; [| discriminate He].
          rewrite Bool.andb_true_iff, PackageSet.mem_spec, provb_iff in Hc.
          destruct (chooseSelector S_Pi (inst_prov I) n vs) as [c |] eqn:Ec;
            [| discriminate He].
          injection He as <-; destruct Hc.
          eapply CoreSelector; eassumption.
      - destruct 1 as [n v HS | p n vs c HD HS Hb Ec].
        + left; exists (n, v); auto.
        + right; exists (p, (n, vs)); split; [exact HD | cbn beta iota].
          apply PackageSet.mem_spec in HS; apply provb_iff in Hb.
          rewrite HS, Hb, Ec; reflexivity.
    Qed.

    Lemma mem_coreResolution_embed : forall I S_Pi (p : Package.t),
        PackageSet.In p S_Pi ->
        Reduced.PackageSet.In (embedPkg p) (coreResolution I S_Pi).
    Proof.
      intros I S_Pi [n v] Hp.
      apply mem_coreResolution; exact (CoreOrig _ _ S_Pi n v Hp).
    Qed.

    Theorem virtual_completeness :
      forall I (S_Pi : PackageSet.t),
        IsResolution I S_Pi ->
        Reduced.IsResolution (reduce I) (coreResolution I S_Pi).
    Proof.
      intros I S_Pi [Hsub Hroot Hclo Huniq].
      assert (Hsel : forall (p : Package.t) (n : N.t) vs,
          PackageSet.In p S_Pi ->
          Source.DependencyRel.In (p, (n, vs)) (inst_deps I) ->
          exists c, chooseSelector S_Pi (inst_prov I) n vs = Some c).
      { intros p n vs HpS HD.
        apply chooseSelector_spec.
        destruct (Hclo p HpS n vs HD)
          as [[v [Hv HvS]] | [m [w [HqS [v [Hm HP]]]]]].
        - right; exists v; split; assumption.
        - left; exists m, w; split; [exact HqS |].
          exists v; split; assumption. }
      unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p' Hp'; apply mem_coreResolution in Hp'; apply mem_reduceReal.
        destruct Hp' as [n v HpS | p n vs c HD HpS Hb Ec].
        + constructor; apply Hsub; exact HpS.
        + destruct (chooseSelector_some _ _ _ _ _ Ec)
            as [(m & w & v & -> & HmwS & Hm & HP) | (u & -> & Hu & HuS)].
          * eapply RealProvider; eassumption.
          * eapply RealDirect;
              [exact HD | exact Hb | exact Hu | apply Hsub; exact HuS].
      - apply mem_coreResolution_embed; exact Hroot.
      - intros p' Hp'; apply mem_coreResolution in Hp'.
        destruct Hp' as [n' v' HpS | p0 n0 vs0 c0 HD0 HpS0 Hb0 Ec0];
          intros m' vs' Hd; apply mem_reduceDeps in Hd.
        + inversion Hd as [pn1 pv1 n vs HD Hb | pn1 pv1 n vs HD Hb | |];
            subst.
          * destruct (Hclo _ HpS _ _ HD)
              as [[v [Hv HvS]] | [m [w [HqS [v [Hm HP]]]]]];
              [| exfalso; apply Hb; exists (m, w), v; split; assumption].
            exists (ReducedV.Orig v); split.
            -- unfold embedVS; apply SOvv.mem_map; exists v; auto.
            -- exact (mem_coreResolution_embed _ _ _ HvS).
          * destruct (Hsel _ _ _ HpS HD) as [c Ec].
            exists c; split.
            -- apply mem_selectorVersions.
               destruct (chooseSelector_some _ _ _ _ _ Ec)
                 as [(m & w & v & -> & HmwS & Hm & HP) | (u & -> & Hu & HuS)];
                 [left; exists m, w, v; auto | right; exists u].
               split; [exact Hu |].
               split; [apply Hsub; exact HuS | reflexivity].
            -- apply mem_coreResolution; eapply CoreSelector; eassumption.
        + destruct (chooseSelector_some _ _ _ _ _ Ec0)
            as [(m0 & w & v & -> & HmwS & _) | (u & -> & _ & HuS)];
            inversion Hd; subst;
            (eexists; split; [apply SOvv.singleton_in; reflexivity |]).
          * exact (mem_coreResolution_embed _ _ _ HmwS).
          * exact (mem_coreResolution_embed _ _ _ HuS).
      - intros n v v' H1 H2.
        apply mem_coreResolution in H1; apply mem_coreResolution in H2.
        inversion H1 as [n1 v1 HS1 | p1 n1 vs1 c1 _ _ _ Ec1]; subst;
          inversion H2 as [n2 v2 HS2 | p2 n2 vs2 c2 _ _ _ Ec2]; subst.
        + f_equal; exact (Huniq _ _ _ HS1 HS2).
        + rewrite Ec1 in Ec2; injection Ec2 as E; exact E.
    Qed.

    Theorem virtual_retraction : forall I S_Pi,
        virtualResolution (coreResolution I S_Pi) = S_Pi.
    Proof.
      intros I S_Pi; apply PackageSet.ext; intros [n v].
      rewrite mem_virtualResolution, mem_coreResolution; cbn [embedPkg].
      split; [intro H; inversion H; assumption | apply CoreOrig].
    Qed.

    Module Locality.
      Module ProvidesRelFibred :=
        FibredLabelledRel Package N ProvidedVersionOT ProvidesElt ProvidesRel.
      Lemma prov_nodeFibre : forall Pi n vs,
          Prov (ProvidesRelFibred.nodeFibre Pi n) n vs <-> Prov Pi n vs.
      Proof.
        intros Pi n vs; unfold Prov; split.
        - intros [q [v [Hin Hm]]]; exists q, v;
            split; [exact (ProvidesRelFibred.nodeFibre_subset _ _ _ Hin)
              | exact Hm].
        - intros [q [v [Hin Hm]]]; exists q, v; split; [| exact Hm].
          apply ProvidesRelFibred.mem_nodeFibre; split;
            [exact Hin | reflexivity].
      Qed.

      Module DependencyRelFibred :=
        FibredLabelledRel Package N Source.VSet.AsUOT Source.DependencyElt
          Source.DependencyRel.
      Module DependencyRelKeys :=
        RelKeys N Source.DependencyElt Source.DependencyRel.
      Definition hasDepNameb (Dp : Source.DependencyRel.t) (m : N.t) : bool :=
        DependencyRelKeys.hasKey DependencyRelFibred.node Dp m.

      Lemma hasDepNameb_iff : forall Dp m,
          hasDepNameb Dp m = true <-> exists q vs,
            Source.DependencyRel.In (q, (m, vs)) Dp.
      Proof.
        intros Dp m; unfold hasDepNameb;
          rewrite DependencyRelKeys.hasKey_iff; split.
        - intros [[q [n vs]] [He Hm]]; cbn [DependencyRelFibred.node] in Hm;
            subst n; exists q, vs; exact He.
        - intros [q [vs He]]; exists (q, (m, vs));
            split; [exact He | reflexivity].
      Qed.

      Module PackageSetPreimage := Preimage Package PackageSet.
      Definition realPreimage (R : PackageSet.t) (Dp : Source.DependencyRel.t) :
          PackageSet.t :=
        PackageSetPreimage.preimage fst (hasDepNameb Dp) R.

      Lemma mem_realPreimage : forall R Dp (n : N.t) (v : V.t),
          PackageSet.In (n, v) (realPreimage R Dp) <->
          PackageSet.In (n, v) R /\ hasDepNameb Dp n = true.
      Proof. intros R Dp n v; apply PackageSetPreimage.mem_preimage. Qed.

      Module ProvidesRelPreimage := Preimage ProvidesElt ProvidesRel.
      Definition provPreimage (Pi : ProvidesRel.t)
          (Dp : Source.DependencyRel.t) :
          ProvidesRel.t :=
        ProvidesRelPreimage.preimage ProvidesRelFibred.node (hasDepNameb Dp) Pi.

      Lemma mem_provPreimage :
          forall Pi Dp (q : Package.t) (n : N.t) (v : VTop),
          ProvidesRel.In (q, (n, v)) (provPreimage Pi Dp) <->
          ProvidesRel.In (q, (n, v)) Pi /\ hasDepNameb Dp n = true.
      Proof. intros Pi Dp q n v; apply ProvidesRelPreimage.mem_preimage. Qed.

      Lemma prov_provPreimage : forall Pi Dp n vs,
          hasDepNameb Dp n = true ->
          (Prov (provPreimage Pi Dp) n vs <-> Prov Pi n vs).
      Proof.
        intros Pi Dp n vs Hn; unfold Prov; split.
        - intros [q [v [Hin Hm]]]; apply mem_provPreimage in Hin.
          destruct Hin as [Hin _]; exists q, v; split; assumption.
        - intros [q [v [Hin Hm]]]; exists q, v; split; [| exact Hm].
          apply mem_provPreimage; split; [exact Hin | exact Hn].
      Qed.

      Lemma selectorVersions_preimage : forall R Pi Dp n vs,
          hasDepNameb Dp n = true ->
          selectorVersions (realPreimage R Dp) (provPreimage Pi Dp) n vs =
          selectorVersions R Pi n vs.
      Proof.
        intros R Pi Dp n vs Hn; apply Reduced.VSet.ext; intro u'.
        rewrite !mem_selectorVersions; split.
        - intros [[m [w [v [Hin [Hm ->]]]]] | [u [Hu [HR ->]]]].
          + apply mem_provPreimage in Hin; destruct Hin as [Hin _].
            left; exists m, w, v;
              split; [exact Hin | split; [exact Hm | reflexivity]].
          + apply mem_realPreimage in HR; destruct HR as [HR _].
            right; exists u;
              split; [exact Hu | split; [exact HR | reflexivity]].
        - intros [[m [w [v [Hin [Hm ->]]]]] | [u [Hu [HR ->]]]].
          + left; exists m, w, v.
            split; [apply mem_provPreimage; split; [exact Hin | exact Hn] |].
            split; [exact Hm | reflexivity].
          + right; exists u; split; [exact Hu |].
            split;
              [apply mem_realPreimage; split; [exact HR | exact Hn]
              | reflexivity].
      Qed.

      Module PackageSetFibred := FibredRel N V Package PackageSet.

      Definition nameSubInst (I : Inst) (n : N.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := Source.DependencyRel.empty
         ; inst_prov := ProvidesRel.empty
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real :=
             realPreimage (inst_real I)
               (DependencyRelFibred.tailFibre (inst_deps I) p)
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_prov :=
             provPreimage (inst_prov I)
               (DependencyRelFibred.tailFibre (inst_deps I) p)
         ; inst_root := inst_root I |}.

      Definition selectorSubInst (I : Inst) (n : N.t) (vs : VSet.t) : Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := DependencyRelFibred.headFibre (inst_deps I) (n, vs)
         ; inst_prov := ProvidesRelFibred.nodeFibre (inst_prov I) n
         ; inst_root := inst_root I |}.

      Theorem versions_lookupOrig : forall I (n : N.t),
          Reduced.versions (reduceReal I) (ReducedN.Orig n) =
          Reduced.versions (reduceReal (nameSubInst I n)) (ReducedN.Orig n).
      Proof.
        intros I n; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal.
        cbn [nameSubInst inst_real inst_deps inst_prov].
        split; intro H; inversion H as [n1 v1 HR | |]; subst; constructor.
        - apply PackageSetFibred.mem_tailFibre; split; [exact HR | reflexivity].
        - exact (PackageSetFibred.tailFibre_subset _ _ _ HR).
      Qed.

      Theorem dependees_lookupOrig : forall I (p : Package.t),
          Reduced.dependees (reduceDeps I) (embedPkg p) =
          Reduced.dependees (reduceDeps (pkgSubInst I p)) (embedPkg p).
      Proof.
        intros I [n' v]; cbn [embedPkg].
        assert (Hn : forall n vs,
          Source.DependencyRel.In ((n', v), (n, vs)) (inst_deps I) ->
                  hasDepNameb (DependencyRelFibred.tailFibre (inst_deps I)
                    (n', v)) n = true).
        { intros n vs HD; apply hasDepNameb_iff; exists (n', v), vs.
          apply DependencyRelFibred.mem_tailFibre; split;
            [exact HD | reflexivity]. }
        apply Reduced.dependees_ext; intros [m vs']; rewrite !mem_reduceDeps.
        cbn [pkgSubInst inst_real inst_deps inst_prov].
        split; intro H;
          inversion H as [pn1 pv1 n vs HD Hb | pn1 pv1 n vs HD Hb | |]; subst.
        - apply DepsOrig;
            [apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD | reflexivity]
            |].
          rewrite (prov_provPreimage _ _ n vs (Hn _ _ HD)); exact Hb.
        - rewrite <- (selectorVersions_preimage _ _ _ n vs (Hn _ _ HD)).
          apply DepsSelector;
            [apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD | reflexivity]
            |].
          apply (prov_provPreimage _ _ n vs (Hn _ _ HD)); exact Hb.
        - pose proof (DependencyRelFibred.tailFibre_subset _ _ _ HD) as HD'.
          apply DepsOrig; [exact HD' |].
          rewrite <- (prov_provPreimage _ _ n vs (Hn _ _ HD')).
          exact Hb.
        - pose proof (DependencyRelFibred.tailFibre_subset _ _ _ HD) as HD'.
          rewrite (selectorVersions_preimage _ _ _ n vs (Hn _ _ HD')).
          apply DepsSelector; [exact HD' |].
          apply (prov_provPreimage _ _ n vs (Hn _ _ HD')); exact Hb.
      Qed.

      Theorem versions_lookupSelector : forall I (n : N.t) (vs : VSet.t),
          Reduced.versions (reduceReal I) (ReducedN.Selector n vs) =
          Reduced.versions (reduceReal (selectorSubInst I n vs))
            (ReducedN.Selector n vs).
      Proof.
        intros I n vs; apply Reduced.versions_ext; intro u'.
        rewrite !mem_reduceReal.
        cbn [selectorSubInst inst_real inst_deps inst_prov].
        split; intro H;
          inversion H as [| q n' vs' m w v HD HP Hm | q n' vs' u HD Hb Hu HuR];
          subst.
        - eapply RealProvider; [| | exact Hm].
          + apply DependencyRelFibred.mem_headFibre;
              split; [exact HD | reflexivity].
          + apply ProvidesRelFibred.mem_nodeFibre; split;
              [exact HP | reflexivity].
        - eapply RealDirect; [| | exact Hu |].
          + apply DependencyRelFibred.mem_headFibre;
              split; [exact HD | reflexivity].
          + apply (proj2 (prov_nodeFibre _ _ _)); exact Hb.
          + apply PackageSetFibred.mem_tailFibre; split;
              [exact HuR | reflexivity].
        - apply DependencyRelFibred.mem_headFibre in HD.
          eapply RealProvider;
            [exact (proj1 HD)
            | exact (ProvidesRelFibred.nodeFibre_subset _ _ _ HP) | exact Hm].
        - apply DependencyRelFibred.mem_headFibre in HD.
          eapply RealDirect;
            [exact (proj1 HD)
            | apply (proj1 (prov_nodeFibre _ _ _)); exact Hb
            | exact Hu | exact (PackageSetFibred.tailFibre_subset _ _ _ HuR)].
      Qed.

      Theorem dependees_lookupSelector : forall I (n : N.t) (vs : VSet.t) v,
          Reduced.dependees (reduceDeps I) (ReducedN.Selector n vs, v) =
          Reduced.dependees (reduceDeps (selectorSubInst I n vs))
            (ReducedN.Selector n vs, v).
      Proof.
        intros I n vs u'; apply Reduced.dependees_ext; intros [m' vs''];
          rewrite !mem_reduceDeps.
        cbn [selectorSubInst inst_real inst_deps inst_prov].
        split; intro H;
          inversion H as [| | q n' vs' m w v HD HP Hm
                         | q n' vs' u HD Hb Hu HuR]; subst.
        - eapply DepsProvider; [| | exact Hm].
          + apply DependencyRelFibred.mem_headFibre;
              split; [exact HD | reflexivity].
          + apply ProvidesRelFibred.mem_nodeFibre; split;
              [exact HP | reflexivity].
        - eapply DepsDirect; [| | exact Hu |].
          + apply DependencyRelFibred.mem_headFibre;
              split; [exact HD | reflexivity].
          + apply (proj2 (prov_nodeFibre _ _ _)); exact Hb.
          + apply PackageSetFibred.mem_tailFibre; split;
              [exact HuR | reflexivity].
        - apply DependencyRelFibred.mem_headFibre in HD.
          eapply DepsProvider;
            [exact (proj1 HD)
            | exact (ProvidesRelFibred.nodeFibre_subset _ _ _ HP) | exact Hm].
        - apply DependencyRelFibred.mem_headFibre in HD.
          eapply DepsDirect;
            [exact (proj1 HD)
            | apply (proj1 (prov_nodeFibre _ _ _)); exact Hb
            | exact Hu | exact (PackageSetFibred.tailFibre_subset _ _ _ HuR)].
      Qed.

    End Locality.

    Module Lifting.
      (* The lift reads back only the provides that some dependency reads:
         those are what the selector versions record. *)
      Definition restrictRead (D : Source.DependencyRel.t)
          (Pi : ProvidesRel.t) : ProvidesRel.t :=
        ProvidesRel.filter (fun '(_, (n, v)) =>
            Source.DependencyRel.exists_ (fun '(_, (n', vs)) =>
                andb (NEqb.eqb n' n) (memTopb v vs))
              D)
          Pi.

      Lemma mem_restrictRead : forall D Pi q n v,
          ProvidesRel.In (q, (n, v)) (restrictRead D Pi) <->
          ProvidesRel.In (q, (n, v)) Pi /\
          exists p vs, Source.DependencyRel.In (p, (n, vs)) D /\ MemTop v vs.
      Proof.
        intros D Pi q n v; unfold restrictRead.
        rewrite ProvidesRel.filter_spec'; apply and_iff_compat_l.
        cbn beta iota; rewrite Source.DependencyRel.exists_spec'.
        unfold Source.DependencyRel.Exists; split.
        - intros [[p [n' vs]] [HD Hb]]; cbn beta iota in Hb.
          apply andb_prop in Hb; destruct Hb as [He Hm].
          apply NEqb.eqb_true_iff in He as ->; apply memTopb_iff in Hm.
          exists p, vs; split; assumption.
        - intros (p & vs & HD & Hm); exists (p, (n, vs)).
          split; [exact HD | cbn beta iota].
          rewrite NEqb.eqb_refl; apply memTopb_iff; exact Hm.
      Qed.

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps := inst_deps I
         ; inst_prov := restrictRead (inst_deps I) (inst_prov I)
         ; inst_root := inst_root I |}.

      Theorem virtual_lift_resolutions : forall I S,
          IsResolution (normalForm I) S <-> IsResolution I S.
      Proof.
        intros [R D Pi r] S.
        split; intros [Hsub Hroot Hclo Huniq];
          constructor;
          cbn [normalForm inst_real inst_deps inst_prov inst_root] in *;
          try assumption.
        - intros p Hp n vs HD.
          destruct (Hclo p Hp n vs HD)
            as [Hu | (m & w & HqS & v & Hm & HP)]; [left; exact Hu |].
          right; exists m, w; split; [exact HqS |].
          exists v; split; [exact Hm |].
          exact (proj1 (proj1 (mem_restrictRead _ _ _ _ _) HP)).
        - intros p Hp n vs HD.
          destruct (Hclo p Hp n vs HD)
            as [Hu | (m & w & HqS & v & Hm & HP)]; [left; exact Hu |].
          right; exists m, w; split; [exact HqS |].
          exists v; split; [exact Hm |].
          apply mem_restrictRead; split; [exact HP | exists p, vs; auto].
      Qed.

      Theorem virtual_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intros [R D Pi r]; unfold normalForm;
          cbn [inst_real inst_deps inst_prov inst_root].
        f_equal; apply ProvidesRel.ext; intros [q [n v]].
        rewrite !mem_restrictRead; split; [intros [H _]; exact H |].
        intros [H Hr]; split; [split; [exact H | exact Hr] | exact Hr].
      Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := PackageSet.t.
    Definition IsResolution := IsResolution.
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) := Reduction.virtualResolution.
    Definition encode := Reduction.coreResolution.
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.virtual_soundness I S.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.virtual_completeness I S.
  End AsReduction.
End Virtual.
