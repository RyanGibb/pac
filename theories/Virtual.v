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

  Module Depender := PairUOT N Package.
  Module ProviderElt := PairUOT Package Depender.
  Module ProviderRel := FSetUOT ProviderElt.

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

  Record IsResolution (I : Inst) (S : PackageSet.t) (rho : ProviderRel.t) :
      Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_virtual_dep_closure :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (vs : VSet.t),
          Source.DependencyRel.In (p, (n, vs)) (inst_deps I) ->
          (exists v, VSet.In v vs /\ PackageSet.In (n, v) S) \/
          (exists m w, PackageSet.In (m, w) S /\
             exists v, MemTop v vs /\
               ProvidesRel.In ((m, w), (n, v)) (inst_prov I) /\
               ProviderRel.In ((m, w), (n, p)) rho)
    ; res_version_unique : Source.VersionUnique S
    ; res_provider_subset :
        forall (m : N.t) (w : V.t) (n : N.t) (p : Package.t),
          ProviderRel.In ((m, w), (n, p)) rho ->
          PackageSet.In (m, w) S /\ PackageSet.In p S
    ; res_rho_functional :
        forall (m : N.t) (w : V.t) (m' : N.t) (w' : V.t) (n : N.t)
               (p : Package.t),
          ProviderRel.In ((m, w), (n, p)) rho ->
            ProviderRel.In ((m', w'), (n, p)) rho ->
          (m, w) = (m', w') }.

  Definition ProviderDependency (D : Source.DependencyRel.t)
      (Pi : ProvidesRel.t)
      (rho : ProviderRel.t) : Prop :=
    forall m w n p, ProviderRel.In ((m, w), (n, p)) rho ->
      exists vs, Source.DependencyRel.In (p, (n, vs)) D /\
        exists v, MemTop v vs /\ ProvidesRel.In ((m, w), (n, v)) Pi.

  Module Reduction.

    Module SelectorName := PairUOT Package N.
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

    Module Name.
      Inductive name : Type :=
      | Orig (n : N.t)
      | Selector (p : Package.t) (n : N.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, Selector _ _ => Lt
        | Selector _ _, Orig _ => Gt
        | Selector p1 m1, Selector p2 m2 =>
            SelectorName.compare (p1, m1) (p2, m2)
        end.

      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_virt. Qed.

      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_virt. Qed.

      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_virt. Qed.
    End Name.

    Module ProviderVersion := PairUOT Package ProvidedVersionOT.
    Module ProviderVersionFacts := UOTCompareFacts ProviderVersion.
    #[local] Hint Rewrite ProviderVersionFacts.compare_eq_iff : cmp_virt.
    #[local] Hint Extern 1 =>
      cmp_by ProviderVersionFacts.compare_antisym : cmp_virt.
    #[local] Hint Extern 1 =>
      cmp_by ProviderVersionFacts.compare_lt_trans : cmp_virt.

    Module Version.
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
    End Version.

    Module NameOT := UOTFromCompare Name.
    Module VersionOT := UOTFromCompare Version.
    Module Reduced := Core NameOT VersionOT.

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
      let '(n, v) := p in (Name.Orig n, Version.Orig v).

    Module SOsp := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition embedSet (S : PackageSet.t) : Reduced.PackageSet.t :=
      SOsp.map embedPkg S.

    Module SOvv := SetOps V VersionOT VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvv.map Version.Orig vs.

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
    Definition realProviderBlock (Pi : ProvidesRel.t) (p : Package.t) (n : N.t)
        (vs : VSet.t) : Reduced.PackageSet.t :=
      SOpp.filterMap (fun '(q, (n', v)) =>
          if andb (NEqb.eqb n' n) (memTopb v vs)
          then Some (Name.Selector p n, Version.Provider (fst q) (snd q) v)
          else None)
        Pi.

    Lemma mem_realProviderBlock :
      forall Pi (p : Package.t) (n : N.t) (vs : VSet.t) q,
        Reduced.PackageSet.In q (realProviderBlock Pi p n vs) <->
        exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\ MemTop v vs /\
          q = (Name.Selector p n, Version.Provider m w v).
    Proof.
      intros Pi p n vs q; unfold realProviderBlock.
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
    Definition realDirectBlock (R : PackageSet.t) (p : Package.t) (n : N.t)
        (vs : VSet.t) : Reduced.PackageSet.t :=
      SOvp.filterMap (fun u =>
          if PackageSet.mem (n, u) R
          then Some (Name.Selector p n, Version.Orig u)
          else None)
        vs.

    Lemma mem_realDirectBlock :
      forall R (p : Package.t) (n : N.t) (vs : VSet.t) q,
        Reduced.PackageSet.In q (realDirectBlock R p n vs) <->
        exists u, VSet.In u vs /\ PackageSet.In (n, u) R /\
          q = (Name.Selector p n, Version.Orig u).
    Proof.
      intros R p n vs q; unfold realDirectBlock.
      rewrite SOvp.mem_filterMap_if; cbn beta.
      setoid_rewrite PackageSet.mem_spec; reflexivity.
    Qed.

    Module SOdp :=
      SetOps Source.DependencyElt Reduced.Package Source.DependencyRel
      Reduced.PackageSet.
    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (inst_real I))
        (Reduced.PackageSet.union
           (SOdp.unionMap (fun '(p, (n, vs)) =>
                realProviderBlock (inst_prov I) p n vs)
              (inst_deps I))
           (SOdp.unionMap (fun '(p, (n, vs)) =>
                if provb (inst_prov I) n vs
                then realDirectBlock (inst_real I) p n vs
                else Reduced.PackageSet.empty)
              (inst_deps I))).

    Inductive RealSpec (R : PackageSet.t) (D : Source.DependencyRel.t)
        (Pi : ProvidesRel.t)
        : Reduced.Package.t -> Prop :=
    | RealOrig : forall n v,
        PackageSet.In (n, v) R -> RealSpec R D Pi (Name.Orig n, Version.Orig v)
    | RealProvider : forall p n vs m w v,
        Source.DependencyRel.In (p, (n, vs)) D ->
          ProvidesRel.In ((m, w), (n, v)) Pi ->
        MemTop v vs ->
        RealSpec R D Pi (Name.Selector p n, Version.Provider m w v)
    | RealDirect : forall p n vs u,
        Source.DependencyRel.In (p, (n, vs)) D -> Prov Pi n vs ->
          VSet.In u vs ->
        PackageSet.In (n, u) R ->
        RealSpec R D Pi (Name.Selector p n, Version.Orig u).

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

    Module SOpv := SetOps ProvidesElt VersionOT ProvidesRel Reduced.VSet.
    Definition selectorVersions (R : PackageSet.t) (Pi : ProvidesRel.t)
        (n : N.t) (vs : VSet.t) : Reduced.VSet.t :=
      Reduced.VSet.union
        (SOpv.filterMap (fun '(q, (n', v)) =>
             if andb (NEqb.eqb n' n) (memTopb v vs)
             then Some (Version.Provider (fst q) (snd q) v)
             else None)
           Pi)
        (SOvv.filterMap (fun u =>
             if PackageSet.mem (n, u) R
             then Some (Version.Orig u)
             else None)
           vs).

    Lemma mem_selectorVersions : forall R Pi n vs u',
        Reduced.VSet.In u' (selectorVersions R Pi n vs) <->
        (exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\ MemTop v vs /\
           u' = Version.Provider m w v) \/
        (exists u,
           VSet.In u vs /\ PackageSet.In (n, u) R /\ u' = Version.Orig u).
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
    Definition depsProviderBlock (Pi : ProvidesRel.t) (p : Package.t) (n : N.t)
        (vs : VSet.t) : Reduced.DependencyRel.t :=
      SOpd.filterMap (fun '(q, (n', v)) =>
          if andb (NEqb.eqb n' n) (memTopb v vs)
          then Some ((Name.Selector p n, Version.Provider (fst q) (snd q) v),
                     (Name.Orig (fst q),
                      Reduced.VSet.singleton (Version.Orig (snd q))))
          else None)
        Pi.

    Lemma mem_depsProviderBlock :
      forall Pi (p : Package.t) (n : N.t) (vs : VSet.t) y,
        Reduced.DependencyRel.In y (depsProviderBlock Pi p n vs) <->
        exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\ MemTop v vs /\
          y = ((Name.Selector p n, Version.Provider m w v),
               (Name.Orig m, Reduced.VSet.singleton (Version.Orig w))).
    Proof.
      intros Pi p n vs y; unfold depsProviderBlock.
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
    Definition depsDirectBlock (R : PackageSet.t) (p : Package.t) (n : N.t)
        (vs : VSet.t) : Reduced.DependencyRel.t :=
      SOvd.filterMap (fun u =>
          if PackageSet.mem (n, u) R
          then Some ((Name.Selector p n, Version.Orig u),
                     (Name.Orig n, Reduced.VSet.singleton (Version.Orig u)))
          else None)
        vs.

    Lemma mem_depsDirectBlock :
      forall R (p : Package.t) (n : N.t) (vs : VSet.t) y,
        Reduced.DependencyRel.In y (depsDirectBlock R p n vs) <->
        exists u, VSet.In u vs /\ PackageSet.In (n, u) R /\
          y = ((Name.Selector p n, Version.Orig u),
               (Name.Orig n, Reduced.VSet.singleton (Version.Orig u))).
    Proof.
      intros R p n vs y; unfold depsDirectBlock.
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
             else Some (embedPkg p, (Name.Orig n, embedVS vs)))
           (inst_deps I))
        (Reduced.DependencyRel.union
           (SOdd.filterMap (fun '(p, (n, vs)) =>
                if provb (inst_prov I) n vs
                then Some (embedPkg p,
                           (Name.Selector p n,
                            selectorVersions (inst_real I) (inst_prov I) n vs))
                else None)
              (inst_deps I))
           (Reduced.DependencyRel.union
              (SOdd.unionMap (fun '(p, (n, vs)) =>
                   depsProviderBlock (inst_prov I) p n vs)
                 (inst_deps I))
              (SOdd.unionMap (fun '(p, (n, vs)) =>
                   if provb (inst_prov I) n vs
                   then depsDirectBlock (inst_real I) p n vs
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
          ((Name.Orig n', Version.Orig v), (Name.Orig n, embedVS vs))
    | DepsSelector : forall n' v n vs,
        Source.DependencyRel.In ((n', v), (n, vs)) D -> Prov Pi n vs ->
        DepsSpec R D Pi
          ((Name.Orig n', Version.Orig v),
           (Name.Selector (n', v) n, selectorVersions R Pi n vs))
    | DepsProvider : forall p n vs m w v,
        Source.DependencyRel.In (p, (n, vs)) D ->
          ProvidesRel.In ((m, w), (n, v)) Pi ->
        MemTop v vs ->
        DepsSpec R D Pi
          ((Name.Selector p n, Version.Provider m w v),
           (Name.Orig m, Reduced.VSet.singleton (Version.Orig w)))
    | DepsDirect : forall p n vs u,
        Source.DependencyRel.In (p, (n, vs)) D -> Prov Pi n vs ->
          VSet.In u vs ->
        PackageSet.In (n, u) R ->
        DepsSpec R D Pi
          ((Name.Selector p n, Version.Orig u),
           (Name.Orig n, Reduced.VSet.singleton (Version.Orig u))).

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
      | (Name.Orig n, Version.Orig v) => Some (n, v)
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

    Module SOpr := SetOps ProvidesElt ProviderElt ProvidesRel ProviderRel.
    Definition rhoBlock (Pi : ProvidesRel.t) (S : Reduced.PackageSet.t)
        (p : Package.t)
        (n : N.t) (vs : VSet.t) : ProviderRel.t :=
      SOpr.filterMap (fun '(q, (n', v)) =>
          if andb (NEqb.eqb n' n)
               (andb (memTopb v vs)
                  (andb (Reduced.PackageSet.mem (embedPkg p) S)
                     (Reduced.PackageSet.mem
                        (Name.Selector p n,
                         Version.Provider (fst q) (snd q) v) S)))
          then Some (q, (n, p))
          else None)
        Pi.

    Lemma mem_rhoBlock :
      forall Pi (S : Reduced.PackageSet.t) (p : Package.t) (n : N.t)
        (vs : VSet.t)
             (m : N.t) (w : V.t) (n' : N.t) (p' : Package.t),
        ProviderRel.In ((m, w), (n', p')) (rhoBlock Pi S p n vs) <->
        (exists v, ProvidesRel.In ((m, w), (n, v)) Pi /\ MemTop v vs /\
           Reduced.PackageSet.In (embedPkg p) S /\
           Reduced.PackageSet.In
             (Name.Selector p n, Version.Provider m w v) S /\
           n' = n /\ p' = p).
    Proof.
      intros Pi S p n vs m w n' p'; unfold rhoBlock.
      rewrite SOpr.mem_filterMap.
      split.
      - intros [[[m0 u0] [m1 v]] [Ht Hy]]; cbn [fst snd] in Hy.
        apply if_some_iff in Hy; destruct Hy as [Hc Hy].
        injection Hy as <- <- <- <-.
        rewrite !Bool.andb_true_iff, NEqb.eqb_true_iff, memTopb_iff,
          !Reduced.PackageSet.mem_spec in Hc.
        destruct Hc as (-> & Hm & HpS & HselS); exists v; auto 8.
      - intros (v & Hin & Hm & HpS & HselS & -> & ->).
        exists ((m, w), (n, v)); split; [exact Hin | cbn [fst snd]].
        apply if_some_iff; rewrite !Bool.andb_true_iff, NEqb.eqb_true_iff,
          memTopb_iff, !Reduced.PackageSet.mem_spec; auto 8.
    Qed.

    Module SOdr :=
      SetOps Source.DependencyElt ProviderElt Source.DependencyRel ProviderRel.
    Definition providers (I : Inst) (S : Reduced.PackageSet.t) :
        ProviderRel.t :=
      SOdr.unionMap (fun '(p, (n, vs)) => rhoBlock (inst_prov I) S p n vs)
        (inst_deps I).

    Lemma mem_providers :
      forall I S (m : N.t) (w : V.t) (p : Package.t) (n : N.t),
        ProviderRel.In ((m, w), (n, p)) (providers I S) <->
        exists vs, Source.DependencyRel.In (p, (n, vs)) (inst_deps I) /\
          exists v, MemTop v vs /\
            ProvidesRel.In ((m, w), (n, v)) (inst_prov I) /\
            Reduced.PackageSet.In (embedPkg p) S /\
            Reduced.PackageSet.In
              (Name.Selector p n, Version.Provider m w v) S.
    Proof.
      intros I S m w p n; unfold providers; rewrite SOdr.mem_unionMap.
      split.
      - intros [[p0 [n0 vs]] [HeD He]]; cbn beta iota in He.
        apply mem_rhoBlock in He.
        destruct He as [v [Hin [Hm [HpS [HselS [-> ->]]]]]].
        exists vs; split; [exact HeD |].
        exists v; repeat split; assumption.
      - intros [vs [HD [v [Hm [HP [HpS HselS]]]]]].
        exists (p, (n, vs)); split; [exact HD | cbn beta iota].
        apply mem_rhoBlock.
        exists v; split; [exact HP |].
        split; [exact Hm | split; [exact HpS | split; [exact HselS |]]].
        split; reflexivity.
    Qed.

    Theorem virtual_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (virtualResolution S) (providers I S).
    Proof.
      intros I S [Hsub Hroot Hdep Huniq].
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      assert (Hsel_emb : forall (m0 : N.t) (u0 : V.t) (p0 : Package.t)
                                (n0 : N.t) v0 vs0,
          Source.DependencyRel.In (p0, (n0, vs0)) (inst_deps I) ->
          ProvidesRel.In ((m0, u0), (n0, v0)) (inst_prov I) ->
          MemTop v0 vs0 ->
          Reduced.PackageSet.In
            (Name.Selector p0 n0, Version.Provider m0 u0 v0) S ->
          Reduced.PackageSet.In (embedPkg (m0, u0)) S).
      { intros m0 u0 p0 n0 v0 vs0 HD HP HM HselS.
        assert (Hd3 : Reduced.DependencyRel.In
            ((Name.Selector p0 n0, Version.Provider m0 u0 v0),
             (Name.Orig m0, Reduced.VSet.singleton (Version.Orig u0)))
            (reduceDeps I))
          by (apply mem_reduceDeps; eapply DepsProvider; eassumption).
        destruct (Hdep _ HselS _ _ Hd3) as [w [Hw HwS]].
        apply Reduced.VSet.singleton_spec in Hw; rewrite Hw in HwS.
        exact HwS. }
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
               (Name.Selector (n', v') n,
                selectorVersions (inst_real I) (inst_prov I) n vs))
              (reduceDeps I))
            by (apply mem_reduceDeps; apply DepsSelector; assumption).
          destruct (Hdep _ Hp _ _ Hd2) as [u' [Hu' Hu'S]].
          apply mem_selectorVersions in Hu'.
          destruct Hu' as [[m [w [v [HP [Hm Hu']]]]] | [u [Hu [HuR Hu']]]].
          * subst u'; right.
            assert (HqS := Hsel_emb m w (n', v') n v vs HD HP Hm Hu'S).
            exists m, w.
            split; [apply mem_virtualResolution; exact HqS |].
            exists v; split; [exact Hm |]; split; [exact HP |].
            apply mem_providers.
            exists vs; split; [exact HD |].
            exists v; repeat split; assumption.
          * subst u'.
            assert (Hd4 : Reduced.DependencyRel.In
                ((Name.Selector (n', v') n, Version.Orig u),
                 (Name.Orig n, Reduced.VSet.singleton (Version.Orig u)))
                (reduceDeps I))
              by (apply mem_reduceDeps; eapply DepsDirect; eassumption).
            destruct (Hdep _ Hu'S _ _ Hd4) as [w [Hw HwS]].
            apply Reduced.VSet.singleton_spec in Hw; rewrite Hw in HwS.
            left; exists u; split;
              [exact Hu | apply mem_virtualResolution; exact HwS].
        + assert (Hd1 : Reduced.DependencyRel.In
              (embedPkg (n', v'), (Name.Orig n, embedVS vs))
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
        assert (H := Huniq (Name.Orig n)
                       (Version.Orig v) (Version.Orig v') Hv Hv').
        injection H as H; exact H.
      - intros m w n p Hrho.
        apply mem_providers in Hrho.
        destruct Hrho as [vs [HD [v [Hm [HP [HpS HselS]]]]]].
        split; apply mem_virtualResolution.
        + exact (Hsel_emb m w p n v vs HD HP Hm HselS).
        + exact HpS.
      - intros m w m' w' n p H1 H2; apply mem_providers in H1, H2.
        destruct H1 as (vs1 & _ & v1 & _ & _ & _ & Hsel1).
        destruct H2 as (vs2 & _ & v2 & _ & _ & _ & Hsel2).
        assert (E := Huniq _ _ _ Hsel1 Hsel2); injection E as -> -> _.
        reflexivity.
    Qed.

    Definition rhoProvides (S_Pi : PackageSet.t) (rho : ProviderRel.t)
        (Pi : ProvidesRel.t) (p : Package.t) (n : N.t) (vs : VSet.t) :
          ProvidesRel.t :=
      ProvidesRel.filter (fun '(q, (n', v)) =>
          andb (PackageSet.mem q S_Pi)
            (andb (NEqb.eqb n' n)
               (andb (memTopb v vs) (ProviderRel.mem (q, (n, p)) rho))))
        Pi.

    Lemma mem_rhoProvides :
      forall S_Pi rho Pi (p : Package.t) (n : N.t) vs (q : Package.t)
        (n' : N.t) (v : VTop),
        ProvidesRel.In (q, (n', v)) (rhoProvides S_Pi rho Pi p n vs) <->
        ProvidesRel.In (q, (n', v)) Pi /\ PackageSet.In q S_Pi /\ n' = n /\
          MemTop v vs /\ ProviderRel.In (q, (n, p)) rho.
    Proof.
      intros S_Pi rho Pi p n vs q n' v; unfold rhoProvides.
      rewrite ProvidesRel.filter_spec', !Bool.andb_true_iff,
        PackageSet.mem_spec, NEqb.eqb_true_iff, memTopb_iff,
        ProviderRel.mem_spec.
      reflexivity.
    Qed.

    (* Any element of the first nonempty candidate class works; min_elt makes
       the choice deterministic and computable. *)
    Definition chooseSelector (S_Pi : PackageSet.t) (rho : ProviderRel.t)
        (Pi : ProvidesRel.t) (p : Package.t) (n : N.t) (vs : VSet.t) :
        Version.t :=
      match ProvidesRel.min_elt (rhoProvides S_Pi rho Pi p n vs) with
      | Some (q, (_, v)) => Version.Provider (fst q) (snd q) v
      | None =>
          let cand2 := VSet.filter (fun u => PackageSet.mem (n, u) S_Pi) vs in
          match VSet.min_elt cand2 with
          | Some u => Version.Orig u
          | None => Version.Orig (snd p) (* unreachable under
                                            chooseSelector_spec's premise *)
          end
      end.

    Lemma chooseSelector_spec :
      forall S_Pi rho Pi (p : Package.t) (n : N.t) vs,
        ((exists m w, PackageSet.In (m, w) S_Pi /\ exists v, MemTop v vs /\
            ProvidesRel.In ((m, w), (n, v)) Pi /\
            ProviderRel.In ((m, w), (n, p)) rho) \/
         (exists u, VSet.In u vs /\ PackageSet.In (n, u) S_Pi)) ->
        (exists m w v,
           chooseSelector S_Pi rho Pi p n vs = Version.Provider m w v /\
           PackageSet.In (m, w) S_Pi /\ MemTop v vs /\
           ProvidesRel.In ((m, w), (n, v)) Pi) \/
        (exists u, chooseSelector S_Pi rho Pi p n vs = Version.Orig u /\
           VSet.In u vs /\ PackageSet.In (n, u) S_Pi).
    Proof.
      intros S_Pi rho Pi p n vs Hcase; unfold chooseSelector.
      match goal with
      | |- context [ProvidesRel.min_elt ?c] =>
          destruct (ProvidesRel.min_elt c) as [[q1 [n1 v1]] |] eqn:H1
      end.
      - apply ProvidesRel.min_elt_spec1, mem_rhoProvides in H1.
        destruct H1 as (HP & Hq1S & -> & Hm & _).
        left; exists (fst q1), (snd q1), v1.
        rewrite <- surjective_pairing; auto.
      - match goal with
        | |- context [VSet.min_elt ?c] =>
            destruct (VSet.min_elt c) as [u1 |] eqn:H2
        end.
        + apply VSet.min_elt_spec1 in H2.
          rewrite VSet.filter_spec' in H2.
          destruct H2 as [Hu1 Hmem]; apply PackageSet.mem_spec in Hmem.
          right; exists u1; auto.
        + exfalso.
          destruct Hcase as [[m [w [HqS [v [Hm [HP Hr]]]]]] | [u [Hu HuS]]].
          * pose proof (ProvidesRel.min_elt_spec3 H1) as Hemp.
            apply (Hemp ((m, w), (n, v))), mem_rhoProvides; auto.
          * pose proof (VSet.min_elt_spec3 H2) as Hemp.
            apply (Hemp u).
            rewrite VSet.filter_spec'.
            split; [exact Hu | apply PackageSet.mem_spec; exact HuS].
    Qed.

    Definition coreResolution (I : Inst) (S_Pi : PackageSet.t)
        (rho : ProviderRel.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet S_Pi)
        (SOdp.filterMap (fun '(p, (n, vs)) =>
             if andb (PackageSet.mem p S_Pi) (provb (inst_prov I) n vs)
             then Some (Name.Selector p n,
                        chooseSelector S_Pi rho (inst_prov I) p n vs)
             else None)
           (inst_deps I)).

    Inductive CoreSpec (D : Source.DependencyRel.t) (Pi : ProvidesRel.t)
        (S_Pi : PackageSet.t) (rho : ProviderRel.t) :
          Reduced.Package.t -> Prop :=
    | CoreOrig : forall n v,
        PackageSet.In (n, v) S_Pi ->
        CoreSpec D Pi S_Pi rho (Name.Orig n, Version.Orig v)
    | CoreSelector : forall p n vs,
        Source.DependencyRel.In (p, (n, vs)) D -> PackageSet.In p S_Pi ->
        Prov Pi n vs ->
        CoreSpec D Pi S_Pi rho
          (Name.Selector p n, chooseSelector S_Pi rho Pi p n vs).

    Lemma mem_coreResolution : forall I S_Pi rho (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution I S_Pi rho) <->
        CoreSpec (inst_deps I) (inst_prov I) S_Pi rho q.
    Proof.
      intros I S_Pi rho q; unfold coreResolution, embedSet.
      rewrite Reduced.PackageSet.union_spec, SOsp.mem_map, SOdp.mem_filterMap.
      split.
      - intros [([n v] & HS & ->) | ([p [n vs]] & HD & He)].
        + exact (CoreOrig _ _ S_Pi rho n v HS).
        + cbn beta iota in He; apply if_some_iff in He.
          destruct He as [Hc <-].
          rewrite Bool.andb_true_iff, PackageSet.mem_spec, provb_iff in Hc.
          destruct Hc; constructor; assumption.
      - destruct 1 as [n v HS | p n vs HD HS Hb].
        + left; exists (n, v); auto.
        + right; exists (p, (n, vs)); split; [exact HD | cbn beta iota].
          apply if_some_iff; rewrite Bool.andb_true_iff, PackageSet.mem_spec,
            provb_iff; auto.
    Qed.

    Lemma mem_coreResolution_embed : forall I S_Pi rho (p : Package.t),
        PackageSet.In p S_Pi ->
        Reduced.PackageSet.In (embedPkg p) (coreResolution I S_Pi rho).
    Proof.
      intros I S_Pi rho [n v] Hp.
      apply mem_coreResolution; exact (CoreOrig _ _ S_Pi rho n v Hp).
    Qed.

    Lemma mem_coreResolution_selector :
      forall I S_Pi rho (p : Package.t) n vs,
        PackageSet.In p S_Pi ->
        Source.DependencyRel.In (p, (n, vs)) (inst_deps I) ->
        Prov (inst_prov I) n vs ->
        Reduced.PackageSet.In
          (Name.Selector p n, chooseSelector S_Pi rho (inst_prov I) p n vs)
          (coreResolution I S_Pi rho).
    Proof. intros; apply mem_coreResolution; constructor; assumption. Qed.

    Theorem virtual_completeness :
      forall I (S_Pi : PackageSet.t) (rho : ProviderRel.t),
        Source.FunctionalInName (inst_deps I) ->
        IsResolution I S_Pi rho ->
        Reduced.IsResolution (reduce I) (coreResolution I S_Pi rho).
    Proof.
      intros I S_Pi rho Hfn [Hsub Hroot Hclo Huniq Hps _].
      assert (Hsel : forall (p : Package.t) (n : N.t) vs,
          PackageSet.In p S_Pi ->
          Source.DependencyRel.In (p, (n, vs)) (inst_deps I) ->
          (exists m w v,
             chooseSelector S_Pi rho (inst_prov I) p n vs =
               Version.Provider m w v /\
             PackageSet.In (m, w) S_Pi /\ MemTop v vs /\
             ProvidesRel.In ((m, w), (n, v)) (inst_prov I)) \/
          (exists u,
             chooseSelector S_Pi rho (inst_prov I) p n vs = Version.Orig u /\
             VSet.In u vs /\ PackageSet.In (n, u) S_Pi)).
      { intros p n vs HpS HD.
        apply chooseSelector_spec.
        destruct (Hclo p HpS n vs HD)
          as [[v [Hv HvS]] | [m [w [HqS [v [Hm [HP Hr]]]]]]].
        - right; exists v; split; assumption.
        - left; exists m, w; split; [exact HqS |].
          exists v; repeat split; assumption. }
      unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p' Hp'; apply mem_coreResolution in Hp'; apply mem_reduceReal.
        destruct Hp' as [n v HpS | p n vs HD HpS Hb].
        + constructor; apply Hsub; exact HpS.
        + destruct (Hsel p n vs HpS HD)
            as [(m & w & v & -> & HmwS & Hm & HP) | (u & -> & Hu & HuS)].
          * eapply RealProvider; eassumption.
          * eapply RealDirect;
              [exact HD | exact Hb | exact Hu | apply Hsub; exact HuS].
      - apply mem_coreResolution_embed; exact Hroot.
      - intros p' Hp'; apply mem_coreResolution in Hp'.
        destruct Hp' as [n' v' HpS | p0 n0 vs0 HD0 HpS0 Hb0];
          intros m' vs' Hd; apply mem_reduceDeps in Hd.
        + inversion Hd as [pn1 pv1 n vs HD Hb | pn1 pv1 n vs HD Hb | |];
            subst.
          * destruct (Hclo _ HpS _ _ HD)
              as [[v [Hv HvS]] | [m [w [HqS [v [Hm [HP Hr]]]]]]];
              [| exfalso; apply Hb; exists (m, w), v; split; assumption].
            exists (Version.Orig v); split.
            -- unfold embedVS; apply SOvv.mem_map; exists v; auto.
            -- exact (mem_coreResolution_embed _ _ _ _ HvS).
          * eexists; split;
              [| exact (mem_coreResolution_selector _ _ _ _ _ _ HpS HD Hb)].
            destruct (Hsel _ _ _ HpS HD)
              as [(m & w & v & -> & HmwS & Hm & HP) | (u & -> & Hu & HuS)];
              apply mem_selectorVersions;
              [left; exists m, w, v; auto | right; exists u].
            split; [exact Hu | split; [apply Hsub; exact HuS | reflexivity]].
        + destruct (Hsel p0 n0 vs0 HpS0 HD0)
            as [(m0 & w & v & Heqv & HmwS & _) | (u & Heqv & _ & HuS)];
            rewrite Heqv in Hd; inversion Hd; subst;
            (eexists; split; [apply SOvv.singleton_in; reflexivity |]).
          * exact (mem_coreResolution_embed _ _ _ _ HmwS).
          * exact (mem_coreResolution_embed _ _ _ _ HuS).
      - intros n v v' H1 H2.
        apply mem_coreResolution in H1; apply mem_coreResolution in H2.
        inversion H1 as [n1 v1 HS1 | p1 n1 vs1 HD1 _ _]; subst;
          inversion H2 as [n2 v2 HS2 | p2 n2 vs2 HD2 _ _]; subst.
        + f_equal; exact (Huniq _ _ _ HS1 HS2).
        + rewrite (Hfn _ _ _ _ HD1 HD2); reflexivity.
    Qed.

    Lemma virtualResolution_coreResolution : forall I S_Pi rho,
        virtualResolution (coreResolution I S_Pi rho) = S_Pi.
    Proof.
      intros I S_Pi rho; apply PackageSet.ext; intros [n v].
      rewrite mem_virtualResolution, mem_coreResolution; cbn [embedPkg].
      split; [intro H; inversion H; assumption | apply CoreOrig].
    Qed.

    Lemma providers_coreResolution_iff : forall I S_Pi rho,
        IsResolution I S_Pi rho ->
        forall m w n p,
          ProviderRel.In ((m, w), (n, p))
            (providers I (coreResolution I S_Pi rho))
          <-> ProviderRel.In ((m, w), (n, p)) rho /\
              exists vs, Source.DependencyRel.In (p, (n, vs)) (inst_deps I) /\
                exists v, MemTop v vs /\
                  ProvidesRel.In ((m, w), (n, v)) (inst_prov I).
    Proof.
      intros I S_Pi rho [_ _ _ _ Hps Hfun] m w n p.
      rewrite mem_providers; split.
      - intros (vs & HD & v & Hm & HP & _ & Hsel).
        split; [| exists vs; split; [exact HD | exists v; split; assumption]].
        apply mem_coreResolution in Hsel.
        inversion Hsel as [| p' n' vs' _ _ _]; subst.
        match goal with E : chooseSelector _ _ _ _ _ _ = _ |- _ =>
          rename E into Ec end.
        unfold chooseSelector in Ec.
        match type of Ec with context [ProvidesRel.min_elt ?c] =>
          destruct (ProvidesRel.min_elt c) as [[q [n1 v1]] |] eqn:H1 end.
        + injection Ec as <- <- _; rewrite <- surjective_pairing.
          apply ProvidesRel.min_elt_spec1, mem_rhoProvides in H1.
          destruct H1 as (_ & _ & _ & _ & Hq); exact Hq.
        + match type of Ec with context [VSet.min_elt ?c] =>
            destruct (VSet.min_elt c) end; discriminate.
      - intros [Hr (vs & HD & v & Hm & HP)].
        destruct (Hps _ _ _ _ Hr) as [HqS HpS].
        exists vs; split; [exact HD |].
        assert (Hsel := mem_coreResolution_selector I S_Pi rho p n vs HpS HD
                          (ex_intro _ (m, w) (ex_intro _ v (conj HP Hm)))).
        unfold chooseSelector in Hsel.
        destruct (ProvidesRel.min_elt
                    (rhoProvides S_Pi rho (inst_prov I) p n vs))
          as [[[m1 w1] [n1 v1]] |] eqn:H1.
        + apply ProvidesRel.min_elt_spec1, mem_rhoProvides in H1.
          destruct H1 as (HP1 & _ & -> & Hm1 & Hq).
          injection (Hfun _ _ _ _ _ _ Hq Hr) as -> ->.
          exists v1; split; [exact Hm1 | split; [exact HP1 |]].
          split; [exact (mem_coreResolution_embed _ _ _ _ HpS) | exact Hsel].
        + exfalso; pose proof (ProvidesRel.min_elt_spec3 H1) as Hemp.
          apply (Hemp ((m, w), (n, v))), mem_rhoProvides; auto.
    Qed.

    Theorem virtual_retraction : forall I S_Pi rho,
        IsResolution I S_Pi rho ->
        ProviderDependency (inst_deps I) (inst_prov I) rho ->
        virtualResolution (coreResolution I S_Pi rho) = S_Pi /\
        providers I (coreResolution I S_Pi rho) = rho.
    Proof.
      intros I S_Pi rho Hres Hdep.
      split; [apply virtualResolution_coreResolution |].
      apply ProviderRel.ext; intros [[m w] [n p]].
      rewrite (providers_coreResolution_iff I S_Pi rho Hres).
      split;
        [intros [H _]; exact H | intro H; exact (conj H (Hdep _ _ _ _ H))].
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
      Definition hasDepNameb (Dp : Source.DependencyRel.t) (n : N.t) : bool :=
        DependencyRelKeys.hasKey DependencyRelFibred.node Dp n.

      Lemma hasDepNameb_iff : forall Dp n,
          hasDepNameb Dp n = true <-> exists q vs,
            Source.DependencyRel.In (q, (n, vs)) Dp.
      Proof.
        intros Dp n; unfold hasDepNameb;
          rewrite DependencyRelKeys.hasKey_iff; split.
        - intros [[q [m vs]] [He Hm]]; cbn [DependencyRelFibred.node] in Hm;
            subst m; exists q, vs; exact He.
        - intros [q [vs He]]; exists (q, (n, vs));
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

      Definition selectorSubInst (I : Inst) (p : Package.t) (n : N.t) :
          Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := DependencyRelFibred.endsFibre (inst_deps I) p n
         ; inst_prov := ProvidesRelFibred.nodeFibre (inst_prov I) n
         ; inst_root := inst_root I |}.

      Definition selectorPkgSubInst (I : Inst) (p : Package.t) (n : N.t) :
          Inst :=
        {| inst_real := PackageSetFibred.tailFibre (inst_real I) n
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_prov := ProvidesRelFibred.nodeFibre (inst_prov I) n
         ; inst_root := inst_root I |}.

      Theorem versions_lookupOrig : forall I (n : N.t),
          Reduced.versions (reduceReal I) (Name.Orig n) =
          Reduced.versions (reduceReal (nameSubInst I n)) (Name.Orig n).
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

      Theorem versions_lookupSelector : forall I (p : Package.t) (n : N.t),
          Reduced.versions (reduceReal I) (Name.Selector p n) =
          Reduced.versions (reduceReal (selectorSubInst I p n))
            (Name.Selector p n).
      Proof.
        intros I p n; apply Reduced.versions_ext; intro u'.
        rewrite !mem_reduceReal.
        cbn [selectorSubInst inst_real inst_deps inst_prov].
        split; intro H;
          inversion H as [| q n' vs m w v HD HP Hm | q n' vs u HD Hb Hu HuR];
          subst.
        - eapply RealProvider; [| | exact Hm].
          + apply DependencyRelFibred.mem_endsFibre;
              split; [exact HD | split; reflexivity].
          + apply ProvidesRelFibred.mem_nodeFibre; split;
              [exact HP | reflexivity].
        - eapply RealDirect; [| | exact Hu |].
          + apply DependencyRelFibred.mem_endsFibre;
              split; [exact HD | split; reflexivity].
          + apply (proj2 (prov_nodeFibre _ _ _)); exact Hb.
          + apply PackageSetFibred.mem_tailFibre; split;
              [exact HuR | reflexivity].
        - eapply RealProvider;
            [exact (DependencyRelFibred.endsFibre_subset _ _ _ _ HD)
            | exact (ProvidesRelFibred.nodeFibre_subset _ _ _ HP) | exact Hm].
        - eapply RealDirect;
            [exact (DependencyRelFibred.endsFibre_subset _ _ _ _ HD)
            | apply (proj1 (prov_nodeFibre _ _ _)); exact Hb
            | exact Hu | exact (PackageSetFibred.tailFibre_subset _ _ _ HuR)].
      Qed.

      Theorem dependees_lookupSelector : forall I (p : Package.t) n u',
          Reduced.dependees (reduceDeps I) (Name.Selector p n, u') =
          Reduced.dependees (reduceDeps (selectorPkgSubInst I p n))
            (Name.Selector p n, u').
      Proof.
        intros I p n u'; apply Reduced.dependees_ext; intros [m' vs'];
          rewrite !mem_reduceDeps.
        cbn [selectorPkgSubInst inst_real inst_deps inst_prov].
        split; intro H;
          inversion H as [| | q n' vs m w v HD HP Hm
                         | q n' vs u HD Hb Hu HuR]; subst.
        - eapply DepsProvider; [| | exact Hm].
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD | reflexivity].
          + apply ProvidesRelFibred.mem_nodeFibre; split;
              [exact HP | reflexivity].
        - eapply DepsDirect; [| | exact Hu |].
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD | reflexivity].
          + apply (proj2 (prov_nodeFibre _ _ _)); exact Hb.
          + apply PackageSetFibred.mem_tailFibre; split;
              [exact HuR | reflexivity].
        - eapply DepsProvider;
            [exact (DependencyRelFibred.tailFibre_subset _ _ _ HD)
            | exact (ProvidesRelFibred.nodeFibre_subset _ _ _ HP) | exact Hm].
        - eapply DepsDirect;
            [exact (DependencyRelFibred.tailFibre_subset _ _ _ HD)
            | apply (proj1 (prov_nodeFibre _ _ _)); exact Hb
            | exact Hu | exact (PackageSetFibred.tailFibre_subset _ _ _ HuR)].
      Qed.

    End Locality.

    Module Lifting.
      Definition liftReal (R' : Reduced.PackageSet.t) : PackageSet.t :=
        SOtp.filterMap tryInvPkg R'.

      Lemma mem_liftReal : forall R' p,
          PackageSet.In p (liftReal R') <->
          Reduced.PackageSet.In (embedPkg p) R'.
      Proof.
        unfold liftReal.
        exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
                 tryInvPkg_some).
      Qed.

      Definition tryVersion (u' : Version.t) : option V.t :=
        match u' with
        | Version.Orig u | Version.Provider _ _ (VTVal u) => Some u
        | Version.Provider _ _ VTTop => None
        end.

      Module SOtv := SetOps VersionOT V Reduced.VSet VSet.
      Definition liftVS (ws : Reduced.VSet.t) : VSet.t :=
        SOtv.filterMap tryVersion ws.

      Lemma mem_liftVS : forall ws u,
          VSet.In u (liftVS ws) <->
          Reduced.VSet.In (Version.Orig u) ws \/
          exists m w, Reduced.VSet.In (Version.Provider m w (VTVal u)) ws.
      Proof.
        intros ws u; unfold liftVS; rewrite SOtv.mem_filterMap; split.
        - intros [[u0 | m w [u0 |]] [H E]]; cbn in E; try discriminate E.
          + injection E as E; subst u0; left; exact H.
          + injection E as E; subst u0; right; exists m, w; exact H.
        - intros [H | (m & w & H)]; eexists; (split; [exact H | reflexivity]).
      Qed.

      Lemma liftVS_embedVS : forall vs, liftVS (embedVS vs) = vs.
      Proof.
        intro vs; apply VSet.ext; intro u; rewrite mem_liftVS.
        unfold embedVS; split.
        - intros [H | (m & w & H)]; apply SOvv.mem_map in H;
            destruct H as (u0 & Hu & E);
            [injection E as E; subst; exact Hu | discriminate E].
        - intro Hu; left; apply SOvv.mem_map; exists u.
          split; [exact Hu | reflexivity].
      Qed.

      Module SOpu := SetOps ProvidesElt V ProvidesRel VSet.
      Definition providedVersions (Pi : ProvidesRel.t) (n : N.t) : VSet.t :=
        SOpu.filterMap (fun '(_, (n', v)) =>
            match v with
            | VTVal u => if NEqb.eqb n' n then Some u else None
            | VTTop => None
            end)
          Pi.

      Lemma mem_providedVersions : forall Pi n u,
          VSet.In u (providedVersions Pi n) <->
          exists q, ProvidesRel.In (q, (n, VTVal u)) Pi.
      Proof.
        intros Pi n u; unfold providedVersions; rewrite SOpu.mem_filterMap.
        split.
        - intros [[q [n' [u0 |]]] [H E]]; cbn beta iota in E;
            [| discriminate E].
          apply if_some_iff in E; destruct E as [Hn E].
          apply NEqb.eqb_true_iff in Hn; subst; exists q; exact H.
        - intros [q H]; exists (q, (n, VTVal u)); split; [exact H |].
          cbn beta iota; rewrite NEqb.eqb_refl; reflexivity.
      Qed.

      Lemma liftVS_selectorVersions : forall R Pi n vs,
          liftVS (selectorVersions R Pi n vs) =
          VSet.inter vs
            (VSet.union (Source.versions R n) (providedVersions Pi n)).
      Proof.
        intros R Pi n vs; apply VSet.ext; intro u.
        rewrite mem_liftVS, VSet.inter_spec, VSet.union_spec,
          Source.mem_versions, mem_providedVersions; split.
        - intros [H | (m & w & H)]; apply mem_selectorVersions in H.
          + destruct H as [(m & w & v & _ & _ & E) | (u0 & Hu & HR & E)];
              [discriminate E |].
            injection E as E; subst; split; [exact Hu | left; exact HR].
          + destruct H as [(m0 & w0 & v & HP & Hm & E) | (u0 & _ & _ & E)];
              [| discriminate E].
            injection E as E1 E2 E3; subst.
            split; [exact Hm | right; exists (m0, w0); exact HP].
        - intros [Hu [HR | ([m w] & HP)]].
          + left; apply mem_selectorVersions; right; exists u; auto.
          + right; exists m, w; apply mem_selectorVersions; left.
            exists m, w, (VTVal u); auto.
      Qed.

      (* The core keeps an unprovided dependency's versions in full, and of
         a provided one only the versions that a real package or a provide
         can satisfy. *)
      Definition restrictVS (R : PackageSet.t) (Pi : ProvidesRel.t)
          (n : N.t) (vs : VSet.t) : VSet.t :=
        if provb Pi n vs
        then VSet.inter vs
               (VSet.union (Source.versions R n) (providedVersions Pi n))
        else vs.

      Module SOrr :=
        SetOps Source.DependencyElt Source.DependencyElt Source.DependencyRel
          Source.DependencyRel.
      Definition restrictProvided (R : PackageSet.t) (Pi : ProvidesRel.t)
          (D : Source.DependencyRel.t) : Source.DependencyRel.t :=
        SOrr.map (fun '(p, (n, vs)) => (p, (n, restrictVS R Pi n vs))) D.

      Lemma mem_restrictProvided : forall R Pi D p n vs,
          Source.DependencyRel.In (p, (n, vs)) (restrictProvided R Pi D) <->
          exists vs0, Source.DependencyRel.In (p, (n, vs0)) D /\
            vs = restrictVS R Pi n vs0.
      Proof.
        intros R Pi D p n vs; unfold restrictProvided; rewrite SOrr.mem_map.
        split.
        - intros [[p0 [n0 vs0]] [HD E]]; cbn beta iota in E.
          injection E as -> -> ->; exists vs0; split; [exact HD | reflexivity].
        - intros (vs0 & HD & ->); exists (p, (n, vs0)).
          split; [exact HD | reflexivity].
      Qed.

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

      Module SOld :=
        SetOps Reduced.DependencyElt Source.DependencyElt Reduced.DependencyRel
          Source.DependencyRel.
      Definition liftDeps (D' : Reduced.DependencyRel.t)
          : Source.DependencyRel.t :=
        SOld.filterMap (fun '(q, (h, ws)) =>
            match q, h with
            | (Name.Orig n', Version.Orig v),
              (Name.Orig n | Name.Selector _ n) =>
                Some ((n', v), (n, liftVS ws))
            | _, _ => None
            end)
          D'.

      Module SOlp :=
        SetOps Reduced.DependencyElt ProvidesElt Reduced.DependencyRel
          ProvidesRel.
      Definition liftProvides (D' : Reduced.DependencyRel.t) : ProvidesRel.t :=
        SOlp.filterMap (fun '(q, _) =>
            match q with
            | (Name.Selector _ n, Version.Provider m w v) =>
                Some ((m, w), (n, v))
            | _ => None
            end)
          D'.

      Definition lift (I' : Reduced.Inst) : option Inst :=
        match tryInvPkg (Reduced.inst_root I') with
        | Some r =>
            Some {| inst_real := liftReal (Reduced.inst_real I')
                  ; inst_deps := liftDeps (Reduced.inst_deps I')
                  ; inst_prov := liftProvides (Reduced.inst_deps I')
                  ; inst_root := r |}
        | None => None
        end.

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps :=
             restrictProvided (inst_real I) (inst_prov I) (inst_deps I)
         ; inst_prov := restrictRead (inst_deps I) (inst_prov I)
         ; inst_root := inst_root I |}.

      Theorem liftReal_reduceReal : forall I,
          liftReal (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intros [n v].
        rewrite mem_liftReal; split; [apply embedPkg_mem_real |].
        intro H; apply mem_reduceReal; exact (RealOrig _ _ _ n v H).
      Qed.

      Theorem liftDeps_reduceDeps : forall I,
          liftDeps (reduceDeps I) =
          restrictProvided (inst_real I) (inst_prov I) (inst_deps I).
      Proof.
        intro I; apply Source.DependencyRel.ext.
        intros [[n' v] [n vs]]; unfold liftDeps.
        rewrite SOld.mem_filterMap, mem_restrictProvided; split.
        - intros [[[[a | a b] [x | x y z]] [[c | c d] ws]] [Hy E]];
            cbn beta iota in E; try discriminate;
            injection E as <- <- <- <-; apply mem_reduceDeps in Hy.
          + inversion Hy as [a0 x0 c0 vs0 HD Hb | | |]; subst.
            exists vs0; split; [exact HD |].
            unfold restrictVS; destruct (provb (inst_prov I) c vs0) eqn:Hp;
              [apply provb_iff in Hp; contradiction |].
            apply liftVS_embedVS.
          + inversion Hy as [| a0 x0 c0 vs0 HD Hb | |]; subst.
            exists vs0; split; [exact HD |].
            unfold restrictVS; apply provb_iff in Hb; rewrite Hb.
            apply liftVS_selectorVersions.
        - intros (vs0 & HD & ->); destruct (provb (inst_prov I) n vs0) eqn:Hb.
          + exists ((Name.Orig n', Version.Orig v),
                    (Name.Selector (n', v) n,
                     selectorVersions (inst_real I) (inst_prov I) n vs0)).
            split; [apply mem_reduceDeps, DepsSelector;
                    [exact HD | apply provb_iff; exact Hb] |].
            cbn beta iota; unfold restrictVS; rewrite Hb,
              liftVS_selectorVersions; reflexivity.
          + exists ((Name.Orig n', Version.Orig v), (Name.Orig n, embedVS vs0)).
            split; [apply mem_reduceDeps, DepsOrig; [exact HD |] |].
            * rewrite <- provb_iff, Hb; discriminate.
            * cbn beta iota; unfold restrictVS; rewrite Hb, liftVS_embedVS;
                reflexivity.
      Qed.

      Theorem liftProvides_reduceDeps : forall I,
          liftProvides (reduceDeps I) =
          restrictRead (inst_deps I) (inst_prov I).
      Proof.
        intro I; apply ProvidesRel.ext; intros [[m w] [n v]].
        unfold liftProvides; rewrite SOlp.mem_filterMap, mem_restrictRead.
        split.
        - intros [[[[a | a b] [x | x y z]] h] [Hy E]]; cbn beta iota in E;
            try discriminate.
          injection E as <- <- <- <-; apply mem_reduceDeps in Hy.
          inversion Hy as [| | a0 b0 vs x0 y0 v0 HD HP Hm |]; subst.
          split; [assumption | do 2 eexists; split; eassumption].
        - intros [HP (p & vs & HD & Hm)].
          exists ((Name.Selector p n, Version.Provider m w v),
                  (Name.Orig m, Reduced.VSet.singleton (Version.Orig w))).
          split; [apply mem_reduceDeps; eapply DepsProvider; eassumption |].
          reflexivity.
      Qed.

      Theorem virtual_lift_reduce : forall I,
          lift (reduce I) = Some (normalForm I).
      Proof.
        intro I; unfold lift, reduce, normalForm.
        cbn [Reduced.inst_root Reduced.inst_real Reduced.inst_deps].
        rewrite tryInvPkg_embed, liftReal_reduceReal, liftDeps_reduceDeps,
          liftProvides_reduceDeps.
        reflexivity.
      Qed.

      Lemma restrictVS_subset : forall R Pi n vs u,
          VSet.In u (restrictVS R Pi n vs) -> VSet.In u vs.
      Proof.
        intros R Pi n vs u; unfold restrictVS; destruct (provb Pi n vs);
          [rewrite VSet.inter_spec; tauto | tauto].
      Qed.

      Lemma restrictVS_memTop : forall R Pi n vs v,
          MemTop v (restrictVS R Pi n vs) -> MemTop v vs.
      Proof.
        intros R Pi n vs [u |] H; [exact (restrictVS_subset _ _ _ _ _ H)
                                  | exact I].
      Qed.

      Lemma restrictVS_real : forall R Pi n vs u,
          VSet.In u vs -> PackageSet.In (n, u) R ->
          VSet.In u (restrictVS R Pi n vs).
      Proof.
        intros R Pi n vs u Hu HR; unfold restrictVS.
        destruct (provb Pi n vs); [| exact Hu].
        rewrite VSet.inter_spec, VSet.union_spec, Source.mem_versions; auto.
      Qed.

      Lemma restrictVS_provided : forall R Pi n vs q v,
          ProvidesRel.In (q, (n, v)) Pi -> MemTop v vs ->
          MemTop v (restrictVS R Pi n vs).
      Proof.
        intros R Pi n vs q [u |] HP Hm; [| exact I].
        unfold restrictVS; destruct (provb Pi n vs); [| exact Hm].
        cbn [MemTop]; rewrite VSet.inter_spec, VSet.union_spec,
          mem_providedVersions.
        split; [exact Hm | right; exists q; exact HP].
      Qed.

      Lemma restrictVS_unprovided : forall R Pi n vs,
          ~ Prov Pi n vs -> restrictVS R Pi n vs = vs.
      Proof.
        intros R Pi n vs Hb; unfold restrictVS.
        destruct (provb Pi n vs) eqn:E; [| reflexivity].
        apply provb_iff in E; contradiction.
      Qed.

      Lemma prov_restrict : forall R D Pi p n vs,
          Source.DependencyRel.In (p, (n, vs)) D ->
          Prov (restrictRead D Pi) n (restrictVS R Pi n vs) <-> Prov Pi n vs.
      Proof.
        intros R D Pi p n vs HD; unfold Prov; split.
        - intros (q & v & HP & Hm); apply mem_restrictRead in HP.
          exists q, v; split;
            [exact (proj1 HP) | exact (restrictVS_memTop _ _ _ _ _ Hm)].
        - intros (q & v & HP & Hm); exists q, v; split.
          + apply mem_restrictRead; split; [exact HP | exists p, vs; auto].
          + exact (restrictVS_provided _ _ _ _ _ _ HP Hm).
      Qed.

      Lemma restrictVS_idem : forall R D Pi p n vs,
          Source.DependencyRel.In (p, (n, vs)) D ->
          restrictVS R (restrictRead D Pi) n (restrictVS R Pi n vs) =
          restrictVS R Pi n vs.
      Proof.
        intros R D Pi p n vs HD.
        assert (Hb : provb (restrictRead D Pi) n (restrictVS R Pi n vs) =
                     provb Pi n vs).
        { apply Bool.eq_iff_eq_true; rewrite !provb_iff.
          exact (prov_restrict R D Pi p n vs HD). }
        unfold restrictVS at 1; rewrite Hb.
        destruct (provb Pi n vs) eqn:Hp; [| reflexivity].
        unfold restrictVS; rewrite Hp.
        apply VSet.ext; intro u.
        rewrite !VSet.inter_spec, !VSet.union_spec, !mem_providedVersions,
          !Source.mem_versions.
        split; [tauto |].
        intros [Hu Hor]; split; [split; assumption |].
        destruct Hor as [HR | (q & HP)]; [left; exact HR | right; exists q].
        apply mem_restrictRead; split; [exact HP |].
        exists p, vs; split; [exact HD | exact Hu].
      Qed.

      Lemma selectorVersions_restrict : forall R D Pi p n vs,
          Source.DependencyRel.In (p, (n, vs)) D ->
          selectorVersions R (restrictRead D Pi) n (restrictVS R Pi n vs) =
          selectorVersions R Pi n vs.
      Proof.
        intros R D Pi p n vs HD; apply Reduced.VSet.ext; intro u'.
        rewrite !mem_selectorVersions; split.
        - intros [(m & w & v & HP & Hm & ->) | (u & Hu & HR & ->)].
          + left; exists m, w, v; split;
              [exact (proj1 (proj1 (mem_restrictRead _ _ _ _ _) HP)) |].
            split; [exact (restrictVS_memTop _ _ _ _ _ Hm) | reflexivity].
          + right; exists u.
            split; [exact (restrictVS_subset _ _ _ _ _ Hu) | auto].
        - intros [(m & w & v & HP & Hm & ->) | (u & Hu & HR & ->)].
          + left; exists m, w, v; split;
              [apply mem_restrictRead; split; [exact HP | exists p, vs; auto]
              |].
            split; [exact (restrictVS_provided _ _ _ _ _ _ HP Hm)
                   | reflexivity].
          + right; exists u.
            split; [exact (restrictVS_real _ _ _ _ _ Hu HR) | auto].
      Qed.

      Theorem virtual_reduce_lift_reduce : forall I,
          reduceReal (normalForm I) = reduceReal I /\
          reduceDeps (normalForm I) = reduceDeps I.
      Proof.
        intros [R D Pi r]; split.
        - apply Reduced.PackageSet.ext; intro q; rewrite !mem_reduceReal.
          cbn [normalForm inst_real inst_deps inst_prov].
          split; intro H.
          + destruct H as [n v HR | p n vs m w v HD HP Hm
                          | p n vs u HD Hb Hu HR].
            * constructor; exact HR.
            * apply mem_restrictProvided in HD;
                destruct HD as (vs0 & HD & ->).
              apply mem_restrictRead in HP; destruct HP as [HP _].
              eapply RealProvider;
                [exact HD | exact HP | exact (restrictVS_memTop _ _ _ _ _ Hm)].
            * apply mem_restrictProvided in HD;
                destruct HD as (vs0 & HD & ->).
              eapply RealDirect;
                [exact HD | apply (prov_restrict R D Pi p n vs0 HD); exact Hb
                | exact (restrictVS_subset _ _ _ _ _ Hu) | exact HR].
          + destruct H as [n v HR | p n vs m w v HD HP Hm
                          | p n vs u HD Hb Hu HR].
            * constructor; exact HR.
            * eapply RealProvider;
                [apply mem_restrictProvided; exists vs;
                 split; [exact HD | reflexivity]
                | apply mem_restrictRead; split;
                  [exact HP | exists p, vs; auto]
                | exact (restrictVS_provided _ _ _ _ _ _ HP Hm)].
            * eapply RealDirect;
                [apply mem_restrictProvided; exists vs;
                 split; [exact HD | reflexivity]
                | apply (prov_restrict R D Pi p n vs HD); exact Hb
                | exact (restrictVS_real _ _ _ _ _ Hu HR) | exact HR].
        - apply Reduced.DependencyRel.ext; intro y; rewrite !mem_reduceDeps.
          cbn [normalForm inst_real inst_deps inst_prov].
          split; intro H.
          + destruct H as [n' v n vs HD Hb | n' v n vs HD Hb
                          | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR].
            * apply mem_restrictProvided in HD;
                destruct HD as (vs0 & HD & ->).
              rewrite (prov_restrict R D Pi _ n vs0 HD) in Hb.
              rewrite (restrictVS_unprovided R Pi n vs0 Hb).
              apply DepsOrig; assumption.
            * apply mem_restrictProvided in HD;
                destruct HD as (vs0 & HD & ->).
              rewrite (selectorVersions_restrict R D Pi _ n vs0 HD).
              apply DepsSelector; [exact HD |].
              apply (prov_restrict R D Pi _ n vs0 HD); exact Hb.
            * apply mem_restrictProvided in HD;
                destruct HD as (vs0 & HD & ->).
              apply mem_restrictRead in HP; destruct HP as [HP _].
              eapply DepsProvider;
                [exact HD | exact HP | exact (restrictVS_memTop _ _ _ _ _ Hm)].
            * apply mem_restrictProvided in HD;
                destruct HD as (vs0 & HD & ->).
              eapply DepsDirect;
                [exact HD | apply (prov_restrict R D Pi p n vs0 HD); exact Hb
                | exact (restrictVS_subset _ _ _ _ _ Hu) | exact HR].
          + destruct H as [n' v n vs HD Hb | n' v n vs HD Hb
                          | p n vs m w v HD HP Hm | p n vs u HD Hb Hu HR].
            * rewrite <- (restrictVS_unprovided R Pi n vs Hb).
              apply DepsOrig;
                [apply mem_restrictProvided; exists vs;
                 split; [exact HD | reflexivity] |].
              rewrite (prov_restrict R D Pi _ n vs HD); exact Hb.
            * rewrite <- (selectorVersions_restrict R D Pi _ n vs HD).
              apply DepsSelector;
                [apply mem_restrictProvided; exists vs;
                 split; [exact HD | reflexivity] |].
              apply (prov_restrict R D Pi _ n vs HD); exact Hb.
            * eapply DepsProvider;
                [apply mem_restrictProvided; exists vs;
                 split; [exact HD | reflexivity]
                | apply mem_restrictRead; split;
                  [exact HP | exists p, vs; auto]
                | exact (restrictVS_provided _ _ _ _ _ _ HP Hm)].
            * eapply DepsDirect;
                [apply mem_restrictProvided; exists vs;
                 split; [exact HD | reflexivity]
                | apply (prov_restrict R D Pi p n vs HD); exact Hb
                | exact (restrictVS_real _ _ _ _ _ Hu HR) | exact HR].
      Qed.

      Theorem virtual_lift_reduce_resolution_iff : forall I S rho,
          IsResolution (normalForm I) S rho <-> IsResolution I S rho.
      Proof.
        intros [R D Pi r] S rho.
        split; intros [Hsub Hroot Hclo Huniq Hps Hfun];
          constructor;
          cbn [normalForm inst_real inst_deps inst_prov inst_root] in *;
          try assumption.
        - intros p Hp n vs HD.
          destruct (Hclo p Hp n (restrictVS R Pi n vs))
            as [(u & Hu & HuS) | (m & w & HqS & v & Hm & HP & Hr)].
          + apply mem_restrictProvided; exists vs.
            split; [exact HD | reflexivity].
          + left; exists u.
            split; [exact (restrictVS_subset _ _ _ _ _ Hu) | exact HuS].
          + right; exists m, w; split; [exact HqS |].
            exists v; split; [exact (restrictVS_memTop _ _ _ _ _ Hm) |].
            split; [exact (proj1 (proj1 (mem_restrictRead _ _ _ _ _) HP))
                   | exact Hr].
        - intros p Hp n vs HD.
          apply mem_restrictProvided in HD; destruct HD as (vs0 & HD & ->).
          destruct (Hclo p Hp n vs0 HD)
            as [(u & Hu & HuS) | (m & w & HqS & v & Hm & HP & Hr)].
          + left; exists u; split; [| exact HuS].
            exact (restrictVS_real _ _ _ _ _ Hu (Hsub _ HuS)).
          + right; exists m, w; split; [exact HqS |].
            exists v; split; [exact (restrictVS_provided _ _ _ _ _ _ HP Hm) |].
            split; [| exact Hr].
            apply mem_restrictRead; split; [exact HP | exists p, vs0; auto].
      Qed.

      Theorem virtual_lift_reduce_idem : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intros [R D Pi r]; unfold normalForm;
          cbn [inst_real inst_deps inst_prov inst_root].
        assert (HD : restrictProvided R (restrictRead D Pi)
                       (restrictProvided R Pi D) = restrictProvided R Pi D).
        { apply Source.DependencyRel.ext; intros [p [n vs]].
          rewrite !mem_restrictProvided; split.
          - intros (vs1 & H & ->); apply mem_restrictProvided in H.
            destruct H as (vs0 & H & ->); exists vs0; split; [exact H |].
            exact (restrictVS_idem R D Pi p n vs0 H).
          - intros (vs0 & H & ->); exists (restrictVS R Pi n vs0); split.
            + apply mem_restrictProvided; exists vs0.
              split; [exact H | reflexivity].
            + symmetry; exact (restrictVS_idem R D Pi p n vs0 H). }
        assert (HP : restrictRead (restrictProvided R Pi D) (restrictRead D Pi)
                     = restrictRead D Pi).
        { apply ProvidesRel.ext; intros [q [n v]].
          rewrite !mem_restrictRead; split; [intros [H _]; exact H |].
          intros [H (p & vs & H' & Hm)].
          split; [split; [exact H | exists p, vs; auto] |].
          exists p, (restrictVS R Pi n vs); split;
            [apply mem_restrictProvided; exists vs; auto
            | exact (restrictVS_provided _ _ _ _ _ _ H Hm)]. }
        rewrite HD, HP; reflexivity.
      Qed.
    End Lifting.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := (PackageSet.t * ProviderRel.t)%type.
    Definition IsResolution (I : Inst) (S : Resolution) :=
      IsResolution I (fst S) (snd S).
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (I : Inst) :=
      Source.FunctionalInName (inst_deps I).
    Definition RetractionHyp (I : Inst) (S : Resolution) :=
      ProviderDependency (inst_deps I) (inst_prov I) (snd S).
    Definition ResolutionEq := @eq Resolution.
    Definition reduce := Reduction.reduce.
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :
        Resolution :=
      (Reduction.virtualResolution S, Reduction.providers I S).
    Definition encode (I : Inst) (S : Resolution) :=
      Reduction.coreResolution I (fst S) (snd S).
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.virtual_soundness I S.
    Definition completeness I S (H : CompletenessHyp I) :=
      Reduction.virtual_completeness I (fst S) (snd S) H.
    Definition retraction I S (H : IsResolution I S) (H' : RetractionHyp I S) :
        ResolutionEq (decode I (encode I S)) S :=
      let (E1, E2) := Reduction.virtual_retraction I (fst S) (snd S) H H' in
      eq_trans (f_equal2 pair E1 E2) (eq_sym (surjective_pairing S)).
  End AsReduction.

  Module AsLift
      <: Signatures.Lift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := unit.
    Definition liftInput (_ : Inst) := tt.
    Definition LiftReduceHyp (_ : Inst) := True.
    Definition ResolutionIffHyp (_ : Inst) (_ : AsReduction.Resolution) :=
      True.
    Definition lift (_ : LiftInput) := L.lift.
    Definition normalForm := L.normalForm.
    Definition lift_reduce I (_ : LiftReduceHyp I) :=
      L.virtual_lift_reduce I.
    Definition lift_reduce_resolution_iff I S (_ : ResolutionIffHyp I S) :=
      L.virtual_lift_reduce_resolution_iff I (fst S) (snd S).
    Definition lift_reduce_idem := L.virtual_lift_reduce_idem.
  End AsLift.
End Virtual.
