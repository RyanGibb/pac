From Stdlib Require Import MSets List Bool.
From PackageCalculus Require Import Prelude Core VersionFormula
  Semver Concurrent
  NpmCommon.
From PackageCalculus Require Signatures.

Create HintDb cmp_npm.
Create Rewrite HintDb cmp_npm.

Module Npm (N V : UsualOrderedType) (SemverMatch : SemverMatch V).
  (* Module application is generative, so the concurrent instance is the
     only one: every set keyed by source names goes through Source. *)
  Module SourceName := PairUOT N N.
  Module Concurrent := Concurrent SourceName V V.
  Module Source := Concurrent.Source.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Module IntermediateName := TripleUOT SourceName V SourceName.
  Module SightName := TripleUOT SourceName V N.
  Module LinkName := TripleUOT SourceName V SightName.
  Module DescriptorName := TripleUOT N N N.
  Module DescriptorNameFacts := UOTCompareFacts DescriptorName.
  Module PackageFacts := UOTCompareFacts Package.
  Module IntermediateNameFacts := UOTCompareFacts IntermediateName.
  Module SightNameFacts := UOTCompareFacts SightName.
  Module LinkNameFacts := UOTCompareFacts LinkName.
  Module VFacts := UOTCompareFacts V.
  #[local] Hint Rewrite PackageFacts.compare_eq_iff
    IntermediateNameFacts.compare_eq_iff
    SightNameFacts.compare_eq_iff LinkNameFacts.compare_eq_iff
      VFacts.compare_eq_iff
    DescriptorNameFacts.compare_eq_iff : cmp_npm.
  #[local] Hint Extern 1 =>
    cmp_by DescriptorNameFacts.compare_antisym : cmp_npm.
  #[local] Hint Extern 1 =>
    cmp_by DescriptorNameFacts.compare_lt_trans : cmp_npm.
  #[local] Hint Extern 1 => cmp_by PackageFacts.compare_antisym : cmp_npm.
  #[local] Hint Extern 1 =>
    cmp_by IntermediateNameFacts.compare_antisym : cmp_npm.
  #[local] Hint Extern 1 => cmp_by SightNameFacts.compare_antisym : cmp_npm.
  #[local] Hint Extern 1 => cmp_by LinkNameFacts.compare_antisym : cmp_npm.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_npm.
  #[local] Hint Extern 1 => cmp_by PackageFacts.compare_lt_trans : cmp_npm.
  #[local] Hint Extern 1 =>
    cmp_by IntermediateNameFacts.compare_lt_trans : cmp_npm.
  #[local] Hint Extern 1 => cmp_by SightNameFacts.compare_lt_trans : cmp_npm.
  #[local] Hint Extern 1 => cmp_by LinkNameFacts.compare_lt_trans : cmp_npm.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_npm.

  Module ReducedN.
    Inductive name : Type :=
    | Granular (k : SourceName.t) (w : V.t)
    | Intermediate (k : SourceName.t) (v : V.t) (k' : SourceName.t)
    | Sight (k : SourceName.t) (v : V.t) (n : N.t)
    | Link (k : SourceName.t) (v : V.t) (k' : SourceName.t) (u : V.t) (n : N.t)
    | Desc (a : N.t) (m : N.t) (s : N.t).
    Definition t := name.

    Definition rank (x : t) : nat :=
      match x with
      | Granular _ _ => 0 | Intermediate _ _ _ => 1
      | Sight _ _ _ => 2 | Link _ _ _ _ _ => 3 | Desc _ _ _ => 4
      end.

    Definition compare (x y : t) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq =>
          match x, y with
          | Granular k1 w1, Granular k2 w2 => Package.compare (k1, w1) (k2, w2)
          | Intermediate k1 v1 m1, Intermediate k2 v2 m2 =>
              IntermediateName.compare (k1, (v1, m1)) (k2, (v2, m2))
          | Sight k1 v1 a1, Sight k2 v2 a2 =>
              SightName.compare (k1, (v1, a1)) (k2, (v2, a2))
          | Link k1 v1 m1 u1 a1, Link k2 v2 m2 u2 a2 =>
              LinkName.compare (k1, (v1, (m1, (u1, a1))))
                (k2, (v2, (m2, (u2, a2))))
          | Desc a1 t1 s1, Desc a2 t2 s2 =>
              DescriptorName.compare (a1, (t1, s1)) (a2, (t2, s2))
          | _, _ => Eq
          end
      | c => c
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_npm. Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_npm. Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_npm. Qed.
  End ReducedN.

  Module ReducedV.
    Inductive version : Type :=
    | Orig (v : V.t)
    | Bot
    | Free.
    Definition t := version.

    Definition rank (x : t) : nat :=
      match x with Orig _ => 0 | Bot => 1 | Free => 2 end.

    Definition compare (x y : t) : comparison :=
      match Nat.compare (rank x) (rank y) with
      | Eq => match x, y with
              | Orig v1, Orig v2 => V.compare v1 v2
              | _, _ => Eq
              end
      | c => c
      end.

    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_npm. Qed.

    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_npm. Qed.

    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_npm. Qed.
  End ReducedV.

  Module ReducedN_OT := UOTFromCompare ReducedN.
  Module ReducedV_OT := UOTFromCompare ReducedV.
  Module Reduced := Core ReducedN_OT ReducedV_OT.
  Module SOvcv := SetOps V ReducedV_OT VSet Reduced.VSet.
  Module SOptp := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
  Module SOtpp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.

  Include NpmCommon N V VSet.
  Module SourceNameSet := FSetUOT SourceName.
  Module NSet := FSetUOT N.
  Module ReducedNSet := FSetUOT ReducedN_OT.

  Module VEqb := UOTEqb V.
  Module SourceNameEqb := UOTEqb SourceName.
  Module PackageEqb := UOTEqb Package.

  Module RealPackageSetSpecs := SetSpecs RealPackage RealPackageSet.

  Module SOkk := SetOps SourceName SourceName SourceNameSet SourceNameSet.
  Module SOnn := SetOps N N NSet NSet.
  Module SOhh := SetOps Reduced.Dependee Reduced.Dependee Reduced.DependeeSet
    Reduced.DependeeSet.
  Module SOnk := SetOps N SourceName NSet SourceNameSet.
  Module SOkp := SetOps SourceName Package SourceNameSet PackageSet.
  Module SOvp := SetOps V Package VSet PackageSet.
  Module SOpn := SetOps Package ReducedN_OT PackageSet ReducedNSet.
  Module SOnm := SetOps SourceName ReducedN_OT SourceNameSet ReducedNSet.
  Module SOam := SetOps N ReducedN_OT NSet ReducedNSet.
  Module SOvm := SetOps V ReducedN_OT VSet ReducedNSet.
  Module SOmt :=
    SetOps ReducedN_OT Reduced.Package ReducedNSet Reduced.PackageSet.
  Module SOwt :=
    SetOps ReducedV_OT Reduced.Package Reduced.VSet Reduced.PackageSet.
  Module SOhd :=
    SetOps Reduced.Dependee Reduced.DependencyElt Reduced.DependeeSet
    Reduced.DependencyRel.
  Module SOqd :=
    SetOps Reduced.Package Reduced.DependencyElt Reduced.PackageSet
    Reduced.DependencyRel.
  Module SOtp :=
    SetOps Reduced.Package Concurrent.ParentElt Reduced.PackageSet
    Concurrent.ParentRel.
  Module SOpt := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
  Module SOkt :=
    SetOps SourceName Reduced.Package SourceNameSet Reduced.PackageSet.
  Module SOvt := SetOps V Reduced.Package VSet Reduced.PackageSet.
  Module SOat := SetOps N Reduced.Package NSet Reduced.PackageSet.

  Module Semver := Semver V VSet SemverMatch.
  Include Semver.

  Record Dependency : Type := MkDep
    { d_dir : N.t
    ; d_name : N.t
    ; d_range : Range
    ; d_dev : bool
    ; d_desc : option N.t }.

  Record PeerDependency : Type := MkPeer
    { p_name : N.t
    ; p_range : Range
    ; p_optional : bool
    ; p_root : bool }.

  (* The relation fields are lists: they feed only the spec and the
     translation, and sets would demand a comparator for Range used
     nowhere. *)
  Record Inst : Type := MkInst
    { inst_real : RealPackageSet.t
    ; inst_deps : list (RealPackage.t * Dependency)
    ; inst_peers : list (RealPackage.t * PeerDependency)
    ; inst_ovr : list (N.t * Range)
    ; inst_root : RealPackage.t }.

  Definition keysOfL {A : Type} (f : A -> SourceName.t) (l : list A) :
      SourceNameSet.t :=
    SOkk.ofList (List.map f l).

  Lemma mem_keysOfL : forall (A : Type) (f : A -> SourceName.t) l k,
      SourceNameSet.In k (keysOfL f l) <-> exists a, In a l /\ f a = k.
  Proof.
    intros A f l k; unfold keysOfL; rewrite SOkk.mem_ofList, in_map_iff.
    split; intros [a [H1 H2]]; exists a; split; assumption.
  Qed.

  Definition namesOfL {A : Type} (f : A -> N.t) (l : list A) : NSet.t :=
    SOnn.ofList (List.map f l).

  Lemma mem_namesOfL : forall (A : Type) (f : A -> N.t) l n,
      NSet.In n (namesOfL f l) <-> exists a, In a l /\ f a = n.
  Proof.
    intros A f l n; unfold namesOfL; rewrite SOnn.mem_ofList, in_map_iff.
    split; intros [a [H1 H2]]; exists a; split; assumption.
  Qed.

  Definition depsOfL {A : Type} (f : A -> Reduced.Dependee.t) (l : list A)
    : Reduced.DependeeSet.t :=
    SOhh.ofList (List.map f l).

  Lemma mem_depsOfL : forall (A : Type) (f : A -> Reduced.Dependee.t) l h,
      Reduced.DependeeSet.In h (depsOfL f l) <-> exists a, In a l /\ f a = h.
  Proof.
    intros A f l h; unfold depsOfL; rewrite SOhh.mem_ofList, in_map_iff.
    split; intros [a [H1 H2]]; exists a; split; assumption.
  Qed.

  Definition override (I : Inst) (a : N.t) (rg : Range) : Range :=
    match lookupOvr (inst_ovr I) a with
    | Some rg' => rg'
    | None => rg
    end.

  Definition ovrDep (I : Inst) (d : Dependency) : Dependency :=
    match lookupOvr (inst_ovr I) (d_dir d) with
    | Some rg => MkDep (d_dir d) (d_dir d) rg (d_dev d) (d_desc d)
    | None => d
    end.

  Lemma ovrDep_dir : forall I d, d_dir (ovrDep I d) = d_dir d.
  Proof. intros I d; unfold ovrDep; destruct (lookupOvr _ _); reflexivity. Qed.

  Definition depActive (I : Inst) (p : RealPackage.t) (d : Dependency) : bool :=
    orb (negb (d_dev d)) (RealPackageEqb.eqb p (inst_root I)).

  Definition dependenciesOf (I : Inst) (p : RealPackage.t) : list Dependency :=
    List.map (ovrDep I)
      (List.filter (depActive I p) (ownedBy p (inst_deps I))).

  Fixpoint findDepL (l : list Dependency) (a : N.t) : option Dependency :=
    match l with
    | nil => None
    | d :: l' => if NEqb.eqb (d_dir d) a then Some d else findDepL l' a
    end.

  Definition slotOf (I : Inst) (p : RealPackage.t) (a : N.t) :
      option Dependency :=
    findDepL (dependenciesOf I p) a.

  Definition dirs (I : Inst) (p : RealPackage.t) : NSet.t :=
    namesOfL d_dir (dependenciesOf I p).

  Lemma findDepL_some : forall l a d,
      findDepL l a = Some d -> In d l /\ d_dir d = a.
  Proof.
    intros l a d; induction l as [| d' l IH]; simpl; [discriminate |].
    destruct (NEqb.eqb (d_dir d') a) eqn:Hd'.
    - intro H; injection H as <-.
      split; [left; reflexivity | apply NEqb.eqb_true_iff; exact Hd'].
    - intro H; destruct (IH H) as [H1 H2]; split; [right; exact H1 | exact H2].
  Qed.

  Lemma findDepL_none : forall l a,
      findDepL l a = None -> forall d, In d l -> d_dir d <> a.
  Proof.
    intros l a; induction l as [| d' l IH]; simpl; [intros _ d [] |].
    destruct (NEqb.eqb (d_dir d') a) eqn:Hd'; [discriminate |].
    intros H d [-> | Hd].
    - intro Hc; rewrite Hc, NEqb.eqb_refl in Hd'; discriminate.
    - exact (IH H d Hd).
  Qed.

  Definition slotKey (I : Inst) (p : RealPackage.t) (a : N.t) : SourceName.t :=
    match slotOf I p a with
    | Some d => (a, d_name d)
    | None => (a, a)
    end.

  Lemma slotKey_dir : forall I p a, exists m, slotKey I p a = (a, m).
  Proof.
    intros I p a; unfold slotKey; destruct (slotOf I p a); eexists; reflexivity.
  Qed.

  Definition slotCands (I : Inst) (p : RealPackage.t) (a : N.t)
    : VSet.t :=
    match slotOf I p a with
    | Some d => rangeEval (d_range d) (realVersions (inst_real I) (d_name d))
    | None => VSet.empty
    end.

  Lemma slotCands_real : forall I p a m v,
      slotKey I p a = (a, m) -> VSet.In v (slotCands I p a) ->
      RealPackageSet.In (m, v) (inst_real I).
  Proof.
    intros I p a m v Hk Hv; unfold slotCands, slotKey in *.
    destruct (slotOf I p a) as [d |]; [| destruct (SOrv.empty_in _ Hv)].
    injection Hk as <-.
    apply mem_rangeEval in Hv; destruct Hv as [Hv _].
    apply mem_realVersions; exact Hv.
  Qed.

  Definition peerDependenciesAt (I : Inst) (p : RealPackage.t) :
      list PeerDependency :=
    ownedBy p (inst_peers I).

  Definition peerNames (I : Inst) (p : RealPackage.t) : NSet.t :=
    namesOfL p_name (peerDependenciesAt I p).

  Lemma mem_peerNames : forall I p a,
      NSet.In a (peerNames I p) <->
      exists theta, In (p, theta) (inst_peers I) /\ p_name theta = a.
  Proof.
    intros I p a; unfold peerNames, peerDependenciesAt; rewrite mem_namesOfL.
    split; intros [theta [Hr He]]; exists theta; split; try exact He;
      apply in_ownedBy; exact Hr.
  Qed.

  Definition peerKeyAt (I : Inst) (p : RealPackage.t) (theta : PeerDependency) : SourceName.t :=
    slotKey I p (p_name theta).

  Definition peerCandsAt (I : Inst) (p : RealPackage.t)
      (theta : PeerDependency) : VSet.t :=
    let '(_, m) := peerKeyAt I p theta in
    rangeEval (override I (p_name theta) (p_range theta))
      (realVersions (inst_real I) m).

  Definition peerActive (I : Inst) (p : RealPackage.t) (theta : PeerDependency) : bool :=
    orb (negb (p_optional theta)) (NSet.mem (p_name theta) (dirs I p)).

  Definition activePeers (I : Inst) (p : RealPackage.t) (p' : RealPackage.t)
    : list PeerDependency :=
    List.filter (peerActive I p) (peerDependenciesAt I p').

  Definition base '(((_, m), v) : Package.t) : RealPackage.t := (m, v).

  Definition rootKey (I : Inst) : SourceName.t :=
    (fst (inst_root I), fst (inst_root I)).

  Definition rootPkg (I : Inst) : Package.t :=
    (rootKey I, snd (inst_root I)).

  Lemma base_rootPkg : forall I, base (rootPkg I) = inst_root I.
  Proof.
    intro I; unfold base, rootPkg, rootKey; destruct (inst_root I);
      reflexivity.
  Qed.

  Definition peerDirs (I : Inst) : NSet.t :=
    namesOfL (fun q => p_name (snd q)) (inst_peers I).

  Lemma peerDirs_peer : forall I p theta,
      In (p, theta) (inst_peers I) -> NSet.In (p_name theta) (peerDirs I).
  Proof.
    intros I p theta Hr; unfold peerDirs; apply mem_namesOfL.
    exists (p, theta); split; [exact Hr | reflexivity].
  Qed.

  Definition rootPeerDirs (I : Inst) : NSet.t :=
    namesOfL (fun q => p_name (snd q))
      (List.filter (fun q => p_root (snd q)) (inst_peers I)).

  Lemma mem_rootPeerDirs : forall I a,
      NSet.In a (rootPeerDirs I) <->
      exists p theta, In (p, theta) (inst_peers I) /\ p_root theta = true /\
        p_name theta = a.
  Proof.
    intros I a; unfold rootPeerDirs; rewrite mem_namesOfL; split.
    - intros [[p theta] [Hin E]]; apply List.filter_In in Hin.
      exists p, theta; split; [exact (proj1 Hin) | split; [exact (proj2 Hin) | exact E]].
    - intros [p [theta [Hin [Hr E]]]]; exists (p, theta); split; [| exact E].
      apply List.filter_In; split; assumption.
  Qed.

  Lemma rootPeerDirs_peerDirs : forall I a,
      NSet.In a (rootPeerDirs I) -> NSet.In a (peerDirs I).
  Proof.
    intros I a H; apply mem_rootPeerDirs in H; destruct H as [p [theta [Hin [_ <-]]]].
    exact (peerDirs_peer I p theta Hin).
  Qed.

  Definition childDirs (I : Inst) (q : Package.t) : NSet.t :=
    if PackageEqb.eqb q (rootPkg I)
    then NSet.union (dirs I (base q)) (peerDirs I)
    else dirs I (base q).

  Definition childKeys (I : Inst) (q : Package.t) : SourceNameSet.t :=
    SOnk.map (slotKey I (base q)) (childDirs I q).

  Definition holds (I : Inst) (q : Package.t) (n : N.t) : bool :=
    orb (PackageEqb.eqb q (rootPkg I)) (NSet.mem n (dirs I (base q))).

  Definition chains (I : Inst) (q : Package.t) (n : N.t) : bool :=
    andb (negb (PackageEqb.eqb q (rootPkg I)))
      (NSet.mem n (peerNames I (base q))).

  Definition dp (I : Inst) (q : Package.t) (n : N.t) : bool :=
    andb (chains I q n) (NSet.mem n (dirs I (base q))).

  Definition canBeAbsent (I : Inst) (q : Package.t) (n : N.t) : bool :=
    orb (andb (PackageEqb.eqb q (rootPkg I))
      (negb (NSet.mem n (dirs I (base q)))))
      (dp I q n).

  Definition selfb '(((a, m), _) : Package.t) (n : N.t) : bool :=
    andb (NEqb.eqb a n) (NEqb.eqb m n).

  Definition childCands (I : Inst) (q : Package.t)
      '((a, m) as k : SourceName.t) : VSet.t :=
    if SourceNameEqb.eqb k (slotKey I (base q) a)
    then if NSet.mem a (dirs I (base q))
         then slotCands I (base q) a
         else if chains I q a then VSet.empty
         else if andb (PackageEqb.eqb q (rootPkg I))
           (NSet.mem a (rootPeerDirs I))
              then realVersions (inst_real I) m
              else VSet.empty
    else VSet.empty.

  Definition keysOf (I : Inst) : SourceNameSet.t :=
    SourceNameSet.add (rootKey I)
      (SourceNameSet.union
         (keysOfL (fun q => (d_dir (snd q), d_name (ovrDep I (snd q))))
            (inst_deps I))
         (keysOfL (fun q => (p_name (snd q), p_name (snd q)))
            (inst_peers I))).

  Definition Available (I : Inst) '(((a, m), v) : Package.t) : Prop :=
    SourceNameSet.In (a, m) (keysOf I) /\
      RealPackageSet.In (m, v) (inst_real I).

  Definition realPkgs (I : Inst) : PackageSet.t :=
    SOkp.unionMap (fun '((_, m) as k) =>
        SOvp.map (fun v => (k, v)) (realVersions (inst_real I) m))
      (keysOf I).

  Lemma mem_realPkgs : forall I q,
      PackageSet.In q (realPkgs I) <-> Available I q.
  Proof.
    intros I [[a m] v]; unfold realPkgs, Available, base; simpl.
    rewrite SOkp.mem_unionMap; split.
    - intros [[a0 m0] [Hk0 Hm]]; apply SOvp.mem_map in Hm as [u [Hu He]].
      mem_destruct; split; [exact Hk0 | apply mem_realVersions; exact Hu].
    - intros [Hk Hb]; exists (a, m); split; [exact Hk |].
      apply SOvp.mem_map; exists v; split;
        [apply mem_realVersions; exact Hb | reflexivity].
  Qed.

  Definition Installs (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
      (q : Package.t) (k : SourceName.t) (u : V.t) : Prop :=
    PackageSet.In (k, u) S /\ Concurrent.ParentRel.In ((k, u), q) pi.

  Definition Shows (I : Inst) (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
      (sg : Package.t -> N.t -> option V.t) '((_, v) as q : Package.t)
      (n : N.t) (w : V.t) : Prop :=
    if chains I q n then sg q n = Some w
    else if holds I q n then Installs S pi q (slotKey I (base q) n) w
    else if selfb q n then w = v
    else False.

  Definition InPeerRanges (I : Inst) (q : Package.t)
      (p_c : RealPackage.t) (n : N.t)
      (w : V.t) : Prop :=
    forall theta, In (p_c, theta) (inst_peers I) -> p_name theta = n ->
      VSet.In w (peerCandsAt I (base q) theta).

  Definition ReadBelow (I : Inst) (S : PackageSet.t)
      (pi : Concurrent.ParentRel.t)
      (c : Package.t) (n : N.t) : Prop :=
    exists a'' m'' u'', Installs S pi c (a'', m'') u'' /\
      NSet.In n (peerNames I (m'', u'')).

  Definition plainCands (I : Inst) (n : N.t) (rg : Range) : VSet.t :=
    rangeEval (override I n rg) (realVersions (inst_real I) n).

  Fixpoint sightCandsL (I : Inst) (n : N.t) (l : list PeerDependency)
    : VSet.t :=
    match l with
    | nil => VSet.empty
    | theta :: l' =>
        if NEqb.eqb (p_name theta) n
        then VSet.union (plainCands I n (p_range theta)) (sightCandsL I n l')
        else sightCandsL I n l'
    end.

  Definition sightCands (I : Inst) (p_c : RealPackage.t) (n : N.t) : VSet.t :=
    VSet.union (sightCandsL I n (peerDependenciesAt I p_c)) (slotCands I p_c n).

  Definition Offers (I : Inst) (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
      (sg : Package.t -> N.t -> option V.t) (q c : Package.t)
        (n : N.t) (w : V.t)
    : Prop :=
    Shows I S pi sg q n w \/
    (dp I c n = true /\ (forall w', ~ Shows I S pi sg q n w') /\
     Installs S pi c (slotKey I (base c) n) w).

  Record IsResolution (I : Inst)
      (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
      (sg : Package.t -> N.t -> option V.t) : Prop :=
    { res_available : forall q, PackageSet.In q S -> Available I q
    ; res_root_mem : PackageSet.In (rootPkg I) S
    ; res_dir_unique :
        forall q a' m' u u', Installs S pi q (a', m') u ->
          Installs S pi q (a', m') u' -> u = u'
    ; res_slot_closure :
        forall q, PackageSet.In q S ->
        forall a, NSet.In a (dirs I (base q)) -> dp I q a = false ->
        exists u, VSet.In u (slotCands I (base q) a) /\
          Installs S pi q (slotKey I (base q) a) u
    ; res_slot_range :
        forall q, PackageSet.In q S ->
        forall a, NSet.In a (dirs I (base q)) ->
        forall u, Installs S pi q (slotKey I (base q) a) u ->
          VSet.In u (slotCands I (base q) a)
    ; res_parent_closure :
        forall a' m' u q, Concurrent.ParentRel.In (((a', m'), u), q) pi ->
          PackageSet.In ((a', m'), u) S /\ PackageSet.In q S /\
          SourceNameSet.In (a', m') (childKeys I q)
    ; res_root_dirs :
        forall a' m' u, Installs S pi (rootPkg I) (a', m') u ->
          ~ NSet.In a' (dirs I (inst_root I)) ->
          NSet.In a' (rootPeerDirs I)
    ; res_peer_local :
        forall q, PackageSet.In q S ->
        forall n, chains I q n = true -> dp I q n = false ->
        forall w, ~ Installs S pi q (slotKey I (base q) n) w
    ; res_peer_need :
        forall q, PackageSet.In q S ->
        forall a' m' u, Installs S pi q (a', m') u ->
        forall theta, In ((m', u), theta) (inst_peers I) ->
          p_optional theta = false ->
          dp I ((a', m'), u) (p_name theta) = false ->
        exists w, Shows I S pi sg q (p_name theta) w
    ; res_peer_reach :
        forall q, PackageSet.In q S ->
        forall a' m' u, Installs S pi q (a', m') u ->
        forall n w, NSet.In n (peerNames I (m', u)) ->
          Shows I S pi sg q n w -> InPeerRanges I q (m', u) n w /\
          (dp I ((a', m'), u) n = true -> VSet.In w (slotCands I (m', u) n))
    ; res_peer_sight :
        forall q, PackageSet.In q S ->
        forall a' m' u, Installs S pi q (a', m') u ->
        forall n, NSet.In n (peerNames I (m', u)) ->
          chains I ((a', m'), u) n = true ->
          ReadBelow I S pi ((a', m'), u) n ->
          (forall w, sg ((a', m'), u) n = Some w <->
             Offers I S pi sg q ((a', m'), u) n w) /\
          (forall w, Shows I S pi sg q n w -> slotKey I (base q) n = (n, n))
    ; res_peer_default :
        forall q, PackageSet.In q S ->
        forall a' m' u, Installs S pi q (a', m') u ->
        forall n, dp I ((a', m'), u) n = true ->
          ((exists w, Shows I S pi sg q n w) ->
           forall u',
             ~ Installs S pi ((a', m'), u) (slotKey I (m', u) n) u') /\
          ((forall w, ~ Shows I S pi sg q n w) ->
           exists u', VSet.In u' (slotCands I (m', u) n) /\
             Installs S pi ((a', m'), u) (slotKey I (m', u) n) u')
    ; res_default_sight :
        forall c, PackageSet.In c S ->
        forall n u', dp I c n = true -> ReadBelow I S pi c n ->
          Installs S pi c (slotKey I (base c) n) u' ->
          sg c n = Some u' /\ slotKey I (base c) n = (n, n)
    ; res_sight_range :
        forall c n w, sg c n = Some w -> VSet.In w (sightCands I (base c) n)
    ; res_desc_unique :
        forall q q' a' m' u u' d d' s, PackageSet.In q S ->
          PackageSet.In q' S ->
          Installs S pi q (a', m') u -> Installs S pi q' (a', m') u' ->
          slotOf I (base q) a' = Some d ->
          slotOf I (base q') a' = Some d' ->
          d_name d = m' -> d_name d' = m' ->
          d_desc d = Some s -> d_desc d' = Some s -> u = u'
    ; res_root_peer_install :
        forall theta, In (inst_root I, theta) (inst_peers I) ->
          p_optional theta = false ->
        exists u, VSet.In u (peerCandsAt I (inst_root I) theta) /\
          Installs S pi (rootPkg I) (peerKeyAt I (inst_root I) theta) u
    ; res_root_peer_satisfaction :
        forall theta, In (inst_root I, theta) (inst_peers I) ->
          p_optional theta = true ->
          NSet.In (p_name theta) (dirs I (inst_root I)) ->
        forall u, Installs S pi (rootPkg I) (peerKeyAt I (inst_root I) theta) u ->
          VSet.In u (peerCandsAt I (inst_root I) theta) }.

  Definition SightRead (I : Inst) (S : PackageSet.t)
      (pi : Concurrent.ParentRel.t)
      (sg : Package.t -> N.t -> option V.t) : Prop :=
    forall c n w, sg c n = Some w ->
      chains I c n = true /\ ReadBelow I S pi c n.

  Module Reduction.

    Definition embedPkg (q : Package.t) : Reduced.Package.t :=
      (ReducedN.Granular (fst q) (snd q), ReducedV.Orig (snd q)).

    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
        SOvcv.map ReducedV.Orig vs.

    Definition embedSet (S : PackageSet.t) : Reduced.PackageSet.t :=
        SOptp.map embedPkg S.

    Lemma mem_embedVS : forall vs v',
        Reduced.VSet.In v' (embedVS vs) <-> exists v, VSet.In v vs /\ v' =
          ReducedV.Orig v.
    Proof. intros vs v'; unfold embedVS; apply SOvcv.mem_map. Qed.

    Lemma orig_embedVS : forall vs w,
        Reduced.VSet.In (ReducedV.Orig w) (embedVS vs) <-> VSet.In w vs.
    Proof.
      intros vs w; rewrite mem_embedVS; split.
      - intros [w' [Hw E]]; injection E as ->; exact Hw.
      - intro Hw; exists w; split; [exact Hw | reflexivity].
    Qed.

    Lemma embedSet_gran : forall S p,
        Reduced.PackageSet.In p (embedSet S) <->
        exists (k : SourceName.t) (v : V.t), PackageSet.In (k, v) S /\
          p = (ReducedN.Granular k v, ReducedV.Orig v).
    Proof.
      intros S p; unfold embedSet; rewrite SOptp.mem_map; split.
      - intros [[k v] [Hp ->]]; exists k, v; split; [exact Hp | reflexivity].
      - intros [k [v [Hp ->]]]; exists (k, v); split; [exact Hp | reflexivity].
    Qed.

    Definition peerCands (I : Inst) (q c : Package.t) (theta : PeerDependency)
      : VSet.t :=
      if dp I c (p_name theta)
      then VSet.inter (peerCandsAt I (base q) theta)
             (slotCands I (base c) (p_name theta))
      else peerCandsAt I (base q) theta.

    Definition peerOpt (I : Inst) (c : Package.t)
        (theta : PeerDependency) : bool :=
      orb (p_optional theta) (dp I c (p_name theta)).

    Lemma peerCands_spec : forall I q c theta w,
        VSet.In w (peerCands I q c theta) <->
        VSet.In w (peerCandsAt I (base q) theta) /\
        (dp I c (p_name theta) = true ->
         VSet.In w (slotCands I (base c) (p_name theta))).
    Proof.
      intros I q c theta w; unfold peerCands.
      destruct (dp I c (p_name theta)); [rewrite VSet.inter_spec |]; split.
      - intros [H1 H2]; split; [exact H1 | intros _; exact H2].
      - intros [H1 H2]; split; [exact H1 | exact (H2 eq_refl)].
      - intro H; split; [exact H | discriminate].
      - intros [H _]; exact H.
    Qed.

    Definition linkCands (I : Inst) (q c : Package.t) (theta : PeerDependency)
      : Reduced.VSet.t :=
      if chains I q (p_name theta)
      then if peerOpt I c theta
           then Reduced.VSet.add ReducedV.Bot (embedVS (peerCands I q c theta))
           else embedVS (peerCands I q c theta)
      else if holds I q (p_name theta)
      then if andb (canBeAbsent I q (p_name theta)) (peerOpt I c theta)
           then Reduced.VSet.add ReducedV.Bot (embedVS (peerCands I q c theta))
           else embedVS (peerCands I q c theta)
      else if selfb q (p_name theta)
      then if VSet.mem (snd q) (peerCands I q c theta)
           then Reduced.VSet.singleton (ReducedV.Orig (snd q))
           else Reduced.VSet.empty
      else if peerOpt I c theta then Reduced.VSet.singleton ReducedV.Bot else
        Reduced.VSet.empty.

    Lemma mem_linkCands : forall I k v c theta w',
        Reduced.VSet.In w' (linkCands I (k, v) c theta) <->
        (chains I (k, v) (p_name theta) = true /\
           ((w' = ReducedV.Bot /\ peerOpt I c theta = true) \/
            exists w, VSet.In w (peerCands I (k, v) c theta) /\ w' =
              ReducedV.Orig w)) \/
        (chains I (k, v) (p_name theta) = false /\
           holds I (k, v) (p_name theta) = true /\
           ((w' = ReducedV.Bot /\ peerOpt I c theta = true /\
             canBeAbsent I (k, v) (p_name theta) = true) \/
            exists w, VSet.In w (peerCands I (k, v) c theta) /\ w' =
              ReducedV.Orig w)) \/
        (chains I (k, v) (p_name theta) = false /\
           holds I (k, v) (p_name theta) = false /\
           selfb (k, v) (p_name theta) = true /\
           VSet.In v (peerCands I (k, v) c theta) /\ w' =
             ReducedV.Orig v) \/
        (chains I (k, v) (p_name theta) = false /\
           holds I (k, v) (p_name theta) = false /\
           selfb (k, v) (p_name theta) = false /\
           peerOpt I c theta = true /\ w' = ReducedV.Bot).
    Proof.
      intros I k v c theta w'.
      unfold linkCands; cbv zeta.
      assert (He : forall u, Reduced.VSet.In u Reduced.VSet.empty <-> False)
        by (intro u; split; [apply SOvcv.empty_in | intros []]).
      destruct (chains I _ (p_name theta)) eqn:Hc.
      - destruct (peerOpt I c theta) eqn:Ho;
          rewrite ?Reduced.VSet.add_spec, mem_embedVS; split.
        + intros [E | H]; left; split; try reflexivity;
            [left; split; [exact E | reflexivity] | right; exact H].
        + intros [[_ [[E _] | H]] | [[E _] | [[E _] | [E _]]]];
            try discriminate E; [left; exact E | right; exact H].
        + intro H; left; split; [reflexivity | right; exact H].
        + intros [[_ [[_ E] | H]] | [[E _] | [[E _] | [E _]]]];
            try discriminate E; exact H.
      - destruct (holds I _ (p_name theta)) eqn:Hh.
        + destruct (andb (canBeAbsent I _ (p_name theta)) (peerOpt I c theta))
            eqn:Hlo.
          * apply Bool.andb_true_iff in Hlo; destruct Hlo as [Hl Ho].
            rewrite Reduced.VSet.add_spec, mem_embedVS; split.
            -- intro H; right; left; split; [reflexivity | split; [reflexivity |]].
               destruct H as [E | H]; [left; split; [exact E | split; assumption] |
                                       right; exact H].
            -- intros [[E _] | [[_ [_ H]] | [[_ [E _]] | [_ [E _]]]]];
                 try discriminate E.
               destruct H as [[E _] | H]; [left; exact E | right; exact H].
          * rewrite mem_embedVS; split.
            -- intro H; right; left.
               split; [reflexivity | split; [reflexivity | right; exact H]].
            -- intros [[E _] | [[_ [_ H]] | [[_ [E _]] | [_ [E _]]]]];
                 try discriminate E.
               destruct H as [[_ [Ho Hl]] | H]; [| exact H].
               rewrite Hl, Ho in Hlo; discriminate Hlo.
        + destruct (selfb _ (p_name theta)) eqn:Hs.
          * destruct (VSet.mem _ _) eqn:Hm.
            -- apply VSet.mem_spec in Hm.
               rewrite Reduced.VSet.singleton_spec; split.
               ++ intro E; right; right; left; repeat split; assumption.
               ++ intros [[E _] | [[_ [E _]] | [[_ [_ [_ [_ E]]]] | [_ [_ [E _]]]]]];
                    try discriminate E; exact E.
            -- rewrite He; split; [intros [] |].
               intros [[E _] | [[_ [E _]] | [[_ [_ [_ [Hin _]]]] | [_ [_ [E _]]]]]];
                 try discriminate E.
               apply VSet.mem_spec in Hin; cbn [snd] in Hm.
               rewrite Hin in Hm; discriminate Hm.
          * destruct (peerOpt I c theta) eqn:Ho.
            -- rewrite Reduced.VSet.singleton_spec; split.
               ++ intro E; right; right; right; repeat split; assumption.
               ++ intros [[E _] | [[_ [E _]] | [[_ [_ [E _]]] | [_ [_ [_ [_ E]]]]]]];
                    try discriminate E; exact E.
            -- rewrite He; split; [intros [] |].
               intros [[E _] | [[_ [E _]] | [[_ [_ [E _]]] | [_ [_ [_ [E _]]]]]]];
                 discriminate E.
    Qed.

    Lemma linkCands_orig : forall I q c theta w,
        Reduced.VSet.In (ReducedV.Orig w) (linkCands I q c theta) ->
        VSet.In w (peerCands I q c theta).
    Proof.
      intros I [k v] c theta w H; apply mem_linkCands in H.
      destruct H as [[_ [[E _] | [w' [Hw E]]]] |
                     [[_ [_ [[E _] | [w' [Hw E]]]]] |
                      [[_ [_ [_ [Hw E]]]] | [_ [_ [_ [_ E]]]]]]];
        try discriminate E; injection E as ->; exact Hw.
    Qed.

    Lemma linkCands_bot : forall I q c theta,
        Reduced.VSet.In ReducedV.Bot (linkCands I q c theta) ->
          peerOpt I c theta = true.
    Proof.
      intros I [k v] c theta H; apply mem_linkCands in H.
      destruct H as [[_ [[_ Ho] | [w' [_ E]]]] |
                     [[_ [_ [[_ [Ho _]] | [w' [_ E]]]]] |
                      [[_ [_ [_ [_ E]]]] | [_ [_ [_ [Ho _]]]]]]];
        try discriminate E; exact Ho.
    Qed.

    Lemma linkCands_free : forall I q c theta,
        ~ Reduced.VSet.In ReducedV.Free (linkCands I q c theta).
    Proof.
      intros I [k v] c theta H; apply mem_linkCands in H.
      destruct H as [[_ [[E _] | [w' [_ E]]]] |
                     [[_ [_ [[E _] | [w' [_ E]]]]] |
                      [[_ [_ [_ [_ E]]]] | [_ [_ [_ [_ E]]]]]]];
        discriminate E.
    Qed.

    Fixpoint linkVersL (I : Inst) (q c : Package.t) (n : N.t)
        (l : list PeerDependency) : Reduced.VSet.t :=
      match l with
      | nil => Reduced.VSet.empty
      | theta :: l' =>
          if NEqb.eqb (p_name theta) n
          then Reduced.VSet.union (linkCands I q c theta) (linkVersL I q c n l')
          else linkVersL I q c n l'
      end.

    Definition linkVers (I : Inst) (q c : Package.t) (n : N.t)
      : Reduced.VSet.t :=
      linkVersL I q c n (peerDependenciesAt I (base c)).

    Lemma mem_linkVersL : forall I q c n l v,
        Reduced.VSet.In v (linkVersL I q c n l) <->
        exists theta, In theta l /\ p_name theta = n /\
          Reduced.VSet.In v (linkCands I q c theta).
    Proof.
      intros I q c n l v; induction l as [| theta l IH]; cbn [linkVersL].
      - split; [intro H; destruct (SOvcv.empty_in _ H) | intros [theta [[] _]]].
      - destruct (NEqb.eqb (p_name theta) n) eqn:Hn.
        + apply NEqb.eqb_true_iff in Hn.
          rewrite Reduced.VSet.union_spec, IH; split.
          * intros [H | [theta' [Hr' H]]].
            -- exists theta; split; [left; reflexivity | split; [exact Hn | exact H]].
            -- exists theta'; split; [right; exact Hr' | exact H].
          * intros [theta' [[E | Hr'] [Hn' H]]].
            -- subst theta'; left; exact H.
            -- right; exists theta'; split; [exact Hr' | split; assumption].
        + rewrite IH; split.
          * intros [theta' [Hr' H]]; exists theta'; split; [right; exact Hr' | exact H].
          * intros [theta' [[E | Hr'] [Hn' H]]].
            -- subst theta'; rewrite Hn', NEqb.eqb_refl in Hn; discriminate Hn.
            -- exists theta'; split; [exact Hr' | split; assumption].
    Qed.

    Lemma mem_linkVers : forall I q c n v,
        Reduced.VSet.In v (linkVers I q c n) <->
        exists theta, In (base c, theta) (inst_peers I) /\ p_name theta = n /\
          Reduced.VSet.In v (linkCands I q c theta).
    Proof.
      intros I q c n v; unfold linkVers, peerDependenciesAt.
      rewrite mem_linkVersL; split; intros [theta [Hr H]]; exists theta;
        (split; [apply in_ownedBy; exact Hr | exact H]).
    Qed.

    Definition versions (I : Inst) (n : ReducedN.t) : Reduced.VSet.t :=
      match n with
      | ReducedN.Granular _ w => Reduced.VSet.singleton (ReducedV.Orig w)
      | ReducedN.Intermediate k v ((a, _) as k') =>
          if canBeAbsent I (k, v) a
          then Reduced.VSet.add ReducedV.Bot (embedVS (childCands I (k, v) k'))
          else embedVS (childCands I (k, v) k')
      | ReducedN.Sight (_, m) v n =>
          Reduced.VSet.add ReducedV.Bot
            (Reduced.VSet.add ReducedV.Free (embedVS (sightCands I (m, v) n)))
      | ReducedN.Link k v k' u n => linkVers I (k, v) (k', u) n
      | ReducedN.Desc _ m _ => embedVS (realVersions (inst_real I) m)
      end.

    Lemma versions_intermediate : forall I k v a m u',
        Reduced.VSet.In u' (versions I (ReducedN.Intermediate k v (a, m))) <->
        (u' = ReducedV.Bot /\ canBeAbsent I (k, v) a = true) \/
        exists u, VSet.In u (childCands I (k, v) (a, m)) /\ u' =
          ReducedV.Orig u.
    Proof.
      intros I k v a m u'; cbn [versions].
      destruct (canBeAbsent I (k, v) a);
        rewrite ?Reduced.VSet.add_spec, mem_embedVS.
      - split; [intros [E | H]; [left; split; [exact E | reflexivity] | right; exact H] |].
        intros [[E _] | H]; [left; exact E | right; exact H].
      - split; [intro H; right; exact H |].
        intros [[_ E] | H]; [discriminate E | exact H].
    Qed.

    Lemma orig_versions_intermediate : forall I k v a m u,
        Reduced.VSet.In (ReducedV.Orig u)
          (versions I (ReducedN.Intermediate k v (a, m))) <->
        VSet.In u (childCands I (k, v) (a, m)).
    Proof.
      intros I k v a m u; rewrite versions_intermediate; split.
      - intros [[E _] | [u' [Hu E]]]; [discriminate E | injection E as ->; exact Hu].
      - intro Hu; right; exists u; split; [exact Hu | reflexivity].
    Qed.

    Lemma versions_gran_real : forall I (k : SourceName.t) (w : V.t),
        Reduced.VSet.In (ReducedV.Orig w) (versions I (ReducedN.Granular k w)).
    Proof.
      intros I k w; cbn [versions]; apply Reduced.VSet.singleton_spec;
        reflexivity.
    Qed.

    Lemma childCands_chains : forall I q a m,
        chains I q a = true -> dp I q a = false ->
        childCands I q (a, m) = VSet.empty.
    Proof.
      intros I q a m H Hd; unfold dp in Hd; rewrite H in Hd; cbn [andb] in Hd.
      unfold childCands; rewrite Hd, H.
      destruct (SourceNameEqb.eqb (a, m) (slotKey I (base q) a)); reflexivity.
    Qed.

    Lemma childCands_root_dirs : forall I a m v,
        VSet.In v (childCands I (rootPkg I) (a, m)) ->
        ~ NSet.In a (dirs I (inst_root I)) ->
        NSet.In a (rootPeerDirs I).
    Proof.
      intros I a m v Hv Hnd; unfold childCands in Hv; rewrite base_rootPkg in Hv.
      destruct (SourceNameEqb.eqb (a, m) (slotKey I (inst_root I) a));
        [| destruct (SOrv.empty_in _ Hv)].
      destruct (NSet.mem a (dirs I (inst_root I))) eqn:Hd;
        [apply NSet.mem_spec in Hd; contradiction |].
      destruct (chains I (rootPkg I) a); [destruct (SOrv.empty_in _ Hv) |].
      rewrite PackageEqb.eqb_refl in Hv; cbn [andb] in Hv.
      destruct (NSet.mem a (rootPeerDirs I)) eqn:Hr;
        [apply NSet.mem_spec; exact Hr | destruct (SOrv.empty_in _ Hv)].
    Qed.

    Definition slotSet (I : Inst) (q : Package.t) (a : N.t) : Reduced.VSet.t :=
      if dp I q a
      then Reduced.VSet.add ReducedV.Bot (embedVS (slotCands I (base q) a))
      else embedVS (slotCands I (base q) a).

    Definition entryEdges (I : Inst) (q : Package.t)
      : Reduced.DependeeSet.t :=
      depsOfL (fun a =>
          (ReducedN.Intermediate (fst q) (snd q) (slotKey I (base q) a),
           slotSet I q a))
        (NSet.elements (dirs I (base q))).

    Definition rootPeerEdges (I : Inst) (q : Package.t)
      : Reduced.DependeeSet.t :=
      if PackageEqb.eqb q (rootPkg I)
      then depsOfL (fun theta =>
               (ReducedN.Intermediate (fst q) (snd q)
                (peerKeyAt I (base q) theta),
                embedVS (peerCandsAt I (base q) theta)))
             (activePeers I (base q) (base q))
      else Reduced.DependeeSet.empty.

    Definition linkEdges (I : Inst) (q : Package.t) '((_, m) as k : SourceName.t) (u : V.t)
      : Reduced.DependeeSet.t :=
      depsOfL (fun theta =>
          (ReducedN.Link (fst q) (snd q) k u (p_name theta), linkCands I q (k, u) theta))
        (peerDependenciesAt I (m, u)).

    Definition plainKey (I : Inst) (p : RealPackage.t) (a : N.t) : bool :=
      SourceNameEqb.eqb (slotKey I p a) (a, a).

    Definition sightSet (I : Inst) (q c : Package.t) (n : N.t) (w' : ReducedV.t)
      : Reduced.VSet.t :=
      match w' with
      | ReducedV.Orig w =>
          if plainKey I (base q) n
          then Reduced.VSet.add (ReducedV.Orig w)
            (Reduced.VSet.singleton ReducedV.Free)
          else Reduced.VSet.singleton ReducedV.Free
      | ReducedV.Bot =>
          if dp I c n
          then Reduced.VSet.add ReducedV.Free
                 (if plainKey I (base c) n
                  then embedVS (slotCands I (base c) n) else Reduced.VSet.empty)
          else Reduced.VSet.add ReducedV.Bot
            (Reduced.VSet.singleton ReducedV.Free)
      | ReducedV.Free => Reduced.VSet.singleton ReducedV.Free
      end.

    Definition dpEdges (I : Inst) (c : Package.t) (n : N.t) (w : ReducedV.t)
      : Reduced.DependeeSet.t :=
      if dp I c n
      then match w with
           | ReducedV.Orig _ =>
               Reduced.DependeeSet.singleton
                 (ReducedN.Intermediate (fst c) (snd c) (slotKey I (base c) n),
                  Reduced.VSet.singleton ReducedV.Bot)
           | ReducedV.Bot =>
               Reduced.DependeeSet.singleton
                 (ReducedN.Intermediate (fst c) (snd c) (slotKey I (base c) n),
                  embedVS (slotCands I (base c) n))
           | ReducedV.Free => Reduced.DependeeSet.empty
           end
      else Reduced.DependeeSet.empty.

    Definition ownSight (I : Inst) (q : Package.t)
        '((a, _) as k : SourceName.t) (u : V.t)
      : Reduced.DependeeSet.t :=
      if andb (dp I q a) (SourceNameEqb.eqb k (slotKey I (base q) a))
      then Reduced.DependeeSet.singleton
             (ReducedN.Sight (fst q) (snd q) a,
              if plainKey I (base q) a
              then Reduced.VSet.add (ReducedV.Orig u)
                (Reduced.VSet.singleton ReducedV.Free)
              else Reduced.VSet.singleton ReducedV.Free)
      else Reduced.DependeeSet.empty.

    Definition descEdges (I : Inst) (q : Package.t)
        '((a, m) : SourceName.t) (u : V.t)
      : Reduced.DependeeSet.t :=
      match slotOf I (base q) a with
      | Some d =>
          match d_desc d with
          | Some s =>
              if NEqb.eqb (d_name d) m
              then Reduced.DependeeSet.singleton
                     (ReducedN.Desc a m s,
                      Reduced.VSet.singleton (ReducedV.Orig u))
              else Reduced.DependeeSet.empty
          | None => Reduced.DependeeSet.empty
          end
      | None => Reduced.DependeeSet.empty
      end.

    Definition holderEdges (I : Inst) (q : Package.t) (n : N.t) (w : ReducedV.t)
      : Reduced.DependeeSet.t :=
      if chains I q n
      then Reduced.DependeeSet.singleton
             (ReducedN.Sight (fst q) (snd q) n, Reduced.VSet.singleton w)
      else if holds I q n
      then match w with
           | ReducedV.Free => Reduced.DependeeSet.empty
           | _ =>
               Reduced.DependeeSet.singleton
                 (ReducedN.Intermediate (fst q) (snd q) (slotKey I (base q) n),
                  Reduced.VSet.singleton w)
           end
      else Reduced.DependeeSet.empty.

    Definition holderName (I : Inst) (q : Package.t) (n : N.t) :
        option ReducedN.t :=
      if chains I q n then Some (ReducedN.Sight (fst q) (snd q) n)
      else if holds I q n
      then Some (ReducedN.Intermediate (fst q) (snd q) (slotKey I (base q) n))
      else None.

    Definition dependees (I : Inst) (p : Reduced.Package.t)
      : Reduced.DependeeSet.t :=
      match p with
      | (ReducedN.Granular k _, ReducedV.Orig v) =>
          Reduced.DependeeSet.union (entryEdges I (k, v))
            (rootPeerEdges I (k, v))
      | (ReducedN.Intermediate k v k', ReducedV.Orig u) =>
          Reduced.DependeeSet.add
            (ReducedN.Granular k' u, Reduced.VSet.singleton (ReducedV.Orig u))
            (Reduced.DependeeSet.union (linkEdges I (k, v) k' u)
               (Reduced.DependeeSet.union (ownSight I (k, v) k' u)
                  (descEdges I (k, v) k' u)))
      | (ReducedN.Link k v k' u n, w) =>
          Reduced.DependeeSet.add
            (ReducedN.Sight k' u n, sightSet I (k, v) (k', u) n w)
            (Reduced.DependeeSet.union (holderEdges I (k, v) n w)
               (dpEdges I (k', u) n w))
      | _ => Reduced.DependeeSet.empty
      end.

    Lemma mem_entryEdges : forall I k v h,
        Reduced.DependeeSet.In h (entryEdges I (k, v)) <->
        exists a, NSet.In a (dirs I (base (k, v))) /\
          h = (ReducedN.Intermediate k v (slotKey I (base (k, v)) a),
               slotSet I (k, v) a).
    Proof.
      intros I k v h; set (q := (k, v)).
      unfold entryEdges; rewrite mem_depsOfL.
      split; intros [a [Ha He]]; exists a; split;
        try (apply SOnn.elements_in; exact Ha);
        try (apply SOnn.elements_in in Ha; exact Ha);
        [symmetry; exact He | symmetry; exact He].
    Qed.

    Lemma mem_rootPeerEdges : forall I k v h,
        Reduced.DependeeSet.In h (rootPeerEdges I (k, v)) <->
        (k, v) = rootPkg I /\
        exists theta, In (base (k, v), theta) (inst_peers I) /\
          peerActive I (base (k, v)) theta = true /\
          h = (ReducedN.Intermediate k v (peerKeyAt I (base (k, v)) theta),
               embedVS (peerCandsAt I (base (k, v)) theta)).
    Proof.
      intros I k v h; set (q := (k, v)).
      unfold rootPeerEdges.
      rewrite SOhh.in_if_empty, PackageEqb.eqb_true_iff, mem_depsOfL.
      unfold activePeers, peerDependenciesAt; split.
      - intros [Hq [theta [Hr He]]]; split; [exact Hq |].
        apply List.filter_In in Hr; destruct Hr as [Hr Hact]; exists theta.
        split; [apply in_ownedBy; exact Hr | split; [exact Hact |]].
        symmetry; exact He.
      - intros [Hq [theta [Hr [Hact He]]]]; split; [exact Hq |].
        exists theta; split; [| symmetry; exact He].
        apply List.filter_In; split;
          [apply in_ownedBy; exact Hr | exact Hact].
    Qed.

    Lemma mem_linkEdges : forall I k v a m u h,
        Reduced.DependeeSet.In h (linkEdges I (k, v) (a, m) u) <->
        exists theta, In ((m, u), theta) (inst_peers I) /\
          h = (ReducedN.Link k v (a, m) u (p_name theta),
               linkCands I (k, v) ((a, m), u) theta).
    Proof.
      intros I k v a m u h; unfold linkEdges, peerDependenciesAt.
      rewrite mem_depsOfL; split; intros [theta [Hr He]]; exists theta;
        (split; [apply in_ownedBy; exact Hr | symmetry; exact He]).
    Qed.

    Lemma sightSet_free : forall I q c n w',
        Reduced.VSet.In ReducedV.Free (sightSet I q c n w').
    Proof.
      intros I q c n [w | |]; unfold sightSet;
        [destruct (plainKey I (base q) n) | destruct (dp I c n) |];
        rewrite ?Reduced.VSet.add_spec, ?Reduced.VSet.singleton_spec;
        solve [left; reflexivity | right; reflexivity | reflexivity].
    Qed.

    Lemma sightSet_orig : forall I q c n w w',
        Reduced.VSet.In w' (sightSet I q c n (ReducedV.Orig w)) <->
        w' = ReducedV.Free \/
          (w' = ReducedV.Orig w /\ slotKey I (base q) n = (n, n)).
    Proof.
      intros I q c n w w'; unfold sightSet, plainKey.
      destruct (SourceNameEqb.eqb (slotKey I (base q) n) (n, n)) eqn:Hp.
      - apply SourceNameEqb.eqb_true_iff in Hp.
        rewrite Reduced.VSet.add_spec, Reduced.VSet.singleton_spec; split.
        + intros [E | E]; [right; split; [exact E | exact Hp] | left; exact E].
        + intros [E | [E _]]; [right; exact E | left; exact E].
      - rewrite Reduced.VSet.singleton_spec; split; [intro E; left; exact E |].
        intros [E | [_ Hk]]; [exact E |].
        rewrite Hk, SourceNameEqb.eqb_refl in Hp; discriminate Hp.
    Qed.

    Lemma sightSet_bot : forall I q c n w,
        Reduced.VSet.In w (sightSet I q c n ReducedV.Bot) <->
        w = ReducedV.Free \/ (dp I c n = false /\ w = ReducedV.Bot) \/
        (dp I c n = true /\ exists u, w = ReducedV.Orig u /\
           VSet.In u (slotCands I (base c) n) /\ slotKey I (base c) n = (n, n)).
    Proof.
      intros I q c n w; unfold sightSet, plainKey.
      destruct (dp I c n) eqn:Hd.
      - destruct (SourceNameEqb.eqb (slotKey I (base c) n) (n, n)) eqn:Hp.
        + apply SourceNameEqb.eqb_true_iff in Hp.
          rewrite Reduced.VSet.add_spec, mem_embedVS; split.
          * intros [E | [u [Hu E]]]; [left; exact E |].
            right; right; split; [reflexivity |].
            exists u; split; [exact E | split; [exact Hu | exact Hp]].
          * intros [E | [[E _] | [_ [u [E [Hu _]]]]]];
              [left; exact E | discriminate E |].
            right; exists u; split; [exact Hu | exact E].
        + rewrite Reduced.VSet.add_spec; split.
          * intros [E | H]; [left; exact E | destruct (SOvcv.empty_in _ H)].
          * intros [E | [[E _] | [_ [u [_ [_ Hk]]]]]];
              [left; exact E | discriminate E |].
            rewrite Hk, SourceNameEqb.eqb_refl in Hp; discriminate Hp.
      - rewrite Reduced.VSet.add_spec, Reduced.VSet.singleton_spec; split.
        + intros [E | E]; [right; left; split; [reflexivity | exact E] | left; exact E].
        + intros [E | [[_ E] | [E _]]]; [right; exact E | left; exact E | discriminate E].
    Qed.

    Lemma mem_dpEdges : forall I k u n w' h,
        Reduced.DependeeSet.In h (dpEdges I (k, u) n w') <->
        dp I (k, u) n = true /\
        ((exists w, w' = ReducedV.Orig w /\
            h = (ReducedN.Intermediate k u (slotKey I (base (k, u)) n),
                 Reduced.VSet.singleton ReducedV.Bot)) \/
         (w' = ReducedV.Bot /\
            h = (ReducedN.Intermediate k u (slotKey I (base (k, u)) n),
                 embedVS (slotCands I (base (k, u)) n)))).
    Proof.
      intros I k u n w' h; set (c := (k, u)); unfold dpEdges.
      destruct (dp I c n) eqn:Hd.
      - destruct w' as [w | |]; rewrite ?SOhh.singleton_in; split.
        + intro E; split; [reflexivity | left; exists w; split; [reflexivity | exact E]].
        + intros [_ [[w' [_ E]] | [E _]]]; [exact E | discriminate E].
        + intro E; split; [reflexivity | right; split; [reflexivity | exact E]].
        + intros [_ [[w' [E _]] | [_ E]]]; [discriminate E | exact E].
        + intro H; destruct (SOhh.empty_in _ H).
        + intros [_ [[w' [E _]] | [E _]]]; discriminate E.
      - split; [intro H; destruct (SOhh.empty_in _ H) | intros [E _]; discriminate E].
    Qed.

    Lemma mem_ownSight : forall I k v a m u h,
        Reduced.DependeeSet.In h (ownSight I (k, v) (a, m) u) <->
        dp I (k, v) a = true /\ (a, m) = slotKey I (base (k, v)) a /\
        h = (ReducedN.Sight k v a,
             if plainKey I (base (k, v)) a
             then Reduced.VSet.add (ReducedV.Orig u)
               (Reduced.VSet.singleton ReducedV.Free)
             else Reduced.VSet.singleton ReducedV.Free).
    Proof.
      intros I k v a m u h; set (q := (k, v)); unfold ownSight.
      destruct (dp I q a) eqn:Hd;
        destruct (SourceNameEqb.eqb (a, m) (slotKey I (base q) a)) eqn:Hk;
        cbn [andb]; rewrite ?SOhh.singleton_in; split.
      - intro E; apply SourceNameEqb.eqb_true_iff in Hk;
          repeat split; assumption.
      - intros [_ [_ E]]; exact E.
      - intro H; destruct (SOhh.empty_in _ H).
      - intros [_ [E _]]; rewrite <- E, SourceNameEqb.eqb_refl in Hk;
          discriminate Hk.
      - intro H; destruct (SOhh.empty_in _ H).
      - intros [E _]; discriminate E.
      - intro H; destruct (SOhh.empty_in _ H).
      - intros [E _]; discriminate E.
    Qed.

    Lemma mem_descEdges : forall I q a m u h,
        Reduced.DependeeSet.In h (descEdges I q (a, m) u) <->
        exists d s, slotOf I (base q) a = Some d /\ d_name d = m /\
          d_desc d = Some s /\
          h = (ReducedN.Desc a m s, Reduced.VSet.singleton (ReducedV.Orig u)).
    Proof.
      intros I q a m u h; unfold descEdges.
      destruct (slotOf I (base q) a) as [d |] eqn:Hs.
      - destruct (d_desc d) as [s |] eqn:Hds.
        + destruct (NEqb.eqb (d_name d) m) eqn:Ht.
          * apply NEqb.eqb_true_iff in Ht; rewrite SOhh.singleton_in; split.
            -- intro E; exists d, s; repeat split; assumption.
            -- intros [d' [s' [E [_ [Es E']]]]]; injection E as <-.
               rewrite Hds in Es; injection Es as <-; exact E'.
          * split; [intro H; destruct (SOhh.empty_in _ H) |].
            intros [d' [s' [E [Et _]]]]; injection E as <-.
            rewrite Et, NEqb.eqb_refl in Ht; discriminate Ht.
        + split; [intro H; destruct (SOhh.empty_in _ H) |].
          intros [d' [s' [E [_ [Es _]]]]]; injection E as <-.
          rewrite Hds in Es; discriminate Es.
      - split; [intro H; destruct (SOhh.empty_in _ H) |
                intros [d' [s' [E _]]]; discriminate E].
    Qed.

    Lemma mem_holderEdges : forall I k v n w h,
        Reduced.DependeeSet.In h (holderEdges I (k, v) n w) <->
        (chains I (k, v) n = true /\
           h = (ReducedN.Sight k v n, Reduced.VSet.singleton w)) \/
        (chains I (k, v) n = false /\ holds I (k, v) n = true /\
           w <> ReducedV.Free /\
           h = (ReducedN.Intermediate k v (slotKey I (base (k, v)) n),
                Reduced.VSet.singleton w)).
    Proof.
      intros I k v n w h; set (q := (k, v)); unfold holderEdges.
      destruct (chains I q n) eqn:Hc.
      - rewrite SOhh.singleton_in; split.
        + intro E; left; split; [reflexivity | exact E].
        + intros [[_ E] | [E _]]; [exact E | discriminate E].
      - destruct (holds I q n) eqn:Hh.
        + destruct w as [w | |]; rewrite ?SOhh.singleton_in; split.
          * intro E; right; repeat split; [discriminate | exact E].
          * intros [[E _] | [_ [_ [_ E]]]]; [discriminate E | exact E].
          * intro E; right; repeat split; [discriminate | exact E].
          * intros [[E _] | [_ [_ [_ E]]]]; [discriminate E | exact E].
          * intro H; destruct (SOhh.empty_in _ H).
          * intros [[E _] | [_ [_ [E _]]]]; [discriminate E | contradiction E; reflexivity].
        + split; [intro H; destruct (SOhh.empty_in _ H) |].
          intros [[E _] | [_ [E _]]]; discriminate E.
    Qed.

    Lemma dependees_link : forall I k v k' u n w h,
        Reduced.DependeeSet.In h (dependees I (ReducedN.Link k v k' u n, w)) <->
        h = (ReducedN.Sight k' u n, sightSet I (k, v) (k', u) n w) \/
        Reduced.DependeeSet.In h (holderEdges I (k, v) n w) \/
        Reduced.DependeeSet.In h (dpEdges I (k', u) n w).
    Proof.
      intros I k v k' u n w h; cbn [dependees].
      rewrite SOhh.add_in, Reduced.DependeeSet.union_spec; reflexivity.
    Qed.

    Lemma dependees_intermediate : forall I k v k' u h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.Intermediate k v k', ReducedV.Orig u)) <->
        h = (ReducedN.Granular k' u,
             Reduced.VSet.singleton (ReducedV.Orig u)) \/
        Reduced.DependeeSet.In h (linkEdges I (k, v) k' u) \/
        Reduced.DependeeSet.In h (ownSight I (k, v) k' u) \/
        Reduced.DependeeSet.In h (descEdges I (k, v) k' u).
    Proof.
      intros I k v k' u h; cbn [dependees].
      rewrite SOhh.add_in, !Reduced.DependeeSet.union_spec; reflexivity.
    Qed.

    Definition descOf (d : Dependency) : list ReducedN.t :=
      match d_desc d with
      | Some s => ReducedN.Desc (d_dir d) (d_name d) s :: nil
      | None => nil
      end.

    Definition descNames (I : Inst) : ReducedNSet.t :=
      SOpn.ofList
        (List.flat_map (fun e => descOf (ovrDep I (snd e))) (inst_deps I)).

    Lemma mem_descNames : forall I n,
        ReducedNSet.In n (descNames I) <->
        exists p d, In (p, d) (inst_deps I) /\ In n (descOf (ovrDep I d)).
    Proof.
      intros I n; unfold descNames; rewrite SOpn.mem_ofList, in_flat_map.
      split.
      - intros [[p d] [Hin E]]; exists p, d; split; assumption.
      - intros [p [d [Hin E]]]; exists (p, d); split; assumption.
    Qed.

    Lemma in_descOf : forall d a m s,
        In (ReducedN.Desc a m s) (descOf d) <->
        d_desc d = Some s /\ d_dir d = a /\ d_name d = m.
    Proof.
      intros d a m s; unfold descOf.
      destruct (d_desc d) as [s' |]; cbn [In]; split.
      - intros [E | []]; injection E as -> -> ->; repeat split.
      - intros [E [-> ->]]; injection E as ->; left; reflexivity.
      - intros [].
      - intros [E _]; discriminate E.
    Qed.

    Lemma descOf_desc : forall d n, In n (descOf d) -> exists a m s, n = ReducedN.Desc a m s.
    Proof.
      intros d n; unfold descOf; destruct (d_desc d) as [s |]; cbn [In];
        [intros [<- | []]; exists (d_dir d), (d_name d), s; reflexivity | intros []].
    Qed.

    Definition pkgNames (I : Inst) : ReducedNSet.t :=
      ReducedNSet.union
        (SOpn.map (fun q => ReducedN.Granular (fst q) (snd q)) (realPkgs I))
        (ReducedNSet.union
           (SOpn.unionMap (fun q =>
                SOnm.map (fun k => ReducedN.Intermediate (fst q) (snd q) k)
                  (childKeys I q))
              (realPkgs I))
           (ReducedNSet.union
              (SOpn.unionMap (fun q =>
                   SOam.map (fun n => ReducedN.Sight (fst q) (snd q) n)
                     (peerNames I (base q)))
                 (realPkgs I))
              (SOpn.unionMap (fun q =>
                   SOnm.unionMap (fun '((_, m) as k) =>
                       SOvm.unionMap (fun u =>
                           SOam.map (fun n =>
                                     ReducedN.Link (fst q) (snd q) k u n)
                             (peerNames I (m, u)))
                         (realVersions (inst_real I) m))
                     (childKeys I q))
                 (realPkgs I)))).

    Definition reducedNames (I : Inst) : ReducedNSet.t :=
      ReducedNSet.union (descNames I) (pkgNames I).

    Definition ReducedName (I : Inst) (n : ReducedN.t) : Prop :=
      match n with
      | ReducedN.Granular k w => PackageSet.In (k, w) (realPkgs I)
      | ReducedN.Intermediate k v k' =>
          PackageSet.In (k, v) (realPkgs I) /\
            SourceNameSet.In k' (childKeys I (k, v))
      | ReducedN.Sight ((_, m) as k) v n' =>
          PackageSet.In (k, v) (realPkgs I) /\ NSet.In n' (peerNames I (m, v))
      | ReducedN.Link k v ((_, m) as k') u n' =>
          PackageSet.In (k, v) (realPkgs I) /\
            SourceNameSet.In k' (childKeys I (k, v)) /\
          VSet.In u (realVersions (inst_real I) m) /\
          NSet.In n' (peerNames I (m, u))
      | ReducedN.Desc a m s =>
          exists p d, In (p, d) (inst_deps I) /\
            In (ReducedN.Desc a m s) (descOf (ovrDep I d))
      end.

    Lemma mem_pkgNames : forall I n,
        ReducedNSet.In n (pkgNames I) <->
        ReducedName I n /\ (forall a m s, n <> ReducedN.Desc a m s).
    Proof.
      intros I n; unfold pkgNames.
      rewrite !ReducedNSet.union_spec, SOpn.mem_map, !SOpn.mem_unionMap.
      assert (Hl : forall q,
                 ReducedNSet.In n
                   (SOnm.unionMap (fun '((_, m) as k) =>
                        SOvm.unionMap (fun u =>
                            SOam.map
                              (fun n' => ReducedN.Link (fst q) (snd q) k u n')
                              (peerNames I (m, u)))
                          (realVersions (inst_real I) m))
                      (childKeys I q)) <->
                 exists a0 m0 u n', SourceNameSet.In (a0, m0) (childKeys I q) /\
                   VSet.In u (realVersions (inst_real I) m0) /\
                   NSet.In n' (peerNames I (m0, u)) /\
                   n = ReducedN.Link (fst q) (snd q) (a0, m0) u n').
      { intro q; rewrite SOnm.mem_unionMap; split.
        - intros [[a0 m0] [Hk H]]; cbn beta iota in H.
          apply SOvm.mem_unionMap in H; destruct H as [u [Hu H]].
          apply SOam.mem_map in H; destruct H as [n' [Hn' E]].
          exists a0, m0, u, n'; repeat split; assumption.
        - intros [a0 [m0 [u [n' [Hk [Hu [Hn' E]]]]]]].
          exists (a0, m0); split; [exact Hk |]; cbn beta iota.
          apply SOvm.mem_unionMap; exists u; split; [exact Hu |].
          apply SOam.mem_map; exists n'; split; [exact Hn' | exact E]. }
      setoid_rewrite Hl; clear Hl.
      setoid_rewrite SOnm.mem_map; setoid_rewrite SOam.mem_map.
      destruct n as [k w | k v k' | [a0 m0] v n | k v [a0 m0] u n | a m s];
        cbn [ReducedName]; split.
      - intros [[[k' w'] [Hq E]] | [[q [_ [k' [_ E]]]] |
                 [[q [_ [n [_ E]]]] | [q [_ [a0 [m0 [u [n [_ [_ [_ E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E as -> ->.
        split; [exact Hq | intros a m s E; discriminate E].
      - intros [H _]; left; exists (k, w); split; [exact H | reflexivity].
      - intros [[q [_ E]] | [[[k'' v'] [Hq [k''' [Hk''' E]]]] |
                 [[q [_ [n [_ E]]]] | [q [_ [a0 [m0 [u [n [_ [_ [_ E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E as -> -> ->.
        split; [split; assumption | intros a m s E; discriminate E].
      - intros [[Hq Hk'] _]; right; left; exists (k, v); split; [exact Hq |].
        exists k'; split; [exact Hk' | reflexivity].
      - intros [[q [_ E]] | [[q [_ [k [_ E]]]] |
                 [[[k' v'] [Hq [n' [Hn' E]]]] |
                  [q [_ [a1 [m1 [u [n' [_ [_ [_ E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E; clear E; intros; subst.
        split; [split; assumption | intros a m s E; discriminate E].
      - intros [[Hq Hn] _]; right; right; left; exists ((a0, m0), v); split; [exact Hq |].
        exists n; split; [exact Hn | reflexivity].
      - intros [[q [_ E]] | [[q [_ [k' [_ E]]]] |
                 [[q [_ [n' [_ E]]]] |
                  [[k' v'] [Hq [a1 [m1 [u' [n' [Hm [Hu [Hn' E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E; clear E; intros; subst.
        split; [repeat split; assumption | intros a m s E; discriminate E].
      - intros [[Hq [Hm [Hu Hn]]] _]; right; right; right; exists (k, v).
        split; [exact Hq |]; exists a0, m0, u, n.
        repeat split; assumption.
      - intros [[q [_ E]] | [[q [_ [k [_ E]]]] |
                 [[q [_ [n [_ E]]]] |
                  [q [_ [a1 [m1 [u' [n [_ [_ [_ E]]]]]]]]]]]]; discriminate E.
      - intros [_ H]; destruct (H a m s eq_refl).
    Qed.

    Lemma mem_reducedNames : forall I n,
        ReducedNSet.In n (reducedNames I) <-> ReducedName I n.
    Proof.
      intros I n; unfold reducedNames.
      rewrite ReducedNSet.union_spec, mem_descNames, mem_pkgNames.
      destruct n as [k w | k v k' | [a0 m0] v n | k v [a0 m0] u n | a m s];
        cbn [ReducedName];
        split;
        try (intros [[p [d [_ E]]] | [H _]];
             [destruct (descOf_desc _ _ E) as [? [? [? E']]]; discriminate E'
             | exact H]);
        try (intro H; right; split; [exact H | intros a' m' s' E; discriminate E]).
      - intros [H | [_ H]]; [exact H | destruct (H a m s eq_refl)].
      - intro H; left; exact H.
    Qed.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (realPkgs I))
        (Reduced.PackageSet.union
           (SOpt.unionMap (fun q =>
                SOkt.unionMap (fun '((a, _) as k) =>
                    SOwt.map (fun u =>
                              (ReducedN.Intermediate (fst q) (snd q) k, u))
                      (if canBeAbsent I q a
                       then Reduced.VSet.add ReducedV.Bot
                         (embedVS (childCands I q k))
                       else embedVS (childCands I q k)))
                  (childKeys I q))
              (realPkgs I))
           (Reduced.PackageSet.union
              (SOpt.unionMap (fun c =>
                   SOat.unionMap (fun n =>
                       SOwt.map (fun w => (ReducedN.Sight (fst c) (snd c) n, w))
                         (Reduced.VSet.add ReducedV.Bot
                            (Reduced.VSet.add ReducedV.Free
                               (embedVS (sightCands I (base c) n)))))
                     (peerNames I (base c)))
                 (realPkgs I))
              (Reduced.PackageSet.union
                 (SOpt.unionMap (fun q =>
                      SOkt.unionMap (fun '((_, m) as k) =>
                          SOvt.unionMap (fun u =>
                              SOat.unionMap (fun n =>
                                  SOwt.map
                                    (fun w => (ReducedN.Link (fst q) (snd q) k u n, w))
                                    (linkVers I q (k, u) n))
                                (peerNames I (m, u)))
                            (realVersions (inst_real I) m))
                        (childKeys I q))
                    (realPkgs I))
                 (SOmt.unionMap (fun n =>
                      match n with
                      | ReducedN.Desc _ m _ =>
                          SOwt.map (fun u => (n, u))
                            (embedVS (realVersions (inst_real I) m))
                      | _ => Reduced.PackageSet.empty
                      end)
                    (descNames I))))).

    Lemma mem_reduceReal : forall I q',
        Reduced.PackageSet.In q' (reduceReal I) <->
        (exists (k : SourceName.t) (v : V.t),
          PackageSet.In (k, v) (realPkgs I) /\
           q' = (ReducedN.Granular k v, ReducedV.Orig v)) \/
        (exists k v a m u', PackageSet.In (k, v) (realPkgs I) /\
           SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           ((u' = ReducedV.Bot /\ canBeAbsent I (k, v) a = true) \/
            exists u, VSet.In u (childCands I (k, v) (a, m)) /\ u' =
              ReducedV.Orig u) /\
           q' = (ReducedN.Intermediate k v (a, m), u')) \/
        (exists k u n w', PackageSet.In (k, u) (realPkgs I) /\
           NSet.In n (peerNames I (base (k, u))) /\
           (w' = ReducedV.Bot \/ w' = ReducedV.Free \/
            exists w, VSet.In w (sightCands I (base (k, u)) n) /\ w' =
              ReducedV.Orig w) /\
           q' = (ReducedN.Sight k u n, w')) \/
        (exists k v a m u n w, PackageSet.In (k, v) (realPkgs I) /\
           SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           VSet.In u (realVersions (inst_real I) m) /\
           NSet.In n (peerNames I (m, u)) /\
           Reduced.VSet.In w (linkVers I (k, v) ((a, m), u) n) /\
           q' = (ReducedN.Link k v (a, m) u n, w)) \/
        (exists a m s u, ReducedNSet.In (ReducedN.Desc a m s) (descNames I) /\
           VSet.In u (realVersions (inst_real I) m) /\
           q' = (ReducedN.Desc a m s, ReducedV.Orig u)).
    Proof.
      intros I q'; unfold reduceReal.
      rewrite !Reduced.PackageSet.union_spec, embedSet_gran.
      assert (Hint : forall q a m u',
                 Reduced.VSet.In u' (if canBeAbsent I q a
                              then Reduced.VSet.add ReducedV.Bot (embedVS (childCands I q (a, m)))
                              else embedVS (childCands I q (a, m))) <->
                 (u' = ReducedV.Bot /\ canBeAbsent I q a = true) \/
                 exists u, VSet.In u (childCands I q (a, m)) /\ u' =
                   ReducedV.Orig u)
        by (intros [k v] a m u'; exact (versions_intermediate I k v a m u')).
      assert (Hsight : forall c n w',
                 Reduced.VSet.In w'
                   (Reduced.VSet.add ReducedV.Bot
                    (Reduced.VSet.add ReducedV.Free
                                (embedVS (sightCands I (base c) n)))) <->
                 w' = ReducedV.Bot \/ w' = ReducedV.Free \/
                 exists w, VSet.In w (sightCands I (base c) n) /\ w' =
                   ReducedV.Orig w)
        by (intros c n w'; rewrite !Reduced.VSet.add_spec, mem_embedVS;
          reflexivity).
      split.
      - intros [H | [H | [H | [H | H]]]].
        + left; exact H.
        + apply SOpt.mem_unionMap in H; destruct H as [[k v] [Hp H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOwt.mem_map in H; destruct H as [u' [Hu' ->]].
          apply Hint in Hu'.
          right; left; exists k, v, a, m, u'.
          exact (conj Hp (conj Hm (conj Hu' eq_refl))).
        + apply SOpt.mem_unionMap in H; destruct H as [[k u] [Hc H]].
          apply SOat.mem_unionMap in H; destruct H as [n [Hn H]].
          apply SOwt.mem_map in H; destruct H as [w' [Hw' ->]].
          apply Hsight in Hw'.
          right; right; left; exists k, u, n, w'.
          exact (conj Hc (conj Hn (conj Hw' eq_refl))).
        + apply SOpt.mem_unionMap in H; destruct H as [[k v] [Hp H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOvt.mem_unionMap in H; destruct H as [u [Hu H]].
          apply SOat.mem_unionMap in H; destruct H as [n [Hn H]].
          apply SOwt.mem_map in H; destruct H as [w [Hw ->]].
          right; right; right; left; exists k, v, a, m, u, n, w.
          exact (conj Hp (conj Hm (conj Hu (conj Hn (conj Hw eq_refl))))).
        + apply SOmt.mem_unionMap in H; destruct H as [n [Hn H]].
          destruct n as [k w | k v k' | k v n | k v k' u n | a m s];
            cbn beta iota in H; try destruct (SOwt.empty_in _ H).
          apply SOwt.mem_map in H; destruct H as [u' [Hu' ->]].
          apply mem_embedVS in Hu'; destruct Hu' as [u [Hu ->]].
          right; right; right; right; exists a, m, s, u.
          exact (conj Hn (conj Hu eq_refl)).
      - intros [H | [[k [v [a [m [u' [Hp [Hm [Hu' ->]]]]]]]] |
                 [[k [u [n [w' [Hc [Hn [Hw' ->]]]]]]] |
                  [[k [v [a [m [u [n [w [Hp [Hm [Hu [Hn [Hw ->]]]]]]]]]]]] |
                   [a [m [s [u [Hd [Hu ->]]]]]]]]]].
        + left; exact H.
        + right; left; apply SOpt.mem_unionMap; exists (k, v).
          split; [exact Hp |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOwt.mem_map; exists u'; split;
            [apply Hint; exact Hu' | reflexivity].
        + right; right; left; apply SOpt.mem_unionMap; exists (k, u);
            split; [exact Hc |].
          apply SOat.mem_unionMap; exists n; split; [exact Hn |].
          apply SOwt.mem_map; exists w'; split;
            [apply Hsight; exact Hw' | reflexivity].
        + right; right; right; left; apply SOpt.mem_unionMap;
            exists (k, v); split; [exact Hp |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOvt.mem_unionMap; exists u; split; [exact Hu |].
          apply SOat.mem_unionMap; exists n; split; [exact Hn |].
          apply SOwt.mem_map; exists w; split; [exact Hw | reflexivity].
        + right; right; right; right; apply SOmt.mem_unionMap.
          exists (ReducedN.Desc a m s); split; [exact Hd | cbn beta iota].
          apply SOwt.mem_map; exists (ReducedV.Orig u); split;
            [apply orig_embedVS; exact Hu | reflexivity].
    Qed.

    Lemma reduced_reduceReal : forall I n' v',
        Reduced.PackageSet.In (n', v') (reduceReal I) -> ReducedName I n'.
    Proof.
      intros I n' v' H; apply mem_reduceReal in H.
      destruct H as
          [[k [v [Hp E]]] |
           [[k [v [a [m [u' [Hp [Hm [_ E]]]]]]]] |
            [[[a m] [v [n [w' [Hc [Hn [_ E]]]]]]] |
             [[k [v [a [m [u [n [w [Hp [Hm [Hu [Hn [_ E]]]]]]]]]]]] |
              [a [m [s [u [Hd [_ E]]]]]]]]]];
        injection E as -> _; cbn [ReducedName fst snd].
      - exact Hp.
      - split; assumption.
      - split; assumption.
      - repeat split; assumption.
      - apply mem_descNames; exact Hd.
    Qed.

    Lemma versions_reduceReal : forall I n,
        ReducedName I n -> Reduced.versions (reduceReal I) n = versions I n.
    Proof.
      intros I n Hn; apply Reduced.VSet.ext; intro v''.
      rewrite Reduced.mem_versions, mem_reduceReal.
      destruct n as [k w | k v [a m] | [a m] v n | k v [a m] u n | a m s];
        cbn [ReducedName] in Hn;
        (split;
         [intros [[k' [v' [Hp E]]] |
                  [[k' [v' [a' [m' [u' [Hp [Hm [Hu' E]]]]]]]] |
                   [[k' [v' [n' [w' [Hc [Ha [Hw' E]]]]]]] |
                    [[k' [v' [a' [m' [u' [n' [w'
                       [Hp [Hm [Hu [Ha [Hw' E]]]]]]]]]]]] |
                     [a' [m' [s' [u' [Hd [Hu E]]]]]]]]]];
          try discriminate E; cbn [fst snd] in E; injection E; intros; subst
         | ]).
      - apply versions_gran_real.
      - intro Hv''; cbn [versions] in Hv''.
        apply Reduced.VSet.singleton_spec in Hv''; subst v''.
        left; exists k, w; split; [exact Hn | reflexivity].
      - apply versions_intermediate; exact Hu'.
      - intro Hv''; apply versions_intermediate in Hv''; destruct Hn as [Hp Hm].
        right; left; exists k, v, a, m, v''.
        exact (conj Hp (conj Hm (conj Hv'' eq_refl))).
      - cbn [versions]; rewrite !Reduced.VSet.add_spec, mem_embedVS; exact Hw'.
      - intro Hv''; cbn [versions] in Hv''.
        rewrite !Reduced.VSet.add_spec, mem_embedVS in Hv'';
          destruct Hn as [Hp Ha].
        right; right; left; exists (a, m), v, n, v''.
        exact (conj Hp (conj Ha (conj Hv'' eq_refl))).
      - exact Hw'.
      - intro Hv''; destruct Hn as [Hp [Hm [Hu Ha]]].
        right; right; right; left; exists k, v, a, m, u, n, v''.
        exact (conj Hp (conj Hm (conj Hu (conj Ha (conj Hv'' eq_refl))))).
      - cbn [versions]; apply orig_embedVS; exact Hu.
      - intro Hv''; cbn [versions] in Hv''; apply mem_embedVS in Hv''.
        destruct Hv'' as [u [Hu ->]].
        right; right; right; right; exists a, m, s, u.
        split; [apply mem_descNames; exact Hn | split; [exact Hu | reflexivity]].
    Qed.

    Definition depEdges (p : Reduced.Package.t) (hs : Reduced.DependeeSet.t) :
        Reduced.DependencyRel.t :=
      SOhd.map (fun h => (p, h)) hs.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      SOqd.unionMap (fun p => depEdges p (dependees I p)) (reduceReal I).

    Lemma mem_reduceDeps : forall I p h,
        Reduced.DependencyRel.In (p, h) (reduceDeps I) <->
        Reduced.PackageSet.In p (reduceReal I) /\
        Reduced.DependeeSet.In h (dependees I p).
    Proof.
      intros I p h; unfold reduceDeps; rewrite SOqd.mem_unionMap; split.
      - intros [p0 [Hs0 Hm]]; unfold depEdges in Hm.
        apply SOhd.mem_map in Hm; mem_destruct; split; assumption.
      - intros [Hs Hh]; exists p; split; [exact Hs |].
        unfold depEdges; apply SOhd.mem_map.
        exists h; split; [exact Hh | reflexivity].
    Qed.

    Definition embedRoot (I : Inst) : Reduced.Package.t := embedPkg (rootPkg I).

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedRoot I).

    Definition tryInvPkg (p : Reduced.Package.t) : option Package.t :=
      match p with
      | (ReducedN.Granular k w, ReducedV.Orig v) =>
          if VEqb.eqb w v then Some (k, v) else None
      | _ => None
      end.

    Definition npmResolution (S : Reduced.PackageSet.t) : PackageSet.t :=
      SOtpp.filterMap tryInvPkg S.

    Lemma mem_npmResolution : forall S q,
        PackageSet.In q (npmResolution S) <->
          Reduced.PackageSet.In (embedPkg q) S.
    Proof.
      intros S q; unfold npmResolution; apply SOtpp.mem_filterMap_inv.
      - intros [k v]; unfold tryInvPkg, embedPkg; cbn [fst snd].
        rewrite VEqb.eqb_refl; reflexivity.
      - intros [[k w | k v m | k v n | k v m u n | a m s] [x | |]] [k' v'] H;
          cbn [tryInvPkg] in H; try discriminate H.
        destruct (VEqb.eqb w x) eqn:E; [| discriminate H].
        apply VEqb.eqb_true_iff in E; subst w.
        injection H as <- <-; reflexivity.
    Qed.

    Definition parents (S : Reduced.PackageSet.t) : Concurrent.ParentRel.t :=
      SOtp.filterMap
        (fun p => match p with
                  | (ReducedN.Intermediate k v k', ReducedV.Orig u) =>
                      if Reduced.PackageSet.mem (embedPkg (k, v)) S
                      then Some ((k', u), (k, v))
                      else None
                  | _ => None
                  end)
        S.

    Lemma mem_parents : forall S k' u k v,
        Concurrent.ParentRel.In ((k', u), (k, v)) (parents S) <->
        Reduced.PackageSet.In (ReducedN.Intermediate k v k', ReducedV.Orig u)
          S /\
        Reduced.PackageSet.In (embedPkg (k, v)) S.
    Proof.
      intros S k' u k v.
      unfold parents; rewrite SOtp.mem_filterMap; split.
      - intros [[n w] [Hs He]]; destruct n as [k'' w' | k'' v' k''' | | | ];
          destruct w as [u' | |]; try discriminate He.
        cbn beta iota in He; apply if_some_iff in He as [Hm He].
        injection He as <- <- <- <-.
        split; [exact Hs | apply Reduced.PackageSet.mem_spec; exact Hm].
      - intros [H1 H2].
        exists (ReducedN.Intermediate k v k', ReducedV.Orig u); split;
          [exact H1 |].
        apply if_some_iff; split;
          [apply Reduced.PackageSet.mem_spec; exact H2 |].
        reflexivity.
    Qed.

    Definition isSightOf '((k', u) : Package.t) (n : N.t)
        (p : Reduced.Package.t) : bool :=
      match p with
      | (ReducedN.Sight k v n', ReducedV.Orig _) =>
          andb (SourceNameEqb.eqb k k')
            (andb (VEqb.eqb v u) (NEqb.eqb n' n))
      | _ => false
      end.

    Definition sight (S : Reduced.PackageSet.t) (c : Package.t) (n : N.t) :
        option V.t :=
      match List.find (isSightOf c n) (Reduced.PackageSet.elements S) with
      | Some (_, ReducedV.Orig w) => Some w
      | _ => None
      end.

    Lemma isSightOf_true : forall k u n p,
        isSightOf (k, u) n p = true ->
        exists w, p = (ReducedN.Sight k u n, ReducedV.Orig w).
    Proof.
      intros k u n [[k' w | k' v m | k' v n' | k' v m u' n' | b m s] [x | |]];
        cbn [isSightOf]; try discriminate.
      rewrite !Bool.andb_true_iff, SourceNameEqb.eqb_true_iff,
        VEqb.eqb_true_iff,
        NEqb.eqb_true_iff.
      intros [-> [-> ->]]; exists x; reflexivity.
    Qed.

    Lemma sight_some : forall S k u n w,
        sight S (k, u) n = Some w ->
        Reduced.PackageSet.In (ReducedN.Sight k u n, ReducedV.Orig w) S.
    Proof.
      intros S k u n w; unfold sight.
      destruct (List.find (isSightOf (k, u) n)
                  (Reduced.PackageSet.elements S)) as [p |] eqn:Hf;
        [| discriminate].
      apply List.find_some in Hf; destruct Hf as [Hin Hp].
      destruct (isSightOf_true _ _ _ _ Hp) as [w' ->].
      intro H; injection H as ->; apply SOtp.elements_in; exact Hin.
    Qed.

    Lemma sight_in : forall S k u n w,
        Reduced.VersionUnique S ->
        Reduced.PackageSet.In (ReducedN.Sight k u n, ReducedV.Orig w) S ->
        sight S (k, u) n = Some w.
    Proof.
      intros S k u n w Hu Hin; unfold sight.
      destruct (List.find (isSightOf (k, u) n)
                  (Reduced.PackageSet.elements S)) as [p |] eqn:Hf.
      - apply List.find_some in Hf; destruct Hf as [Hs Hp].
        destruct (isSightOf_true _ _ _ _ Hp) as [w' ->].
        apply SOtp.elements_in in Hs.
        pose proof (Hu _ _ _ Hs Hin) as E; injection E as ->; reflexivity.
      - exfalso.
        pose proof (List.find_none _ _ Hf _ (proj2 (SOtp.elements_in _ _) Hin))
          as E.
        cbn [isSightOf] in E.
        rewrite SourceNameEqb.eqb_refl, VEqb.eqb_refl, NEqb.eqb_refl in E.
        discriminate E.
    Qed.

    Lemma dependees_embedPkg : forall I q,
        dependees I (embedPkg q) =
        Reduced.DependeeSet.union (entryEdges I q) (rootPeerEdges I q).
    Proof.
      intros I [k v]; unfold embedPkg; cbn [fst snd].
      reflexivity.
    Qed.

    Lemma dependees_gran : forall I k v,
        dependees I (ReducedN.Granular k v, ReducedV.Orig v) =
        Reduced.DependeeSet.union (entryEdges I (k, v))
          (rootPeerEdges I (k, v)).
    Proof.
      intros I k v; reflexivity.
    Qed.

    Lemma dep_met : forall I S p n vs,
        Reduced.IsResolution (reduce I) S ->
        Reduced.PackageSet.In p S ->
        Reduced.DependeeSet.In (n, vs) (dependees I p) ->
        exists v, Reduced.VSet.In v vs /\ Reduced.PackageSet.In (n, v) S.
    Proof.
      unfold reduce.
      intros I S p n vs [Hsub _ Hdep _] Hs Hh.
      apply (Hdep p Hs n vs); apply mem_reduceDeps.
      split; [exact (Hsub _ Hs) | exact Hh].
    Qed.

    Lemma exit_selected : forall I S k v k' u,
        Reduced.IsResolution (reduce I) S ->
        Reduced.PackageSet.In (ReducedN.Intermediate k v k', ReducedV.Orig u)
          S ->
        Reduced.PackageSet.In (embedPkg (k', u)) S.
    Proof.
      unfold reduce.
      intros I S k v k' u Hres Hin.
      destruct (dep_met I S _
        (ReducedN.Granular k' u) (Reduced.VSet.singleton (ReducedV.Orig u))
                  Hres Hin) as [w [Hw HwS]].
      { cbn [dependees]; apply SOhh.add_in; left; reflexivity. }
      apply Reduced.VSet.singleton_spec in Hw; subst w; exact HwS.
    Qed.

    Lemma mem_slotSet : forall I q a u',
        Reduced.VSet.In u' (slotSet I q a) <->
        (u' = ReducedV.Bot /\ dp I q a = true) \/
        exists u, VSet.In u (slotCands I (base q) a) /\ u' = ReducedV.Orig u.
    Proof.
      intros I q a u'; unfold slotSet.
      destruct (dp I q a); rewrite ?Reduced.VSet.add_spec, mem_embedVS; split.
      - intros [E | H]; [left; split; [exact E | reflexivity] | right; exact H].
      - intros [[E _] | H]; [left; exact E | right; exact H].
      - intro H; right; exact H.
      - intros [[_ E] | H]; [discriminate E | exact H].
    Qed.

    Lemma entry_selected : forall I S k v a,
        Reduced.IsResolution (reduce I) S ->
        Reduced.PackageSet.In (embedPkg (k, v)) S ->
        NSet.In a (dirs I (base (k, v))) ->
        exists u, Reduced.VSet.In u (slotSet I (k, v) a) /\
          Reduced.PackageSet.In
            (ReducedN.Intermediate k v (slotKey I (base (k, v)) a), u) S.
    Proof.
      unfold reduce.
      intros I S k v a Hres Hq Ha; set (q := (k, v)) in *.
      destruct (dep_met I S _
                  (ReducedN.Intermediate (fst q) (snd q) (slotKey I (base q) a))
                   (slotSet I q a) Hres Hq)
        as [u [Hu HuS]].
      { rewrite dependees_embedPkg.
        apply Reduced.DependeeSet.union_spec; left; apply mem_entryEdges.
        exists a; split; [exact Ha | reflexivity]. }
      exists u; split; assumption.
    Qed.

    Lemma root_peer_selected : forall I S theta,
        Reduced.IsResolution (reduce I) S ->
        In (inst_root I, theta) (inst_peers I) ->
        peerActive I (inst_root I) theta = true ->
        let '(k, v) := rootPkg I in
        exists u, VSet.In u (peerCandsAt I (inst_root I) theta) /\
          Reduced.PackageSet.In
            (ReducedN.Intermediate k v (peerKeyAt I (inst_root I) theta),
             ReducedV.Orig u) S.
    Proof.
      unfold reduce.
      intros I S theta Hres Hr Hact.
      destruct (dep_met I S (embedRoot I)
                  (ReducedN.Intermediate (fst (rootPkg I)) (snd (rootPkg I))
                     (peerKeyAt I (inst_root I) theta))
                   (embedVS (peerCandsAt I (inst_root I) theta))
                  Hres (Reduced.res_root_mem _ _ Hres))
        as [u' [Hu' Hu'S]].
      { unfold embedRoot; rewrite dependees_embedPkg.
        apply Reduced.DependeeSet.union_spec; right.
        apply (proj2 (mem_rootPeerEdges I (rootKey I) (snd (inst_root I)) _)).
        split; [reflexivity |].
        change (base (rootKey I, snd (inst_root I))) with (base (rootPkg I)).
        rewrite base_rootPkg.
        exists theta; split; [exact Hr | split; [exact Hact | reflexivity]]. }
      apply mem_embedVS in Hu'; destruct Hu' as [u [Hu ->]].
      cbv beta iota delta [rootPkg]; exists u; split; assumption.
    Qed.

    Lemma link_selected : forall I S k v a m u theta,
        Reduced.IsResolution (reduce I) S ->
        Reduced.PackageSet.In
          (ReducedN.Intermediate k v (a, m), ReducedV.Orig u) S ->
        In ((m, u), theta) (inst_peers I) ->
        exists w, Reduced.VSet.In w (linkCands I (k, v) ((a, m), u) theta) /\
          Reduced.PackageSet.In (ReducedN.Link k v (a, m) u (p_name theta), w)
            S.
    Proof.
      unfold reduce.
      intros I S k v a m u theta Hres Hin Hr.
      destruct (dep_met I S _
                  (ReducedN.Link k v (a, m) u (p_name theta))
                   (linkCands I (k, v) ((a, m), u) theta)
                 Hres Hin)
        as [w [Hw HwS]].
      { apply dependees_intermediate; right; left.
        apply mem_linkEdges; exists theta; split; [exact Hr | reflexivity]. }
      exists w; split; assumption.
    Qed.

    Lemma link_in_cands : forall I S k v a m u n w,
        Reduced.IsResolution (reduce I) S ->
        Reduced.PackageSet.In
          (ReducedN.Intermediate k v (a, m), ReducedV.Orig u) S ->
        Reduced.PackageSet.In (ReducedN.Link k v (a, m) u n, w) S ->
        forall theta, In ((m, u), theta) (inst_peers I) -> p_name theta = n ->
        Reduced.VSet.In w (linkCands I (k, v) ((a, m), u) theta).
    Proof.
      unfold reduce.
      intros I S k v a m u n w Hres Hin Hl theta Hr Hn; subst n.
      destruct (link_selected I S k v a m u theta Hres Hin Hr)
        as [w' [Hw' Hw'S]].
      rewrite (Reduced.res_version_unique _ _ Hres _ _ _ Hl Hw'S);
        exact Hw'.
    Qed.

    Lemma link_shows_iff : forall I S k v a m u n w',
        Reduced.IsResolution (reduce I) S ->
        Reduced.PackageSet.In (embedPkg (k, v)) S ->
        Reduced.PackageSet.In
          (ReducedN.Intermediate k v (a, m), ReducedV.Orig u) S ->
        NSet.In n (peerNames I (m, u)) ->
        Reduced.PackageSet.In (ReducedN.Link k v (a, m) u n, w') S ->
        forall w,
          Shows I (npmResolution S) (parents S) (sight S) (k, v) n w <->
          w' = ReducedV.Orig w.
    Proof.
      unfold reduce.
      intros I S k v a m u n w' Hres Hq Hi Ha Hl w.
      pose proof (Reduced.res_version_unique _ _ Hres) as Huniq.
      apply mem_peerNames in Ha; destruct Ha as [theta [Hr Hn]].
      pose proof (link_in_cands I S k v a m u n w' Hres Hi Hl theta Hr Hn)
        as Hw'.
      subst n; apply mem_linkCands in Hw'; unfold Shows; cbv beta iota zeta.
      destruct Hw' as [[Hc _] | [[Hc [Hh Hw']] |
                     [[Hc [Hh [Hs [_ E]]]] | [Hc [Hh [Hs [_ E]]]]]]];
        rewrite Hc; [| rewrite Hh | rewrite Hh, Hs | rewrite Hh, Hs].
      - destruct (dep_met I S _
                    (ReducedN.Sight k v (p_name theta))
                      (Reduced.VSet.singleton w') Hres Hl)
          as [w'' [Hw'' Hw''S]].
        { apply dependees_link; right; left; apply mem_holderEdges; left.
          split; [exact Hc | reflexivity]. }
        apply Reduced.VSet.singleton_spec in Hw''; subst w''; split.
        + intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
          exact (Huniq _ _ _ Hw''S Hsg).
        + intros ->; apply sight_in; [exact Huniq | exact Hw''S].
      - assert (Hw'f : w' <> ReducedV.Free)
          by (destruct Hw' as [[E _] | [w0 [_ E]]]; subst w'; discriminate).
        destruct (dep_met I S _
                    (ReducedN.Intermediate k v
                       (slotKey I (base (k, v)) (p_name theta)))
                     (Reduced.VSet.singleton w') Hres Hl)
          as [w'' [Hw'' Hw''S]].
        { apply dependees_link; right; left; apply mem_holderEdges; right.
          split; [exact Hc | split; [exact Hh | split; [exact Hw'f | reflexivity]]]. }
        apply Reduced.VSet.singleton_spec in Hw''; subst w''; split.
        + intros [_ Hp]; apply mem_parents in Hp; cbn [fst snd] in Hp.
          destruct Hp as [Hp _].
          exact (Huniq _ _ _ Hw''S Hp).
        + intros ->; split.
          * apply mem_npmResolution;
              exact (exit_selected I S k v _ w Hres Hw''S).
          * apply mem_parents; cbn [fst snd]; split; assumption.
      - subst w'; cbn [snd]; split; [intros ->; reflexivity |].
        intro E; injection E as <-; reflexivity.
      - subst w'; split; [intros [] | discriminate].
    Qed.

    Lemma dp_root : forall I n, dp I (rootPkg I) n = false.
    Proof. intros I n; unfold dp, chains; rewrite PackageEqb.eqb_refl; reflexivity. Qed.

    Lemma dp_chains : forall I q n, dp I q n = true -> chains I q n = true.
    Proof.
      intros I q n H; unfold dp in H; apply Bool.andb_true_iff in H; exact (proj1 H).
    Qed.

    Lemma dp_dirs : forall I q n, dp I q n = true -> NSet.In n (dirs I (base q)).
    Proof.
      intros I q n H; unfold dp in H; apply Bool.andb_true_iff in H.
      apply NSet.mem_spec; exact (proj2 H).
    Qed.

    Lemma chains_peerNames : forall I q n,
        chains I q n = true -> NSet.In n (peerNames I (base q)).
    Proof.
      intros I q n H; unfold chains in H; apply Bool.andb_true_iff in H.
      apply NSet.mem_spec; exact (proj2 H).
    Qed.

    Lemma sight_below : forall I S k u a' m' u' n,
        Reduced.IsResolution (reduce I) S ->
        Reduced.PackageSet.In
          (ReducedN.Intermediate k u (a', m'), ReducedV.Orig u') S ->
        NSet.In n (peerNames I (m', u')) ->
        chains I (k, u) n = true ->
        exists w, w <> ReducedV.Free /\
          Reduced.PackageSet.In (ReducedN.Sight k u n, w) S.
    Proof.
      unfold reduce.
      intros I S k v a' m' u' n Hres Hc Ha Hch.
      apply mem_peerNames in Ha; destruct Ha as [theta [Hr <-]].
      destruct (link_selected I S k v a' m' u' theta Hres Hc Hr)
        as [w [Hw Hl]].
      destruct (dep_met I S _
        (ReducedN.Sight k v (p_name theta)) (Reduced.VSet.singleton w)
                  Hres Hl) as [w' [Hw' Hw'S]].
      { apply dependees_link; right; left; apply mem_holderEdges; left.
        split; [exact Hch | reflexivity]. }
      apply Reduced.VSet.singleton_spec in Hw'; subst w'.
      exists w; split; [| exact Hw'S].
      intro E; subst w; exact (linkCands_free _ _ _ _ Hw).
    Qed.

    Theorem npm_soundness : forall I S,
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (npmResolution S) (parents S) (sight S).
    Proof.
      unfold reduce.
      intros I S Hres.
      assert (Hres' := Hres); destruct Hres' as [Hsub Hroot Hdep Huniq].
      cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root]
        in Hsub, Hroot, Hdep.
      assert (Hpi : forall q k' u,
                 Reduced.PackageSet.In (embedPkg q) S ->
                 Reduced.PackageSet.In
                   (ReducedN.Intermediate (fst q) (snd q) k', ReducedV.Orig u)
                     S ->
                 Installs (npmResolution S) (parents S) q k' u).
      { intros [k v] k' u Hq Hi; split.
        - apply mem_npmResolution; exact (exit_selected I S k v k' u Hres Hi).
        - apply mem_parents; cbn [fst snd]; split; assumption. }
      assert (Hint : forall q k' u,
                 Installs (npmResolution S) (parents S) q k' u ->
                 Reduced.PackageSet.In
                   (ReducedN.Intermediate (fst q) (snd q) k', ReducedV.Orig u)
                     S).
      { intros [k v] k' u [_ Hu]; apply mem_parents in Hu; exact (proj1 Hu). }
      assert (Hlink : forall q a m u n,
                 Reduced.PackageSet.In
                   (ReducedN.Intermediate (fst q) (snd q) (a, m),
                     ReducedV.Orig u) S ->
                 NSet.In n (peerNames I (m, u)) ->
                 exists w,
                   Reduced.PackageSet.In
                     (ReducedN.Link (fst q) (snd q) (a, m) u n, w) S).
      { intros [k v] a m u n Hi Hn; apply mem_peerNames in Hn.
        destruct Hn as [theta [Hr <-]].
        destruct (link_selected I S k v a m u theta Hres Hi Hr) as [w [_ Hl]].
        exists w; exact Hl. }
      assert (Hwf : forall q a m u n w,
                 Reduced.PackageSet.In
                   (ReducedN.Intermediate (fst q) (snd q) (a, m),
                     ReducedV.Orig u) S ->
                 NSet.In n (peerNames I (m, u)) ->
                 Reduced.PackageSet.In
                   (ReducedN.Link (fst q) (snd q) (a, m) u n, w) S ->
                 w <> ReducedV.Free).
      { intros [k v] a m u n w Hi Hn Hl E; subst w.
        apply mem_peerNames in Hn; destruct Hn as [theta [Hr Hn]].
        exact (linkCands_free I (k, v) ((a, m), u) theta
                 (link_in_cands I S k v a m u n ReducedV.Free Hres Hi Hl
                    theta Hr Hn)). }
      constructor.
      - intros [k v] Hq; apply mem_npmResolution in Hq.
        apply mem_realPkgs.
        exact (reduced_reduceReal I (ReducedN.Granular k v) (ReducedV.Orig v)
          (Hsub _ Hq)).
      - apply mem_npmResolution; exact Hroot.
      - intros q a' m' u u' H1 H2; apply Hint in H1; apply Hint in H2.
        pose proof (Huniq _ _ _ H1 H2) as He; injection He as ->; reflexivity.
      - intros [k v] Hq a Ha Hdp; apply mem_npmResolution in Hq.
        destruct (entry_selected I S k v a Hres Hq Ha) as [u' [Hu' Hi]].
        apply mem_slotSet in Hu'.
        destruct Hu' as [[_ E] | [u [Hu ->]]]; [rewrite Hdp in E; discriminate E |].
        exists u; split; [exact Hu | exact (Hpi (k, v) _ u Hq Hi)].
      - intros [k v] Hq a Ha u Hi; apply mem_npmResolution in Hq.
        destruct (entry_selected I S k v a Hres Hq Ha) as [u' [Hu' HiS]].
        apply Hint in Hi; rewrite (Huniq _ _ _ HiS Hi) in Hu'.
        apply mem_slotSet in Hu'.
        destruct Hu' as [[E _] | [u'' [Hu'' E]]]; [discriminate E |].
        injection E as ->; exact Hu''.
      - intros a0 m0 u [k v] Hcq; set (k' := (a0, m0)) in *.
        apply mem_parents in Hcq.
        cbn [fst snd] in Hcq; destruct Hcq as [Hi Hq].
        split; [| split].
        + apply mem_npmResolution; exact (exit_selected I S k v k' u Hres Hi).
        + apply mem_npmResolution; exact Hq.
        + exact (proj2 (reduced_reduceReal I _ _ (Hsub _ Hi))).
      - intros a' m' u Hi Hnd.
        apply Hint, Hsub in Hi.
        pose proof (reduced_reduceReal I _ _ Hi) as Hn.
        apply Reduced.mem_versions in Hi as Hw.
        rewrite (versions_reduceReal I _ Hn) in Hw.
        unfold rootPkg in Hw; cbn [fst snd] in Hw.
        apply orig_versions_intermediate in Hw.
        exact (childCands_root_dirs I a' m' u Hw Hnd).
      - intros [k v] Hq a Hch Hdp w Hi.
        destruct (slotKey_dir I (base (k, v)) a) as [m Ek]; rewrite Ek in Hi.
        apply Hint, Hsub in Hi.
        pose proof (reduced_reduceReal I _ _ Hi) as Hn.
        apply Reduced.mem_versions in Hi as Hw.
        rewrite (versions_reduceReal I _ Hn) in Hw.
        apply orig_versions_intermediate in Hw.
        apply (SOrv.empty_in w).
        rewrite <- (childCands_chains I (k, v) a m Hch Hdp); exact Hw.
      - intros [k v] Hq a0 m0 u Hmu theta Hr Hopt Hdp.
        apply mem_npmResolution in Hq; apply Hint in Hmu.
        destruct (link_selected I S k v a0 m0 u theta Hres Hmu Hr)
          as [w' [Hw' Hl]].
        assert (Ha : NSet.In (p_name theta) (peerNames I (m0, u)))
          by (apply mem_peerNames; exists theta; split; [exact Hr | reflexivity]).
        destruct w' as [w | |].
        + exists w.
          apply (link_shows_iff I S k v a0 m0 u _ _ Hres Hq Hmu Ha Hl w).
          reflexivity.
        + apply linkCands_bot in Hw'; unfold peerOpt in Hw'.
          rewrite Hopt in Hw'; cbn [orb] in Hw'.
          exact (False_ind _
                   (Bool.diff_true_false (eq_trans (eq_sym Hw') Hdp))).
        + exfalso; exact (linkCands_free I (k, v) ((a0, m0), u) theta Hw').
      - intros [k v] Hq a0 m0 u Hmu a w Ha Hs; set (k' := (a0, m0)) in *.
        set (q := (k, v)) in *.
        apply mem_npmResolution in Hq; apply Hint in Hmu.
        destruct (Hlink q a0 m0 u a Hmu Ha) as [w' Hl].
        pose proof (proj1 (link_shows_iff I S k v a0 m0 u a w' Hres Hq Hmu Ha Hl
                             w) Hs)
          as E; subst w'.
        assert (Hall : forall theta, In ((m0, u), theta) (inst_peers I) ->
                  p_name theta = a -> VSet.In w (peerCands I q (k', u) theta))
          by (intros theta Hr Hn;
              exact (linkCands_orig I q (k', u) theta w
                       (link_in_cands I S k v a0 m0 u a
                         (ReducedV.Orig w) Hres Hmu Hl
                          theta Hr Hn))).
        split.
        + intros theta Hr Hn; exact (proj1 (proj1 (peerCands_spec I q (k', u) theta w)
                                          (Hall theta Hr Hn))).
        + intro Hd; apply mem_peerNames in Ha; destruct Ha as [theta [Hr Hn]].
          subst a.
          exact (proj2 (proj1 (peerCands_spec I q (k', u) theta w)
                              (Hall theta Hr eq_refl)) Hd).
      - intros [k v] Hq a0 m0 u Hmu a Ha Hch [a'' [m'' [u' [Hc' Ha']]]].
        set (k' := (a0, m0)) in *.
        apply mem_npmResolution in Hq; apply Hint in Hmu; apply Hint in Hc'.
        cbn [fst snd] in Hmu, Hc'.
        destruct (Hlink (k, v) a0 m0 u a Hmu Ha) as [w' Hl];
          cbn [fst snd] in Hl.
        destruct (sight_below I S k' u a'' m'' u' a Hres Hc' Ha' Hch)
          as [w'' [Hw''f Hw'']].
        cbn [fst snd] in Hw''.
        destruct (dep_met I S _ (ReducedN.Sight k' u a)
                    (sightSet I (k, v) (k', u) a w')
                    Hres Hl) as [w''' [Hw''' Hw'''S]].
        { apply dependees_link; left; reflexivity. }
        rewrite (Huniq _ _ _ Hw'''S Hw'') in Hw'''.
        pose proof (link_shows_iff I S k v a0 m0 u a w' Hres Hq Hmu Ha Hl)
          as Hsh.
        pose proof (Hwf (k, v) a0 m0 u a w' Hmu Ha Hl) as Hf.
        pose proof (exit_selected I S k v k' u Hres Hmu) as Hk'.
        destruct w' as [w | |]; [| | contradiction Hf; reflexivity].
        + apply (sightSet_orig I (k, v) (k', u)) in Hw'''.
          destruct Hw''' as [E | [E Hplain]]; [contradiction | subst w''].
          split.
          * intro w'; unfold Offers; split.
            -- intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
               pose proof (Huniq _ _ _ Hw'' Hsg) as E; injection E as <-.
               left; apply Hsh; reflexivity.
            -- intros [Hs | [_ [Hno _]]].
               ++ apply Hsh in Hs; injection Hs as <-.
                  apply sight_in; [exact Huniq | exact Hw''].
               ++ exfalso; apply (Hno w); apply Hsh; reflexivity.
          * intros w' _; exact Hplain.
        + apply (sightSet_bot I (k, v) (k', u)) in Hw'''.
          destruct Hw''' as [E | [[Hd E] | [Hd [u2 [E [_ Hplain]]]]]];
            [contradiction | |].
          * subst w''; split.
            -- intro w'; unfold Offers; split.
               ++ intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
                  pose proof (Huniq _ _ _ Hw'' Hsg) as E; discriminate E.
               ++ intros [Hs | [Hd' _]];
                    [apply Hsh in Hs; discriminate Hs | rewrite Hd in Hd'; discriminate Hd'].
            -- intros w' Hs; apply Hsh in Hs; discriminate Hs.
          * subst w''.
            destruct (slotKey_dir I (base (k', u)) a) as [m' Ek].
            destruct (dep_met I S _
                        (ReducedN.Intermediate k' u
                         (slotKey I (base (k', u)) a))
                         (embedVS (slotCands I (base (k', u)) a)) Hres Hl)
              as [z1 [Hz1 HzS']].
            { apply dependees_link; right; right; apply mem_dpEdges.
              split; [exact Hd | right; split; reflexivity]. }
            rewrite Ek in HzS'.
            apply mem_embedVS in Hz1; destruct Hz1 as [u'' [_ ->]].
            destruct (dep_met I S _
                        (ReducedN.Sight k' u a)
                         (if plainKey I (base (k', u)) a
                         then Reduced.VSet.add (ReducedV.Orig u'') (Reduced.VSet.singleton ReducedV.Free)
                         else Reduced.VSet.singleton ReducedV.Free) Hres HzS') as [z2 [Hz3 Hz2]].
            { apply dependees_intermediate; right; right; left;
                apply mem_ownSight.
              split; [exact Hd | split; [symmetry; exact Ek | reflexivity]]. }
            rewrite (Huniq _ _ _ Hz2 Hw'') in Hz3.
            cbn [snd] in Hz3; unfold plainKey in Hz3; rewrite Hplain, SourceNameEqb.eqb_refl in Hz3.
            cbv iota in Hz3; rewrite Reduced.VSet.add_spec, Reduced.VSet.singleton_spec in Hz3.
            destruct Hz3 as [E | E]; [injection E as E; subst u'' | discriminate E].
            split.
            -- intro w'; unfold Offers; split.
               ++ intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
                  pose proof (Huniq _ _ _ Hw'' Hsg) as E; injection E as <-.
                  right; split; [exact Hd |].
                  split; [intros w0 Hs; apply Hsh in Hs; discriminate Hs |].
                  rewrite Ek; exact (Hpi (k', u) _ u2 Hk' HzS').
               ++ intros [Hs | [_ [_ Hi2]]]; [apply Hsh in Hs; discriminate Hs |].
                  rewrite Ek in Hi2; apply Hint in Hi2.
                  pose proof (Huniq _ _ _ HzS' Hi2) as E; injection E as <-.
                  apply sight_in; [exact Huniq | exact Hw''].
            -- intros w' Hs; apply Hsh in Hs; discriminate Hs.
      - intros [k v] Hq a0 m0 u HI a Hdp; set (k' := (a0, m0)) in *.
        set (q := (k, v)) in *.
        apply mem_npmResolution in Hq; pose proof (Hint _ _ _ HI) as Hi.
        assert (Ha : NSet.In a (peerNames I (m0, u)))
          by exact (chains_peerNames I (k', u) a (dp_chains I (k', u) a Hdp)).
        destruct (Hlink q a0 m0 u a Hi Ha) as [w' Hl].
        pose proof (link_shows_iff I S k v a0 m0 u a w' Hres Hq Hi Ha Hl)
          as Hsh.
        pose proof (Hwf q a0 m0 u a w' Hi Ha Hl) as Hf.
        pose proof (exit_selected I S (fst q) (snd q) k' u Hres Hi) as Hk'.
        destruct w' as [w | |]; [| | contradiction Hf; reflexivity].
        + destruct (dep_met I S _
                      (ReducedN.Intermediate k' u (slotKey I (base (k', u)) a))
                       (Reduced.VSet.singleton ReducedV.Bot) Hres Hl) as
                         [w'' [Hw'' Hw''S]].
          { apply dependees_link; right; right; apply mem_dpEdges.
            split; [exact Hdp | left; exists w; split; reflexivity]. }
          apply Reduced.VSet.singleton_spec in Hw''; subst w''; split.
          * intros _ u' Hi'; apply Hint in Hi'.
            pose proof (Huniq _ _ _ Hw''S Hi') as E; discriminate E.
          * intro Hno; exfalso; apply (Hno w); apply Hsh; reflexivity.
        + destruct (dep_met I S _
                      (ReducedN.Intermediate k' u (slotKey I (base (k', u)) a))
                       (embedVS (slotCands I (base (k', u)) a)) Hres Hl)
            as [w'' [Hw'' Hw''S]].
          { apply dependees_link; right; right; apply mem_dpEdges.
            split; [exact Hdp | right; split; reflexivity]. }
          apply mem_embedVS in Hw''; destruct Hw'' as [u' [Hu' ->]]; split.
          * intros [w Hw]; apply Hsh in Hw; discriminate Hw.
          * intros _; exists u'; split; [exact Hu' | exact (Hpi (k', u) _ u' Hk' Hw''S)].
      - intros [k v] Hc a u Hdp [a'' [m'' [u' [Hc' Ha']]]] Hi.
        destruct (slotKey_dir I (base (k, v)) a) as [m Ek]; rewrite Ek in Hi.
        apply Hint in Hi; apply Hint in Hc'; cbn [fst snd] in Hi, Hc'.
        destruct (sight_below I S k v a'' m'' u' a Hres Hc' Ha'
                    (dp_chains I (k, v) a Hdp)) as [w [Hwf' Hw]].
        cbn [fst snd] in Hw.
        destruct (dep_met I S _
                    (ReducedN.Sight k v a)
                     (if plainKey I (base (k, v)) a
                     then Reduced.VSet.add (ReducedV.Orig u)
                       (Reduced.VSet.singleton ReducedV.Free)
                     else Reduced.VSet.singleton ReducedV.Free) Hres Hi) as
                       [w' [Hw' Hw'S]].
        { apply dependees_intermediate; right; right; left; apply mem_ownSight.
          split; [exact Hdp | split; [symmetry; exact Ek | reflexivity]]. }
        rewrite (Huniq _ _ _ Hw'S Hw) in Hw'.
        cbn [snd] in Hw'; unfold plainKey in Hw'.
        destruct (SourceNameEqb.eqb (slotKey I (base (k, v)) a) (a, a)) eqn:Hp.
        + apply SourceNameEqb.eqb_true_iff in Hp; cbv iota in Hw'.
          rewrite Reduced.VSet.add_spec, Reduced.VSet.singleton_spec in Hw'.
          destruct Hw' as [E | E]; [subst w | contradiction].
          split; [apply sight_in; [exact Huniq | exact Hw] | exact Hp].
        + cbv iota in Hw'; rewrite Reduced.VSet.singleton_spec in Hw';
            contradiction.
      - intros [[a0 m0] v] a w Hsg; apply sight_some, Hsub in Hsg.
        pose proof (reduced_reduceReal I _ _ Hsg) as Hn.
        apply Reduced.mem_versions in Hsg as Hw.
        rewrite (versions_reduceReal I _ Hn) in Hw.
        cbn [versions fst snd] in Hw; rewrite !Reduced.VSet.add_spec in Hw.
        destruct Hw as [E | [E | Hw]]; [discriminate E | discriminate E |].
        apply orig_embedVS in Hw; exact Hw.
      - intros [k v] [k' v'] a' m' u u' d d' s _ _ Hi Hi' Hd Hd' Ht Ht' Hs Hs'.
        apply Hint in Hi; apply Hint in Hi'; cbn [fst snd] in Hi, Hi'.
        destruct (dep_met I S _
                    (ReducedN.Desc a' m' s)
                      (Reduced.VSet.singleton (ReducedV.Orig u))
                    Hres Hi) as [u'' [Hu'' Hu''S]].
        { apply dependees_intermediate; right; right; right;
            apply mem_descEdges.
          exists d, s; repeat split; assumption. }
        destruct (dep_met I S _
                    (ReducedN.Desc a' m' s)
                      (Reduced.VSet.singleton (ReducedV.Orig u'))
                    Hres Hi') as [u''' [Hu''' Hu'''S]].
        { apply dependees_intermediate; right; right; right;
            apply mem_descEdges.
          exists d', s; repeat split; assumption. }
        apply Reduced.VSet.singleton_spec in Hu'';
          apply Reduced.VSet.singleton_spec in Hu'''.
        subst u'' u'''.
        pose proof (Huniq _ _ _ Hu''S Hu'''S) as E; injection E as ->;
          reflexivity.
      - intros theta Hr Hopt.
        destruct (root_peer_selected I S theta Hres Hr
                    (proj2 (Bool.orb_true_iff _ _)
                       (or_introl (proj2 (Bool.negb_true_iff _) Hopt))))
          as [u [Hu Hj]].
        exists u; split; [exact Hu | exact (Hpi (rootPkg I) _ u Hroot Hj)].
      - intros theta Hr Hopt Hname u Hu.
        assert (Hact : peerActive I (inst_root I) theta = true)
          by (unfold peerActive; apply Bool.orb_true_iff; right;
              apply NSet.mem_spec; exact Hname).
        destruct (root_peer_selected I S theta Hres Hr Hact) as [v0 [Hv0 Hj]].
        apply Hint in Hu.
        pose proof (Huniq _ _ _ Hu Hj) as Heq; injection Heq as ->; exact Hv0.
    Qed.

    Corollary peer_installed : forall I S,
        Reduced.IsResolution (reduce I) S ->
        forall a m v a' m' u,
          Reduced.PackageSet.In (embedPkg ((a, m), v)) S ->
          Reduced.PackageSet.In
            (ReducedN.Intermediate (a, m) v (a', m'), ReducedV.Orig u) S ->
        forall theta, In ((m', u), theta) (inst_peers I) ->
          p_optional theta = false ->
          chains I ((a, m), v) (p_name theta) = false ->
          selfb ((a, m), v) (p_name theta) = false ->
          dp I ((a', m'), u) (p_name theta) = false ->
        exists w,
          PackageSet.In (peerKeyAt I (m, v) theta, w) (npmResolution S) /\
          Concurrent.ParentRel.In
            ((peerKeyAt I (m, v) theta, w), ((a, m), v)) (parents S) /\
          VSet.In w (peerCandsAt I (m, v) theta).
    Proof.
      unfold reduce.
      intros I S Hres a m v a' m' u Hq Hi theta Hr Hopt Hch Hself Hdp.
      pose proof (npm_soundness I S Hres) as Hsrc.
      assert (Hp : PackageSet.In ((a, m), v) (npmResolution S))
        by (apply mem_npmResolution; exact Hq).
      assert (HI : Installs (npmResolution S) (parents S) ((a, m), v)
                     (a', m') u).
      { split.
        - apply mem_npmResolution.
          exact (exit_selected I S (a, m) v (a', m') u Hres Hi).
        - apply mem_parents; cbn [fst snd]; split; assumption. }
      assert (Ha : NSet.In (p_name theta) (peerNames I (m', u)))
        by (apply mem_peerNames; exists theta; split; [exact Hr | reflexivity]).
      destruct (res_peer_need _ _ _ _ Hsrc ((a, m), v) Hp a' m' u HI theta Hr
                  Hopt Hdp)
        as [w Hw].
      pose proof (res_peer_reach _ _ _ _ Hsrc ((a, m), v) Hp a' m' u HI _ w Ha
                    Hw)
        as Hrg.
      unfold Shows in Hw; cbv beta iota zeta in Hw; rewrite Hch in Hw.
      destruct (holds I ((a, m), v) (p_name theta));
        [| rewrite Hself in Hw; destruct Hw].
      exists w; split; [exact (proj1 Hw) | split; [exact (proj2 Hw) |]].
      exact (proj1 Hrg theta Hr eq_refl).
    Qed.

    Lemma slotKey_childKeys : forall I q a,
        NSet.In a (childDirs I q) ->
        SourceNameSet.In (slotKey I (base q) a) (childKeys I q).
    Proof.
      intros I q a Ha; unfold childKeys; apply SOnk.mem_map.
      exists a; split; [exact Ha | reflexivity].
    Qed.

    Lemma dirs_childDirs : forall I q a,
        NSet.In a (dirs I (base q)) -> NSet.In a (childDirs I q).
    Proof.
      intros I q a Ha; unfold childDirs.
      destruct (PackageEqb.eqb q (rootPkg I)); [apply NSet.union_spec; left |];
        exact Ha.
    Qed.

    Lemma holds_childDirs : forall I q n,
        holds I q n = true -> NSet.In n (peerDirs I) ->
        NSet.In n (childDirs I q).
    Proof.
      intros I q n Hh Hp; unfold holds in Hh; unfold childDirs.
      apply Bool.orb_true_iff in Hh.
      destruct (PackageEqb.eqb q (rootPkg I)) eqn:Hq.
      - apply NSet.union_spec; right; exact Hp.
      - destruct Hh as [E | Hd]; [discriminate E | apply NSet.mem_spec; exact Hd].
    Qed.

    Lemma rootPeer_childKeys : forall I theta,
        In (inst_root I, theta) (inst_peers I) ->
        peerActive I (inst_root I) theta = true ->
        SourceNameSet.In (peerKeyAt I (inst_root I) theta)
          (childKeys I (rootPkg I)).
    Proof.
      intros I theta Hr _; unfold peerKeyAt; rewrite <- (base_rootPkg I).
      apply slotKey_childKeys.
      unfold childDirs; rewrite PackageEqb.eqb_refl;
        apply NSet.union_spec; right.
      exact (peerDirs_peer I _ theta Hr).
    Qed.

    Lemma peerDirs_keysOf : forall I a,
        NSet.In a (peerDirs I) ->
        exists p theta, In (p, theta) (inst_peers I) /\ p_name theta = a.
    Proof.
      intros I a Ha; unfold peerDirs in Ha; apply mem_namesOfL in Ha.
      destruct Ha as [[p theta] [Hr Hn]]; exists p, theta; split; assumption.
    Qed.

    Lemma slotKey_keysOf : forall I p a,
        NSet.In a (dirs I p) \/
        (exists p' theta, In (p', theta) (inst_peers I) /\ p_name theta = a) ->
        SourceNameSet.In (slotKey I p a) (keysOf I).
    Proof.
      intros I p a Ha; unfold keysOf, slotKey.
      apply SourceNameSet.add_spec; right; apply SourceNameSet.union_spec.
      destruct (slotOf I p a) as [d |] eqn:Hd.
      - left; apply mem_keysOfL.
        destruct (findDepL_some _ _ _ Hd) as [Hin Hdir].
        unfold dependenciesOf in Hin; apply in_map_iff in Hin.
        destruct Hin as [d0 [<- Hin]]; apply List.filter_In in Hin.
        exists (p, d0); split; [apply in_ownedBy; exact (proj1 Hin) |].
        cbn [snd]; rewrite <- (ovrDep_dir I d0), Hdir; reflexivity.
      - right; apply mem_keysOfL.
        destruct Ha as [Ha | [p' [theta [Hr Hn]]]].
        + exfalso; unfold dirs in Ha; apply mem_namesOfL in Ha.
          destruct Ha as [d [Hin Hdir]].
          exact (findDepL_none _ _ Hd d Hin Hdir).
        + exists (p', theta); split; [exact Hr |].
          cbn [snd]; rewrite Hn; reflexivity.
    Qed.

    Lemma slotOf_dep : forall I p a d,
        slotOf I p a = Some d ->
        (exists d0, In (p, d0) (inst_deps I) /\ d = ovrDep I d0) /\
        d_dir d = a.
    Proof.
      intros I p a d Hd.
      destruct (findDepL_some _ _ _ Hd) as [Hin Hdir].
      unfold dependenciesOf in Hin; apply in_map_iff in Hin.
      destruct Hin as [d0 [<- Hin]]; apply List.filter_In in Hin.
      split; [| exact Hdir].
      exists d0; split; [apply in_ownedBy; exact (proj1 Hin) | reflexivity].
    Qed.

    Lemma childDirs_keysOf : forall I q a,
        NSet.In a (childDirs I q) ->
        NSet.In a (dirs I (base q)) \/
        (exists p theta, In (p, theta) (inst_peers I) /\ p_name theta = a).
    Proof.
      intros I q a Ha; unfold childDirs in Ha.
      destruct (PackageEqb.eqb q (rootPkg I)); [| left; exact Ha].
      apply NSet.union_spec in Ha; destruct Ha as [Ha | Ha]; [left; exact Ha |].
      right; exact (peerDirs_keysOf I a Ha).
    Qed.

    Lemma childKeys_keysOf : forall I q k,
        SourceNameSet.In k (childKeys I q) -> SourceNameSet.In k (keysOf I).
    Proof.
      intros I q k H; unfold childKeys in H; apply SOnk.mem_map in H.
      destruct H as [a [Ha ->]]; apply slotKey_keysOf.
      exact (childDirs_keysOf I q a Ha).
    Qed.

    Lemma childCands_real : forall I q a m u,
        VSet.In u (childCands I q (a, m)) ->
          PackageSet.In ((a, m), u) (realPkgs I).
    Proof.
      intros I q a m u Hu; unfold childCands in Hu.
      apply SOrv.in_if_empty in Hu as [Hk Hu];
        apply SourceNameEqb.eqb_true_iff in Hk.
      apply mem_realPkgs; unfold Available, base; cbn [fst snd].
      destruct (NSet.mem a (dirs I (base q))) eqn:Hd.
      - apply NSet.mem_spec in Hd.
        split; [rewrite Hk; apply slotKey_keysOf; left; exact Hd |].
        exact (slotCands_real I _ _ m u (eq_sym Hk) Hu).
      - destruct (chains I q a); [destruct (SOrv.empty_in _ Hu) |].
        apply SOrv.in_if_empty in Hu as [Hh Hu].
        apply Bool.andb_true_iff in Hh; destruct Hh as [_ Hp].
        apply NSet.mem_spec in Hp.
        split; [rewrite Hk; apply slotKey_keysOf; right;
                exact (peerDirs_keysOf I _ (rootPeerDirs_peerDirs I _ Hp)) |].
        apply mem_realVersions; exact Hu.
    Qed.

    Lemma installs_childCands : forall I S pi sg q a m u,
        IsResolution I S pi sg -> PackageSet.In q S ->
        SourceNameSet.In (a, m) (childKeys I q) ->
        Installs S pi q (a, m) u ->
        VSet.In u (childCands I q (a, m)).
    Proof.
      intros I S pi sg q a m u Hres Hp Hm Hi.
      unfold childKeys in Hm; apply SOnk.mem_map in Hm.
      destruct Hm as [a' [Ha Hk]].
      destruct (slotKey_dir I (base q) a') as [m' Hk']; rewrite Hk' in Hk.
      injection Hk as <- <-.
      assert (Hs : Installs S pi q (slotKey I (base q) a) u) by (rewrite Hk'; exact Hi).
      unfold childCands; rewrite Hk', SourceNameEqb.eqb_refl.
      destruct (NSet.mem a (dirs I (base q))) eqn:Hsa.
      - apply NSet.mem_spec in Hsa.
        exact (res_slot_range _ _ _ _ Hres q Hp a Hsa u Hs).
      - destruct (chains I q a) eqn:Hch.
        { exfalso; refine (res_peer_local _ _ _ _ Hres q Hp a Hch _ u Hs).
          unfold dp; rewrite Hch, Hsa; reflexivity. }
        unfold childDirs in Ha.
        destruct (PackageEqb.eqb q (rootPkg I)) eqn:Hq.
        + apply NSet.union_spec in Ha; destruct Ha as [Ha | Ha].
          * apply NSet.mem_spec in Ha; rewrite Ha in Hsa; discriminate Hsa.
          * apply PackageEqb.eqb_true_iff in Hq; subst q.
            assert (Hr : NSet.In a (rootPeerDirs I)).
            { apply (res_root_dirs _ _ _ _ Hres _ _ u Hi).
              rewrite <- base_rootPkg; intro Hd; apply NSet.mem_spec in Hd.
              rewrite Hd in Hsa; discriminate Hsa. }
            apply NSet.mem_spec in Hr; rewrite Hr; cbn [andb].
            destruct Hi as [HinS _].
            destruct (res_available _ _ _ _ Hres _ HinS) as [_ Hb]; unfold base in Hb.
            cbn [fst snd] in Hb; apply mem_realVersions; exact Hb.
        + apply NSet.mem_spec in Ha; rewrite Ha in Hsa; discriminate Hsa.
    Qed.

    Lemma root_peer_installs : forall I S pi sg theta,
        IsResolution I S pi sg ->
        In (inst_root I, theta) (inst_peers I) ->
        peerActive I (inst_root I) theta = true ->
        exists w, VSet.In w (peerCandsAt I (inst_root I) theta) /\
          Installs S pi (rootPkg I) (peerKeyAt I (inst_root I) theta) w.
    Proof.
      intros I S pi sg theta Hres Hr Hact.
      destruct (p_optional theta) eqn:Hopt;
        [| exact (res_root_peer_install _ _ _ _ Hres theta Hr Hopt)].
      unfold peerActive in Hact; rewrite Hopt in Hact;
        cbn [negb orb] in Hact; apply NSet.mem_spec in Hact.
      assert (Hdir : NSet.In (p_name theta) (dirs I (base (rootPkg I))))
        by (rewrite base_rootPkg; exact Hact).
      destruct (res_slot_closure _ _ _ _ Hres (rootPkg I) (res_root_mem _ _ _ _ Hres)
                  (p_name theta) Hdir (dp_root I (p_name theta))) as [w [_ Hi]].
      rewrite base_rootPkg in Hi.
      exists w; unfold peerKeyAt; split;
        [exact (res_root_peer_satisfaction _ _ _ _ Hres theta Hr Hopt Hact w Hi)
        | exact Hi].
    Qed.

    Lemma holds_installed : forall I S pi sg q n,
        IsResolution I S pi sg -> PackageSet.In q S ->
        holds I q n = true -> canBeAbsent I q n = false ->
        exists w, Installs S pi q (slotKey I (base q) n) w.
    Proof.
      intros I S pi sg q n Hres Hq Hh Hl.
      unfold canBeAbsent in Hl; apply Bool.orb_false_iff in Hl; destruct Hl as [Hl Hdp].
      assert (Hd : NSet.In n (dirs I (base q))).
      { unfold holds in Hh.
        destruct (NSet.mem n (dirs I (base q))) eqn:Hm;
          [apply NSet.mem_spec; exact Hm |].
        rewrite Bool.orb_false_r in Hh; rewrite Hh in Hl; discriminate Hl. }
      destruct (res_slot_closure _ _ _ _ Hres q Hq n Hd Hdp) as [w [_ Hi]].
      exists w; exact Hi.
    Qed.

    Definition installsb (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
        (q : Package.t) (k : SourceName.t) (u : V.t) : bool :=
      andb (PackageSet.mem (k, u) S) (Concurrent.ParentRel.mem ((k, u), q) pi).

    Lemma installsb_iff : forall S pi q k u,
        installsb S pi q k u = true <-> Installs S pi q k u.
    Proof.
      intros S pi q k u; unfold installsb, Installs.
      rewrite Bool.andb_true_iff, PackageSet.mem_spec,
        Concurrent.ParentRel.mem_spec.
      reflexivity.
    Qed.

    Definition instNode (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
        (p : Package.t) (k : SourceName.t) (u : V.t) :
          option Reduced.Package.t :=
      if installsb S pi p k u
      then Some (ReducedN.Intermediate (fst p) (snd p) k, ReducedV.Orig u)
      else None.

    Definition ownAt (I : Inst) (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
        (q : Package.t) '((_, m) as k : SourceName.t) : option V.t :=
      List.find (installsb S pi q k)
        (VSet.elements (realVersions (inst_real I) m)).

    Lemma ownAt_some : forall I S pi q k w,
        ownAt I S pi q k = Some w -> Installs S pi q k w.
    Proof.
      intros I S pi q [a m] w H; unfold ownAt in H.
      apply List.find_some in H; apply installsb_iff; exact (proj2 H).
    Qed.

    Lemma ownAt_installs : forall I S pi sg q k w,
        IsResolution I S pi sg ->
        Installs S pi q k w -> ownAt I S pi q k = Some w.
    Proof.
      intros I S pi sg q [a' m'] w Hres Hi; unfold ownAt.
      destruct (List.find (installsb S pi q (a', m'))
                  (VSet.elements (realVersions (inst_real I) m')))
        as [w' |] eqn:Hf.
      - apply List.find_some in Hf; destruct Hf as [_ Hb].
        apply installsb_iff in Hb.
        rewrite (res_dir_unique _ _ _ _ Hres _ _ _ _ _ Hb Hi); reflexivity.
      - exfalso.
        assert (Hw : List.In w (VSet.elements (realVersions (inst_real I) m'))).
        { apply SOvp.elements_in, mem_realVersions.
          destruct (res_available _ _ _ _ Hres _ (proj1 Hi)) as [_ Hb].
          exact Hb. }
        pose proof (List.find_none _ _ Hf _ Hw) as E.
        apply installsb_iff in Hi; rewrite Hi in E; discriminate E.
    Qed.

    Definition showsAt (I : Inst) (S : PackageSet.t)
        (pi : Concurrent.ParentRel.t)
        (sg : Package.t -> N.t -> option V.t) (q : Package.t) (n : N.t)
      : option V.t :=
      if chains I q n then sg q n
      else if holds I q n then ownAt I S pi q (slotKey I (base q) n)
      else if selfb q n then Some (snd q)
      else None.

    Lemma showsAt_holds : forall I S pi sg q n,
        chains I q n = false -> holds I q n = true ->
        showsAt I S pi sg q n = ownAt I S pi q (slotKey I (base q) n).
    Proof.
      intros I S pi sg q n Hc Hh; unfold showsAt; rewrite Hc, Hh; reflexivity.
    Qed.

    Lemma showsAt_spec : forall I S pi sg q n w,
        IsResolution I S pi sg ->
        showsAt I S pi sg q n = Some w <-> Shows I S pi sg q n w.
    Proof.
      intros I S pi sg [k v] n w Hres; unfold showsAt, Shows.
      cbv beta iota zeta; set (q := (k, v)).
      destruct (chains I q n); [reflexivity |].
      destruct (holds I q n).
      - split; [apply ownAt_some | apply (ownAt_installs I S pi sg); exact Hres].
      - destruct (selfb q n); split.
        + intro E; injection E as <-; reflexivity.
        + intros ->; reflexivity.
        + discriminate.
        + intros [].
    Qed.

    Definition readb (I : Inst) (S : PackageSet.t) (pi : Concurrent.ParentRel.t)
        (c : Package.t) (a : N.t) : bool :=
      SourceNameSet.exists_ (fun '((_, m) as k) =>
          VSet.exists_ (fun u =>
              andb (installsb S pi c k u) (NSet.mem a (peerNames I (m, u))))
            (realVersions (inst_real I) m))
        (childKeys I c).

    Lemma readb_iff : forall I S pi sg c n,
        IsResolution I S pi sg ->
        readb I S pi c n = true <-> ReadBelow I S pi c n.
    Proof.
      intros I S pi sg c n Hres; unfold readb, ReadBelow.
      rewrite SOkp.ASpecs.exists_spec'; split.
      - intros [[a'' m''] [_ H]]; cbn beta iota in H.
        apply SOvp.ASpecs.exists_spec' in H.
        destruct H as [u [_ H]]; apply Bool.andb_true_iff in H.
        destruct H as [Hi Ha]; apply installsb_iff in Hi.
        apply NSet.mem_spec in Ha; exists a'', m'', u; split; assumption.
      - intros [a'' [m'' [u [Hi Ha]]]]; exists (a'', m''); split.
        + exact (proj2 (proj2
                   (res_parent_closure _ _ _ _ Hres _ _ _ _ (proj2 Hi)))).
        + cbn beta iota; apply SOvp.ASpecs.exists_spec'; exists u; split.
          * apply mem_realVersions.
            exact (proj2 (res_available _ _ _ _ Hres _ (proj1 Hi))).
          * apply Bool.andb_true_iff; split;
              [apply installsb_iff; exact Hi | apply NSet.mem_spec; exact Ha].
    Qed.

    Definition sightVal (I : Inst) (S : PackageSet.t)
        (pi : Concurrent.ParentRel.t)
        (sg : Package.t -> N.t -> option V.t) (c : Package.t) (n : N.t) :
          ReducedV.t :=
      if andb (chains I c n) (readb I S pi c n)
      then match sg c n with Some w => ReducedV.Orig w | None => ReducedV.Bot
        end
      else ReducedV.Free.

    Definition linkVal (I : Inst) (S : PackageSet.t)
        (pi : Concurrent.ParentRel.t)
        (sg : Package.t -> N.t -> option V.t) (q : Package.t) (n : N.t) :
          ReducedV.t :=
      match showsAt I S pi sg q n with
      | Some w => ReducedV.Orig w
      | None => ReducedV.Bot
      end.

    Lemma linkVal_cands : forall I S pi sg q a m u theta,
        IsResolution I S pi sg -> PackageSet.In q S ->
          Installs S pi q (a, m) u ->
        In ((m, u), theta) (inst_peers I) ->
        Reduced.VSet.In (linkVal I S pi sg q (p_name theta))
          (linkCands I q ((a, m), u) theta).
    Proof.
      intros I S pi sg [k v] a0 m0 u theta Hres Hq Hi Hr.
      set (k' := (a0, m0) : SourceName.t) in *; set (q := (k, v)) in *.
      assert (Ha : NSet.In (p_name theta) (peerNames I (m0, u)))
        by (apply mem_peerNames; exists theta; split; [exact Hr | reflexivity]).
      assert (Hrange : forall w, showsAt I S pi sg q (p_name theta) = Some w ->
                 VSet.In w (peerCands I q (k', u) theta)).
      { intros w Hs; apply (showsAt_spec I S pi sg q _ w Hres) in Hs.
        destruct (res_peer_reach _ _ _ _ Hres q Hq a0 m0 u Hi _ w Ha Hs)
          as [Hpr Hd].
        apply peerCands_spec; split; [exact (Hpr theta Hr eq_refl) | exact Hd]. }
      assert (Hneed : showsAt I S pi sg q (p_name theta) = None ->
                 peerOpt I (k', u) theta = true).
      { intro Hs; unfold peerOpt.
        destruct (p_optional theta) eqn:Ho; [reflexivity |].
        destruct (dp I (k', u) (p_name theta)) eqn:Hd; [reflexivity |].
        destruct (res_peer_need _ _ _ _ Hres q Hq a0 m0 u Hi theta Hr Ho Hd)
          as [w Hw].
        apply (showsAt_spec I S pi sg q _ w Hres) in Hw.
        rewrite Hs in Hw; discriminate Hw. }
      apply mem_linkCands; unfold linkVal; change (k, v) with q.
      destruct (chains I q (p_name theta)) eqn:Hc.
      - left; split; [reflexivity |].
        destruct (showsAt I S pi sg q (p_name theta)) as [w |] eqn:Hs.
        + right; exists w; split; [exact (Hrange w eq_refl) | reflexivity].
        + left; split; [reflexivity | exact (Hneed eq_refl)].
      - destruct (holds I q (p_name theta)) eqn:Hh.
        + right; left; split; [reflexivity | split; [reflexivity |]].
          pose proof (showsAt_holds I S pi sg q _ Hc Hh) as Hs0.
          destruct (showsAt I S pi sg q (p_name theta)) as [w |] eqn:Hs.
          * right; exists w; split; [exact (Hrange w eq_refl) | reflexivity].
          * destruct (canBeAbsent I q (p_name theta)) eqn:Hl.
            -- left; split; [reflexivity | split; [exact (Hneed eq_refl) | reflexivity]].
            -- exfalso.
               destruct (holds_installed I S pi sg q _ Hres Hq Hh Hl) as [w Hw].
               rewrite (ownAt_installs I S pi sg _ _ _ Hres Hw) in Hs0.
               discriminate Hs0.
        + assert (Hs0 : showsAt I S pi sg q (p_name theta) =
                        if selfb q (p_name theta) then Some (snd q) else None)
            by (unfold showsAt; rewrite Hc, Hh; reflexivity).
          destruct (selfb q (p_name theta)) eqn:Hsf.
          * right; right; left; rewrite Hs0.
            repeat split; try reflexivity.
            exact (Hrange _ Hs0).
          * right; right; right; rewrite Hs0.
            repeat split; try reflexivity; exact (Hneed Hs0).
    Qed.

    Definition absentNode (I : Inst) (S : PackageSet.t)
        (pi : Concurrent.ParentRel.t)
        (q : Package.t) '((a, _) as k : SourceName.t) :
          option Reduced.Package.t :=
      if andb (canBeAbsent I q a)
           (match ownAt I S pi q k with Some _ => false | None => true end)
      then Some (ReducedN.Intermediate (fst q) (snd q) k, ReducedV.Bot)
      else None.

    Definition descNode (I : Inst) (S : PackageSet.t)
        (pi : Concurrent.ParentRel.t)
        (q : Package.t) '((a, m) as k : SourceName.t) (u : V.t) :
          option Reduced.Package.t :=
      if installsb S pi q k u
      then match slotOf I (base q) a with
           | Some d =>
               match d_desc d with
               | Some s =>
                   if NEqb.eqb (d_name d) m
                   then Some (ReducedN.Desc a m s, ReducedV.Orig u)
                   else None
               | None => None
               end
           | None => None
           end
      else None.

    Lemma descNode_some : forall I S pi q a m u q',
        descNode I S pi q (a, m) u = Some q' <->
        Installs S pi q (a, m) u /\ exists d s, slotOf I (base q) a = Some d /\
          d_name d = m /\ d_desc d = Some s /\
          q' = (ReducedN.Desc a m s, ReducedV.Orig u).
    Proof.
      intros I S pi q a m u q'; unfold descNode.
      destruct (installsb S pi q (a, m) u) eqn:Hb.
      - apply installsb_iff in Hb.
        destruct (slotOf I (base q) a) as [d |] eqn:Hd.
        + destruct (d_desc d) as [s |] eqn:Hds.
          * destruct (NEqb.eqb (d_name d) m) eqn:Ht.
            -- apply NEqb.eqb_true_iff in Ht; split.
               ++ intro E; injection E as <-; split; [exact Hb |].
                  exists d, s; repeat split; assumption.
               ++ intros [_ [d' [s' [E [_ [Es ->]]]]]]; injection E as <-.
                  rewrite Hds in Es; injection Es as <-; reflexivity.
            -- split; [discriminate |].
               intros [_ [d' [s' [E [Et _]]]]]; injection E as <-.
               rewrite Et, NEqb.eqb_refl in Ht; discriminate Ht.
          * split; [discriminate |].
            intros [_ [d' [s' [E [_ [Es _]]]]]]; injection E as <-.
            rewrite Hds in Es; discriminate Es.
        + split; [discriminate | intros [_ [d' [s' [E _]]]]; discriminate E].
      - split; [discriminate |].
        intros [Hi _]; apply installsb_iff in Hi; rewrite Hi in Hb; discriminate Hb.
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t)
        (pi : Concurrent.ParentRel.t) (sg : Package.t -> N.t -> option V.t)
      : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet S)
        (Reduced.PackageSet.union
           (SOpt.unionMap (fun q =>
                SOkt.unionMap (fun '((_, m) as k) =>
                    SOvt.filterMap (instNode S pi q k)
                      (realVersions (inst_real I) m))
                  (childKeys I q))
              S)
           (Reduced.PackageSet.union
              (SOpt.unionMap (fun c =>
                   SOat.map (fun n =>
                       (ReducedN.Sight (fst c) (snd c) n,
                        sightVal I S pi sg c n))
                     (peerNames I (base c)))
                 S)
              (Reduced.PackageSet.union
              (SOpt.unionMap (fun q =>
                   SOkt.unionMap (fun '((_, m) as k) =>
                       SOvt.unionMap (fun u =>
                           if installsb S pi q k u
                           then SOat.map (fun n =>
                                    (ReducedN.Link (fst q) (snd q) k u n,
                                     linkVal I S pi sg q n))
                                  (peerNames I (m, u))
                           else Reduced.PackageSet.empty)
                         (realVersions (inst_real I) m))
                     (childKeys I q))
                 S)
              (Reduced.PackageSet.union
                 (SOpt.unionMap (fun q =>
                      SOkt.filterMap (absentNode I S pi q) (childKeys I q))
                    S)
                 (SOpt.unionMap (fun q =>
                      SOkt.unionMap (fun '((_, m) as k) =>
                          SOvt.filterMap (descNode I S pi q k)
                            (realVersions (inst_real I) m))
                        (childKeys I q))
                    S))))).

    Lemma mem_coreResolution : forall I S pi sg q',
        Reduced.PackageSet.In q' (coreResolution I S pi sg) <->
        (exists (k : SourceName.t) (v : V.t), PackageSet.In (k, v) S /\
           q' = (ReducedN.Granular k v, ReducedV.Orig v)) \/
        (exists k v a m u, PackageSet.In (k, v) S /\
          SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           VSet.In u (realVersions (inst_real I) m) /\
           Installs S pi (k, v) (a, m) u /\
           q' = (ReducedN.Intermediate k v (a, m), ReducedV.Orig u)) \/
        (exists k u n, PackageSet.In (k, u) S /\
           NSet.In n (peerNames I (base (k, u))) /\
           q' = (ReducedN.Sight k u n, sightVal I S pi sg (k, u) n)) \/
        (exists k v a m u n, PackageSet.In (k, v) S /\
           SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           VSet.In u (realVersions (inst_real I) m) /\
           Installs S pi (k, v) (a, m) u /\ NSet.In n (peerNames I (m, u)) /\
           q' = (ReducedN.Link k v (a, m) u n, linkVal I S pi sg (k, v) n)) \/
        (exists k v a m, PackageSet.In (k, v) S /\
          SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           canBeAbsent I (k, v) a = true /\ ownAt I S pi (k, v) (a, m) = None /\
           q' = (ReducedN.Intermediate k v (a, m), ReducedV.Bot)) \/
        (exists q a m u d, PackageSet.In q S /\
          SourceNameSet.In (a, m) (childKeys I q) /\
           VSet.In u (realVersions (inst_real I) m) /\
           Installs S pi q (a, m) u /\ slotOf I (base q) a = Some d /\
           d_name d = m /\ exists s, d_desc d = Some s /\
           q' = (ReducedN.Desc a m s, ReducedV.Orig u)).
    Proof.
      intros I S pi sg q'; unfold coreResolution.
      rewrite !Reduced.PackageSet.union_spec, embedSet_gran; split.
      - intros [H | [H | [H | [H | [H | H]]]]].
        + left; exact H.
        + apply SOpt.mem_unionMap in H; destruct H as [[k v] [Hp H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOvt.mem_filterMap in H; destruct H as [u [Hu H]].
          unfold instNode in H; apply if_some_iff in H; destruct H as [Hb <-].
          apply installsb_iff in Hb.
          right; left; exists k, v, a, m, u.
          exact (conj Hp (conj Hm (conj Hu (conj Hb eq_refl)))).
        + apply SOpt.mem_unionMap in H; destruct H as [[k u] [Hc H]].
          apply SOat.mem_map in H; destruct H as [n [Ha ->]].
          right; right; left; exists k, u, n; exact (conj Hc (conj Ha eq_refl)).
        + apply SOpt.mem_unionMap in H; destruct H as [[k v] [Hp H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOvt.mem_unionMap in H; destruct H as [u [Hu H]].
          apply SOat.in_if_empty in H; destruct H as [Hb H].
          apply SOat.mem_map in H; destruct H as [n [Ha ->]].
          apply installsb_iff in Hb.
          right; right; right; left; exists k, v, a, m, u, n.
          exact (conj Hp (conj Hm (conj Hu (conj Hb (conj Ha eq_refl))))).
        + apply SOpt.mem_unionMap in H; destruct H as [[k v] [Hp H]].
          apply SOkt.mem_filterMap in H; destruct H as [[a m] [Hm H]].
          unfold absentNode in H; apply if_some_iff in H; destruct H as [Hb <-].
          apply Bool.andb_true_iff in Hb; destruct Hb as [Hl Ho].
          right; right; right; right; left; exists k, v, a, m.
          split; [exact Hp | split; [exact Hm | split; [exact Hl | split; [| reflexivity]]]].
          destruct (ownAt I S pi (k, v) (a, m));
            [discriminate Ho | reflexivity].
        + apply SOpt.mem_unionMap in H; destruct H as [q [Hq H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOvt.mem_filterMap in H; destruct H as [u [Hu H]].
          apply descNode_some in H; destruct H as [Hi [d [s [Hd [Ht [Hs ->]]]]]].
          right; right; right; right; right; exists q, a, m, u, d.
          do 6 (split; [assumption |]); exists s; split; [exact Hs | reflexivity].
      - intros [H | [[k [v [a [m [u [Hp [Hm [Hu [Hb ->]]]]]]]]] |
                 [[k [u [n [Hc [Ha ->]]]]] |
                  [[k [v [a [m [u [n [Hp [Hm [Hu [Hb [Ha ->]]]]]]]]]]] |
                   [[k [v [a [m [Hp [Hm [Hl [Ho ->]]]]]]]] |
                    [q [a [m [u [d [Hq [Hm [Hu [Hi [Hd [Ht [s [Hs ->]]]]]]]]]]]]]]]]]].
        + left; exact H.
        + right; left; apply SOpt.mem_unionMap; exists (k, v).
          split; [exact Hp |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOvt.mem_filterMap; exists u; split; [exact Hu |].
          unfold instNode; apply installsb_iff in Hb; rewrite Hb; reflexivity.
        + right; right; left; apply SOpt.mem_unionMap; exists (k, u);
            split; [exact Hc |].
          apply SOat.mem_map; exists n; split; [exact Ha | reflexivity].
        + right; right; right; left; apply SOpt.mem_unionMap; exists (k, v);
            split; [exact Hp |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOvt.mem_unionMap; exists u; split; [exact Hu |].
          apply SOat.in_if_empty; split; [apply installsb_iff; exact Hb |].
          apply SOat.mem_map; exists n; split; [exact Ha | reflexivity].
        + right; right; right; right; left; apply SOpt.mem_unionMap;
            exists (k, v); split; [exact Hp |].
          apply SOkt.mem_filterMap; exists (a, m); split; [exact Hm |].
          unfold absentNode; rewrite Hl, Ho; reflexivity.
        + right; right; right; right; right; apply SOpt.mem_unionMap; exists q;
            split; [exact Hq |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOvt.mem_filterMap; exists u; split; [exact Hu |].
          apply descNode_some; split; [exact Hi |].
          exists d, s; repeat split; assumption.
    Qed.

    Lemma sightVal_versions : forall I S pi sg k u n,
        IsResolution I S pi sg ->
        Reduced.VSet.In (sightVal I S pi sg (k, u) n)
          (versions I (ReducedN.Sight k u n)).
    Proof.
      intros I S pi sg [a m] v n Hres; cbn [versions fst snd].
      set (c := ((a, m), v)); unfold sightVal.
      rewrite !Reduced.VSet.add_spec.
      destruct (andb (chains I c n) (readb I S pi c n)); [| right; left; reflexivity].
      destruct (sg c n) as [w |] eqn:Hsg; [| left; reflexivity].
      right; right; apply orig_embedVS.
      exact (res_sight_range _ _ _ _ Hres c n w Hsg).
    Qed.

    Lemma sightVal_link : forall I S pi sg q a m u n,
        IsResolution I S pi sg -> PackageSet.In q S ->
          Installs S pi q (a, m) u ->
        NSet.In n (peerNames I (m, u)) ->
        Reduced.VSet.In (sightVal I S pi sg ((a, m), u) n)
          (sightSet I q ((a, m), u) n (linkVal I S pi sg q n)).
    Proof.
      intros I S pi sg q a0 m0 u n Hres Hq Hi Ha.
      set (k' := (a0, m0) : SourceName.t) in *.
      change (Reduced.VSet.In (sightVal I S pi sg (k', u) n)
                (sightSet I q (k', u) n (linkVal I S pi sg q n))).
      unfold sightVal.
      destruct (chains I (k', u) n) eqn:Hch; [| apply sightSet_free].
      destruct (readb I S pi (k', u) n) eqn:Hrd; [| apply sightSet_free].
      cbn [andb].
      apply (readb_iff I S pi sg (k', u) n Hres) in Hrd.
      destruct (res_peer_sight _ _ _ _ Hres q Hq a0 m0 u Hi n Ha Hch Hrd)
        as [Hsg Hplain].
      change (a0, m0) with k' in Hsg.
      pose proof (proj1 Hi) as Hc.
      unfold linkVal.
      destruct (showsAt I S pi sg q n) as [w |] eqn:E.
      - apply (showsAt_spec I S pi sg q n w Hres) in E.
        assert (Hs : sg (k', u) n = Some w) by (apply Hsg; left; exact E).
        rewrite Hs; apply sightSet_orig; right.
        split; [reflexivity | exact (Hplain w E)].
      - assert (Hno : forall w, ~ Shows I S pi sg q n w).
        { intros w Hw; apply (showsAt_spec I S pi sg q n w Hres) in Hw.
          rewrite E in Hw; discriminate Hw. }
        apply sightSet_bot.
        destruct (sg (k', u) n) as [w |] eqn:Hs.
        + pose proof (proj1 (Hsg w) Hs) as Ho.
          destruct Ho as [Hw | [Hd [_ Hw]]]; [destruct (Hno w Hw) |].
          right; right; split; [exact Hd |]; exists w; split; [reflexivity |].
          split.
          * exact (res_slot_range _ _ _ _ Hres (k', u) Hc n
                     (dp_dirs I (k', u) n Hd) w Hw).
          * exact (proj2 (res_default_sight _ _ _ _ Hres (k', u) Hc n w Hd Hrd Hw)).
        + right; left; split; [| reflexivity].
          destruct (dp I (k', u) n) eqn:Hd; [exfalso | reflexivity].
          destruct (proj2 (res_peer_default _ _ _ _ Hres q Hq a0 m0 u Hi n Hd)
                          Hno)
            as [u' [_ Hu']].
          assert (Ho : Offers I S pi sg q (k', u) n u')
            by (right; split; [exact Hd | split; [exact Hno | exact Hu']]).
          apply Hsg in Ho.
          pose proof (eq_trans (eq_sym Ho) Hs) as E'; discriminate E'.
    Qed.

    Lemma sightVal_holder : forall I S pi sg q a m u n,
        IsResolution I S pi sg -> Installs S pi q (a, m) u ->
        NSet.In n (peerNames I (m, u)) ->
        chains I q n = true ->
        sightVal I S pi sg q n = linkVal I S pi sg q n.
    Proof.
      intros I S pi sg q a'' m'' u n Hres Hi Ha Hch.
      assert (Hrd : readb I S pi q n = true)
        by (apply (readb_iff I S pi sg q n Hres); exists a'', m'', u;
            split; assumption).
      unfold sightVal, linkVal, showsAt; rewrite Hch, Hrd; cbn [andb].
      destruct (sg q n); reflexivity.
    Qed.

    Theorem npm_completeness : forall I S pi sg,
        IsResolution I S pi sg ->
        Reduced.IsResolution (reduce I)
          (coreResolution I S pi sg).
    Proof.
      unfold reduce.
      intros I S pi sg Hres.
      pose proof (res_available _ _ _ _ Hres) as Hsub.
      pose proof (res_slot_closure _ _ _ _ Hres) as Hslot.
      assert (Hreal : forall q, PackageSet.In q S ->
        PackageSet.In q (realPkgs I))
        by (intros q Hq; apply mem_realPkgs; exact (Hsub _ Hq)).
      assert (Hrv : forall q a m u, Installs S pi q (a, m) u ->
                 VSet.In u (realVersions (inst_real I) m)).
      { intros q a m u [HS _]; apply mem_realVersions; exact (proj2 (Hsub _ HS)). }
      assert (Hck : forall q a m u, Installs S pi q (a, m) u ->
                 SourceNameSet.In (a, m) (childKeys I q)).
      { intros q a m u [_ Hpi].
        exact (proj2 (proj2 (res_parent_closure _ _ _ _ Hres _ _ _ _ Hpi))). }
      assert (HcoreG : forall q, PackageSet.In q S ->
                 Reduced.PackageSet.In (embedPkg q) (coreResolution I S pi sg)).
      { intros [k v] Hq; apply mem_coreResolution; left.
        exists k, v; split; [exact Hq | reflexivity]. }
      assert (HcoreI : forall q k' u, PackageSet.In q S ->
                 Installs S pi q k' u ->
                 Reduced.PackageSet.In
                   (ReducedN.Intermediate (fst q) (snd q) k', ReducedV.Orig u)
                   (coreResolution I S pi sg)).
      { intros [k v] [a m] u Hq Hi; apply mem_coreResolution; right; left.
        exists k, v, a, m, u.
        exact (conj Hq (conj (Hck _ _ _ _ Hi) (conj (Hrv _ _ _ _ Hi)
                                                (conj Hi eq_refl)))). }
      assert (HcoreS : forall c n, PackageSet.In c S ->
                 NSet.In n (peerNames I (base c)) ->
                 Reduced.PackageSet.In (ReducedN.Sight (fst c) (snd c) n, sightVal I S pi sg c n)
                   (coreResolution I S pi sg)).
      { intros [k u] n Hc Hn; apply mem_coreResolution; right; right; left.
        exists k, u, n; exact (conj Hc (conj Hn eq_refl)). }
      assert (HcoreL : forall q a m u n, PackageSet.In q S -> Installs S pi q (a, m) u ->
                 NSet.In n (peerNames I (m, u)) ->
                 Reduced.PackageSet.In
                   (ReducedN.Link (fst q) (snd q) (a, m) u n,
                              linkVal I S pi sg q n)
                   (coreResolution I S pi sg)).
      { intros [k v] a m u n Hq Hi Hn; apply mem_coreResolution.
        right; right; right.
        left; exists k, v, a, m, u, n.
        exact (conj Hq (conj (Hck _ _ _ _ Hi) (conj (Hrv _ _ _ _ Hi)
                                                (conj Hi (conj Hn eq_refl))))). }
      constructor; cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p Hp; apply mem_coreResolution in Hp.
        destruct Hp as
          [[k [v [Hp ->]]] |
           [[k [v [a [m [u [Hp [Hm [Hu [Hi ->]]]]]]]]] |
            [[[a' m'] [u [n [Hc [Ha ->]]]]] |
             [[k [v [a [m [u [n [Hp [Hm [Hu [Hi [Ha ->]]]]]]]]]]] |
              [[k [v [a [m [Hp [Hm [Hl [Ho ->]]]]]]]] |
               [[k v] [a [m [u [d [Hp [Hm [Hu [Hi [Hsl [Ht [s [Hs ->]]]]]]]]]]]]]]]]]];
          cbn [fst snd] in *; apply Reduced.mem_versions;
            rewrite versions_reduceReal.
        + exact (versions_gran_real I k v).
        + exact (Hreal _ Hp).
        + apply orig_versions_intermediate.
          exact (installs_childCands I S pi sg (k, v) a m u Hres Hp Hm Hi).
        + split; [exact (Hreal _ Hp) | exact Hm].
        + exact (sightVal_versions I S pi sg (a', m') u n Hres).
        + split; [exact (Hreal _ Hc) | exact Ha].
        + cbn [versions]; apply mem_linkVers.
          apply mem_peerNames in Ha; destruct Ha as [theta [Hr <-]].
          exists theta; split; [exact Hr | split; [reflexivity |]].
          exact (linkVal_cands I S pi sg (k, v) a m u theta Hres Hp Hi Hr).
        + split; [exact (Hreal _ Hp) |].
          split; [exact Hm | split; [exact Hu | exact Ha]].
        + apply versions_intermediate; left; split; [reflexivity | exact Hl].
        + split; [exact (Hreal _ Hp) | exact Hm].
        + cbn [versions]; apply orig_embedVS; exact Hu.
        + cbn [ReducedName].
          destruct (slotOf_dep I _ _ _ Hsl) as [[d0 [Hin ->]] Hdir].
          exists (base (k, v)), d0; split; [exact Hin |].
          apply in_descOf; repeat split; assumption.
      - apply mem_coreResolution; left.
        exists (rootKey I), (snd (inst_root I)); split;
          [exact (res_root_mem _ _ _ _ Hres) |].
        unfold embedRoot, rootPkg, embedPkg; reflexivity.
      - intros p Hp n0 vs Hd.
        apply mem_reduceDeps in Hd; destruct Hd as [_ Hd].
        apply mem_coreResolution in Hp.
        destruct Hp as
          [[k [v [Hp ->]]] |
           [[k [v [a [m [u [Hp [Hm [Hu [Hi ->]]]]]]]]] |
            [[k [u [n [Hc [Ha ->]]]]] |
             [[k [v [a [m [u [n [Hp [Hm [Hu [Hi [Ha ->]]]]]]]]]]] |
              [[k [v [a [m [Hp [Hm [Hl [Ho ->]]]]]]]] |
               [[k v] [a [m [u [d [Hp [Hm [Hu [Hi [Hsl [Ht [s [Hs ->]]]]]]]]]]]]]]]]]];
          cbn [fst snd] in Hd.
        + rewrite dependees_gran in Hd.
          apply Reduced.DependeeSet.union_spec in Hd; destruct Hd as [Hd | Hd].
          * apply mem_entryEdges in Hd; destruct Hd as [a [Ha He]].
            injection He as -> ->.
            destruct (dp I (k, v) a) eqn:Hdp.
            -- destruct (ownAt I S pi (k, v) (slotKey I (base (k, v)) a))
                 as [w |] eqn:Ho.
               ++ pose proof (ownAt_some _ _ _ _ _ _ Ho) as Hi.
                  exists (ReducedV.Orig w); split.
                  ** apply mem_slotSet; right; exists w; split; [| reflexivity].
                     exact (res_slot_range _ _ _ _ Hres (k, v) Hp a Ha w Hi).
                  ** exact (HcoreI (k, v) _ w Hp Hi).
               ++ exists ReducedV.Bot; split.
                  ** apply mem_slotSet; left; split; [reflexivity | exact Hdp].
                  ** destruct (slotKey_dir I (base (k, v)) a) as [m Ek].
                     apply mem_coreResolution; right; right; right; right; left.
                     exists k, v, a, m.
                     split; [exact Hp |].
                     split; [rewrite <- Ek; apply slotKey_childKeys, dirs_childDirs;
                             exact Ha |].
                     split; [unfold canBeAbsent;
                             apply Bool.orb_true_iff; right; exact Hdp |].
                     split.
                     --- exact (eq_rect _ (fun k' => ownAt I S pi (k, v) k' = None) Ho _ Ek).
                     --- exact (f_equal (fun k' => (ReducedN.Intermediate k v k', ReducedV.Bot)) Ek).
            -- destruct (Hslot (k, v) Hp a Ha Hdp) as [w [Hw Hi]].
               exists (ReducedV.Orig w); split;
                 [apply mem_slotSet; right; exists w; split; [exact Hw | reflexivity] |].
               exact (HcoreI (k, v) _ w Hp Hi).
          * apply mem_rootPeerEdges in Hd.
            destruct Hd as [Hq [theta [Hr [Hact He]]]].
            injection He as -> ->.
            change ((k, v) = rootPkg I) in Hq.
            change (In (base (k, v), theta) (inst_peers I)) in Hr.
            change (peerActive I (base (k, v)) theta = true) in Hact.
            assert (Hbr : base (k, v) = inst_root I)
              by (rewrite Hq; apply base_rootPkg).
            change (exists u, Reduced.VSet.In u (embedVS (peerCandsAt I (base (k, v)) theta)) /\
                     Reduced.PackageSet.In (ReducedN.Intermediate k v (peerKeyAt I (base (k, v)) theta), u)
                       (coreResolution I S pi sg)).
            rewrite Hbr in Hr, Hact |- *.
            destruct (root_peer_installs I S pi sg theta Hres Hr Hact)
              as [w [Hw Hi]].
            rewrite <- Hq in Hi.
            exists (ReducedV.Orig w); split; [apply orig_embedVS; exact Hw |].
            exact (HcoreI (k, v) _ w Hp Hi).
        + apply dependees_intermediate in Hd.
          destruct Hd as [He | [Hd | [Hd | Hd]]]; [injection He as -> -> | | |].
          * exists (ReducedV.Orig u); split;
              [apply Reduced.VSet.singleton_spec; reflexivity |].
            exact (HcoreG ((a, m), u) (proj1 Hi)).
          * apply mem_linkEdges in Hd; destruct Hd as [theta [Hr He]].
            injection He as -> ->.
            assert (Ha : NSet.In (p_name theta) (peerNames I (m, u)))
              by (apply mem_peerNames; exists theta; split; [exact Hr | reflexivity]).
            exists (linkVal I S pi sg (k, v) (p_name theta)); split.
            -- exact (linkVal_cands I S pi sg (k, v) a m u theta Hres Hp Hi Hr).
            -- exact (HcoreL (k, v) a m u (p_name theta) Hp Hi Ha).
          * apply mem_ownSight in Hd; destruct Hd as [Hdp [Hmk He]].
            injection He as -> ->.
            exists (sightVal I S pi sg (k, v) a); split.
            -- unfold sightVal.
               destruct (andb (chains I (k, v) a) (readb I S pi (k, v) a))
                 eqn:Hcr.
               ++ apply Bool.andb_true_iff in Hcr; destruct Hcr as [_ Hrd].
                  apply (readb_iff I S pi sg _ _ Hres) in Hrd.
                  pose proof (eq_rect _ (fun k' => Installs S pi (k, v) k' u) Hi _ Hmk)
                    as Hi'.
                  destruct (res_default_sight _ _ _ _ Hres (k, v) Hp a u Hdp Hrd Hi')
                    as [Hs Hplain].
                  rewrite Hs; unfold plainKey.
                  match goal with |- context [SourceNameEqb.eqb ?x ?y] =>
                    replace (SourceNameEqb.eqb x y) with true
                      by (symmetry; apply SourceNameEqb.eqb_true_iff;
                        exact Hplain)
                  end.
                  apply Reduced.VSet.add_spec; left; reflexivity.
               ++ match goal with |- context [plainKey ?i ?p ?b] =>
                    destruct (plainKey i p b)
                  end;
                    [apply Reduced.VSet.add_spec; right |];
                    apply Reduced.VSet.singleton_spec; reflexivity.
            -- exact (HcoreS (k, v) a Hp
                        (chains_peerNames _ _ _ (dp_chains _ _ _ Hdp))).
          * apply mem_descEdges in Hd; destruct Hd as [d [s [Hsl [Ht [Hde He]]]]].
            injection He as -> ->.
            exists (ReducedV.Orig u); split; [apply Reduced.VSet.singleton_spec; reflexivity |].
            apply mem_coreResolution; right; right; right; right; right.
            exists (k, v), a, m, u, d.
            do 6 (split; [assumption |]); exists s; split; [exact Hde | reflexivity].
        + cbn [dependees] in Hd; destruct (SOhh.empty_in _ Hd).
        + apply dependees_link in Hd; destruct Hd as [He | [Hd | Hd]].
          * injection He as -> ->.
            exists (sightVal I S pi sg ((a, m), u) n); split.
            -- exact (sightVal_link I S pi sg (k, v) a m u n Hres Hp Hi Ha).
            -- exact (HcoreS ((a, m), u) n (proj1 Hi) Ha).
          * apply mem_holderEdges in Hd.
            destruct Hd as [[Hch He] | [Hch [Hh [Hxf He]]]].
            -- injection He as -> ->.
               exists (linkVal I S pi sg (k, v) n); split;
                 [apply Reduced.VSet.singleton_spec; reflexivity |].
               rewrite <- (sightVal_holder I S pi sg (k, v) a m u n Hres Hi Ha Hch).
               apply (HcoreS (k, v) n); [exact Hp |].
               unfold chains in Hch; apply Bool.andb_true_iff in Hch.
               apply NSet.mem_spec; exact (proj2 Hch).
            -- injection He as -> ->.
               exists (linkVal I S pi sg (k, v) n); split;
                 [apply Reduced.VSet.singleton_spec; reflexivity |].
               unfold linkVal.
               rewrite (showsAt_holds I S pi sg (k, v) n Hch Hh).
               destruct (ownAt I S pi (k, v) (slotKey I (base (k, v)) n))
                 as [w |] eqn:Hs.
               ++ exact (HcoreI (k, v) _ w Hp (ownAt_some _ _ _ _ _ _ Hs)).
               ++ destruct (slotKey_dir I (base (k, v)) n) as [m' Ek].
                  apply mem_coreResolution; right; right; right; right; left.
                  exists k, v, n, m'.
                  split; [exact Hp |]; split.
                  ** rewrite <- Ek; apply slotKey_childKeys, holds_childDirs; [exact Hh |].
                     apply mem_peerNames in Ha; destruct Ha as [theta [Hr <-]].
                     exact (peerDirs_peer I _ theta Hr).
                  ** split; [| split].
                     2: exact (eq_rect _ (fun k' => ownAt I S pi (k, v) k' = None) Hs _ Ek).
                     2: exact (f_equal (fun k' => (ReducedN.Intermediate k v k', ReducedV.Bot)) Ek).
                     destruct (canBeAbsent I (k, v) n) eqn:Hl; [reflexivity |].
                     destruct (holds_installed I S pi sg (k, v) n Hres Hp Hh Hl)
                       as [w Hw].
                     rewrite (ownAt_installs I S pi sg _ _ _ Hres Hw) in Hs.
                     discriminate Hs.
          * apply mem_dpEdges in Hd.
            destruct Hd as [Hdp [[w [Hx He]] | [Hx He]]]; injection He as -> ->.
            -- exists ReducedV.Bot; split; [apply Reduced.VSet.singleton_spec; reflexivity |].
               destruct (slotKey_dir I (base ((a, m), u)) n) as [m' Ek].
               apply mem_coreResolution; right; right; right; right; left.
               exists (a, m), u, n, m'.
               split; [exact (proj1 Hi) |].
               split; [rewrite <- Ek; apply slotKey_childKeys, dirs_childDirs, dp_dirs;
                       exact Hdp |].
               split; [unfold canBeAbsent;
                       apply Bool.orb_true_iff; right; exact Hdp |].
               split; [| exact (f_equal (fun k => (ReducedN.Intermediate (a, m) u k, ReducedV.Bot)) Ek)].
               match goal with |- ?x = None => destruct x as [w' |] eqn:Ho end;
                 [exfalso | reflexivity].
               assert (Hw : Shows I S pi sg (k, v) n w).
               { apply (showsAt_spec I S pi sg _ _ w Hres); unfold linkVal in Hx.
                 destruct (showsAt I S pi sg (k, v) n) as [w0 |];
                   [injection Hx as ->; reflexivity | discriminate Hx]. }
               exact (proj1 (res_peer_default _ _ _ _ Hres (k, v) Hp a m u
                               Hi n Hdp)
                        (ex_intro _ w Hw) w'
                        (eq_rect _ (fun k => Installs S pi ((a, m), u) k w')
                           (ownAt_some _ _ _ _ _ _ Ho) _ (eq_sym Ek))).
            -- assert (Hno : forall w, ~ Shows I S pi sg (k, v) n w).
               { intros w Hw; apply (showsAt_spec I S pi sg _ _ w Hres) in Hw.
                 unfold linkVal in Hx; rewrite Hw in Hx; discriminate Hx. }
               destruct (proj2 (res_peer_default _ _ _ _ Hres (k, v) Hp a m
                                  u Hi n Hdp) Hno)
                 as [u' [Hu' Hi']].
               exists (ReducedV.Orig u'); split;
                 [apply orig_embedVS; exact Hu' |].
               exact (HcoreI ((a, m), u) _ u' (proj1 Hi) Hi').
        + cbn [dependees] in Hd; destruct (SOhh.empty_in _ Hd).
        + cbn [dependees] in Hd; destruct (SOhh.empty_in _ Hd).
      - intros n v v' H1 H2.
        apply mem_coreResolution in H1; apply mem_coreResolution in H2.
        destruct H1 as
          [[k1 [v1 [Hp1 He1]]] |
           [[k1 [v1 [a1 [m1 [u1 [Hp1 [Hm1 [Hu1 [Hi1 He1]]]]]]]]] |
            [[k1 [u1 [n1 [Hc1 [Ha1 He1]]]]] |
             [[k1 [v1 [a1 [m1 [u1 [n1
                [Hp1 [Hm1 [Hu1 [Hi1 [Ha1 He1]]]]]]]]]]] |
              [[k1 [v1 [a1 [m1 [Hp1 [Hm1 [Hl1 [Ho1 He1]]]]]]]] |
               [[k1 v1] [a1 [m1 [u1 [d1 [Hp1 [Hm1 [Hu1 [Hi1 [Hs1 [Ht1 [s1 [Hd1 He1]]]]]]]]]]]]]]]]]];
        destruct H2 as
          [[k2 [v2 [Hp2 He2]]] |
           [[k2 [v2 [a2 [m2 [u2 [Hp2 [Hm2 [Hu2 [Hi2 He2]]]]]]]]] |
            [[k2 [u2 [n2 [Hc2 [Ha2 He2]]]]] |
             [[k2 [v2 [a2 [m2 [u2 [n2
                [Hp2 [Hm2 [Hu2 [Hi2 [Ha2 He2]]]]]]]]]]] |
              [[k2 [v2 [a2 [m2 [Hp2 [Hm2 [Hl2 [Ho2 He2]]]]]]]] |
               [[k2 v2] [a2 [m2 [u2 [d2 [Hp2 [Hm2 [Hu2 [Hi2 [Hs2 [Ht2 [s2 [Hd2 He2]]]]]]]]]]]]]]]]]];
          cbn [fst snd] in He1, He2; try congruence.
        + assert (k1 = k2) by congruence; assert (v1 = v2) by congruence;
            assert (a1 = a2) by congruence; assert (m1 = m2) by congruence; subst.
          rewrite (res_dir_unique _ _ _ _ Hres (k2, v2) a2 m2 u1 u2 Hi1 Hi2)
            in He1.
          congruence.
        + assert (k1 = k2) by congruence; assert (v1 = v2) by congruence;
            assert (a1 = a2) by congruence; assert (m1 = m2) by congruence; subst.
          rewrite (ownAt_installs I S pi sg _ _ _ Hres Hi1) in Ho2; discriminate Ho2.
        + assert (k1 = k2) by congruence; assert (v1 = v2) by congruence;
            assert (a1 = a2) by congruence; assert (m1 = m2) by congruence; subst.
          rewrite (ownAt_installs I S pi sg _ _ _ Hres Hi2) in Ho1; discriminate Ho1.
        + injection He1 as -> ->; injection He2 as <- <- <- ->.
          rewrite (res_desc_unique _ _ _ _ Hres (k1, v1) (k2, v2) a1 m1
                     u1 u2 d1 d2 s1 Hp1 Hp2 Hi1 Hi2 Hs1 Hs2 Ht1 Ht2 Hd1 Hd2).
          reflexivity.
    Qed.

    Theorem dependees_reducedNames : forall I p m vs,
        Reduced.PackageSet.In p (reduceReal I) ->
        Reduced.DependeeSet.In (m, vs) (dependees I p) ->
        ReducedNSet.In m (reducedNames I).
    Proof.
      intros I [n v'] n' vs Hp Hh; change n' with (fst (n', vs)).
      revert Hh; generalize (n', vs); intros h Hh; pose proof (reduced_reduceReal I n v' Hp) as Hn.
      apply Reduced.mem_versions in Hp as Hv'.
      rewrite (versions_reduceReal I n Hn) in Hv'.
      apply mem_reducedNames.
      destruct n as [k w | [a m] v [a' m'] | k v n | [a m] v [a' m'] u n | a m s];
        cbn [ReducedName] in Hn.
      - cbn [versions] in Hv'.
        apply Reduced.VSet.singleton_spec in Hv'; subst v'.
        rewrite dependees_gran in Hh;
          apply Reduced.DependeeSet.union_spec in Hh.
        destruct Hh as [Hh | Hh].
        + apply mem_entryEdges in Hh; destruct Hh as [a [Ha ->]].
          cbn [fst snd ReducedName]; split; [exact Hn |].
          apply slotKey_childKeys, dirs_childDirs; exact Ha.
        + apply mem_rootPeerEdges in Hh; destruct Hh as [Hq [theta [Hr [Hact ->]]]].
          cbn [fst snd ReducedName]; split; [exact Hn |].
          change ((k, w) = rootPkg I) in Hq.
          change (In (base (k, w), theta) (inst_peers I)) in Hr.
          change (peerActive I (base (k, w)) theta = true) in Hact.
          change (SourceNameSet.In (peerKeyAt I (base (k, w)) theta)
                    (childKeys I (k, w))).
          change (k, w) with (fst (k, w), snd (k, w)).
          rewrite <- surjective_pairing, Hq.
          rewrite Hq, base_rootPkg in Hr, Hact.
          rewrite base_rootPkg; exact (rootPeer_childKeys I theta Hr Hact).
      - destruct Hn as [Hkv Hm].
        apply versions_intermediate in Hv'.
        destruct Hv' as [[-> _] | [u [Hu ->]]];
          [cbn [dependees] in Hh; destruct (SOhh.empty_in _ Hh) |].
        apply dependees_intermediate in Hh.
        destruct Hh as [-> | [Hh | [Hh | Hh]]].
        + cbn [fst ReducedName]; exact (childCands_real I ((a, m), v) a' m' u Hu).
        + apply mem_linkEdges in Hh; destruct Hh as [theta [Hr ->]].
          cbn [fst snd ReducedName].
          split; [exact Hkv | split; [exact Hm | split]].
          * pose proof (childCands_real I ((a, m), v) a' m' u Hu) as H.
            apply mem_realPkgs in H; destruct H as [_ H].
            apply mem_realVersions; exact H.
          * apply mem_peerNames; exists theta; split; [exact Hr | reflexivity].
        + apply mem_ownSight in Hh; destruct Hh as [Hdp [_ ->]].
          cbn [fst snd ReducedName]; split; [exact Hkv |].
          exact (chains_peerNames I ((a, m), v) a' (dp_chains _ _ _ Hdp)).
        + apply mem_descEdges in Hh; destruct Hh as [d [s [Hsl [Ht [Hde ->]]]]].
          cbn [fst ReducedName].
          destruct (slotOf_dep I _ _ _ Hsl) as [[d0 [Hin ->]] Hdir].
          exists (base ((a, m), v)), d0; split; [exact Hin |].
          apply in_descOf; repeat split; assumption.
      - cbn [dependees] in Hh; destruct (SOhh.empty_in _ Hh).
      - destruct Hn as [Hkv [Hm [Hu Ha]]].
        assert (Hmu : PackageSet.In ((a', m'), u) (realPkgs I)).
        { apply mem_realPkgs; split;
            [exact (childKeys_keysOf I _ (a', m') Hm) |].
          apply mem_realVersions in Hu; exact Hu. }
        apply dependees_link in Hh; destruct Hh as [-> | [Hh | Hh]].
        + cbn [fst ReducedName]; split; [exact Hmu | exact Ha].
        + apply mem_holderEdges in Hh.
          destruct Hh as [[Hch ->] | [_ [Hh [_ ->]]]];
            cbn [fst snd ReducedName]; split; try exact Hkv.
          * unfold chains in Hch; apply Bool.andb_true_iff in Hch.
            apply NSet.mem_spec; exact (proj2 Hch).
          * apply slotKey_childKeys, holds_childDirs; [exact Hh |].
            apply mem_peerNames in Ha; destruct Ha as [theta [Hr <-]].
            exact (peerDirs_peer I _ theta Hr).
        + apply mem_dpEdges in Hh.
          destruct Hh as [Hdp [[w [_ ->]] | [_ ->]]];
            cbn [fst snd ReducedName]; (split; [exact Hmu |]);
            apply slotKey_childKeys, dirs_childDirs, dp_dirs; exact Hdp.
      - cbn [dependees] in Hh; destruct (SOhh.empty_in _ Hh).
    Qed.

    Inductive Reached (I : Inst) : Reduced.Package.t -> Prop :=
    | reached_root : Reached I (embedRoot I)
    | reached_dependee : forall p n vs v,
        Reached I p -> Reduced.DependeeSet.In (n, vs) (dependees I p) ->
        Reduced.VSet.In v (versions I n) -> Reached I (n, v).

    Theorem reached_reduceReal : forall I p,
        RealPackageSet.In (inst_root I) (inst_real I) ->
        Reached I p -> Reduced.PackageSet.In p (reduceReal I).
    Proof.
      intros I p Hroot H; induction H as [| p n vs v Hp IH Hh Hv].
      - assert (Hr : PackageSet.In (rootPkg I) (realPkgs I)).
        { apply mem_realPkgs; split;
            [| rewrite <- surjective_pairing; exact Hroot].
          unfold keysOf; apply SourceNameSet.add_spec; left; reflexivity. }
        unfold embedRoot, embedPkg.
        apply Reduced.mem_versions; rewrite versions_reduceReal by exact Hr.
        exact (versions_gran_real I (fst (rootPkg I)) (snd (rootPkg I))).
      - apply Reduced.mem_versions; rewrite versions_reduceReal; [exact Hv |].
        apply mem_reducedNames; exact (dependees_reducedNames I p n vs IH Hh).
    Qed.

    Theorem lookup_resolution : forall I S,
        RealPackageSet.In (inst_root I) (inst_real I) ->
        (forall p, Reduced.PackageSet.In p S -> Reached I p) ->
        Reduced.PackageSet.In (embedRoot I) S ->
        (forall p, Reduced.PackageSet.In p S ->
         forall n vs, Reduced.DependeeSet.In (n, vs) (dependees I p) ->
         exists v, Reduced.VSet.In v vs /\ Reduced.PackageSet.In (n, v) S) ->
        Reduced.VersionUnique S ->
        Reduced.IsResolution (reduce I) S.
    Proof.
      unfold reduce.
      intros I S Hroot Hreach HrS Hclo Huniq; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p Hp; exact (reached_reduceReal I p Hroot (Hreach p Hp)).
      - exact HrS.
      - intros p Hp n vs Hd; apply mem_reduceDeps in Hd.
        exact (Hclo p Hp n vs (proj2 Hd)).
      - exact Huniq.
    Qed.

    Module Locality.

      Definition repoPreimage (I : Inst) (ns : NSet.t) : RealPackageSet.t :=
        RealPackageSet.filter (fun p => NSet.mem (fst p) ns) (inst_real I).

      Definition subInst (I : Inst) (ns : NSet.t)
          (D : list (RealPackage.t * Dependency))
          (Th : list (RealPackage.t * PeerDependency))
        : Inst :=
        {| inst_real := repoPreimage I ns
         ; inst_deps := D
         ; inst_peers := Th
         ; inst_ovr := inst_ovr I
         ; inst_root := inst_root I |}.

      Definition ownDependencies (I : Inst) (p : RealPackage.t)
        : list (RealPackage.t * Dependency) :=
        List.filter (fun q => RealPackageEqb.eqb (fst q) p) (inst_deps I).

      Definition ownPeerDependencies (I : Inst) (p : RealPackage.t)
        : list (RealPackage.t * PeerDependency) :=
        List.filter (fun q => RealPackageEqb.eqb (fst q) p) (inst_peers I).

      Definition twoPeers (I : Inst) (p p_c : RealPackage.t)
        : list (RealPackage.t * PeerDependency) :=
        List.filter
          (fun q => orb (RealPackageEqb.eqb (fst q) p)
            (RealPackageEqb.eqb (fst q) p_c))
          (inst_peers I).

      Definition twoDeps (I : Inst) (p p_c : RealPackage.t)
        : list (RealPackage.t * Dependency) :=
        List.filter
          (fun q => orb (RealPackageEqb.eqb (fst q) p)
            (RealPackageEqb.eqb (fst q) p_c))
          (inst_deps I).

      Definition peerDependenciesNamed (I : Inst) (n : N.t)
        : list (RealPackage.t * PeerDependency) :=
        List.filter (fun q => NEqb.eqb (p_name (snd q)) n) (inst_peers I).

      Definition dependeeNames (I : Inst) (p : RealPackage.t) : NSet.t :=
        namesOfL d_name (dependenciesOf I p).

      Lemma mem_repoPreimage : forall I ns m v,
          RealPackageSet.In (m, v) (repoPreimage I ns) <->
          RealPackageSet.In (m, v) (inst_real I) /\ NSet.In m ns.
      Proof.
        intros I ns m v; unfold repoPreimage;
          rewrite RealPackageSetSpecs.filter_spec'.
        rewrite NSet.mem_spec; reflexivity.
      Qed.

      Lemma repo_subInst : forall I ns D Th n w,
          NSet.In n ns ->
          (RealPackageSet.In (n, w) (inst_real (subInst I ns D Th)) <->
           RealPackageSet.In (n, w) (inst_real I)).
      Proof.
        intros I ns D Th n w Hn; cbn [inst_real subInst].
        rewrite mem_repoPreimage; cbn [fst]; split;
          [intros [H _]; exact H | intro H; split; [exact H | exact Hn]].
      Qed.

      Lemma realVersions_subInst : forall I ns D Th n,
          NSet.In n ns ->
          realVersions (inst_real (subInst I ns D Th)) n =
          realVersions (inst_real I) n.
      Proof.
        intros I ns D Th n Hn; apply VSet.ext; intro w.
        rewrite !mem_realVersions; apply repo_subInst; exact Hn.
      Qed.

      Lemma ownDependencies_id : forall I p,
          ownedBy p (ownDependencies I p) = ownedBy p (inst_deps I).
      Proof.
        intros I p; unfold ownDependencies; apply ownedBy_filter.
        intros d _; cbn [fst]; apply RealPackageEqb.eqb_refl.
      Qed.

      Lemma ownPeerDependencies_id : forall I p,
          ownedBy p (ownPeerDependencies I p) = ownedBy p (inst_peers I).
      Proof.
        intros I p; unfold ownPeerDependencies; apply ownedBy_filter.
        intros theta _; cbn [fst]; apply RealPackageEqb.eqb_refl.
      Qed.

      Lemma twoPeers_left : forall I p p_c,
          ownedBy p (twoPeers I p p_c) = ownedBy p (inst_peers I).
      Proof.
        intros I p p_c; unfold twoPeers; apply ownedBy_filter.
        intros theta _; cbn [fst]; rewrite RealPackageEqb.eqb_refl; reflexivity.
      Qed.

      Lemma twoPeers_right : forall I p p_c,
          ownedBy p_c (twoPeers I p p_c) = ownedBy p_c (inst_peers I).
      Proof.
        intros I p p_c; unfold twoPeers; apply ownedBy_filter.
        intros theta _; cbn [fst];
          rewrite RealPackageEqb.eqb_refl, Bool.orb_true_r.
        reflexivity.
      Qed.

      Lemma twoDeps_left : forall I p p_c,
          ownedBy p (twoDeps I p p_c) = ownedBy p (inst_deps I).
      Proof.
        intros I p p_c; unfold twoDeps; apply ownedBy_filter.
        intros d _; cbn [fst]; rewrite RealPackageEqb.eqb_refl; reflexivity.
      Qed.

      Lemma twoDeps_right : forall I p p_c,
          ownedBy p_c (twoDeps I p p_c) = ownedBy p_c (inst_deps I).
      Proof.
        intros I p p_c; unfold twoDeps; apply ownedBy_filter.
        intros d _; cbn [fst]; rewrite RealPackageEqb.eqb_refl, Bool.orb_true_r.
        reflexivity.
      Qed.

      Lemma mem_peerNames_named : forall I ns D n p,
          NSet.mem n
            (peerNames (subInst I ns D (peerDependenciesNamed I n)) p) =
          NSet.mem n (peerNames I p).
      Proof.
        intros I ns D n p; apply Bool.eq_iff_eq_true.
        rewrite !NSet.mem_spec, !mem_peerNames; cbn [inst_peers subInst].
        unfold peerDependenciesNamed.
        split; intros [theta [Hr Hn]]; exists theta; split; try exact Hn.
        - apply List.filter_In in Hr; exact (proj1 Hr).
        - apply List.filter_In; split;
            [exact Hr | cbn [snd]; apply NEqb.eqb_true_iff; exact Hn].
      Qed.

      Lemma mem_rootPeerDirs_named : forall I ns D n,
          NSet.mem n
            (rootPeerDirs (subInst I ns D (peerDependenciesNamed I n))) =
          NSet.mem n (rootPeerDirs I).
      Proof.
        intros I ns D n; apply Bool.eq_iff_eq_true.
        rewrite !NSet.mem_spec, !mem_rootPeerDirs; cbn [inst_peers subInst].
        unfold peerDependenciesNamed.
        split; intros [p [theta [Hp Hr]]]; exists p, theta; split; try exact Hr.
        - apply List.filter_In in Hp; exact (proj1 Hp).
        - apply List.filter_In; split;
            [exact Hp | apply NEqb.eqb_true_iff; exact (proj2 Hr)].
      Qed.

      Lemma chains_named : forall I ns D n q,
          chains (subInst I ns D (peerDependenciesNamed I n)) q n =
          chains I q n.
      Proof.
        intros I ns D n q; unfold chains.
        change (rootPkg (subInst I ns D (peerDependenciesNamed I n)))
          with (rootPkg I).
        rewrite mem_peerNames_named; reflexivity.
      Qed.

      Lemma dependenciesOf_agree : forall I ns D Th p,
          ownedBy p D = ownedBy p (inst_deps I) ->
          dependenciesOf (subInst I ns D Th) p = dependenciesOf I p.
      Proof.
        intros I ns D Th p HD; unfold dependenciesOf, depActive.
        cbn [inst_deps inst_root subInst]; rewrite HD; reflexivity.
      Qed.

      Lemma slotOf_agree : forall I ns D Th p a,
          ownedBy p D = ownedBy p (inst_deps I) ->
          slotOf (subInst I ns D Th) p a = slotOf I p a.
      Proof.
        intros I ns D Th p a HD; unfold slotOf.
        rewrite (dependenciesOf_agree I ns D Th p HD); reflexivity.
      Qed.

      Lemma dirs_agree : forall I ns D Th p,
          ownedBy p D = ownedBy p (inst_deps I) ->
          dirs (subInst I ns D Th) p = dirs I p.
      Proof.
        intros I ns D Th p HD; unfold dirs.
        rewrite (dependenciesOf_agree I ns D Th p HD); reflexivity.
      Qed.

      Lemma slotKey_agree : forall I ns D Th p a,
          ownedBy p D = ownedBy p (inst_deps I) ->
          slotKey (subInst I ns D Th) p a = slotKey I p a.
      Proof.
        intros I ns D Th p a HD; unfold slotKey.
        rewrite (slotOf_agree I ns D Th p a HD); reflexivity.
      Qed.

      Lemma peerNames_agree : forall I ns D Th p,
          ownedBy p Th = ownedBy p (inst_peers I) ->
          peerNames (subInst I ns D Th) p = peerNames I p.
      Proof.
        intros I ns D Th p Hp; unfold peerNames, peerDependenciesAt.
        cbn [inst_peers subInst]; rewrite Hp; reflexivity.
      Qed.

      Lemma chains_agree : forall I ns D Th q n,
          ownedBy (base q) Th = ownedBy (base q) (inst_peers I) ->
          chains (subInst I ns D Th) q n = chains I q n.
      Proof.
        intros I ns D Th q n Hp; unfold chains.
        change (rootPkg (subInst I ns D Th)) with (rootPkg I).
        rewrite (peerNames_agree I ns D Th (base q) Hp); reflexivity.
      Qed.

      Lemma holds_agree : forall I ns D Th q n,
          ownedBy (base q) D = ownedBy (base q) (inst_deps I) ->
          holds (subInst I ns D Th) q n = holds I q n.
      Proof.
        intros I ns D Th q n Hd; unfold holds.
        change (rootPkg (subInst I ns D Th)) with (rootPkg I).
        rewrite (dirs_agree I ns D Th (base q) Hd); reflexivity.
      Qed.

      Lemma dp_agree : forall I ns D Th q n,
          ownedBy (base q) D = ownedBy (base q) (inst_deps I) ->
          chains (subInst I ns D Th) q n = chains I q n ->
          dp (subInst I ns D Th) q n = dp I q n.
      Proof.
        intros I ns D Th q n Hd Hch; unfold dp.
        rewrite Hch, (dirs_agree I ns D Th (base q) Hd); reflexivity.
      Qed.

      Lemma canBeAbsent_agree : forall I ns D Th q n,
          ownedBy (base q) D = ownedBy (base q) (inst_deps I) ->
          chains (subInst I ns D Th) q n = chains I q n ->
          canBeAbsent (subInst I ns D Th) q n = canBeAbsent I q n.
      Proof.
        intros I ns D Th q n Hd Hch; unfold canBeAbsent.
        change (rootPkg (subInst I ns D Th)) with (rootPkg I).
        rewrite (dirs_agree I ns D Th (base q) Hd),
          (dp_agree I ns D Th q n Hd Hch); reflexivity.
      Qed.

      Lemma slotCands_agree : forall I ns D Th p,
          ownedBy p D = ownedBy p (inst_deps I) ->
          (forall d, In d (dependenciesOf I p) -> NSet.In (d_name d) ns) ->
          forall a,
            slotCands (subInst I ns D Th) p a =
            slotCands I p a.
      Proof.
        intros I ns D Th p HD Hname a; unfold slotCands.
        rewrite (slotOf_agree I ns D Th p a HD).
        destruct (slotOf I p a) as [d |] eqn:Hd; [| reflexivity].
        cbn [inst_ovr subInst].
        rewrite realVersions_subInst; [reflexivity |].
        apply Hname; exact (proj1 (findDepL_some _ _ _ Hd)).
      Qed.

      Lemma peerCandsAt_agree : forall I ns D Th p theta,
          ownedBy p D = ownedBy p (inst_deps I) ->
          (forall m, slotKey I p (p_name theta) = (p_name theta, m) -> NSet.In m ns) ->
          peerCandsAt (subInst I ns D Th) p theta = peerCandsAt I p theta.
      Proof.
        intros I ns D Th p theta Hd Hn; unfold peerCandsAt, peerKeyAt.
        rewrite (slotKey_agree I ns D Th p (p_name theta) Hd).
        destruct (slotKey_dir I p (p_name theta)) as [m Ek]; rewrite Ek.
        cbn [inst_ovr subInst]; rewrite realVersions_subInst;
          [reflexivity | exact (Hn m Ek)].
      Qed.

      Lemma dependeeNames_spec : forall I p d,
          In d (dependenciesOf I p) -> NSet.In (d_name d) (dependeeNames I p).
      Proof.
        intros I p d Hd; unfold dependeeNames; apply mem_namesOfL.
        exists d; split; [exact Hd | reflexivity].
      Qed.

      Lemma childCands_agree : forall I ns D Th (q : Package.t) a m,
          ownedBy (base q) D = ownedBy (base q) (inst_deps I) ->
          (forall d, In d (dependenciesOf I (base q)) ->
             NSet.In (d_name d) ns) ->
          NSet.In m ns ->
          NSet.mem a (rootPeerDirs (subInst I ns D Th)) =
            NSet.mem a (rootPeerDirs I) ->
          chains (subInst I ns D Th) q a = chains I q a ->
          childCands (subInst I ns D Th) q (a, m) =
          childCands I q (a, m).
      Proof.
        intros I ns D Th q a m Hd Ht Hm Hpa Hch; unfold childCands.
        change (rootPkg (subInst I ns D Th)) with (rootPkg I).
        rewrite (slotKey_agree I ns D Th (base q) a Hd).
        rewrite (dirs_agree I ns D Th (base q) Hd).
        rewrite Hpa, Hch.
        match goal with |- context [SourceNameEqb.eqb ?x ?y] => destruct (SourceNameEqb.eqb x y) end;
          destruct (chains I q a);
          destruct (NSet.mem a (dirs I (base q)));
          destruct (andb (PackageEqb.eqb q (rootPkg I)) (NSet.mem a (rootPeerDirs I)));
          try reflexivity;
          first [apply slotCands_agree; assumption | apply realVersions_subInst; exact Hm].
      Qed.

      Lemma slotKey_in : forall I p a m ns,
          NSet.In a ns ->
          (forall d, In d (dependenciesOf I p) -> NSet.In (d_name d) ns) ->
          slotKey I p a = (a, m) -> NSet.In m ns.
      Proof.
        intros I p a m ns Ha Ht; unfold slotKey.
        destruct (slotOf I p a) as [d |] eqn:Hd; intro E; inversion E; subst;
          [apply Ht; exact (proj1 (findDepL_some _ _ _ Hd)) | exact Ha].
      Qed.

      Theorem versions_lookupGranular : forall I a m w,
          versions I (ReducedN.Granular (a, m) w) =
            Reduced.VSet.singleton (ReducedV.Orig w).
      Proof. intros I a m w; reflexivity. Qed.

      Definition intermediateSubInst (I : Inst) (p : RealPackage.t)
          '((a, m) : SourceName.t) : Inst :=
        subInst I (NSet.add m (dependeeNames I p)) (ownDependencies I p)
          (peerDependenciesNamed I a).

      Theorem versions_lookupIntermediate : forall I a m v a' m',
          versions I (ReducedN.Intermediate (a, m) v (a', m')) =
          versions (intermediateSubInst I (m, v) (a', m'))
            (ReducedN.Intermediate (a, m) v (a', m')).
      Proof.
        intros I a m v a' m'; symmetry; cbn [versions];
          unfold intermediateSubInst; cbn [fst snd].
        rewrite (canBeAbsent_agree I _ _ _ ((a, m), v) a' (ownDependencies_id I (m, v))
                   (chains_named I _ _ a' ((a, m), v))).
        rewrite childCands_agree; [reflexivity | ..].
        - apply ownDependencies_id.
        - intros d Hd; apply NSet.add_spec; right;
            apply dependeeNames_spec; exact Hd.
        - apply NSet.add_spec; left; reflexivity.
        - apply mem_rootPeerDirs_named.
        - apply chains_named.
      Qed.

      Lemma versions_intermediate_mono : forall I' I k v k',
          inst_real I' = inst_real I -> inst_deps I' = inst_deps I ->
          inst_ovr I' = inst_ovr I -> inst_root I' = inst_root I ->
          incl (inst_peers I') (inst_peers I) ->
          Reduced.VSet.Subset (versions I' (ReducedN.Intermediate k v k'))
            (versions I (ReducedN.Intermediate k v k')).
      Proof.
        intros [R' D' Th' ovr' r'] [R D Th ovr r] k v [a m]
          HR HD HO Hr HTh;
          cbn [inst_real inst_deps inst_ovr inst_root inst_peers] in *;
          subst R' D' ovr' r'.
        set (I' := MkInst R D Th' ovr r).
        set (I := MkInst R D Th ovr r).
        assert (Hch : forall q n, chains I' q n = true -> chains I q n = true).
        { intros q n; unfold chains.
          change (rootPkg I') with (rootPkg I).
          rewrite !Bool.andb_true_iff, !NSet.mem_spec, !mem_peerNames.
          intros [Hq [theta [Htheta Hn]]]; split; [exact Hq |].
          exists theta; split; [exact (HTh _ Htheta) | exact Hn]. }
        assert (Hrp : forall n, NSet.mem n (rootPeerDirs I') = true ->
                   NSet.mem n (rootPeerDirs I) = true).
        { intro n; rewrite !NSet.mem_spec, !mem_rootPeerDirs.
          intros [p [theta [Htheta Htheta']]]; exists p, theta.
          split; [exact (HTh _ Htheta) | exact Htheta']. }
        assert (Hcb : forall q n, canBeAbsent I' q n = true ->
                   canBeAbsent I q n = true).
        { intros q n; unfold canBeAbsent, dp.
          change (rootPkg I') with (rootPkg I); change (dirs I') with (dirs I).
          rewrite !Bool.orb_true_iff, !Bool.andb_true_iff.
          intros [H | [H1 H2]]; [left; exact H |].
          right; split; [exact (Hch _ _ H1) | exact H2]. }
        assert (Hcc : VSet.Subset (childCands I' (k, v) (a, m))
                        (childCands I (k, v) (a, m))).
        { unfold childCands.
          change (slotKey I') with (slotKey I); change (dirs I') with (dirs I).
          change (slotCands I') with (slotCands I).
          change (rootPkg I') with (rootPkg I).
          change (inst_real I') with (inst_real I).
          match goal with |- context [SourceNameEqb.eqb ?x ?y] => destruct (SourceNameEqb.eqb x y) end;
            [| intros u Hu; exact Hu].
          destruct (NSet.mem a (dirs I (base (k, v))));
            [intros u Hu; exact Hu |].
          destruct (chains I' (k, v) a) eqn:E1;
            [intros u Hu; destruct (VSet.empty_spec Hu) |].
          destruct (chains I (k, v) a) eqn:E2.
          - unfold chains in E2; apply Bool.andb_true_iff in E2.
            destruct E2 as [E2 _]; apply Bool.negb_true_iff in E2.
            rewrite E2; intros u Hu; destruct (VSet.empty_spec Hu).
          - destruct (PackageEqb.eqb (k, v) (rootPkg I)); cbn [andb];
              [| intros u Hu; exact Hu].
            destruct (NSet.mem a (rootPeerDirs I')) eqn:E3;
              [rewrite (Hrp _ E3); intros u Hu; exact Hu |].
            intros u Hu; destruct (VSet.empty_spec Hu). }
        intro u'; rewrite !versions_intermediate.
        intros [[-> Hb] | [u [Hu ->]]].
        - left; split; [reflexivity | exact (Hcb _ _ Hb)].
        - right; exists u; split; [exact (Hcc _ Hu) | reflexivity].
      Qed.

      Definition sightSubInst (I : Inst) (p_c : RealPackage.t)
          (n : N.t) : Inst :=
        subInst I (NSet.add n (dependeeNames I p_c)) (ownDependencies I p_c)
          (ownPeerDependencies I p_c).

      Lemma sightCandsL_agree : forall I ns D Th n l,
          NSet.In n ns ->
          sightCandsL (subInst I ns D Th) n l = sightCandsL I n l.
      Proof.
        intros I ns D Th n l Hn; induction l as [| theta l IH];
          cbn [sightCandsL]; [reflexivity |].
        unfold plainCands; cbn [inst_ovr subInst].
        rewrite realVersions_subInst, IH; [reflexivity | exact Hn].
      Qed.

      Theorem versions_lookupSight : forall I a m v n,
          versions I (ReducedN.Sight (a, m) v n) =
          versions (sightSubInst I (m, v) n) (ReducedN.Sight (a, m) v n).
      Proof.
        intros I a m v n; symmetry; cbn [versions snd].
        unfold sightSubInst, sightCands.
        rewrite sightCandsL_agree; [| apply NSet.add_spec; left; reflexivity].
        rewrite (slotCands_agree I _ _ _ (m, v) (ownDependencies_id I (m, v)));
          [| intros d Hd; apply NSet.add_spec; right; apply dependeeNames_spec; exact Hd].
        unfold peerDependenciesAt; cbn [inst_peers subInst].
        rewrite ownPeerDependencies_id; reflexivity.
      Qed.

      Definition descSubInst (I : Inst) (m : N.t) : Inst :=
        subInst I (NSet.singleton m) nil nil.

      Theorem versions_lookupDesc : forall I a m s,
          versions I (ReducedN.Desc a m s) =
          versions (descSubInst I m) (ReducedN.Desc a m s).
      Proof.
        intros I a m s; symmetry; cbn [versions]; unfold descSubInst.
        rewrite realVersions_subInst; [reflexivity | apply NSet.singleton_spec; reflexivity].
      Qed.

      Lemma linkCands_agree : forall I ns D Th (q c : Package.t) theta,
          ownedBy (base q) D = ownedBy (base q) (inst_deps I) ->
          ownedBy (base q) Th = ownedBy (base q) (inst_peers I) ->
          ownedBy (base c) D = ownedBy (base c) (inst_deps I) ->
          ownedBy (base c) Th = ownedBy (base c) (inst_peers I) ->
          (forall m, slotKey I (base q) (p_name theta) = (p_name theta, m) ->
             NSet.In m ns) ->
          (forall d, In d (dependenciesOf I (base c)) -> NSet.In (d_name d) ns) ->
          linkCands (subInst I ns D Th) q c theta = linkCands I q c theta.
      Proof.
        intros I ns D Th q c theta Hd Hp Hdc Hpc Hn Htc.
        unfold linkCands, peerCands, peerOpt; cbv zeta.
        rewrite (chains_agree I ns D Th q _ Hp),
          (holds_agree I ns D Th q _ Hd),
          (canBeAbsent_agree I ns D Th q _ Hd (chains_agree I ns D Th q _ Hp)),
          (peerCandsAt_agree I ns D Th (base q) theta Hd Hn),
          (slotCands_agree I ns D Th (base c) Hdc Htc (p_name theta)),
          (dp_agree I ns D Th c _ Hdc (chains_agree I ns D Th c _ Hpc)).
        reflexivity.
      Qed.

      Definition linkSubInst (I : Inst) (p p_c : RealPackage.t)
          (n : N.t) : Inst :=
        subInst I
          (NSet.add n (NSet.union (dependeeNames I p) (dependeeNames I p_c)))
          (twoDeps I p p_c) (twoPeers I p p_c).

      Theorem versions_lookupLink : forall I a m v a' m' u n,
          versions I (ReducedN.Link (a, m) v (a', m') u n) =
          versions (linkSubInst I (m, v) (m', u) n)
            (ReducedN.Link (a, m) v (a', m') u n).
      Proof.
        intros I a m v a' m' u n; symmetry; cbn [versions].
        unfold linkSubInst, linkVers.
        change (base ((a', m'), u)) with (m', u).
        unfold peerDependenciesAt at 1; cbn [inst_peers subInst].
        rewrite twoPeers_right; fold (peerDependenciesAt I (m', u)).
        induction (peerDependenciesAt I (m', u)) as [| theta l IH];
          cbn [linkVersL]; [reflexivity |].
        rewrite IH; destruct (NEqb.eqb (p_name theta) n) eqn:Hn; [| reflexivity].
        apply NEqb.eqb_true_iff in Hn.
        rewrite (linkCands_agree I _ _ _ ((a, m), v) ((a', m'), u) theta
                   (twoDeps_left I (m, v) (m', u))
                   (twoPeers_left I (m, v) (m', u))
                   (twoDeps_right I (m, v) (m', u))
                   (twoPeers_right I (m, v) (m', u))); [reflexivity | |].
        - intro m0; apply slotKey_in;
            [rewrite Hn; apply NSet.add_spec; left; reflexivity |].
          intros d Hd; apply NSet.add_spec; right; apply NSet.union_spec; left.
          apply dependeeNames_spec; exact Hd.
        - intros d Hd; apply NSet.add_spec; right; apply NSet.union_spec; right.
          apply dependeeNames_spec; exact Hd.
      Qed.

      Definition pkgSubInst (I : Inst) (p : RealPackage.t) : Inst :=
        subInst I (NSet.union (dependeeNames I p) (peerNames I p))
          (ownDependencies I p) (ownPeerDependencies I p).

      Lemma slotKey_peerNames : forall I p p' theta m,
          In theta (peerDependenciesAt I p') ->
          slotKey I p (p_name theta) = (p_name theta, m) ->
          NSet.In m (NSet.union (dependeeNames I p) (peerNames I p')).
      Proof.
        intros I p p' theta m Hr; unfold slotKey.
        destruct (slotOf I p (p_name theta)) as [d |] eqn:Hd; intro E; inversion E;
          subst; apply NSet.union_spec.
        - left; apply dependeeNames_spec;
            exact (proj1 (findDepL_some _ _ _ Hd)).
        - right; unfold peerNames; apply mem_namesOfL.
          exists theta; split; [exact Hr | reflexivity].
      Qed.

      Lemma peerDeps_agree : forall I k v p p',
          let I' := subInst I
                      (NSet.union (dependeeNames I p) (peerNames I p'))
                      (ownDependencies I p) (ownPeerDependencies I p') in
          depsOfL (fun theta =>
              (ReducedN.Intermediate k v (peerKeyAt I' p theta),
               embedVS (peerCandsAt I' p theta)))
            (activePeers I' p p') =
          depsOfL (fun theta =>
              (ReducedN.Intermediate k v (peerKeyAt I p theta),
               embedVS (peerCandsAt I p theta)))
            (activePeers I p p').
      Proof.
        intros I k v p p' I'.
        pose proof (ownDependencies_id I p) as Hd.
        assert (Hpr : peerDependenciesAt I' p' = peerDependenciesAt I p')
          by (unfold peerDependenciesAt; cbn [inst_peers subInst];
              apply ownPeerDependencies_id).
        unfold activePeers, peerActive; rewrite Hpr.
        unfold I'; rewrite (dirs_agree I _ _ _ p Hd).
        unfold depsOfL; f_equal; apply map_ext_in; intros theta Hr.
        apply List.filter_In in Hr; destruct Hr as [Hr _].
        unfold peerCandsAt, peerKeyAt.
        rewrite (slotKey_agree I _ _ _ p (p_name theta) Hd).
        destruct (slotKey_dir I p (p_name theta)) as [m Ek]; rewrite Ek.
        rewrite realVersions_subInst;
          [reflexivity | exact (slotKey_peerNames I p p' theta m Hr Ek)].
      Qed.

      Theorem dependees_lookupGranular : forall I a m v,
          dependees I (ReducedN.Granular (a, m) v, ReducedV.Orig v) =
          dependees (pkgSubInst I (m, v))
            (ReducedN.Granular (a, m) v, ReducedV.Orig v).
      Proof.
        intros I a m v; symmetry; rewrite !dependees_gran.
        pose proof (ownDependencies_id I (m, v)) as Hd.
        pose proof (ownPeerDependencies_id I (m, v)) as Hp.
        assert (Hname : forall d, In d (dependenciesOf I (m, v)) ->
                   NSet.In (d_name d)
                     (NSet.union (dependeeNames I (m, v))
                        (peerNames I (m, v)))).
        { intros d Hdr; apply NSet.union_spec; left;
            apply dependeeNames_spec; exact Hdr. }
        unfold pkgSubInst; f_equal.
        - unfold entryEdges, slotSet.
          unfold depsOfL; f_equal.
          unfold base at 1 3; cbn [fst snd].
          rewrite (dirs_agree I _ _ _ (m, v) Hd).
          apply map_ext_in; intros a' _.
          rewrite (dp_agree I _ _ _ ((a, m), v) a' Hd
                     (chains_agree I _ _ _ ((a, m), v) a' Hp)).
          unfold base; cbn [fst snd].
          rewrite (slotKey_agree I _ _ _ (m, v) a' Hd).
          rewrite (slotCands_agree I _ _ _ (m, v) Hd Hname a').
          reflexivity.
        - unfold rootPeerEdges.
          change (rootPkg (subInst I _ _ _)) with (rootPkg I).
          destruct (PackageEqb.eqb _ (rootPkg I)); [| reflexivity].
          unfold base; cbn [fst snd]; apply peerDeps_agree.
      Qed.

      Definition peerSubInst (I : Inst) (p : RealPackage.t) '((_, m) : SourceName.t) (u : V.t)
        : Inst :=
        subInst I
          (NSet.union (dependeeNames I p)
             (NSet.union (peerNames I (m, u)) (dependeeNames I (m, u))))
          (twoDeps I p (m, u)) (twoPeers I p (m, u)).

      Lemma linkEdges_agree : forall I a m v a' m' u,
          linkEdges (peerSubInst I (m, v) (a', m') u) ((a, m), v) (a', m') u =
          linkEdges I ((a, m), v) (a', m') u.
      Proof.
        intros I a m v a' m' u; unfold peerSubInst.
        assert (Hpr : forall ns D,
                   peerDependenciesAt
                     (subInst I ns D (twoPeers I (m, v) (m', u))) (m', u) =
                   peerDependenciesAt I (m', u))
          by (intros ns D; unfold peerDependenciesAt; cbn [inst_peers subInst];
              apply twoPeers_right).
        unfold linkEdges; rewrite Hpr.
        unfold depsOfL; f_equal; apply map_ext_in; intros theta Hr.
        rewrite (linkCands_agree I _ _ _ ((a, m), v) ((a', m'), u) theta
                   (twoDeps_left I (m, v) (m', u))
                   (twoPeers_left I (m, v) (m', u))
                   (twoDeps_right I (m, v) (m', u))
                   (twoPeers_right I (m, v) (m', u))); [reflexivity | |].
        - intro m0; apply slotKey_in.
          + apply NSet.union_spec; right; apply NSet.union_spec; left.
            unfold peerNames; apply mem_namesOfL.
            exists theta; split; [exact Hr | reflexivity].
          + intros d Hd; apply NSet.union_spec; left; apply dependeeNames_spec; exact Hd.
        - intros d Hd; apply NSet.union_spec; right; apply NSet.union_spec; right.
          apply dependeeNames_spec; exact Hd.
      Qed.

      Theorem dependees_lookupIntermediate : forall I a m v a' m' u,
          dependees I (ReducedN.Intermediate (a, m) v (a', m'),
                       ReducedV.Orig u) =
          dependees (peerSubInst I (m, v) (a', m') u)
            (ReducedN.Intermediate (a, m) v (a', m'), ReducedV.Orig u).
      Proof.
        intros I a m v a' m' u; symmetry; cbn [dependees]; f_equal; f_equal;
          [exact (linkEdges_agree I a m v a' m' u) | f_equal].
        - unfold peerSubInst, ownSight; cbn [fst snd].
          pose proof (twoDeps_left I (m, v) (m', u)) as Hd.
          pose proof (twoPeers_left I (m, v) (m', u)) as Hp.
          rewrite (dp_agree I _ _ _ ((a, m), v) a' Hd
                     (chains_agree I _ _ _ ((a, m), v) a' Hp)).
          unfold plainKey, base; cbn [fst snd].
          rewrite (slotKey_agree I _ _ _ (m, v) a' Hd).
          reflexivity.
        - unfold peerSubInst, descEdges, base; cbn [fst snd].
          rewrite (slotOf_agree I _ _ _ (m, v) a'
                     (twoDeps_left I (m, v) (m', u))).
          reflexivity.
      Qed.

      Definition holderSubInst (I : Inst) (p p_c : RealPackage.t) : Inst :=
        subInst I (dependeeNames I p_c) (twoDeps I p p_c) (twoPeers I p p_c).

      Theorem dependees_lookupLink : forall I a m v a' m' u n w,
          dependees I (ReducedN.Link (a, m) v (a', m') u n, w) =
          dependees (holderSubInst I (m, v) (m', u))
            (ReducedN.Link (a, m) v (a', m') u n, w).
      Proof.
        intros I a m v a' m' u n w; symmetry; unfold holderSubInst.
        pose proof (twoDeps_left I (m, v) (m', u)) as Hd.
        pose proof (twoPeers_left I (m, v) (m', u)) as Hp.
        pose proof (twoDeps_right I (m, v) (m', u)) as Hdc.
        pose proof (twoPeers_right I (m, v) (m', u)) as Hpc.
        cbn [dependees]; unfold sightSet, holderEdges, dpEdges, plainKey.
        rewrite (chains_agree I _ _ _ ((a, m), v) n Hp),
          (holds_agree I _ _ _ ((a, m), v) n Hd),
          (dp_agree I _ _ _ ((a', m'), u) n Hdc
             (chains_agree I _ _ _ ((a', m'), u) n Hpc)).
        unfold base; cbn [fst snd].
        rewrite (slotKey_agree I _ _ _ (m, v) n Hd),
          (slotKey_agree I _ _ _ (m', u) n Hdc),
          (slotCands_agree I _ _ _ (m', u) Hdc
             (fun d Hdr => dependeeNames_spec I (m', u) d Hdr) n).
        reflexivity.
      Qed.

      Theorem dependees_lookupSight : forall I a m v n u,
          dependees I (ReducedN.Sight (a, m) v n, u) =
            Reduced.DependeeSet.empty.
      Proof. intros I a m v n u; reflexivity. Qed.

      Theorem dependees_lookupDesc : forall I a m s v,
          dependees I (ReducedN.Desc a m s, v) = Reduced.DependeeSet.empty.
      Proof. intros I a m s v; reflexivity. Qed.

    End Locality.

    Lemma npmResolution_coreResolution : forall I S pi sg,
        npmResolution (coreResolution I S pi sg) = S.
    Proof.
      intros I S pi sg; apply PackageSet.ext; intros [k v].
      rewrite mem_npmResolution, mem_coreResolution.
      unfold embedPkg; cbn [fst snd]; split.
      - intros [[k' [v' [Hp He]]] |
                [[k' [v' [a [m [u [_ [_ [_ [_ He]]]]]]]]] |
                 [[k' [v' [n [_ [_ He]]]]] |
                  [[k' [v' [a [m [u [n [_ [_ [_ [_ [_ He]]]]]]]]]]] |
                   [[k' [v' [a [m [_ [_ [_ [_ He]]]]]]]] |
                    [q [a [m [u [d [_ [_ [_ [_ [_ [_ [s [_ He]]]]]]]]]]]]]]]]]];
          try discriminate He.
        injection He as E1 E2 E3; subst; exact Hp.
      - intro Hp; left; exists k, v; split; [exact Hp | reflexivity].
    Qed.

    Lemma parents_coreResolution : forall I S pi sg,
        IsResolution I S pi sg ->
        parents (coreResolution I S pi sg) = pi.
    Proof.
      intros I S pi sg Hres.
      apply Concurrent.ParentRel.ext; intros [[k' u] [k v]].
      rewrite mem_parents, !mem_coreResolution; cbn [fst snd]; split.
      - intros [[[k'' [v' [_ He]]] |
                 [[k'' [v' [a' [m' [u' [_ [_ [_ [Hi He]]]]]]]]] |
                  [[k'' [v' [n [_ [_ He]]]]] |
                   [[k'' [v' [a' [m' [u' [n [_ [_ [_ [_ [_ He]]]]]]]]]]] |
                    [[k'' [v' [a' [m' [_ [_ [_ [_ He]]]]]]]] |
                     [q [a' [m' [u' [d [_ [_ [_ [_ [_ [_ [s [_ He]]]]]]]]]]]]]]]]]] _];
          try discriminate He.
        cbn [fst snd] in He.
        injection He as E1 E2 E3 E4; subst; exact (proj2 Hi).
      - intro Hcq; destruct k' as [a0 m0].
        destruct (res_parent_closure _ _ _ _ Hres _ _ _ _ Hcq)
          as [Hc [Hq Hk]].
        split.
        + right; left; exists k, v, a0, m0, u.
          split; [exact Hq |]; split; [exact Hk |].
          split; [apply mem_realVersions;
                  exact (proj2 (res_available _ _ _ _ Hres _ Hc)) |].
          split; [exact (conj Hc Hcq) | reflexivity].
        + left; exists k, v; split; [exact Hq | reflexivity].
    Qed.

    Lemma sight_coreResolution_iff : forall I S pi sg,
        IsResolution I S pi sg ->
        forall c n w,
          sight (coreResolution I S pi sg) c n = Some w <->
          sg c n = Some w /\ chains I c n = true /\ ReadBelow I S pi c n.
    Proof.
      intros I S pi sg Hres [k v] n w; split.
      - intro Hsg; apply sight_some, mem_coreResolution in Hsg.
        destruct Hsg as
            [[k' [v' [_ He]]] |
             [[k' [v' [a [m [u [_ [_ [_ [_ He]]]]]]]]] |
              [[k' [v' [n' [_ [_ He]]]]] |
               [[k' [v' [a' [m [u [n' [_ [_ [_ [_ [_ He]]]]]]]]]]] |
                [[k' [v' [a [m [_ [_ [_ [_ He]]]]]]]] |
                 [q [a [m [u [d [_ [_ [_ [_ [_ [_ [s [_ He]]]]]]]]]]]]]]]]]];
          try discriminate He.
        cbn [fst snd] in He; injection He as <- <- <- Ev.
        unfold sightVal in Ev.
        destruct (andb (chains I (k, v) n) (readb I S pi (k, v) n)) eqn:Eb;
          [| discriminate Ev].
        apply Bool.andb_true_iff in Eb; destruct Eb as [Hch Hrd].
        destruct (sg (k, v) n) as [w' |] eqn:Es; [| discriminate Ev].
        injection Ev as ->.
        split; [reflexivity | split; [exact Hch |]].
        exact (proj1 (readb_iff _ _ _ _ _ _ Hres) Hrd).
      - intros [Hsg [Hch Hrd]].
        apply sight_in;
          [exact (Reduced.res_version_unique _ _
            (npm_completeness _ _ _ _ Hres))
          |].
        apply mem_coreResolution; right; right; left.
        exists k, v, n; split.
        + destruct Hrd as [a'' [m'' [u [[_ Hpi] _]]]].
          exact (proj1 (proj2 (res_parent_closure _ _ _ _ Hres _ _ _ _ Hpi))).
        + split; [exact (chains_peerNames _ _ _ Hch) |].
          unfold sightVal; rewrite Hch,
            (proj2 (readb_iff _ _ _ _ _ _ Hres) Hrd), Hsg.
          reflexivity.
    Qed.

    Theorem npm_retraction : forall I S pi sg,
        IsResolution I S pi sg -> SightRead I S pi sg ->
        npmResolution (coreResolution I S pi sg) = S /\
        parents (coreResolution I S pi sg) = pi /\
        forall c n, sight (coreResolution I S pi sg) c n = sg c n.
    Proof.
      intros I S pi sg Hres Hread.
      split; [apply npmResolution_coreResolution |].
      split; [exact (parents_coreResolution _ _ _ _ Hres) |].
      intros c n.
      destruct (sight (coreResolution I S pi sg) c n) as [w |] eqn:E.
      - symmetry.
        exact (proj1 (proj1 (sight_coreResolution_iff _ _ _ _ Hres c n w) E)).
      - destruct (sg c n) as [w |] eqn:Es; [exfalso | reflexivity].
        destruct (Hread _ _ _ Es) as [Hch Hrd].
        assert (Hs := proj2 (sight_coreResolution_iff _ _ _ _ Hres c n w)
                        (conj Es (conj Hch Hrd))).
        rewrite E in Hs; discriminate Hs.
    Qed.

  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution :=
      (PackageSet.t * Concurrent.ParentRel.t *
       (Package.t -> N.t -> option V.t))%type.
    Definition IsResolution (I : Inst) (x : Resolution) :=
      IsResolution I (fst (fst x)) (snd (fst x)) (snd x).
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) (S : Reduced.PackageSet.t) : Resolution :=
      (Reduction.npmResolution S, Reduction.parents S, Reduction.sight S).
    Definition encode (I : Inst) (x : Resolution) :=
      Reduction.coreResolution I (fst (fst x)) (snd (fst x)) (snd x).
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.npm_soundness I S.
    Definition completeness I x (_ : CompletenessHyp I) :=
      Reduction.npm_completeness I (fst (fst x)) (snd (fst x)) (snd x).
  End AsReduction.
End Npm.
