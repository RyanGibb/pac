From Stdlib Require Import MSets List Bool.
From PackageCalculus Require Import Prelude Core VersionFormula
  Semver Concurrent
  NpmCommon.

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

  Module Name.
    Inductive name : Type :=
    | Granular (k : SourceName.t) (w : V.t)
    | Intermediate (k : SourceName.t) (v : V.t) (m : SourceName.t)
    | Sight (k : SourceName.t) (v : V.t) (n : N.t)
    | Link (k : SourceName.t) (v : V.t) (m : SourceName.t) (u : V.t) (n : N.t)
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
  End Name.

  Module Version.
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
  End Version.

  Module NameOT := UOTFromCompare Name.
  Module VersionOT := UOTFromCompare Version.
  Module Reduced := Core NameOT VersionOT.
  Module SOvcv := SetOps V VersionOT VSet Reduced.VSet.
  Module SOptp := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
  Module SOtpp := SetOps Reduced.Package Package Reduced.PackageSet PackageSet.

  Include NpmCommon N V VSet.
  Module SourceNameSet := FSetUOT SourceName.
  Module NSet := FSetUOT N.
  Module NameSet := FSetUOT NameOT.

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
  Module SOpn := SetOps Package NameOT PackageSet NameSet.
  Module SOnm := SetOps SourceName NameOT SourceNameSet NameSet.
  Module SOam := SetOps N NameOT NSet NameSet.
  Module SOvm := SetOps V NameOT VSet NameSet.
  Module SOmt := SetOps NameOT Reduced.Package NameSet Reduced.PackageSet.
  Module SOwt :=
    SetOps VersionOT Reduced.Package Reduced.VSet Reduced.PackageSet.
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
    intros l a d; induction l as [| e l IH]; simpl; [discriminate |].
    destruct (NEqb.eqb (d_dir e) a) eqn:He.
    - intro H; injection H as <-.
      split; [left; reflexivity | apply NEqb.eqb_true_iff; exact He].
    - intro H; destruct (IH H) as [H1 H2]; split; [right; exact H1 | exact H2].
  Qed.

  Lemma findDepL_none : forall l a,
      findDepL l a = None -> forall d, In d l -> d_dir d <> a.
  Proof.
    intros l a; induction l as [| e l IH]; simpl; [intros _ d [] |].
    destruct (NEqb.eqb (d_dir e) a) eqn:He; [discriminate |].
    intros H d [-> | Hd].
    - intro Hc; rewrite Hc, NEqb.eqb_refl in He; discriminate.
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

  Definition activePeers (I : Inst) (p : RealPackage.t) (q : RealPackage.t)
    : list PeerDependency :=
    List.filter (peerActive I p) (peerDependenciesAt I q).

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

  Lemma peerDirs_peer : forall I q theta,
      In (q, theta) (inst_peers I) -> NSet.In (p_name theta) (peerDirs I).
  Proof.
    intros I q theta Hr; unfold peerDirs; apply mem_namesOfL.
    exists (q, theta); split; [exact Hr | reflexivity].
  Qed.

  Definition rootPeerDirs (I : Inst) : NSet.t :=
    namesOfL (fun q => p_name (snd q))
      (List.filter (fun q => p_root (snd q)) (inst_peers I)).

  Lemma mem_rootPeerDirs : forall I a,
      NSet.In a (rootPeerDirs I) <->
      exists q theta, In (q, theta) (inst_peers I) /\ p_root theta = true /\
        p_name theta = a.
  Proof.
    intros I a; unfold rootPeerDirs; rewrite mem_namesOfL; split.
    - intros [[q theta] [Hin E]]; apply List.filter_In in Hin.
      exists q, theta; split; [exact (proj1 Hin) | split; [exact (proj2 Hin) | exact E]].
    - intros [q [theta [Hin [Hr E]]]]; exists (q, theta); split; [| exact E].
      apply List.filter_In; split; assumption.
  Qed.

  Lemma rootPeerDirs_peerDirs : forall I a,
      NSet.In a (rootPeerDirs I) -> NSet.In a (peerDirs I).
  Proof.
    intros I a H; apply mem_rootPeerDirs in H; destruct H as [q [theta [Hin [_ <-]]]].
    exact (peerDirs_peer I q theta Hin).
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
    ; res_root_peer_match :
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
      (Name.Granular (fst q) (snd q), Version.Orig (snd q)).

    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
        SOvcv.map Version.Orig vs.

    Definition embedSet (S : PackageSet.t) : Reduced.PackageSet.t :=
        SOptp.map embedPkg S.

    Lemma mem_embedVS : forall vs v,
        Reduced.VSet.In v (embedVS vs) <-> exists w, VSet.In w vs /\ v =
          Version.Orig w.
    Proof. intros vs v; unfold embedVS; apply SOvcv.mem_map. Qed.

    Lemma orig_embedVS : forall vs w,
        Reduced.VSet.In (Version.Orig w) (embedVS vs) <-> VSet.In w vs.
    Proof.
      intros vs w; rewrite mem_embedVS; split.
      - intros [w' [Hw E]]; injection E as ->; exact Hw.
      - intro Hw; exists w; split; [exact Hw | reflexivity].
    Qed.

    Lemma embedSet_gran : forall S p,
        Reduced.PackageSet.In p (embedSet S) <->
        exists (k : SourceName.t) (v : V.t), PackageSet.In (k, v) S /\
          p = (Name.Granular k v, Version.Orig v).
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
      let pc := peerCands I q c theta in
      let optional := peerOpt I c theta in
      if chains I q (p_name theta)
      then if optional
           then Reduced.VSet.add Version.Bot (embedVS pc)
           else embedVS pc
      else if holds I q (p_name theta)
      then if andb (canBeAbsent I q (p_name theta)) optional
           then Reduced.VSet.add Version.Bot (embedVS pc)
           else embedVS pc
      else if selfb q (p_name theta)
      then if VSet.mem (snd q) pc
           then Reduced.VSet.singleton (Version.Orig (snd q))
           else Reduced.VSet.empty
      else if optional then Reduced.VSet.singleton Version.Bot else
        Reduced.VSet.empty.

    Lemma mem_linkCands : forall I k v' c theta v,
        Reduced.VSet.In v (linkCands I (k, v') c theta) <->
        (chains I (k, v') (p_name theta) = true /\
           ((v = Version.Bot /\ peerOpt I c theta = true) \/
            exists w, VSet.In w (peerCands I (k, v') c theta) /\ v =
              Version.Orig w)) \/
        (chains I (k, v') (p_name theta) = false /\
           holds I (k, v') (p_name theta) = true /\
           ((v = Version.Bot /\ peerOpt I c theta = true /\
             canBeAbsent I (k, v') (p_name theta) = true) \/
            exists w, VSet.In w (peerCands I (k, v') c theta) /\ v =
              Version.Orig w)) \/
        (chains I (k, v') (p_name theta) = false /\
           holds I (k, v') (p_name theta) = false /\
           selfb (k, v') (p_name theta) = true /\
           VSet.In v' (peerCands I (k, v') c theta) /\ v =
             Version.Orig v') \/
        (chains I (k, v') (p_name theta) = false /\
           holds I (k, v') (p_name theta) = false /\
           selfb (k, v') (p_name theta) = false /\
           peerOpt I c theta = true /\ v = Version.Bot).
    Proof.
      intros I k v' c theta v.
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
        Reduced.VSet.In (Version.Orig w) (linkCands I q c theta) ->
        VSet.In w (peerCands I q c theta).
    Proof.
      intros I [k v] c theta w H; apply mem_linkCands in H.
      destruct H as [[_ [[E _] | [w' [Hw E]]]] |
                     [[_ [_ [[E _] | [w' [Hw E]]]]] |
                      [[_ [_ [_ [Hw E]]]] | [_ [_ [_ [_ E]]]]]]];
        try discriminate E; injection E as ->; exact Hw.
    Qed.

    Lemma linkCands_bot : forall I q c theta,
        Reduced.VSet.In Version.Bot (linkCands I q c theta) ->
          peerOpt I c theta = true.
    Proof.
      intros I [k v] c theta H; apply mem_linkCands in H.
      destruct H as [[_ [[_ Ho] | [w' [_ E]]]] |
                     [[_ [_ [[_ [Ho _]] | [w' [_ E]]]]] |
                      [[_ [_ [_ [_ E]]]] | [_ [_ [_ [Ho _]]]]]]];
        try discriminate E; exact Ho.
    Qed.

    Lemma linkCands_free : forall I q c theta,
        ~ Reduced.VSet.In Version.Free (linkCands I q c theta).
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

    Definition versions (I : Inst) (n : Name.t) : Reduced.VSet.t :=
      match n with
      | Name.Granular _ w => Reduced.VSet.singleton (Version.Orig w)
      | Name.Intermediate k v ((a, _) as k') =>
          if canBeAbsent I (k, v) a
          then Reduced.VSet.add Version.Bot (embedVS (childCands I (k, v) k'))
          else embedVS (childCands I (k, v) k')
      | Name.Sight (_, m) v a =>
          Reduced.VSet.add Version.Bot
            (Reduced.VSet.add Version.Free (embedVS (sightCands I (m, v) a)))
      | Name.Link k v m u a => linkVers I (k, v) (m, u) a
      | Name.Desc _ t _ => embedVS (realVersions (inst_real I) t)
      end.

    Lemma versions_int : forall I k v a m w,
        Reduced.VSet.In w (versions I (Name.Intermediate k v (a, m))) <->
        (w = Version.Bot /\ canBeAbsent I (k, v) a = true) \/
        exists u, VSet.In u (childCands I (k, v) (a, m)) /\ w = Version.Orig u.
    Proof.
      intros I k v a m w; cbn [versions].
      destruct (canBeAbsent I (k, v) a);
        rewrite ?Reduced.VSet.add_spec, mem_embedVS.
      - split; [intros [E | H]; [left; split; [exact E | reflexivity] | right; exact H] |].
        intros [[E _] | H]; [left; exact E | right; exact H].
      - split; [intro H; right; exact H |].
        intros [[_ E] | H]; [discriminate E | exact H].
    Qed.

    Lemma orig_versions_int : forall I k v a m u,
        Reduced.VSet.In (Version.Orig u)
          (versions I (Name.Intermediate k v (a, m))) <->
        VSet.In u (childCands I (k, v) (a, m)).
    Proof.
      intros I k v a m u; rewrite versions_int; split.
      - intros [[E _] | [u' [Hu E]]]; [discriminate E | injection E as ->; exact Hu].
      - intro Hu; right; exists u; split; [exact Hu | reflexivity].
    Qed.

    Lemma versions_gran_real : forall I (k : SourceName.t) (w : V.t),
        Reduced.VSet.In (Version.Orig w) (versions I (Name.Granular k w)).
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
      then Reduced.VSet.add Version.Bot (embedVS (slotCands I (base q) a))
      else embedVS (slotCands I (base q) a).

    Definition entryEdges (I : Inst) (q : Package.t)
      : Reduced.DependeeSet.t :=
      depsOfL (fun a =>
          (Name.Intermediate (fst q) (snd q) (slotKey I (base q) a),
           slotSet I q a))
        (NSet.elements (dirs I (base q))).

    Definition rootPeerEdges (I : Inst) (q : Package.t)
      : Reduced.DependeeSet.t :=
      if PackageEqb.eqb q (rootPkg I)
      then depsOfL (fun theta =>
               (Name.Intermediate (fst q) (snd q) (peerKeyAt I (base q) theta),
                embedVS (peerCandsAt I (base q) theta)))
             (activePeers I (base q) (base q))
      else Reduced.DependeeSet.empty.

    Definition linkEdges (I : Inst) (q : Package.t) '((_, m) as k : SourceName.t) (u : V.t)
      : Reduced.DependeeSet.t :=
      depsOfL (fun theta =>
          (Name.Link (fst q) (snd q) k u (p_name theta), linkCands I q (k, u) theta))
        (peerDependenciesAt I (m, u)).

    Definition plainKey (I : Inst) (p : RealPackage.t) (a : N.t) : bool :=
      SourceNameEqb.eqb (slotKey I p a) (a, a).

    Definition sightSet (I : Inst) (q c : Package.t) (n : N.t) (v : Version.t)
      : Reduced.VSet.t :=
      match v with
      | Version.Orig w =>
          if plainKey I (base q) n
          then Reduced.VSet.add (Version.Orig w)
            (Reduced.VSet.singleton Version.Free)
          else Reduced.VSet.singleton Version.Free
      | Version.Bot =>
          if dp I c n
          then Reduced.VSet.add Version.Free
                 (if plainKey I (base c) n
                  then embedVS (slotCands I (base c) n) else Reduced.VSet.empty)
          else Reduced.VSet.add Version.Bot
            (Reduced.VSet.singleton Version.Free)
      | Version.Free => Reduced.VSet.singleton Version.Free
      end.

    Definition dpEdges (I : Inst) (c : Package.t) (n : N.t) (v : Version.t)
      : Reduced.DependeeSet.t :=
      if dp I c n
      then match v with
           | Version.Orig _ =>
               Reduced.DependeeSet.singleton
                 (Name.Intermediate (fst c) (snd c) (slotKey I (base c) n),
                  Reduced.VSet.singleton Version.Bot)
           | Version.Bot =>
               Reduced.DependeeSet.singleton
                 (Name.Intermediate (fst c) (snd c) (slotKey I (base c) n),
                  embedVS (slotCands I (base c) n))
           | Version.Free => Reduced.DependeeSet.empty
           end
      else Reduced.DependeeSet.empty.

    Definition ownSight (I : Inst) (q : Package.t)
        '((a, _) as k : SourceName.t) (u : V.t)
      : Reduced.DependeeSet.t :=
      if andb (dp I q a) (SourceNameEqb.eqb k (slotKey I (base q) a))
      then Reduced.DependeeSet.singleton
             (Name.Sight (fst q) (snd q) a,
              if plainKey I (base q) a
              then Reduced.VSet.add (Version.Orig u)
                (Reduced.VSet.singleton Version.Free)
              else Reduced.VSet.singleton Version.Free)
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
                     (Name.Desc a m s, Reduced.VSet.singleton (Version.Orig u))
              else Reduced.DependeeSet.empty
          | None => Reduced.DependeeSet.empty
          end
      | None => Reduced.DependeeSet.empty
      end.

    Definition holderEdges (I : Inst) (q : Package.t) (n : N.t) (v : Version.t)
      : Reduced.DependeeSet.t :=
      if chains I q n
      then Reduced.DependeeSet.singleton
             (Name.Sight (fst q) (snd q) n, Reduced.VSet.singleton v)
      else if holds I q n
      then match v with
           | Version.Free => Reduced.DependeeSet.empty
           | _ =>
               Reduced.DependeeSet.singleton
                 (Name.Intermediate (fst q) (snd q) (slotKey I (base q) n),
                  Reduced.VSet.singleton v)
           end
      else Reduced.DependeeSet.empty.

    Definition holderName (I : Inst) (q : Package.t) (n : N.t) :
        option Name.t :=
      if chains I q n then Some (Name.Sight (fst q) (snd q) n)
      else if holds I q n
      then Some (Name.Intermediate (fst q) (snd q) (slotKey I (base q) n))
      else None.

    Definition dependees (I : Inst) (p : Reduced.Package.t)
      : Reduced.DependeeSet.t :=
      match p with
      | (Name.Granular k _, Version.Orig v) =>
          Reduced.DependeeSet.union (entryEdges I (k, v))
            (rootPeerEdges I (k, v))
      | (Name.Intermediate k v m, Version.Orig u) =>
          Reduced.DependeeSet.add
            (Name.Granular m u, Reduced.VSet.singleton (Version.Orig u))
            (Reduced.DependeeSet.union (linkEdges I (k, v) m u)
               (Reduced.DependeeSet.union (ownSight I (k, v) m u)
                  (descEdges I (k, v) m u)))
      | (Name.Link k v m u n, w) =>
          Reduced.DependeeSet.add
            (Name.Sight m u n, sightSet I (k, v) (m, u) n w)
            (Reduced.DependeeSet.union (holderEdges I (k, v) n w)
               (dpEdges I (m, u) n w))
      | _ => Reduced.DependeeSet.empty
      end.

    Lemma mem_entryEdges : forall I k v h,
        Reduced.DependeeSet.In h (entryEdges I (k, v)) <->
        exists a, NSet.In a (dirs I (base (k, v))) /\
          h = (Name.Intermediate k v (slotKey I (base (k, v)) a),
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
          h = (Name.Intermediate k v (peerKeyAt I (base (k, v)) theta),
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
          h = (Name.Link k v (a, m) u (p_name theta),
               linkCands I (k, v) ((a, m), u) theta).
    Proof.
      intros I k v a m u h; unfold linkEdges, peerDependenciesAt.
      rewrite mem_depsOfL; split; intros [theta [Hr He]]; exists theta;
        (split; [apply in_ownedBy; exact Hr | symmetry; exact He]).
    Qed.

    Lemma sightSet_free : forall I q c n v,
        Reduced.VSet.In Version.Free (sightSet I q c n v).
    Proof.
      intros I q c n [w | |]; unfold sightSet;
        [destruct (plainKey I (base q) n) | destruct (dp I c n) |];
        rewrite ?Reduced.VSet.add_spec, ?Reduced.VSet.singleton_spec;
        solve [left; reflexivity | right; reflexivity | reflexivity].
    Qed.

    Lemma sightSet_orig : forall I q c n w v,
        Reduced.VSet.In v (sightSet I q c n (Version.Orig w)) <->
        v = Version.Free \/
          (v = Version.Orig w /\ slotKey I (base q) n = (n, n)).
    Proof.
      intros I q c n w v; unfold sightSet, plainKey.
      destruct (SourceNameEqb.eqb (slotKey I (base q) n) (n, n)) eqn:Hp.
      - apply SourceNameEqb.eqb_true_iff in Hp.
        rewrite Reduced.VSet.add_spec, Reduced.VSet.singleton_spec; split.
        + intros [E | E]; [right; split; [exact E | exact Hp] | left; exact E].
        + intros [E | [E _]]; [right; exact E | left; exact E].
      - rewrite Reduced.VSet.singleton_spec; split; [intro E; left; exact E |].
        intros [E | [_ Hk]]; [exact E |].
        rewrite Hk, SourceNameEqb.eqb_refl in Hp; discriminate Hp.
    Qed.

    Lemma sightSet_bot : forall I q c n v,
        Reduced.VSet.In v (sightSet I q c n Version.Bot) <->
        v = Version.Free \/ (dp I c n = false /\ v = Version.Bot) \/
        (dp I c n = true /\ exists u, v = Version.Orig u /\
           VSet.In u (slotCands I (base c) n) /\ slotKey I (base c) n = (n, n)).
    Proof.
      intros I q c n v; unfold sightSet, plainKey.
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

    Lemma mem_dpEdges : forall I k u n v h,
        Reduced.DependeeSet.In h (dpEdges I (k, u) n v) <->
        dp I (k, u) n = true /\
        ((exists w, v = Version.Orig w /\
            h = (Name.Intermediate k u (slotKey I (base (k, u)) n),
                 Reduced.VSet.singleton Version.Bot)) \/
         (v = Version.Bot /\
            h = (Name.Intermediate k u (slotKey I (base (k, u)) n),
                 embedVS (slotCands I (base (k, u)) n)))).
    Proof.
      intros I k u n v h; set (c := (k, u)); unfold dpEdges.
      destruct (dp I c n) eqn:Hd.
      - destruct v as [w | |]; rewrite ?SOhh.singleton_in; split.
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
        h = (Name.Sight k v a,
             if plainKey I (base (k, v)) a
             then Reduced.VSet.add (Version.Orig u)
               (Reduced.VSet.singleton Version.Free)
             else Reduced.VSet.singleton Version.Free).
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
          h = (Name.Desc a m s, Reduced.VSet.singleton (Version.Orig u)).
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

    Lemma mem_holderEdges : forall I k v' n v h,
        Reduced.DependeeSet.In h (holderEdges I (k, v') n v) <->
        (chains I (k, v') n = true /\
           h = (Name.Sight k v' n, Reduced.VSet.singleton v)) \/
        (chains I (k, v') n = false /\ holds I (k, v') n = true /\
           v <> Version.Free /\
           h = (Name.Intermediate k v' (slotKey I (base (k, v')) n),
                Reduced.VSet.singleton v)).
    Proof.
      intros I k v' n v h; set (q := (k, v')); unfold holderEdges.
      destruct (chains I q n) eqn:Hc.
      - rewrite SOhh.singleton_in; split.
        + intro E; left; split; [reflexivity | exact E].
        + intros [[_ E] | [E _]]; [exact E | discriminate E].
      - destruct (holds I q n) eqn:Hh.
        + destruct v as [w | |]; rewrite ?SOhh.singleton_in; split.
          * intro E; right; repeat split; [discriminate | exact E].
          * intros [[E _] | [_ [_ [_ E]]]]; [discriminate E | exact E].
          * intro E; right; repeat split; [discriminate | exact E].
          * intros [[E _] | [_ [_ [_ E]]]]; [discriminate E | exact E].
          * intro H; destruct (SOhh.empty_in _ H).
          * intros [[E _] | [_ [_ [E _]]]]; [discriminate E | contradiction E; reflexivity].
        + split; [intro H; destruct (SOhh.empty_in _ H) |].
          intros [[E _] | [_ [E _]]]; discriminate E.
    Qed.

    Lemma dependees_link : forall I k v m u n w h,
        Reduced.DependeeSet.In h (dependees I (Name.Link k v m u n, w)) <->
        h = (Name.Sight m u n, sightSet I (k, v) (m, u) n w) \/
        Reduced.DependeeSet.In h (holderEdges I (k, v) n w) \/
        Reduced.DependeeSet.In h (dpEdges I (m, u) n w).
    Proof.
      intros I k v m u n w h; cbn [dependees].
      rewrite SOhh.add_in, Reduced.DependeeSet.union_spec; reflexivity.
    Qed.

    Lemma dependees_int : forall I k v m u h,
        Reduced.DependeeSet.In h
          (dependees I (Name.Intermediate k v m, Version.Orig u)) <->
        h = (Name.Granular m u, Reduced.VSet.singleton (Version.Orig u)) \/
        Reduced.DependeeSet.In h (linkEdges I (k, v) m u) \/
        Reduced.DependeeSet.In h (ownSight I (k, v) m u) \/
        Reduced.DependeeSet.In h (descEdges I (k, v) m u).
    Proof.
      intros I k v m u h; cbn [dependees].
      rewrite SOhh.add_in, !Reduced.DependeeSet.union_spec; reflexivity.
    Qed.

    Definition descOf (d : Dependency) : list Name.t :=
      match d_desc d with
      | Some s => Name.Desc (d_dir d) (d_name d) s :: nil
      | None => nil
      end.

    Definition descNames (I : Inst) : NameSet.t :=
      SOpn.ofList
        (List.flat_map (fun e => descOf (ovrDep I (snd e))) (inst_deps I)).

    Lemma mem_descNames : forall I n,
        NameSet.In n (descNames I) <->
        exists p d, In (p, d) (inst_deps I) /\ In n (descOf (ovrDep I d)).
    Proof.
      intros I n; unfold descNames; rewrite SOpn.mem_ofList, in_flat_map.
      split.
      - intros [[p d] [Hin E]]; exists p, d; split; assumption.
      - intros [p [d [Hin E]]]; exists (p, d); split; assumption.
    Qed.

    Lemma in_descOf : forall d a m s,
        In (Name.Desc a m s) (descOf d) <->
        d_desc d = Some s /\ d_dir d = a /\ d_name d = m.
    Proof.
      intros d a m s; unfold descOf.
      destruct (d_desc d) as [s' |]; cbn [In]; split.
      - intros [E | []]; injection E as -> -> ->; repeat split.
      - intros [E [-> ->]]; injection E as ->; left; reflexivity.
      - intros [].
      - intros [E _]; discriminate E.
    Qed.

    Lemma descOf_desc : forall d n, In n (descOf d) -> exists a m s, n = Name.Desc a m s.
    Proof.
      intros d n; unfold descOf; destruct (d_desc d) as [s |]; cbn [In];
        [intros [<- | []]; exists (d_dir d), (d_name d), s; reflexivity | intros []].
    Qed.

    Definition pkgNames (I : Inst) : NameSet.t :=
      NameSet.union
        (SOpn.map (fun q => Name.Granular (fst q) (snd q)) (realPkgs I))
        (NameSet.union
           (SOpn.unionMap (fun q =>
                SOnm.map (fun m => Name.Intermediate (fst q) (snd q) m)
                  (childKeys I q))
              (realPkgs I))
           (NameSet.union
              (SOpn.unionMap (fun q =>
                   SOam.map (fun a => Name.Sight (fst q) (snd q) a)
                     (peerNames I (base q)))
                 (realPkgs I))
              (SOpn.unionMap (fun q =>
                   SOnm.unionMap (fun '((_, m) as k) =>
                       SOvm.unionMap (fun u =>
                           SOam.map (fun a => Name.Link (fst q) (snd q) k u a)
                             (peerNames I (m, u)))
                         (realVersions (inst_real I) m))
                     (childKeys I q))
                 (realPkgs I)))).

    Definition reducedNames (I : Inst) : NameSet.t :=
      NameSet.union (descNames I) (pkgNames I).

    Definition ReducedName (I : Inst) (n : Name.t) : Prop :=
      match n with
      | Name.Granular k w => PackageSet.In (k, w) (realPkgs I)
      | Name.Intermediate k v m =>
          PackageSet.In (k, v) (realPkgs I) /\
            SourceNameSet.In m (childKeys I (k, v))
      | Name.Sight ((_, m) as k) v a =>
          PackageSet.In (k, v) (realPkgs I) /\ NSet.In a (peerNames I (m, v))
      | Name.Link k v ((_, m) as k') u a =>
          PackageSet.In (k, v) (realPkgs I) /\
            SourceNameSet.In k' (childKeys I (k, v)) /\
          VSet.In u (realVersions (inst_real I) m) /\
          NSet.In a (peerNames I (m, u))
      | Name.Desc a t s =>
          exists p d, In (p, d) (inst_deps I) /\
            In (Name.Desc a t s) (descOf (ovrDep I d))
      end.

    Lemma mem_pkgNames : forall I n,
        NameSet.In n (pkgNames I) <->
        ReducedName I n /\ (forall a t s, n <> Name.Desc a t s).
    Proof.
      intros I n; unfold pkgNames.
      rewrite !NameSet.union_spec, SOpn.mem_map, !SOpn.mem_unionMap.
      assert (Hl : forall q,
                 NameSet.In n
                   (SOnm.unionMap (fun '((_, m) as k) =>
                        SOvm.unionMap (fun u =>
                            SOam.map (fun a => Name.Link (fst q) (snd q) k u a)
                              (peerNames I (m, u)))
                          (realVersions (inst_real I) m))
                      (childKeys I q)) <->
                 exists a0 m0 u a, SourceNameSet.In (a0, m0) (childKeys I q) /\
                   VSet.In u (realVersions (inst_real I) m0) /\
                   NSet.In a (peerNames I (m0, u)) /\
                   n = Name.Link (fst q) (snd q) (a0, m0) u a).
      { intro q; rewrite SOnm.mem_unionMap; split.
        - intros [[a0 m0] [Hk H]]; cbn beta iota in H.
          apply SOvm.mem_unionMap in H; destruct H as [u [Hu H]].
          apply SOam.mem_map in H; destruct H as [a [Ha E]].
          exists a0, m0, u, a; repeat split; assumption.
        - intros [a0 [m0 [u [a [Hk [Hu [Ha E]]]]]]].
          exists (a0, m0); split; [exact Hk |]; cbn beta iota.
          apply SOvm.mem_unionMap; exists u; split; [exact Hu |].
          apply SOam.mem_map; exists a; split; [exact Ha | exact E]. }
      setoid_rewrite Hl; clear Hl.
      setoid_rewrite SOnm.mem_map; setoid_rewrite SOam.mem_map.
      destruct n as [k w | k v m | [a0 m0] v a | k v [a0 m0] u a | a t s];
        cbn [ReducedName]; split.
      - intros [[[k' w'] [Hq E]] | [[q [_ [m [_ E]]]] |
                 [[q [_ [a [_ E]]]] | [q [_ [a0 [m0 [u [a [_ [_ [_ E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E as -> ->.
        split; [exact Hq | intros a t s E; discriminate E].
      - intros [H _]; left; exists (k, w); split; [exact H | reflexivity].
      - intros [[q [_ E]] | [[[k' v'] [Hq [m' [Hm E]]]] |
                 [[q [_ [a [_ E]]]] | [q [_ [a0 [m0 [u [a [_ [_ [_ E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E as -> -> ->.
        split; [split; assumption | intros a t s E; discriminate E].
      - intros [[Hq Hm] _]; right; left; exists (k, v); split; [exact Hq |].
        exists m; split; [exact Hm | reflexivity].
      - intros [[q [_ E]] | [[q [_ [m' [_ E]]]] |
                 [[[k' v'] [Hq [a' [Ha E]]]] |
                  [q [_ [a1 [m1 [u [a' [_ [_ [_ E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E; clear E; intros; subst.
        split; [split; assumption | intros a t s E; discriminate E].
      - intros [[Hq Ha] _]; right; right; left; exists ((a0, m0), v); split; [exact Hq |].
        exists a; split; [exact Ha | reflexivity].
      - intros [[q [_ E]] | [[q [_ [m' [_ E]]]] |
                 [[q [_ [a' [_ E]]]] |
                  [[k' v'] [Hq [a1 [m1 [u' [a' [Hm [Hu [Ha E]]]]]]]]]]]];
          try discriminate E.
        cbn [fst snd] in E; injection E; clear E; intros; subst.
        split; [repeat split; assumption | intros a t s E; discriminate E].
      - intros [[Hq [Hm [Hu Ha]]] _]; right; right; right; exists (k, v).
        split; [exact Hq |]; exists a0, m0, u, a.
        repeat split; assumption.
      - intros [[q [_ E]] | [[q [_ [m' [_ E]]]] |
                 [[q [_ [a' [_ E]]]] |
                  [q [_ [a1 [m1 [u' [a' [_ [_ [_ E]]]]]]]]]]]]; discriminate E.
      - intros [_ H]; destruct (H a t s eq_refl).
    Qed.

    Lemma mem_reducedNames : forall I n,
        NameSet.In n (reducedNames I) <-> ReducedName I n.
    Proof.
      intros I n; unfold reducedNames.
      rewrite NameSet.union_spec, mem_descNames, mem_pkgNames.
      destruct n as [k w | k v m | [a0 m0] v a | k v [a0 m0] u a | a t s];
        cbn [ReducedName];
        split;
        try (intros [[p [d [_ E]]] | [H _]];
             [destruct (descOf_desc _ _ E) as [? [? [? E']]]; discriminate E'
             | exact H]);
        try (intro H; right; split; [exact H | intros a' t' s' E; discriminate E]).
      - intros [H | [_ H]]; [exact H | destruct (H a t s eq_refl)].
      - intro H; left; exact H.
    Qed.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (embedSet (realPkgs I))
        (Reduced.PackageSet.union
           (SOpt.unionMap (fun p =>
                SOkt.unionMap (fun '((a, _) as k) =>
                    SOwt.map (fun v => (Name.Intermediate (fst p) (snd p) k, v))
                      (if canBeAbsent I p a
                       then Reduced.VSet.add Version.Bot
                         (embedVS (childCands I p k))
                       else embedVS (childCands I p k)))
                  (childKeys I p))
              (realPkgs I))
           (Reduced.PackageSet.union
              (SOpt.unionMap (fun c =>
                   SOat.unionMap (fun n =>
                       SOwt.map (fun v => (Name.Sight (fst c) (snd c) n, v))
                         (Reduced.VSet.add Version.Bot
                            (Reduced.VSet.add Version.Free
                               (embedVS (sightCands I (base c) n)))))
                     (peerNames I (base c)))
                 (realPkgs I))
              (Reduced.PackageSet.union
                 (SOpt.unionMap (fun p =>
                      SOkt.unionMap (fun '((_, m) as k) =>
                          SOvt.unionMap (fun u =>
                              SOat.unionMap (fun n =>
                                  SOwt.map
                                    (fun w => (Name.Link (fst p) (snd p) k u n, w))
                                    (linkVers I p (k, u) n))
                                (peerNames I (m, u)))
                            (realVersions (inst_real I) m))
                        (childKeys I p))
                    (realPkgs I))
                 (SOmt.unionMap (fun n =>
                      match n with
                      | Name.Desc _ t _ =>
                          SOwt.map (fun v => (n, v))
                            (embedVS (realVersions (inst_real I) t))
                      | _ => Reduced.PackageSet.empty
                      end)
                    (descNames I))))).

    Lemma mem_reduceReal : forall I q,
        Reduced.PackageSet.In q (reduceReal I) <->
        (exists (k : SourceName.t) (v : V.t),
          PackageSet.In (k, v) (realPkgs I) /\
           q = (Name.Granular k v, Version.Orig v)) \/
        (exists k v' a m v, PackageSet.In (k, v') (realPkgs I) /\
           SourceNameSet.In (a, m) (childKeys I (k, v')) /\
           ((v = Version.Bot /\ canBeAbsent I (k, v') a = true) \/
            exists u, VSet.In u (childCands I (k, v') (a, m)) /\ v =
              Version.Orig u) /\
           q = (Name.Intermediate k v' (a, m), v)) \/
        (exists k u n v, PackageSet.In (k, u) (realPkgs I) /\
           NSet.In n (peerNames I (base (k, u))) /\
           (v = Version.Bot \/ v = Version.Free \/
            exists w, VSet.In w (sightCands I (base (k, u)) n) /\ v =
              Version.Orig w) /\
           q = (Name.Sight k u n, v)) \/
        (exists k v a m u n w, PackageSet.In (k, v) (realPkgs I) /\
           SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           VSet.In u (realVersions (inst_real I) m) /\
           NSet.In n (peerNames I (m, u)) /\
           Reduced.VSet.In w (linkVers I (k, v) ((a, m), u) n) /\
           q = (Name.Link k v (a, m) u n, w)) \/
        (exists a t e u, NameSet.In (Name.Desc a t e) (descNames I) /\
           VSet.In u (realVersions (inst_real I) t) /\
           q = (Name.Desc a t e, Version.Orig u)).
    Proof.
      intros I q; unfold reduceReal.
      rewrite !Reduced.PackageSet.union_spec, embedSet_gran.
      assert (Hint : forall p a m x,
                 Reduced.VSet.In x (if canBeAbsent I p a
                              then Reduced.VSet.add Version.Bot (embedVS (childCands I p (a, m)))
                              else embedVS (childCands I p (a, m))) <->
                 (x = Version.Bot /\ canBeAbsent I p a = true) \/
                 exists u, VSet.In u (childCands I p (a, m)) /\ x =
                   Version.Orig u)
        by (intros [k v] a m x; exact (versions_int I k v a m x)).
      assert (Hsight : forall c n x,
                 Reduced.VSet.In x
                   (Reduced.VSet.add Version.Bot (Reduced.VSet.add Version.Free
                                (embedVS (sightCands I (base c) n)))) <->
                 x = Version.Bot \/ x = Version.Free \/
                 exists w, VSet.In w (sightCands I (base c) n) /\ x =
                   Version.Orig w)
        by (intros c n x; rewrite !Reduced.VSet.add_spec, mem_embedVS;
          reflexivity).
      split.
      - intros [H | [H | [H | [H | H]]]].
        + left; exact H.
        + apply SOpt.mem_unionMap in H; destruct H as [[k v'] [Hp H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOwt.mem_map in H; destruct H as [x [Hx ->]].
          apply Hint in Hx.
          right; left; exists k, v', a, m, x.
          exact (conj Hp (conj Hm (conj Hx eq_refl))).
        + apply SOpt.mem_unionMap in H; destruct H as [[k u] [Hc H]].
          apply SOat.mem_unionMap in H; destruct H as [n [Hn H]].
          apply SOwt.mem_map in H; destruct H as [x [Hx ->]].
          apply Hsight in Hx.
          right; right; left; exists k, u, n, x.
          exact (conj Hc (conj Hn (conj Hx eq_refl))).
        + apply SOpt.mem_unionMap in H; destruct H as [[k v] [Hp H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOvt.mem_unionMap in H; destruct H as [u [Hu H]].
          apply SOat.mem_unionMap in H; destruct H as [n [Hn H]].
          apply SOwt.mem_map in H; destruct H as [x [Hx ->]].
          right; right; right; left; exists k, v, a, m, u, n, x.
          exact (conj Hp (conj Hm (conj Hu (conj Hn (conj Hx eq_refl))))).
        + apply SOmt.mem_unionMap in H; destruct H as [n [Hn H]].
          destruct n as [k w | k v m | k v a | k v m u a | a t e];
            cbn beta iota in H; try destruct (SOwt.empty_in _ H).
          apply SOwt.mem_map in H; destruct H as [x [Hx ->]].
          apply mem_embedVS in Hx; destruct Hx as [u [Hu ->]].
          right; right; right; right; exists a, t, e, u.
          exact (conj Hn (conj Hu eq_refl)).
      - intros [H | [[k [v' [a [m [x [Hp [Hm [Hx ->]]]]]]]] |
                 [[k [u [n [x [Hc [Hn [Hx ->]]]]]]] |
                  [[k [v [a [m [u [n [x [Hp [Hm [Hu [Hn [Hx ->]]]]]]]]]]]] |
                   [a [t [e [u [Hd [Hu ->]]]]]]]]]].
        + left; exact H.
        + right; left; apply SOpt.mem_unionMap; exists (k, v').
          split; [exact Hp |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOwt.mem_map; exists x; split;
            [apply Hint; exact Hx | reflexivity].
        + right; right; left; apply SOpt.mem_unionMap; exists (k, u);
            split; [exact Hc |].
          apply SOat.mem_unionMap; exists n; split; [exact Hn |].
          apply SOwt.mem_map; exists x; split;
            [apply Hsight; exact Hx | reflexivity].
        + right; right; right; left; apply SOpt.mem_unionMap;
            exists (k, v); split; [exact Hp |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOvt.mem_unionMap; exists u; split; [exact Hu |].
          apply SOat.mem_unionMap; exists n; split; [exact Hn |].
          apply SOwt.mem_map; exists x; split; [exact Hx | reflexivity].
        + right; right; right; right; apply SOmt.mem_unionMap.
          exists (Name.Desc a t e); split; [exact Hd | cbn beta iota].
          apply SOwt.mem_map; exists (Version.Orig u); split;
            [apply orig_embedVS; exact Hu | reflexivity].
    Qed.

    Lemma reduced_reduceReal : forall I n v,
        Reduced.PackageSet.In (n, v) (reduceReal I) -> ReducedName I n.
    Proof.
      intros I n w H; apply mem_reduceReal in H.
      destruct H as
          [[k [v [Hp E]]] |
           [[k [v [a [m [y [Hp [Hm [_ E]]]]]]]] |
            [[[a m] [v [n' [y [Hc [Ha [_ E]]]]]]] |
             [[k [v [a [m [u [n' [y [Hp [Hm [Hu [Ha [_ E]]]]]]]]]]]] |
              [a [t [e [u [Hd [_ E]]]]]]]]]];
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
      intros I n Hn; apply Reduced.VSet.ext; intro x.
      rewrite Reduced.mem_versions, mem_reduceReal.
      destruct n as [k w | k v [a m] | [a m] v n | k v [a m] u n | a t e];
        cbn [ReducedName] in Hn;
        (split;
         [intros [[k' [v' [Hp E]]] |
                  [[k' [v' [a' [m' [y [Hp [Hm [Hy E]]]]]]]] |
                   [[k' [v' [n' [y [Hc [Ha [Hy E]]]]]]] |
                    [[k' [v' [a' [m' [u' [n' [y
                       [Hp [Hm [Hu [Ha [Hy E]]]]]]]]]]]] |
                     [a' [t' [e' [u' [Hd [Hu E]]]]]]]]]];
          try discriminate E; cbn [fst snd] in E; injection E; intros; subst
         | ]).
      - apply versions_gran_real.
      - intro Hx; cbn [versions] in Hx.
        apply Reduced.VSet.singleton_spec in Hx; subst x.
        left; exists k, w; split; [exact Hn | reflexivity].
      - apply versions_int; exact Hy.
      - intro Hx; apply versions_int in Hx; destruct Hn as [Hp Hm].
        right; left; exists k, v, a, m, x.
        exact (conj Hp (conj Hm (conj Hx eq_refl))).
      - cbn [versions]; rewrite !Reduced.VSet.add_spec, mem_embedVS; exact Hy.
      - intro Hx; cbn [versions] in Hx.
        rewrite !Reduced.VSet.add_spec, mem_embedVS in Hx;
          destruct Hn as [Hp Ha].
        right; right; left; exists (a, m), v, n, x.
        exact (conj Hp (conj Ha (conj Hx eq_refl))).
      - exact Hy.
      - intro Hx; destruct Hn as [Hp [Hm [Hu Ha]]].
        right; right; right; left; exists k, v, a, m, u, n, x.
        exact (conj Hp (conj Hm (conj Hu (conj Ha (conj Hx eq_refl))))).
      - cbn [versions]; apply orig_embedVS; exact Hu.
      - intro Hx; cbn [versions] in Hx; apply mem_embedVS in Hx.
        destruct Hx as [u [Hu ->]].
        right; right; right; right; exists a, t, e, u.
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

    Definition tryInvPkg (p : Reduced.Package.t) : option Package.t :=
      match p with
      | (Name.Granular k w, Version.Orig v) =>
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
      - intros [[k w | k v m | k v a | k v m u a | a t s] [x | |]] [k' v'] H;
          cbn [tryInvPkg] in H; try discriminate H.
        destruct (VEqb.eqb w x) eqn:E; [| discriminate H].
        apply VEqb.eqb_true_iff in E; subst w.
        injection H as <- <-; reflexivity.
    Qed.

    Definition parents (S : Reduced.PackageSet.t) : Concurrent.ParentRel.t :=
      SOtp.filterMap
        (fun p => match p with
                  | (Name.Intermediate k v m, Version.Orig u) =>
                      if Reduced.PackageSet.mem (embedPkg (k, v)) S
                      then Some ((m, u), (k, v))
                      else None
                  | _ => None
                  end)
        S.

    Lemma mem_parents : forall S k' u k v,
        Concurrent.ParentRel.In ((k', u), (k, v)) (parents S) <->
        Reduced.PackageSet.In (Name.Intermediate k v k', Version.Orig u) S /\
        Reduced.PackageSet.In (embedPkg (k, v)) S.
    Proof.
      intros S m u k v.
      unfold parents; rewrite SOtp.mem_filterMap; split.
      - intros [[n w] [Hs He]]; destruct n as [k' w' | k' v' m' | | | ];
          destruct w as [u' | |]; try discriminate He.
        cbn beta iota in He; apply if_some_iff in He as [Hm He].
        injection He as <- <- <- <-.
        split; [exact Hs | apply Reduced.PackageSet.mem_spec; exact Hm].
      - intros [H1 H2].
        exists (Name.Intermediate k v m, Version.Orig u); split; [exact H1 |].
        apply if_some_iff; split;
          [apply Reduced.PackageSet.mem_spec; exact H2 |].
        reflexivity.
    Qed.

    Definition isSightOf '((k', u) : Package.t) (a : N.t)
        (p : Reduced.Package.t) : bool :=
      match p with
      | (Name.Sight k v b, Version.Orig _) =>
          andb (SourceNameEqb.eqb k k')
            (andb (VEqb.eqb v u) (NEqb.eqb b a))
      | _ => false
      end.

    Definition sight (S : Reduced.PackageSet.t) (c : Package.t) (a : N.t) :
        option V.t :=
      match List.find (isSightOf c a) (Reduced.PackageSet.elements S) with
      | Some (_, Version.Orig w) => Some w
      | _ => None
      end.

    Lemma isSightOf_true : forall k u a p,
        isSightOf (k, u) a p = true ->
        exists w, p = (Name.Sight k u a, Version.Orig w).
    Proof.
      intros k u a [[k' w | k' v m | k' v b | k' v m u' b | b t s] [x | |]];
        cbn [isSightOf]; try discriminate.
      rewrite !Bool.andb_true_iff, SourceNameEqb.eqb_true_iff,
        VEqb.eqb_true_iff,
        NEqb.eqb_true_iff.
      intros [-> [-> ->]]; exists x; reflexivity.
    Qed.

    Lemma sight_some : forall S k u a w,
        sight S (k, u) a = Some w ->
        Reduced.PackageSet.In (Name.Sight k u a, Version.Orig w) S.
    Proof.
      intros S k u a w; unfold sight.
      destruct (List.find (isSightOf (k, u) a)
                  (Reduced.PackageSet.elements S)) as [p |] eqn:Hf;
        [| discriminate].
      apply List.find_some in Hf; destruct Hf as [Hin Hp].
      destruct (isSightOf_true _ _ _ _ Hp) as [w' ->].
      intro H; injection H as ->; apply SOtp.elements_in; exact Hin.
    Qed.

    Lemma sight_in : forall S k u a w,
        Reduced.VersionUnique S ->
        Reduced.PackageSet.In (Name.Sight k u a, Version.Orig w) S ->
        sight S (k, u) a = Some w.
    Proof.
      intros S k u a w Hu Hin; unfold sight.
      destruct (List.find (isSightOf (k, u) a)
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
        dependees I (Name.Granular k v, Version.Orig v) =
        Reduced.DependeeSet.union (entryEdges I (k, v))
          (rootPeerEdges I (k, v)).
    Proof.
      intros I k v; reflexivity.
    Qed.

    Lemma dep_met : forall I S p n vs,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        Reduced.PackageSet.In p S ->
        Reduced.DependeeSet.In (n, vs) (dependees I p) ->
        exists v, Reduced.VSet.In v vs /\ Reduced.PackageSet.In (n, v) S.
    Proof.
      intros I S p n vs [Hsub _ Hdep _] Hs Hh.
      apply (Hdep p Hs n vs); apply mem_reduceDeps.
      split; [exact (Hsub _ Hs) | exact Hh].
    Qed.

    Lemma exit_selected : forall I S k v m u,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        Reduced.PackageSet.In (Name.Intermediate k v m, Version.Orig u) S ->
        Reduced.PackageSet.In (embedPkg (m, u)) S.
    Proof.
      intros I S k v m u Hres Hin.
      destruct (dep_met I S _
        (Name.Granular m u) (Reduced.VSet.singleton (Version.Orig u))
                  Hres Hin) as [w [Hx HxS]].
      { cbn [dependees]; apply SOhh.add_in; left; reflexivity. }
      apply Reduced.VSet.singleton_spec in Hx; subst w; exact HxS.
    Qed.

    Lemma mem_slotSet : forall I q a u,
        Reduced.VSet.In u (slotSet I q a) <->
        (u = Version.Bot /\ dp I q a = true) \/
        exists v, VSet.In v (slotCands I (base q) a) /\ u = Version.Orig v.
    Proof.
      intros I q a u; unfold slotSet.
      destruct (dp I q a); rewrite ?Reduced.VSet.add_spec, mem_embedVS; split.
      - intros [E | H]; [left; split; [exact E | reflexivity] | right; exact H].
      - intros [[E _] | H]; [left; exact E | right; exact H].
      - intro H; right; exact H.
      - intros [[_ E] | H]; [discriminate E | exact H].
    Qed.

    Lemma entry_selected : forall I S k v' a,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        Reduced.PackageSet.In (embedPkg (k, v')) S ->
        NSet.In a (dirs I (base (k, v'))) ->
        exists v, Reduced.VSet.In v (slotSet I (k, v') a) /\
          Reduced.PackageSet.In
            (Name.Intermediate k v' (slotKey I (base (k, v')) a), v) S.
    Proof.
      intros I S k v' a Hres Hq Ha; set (q := (k, v')) in *.
      destruct (dep_met I S _
                  (Name.Intermediate (fst q) (snd q) (slotKey I (base q) a))
                   (slotSet I q a) Hres Hq)
        as [v [Hv HvS]].
      { rewrite dependees_embedPkg.
        apply Reduced.DependeeSet.union_spec; left; apply mem_entryEdges.
        exists a; split; [exact Ha | reflexivity]. }
      exists v; split; assumption.
    Qed.

    Lemma root_peer_selected : forall I S theta,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        In (inst_root I, theta) (inst_peers I) ->
        peerActive I (inst_root I) theta = true ->
        let '(k, v') := rootPkg I in
        exists v, VSet.In v (peerCandsAt I (inst_root I) theta) /\
          Reduced.PackageSet.In
            (Name.Intermediate k v' (peerKeyAt I (inst_root I) theta),
             Version.Orig v) S.
    Proof.
      intros I S theta Hres Hr Hact.
      destruct (dep_met I S _
                  (Name.Intermediate (fst (rootPkg I)) (snd (rootPkg I))
                     (peerKeyAt I (inst_root I) theta))
                   (embedVS (peerCandsAt I (inst_root I) theta))
                  Hres (Reduced.res_root_mem _ _ _ _ Hres))
        as [u [Hu HxS]].
      { unfold embedRoot; rewrite dependees_embedPkg.
        apply Reduced.DependeeSet.union_spec; right.
        apply (proj2 (mem_rootPeerEdges I (rootKey I) (snd (inst_root I)) _)).
        split; [reflexivity |].
        change (base (rootKey I, snd (inst_root I))) with (base (rootPkg I)).
        rewrite base_rootPkg.
        exists theta; split; [exact Hr | split; [exact Hact | reflexivity]]. }
      apply mem_embedVS in Hu; destruct Hu as [v [Hv ->]].
      cbv beta iota delta [rootPkg]; exists v; split; assumption.
    Qed.

    Lemma link_selected : forall I S k v a m u theta,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        Reduced.PackageSet.In
          (Name.Intermediate k v (a, m), Version.Orig u) S ->
        In ((m, u), theta) (inst_peers I) ->
        exists w, Reduced.VSet.In w (linkCands I (k, v) ((a, m), u) theta) /\
          Reduced.PackageSet.In (Name.Link k v (a, m) u (p_name theta), w) S.
    Proof.
      intros I S k v a m u theta Hres Hin Hr.
      destruct (dep_met I S _
                  (Name.Link k v (a, m) u (p_name theta))
                   (linkCands I (k, v) ((a, m), u) theta)
                 Hres Hin)
        as [w [Hw HwS]].
      { apply dependees_int; right; left.
        apply mem_linkEdges; exists theta; split; [exact Hr | reflexivity]. }
      exists w; split; assumption.
    Qed.

    Lemma link_in_cands : forall I S k v a m u n w,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        Reduced.PackageSet.In
          (Name.Intermediate k v (a, m), Version.Orig u) S ->
        Reduced.PackageSet.In (Name.Link k v (a, m) u n, w) S ->
        forall theta, In ((m, u), theta) (inst_peers I) -> p_name theta = n ->
        Reduced.VSet.In w (linkCands I (k, v) ((a, m), u) theta).
    Proof.
      intros I S k v a m u n w Hres Hin Hl theta Hr Hn; subst n.
      destruct (link_selected I S k v a m u theta Hres Hin Hr)
        as [w' [Hy HyS]].
      rewrite (Reduced.res_version_unique _ _ _ _ Hres _ _ _ Hl HyS); exact Hy.
    Qed.

    Lemma link_shows_iff : forall I S k v' a m u n v,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        Reduced.PackageSet.In (embedPkg (k, v')) S ->
        Reduced.PackageSet.In
          (Name.Intermediate k v' (a, m), Version.Orig u) S ->
        NSet.In n (peerNames I (m, u)) ->
        Reduced.PackageSet.In (Name.Link k v' (a, m) u n, v) S ->
        forall w,
          Shows I (npmResolution S) (parents S) (sight S) (k, v') n w <->
          v = Version.Orig w.
    Proof.
      intros I S k v a m u n x Hres Hq Hi Ha Hl w.
      pose proof (Reduced.res_version_unique _ _ _ _ Hres) as Huniq.
      apply mem_peerNames in Ha; destruct Ha as [theta [Hr Hn]].
      pose proof (link_in_cands I S k v a m u n x Hres Hi Hl theta Hr Hn) as Hx.
      subst n; apply mem_linkCands in Hx; unfold Shows; cbv beta iota zeta.
      destruct Hx as [[Hc _] | [[Hc [Hh Hx']] |
                     [[Hc [Hh [Hs [_ E]]]] | [Hc [Hh [Hs [_ E]]]]]]];
        rewrite Hc; [| rewrite Hh | rewrite Hh, Hs | rewrite Hh, Hs].
      - destruct (dep_met I S _
                    (Name.Sight k v (p_name theta))
                      (Reduced.VSet.singleton x) Hres Hl)
          as [y [Hy HyS]].
        { apply dependees_link; right; left; apply mem_holderEdges; left.
          split; [exact Hc | reflexivity]. }
        apply Reduced.VSet.singleton_spec in Hy; subst y; split.
        + intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
          exact (Huniq _ _ _ HyS Hsg).
        + intros ->; apply sight_in; [exact Huniq | exact HyS].
      - assert (Hxf : x <> Version.Free)
          by (destruct Hx' as [[E _] | [w0 [_ E]]]; subst x; discriminate).
        destruct (dep_met I S _
                    (Name.Intermediate k v
                       (slotKey I (base (k, v)) (p_name theta)))
                     (Reduced.VSet.singleton x) Hres Hl)
          as [y [Hy HyS]].
        { apply dependees_link; right; left; apply mem_holderEdges; right.
          split; [exact Hc | split; [exact Hh | split; [exact Hxf | reflexivity]]]. }
        apply Reduced.VSet.singleton_spec in Hy; subst y; split.
        + intros [_ Hp]; apply mem_parents in Hp; cbn [fst snd] in Hp.
          destruct Hp as [Hp _].
          exact (Huniq _ _ _ HyS Hp).
        + intros ->; split.
          * apply mem_npmResolution; exact (exit_selected I S k v _ w Hres HyS).
          * apply mem_parents; cbn [fst snd]; split; assumption.
      - subst x; cbn [snd]; split; [intros ->; reflexivity |].
        intro E; injection E as <-; reflexivity.
      - subst x; split; [intros [] | discriminate].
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
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        Reduced.PackageSet.In
          (Name.Intermediate k u (a', m'), Version.Orig u') S ->
        NSet.In n (peerNames I (m', u')) ->
        chains I (k, u) n = true ->
        exists v, v <> Version.Free /\
          Reduced.PackageSet.In (Name.Sight k u n, v) S.
    Proof.
      intros I S k v a' m' u' n Hres Hc Ha Hch.
      apply mem_peerNames in Ha; destruct Ha as [theta [Hr <-]].
      destruct (link_selected I S k v a' m' u' theta Hres Hc Hr)
        as [y [Hy Hl]].
      destruct (dep_met I S _
        (Name.Sight k v (p_name theta)) (Reduced.VSet.singleton y)
                  Hres Hl) as [z [Hz HzS]].
      { apply dependees_link; right; left; apply mem_holderEdges; left.
        split; [exact Hch | reflexivity]. }
      apply Reduced.VSet.singleton_spec in Hz; subst z.
      exists y; split; [| exact HzS].
      intro E; subst y; exact (linkCands_free _ _ _ _ Hy).
    Qed.

    Theorem npm_soundness : forall I S,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        IsResolution I (npmResolution S) (parents S) (sight S).
    Proof.
      intros I S Hres.
      assert (Hres' := Hres); destruct Hres' as [Hsub Hroot Hdep Huniq].
      assert (Hpi : forall q m v,
                 Reduced.PackageSet.In (embedPkg q) S ->
                 Reduced.PackageSet.In
                   (Name.Intermediate (fst q) (snd q) m, Version.Orig v) S ->
                 Installs (npmResolution S) (parents S) q m v).
      { intros [k w] m v Hq Hi; split.
        - apply mem_npmResolution; exact (exit_selected I S k w m v Hres Hi).
        - apply mem_parents; cbn [fst snd]; split; assumption. }
      assert (Hint : forall q m u,
                 Installs (npmResolution S) (parents S) q m u ->
                 Reduced.PackageSet.In
                   (Name.Intermediate (fst q) (snd q) m, Version.Orig u) S).
      { intros [k v] m u [_ Hu]; apply mem_parents in Hu; exact (proj1 Hu). }
      assert (Hlink : forall q a m u n,
                 Reduced.PackageSet.In
                   (Name.Intermediate (fst q) (snd q) (a, m),
                     Version.Orig u) S ->
                 NSet.In n (peerNames I (m, u)) ->
                 exists x,
                   Reduced.PackageSet.In
                     (Name.Link (fst q) (snd q) (a, m) u n, x) S).
      { intros [k v] a m u n Hi Hn; apply mem_peerNames in Hn.
        destruct Hn as [theta [Hr <-]].
        destruct (link_selected I S k v a m u theta Hres Hi Hr) as [x [_ Hl]].
        exists x; exact Hl. }
      assert (Hxf : forall q a m u n x,
                 Reduced.PackageSet.In
                   (Name.Intermediate (fst q) (snd q) (a, m),
                     Version.Orig u) S ->
                 NSet.In n (peerNames I (m, u)) ->
                 Reduced.PackageSet.In
                   (Name.Link (fst q) (snd q) (a, m) u n, x) S ->
                 x <> Version.Free).
      { intros [k v] a m u n x Hi Hn Hl E; subst x.
        apply mem_peerNames in Hn; destruct Hn as [theta [Hr Hn]].
        exact (linkCands_free I (k, v) ((a, m), u) theta
                 (link_in_cands I S k v a m u n Version.Free Hres Hi Hl
                    theta Hr Hn)). }
      constructor.
      - intros [k w] Hq; apply mem_npmResolution in Hq.
        apply mem_realPkgs.
        exact (reduced_reduceReal I (Name.Granular k w) (Version.Orig w)
          (Hsub _ Hq)).
      - apply mem_npmResolution; exact Hroot.
      - intros p a' m' v v' H1 H2; apply Hint in H1; apply Hint in H2.
        pose proof (Huniq _ _ _ H1 H2) as He; injection He as ->; reflexivity.
      - intros [k w] Hp a Ha Hdp; apply mem_npmResolution in Hp.
        destruct (entry_selected I S k w a Hres Hp Ha) as [x [Hx Hi]].
        apply mem_slotSet in Hx.
        destruct Hx as [[_ E] | [v [Hv ->]]]; [rewrite Hdp in E; discriminate E |].
        exists v; split; [exact Hv | exact (Hpi (k, w) _ v Hp Hi)].
      - intros [k w] Hp a Ha v Hi; apply mem_npmResolution in Hp.
        destruct (entry_selected I S k w a Hres Hp Ha) as [x [Hx HiS]].
        apply Hint in Hi; rewrite (Huniq _ _ _ HiS Hi) in Hx.
        apply mem_slotSet in Hx.
        destruct Hx as [[E _] | [v' [Hv' E]]]; [discriminate E |].
        injection E as ->; exact Hv'.
      - intros a0 m0 u [k w] Hcq; set (m := (a0, m0)) in *.
        apply mem_parents in Hcq.
        cbn [fst snd] in Hcq; destruct Hcq as [Hi Hq].
        split; [| split].
        + apply mem_npmResolution; exact (exit_selected I S k w m u Hres Hi).
        + apply mem_npmResolution; exact Hq.
        + exact (proj2 (reduced_reduceReal I _ _ (Hsub _ Hi))).
      - intros a' m' v Hi Hnd.
        apply Hint, Hsub in Hi.
        pose proof (reduced_reduceReal I _ _ Hi) as Hn.
        apply Reduced.mem_versions in Hi as Hw.
        rewrite (versions_reduceReal I _ Hn) in Hw.
        unfold rootPkg in Hw; cbn [fst snd] in Hw.
        apply orig_versions_int in Hw.
        exact (childCands_root_dirs I a' m' v Hw Hnd).
      - intros [k v] Hq a Hch Hdp w Hi.
        destruct (slotKey_dir I (base (k, v)) a) as [m Ek]; rewrite Ek in Hi.
        apply Hint, Hsub in Hi.
        pose proof (reduced_reduceReal I _ _ Hi) as Hn.
        apply Reduced.mem_versions in Hi as Hw.
        rewrite (versions_reduceReal I _ Hn) in Hw.
        apply orig_versions_int in Hw.
        apply (SOrv.empty_in w).
        rewrite <- (childCands_chains I (k, v) a m Hch Hdp); exact Hw.
      - intros [k v] Hq a0 m0 u Hmu theta Hr Hopt Hdp.
        apply mem_npmResolution in Hq; apply Hint in Hmu.
        destruct (link_selected I S k v a0 m0 u theta Hres Hmu Hr)
          as [x [Hx Hl]].
        assert (Ha : NSet.In (p_name theta) (peerNames I (m0, u)))
          by (apply mem_peerNames; exists theta; split; [exact Hr | reflexivity]).
        destruct x as [w | |].
        + exists w.
          apply (link_shows_iff I S k v a0 m0 u _ _ Hres Hq Hmu Ha Hl w).
          reflexivity.
        + apply linkCands_bot in Hx; unfold peerOpt in Hx.
          rewrite Hopt in Hx; cbn [orb] in Hx.
          exact (False_ind _
                   (Bool.diff_true_false (eq_trans (eq_sym Hx) Hdp))).
        + exfalso; exact (linkCands_free I (k, v) ((a0, m0), u) theta Hx).
      - intros [k v] Hq a0 m0 u Hmu a w Ha Hs; set (m := (a0, m0)) in *.
        set (q := (k, v)) in *.
        apply mem_npmResolution in Hq; apply Hint in Hmu.
        destruct (Hlink q a0 m0 u a Hmu Ha) as [x Hl].
        pose proof (proj1 (link_shows_iff I S k v a0 m0 u a x Hres Hq Hmu Ha Hl
                             w) Hs)
          as E; subst x.
        assert (Hall : forall theta, In ((m0, u), theta) (inst_peers I) ->
                  p_name theta = a -> VSet.In w (peerCands I q (m, u) theta))
          by (intros theta Hr Hn;
              exact (linkCands_orig I q (m, u) theta w
                       (link_in_cands I S k v a0 m0 u a
                         (Version.Orig w) Hres Hmu Hl
                          theta Hr Hn))).
        split.
        + intros theta Hr Hn; exact (proj1 (proj1 (peerCands_spec I q (m, u) theta w)
                                          (Hall theta Hr Hn))).
        + intro Hd; apply mem_peerNames in Ha; destruct Ha as [theta [Hr Hn]].
          subst a.
          exact (proj2 (proj1 (peerCands_spec I q (m, u) theta w)
                              (Hall theta Hr eq_refl)) Hd).
      - intros [k v] Hq a0 m0 u Hmu a Ha Hch [a'' [m'' [u' [Hc' Ha']]]].
        set (m := (a0, m0)) in *.
        apply mem_npmResolution in Hq; apply Hint in Hmu; apply Hint in Hc'.
        cbn [fst snd] in Hmu, Hc'.
        destruct (Hlink (k, v) a0 m0 u a Hmu Ha) as [x Hl]; cbn [fst snd] in Hl.
        destruct (sight_below I S m u a'' m'' u' a Hres Hc' Ha' Hch)
          as [y [Hyf Hy]].
        cbn [fst snd] in Hy.
        destruct (dep_met I S _ (Name.Sight m u a)
                    (sightSet I (k, v) (m, u) a x)
                    Hres Hl) as [z [Hz HzS]].
        { apply dependees_link; left; reflexivity. }
        rewrite (Huniq _ _ _ HzS Hy) in Hz.
        pose proof (link_shows_iff I S k v a0 m0 u a x Hres Hq Hmu Ha Hl)
          as Hsh.
        pose proof (Hxf (k, v) a0 m0 u a x Hmu Ha Hl) as Hf.
        pose proof (exit_selected I S k v m u Hres Hmu) as Hm.
        destruct x as [w | |]; [| | contradiction Hf; reflexivity].
        + apply (sightSet_orig I (k, v) (m, u)) in Hz.
          destruct Hz as [E | [E Hplain]]; [contradiction | subst y].
          split.
          * intro w'; unfold Offers; split.
            -- intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
               pose proof (Huniq _ _ _ Hy Hsg) as E; injection E as <-.
               left; apply Hsh; reflexivity.
            -- intros [Hs | [_ [Hno _]]].
               ++ apply Hsh in Hs; injection Hs as <-.
                  apply sight_in; [exact Huniq | exact Hy].
               ++ exfalso; apply (Hno w); apply Hsh; reflexivity.
          * intros w' _; exact Hplain.
        + apply (sightSet_bot I (k, v) (m, u)) in Hz.
          destruct Hz as [E | [[Hd E] | [Hd [u2 [E [_ Hplain]]]]]];
            [contradiction | |].
          * subst y; split.
            -- intro w'; unfold Offers; split.
               ++ intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
                  pose proof (Huniq _ _ _ Hy Hsg) as E; discriminate E.
               ++ intros [Hs | [Hd' _]];
                    [apply Hsh in Hs; discriminate Hs | rewrite Hd in Hd'; discriminate Hd'].
            -- intros w' Hs; apply Hsh in Hs; discriminate Hs.
          * subst y.
            destruct (slotKey_dir I (base (m, u)) a) as [ma Ek].
            destruct (dep_met I S _
                        (Name.Intermediate m u (slotKey I (base (m, u)) a))
                         (embedVS (slotCands I (base (m, u)) a)) Hres Hl)
              as [z1 [Hz1 HzS']].
            { apply dependees_link; right; right; apply mem_dpEdges.
              split; [exact Hd | right; split; reflexivity]. }
            rewrite Ek in HzS'.
            apply mem_embedVS in Hz1; destruct Hz1 as [u'' [_ ->]].
            destruct (dep_met I S _
                        (Name.Sight m u a)
                         (if plainKey I (base (m, u)) a
                         then Reduced.VSet.add (Version.Orig u'') (Reduced.VSet.singleton Version.Free)
                         else Reduced.VSet.singleton Version.Free) Hres HzS') as [z2 [Hz3 Hz2]].
            { apply dependees_int; right; right; left; apply mem_ownSight.
              split; [exact Hd | split; [symmetry; exact Ek | reflexivity]]. }
            rewrite (Huniq _ _ _ Hz2 Hy) in Hz3.
            cbn [snd] in Hz3; unfold plainKey in Hz3; rewrite Hplain, SourceNameEqb.eqb_refl in Hz3.
            cbv iota in Hz3; rewrite Reduced.VSet.add_spec, Reduced.VSet.singleton_spec in Hz3.
            destruct Hz3 as [E | E]; [injection E as E; subst u'' | discriminate E].
            split.
            -- intro w'; unfold Offers; split.
               ++ intro Hsg; apply sight_some in Hsg; cbn [fst snd] in Hsg.
                  pose proof (Huniq _ _ _ Hy Hsg) as E; injection E as <-.
                  right; split; [exact Hd |].
                  split; [intros w0 Hs; apply Hsh in Hs; discriminate Hs |].
                  rewrite Ek; exact (Hpi (m, u) _ u2 Hm HzS').
               ++ intros [Hs | [_ [_ Hi2]]]; [apply Hsh in Hs; discriminate Hs |].
                  rewrite Ek in Hi2; apply Hint in Hi2.
                  pose proof (Huniq _ _ _ HzS' Hi2) as E; injection E as <-.
                  apply sight_in; [exact Huniq | exact Hy].
            -- intros w' Hs; apply Hsh in Hs; discriminate Hs.
      - intros [k v] Hq a0 m0 u HI a Hdp; set (m := (a0, m0)) in *.
        set (q := (k, v)) in *.
        apply mem_npmResolution in Hq; pose proof (Hint _ _ _ HI) as Hi.
        assert (Ha : NSet.In a (peerNames I (m0, u)))
          by exact (chains_peerNames I (m, u) a (dp_chains I (m, u) a Hdp)).
        destruct (Hlink q a0 m0 u a Hi Ha) as [x Hl].
        pose proof (link_shows_iff I S k v a0 m0 u a x Hres Hq Hi Ha Hl) as Hsh.
        pose proof (Hxf q a0 m0 u a x Hi Ha Hl) as Hf.
        pose proof (exit_selected I S (fst q) (snd q) m u Hres Hi) as Hm.
        destruct x as [w | |]; [| | contradiction Hf; reflexivity].
        + destruct (dep_met I S _
                      (Name.Intermediate m u (slotKey I (base (m, u)) a))
                       (Reduced.VSet.singleton Version.Bot) Hres Hl) as
                         [z [Hz HzS]].
          { apply dependees_link; right; right; apply mem_dpEdges.
            split; [exact Hdp | left; exists w; split; reflexivity]. }
          apply Reduced.VSet.singleton_spec in Hz; subst z; split.
          * intros _ u' Hi'; apply Hint in Hi'.
            pose proof (Huniq _ _ _ HzS Hi') as E; discriminate E.
          * intro Hno; exfalso; apply (Hno w); apply Hsh; reflexivity.
        + destruct (dep_met I S _
                      (Name.Intermediate m u (slotKey I (base (m, u)) a))
                       (embedVS (slotCands I (base (m, u)) a)) Hres Hl)
            as [z [Hz HzS]].
          { apply dependees_link; right; right; apply mem_dpEdges.
            split; [exact Hdp | right; split; reflexivity]. }
          apply mem_embedVS in Hz; destruct Hz as [u' [Hu' ->]]; split.
          * intros [w Hw]; apply Hsh in Hw; discriminate Hw.
          * intros _; exists u'; split; [exact Hu' | exact (Hpi (m, u) _ u' Hm HzS)].
      - intros [k v] Hc a u Hdp [a'' [m'' [u' [Hc' Ha']]]] Hi.
        destruct (slotKey_dir I (base (k, v)) a) as [m Ek]; rewrite Ek in Hi.
        apply Hint in Hi; apply Hint in Hc'; cbn [fst snd] in Hi, Hc'.
        destruct (sight_below I S k v a'' m'' u' a Hres Hc' Ha'
                    (dp_chains I (k, v) a Hdp)) as [y [Hyf Hy]].
        cbn [fst snd] in Hy.
        destruct (dep_met I S _
                    (Name.Sight k v a)
                     (if plainKey I (base (k, v)) a
                     then Reduced.VSet.add (Version.Orig u)
                       (Reduced.VSet.singleton Version.Free)
                     else Reduced.VSet.singleton Version.Free) Hres Hi) as
                       [z [Hz HzS]].
        { apply dependees_int; right; right; left; apply mem_ownSight.
          split; [exact Hdp | split; [symmetry; exact Ek | reflexivity]]. }
        rewrite (Huniq _ _ _ HzS Hy) in Hz.
        cbn [snd] in Hz; unfold plainKey in Hz.
        destruct (SourceNameEqb.eqb (slotKey I (base (k, v)) a) (a, a)) eqn:Hp.
        + apply SourceNameEqb.eqb_true_iff in Hp; cbv iota in Hz.
          rewrite Reduced.VSet.add_spec, Reduced.VSet.singleton_spec in Hz.
          destruct Hz as [E | E]; [subst y | contradiction].
          split; [apply sight_in; [exact Huniq | exact Hy] | exact Hp].
        + cbv iota in Hz; rewrite Reduced.VSet.singleton_spec in Hz;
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
                    (Name.Desc a' m' s)
                      (Reduced.VSet.singleton (Version.Orig u))
                    Hres Hi) as [z [Hz HzS]].
        { apply dependees_int; right; right; right; apply mem_descEdges.
          exists d, s; repeat split; assumption. }
        destruct (dep_met I S _
                    (Name.Desc a' m' s)
                      (Reduced.VSet.singleton (Version.Orig u'))
                    Hres Hi') as [z' [Hz' HzS']].
        { apply dependees_int; right; right; right; apply mem_descEdges.
          exists d', s; repeat split; assumption. }
        apply Reduced.VSet.singleton_spec in Hz;
          apply Reduced.VSet.singleton_spec in Hz'.
        subst z z'.
        pose proof (Huniq _ _ _ HzS HzS') as E; injection E as ->; reflexivity.
      - intros theta Hr Hopt.
        destruct (root_peer_selected I S theta Hres Hr
                    (proj2 (Bool.orb_true_iff _ _)
                       (or_introl (proj2 (Bool.negb_true_iff _) Hopt))))
          as [v [Hv Hj]].
        exists v; split; [exact Hv | exact (Hpi (rootPkg I) _ v Hroot Hj)].
      - intros theta Hr Hopt Hname v Hv.
        assert (Hact : peerActive I (inst_root I) theta = true)
          by (unfold peerActive; apply Bool.orb_true_iff; right;
              apply NSet.mem_spec; exact Hname).
        destruct (root_peer_selected I S theta Hres Hr Hact) as [v0 [Hv0 Hj]].
        apply Hint in Hv.
        pose proof (Huniq _ _ _ Hv Hj) as Heq; injection Heq as ->; exact Hv0.
    Qed.

    Corollary peer_installed : forall I S,
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S ->
        forall a m v a' m' u,
          Reduced.PackageSet.In (embedPkg ((a, m), v)) S ->
          Reduced.PackageSet.In
            (Name.Intermediate (a, m) v (a', m'), Version.Orig u) S ->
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
        exists q theta, In (q, theta) (inst_peers I) /\ p_name theta = a.
    Proof.
      intros I a Ha; unfold peerDirs in Ha; apply mem_namesOfL in Ha.
      destruct Ha as [[q theta] [Hr Hn]]; exists q, theta; split; assumption.
    Qed.

    Lemma slotKey_keysOf : forall I p a,
        NSet.In a (dirs I p) \/
        (exists q theta, In (q, theta) (inst_peers I) /\ p_name theta = a) ->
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
        destruct Ha as [Ha | [q [theta [Hr Hn]]]].
        + exfalso; unfold dirs in Ha; apply mem_namesOfL in Ha.
          destruct Ha as [d [Hin Hdir]].
          exact (findDepL_none _ _ Hd d Hin Hdir).
        + exists (q, theta); split; [exact Hr |].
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
        (exists q' theta, In (q', theta) (inst_peers I) /\ p_name theta = a).
    Proof.
      intros I q a Ha; unfold childDirs in Ha.
      destruct (PackageEqb.eqb q (rootPkg I)); [| left; exact Ha].
      apply NSet.union_spec in Ha; destruct Ha as [Ha | Ha]; [left; exact Ha |].
      right; exact (peerDirs_keysOf I a Ha).
    Qed.

    Lemma childKeys_keysOf : forall I q m,
        SourceNameSet.In m (childKeys I q) -> SourceNameSet.In m (keysOf I).
    Proof.
      intros I q m H; unfold childKeys in H; apply SOnk.mem_map in H.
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
        [exact (res_root_peer_match _ _ _ _ Hres theta Hr Hopt Hact w Hi)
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
      then Some (Name.Intermediate (fst p) (snd p) k, Version.Orig u)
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
          Version.t :=
      if andb (chains I c n) (readb I S pi c n)
      then match sg c n with Some w => Version.Orig w | None => Version.Bot end
      else Version.Free.

    Definition linkVal (I : Inst) (S : PackageSet.t)
        (pi : Concurrent.ParentRel.t)
        (sg : Package.t -> N.t -> option V.t) (q : Package.t) (n : N.t) :
          Version.t :=
      match showsAt I S pi sg q n with
      | Some w => Version.Orig w
      | None => Version.Bot
      end.

    Lemma linkVal_cands : forall I S pi sg q a m u theta,
        IsResolution I S pi sg -> PackageSet.In q S ->
          Installs S pi q (a, m) u ->
        In ((m, u), theta) (inst_peers I) ->
        Reduced.VSet.In (linkVal I S pi sg q (p_name theta))
          (linkCands I q ((a, m), u) theta).
    Proof.
      intros I S pi sg [k v] a0 m0 u theta Hres Hq Hi Hr.
      set (m := (a0, m0) : SourceName.t) in *; set (q := (k, v)) in *.
      assert (Ha : NSet.In (p_name theta) (peerNames I (m0, u)))
        by (apply mem_peerNames; exists theta; split; [exact Hr | reflexivity]).
      assert (Hrange : forall w, showsAt I S pi sg q (p_name theta) = Some w ->
                 VSet.In w (peerCands I q (m, u) theta)).
      { intros w Hs; apply (showsAt_spec I S pi sg q _ w Hres) in Hs.
        destruct (res_peer_reach _ _ _ _ Hres q Hq a0 m0 u Hi _ w Ha Hs)
          as [Hpr Hd].
        apply peerCands_spec; split; [exact (Hpr theta Hr eq_refl) | exact Hd]. }
      assert (Hneed : showsAt I S pi sg q (p_name theta) = None ->
                 peerOpt I (m, u) theta = true).
      { intro Hs; unfold peerOpt.
        destruct (p_optional theta) eqn:Ho; [reflexivity |].
        destruct (dp I (m, u) (p_name theta)) eqn:Hd; [reflexivity |].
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
        (p : Package.t) '((a, _) as k : SourceName.t) :
          option Reduced.Package.t :=
      if andb (canBeAbsent I p a)
           (match ownAt I S pi p k with Some _ => false | None => true end)
      then Some (Name.Intermediate (fst p) (snd p) k, Version.Bot)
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
                   then Some (Name.Desc a m s, Version.Orig u)
                   else None
               | None => None
               end
           | None => None
           end
      else None.

    Lemma descNode_some : forall I S pi q a m u p,
        descNode I S pi q (a, m) u = Some p <->
        Installs S pi q (a, m) u /\ exists d s, slotOf I (base q) a = Some d /\
          d_name d = m /\ d_desc d = Some s /\
          p = (Name.Desc a m s, Version.Orig u).
    Proof.
      intros I S pi q a m u p; unfold descNode.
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
           (SOpt.unionMap (fun p =>
                SOkt.unionMap (fun '((_, m) as k) =>
                    SOvt.filterMap (instNode S pi p k)
                      (realVersions (inst_real I) m))
                  (childKeys I p))
              S)
           (Reduced.PackageSet.union
              (SOpt.unionMap (fun c =>
                   SOat.map (fun n =>
                       (Name.Sight (fst c) (snd c) n, sightVal I S pi sg c n))
                     (peerNames I (base c)))
                 S)
              (Reduced.PackageSet.union
              (SOpt.unionMap (fun p =>
                   SOkt.unionMap (fun '((_, m) as k) =>
                       SOvt.unionMap (fun u =>
                           if installsb S pi p k u
                           then SOat.map (fun n =>
                                    (Name.Link (fst p) (snd p) k u n,
                                     linkVal I S pi sg p n))
                                  (peerNames I (m, u))
                           else Reduced.PackageSet.empty)
                         (realVersions (inst_real I) m))
                     (childKeys I p))
                 S)
              (Reduced.PackageSet.union
                 (SOpt.unionMap (fun p =>
                      SOkt.filterMap (absentNode I S pi p) (childKeys I p))
                    S)
                 (SOpt.unionMap (fun p =>
                      SOkt.unionMap (fun '((_, m) as k) =>
                          SOvt.filterMap (descNode I S pi p k)
                            (realVersions (inst_real I) m))
                        (childKeys I p))
                    S))))).

    Lemma mem_coreResolution : forall I S pi sg q,
        Reduced.PackageSet.In q (coreResolution I S pi sg) <->
        (exists (k : SourceName.t) (v : V.t), PackageSet.In (k, v) S /\
           q = (Name.Granular k v, Version.Orig v)) \/
        (exists k v a m u, PackageSet.In (k, v) S /\
          SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           VSet.In u (realVersions (inst_real I) m) /\
           Installs S pi (k, v) (a, m) u /\
           q = (Name.Intermediate k v (a, m), Version.Orig u)) \/
        (exists k u n, PackageSet.In (k, u) S /\
           NSet.In n (peerNames I (base (k, u))) /\
           q = (Name.Sight k u n, sightVal I S pi sg (k, u) n)) \/
        (exists k v a m u n, PackageSet.In (k, v) S /\
           SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           VSet.In u (realVersions (inst_real I) m) /\
           Installs S pi (k, v) (a, m) u /\ NSet.In n (peerNames I (m, u)) /\
           q = (Name.Link k v (a, m) u n, linkVal I S pi sg (k, v) n)) \/
        (exists k v a m, PackageSet.In (k, v) S /\
          SourceNameSet.In (a, m) (childKeys I (k, v)) /\
           canBeAbsent I (k, v) a = true /\ ownAt I S pi (k, v) (a, m) = None /\
           q = (Name.Intermediate k v (a, m), Version.Bot)) \/
        (exists p a m u d, PackageSet.In p S /\
          SourceNameSet.In (a, m) (childKeys I p) /\
           VSet.In u (realVersions (inst_real I) m) /\
           Installs S pi p (a, m) u /\ slotOf I (base p) a = Some d /\
           d_name d = m /\ exists e, d_desc d = Some e /\
           q = (Name.Desc a m e, Version.Orig u)).
    Proof.
      intros I S pi sg q; unfold coreResolution.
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
        + apply SOpt.mem_unionMap in H; destruct H as [p [Hp H]].
          apply SOkt.mem_unionMap in H; destruct H as [[a m] [Hm H]].
          cbn beta iota in H.
          apply SOvt.mem_filterMap in H; destruct H as [u [Hu H]].
          apply descNode_some in H; destruct H as [Hi [d [e [Hd [Ht [He ->]]]]]].
          right; right; right; right; right; exists p, a, m, u, d.
          do 6 (split; [assumption |]); exists e; split; [exact He | reflexivity].
      - intros [H | [[k [v [a [m [u [Hp [Hm [Hu [Hb ->]]]]]]]]] |
                 [[k [u [n [Hc [Ha ->]]]]] |
                  [[k [v [a [m [u [n [Hp [Hm [Hu [Hb [Ha ->]]]]]]]]]]] |
                   [[k [v [a [m [Hp [Hm [Hl [Ho ->]]]]]]]] |
                    [p [a [m [u [d [Hp [Hm [Hu [Hi [Hd [Ht [e [He ->]]]]]]]]]]]]]]]]]].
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
        + right; right; right; right; right; apply SOpt.mem_unionMap; exists p;
            split; [exact Hp |].
          apply SOkt.mem_unionMap; exists (a, m); split; [exact Hm |].
          cbn beta iota; apply SOvt.mem_filterMap; exists u; split; [exact Hu |].
          apply descNode_some; split; [exact Hi |].
          exists d, e; repeat split; assumption.
    Qed.

    Lemma sightVal_versions : forall I S pi sg k u n,
        IsResolution I S pi sg ->
        Reduced.VSet.In (sightVal I S pi sg (k, u) n)
          (versions I (Name.Sight k u n)).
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
      set (m := (a0, m0) : SourceName.t) in *.
      change (Reduced.VSet.In (sightVal I S pi sg (m, u) n)
                (sightSet I q (m, u) n (linkVal I S pi sg q n))).
      unfold sightVal.
      destruct (chains I (m, u) n) eqn:Hch; [| apply sightSet_free].
      destruct (readb I S pi (m, u) n) eqn:Hrd; [| apply sightSet_free].
      cbn [andb].
      apply (readb_iff I S pi sg (m, u) n Hres) in Hrd.
      destruct (res_peer_sight _ _ _ _ Hres q Hq a0 m0 u Hi n Ha Hch Hrd)
        as [Hsg Hplain].
      change (a0, m0) with m in Hsg.
      pose proof (proj1 Hi) as Hc.
      unfold linkVal.
      destruct (showsAt I S pi sg q n) as [w |] eqn:E.
      - apply (showsAt_spec I S pi sg q n w Hres) in E.
        assert (Hs : sg (m, u) n = Some w) by (apply Hsg; left; exact E).
        rewrite Hs; apply sightSet_orig; right.
        split; [reflexivity | exact (Hplain w E)].
      - assert (Hno : forall w, ~ Shows I S pi sg q n w).
        { intros w Hw; apply (showsAt_spec I S pi sg q n w Hres) in Hw.
          rewrite E in Hw; discriminate Hw. }
        apply sightSet_bot.
        destruct (sg (m, u) n) as [w |] eqn:Hs.
        + pose proof (proj1 (Hsg w) Hs) as Ho.
          destruct Ho as [Hw | [Hd [_ Hw]]]; [destruct (Hno w Hw) |].
          right; right; split; [exact Hd |]; exists w; split; [reflexivity |].
          split.
          * exact (res_slot_range _ _ _ _ Hres (m, u) Hc n
                     (dp_dirs I (m, u) n Hd) w Hw).
          * exact (proj2 (res_default_sight _ _ _ _ Hres (m, u) Hc n w Hd Hrd Hw)).
        + right; left; split; [| reflexivity].
          destruct (dp I (m, u) n) eqn:Hd; [exfalso | reflexivity].
          destruct (proj2 (res_peer_default _ _ _ _ Hres q Hq a0 m0 u Hi n Hd)
                          Hno)
            as [u' [_ Hu']].
          assert (Ho : Offers I S pi sg q (m, u) n u')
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
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I)
          (coreResolution I S pi sg).
    Proof.
      intros I S pi sg Hres.
      pose proof (res_available _ _ _ _ Hres) as Hsub.
      pose proof (res_slot_closure _ _ _ _ Hres) as Hslot.
      assert (Hreal : forall q, PackageSet.In q S ->
        PackageSet.In q (realPkgs I))
        by (intros q Hq; apply mem_realPkgs; exact (Hsub _ Hq)).
      assert (Hrv : forall p a m u, Installs S pi p (a, m) u ->
                 VSet.In u (realVersions (inst_real I) m)).
      { intros p a m u [HS _]; apply mem_realVersions; exact (proj2 (Hsub _ HS)). }
      assert (Hck : forall p a m u, Installs S pi p (a, m) u ->
                 SourceNameSet.In (a, m) (childKeys I p)).
      { intros p a m u [_ Hpi].
        exact (proj2 (proj2 (res_parent_closure _ _ _ _ Hres _ _ _ _ Hpi))). }
      assert (HcoreG : forall q, PackageSet.In q S ->
                 Reduced.PackageSet.In (embedPkg q) (coreResolution I S pi sg)).
      { intros [k v] Hq; apply mem_coreResolution; left.
        exists k, v; split; [exact Hq | reflexivity]. }
      assert (HcoreI : forall p k u, PackageSet.In p S -> Installs S pi p k u ->
                 Reduced.PackageSet.In
                   (Name.Intermediate (fst p) (snd p) k, Version.Orig u)
                   (coreResolution I S pi sg)).
      { intros [k v] [a m] u Hp Hi; apply mem_coreResolution; right; left.
        exists k, v, a, m, u.
        exact (conj Hp (conj (Hck _ _ _ _ Hi) (conj (Hrv _ _ _ _ Hi)
                                                (conj Hi eq_refl)))). }
      assert (HcoreS : forall c n, PackageSet.In c S ->
                 NSet.In n (peerNames I (base c)) ->
                 Reduced.PackageSet.In (Name.Sight (fst c) (snd c) n, sightVal I S pi sg c n)
                   (coreResolution I S pi sg)).
      { intros [k u] n Hc Hn; apply mem_coreResolution; right; right; left.
        exists k, u, n; exact (conj Hc (conj Hn eq_refl)). }
      assert (HcoreL : forall p a m u n, PackageSet.In p S -> Installs S pi p (a, m) u ->
                 NSet.In n (peerNames I (m, u)) ->
                 Reduced.PackageSet.In (Name.Link (fst p) (snd p) (a, m) u n,
                              linkVal I S pi sg p n)
                   (coreResolution I S pi sg)).
      { intros [k v] a m u n Hp Hi Hn; apply mem_coreResolution.
        right; right; right.
        left; exists k, v, a, m, u, n.
        exact (conj Hp (conj (Hck _ _ _ _ Hi) (conj (Hrv _ _ _ _ Hi)
                                                (conj Hi (conj Hn eq_refl))))). }
      constructor.
      - intros s Hs; apply mem_coreResolution in Hs.
        destruct Hs as
          [[k [v [Hp ->]]] |
           [[pk [pv [a [m [u [Hp [Hm [Hu [Hi ->]]]]]]]]] |
            [[[ca cm] [cv [n [Hc [Ha ->]]]]] |
             [[pk [pv [a [m [u [n [Hp [Hm [Hu [Hi [Ha ->]]]]]]]]]]] |
              [[pk [pv [a [m [Hp [Hm [Hl [Ho ->]]]]]]]] |
               [[pk pv] [a [m [u [d [Hp [Hm [Hu [Hi [Hsl [Ht [e [He ->]]]]]]]]]]]]]]]]]];
          cbn [fst snd] in *; apply Reduced.mem_versions;
            rewrite versions_reduceReal.
        + exact (versions_gran_real I k v).
        + exact (Hreal _ Hp).
        + apply orig_versions_int.
          exact (installs_childCands I S pi sg (pk, pv) a m u Hres Hp Hm Hi).
        + split; [exact (Hreal _ Hp) | exact Hm].
        + exact (sightVal_versions I S pi sg (ca, cm) cv n Hres).
        + split; [exact (Hreal _ Hc) | exact Ha].
        + cbn [versions]; apply mem_linkVers.
          apply mem_peerNames in Ha; destruct Ha as [theta [Hr <-]].
          exists theta; split; [exact Hr | split; [reflexivity |]].
          exact (linkVal_cands I S pi sg (pk, pv) a m u theta Hres Hp Hi Hr).
        + split; [exact (Hreal _ Hp) |].
          split; [exact Hm | split; [exact Hu | exact Ha]].
        + apply versions_int; left; split; [reflexivity | exact Hl].
        + split; [exact (Hreal _ Hp) | exact Hm].
        + cbn [versions]; apply orig_embedVS; exact Hu.
        + cbn [ReducedName].
          destruct (slotOf_dep I _ _ _ Hsl) as [[d0 [Hin ->]] Hdir].
          exists (base (pk, pv)), d0; split; [exact Hin |].
          apply in_descOf; repeat split; assumption.
      - apply mem_coreResolution; left.
        exists (rootKey I), (snd (inst_root I)); split;
          [exact (res_root_mem _ _ _ _ Hres) |].
        unfold embedRoot, rootPkg, embedPkg; reflexivity.
      - intros s Hs n0 vs Hd.
        apply mem_reduceDeps in Hd; destruct Hd as [_ Hd].
        apply mem_coreResolution in Hs.
        destruct Hs as
          [[k [v [Hp ->]]] |
           [[pk [pv [a [m [u [Hp [Hm [Hu [Hi ->]]]]]]]]] |
            [[ck [cv [n [Hc [Ha ->]]]]] |
             [[pk [pv [a [m [u [n [Hp [Hm [Hu [Hi [Ha ->]]]]]]]]]]] |
              [[pk [pv [a [m [Hp [Hm [Hl [Ho ->]]]]]]]] |
               [[pk pv] [a [m [u [d [Hp [Hm [Hu [Hi [Hsl [Ht [e [He ->]]]]]]]]]]]]]]]]]];
          cbn [fst snd] in Hd.
        + rewrite dependees_gran in Hd.
          apply Reduced.DependeeSet.union_spec in Hd; destruct Hd as [Hd | Hd].
          * apply mem_entryEdges in Hd; destruct Hd as [a [Ha He]].
            injection He as -> ->.
            destruct (dp I (k, v) a) eqn:Hdp.
            -- destruct (ownAt I S pi (k, v) (slotKey I (base (k, v)) a))
                 as [w |] eqn:Ho.
               ++ pose proof (ownAt_some _ _ _ _ _ _ Ho) as Hi.
                  exists (Version.Orig w); split.
                  ** apply mem_slotSet; right; exists w; split; [| reflexivity].
                     exact (res_slot_range _ _ _ _ Hres (k, v) Hp a Ha w Hi).
                  ** exact (HcoreI (k, v) _ w Hp Hi).
               ++ exists Version.Bot; split.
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
                     --- exact (f_equal (fun k' => (Name.Intermediate k v k', Version.Bot)) Ek).
            -- destruct (Hslot (k, v) Hp a Ha Hdp) as [w [Hw Hi]].
               exists (Version.Orig w); split;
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
            change (exists x, Reduced.VSet.In x (embedVS (peerCandsAt I (base (k, v)) theta)) /\
                     Reduced.PackageSet.In (Name.Intermediate k v (peerKeyAt I (base (k, v)) theta), x)
                       (coreResolution I S pi sg)).
            rewrite Hbr in Hr, Hact |- *.
            destruct (root_peer_installs I S pi sg theta Hres Hr Hact)
              as [w [Hw Hi]].
            rewrite <- Hq in Hi.
            exists (Version.Orig w); split; [apply orig_embedVS; exact Hw |].
            exact (HcoreI (k, v) _ w Hp Hi).
        + apply dependees_int in Hd.
          destruct Hd as [He | [Hd | [Hd | Hd]]]; [injection He as -> -> | | |].
          * exists (Version.Orig u); split;
              [apply Reduced.VSet.singleton_spec; reflexivity |].
            exact (HcoreG ((a, m), u) (proj1 Hi)).
          * apply mem_linkEdges in Hd; destruct Hd as [theta [Hr He]].
            injection He as -> ->.
            assert (Ha : NSet.In (p_name theta) (peerNames I (m, u)))
              by (apply mem_peerNames; exists theta; split; [exact Hr | reflexivity]).
            exists (linkVal I S pi sg (pk, pv) (p_name theta)); split.
            -- exact (linkVal_cands I S pi sg (pk, pv) a m u theta Hres Hp Hi Hr).
            -- exact (HcoreL (pk, pv) a m u (p_name theta) Hp Hi Ha).
          * apply mem_ownSight in Hd; destruct Hd as [Hdp [Hmk He]].
            injection He as -> ->.
            exists (sightVal I S pi sg (pk, pv) a); split.
            -- unfold sightVal.
               destruct (andb (chains I (pk, pv) a) (readb I S pi (pk, pv) a))
                 eqn:Hcr.
               ++ apply Bool.andb_true_iff in Hcr; destruct Hcr as [_ Hrd].
                  apply (readb_iff I S pi sg _ _ Hres) in Hrd.
                  pose proof (eq_rect _ (fun k => Installs S pi (pk, pv) k u) Hi _ Hmk)
                    as Hi'.
                  destruct (res_default_sight _ _ _ _ Hres (pk, pv) Hp a u Hdp Hrd Hi')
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
            -- exact (HcoreS (pk, pv) a Hp
                        (chains_peerNames _ _ _ (dp_chains _ _ _ Hdp))).
          * apply mem_descEdges in Hd; destruct Hd as [d [e [Hsl [Ht [Hde He]]]]].
            injection He as -> ->.
            exists (Version.Orig u); split; [apply Reduced.VSet.singleton_spec; reflexivity |].
            apply mem_coreResolution; right; right; right; right; right.
            exists (pk, pv), a, m, u, d.
            do 6 (split; [assumption |]); exists e; split; [exact Hde | reflexivity].
        + cbn [dependees] in Hd; destruct (SOhh.empty_in _ Hd).
        + apply dependees_link in Hd; destruct Hd as [He | [Hd | Hd]].
          * injection He as -> ->.
            exists (sightVal I S pi sg ((a, m), u) n); split.
            -- exact (sightVal_link I S pi sg (pk, pv) a m u n Hres Hp Hi Ha).
            -- exact (HcoreS ((a, m), u) n (proj1 Hi) Ha).
          * apply mem_holderEdges in Hd.
            destruct Hd as [[Hch He] | [Hch [Hh [Hxf He]]]].
            -- injection He as -> ->.
               exists (linkVal I S pi sg (pk, pv) n); split;
                 [apply Reduced.VSet.singleton_spec; reflexivity |].
               rewrite <- (sightVal_holder I S pi sg (pk, pv) a m u n Hres Hi Ha Hch).
               apply (HcoreS (pk, pv) n); [exact Hp |].
               unfold chains in Hch; apply Bool.andb_true_iff in Hch.
               apply NSet.mem_spec; exact (proj2 Hch).
            -- injection He as -> ->.
               exists (linkVal I S pi sg (pk, pv) n); split;
                 [apply Reduced.VSet.singleton_spec; reflexivity |].
               unfold linkVal.
               rewrite (showsAt_holds I S pi sg (pk, pv) n Hch Hh).
               destruct (ownAt I S pi (pk, pv) (slotKey I (base (pk, pv)) n))
                 as [w |] eqn:Hs.
               ++ exact (HcoreI (pk, pv) _ w Hp (ownAt_some _ _ _ _ _ _ Hs)).
               ++ destruct (slotKey_dir I (base (pk, pv)) n) as [m' Ek].
                  apply mem_coreResolution; right; right; right; right; left.
                  exists pk, pv, n, m'.
                  split; [exact Hp |]; split.
                  ** rewrite <- Ek; apply slotKey_childKeys, holds_childDirs; [exact Hh |].
                     apply mem_peerNames in Ha; destruct Ha as [theta [Hr <-]].
                     exact (peerDirs_peer I _ theta Hr).
                  ** split; [| split].
                     2: exact (eq_rect _ (fun k => ownAt I S pi (pk, pv) k = None) Hs _ Ek).
                     2: exact (f_equal (fun k => (Name.Intermediate pk pv k, Version.Bot)) Ek).
                     destruct (canBeAbsent I (pk, pv) n) eqn:Hl; [reflexivity |].
                     destruct (holds_installed I S pi sg (pk, pv) n Hres Hp Hh Hl)
                       as [w Hw].
                     rewrite (ownAt_installs I S pi sg _ _ _ Hres Hw) in Hs.
                     discriminate Hs.
          * apply mem_dpEdges in Hd.
            destruct Hd as [Hdp [[w [Hx He]] | [Hx He]]]; injection He as -> ->.
            -- exists Version.Bot; split; [apply Reduced.VSet.singleton_spec; reflexivity |].
               destruct (slotKey_dir I (base ((a, m), u)) n) as [m' Ek].
               apply mem_coreResolution; right; right; right; right; left.
               exists (a, m), u, n, m'.
               split; [exact (proj1 Hi) |].
               split; [rewrite <- Ek; apply slotKey_childKeys, dirs_childDirs, dp_dirs;
                       exact Hdp |].
               split; [unfold canBeAbsent;
                       apply Bool.orb_true_iff; right; exact Hdp |].
               split; [| exact (f_equal (fun k => (Name.Intermediate (a, m) u k, Version.Bot)) Ek)].
               match goal with |- ?x = None => destruct x as [w' |] eqn:Ho end;
                 [exfalso | reflexivity].
               assert (Hw : Shows I S pi sg (pk, pv) n w).
               { apply (showsAt_spec I S pi sg _ _ w Hres); unfold linkVal in Hx.
                 destruct (showsAt I S pi sg (pk, pv) n) as [w0 |];
                   [injection Hx as ->; reflexivity | discriminate Hx]. }
               exact (proj1 (res_peer_default _ _ _ _ Hres (pk, pv) Hp a m u
                               Hi n Hdp)
                        (ex_intro _ w Hw) w'
                        (eq_rect _ (fun k => Installs S pi ((a, m), u) k w')
                           (ownAt_some _ _ _ _ _ _ Ho) _ (eq_sym Ek))).
            -- assert (Hno : forall w, ~ Shows I S pi sg (pk, pv) n w).
               { intros w Hw; apply (showsAt_spec I S pi sg _ _ w Hres) in Hw.
                 unfold linkVal in Hx; rewrite Hw in Hx; discriminate Hx. }
               destruct (proj2 (res_peer_default _ _ _ _ Hres (pk, pv) Hp a m
                                  u Hi n Hdp) Hno)
                 as [u' [Hu' Hi']].
               exists (Version.Orig u'); split;
                 [apply orig_embedVS; exact Hu' |].
               exact (HcoreI ((a, m), u) _ u' (proj1 Hi) Hi').
        + cbn [dependees] in Hd; destruct (SOhh.empty_in _ Hd).
        + cbn [dependees] in Hd; destruct (SOhh.empty_in _ Hd).
      - intros n x1 x2 H1 H2.
        apply mem_coreResolution in H1; apply mem_coreResolution in H2.
        destruct H1 as
          [[k1 [v1 [Hp1 He1]]] |
           [[pk1 [pv1 [a1 [m1 [u1 [Hp1 [Hm1 [Hu1 [Hi1 He1]]]]]]]]] |
            [[ck1 [cv1 [n1 [Hc1 [Ha1 He1]]]]] |
             [[pk1 [pv1 [a1 [m1 [u1 [n1
                [Hp1 [Hm1 [Hu1 [Hi1 [Ha1 He1]]]]]]]]]]] |
              [[pk1 [pv1 [a1 [m1 [Hp1 [Hm1 [Hl1 [Ho1 He1]]]]]]]] |
               [[pk1 pv1] [a1 [m1 [u1 [d1 [Hp1 [Hm1 [Hu1 [Hi1 [Hs1 [Ht1 [e1 [Hd1 He1]]]]]]]]]]]]]]]]]];
        destruct H2 as
          [[k2 [v2 [Hp2 He2]]] |
           [[pk2 [pv2 [a2 [m2 [u2 [Hp2 [Hm2 [Hu2 [Hi2 He2]]]]]]]]] |
            [[ck2 [cv2 [n2 [Hc2 [Ha2 He2]]]]] |
             [[pk2 [pv2 [a2 [m2 [u2 [n2
                [Hp2 [Hm2 [Hu2 [Hi2 [Ha2 He2]]]]]]]]]]] |
              [[pk2 [pv2 [a2 [m2 [Hp2 [Hm2 [Hl2 [Ho2 He2]]]]]]]] |
               [[pk2 pv2] [a2 [m2 [u2 [d2 [Hp2 [Hm2 [Hu2 [Hi2 [Hs2 [Ht2 [e2 [Hd2 He2]]]]]]]]]]]]]]]]]];
          cbn [fst snd] in He1, He2; try congruence.
        + assert (pk1 = pk2) by congruence; assert (pv1 = pv2) by congruence;
            assert (a1 = a2) by congruence; assert (m1 = m2) by congruence; subst.
          rewrite (res_dir_unique _ _ _ _ Hres (pk2, pv2) a2 m2 u1 u2 Hi1 Hi2)
            in He1.
          congruence.
        + assert (pk1 = pk2) by congruence; assert (pv1 = pv2) by congruence;
            assert (a1 = a2) by congruence; assert (m1 = m2) by congruence; subst.
          rewrite (ownAt_installs I S pi sg _ _ _ Hres Hi1) in Ho2; discriminate Ho2.
        + assert (pk1 = pk2) by congruence; assert (pv1 = pv2) by congruence;
            assert (a1 = a2) by congruence; assert (m1 = m2) by congruence; subst.
          rewrite (ownAt_installs I S pi sg _ _ _ Hres Hi2) in Ho1; discriminate Ho1.
        + injection He1 as -> ->; injection He2 as <- <- <- ->.
          rewrite (res_desc_unique _ _ _ _ Hres (pk1, pv1) (pk2, pv2) a1 m1
                     u1 u2 d1 d2 e1 Hp1 Hp2 Hi1 Hi2 Hs1 Hs2 Ht1 Ht2 Hd1 Hd2).
          reflexivity.
    Qed.

    Theorem dependees_reducedNames : forall I p m vs,
        Reduced.PackageSet.In p (reduceReal I) ->
        Reduced.DependeeSet.In (m, vs) (dependees I p) ->
        NameSet.In m (reducedNames I).
    Proof.
      intros I [n x] n' vs Hs Hh; change n' with (fst (n', vs)).
      revert Hh; generalize (n', vs); intros h Hh; pose proof (reduced_reduceReal I n x Hs) as Hn.
      apply Reduced.mem_versions in Hs as Hx.
      rewrite (versions_reduceReal I n Hn) in Hx.
      apply mem_reducedNames.
      destruct n as [k w | [ka km] v [a m] | k v a | [ka km] v [a m] u b | a t s];
        cbn [ReducedName] in Hn.
      - cbn [versions] in Hx.
        apply Reduced.VSet.singleton_spec in Hx; subst x.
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
        apply versions_int in Hx.
        destruct Hx as [[-> _] | [u [Hu ->]]];
          [cbn [dependees] in Hh; destruct (SOhh.empty_in _ Hh) |].
        apply dependees_int in Hh.
        destruct Hh as [-> | [Hh | [Hh | Hh]]].
        + cbn [fst ReducedName]; exact (childCands_real I ((ka, km), v) a m u Hu).
        + apply mem_linkEdges in Hh; destruct Hh as [theta [Hr ->]].
          cbn [fst snd ReducedName].
          split; [exact Hkv | split; [exact Hm | split]].
          * pose proof (childCands_real I ((ka, km), v) a m u Hu) as H.
            apply mem_realPkgs in H; destruct H as [_ H].
            apply mem_realVersions; exact H.
          * apply mem_peerNames; exists theta; split; [exact Hr | reflexivity].
        + apply mem_ownSight in Hh; destruct Hh as [Hdp [_ ->]].
          cbn [fst snd ReducedName]; split; [exact Hkv |].
          exact (chains_peerNames I ((ka, km), v) a (dp_chains _ _ _ Hdp)).
        + apply mem_descEdges in Hh; destruct Hh as [d [e [Hsl [Ht [Hde ->]]]]].
          cbn [fst ReducedName].
          destruct (slotOf_dep I _ _ _ Hsl) as [[d0 [Hin ->]] Hdir].
          exists (base ((ka, km), v)), d0; split; [exact Hin |].
          apply in_descOf; repeat split; assumption.
      - cbn [dependees] in Hh; destruct (SOhh.empty_in _ Hh).
      - destruct Hn as [Hkv [Hm [Hu Ha]]].
        assert (Hmu : PackageSet.In ((a, m), u) (realPkgs I)).
        { apply mem_realPkgs; split; [exact (childKeys_keysOf I _ (a, m) Hm) |].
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
        Reduced.IsResolution (reduceReal I) (reduceDeps I) (embedRoot I) S.
    Proof.
      intros I S Hroot Hreach HrS Hclo Huniq; constructor.
      - intros p Hp; exact (reached_reduceReal I p Hroot (Hreach p Hp)).
      - exact HrS.
      - intros p Hp n vs Hd; apply mem_reduceDeps in Hd.
        exact (Hclo p Hp n vs (proj2 Hd)).
      - exact Huniq.
    Qed.

    Module Lookup.

      Definition repoPreimage (I : Inst) (ns : NSet.t) : RealPackageSet.t :=
        RealPackageSet.filter (fun p => NSet.mem (fst p) ns) (inst_real I).

      Definition subInst (I : Inst) (ns : NSet.t)
          (deps : list (RealPackage.t * Dependency))
          (prs : list (RealPackage.t * PeerDependency))
        : Inst :=
        {| inst_real := repoPreimage I ns
         ; inst_deps := deps
         ; inst_peers := prs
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

      Lemma repo_subInst : forall I ns deps prs n w,
          NSet.In n ns ->
          (RealPackageSet.In (n, w) (inst_real (subInst I ns deps prs)) <->
           RealPackageSet.In (n, w) (inst_real I)).
      Proof.
        intros I ns deps prs n w Hn; cbn [inst_real subInst].
        rewrite mem_repoPreimage; cbn [fst]; split;
          [intros [H _]; exact H | intro H; split; [exact H | exact Hn]].
      Qed.

      Lemma realVersions_subInst : forall I ns deps prs n,
          NSet.In n ns ->
          realVersions (inst_real (subInst I ns deps prs)) n =
          realVersions (inst_real I) n.
      Proof.
        intros I ns deps prs n Hn; apply VSet.ext; intro w.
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

      Lemma mem_peerNames_named : forall I ns deps n p,
          NSet.mem n
            (peerNames (subInst I ns deps (peerDependenciesNamed I n)) p) =
          NSet.mem n (peerNames I p).
      Proof.
        intros I ns deps n p; apply Bool.eq_iff_eq_true.
        rewrite !NSet.mem_spec, !mem_peerNames; cbn [inst_peers subInst].
        unfold peerDependenciesNamed.
        split; intros [theta [Hr Hn]]; exists theta; split; try exact Hn.
        - apply List.filter_In in Hr; exact (proj1 Hr).
        - apply List.filter_In; split;
            [exact Hr | cbn [snd]; apply NEqb.eqb_true_iff; exact Hn].
      Qed.

      Lemma mem_rootPeerDirs_named : forall I ns deps n,
          NSet.mem n
            (rootPeerDirs (subInst I ns deps (peerDependenciesNamed I n))) =
          NSet.mem n (rootPeerDirs I).
      Proof.
        intros I ns deps n; apply Bool.eq_iff_eq_true.
        rewrite !NSet.mem_spec, !mem_rootPeerDirs; cbn [inst_peers subInst].
        unfold peerDependenciesNamed.
        split; intros [q [theta [Hq Hr]]]; exists q, theta; split; try exact Hr.
        - apply List.filter_In in Hq; exact (proj1 Hq).
        - apply List.filter_In; split;
            [exact Hq | apply NEqb.eqb_true_iff; exact (proj2 Hr)].
      Qed.

      Lemma chains_named : forall I ns deps n q,
          chains (subInst I ns deps (peerDependenciesNamed I n)) q n =
          chains I q n.
      Proof.
        intros I ns deps n q; unfold chains.
        change (rootPkg (subInst I ns deps (peerDependenciesNamed I n)))
          with (rootPkg I).
        rewrite mem_peerNames_named; reflexivity.
      Qed.

      Lemma dependenciesOf_agree : forall I ns deps prs p,
          ownedBy p deps = ownedBy p (inst_deps I) ->
          dependenciesOf (subInst I ns deps prs) p = dependenciesOf I p.
      Proof.
        intros I ns deps prs p Hdeps; unfold dependenciesOf, depActive.
        cbn [inst_deps inst_root subInst]; rewrite Hdeps; reflexivity.
      Qed.

      Lemma slotOf_agree : forall I ns deps prs p a,
          ownedBy p deps = ownedBy p (inst_deps I) ->
          slotOf (subInst I ns deps prs) p a = slotOf I p a.
      Proof.
        intros I ns deps prs p a Hdeps; unfold slotOf.
        rewrite (dependenciesOf_agree I ns deps prs p Hdeps); reflexivity.
      Qed.

      Lemma dirs_agree : forall I ns deps prs p,
          ownedBy p deps = ownedBy p (inst_deps I) ->
          dirs (subInst I ns deps prs) p = dirs I p.
      Proof.
        intros I ns deps prs p Hdeps; unfold dirs.
        rewrite (dependenciesOf_agree I ns deps prs p Hdeps); reflexivity.
      Qed.

      Lemma slotKey_agree : forall I ns deps prs p a,
          ownedBy p deps = ownedBy p (inst_deps I) ->
          slotKey (subInst I ns deps prs) p a = slotKey I p a.
      Proof.
        intros I ns deps prs p a Hdeps; unfold slotKey.
        rewrite (slotOf_agree I ns deps prs p a Hdeps); reflexivity.
      Qed.

      Lemma peerNames_agree : forall I ns deps prs p,
          ownedBy p prs = ownedBy p (inst_peers I) ->
          peerNames (subInst I ns deps prs) p = peerNames I p.
      Proof.
        intros I ns deps prs p Hp; unfold peerNames, peerDependenciesAt.
        cbn [inst_peers subInst]; rewrite Hp; reflexivity.
      Qed.

      Lemma chains_agree : forall I ns deps prs q n,
          ownedBy (base q) prs = ownedBy (base q) (inst_peers I) ->
          chains (subInst I ns deps prs) q n = chains I q n.
      Proof.
        intros I ns deps prs q n Hp; unfold chains.
        change (rootPkg (subInst I ns deps prs)) with (rootPkg I).
        rewrite (peerNames_agree I ns deps prs (base q) Hp); reflexivity.
      Qed.

      Lemma holds_agree : forall I ns deps prs q n,
          ownedBy (base q) deps = ownedBy (base q) (inst_deps I) ->
          holds (subInst I ns deps prs) q n = holds I q n.
      Proof.
        intros I ns deps prs q n Hd; unfold holds.
        change (rootPkg (subInst I ns deps prs)) with (rootPkg I).
        rewrite (dirs_agree I ns deps prs (base q) Hd); reflexivity.
      Qed.

      Lemma dp_agree : forall I ns deps prs q n,
          ownedBy (base q) deps = ownedBy (base q) (inst_deps I) ->
          chains (subInst I ns deps prs) q n = chains I q n ->
          dp (subInst I ns deps prs) q n = dp I q n.
      Proof.
        intros I ns deps prs q n Hd Hch; unfold dp.
        rewrite Hch, (dirs_agree I ns deps prs (base q) Hd); reflexivity.
      Qed.

      Lemma canBeAbsent_agree : forall I ns deps prs q n,
          ownedBy (base q) deps = ownedBy (base q) (inst_deps I) ->
          chains (subInst I ns deps prs) q n = chains I q n ->
          canBeAbsent (subInst I ns deps prs) q n = canBeAbsent I q n.
      Proof.
        intros I ns deps prs q n Hd Hch; unfold canBeAbsent.
        change (rootPkg (subInst I ns deps prs)) with (rootPkg I).
        rewrite (dirs_agree I ns deps prs (base q) Hd),
          (dp_agree I ns deps prs q n Hd Hch); reflexivity.
      Qed.

      Lemma slotCands_agree : forall I ns deps prs p,
          ownedBy p deps = ownedBy p (inst_deps I) ->
          (forall d, In d (dependenciesOf I p) -> NSet.In (d_name d) ns) ->
          forall a,
            slotCands (subInst I ns deps prs) p a =
            slotCands I p a.
      Proof.
        intros I ns deps prs p Hdeps Hname a; unfold slotCands.
        rewrite (slotOf_agree I ns deps prs p a Hdeps).
        destruct (slotOf I p a) as [d |] eqn:Hd; [| reflexivity].
        cbn [inst_ovr subInst].
        rewrite realVersions_subInst; [reflexivity |].
        apply Hname; exact (proj1 (findDepL_some _ _ _ Hd)).
      Qed.

      Lemma peerCandsAt_agree : forall I ns deps prs p theta,
          ownedBy p deps = ownedBy p (inst_deps I) ->
          (forall m, slotKey I p (p_name theta) = (p_name theta, m) -> NSet.In m ns) ->
          peerCandsAt (subInst I ns deps prs) p theta = peerCandsAt I p theta.
      Proof.
        intros I ns deps prs p theta Hd Hn; unfold peerCandsAt, peerKeyAt.
        rewrite (slotKey_agree I ns deps prs p (p_name theta) Hd).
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

      Lemma childCands_agree : forall I ns deps prs (q : Package.t) a m,
          ownedBy (base q) deps = ownedBy (base q) (inst_deps I) ->
          (forall d, In d (dependenciesOf I (base q)) ->
             NSet.In (d_name d) ns) ->
          NSet.In m ns ->
          NSet.mem a (rootPeerDirs (subInst I ns deps prs)) =
            NSet.mem a (rootPeerDirs I) ->
          chains (subInst I ns deps prs) q a = chains I q a ->
          childCands (subInst I ns deps prs) q (a, m) =
          childCands I q (a, m).
      Proof.
        intros I ns deps prs q a m Hd Ht Hm Hpa Hch; unfold childCands.
        change (rootPkg (subInst I ns deps prs)) with (rootPkg I).
        rewrite (slotKey_agree I ns deps prs (base q) a Hd).
        rewrite (dirs_agree I ns deps prs (base q) Hd).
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
          versions I (Name.Granular (a, m) w) =
            Reduced.VSet.singleton (Version.Orig w).
      Proof. intros I a m w; reflexivity. Qed.

      Definition intSubInst (I : Inst) (p : RealPackage.t)
          '((a, m) : SourceName.t) : Inst :=
        subInst I (NSet.add m (dependeeNames I p)) (ownDependencies I p)
          (peerDependenciesNamed I a).

      Theorem versions_lookupIntermediate : forall I a m v a' m',
          versions I (Name.Intermediate (a, m) v (a', m')) =
          versions (intSubInst I (m, v) (a', m'))
            (Name.Intermediate (a, m) v (a', m')).
      Proof.
        intros I a m v a' m'; symmetry; cbn [versions]; unfold intSubInst;
          cbn [fst snd].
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

      Lemma versions_intermediate_mono : forall I' I k v m,
          inst_real I' = inst_real I -> inst_deps I' = inst_deps I ->
          inst_ovr I' = inst_ovr I -> inst_root I' = inst_root I ->
          incl (inst_peers I') (inst_peers I) ->
          Reduced.VSet.Subset (versions I' (Name.Intermediate k v m))
            (versions I (Name.Intermediate k v m)).
      Proof.
        intros [repo' deps' prs' ovr' r'] [repo deps prs ovr r] k v [a m]
          HR HD HO Hr HP;
          cbn [inst_real inst_deps inst_ovr inst_root inst_peers] in *;
          subst repo' deps' ovr' r'.
        set (J' := MkInst repo deps prs' ovr r).
        set (J := MkInst repo deps prs ovr r).
        assert (Hch : forall q n, chains J' q n = true -> chains J q n = true).
        { intros q n; unfold chains.
          change (rootPkg J') with (rootPkg J).
          rewrite !Bool.andb_true_iff, !NSet.mem_spec, !mem_peerNames.
          intros [Hq [x [Hx Hn]]]; split; [exact Hq |].
          exists x; split; [exact (HP _ Hx) | exact Hn]. }
        assert (Hrp : forall n, NSet.mem n (rootPeerDirs J') = true ->
                   NSet.mem n (rootPeerDirs J) = true).
        { intro n; rewrite !NSet.mem_spec, !mem_rootPeerDirs.
          intros [q [x [Hx Hx']]]; exists q, x.
          split; [exact (HP _ Hx) | exact Hx']. }
        assert (Hcb : forall q n, canBeAbsent J' q n = true ->
                   canBeAbsent J q n = true).
        { intros q n; unfold canBeAbsent, dp.
          change (rootPkg J') with (rootPkg J); change (dirs J') with (dirs J).
          rewrite !Bool.orb_true_iff, !Bool.andb_true_iff.
          intros [H | [H1 H2]]; [left; exact H |].
          right; split; [exact (Hch _ _ H1) | exact H2]. }
        assert (Hcc : VSet.Subset (childCands J' (k, v) (a, m))
                        (childCands J (k, v) (a, m))).
        { unfold childCands.
          change (slotKey J') with (slotKey J); change (dirs J') with (dirs J).
          change (slotCands J') with (slotCands J).
          change (rootPkg J') with (rootPkg J).
          change (inst_real J') with (inst_real J).
          match goal with |- context [SourceNameEqb.eqb ?x ?y] => destruct (SourceNameEqb.eqb x y) end;
            [| intros x Hx; exact Hx].
          destruct (NSet.mem a (dirs J (base (k, v))));
            [intros x Hx; exact Hx |].
          destruct (chains J' (k, v) a) eqn:E1;
            [intros x Hx; destruct (VSet.empty_spec Hx) |].
          destruct (chains J (k, v) a) eqn:E2.
          - unfold chains in E2; apply Bool.andb_true_iff in E2.
            destruct E2 as [E2 _]; apply Bool.negb_true_iff in E2.
            rewrite E2; intros x Hx; destruct (VSet.empty_spec Hx).
          - destruct (PackageEqb.eqb (k, v) (rootPkg J)); cbn [andb];
              [| intros x Hx; exact Hx].
            destruct (NSet.mem a (rootPeerDirs J')) eqn:E3;
              [rewrite (Hrp _ E3); intros x Hx; exact Hx |].
            intros x Hx; destruct (VSet.empty_spec Hx). }
        intro w; rewrite !versions_int.
        intros [[-> Hb] | [u [Hu ->]]].
        - left; split; [reflexivity | exact (Hcb _ _ Hb)].
        - right; exists u; split; [exact (Hcc _ Hu) | reflexivity].
      Qed.

      Definition sightSubInst (I : Inst) (p_c : RealPackage.t)
          (a : N.t) : Inst :=
        subInst I (NSet.add a (dependeeNames I p_c)) (ownDependencies I p_c)
          (ownPeerDependencies I p_c).

      Lemma sightCandsL_agree : forall I ns deps prs n l,
          NSet.In n ns ->
          sightCandsL (subInst I ns deps prs) n l = sightCandsL I n l.
      Proof.
        intros I ns deps prs n l Ha; induction l as [| theta l IH];
          cbn [sightCandsL]; [reflexivity |].
        unfold plainCands; cbn [inst_ovr subInst].
        rewrite realVersions_subInst, IH; [reflexivity | exact Ha].
      Qed.

      Theorem versions_lookupSight : forall I a m v n,
          versions I (Name.Sight (a, m) v n) =
          versions (sightSubInst I (m, v) n) (Name.Sight (a, m) v n).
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
          versions I (Name.Desc a m s) =
          versions (descSubInst I m) (Name.Desc a m s).
      Proof.
        intros I a m s; symmetry; cbn [versions]; unfold descSubInst.
        rewrite realVersions_subInst; [reflexivity | apply NSet.singleton_spec; reflexivity].
      Qed.

      Lemma linkCands_agree : forall I ns deps prs (q c : Package.t) theta,
          ownedBy (base q) deps = ownedBy (base q) (inst_deps I) ->
          ownedBy (base q) prs = ownedBy (base q) (inst_peers I) ->
          ownedBy (base c) deps = ownedBy (base c) (inst_deps I) ->
          ownedBy (base c) prs = ownedBy (base c) (inst_peers I) ->
          (forall m, slotKey I (base q) (p_name theta) = (p_name theta, m) ->
             NSet.In m ns) ->
          (forall d, In d (dependenciesOf I (base c)) -> NSet.In (d_name d) ns) ->
          linkCands (subInst I ns deps prs) q c theta = linkCands I q c theta.
      Proof.
        intros I ns deps prs q c theta Hd Hp Hdc Hpc Hn Htc.
        unfold linkCands, peerCands, peerOpt; cbv zeta.
        rewrite (chains_agree I ns deps prs q _ Hp),
          (holds_agree I ns deps prs q _ Hd),
          (canBeAbsent_agree I ns deps prs q _ Hd (chains_agree I ns deps prs q _ Hp)),
          (peerCandsAt_agree I ns deps prs (base q) theta Hd Hn),
          (slotCands_agree I ns deps prs (base c) Hdc Htc (p_name theta)),
          (dp_agree I ns deps prs c _ Hdc (chains_agree I ns deps prs c _ Hpc)).
        reflexivity.
      Qed.

      Definition linkSubInst (I : Inst) (p p_c : RealPackage.t)
          (a : N.t) : Inst :=
        subInst I
          (NSet.add a (NSet.union (dependeeNames I p) (dependeeNames I p_c)))
          (twoDeps I p p_c) (twoPeers I p p_c).

      Theorem versions_lookupLink : forall I a m v a' m' u n,
          versions I (Name.Link (a, m) v (a', m') u n) =
          versions (linkSubInst I (m, v) (m', u) n)
            (Name.Link (a, m) v (a', m') u n).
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
              (Name.Intermediate k v (peerKeyAt I' p theta),
               embedVS (peerCandsAt I' p theta)))
            (activePeers I' p p') =
          depsOfL (fun theta =>
              (Name.Intermediate k v (peerKeyAt I p theta),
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
          dependees I (Name.Granular (a, m) v, Version.Orig v) =
          dependees (pkgSubInst I (m, v))
            (Name.Granular (a, m) v, Version.Orig v).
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
        assert (Hpr : forall ns deps,
                   peerDependenciesAt
                     (subInst I ns deps (twoPeers I (m, v) (m', u))) (m', u) =
                   peerDependenciesAt I (m', u))
          by (intros ns deps; unfold peerDependenciesAt; cbn [inst_peers subInst];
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
          dependees I (Name.Intermediate (a, m) v (a', m'), Version.Orig u) =
          dependees (peerSubInst I (m, v) (a', m') u)
            (Name.Intermediate (a, m) v (a', m'), Version.Orig u).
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
          dependees I (Name.Link (a, m) v (a', m') u n, w) =
          dependees (holderSubInst I (m, v) (m', u))
            (Name.Link (a, m) v (a', m') u n, w).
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
          dependees I (Name.Sight (a, m) v n, u) = Reduced.DependeeSet.empty.
      Proof. intros I a m v n u; reflexivity. Qed.

      Theorem dependees_lookupDesc : forall I a m s v,
          dependees I (Name.Desc a m s, v) = Reduced.DependeeSet.empty.
      Proof. intros I a m s v; reflexivity. Qed.

    End Lookup.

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
                    [p [a [m [u [d [_ [_ [_ [_ [_ [_ [e [_ He]]]]]]]]]]]]]]]]]];
          try discriminate He.
        injection He as E1 E2 E3; subst; exact Hp.
      - intro Hp; left; exists k, v; split; [exact Hp | reflexivity].
    Qed.

    Lemma parents_coreResolution : forall I S pi sg,
        IsResolution I S pi sg ->
        parents (coreResolution I S pi sg) = pi.
    Proof.
      intros I S pi sg Hres.
      apply Concurrent.ParentRel.ext; intros [[m u] [k v]].
      rewrite mem_parents, !mem_coreResolution; cbn [fst snd]; split.
      - intros [[[k' [v' [_ He]]] |
                 [[pk [pv [a' [m' [u' [_ [_ [_ [Hi He]]]]]]]]] |
                  [[pk [pv [n [_ [_ He]]]]] |
                   [[pk [pv [a' [m' [u' [n [_ [_ [_ [_ [_ He]]]]]]]]]]] |
                    [[pk [pv [a' [m' [_ [_ [_ [_ He]]]]]]]] |
                     [p [a' [m' [u' [d [_ [_ [_ [_ [_ [_ [e [_ He]]]]]]]]]]]]]]]]]] _];
          try discriminate He.
        cbn [fst snd] in He.
        injection He as E1 E2 E3 E4; subst; exact (proj2 Hi).
      - intro Hcq; destruct m as [a0 m0].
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
              [[k' [v' [a [_ [_ He]]]]] |
               [[k' [v' [a' [m [u [a [_ [_ [_ [_ [_ He]]]]]]]]]]] |
                [[k' [v' [a [m [_ [_ [_ [_ He]]]]]]]] |
                 [p [a [m [u [d [_ [_ [_ [_ [_ [_ [e [_ He]]]]]]]]]]]]]]]]]];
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
          [exact (Reduced.res_version_unique _ _ _ _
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
End Npm.
