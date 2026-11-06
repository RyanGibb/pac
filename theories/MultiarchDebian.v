From Stdlib Require Import MSets.
From PackageCalculus Require Import Prelude Core VersionFormula Debian.

Create HintDb cmp_debma.
Create Rewrite HintDb cmp_debma.

(* An architecture is any name, and enum lists the configured ones, which
   need not be all: an explicit qualifier may name an architecture no
   package has, and nothing then matches it (dpkg's lib/dpkg/depcon.c:80;
   apt's apt-pkg/pkgcachegen.cc:764-780 files an empty package under the
   qualified name).  So enum claims no completeness, and the theorems ask
   that every real package's architecture be configured. *)
Module Type ArchitectureType.
  Include UsualOrderedType.
  Parameter enum : list t.
End ArchitectureType.

Module Type ArchitectureParameter.
  Declare Module Architecture : ArchitectureType.
  Parameter native : Architecture.t.
End ArchitectureParameter.

Module MultiarchDebian (N V : UsualOrderedType)
  (ArchitectureParameter : ArchitectureParameter).
  Module Architecture := ArchitectureParameter.Architecture.

  Inductive ReducedQualifier : Type :=
  | QAArch (alpha : Architecture.t)
  | QAExplicit (alpha : Architecture.t)
  | QAAny
  | QAGroup.

  Module ArchitectureFacts := UOTCompareFacts Architecture.
  #[local] Hint Rewrite ArchitectureFacts.compare_eq_iff : cmp_debma.
  #[local] Hint Extern 1 =>
    cmp_by ArchitectureFacts.compare_antisym : cmp_debma.
  #[local] Hint Extern 1 =>
    cmp_by ArchitectureFacts.compare_lt_trans : cmp_debma.

  Module ReducedQualifierComp <: ComparableType.
    Definition t := ReducedQualifier.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | QAArch a1, QAArch a2 => Architecture.compare a1 a2
      | QAArch _, _ => Lt
      | _, QAArch _ => Gt
      | QAExplicit a1, QAExplicit a2 => Architecture.compare a1 a2
      | QAExplicit _, _ => Lt
      | _, QAExplicit _ => Gt
      | QAAny, QAAny => Eq
      | QAAny, QAGroup => Lt
      | QAGroup, QAAny => Gt
      | QAGroup, QAGroup => Eq
      end.
    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_debma. Qed.
    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_debma. Qed.
    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_debma. Qed.
  End ReducedQualifierComp.
  Module ReducedQualifierOT := UOTFromCompare ReducedQualifierComp.

  Module QualifiedName := PairUOT N ReducedQualifierOT.
  Module NFacts := UOTCompareFacts N.
  Module NameGroup <: NameGroup QualifiedName.
    Definition groupEq '((m, _) : QualifiedName.t) '((n, _) : QualifiedName.t)
        : bool :=
      match N.compare m n with Eq => true | _ => false end.
    Lemma groupEq_refl : forall n, groupEq n n = true.
    Proof.
      intros [n y]; unfold groupEq; cbv beta iota.
      assert (H : N.compare n n = Eq)
        by (apply NFacts.compare_eq_iff; reflexivity).
      rewrite H; reflexivity.
    Qed.
    Lemma groupEq_sym : forall m n, groupEq m n = groupEq n m.
    Proof.
      intros [m y] [n y']; unfold groupEq; cbv beta iota.
      rewrite (NFacts.compare_antisym n m).
      destruct (N.compare n m); reflexivity.
    Qed.
    Lemma groupEq_trans : forall m n o,
        groupEq m n = true -> groupEq n o = true -> groupEq m o = true.
    Proof.
      intros [m y] [n y'] [o y''] H1 H2; unfold groupEq in *;
        cbv beta iota in *.
      destruct (N.compare m n) eqn:E1; try discriminate.
      destruct (N.compare n o) eqn:E2; try discriminate.
      apply NFacts.compare_eq_iff in E1; apply NFacts.compare_eq_iff in E2.
      rewrite E1, E2.
      assert (H : N.compare o o = Eq)
        by (apply NFacts.compare_eq_iff; reflexivity).
      rewrite H; reflexivity.
    Qed.
  End NameGroup.

  Lemma groupEq_iff : forall (m n : N.t) (y y' : ReducedQualifier),
      NameGroup.groupEq (m, y) (n, y') = true <-> m = n.
  Proof.
    intros m n y y'; unfold NameGroup.groupEq; cbv beta iota.
    destruct (N.compare m n) eqn:E.
    - apply NFacts.compare_eq_iff in E; split; intro; congruence.
    - split; intro H; [discriminate |].
      apply NFacts.compare_eq_iff in H; congruence.
    - split; intro H; [discriminate |].
      apply NFacts.compare_eq_iff in H; congruence.
  Qed.

  Module Debian := Debian QualifiedName V NameGroup.

  Module NArchitecture := PairUOT N Architecture.
  Module Source := Core NArchitecture V.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.

  Definition pname (p : Package.t) : N.t := fst (fst p).
  Definition parch (p : Package.t) : Architecture.t := snd (fst p).
  Definition pver (p : Package.t) : V.t := snd p.

  Inductive Class : Type :=
  | No
  | Foreign
  | Same
  | Allowed.

  Module ClassComp <: ComparableType.
    Definition t := Class.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | No, No => Eq | No, _ => Lt | _, No => Gt
      | Foreign, Foreign => Eq | Foreign, _ => Lt | _, Foreign => Gt
      | Same, Same => Eq | Same, _ => Lt | _, Same => Gt
      | Allowed, Allowed => Eq
      end.
    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_debma. Qed.
    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_debma. Qed.
    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_debma. Qed.
  End ClassComp.
  Module ClassOT := UOTFromCompare ClassComp.

  Module ClassElt := PairUOT Package ClassOT.
  Module ClassRel := FSetUOT ClassElt.

  Module ClassRelFibred := FibredRel Package ClassOT ClassElt ClassRel.
  Definition classOf (mu : ClassRel.t) (p : Package.t) : Class :=
    match ClassRel.min_elt (ClassRelFibred.tailFibre mu p) with
    | Some e => snd e
    | None => No
    end.

  Inductive ArchitectureQualifier : Type :=
  | QUnq
  | QAny
  | QExplicit (alpha : Architecture.t).

  Module ArchitectureQualifierComp <: ComparableType.
    Definition t := ArchitectureQualifier.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | QUnq, QUnq => Eq
      | QUnq, _ => Lt
      | _, QUnq => Gt
      | QAny, QAny => Eq
      | QAny, _ => Lt
      | _, QAny => Gt
      | QExplicit a1, QExplicit a2 => Architecture.compare a1 a2
      end.
    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_debma. Qed.
    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_debma. Qed.
    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_debma. Qed.
  End ArchitectureQualifierComp.
  Module ArchitectureQualifierOT := UOTFromCompare ArchitectureQualifierComp.

  Module Atom :=
    TripleUOT N ArchitectureQualifierOT Debian.VersionFormula.VersionFormulaOT.

  Definition aname (a : Atom.t) : N.t := fst a.
  Definition aqual (a : Atom.t) : ArchitectureQualifier := fst (snd a).
  Definition aform (a : Atom.t) : Debian.VersionFormula.Formula := snd (snd a).

  Module AtomSet := FSetUOT Atom.
  Module Clause := ListUOT Atom.
  Definition clauseAtoms (A : Clause.t) : AtomSet.t := AtomSet.ofList A.

  Lemma mem_clauseAtoms : forall A a,
      AtomSet.In a (clauseAtoms A) <-> List.In a A.
  Proof. intros A a; apply AtomSet.mem_ofList. Qed.

  Module DependencyElt := PairUOT Package Clause.
  Module DependencyRel := FSetUOT DependencyElt.

  Module Provided := PairUOT N Debian.ProvidedVersionOT.
  Module ProvidesElt := PairUOT Package Provided.
  Module ProvidesRel := FSetUOT ProvidesElt.

  Module ConflictElt := PairUOT Package Atom.
  Module ConflictRel := FSetUOT ConflictElt.

  Definition UnderlyingMatch (Pi : ProvidesRel.t)
      '(((m, alpha'), u) : Package.t) (n : N.t)
      (phi : Debian.VersionFormula.Formula) : Prop :=
    (m = n /\ Debian.VersionFormula.satisfiesb u phi = true) \/
    (exists v, ProvidesRel.In (((m, alpha'), u), (n, v)) Pi /\
       Debian.vtMatchb v phi = true).

  Definition Match (Pi : ProvidesRel.t) (mu : ClassRel.t)
      (alpha : Architecture.t)
      '((((m, alpha'), u) as q) : Package.t) '((n, (x, phi)) : Atom.t) : Prop :=
    UnderlyingMatch Pi q n phi /\
    match x with
    | QUnq => alpha' = alpha \/ classOf mu q = Foreign
    | QAny => classOf mu q = Allowed
    | QExplicit x' => alpha' = x'
    end.

  Definition ConflictMatch (Pi : ProvidesRel.t) (mu : ClassRel.t)
      '((((m, alpha'), u) as q) : Package.t) '((n, (x, phi)) : Atom.t) : Prop :=
    UnderlyingMatch Pi q n phi /\
    match x with
    | QUnq | QAny => True
    | QExplicit x' => alpha' = x'
    end.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : DependencyRel.t
    ; inst_rec : DependencyRel.t
    ; inst_prov : ProvidesRel.t
    ; inst_conf : ConflictRel.t
    ; inst_cls : ClassRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_dep_closure :
        forall n alpha v, PackageSet.In ((n, alpha), v) S ->
        forall A, DependencyRel.In (((n, alpha), v), A) (inst_deps I) ->
        exists a, List.In a A /\
          exists q, PackageSet.In q S /\
            Match (inst_prov I) (inst_cls I) alpha q a
    ; res_conflict_avoidance :
        forall n alpha v, PackageSet.In ((n, alpha), v) S ->
        forall a, ConflictRel.In (((n, alpha), v), a) (inst_conf I) ->
        ~ exists m alpha' u, PackageSet.In ((m, alpha'), u) S /\ m <> n /\
            ConflictMatch (inst_prov I) (inst_cls I) ((m, alpha'), u) a
    ; res_cross_architecture :
        forall n alpha v alpha' u,
        PackageSet.In ((n, alpha), v) S -> PackageSet.In ((n, alpha'), u) S ->
        alpha <> alpha' ->
        classOf (inst_cls I) ((n, alpha), v) = Same /\
        classOf (inst_cls I) ((n, alpha'), u) = Same /\ v = u
    ; res_version_unique : Source.VersionUnique S }.

  Module Reduction.
    Definition embedPkg (p : Package.t) :
        Debian.VersionFormula.Source.Package.t :=
      ((pname p, QAArch (parch p)), pver p).

    Module SOmr :=
      SetOps Package Debian.VersionFormula.Source.Package PackageSet
      Debian.VersionFormula.Source.PackageSet.
    Definition reduceReal (R : PackageSet.t) :
        Debian.VersionFormula.Source.PackageSet.t :=
      SOmr.map embedPkg R.

    Definition reduceAtom (alpha : Architecture.t) (a : Atom.t) :
        Debian.Atom.t :=
      ((aname a,
        match aqual a with
        | QUnq => QAArch alpha
        | QAny => QAAny
        | QExplicit x => QAExplicit x
        end), aform a).

    Definition reduceClause (alpha : Architecture.t) (A : Clause.t) :
        Debian.Clause.t :=
      List.map (reduceAtom alpha) A.

    Lemma mem_reduceClause : forall alpha A a',
        Debian.AtomSet.In a' (Debian.clauseAtoms (reduceClause alpha A)) <->
        exists a, List.In a A /\ a' = reduceAtom alpha a.
    Proof.
      intros alpha A a'; rewrite Debian.mem_clauseAtoms; unfold reduceClause.
      rewrite List.in_map_iff; split; intros [a [Ha He]]; exists a; auto.
    Qed.

    Module SOdp :=
      SetOps DependencyElt Debian.DependencyElt DependencyRel
      Debian.DependencyRel.
    Definition reduceDeps (D : DependencyRel.t) : Debian.DependencyRel.t :=
      SOdp.map (fun c =>
          (embedPkg (fst c), reduceClause (parch (fst c)) (snd c)))
        D.

    Definition reduceRec (Dopt : DependencyRel.t) : Debian.DependencyRel.t :=
        reduceDeps Dopt.

    Definition declProv (mu : ClassRel.t) (e : ProvidesElt.t) :
        list Debian.ProvidesElt.t :=
      let p := fst e in
      let m := fst (snd e) in
      let v := snd (snd e) in
      (embedPkg p, ((m, QAExplicit (parch p)), v))
        :: match classOf mu p with
           | Foreign =>
               List.map (fun alpha => (embedPkg p, ((m, QAArch alpha), v)))
                 Architecture.enum
           | Allowed =>
               (embedPkg p, ((m, QAAny), v))
                 :: (embedPkg p, ((m, QAArch (parch p)), v)) :: nil
           | _ => (embedPkg p, ((m, QAArch (parch p)), v)) :: nil
           end.

    Definition implProv (mu : ClassRel.t) (p : Package.t) :
        list Debian.ProvidesElt.t :=
      (embedPkg p, ((pname p, QAGroup), Debian.DTVal (pver p)))
        :: (embedPkg p,
            ((pname p, QAExplicit (parch p)), Debian.DTVal (pver p)))
        :: match classOf mu p with
           | Foreign =>
               List.map
                 (fun alpha =>
                    (embedPkg p,
                     ((pname p, QAArch alpha), Debian.DTVal (pver p))))
                 Architecture.enum
           | Allowed =>
               (embedPkg p, ((pname p, QAAny), Debian.DTVal (pver p))) :: nil
           | _ => nil
           end.

    Module SOpv2 :=
      SetOps ProvidesElt Debian.ProvidesElt ProvidesRel Debian.ProvidesRel.
    Module SOppv :=
      SetOps Debian.ProvidesElt Debian.ProvidesElt Debian.ProvidesRel
      Debian.ProvidesRel.
    Module SOrpv :=
      SetOps Package Debian.ProvidesElt PackageSet Debian.ProvidesRel.
    Definition reduceProv (R : PackageSet.t) (Pi : ProvidesRel.t)
        (mu : ClassRel.t) :
        Debian.ProvidesRel.t :=
      Debian.ProvidesRel.union
        (SOpv2.unionMap (fun e => SOppv.ofList (declProv mu e)) Pi)
        (SOrpv.unionMap (fun p => SOppv.ofList (implProv mu p)) R).

    Definition declConf (e : ConflictElt.t) : list Debian.ConflictElt.t :=
      let p := fst e in
      let a := snd e in
      let n := aname a in
      let phi := aform a in
      match aqual a with
      | QUnq | QAny =>
          (embedPkg p, (((n, QAGroup), phi), true))
            :: (embedPkg p, (((n, QAAny), phi), true))
            :: List.map
              (fun alpha => (embedPkg p, (((n, QAArch alpha), phi), true)))
                Architecture.enum
      | QExplicit x => (embedPkg p, (((n, QAExplicit x), phi), true)) :: nil
      end.

    Definition implConf (mu : ClassRel.t) (p : Package.t) :
        Debian.ConflictElt.t :=
      match classOf mu p with
      | Same =>
          (embedPkg p,
             (((pname p, QAGroup),
               Debian.VersionFormula.FCmp OpNe (pver p)), false))
      | _ =>
          (embedPkg p,
            (((pname p, QAGroup), Debian.VersionFormula.FTop), false))
      end.

    Module SOcf :=
      SetOps ConflictElt Debian.ConflictElt ConflictRel Debian.ConflictRel.
    Module SOccf :=
      SetOps Debian.ConflictElt Debian.ConflictElt Debian.ConflictRel
      Debian.ConflictRel.
    Module SOrcf :=
      SetOps Package Debian.ConflictElt PackageSet Debian.ConflictRel.
    Definition reduceConf (R : PackageSet.t) (G : ConflictRel.t)
        (mu : ClassRel.t) :
        Debian.ConflictRel.t :=
      Debian.ConflictRel.union
        (SOcf.unionMap (fun e => SOccf.ofList (declConf e)) G)
        (SOrcf.map (implConf mu) R).

    Definition reduceInst (I : Inst) : Debian.Inst :=
      Debian.MkInst (reduceReal (inst_real I)) (reduceDeps (inst_deps I))
        (reduceRec (inst_rec I))
        (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
        (reduceConf (inst_real I) (inst_conf I) (inst_cls I))
        (embedPkg (inst_root I)).

    Definition tryInvPkg (p : Debian.VersionFormula.Source.Package.t) :
        option Package.t :=
      match p with
      | ((n, QAArch alpha), v) => Some ((n, alpha), v)
      | _ => None
      end.

    Lemma tryInvPkg_embed : forall p, tryInvPkg (embedPkg p) = Some p.
    Proof.
      intros [[n alpha] v]; unfold tryInvPkg, embedPkg, pname, parch, pver;
        cbn [fst snd]; reflexivity.
    Qed.

    Lemma tryInvPkg_some :
        forall (p' : Debian.VersionFormula.Source.Package.t) (p : Package.t),
        tryInvPkg p' = Some p -> embedPkg p = p'.
    Proof.
      intros [[n [alpha | alpha | |]] v] p H; cbn [tryInvPkg] in H;
        try discriminate.
      injection H as <-; unfold embedPkg, pname, parch, pver;
        cbn [fst snd]; reflexivity.
    Qed.

    Module SOpre :=
      SetOps Debian.VersionFormula.Source.Package Package
      Debian.VersionFormula.Source.PackageSet PackageSet.
    Definition multiarchResolution
        (S : Debian.VersionFormula.Source.PackageSet.t) : PackageSet.t :=
      SOpre.filterMap tryInvPkg S.

    Lemma embedPkg_injective : forall p q, embedPkg p = embedPkg q -> p = q.
    Proof. exact (SOpre.emb_injective tryInvPkg embedPkg tryInvPkg_embed). Qed.

    Lemma mem_multiarchResolution : forall S q,
        PackageSet.In q (multiarchResolution S) <->
          Debian.VersionFormula.Source.PackageSet.In (embedPkg q) S.
    Proof.
      unfold multiarchResolution.
      exact (SOpre.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Lemma mem_reduceDeps : forall D y,
        Debian.DependencyRel.In y (reduceDeps D) <->
        exists p A, DependencyRel.In (p, A) D /\
          y = (embedPkg p, reduceClause (parch p) A).
    Proof.
      intros D y; unfold reduceDeps; rewrite SOdp.mem_map.
      split.
      - intros [[p A] [Hc Hy]]; cbn [fst snd] in Hy.
        exists p, A; split; assumption.
      - intros [p [A [Hc ->]]]; exists (p, A); split;
        [exact Hc | reflexivity].
    Qed.

    Lemma mem_reduceProv : forall R Pi mu y,
        Debian.ProvidesRel.In y (reduceProv R Pi mu) <->
        (exists e, ProvidesRel.In e Pi /\ List.In y (declProv mu e)) \/
        (exists p, PackageSet.In p R /\ List.In y (implProv mu p)).
    Proof.
      intros R Pi mu y; unfold reduceProv.
      rewrite Debian.ProvidesRel.union_spec, SOpv2.mem_unionMap,
        SOrpv.mem_unionMap.
      cbn beta; setoid_rewrite SOppv.mem_ofList; reflexivity.
    Qed.

    Lemma mem_reduceConf : forall R G mu y,
        Debian.ConflictRel.In y (reduceConf R G mu) <->
        (exists e, ConflictRel.In e G /\ List.In y (declConf e)) \/
        (exists p, PackageSet.In p R /\ y = implConf mu p).
    Proof.
      intros R G mu y; unfold reduceConf.
      rewrite Debian.ConflictRel.union_spec, SOcf.mem_unionMap, SOrcf.mem_map.
      cbn beta; setoid_rewrite SOccf.mem_ofList; reflexivity.
    Qed.

    Lemma provElt_eq :
        forall (p p' : Package.t) (m m' : N.t) (y y' : ReducedQualifier)
        (v v' : Debian.DTop),
        (embedPkg p, ((m, y), v)) = (embedPkg p', ((m', y'), v')) ->
        p = p' /\ m = m' /\ y = y' /\ v = v'.
    Proof.
      intros p p' m m' y y' v v' H.
      pose proof (f_equal fst H) as Hp; cbn [fst] in Hp.
      pose proof (f_equal (fun e => fst (fst (snd e))) H) as Hm.
      pose proof (f_equal (fun e => snd (fst (snd e))) H) as Hy.
      pose proof (f_equal (fun e => snd (snd e)) H) as Hv.
      cbn [fst snd] in Hm, Hy, Hv.
      exact (conj (embedPkg_injective _ _ Hp) (conj Hm (conj Hy Hv))).
    Qed.

    Lemma in_declProv : forall mu (p : Package.t) (m : N.t) v e,
        List.In e (declProv mu (p, (m, v))) <->
        exists y, e = (embedPkg p, ((m, y), v)) /\
          match y with
          | QAArch alpha =>
              (classOf mu p <> Foreign /\ parch p = alpha) \/
              (classOf mu p = Foreign /\ List.In alpha Architecture.enum)
          | QAExplicit alpha => parch p = alpha
          | QAAny => classOf mu p = Allowed
          | QAGroup => False
          end.
    Proof.
      intros mu p m v e; unfold declProv; cbn [fst snd].
      split.
      - intros [<- | H].
        + exists (QAExplicit (parch p)); split; reflexivity.
        + destruct (classOf mu p) eqn:Hc.
          * destruct H as [<- | []].
            exists (QAArch (parch p)); split;
              [reflexivity | left; split; [discriminate | reflexivity]].
          * apply in_map_iff in H; destruct H as [alpha [<- Ha]].
            exists (QAArch alpha); split;
              [reflexivity | right; split; [reflexivity | exact Ha]].
          * destruct H as [<- | []].
            exists (QAArch (parch p)); split;
              [reflexivity | left; split; [discriminate | reflexivity]].
          * destruct H as [<- | [<- | []]].
            -- exists QAAny; split; [reflexivity | reflexivity].
            -- exists (QAArch (parch p)); split;
                 [reflexivity | left; split; [discriminate | reflexivity]].
      - intros [y [-> Hy]].
        destruct y as [alpha | alpha | |].
        + right.
          destruct (classOf mu p) eqn:Hc.
          * destruct Hy as [[_ <-] | [Hf _]]; [left; reflexivity | discriminate].
          * destruct Hy as [[Hf _] | [_ Ha]]; [congruence |].
            apply in_map_iff; exists alpha; split; [reflexivity | exact Ha].
          * destruct Hy as [[_ <-] | [Hf _]]; [left; reflexivity | discriminate].
          * destruct Hy as [[_ <-] | [Hf _]];
              [right; left; reflexivity | discriminate].
        + left; rewrite Hy; reflexivity.
        + right; rewrite Hy; left; reflexivity.
        + contradiction.
    Qed.

    Lemma in_implProv : forall mu (p : Package.t) e,
        List.In e (implProv mu p) <->
        exists y, e = (embedPkg p, ((pname p, y), Debian.DTVal (pver p))) /\
          match y with
          | QAArch alpha =>
              classOf mu p = Foreign /\ List.In alpha Architecture.enum
          | QAExplicit alpha => parch p = alpha
          | QAAny => classOf mu p = Allowed
          | QAGroup => True
          end.
    Proof.
      intros mu p e; unfold implProv.
      split.
      - intros [<- | [<- | H]].
        + exists QAGroup; split; [reflexivity | exact I].
        + exists (QAExplicit (parch p)); split; reflexivity.
        + destruct (classOf mu p) eqn:Hc; cbn [List.In] in H; try contradiction.
          * apply in_map_iff in H; destruct H as [alpha [<- Ha]].
            exists (QAArch alpha); split;
              [reflexivity | split; [reflexivity | exact Ha]].
          * destruct H as [<- | []].
            exists QAAny; split; [reflexivity | reflexivity].
      - intros [y [-> Hy]].
        destruct y as [alpha | alpha | |].
        + destruct Hy as [Hf Ha]; right; right; rewrite Hf.
          apply in_map_iff; exists alpha; split; [reflexivity | exact Ha].
        + right; left; rewrite Hy; reflexivity.
        + right; right; rewrite Hy; left; reflexivity.
        + left; reflexivity.
    Qed.

    Lemma debMatch_char : forall R Pi mu q n y phi,
        PackageSet.In q R ->
        match y with
        | QAArch alpha => List.In alpha Architecture.enum
        | _ => True
        end ->
        (Debian.Match (reduceProv R Pi mu) (embedPkg q) ((n, y), phi) <->
         match y with
         | QAArch alpha =>
             UnderlyingMatch Pi q n phi /\
             (parch q = alpha \/ classOf mu q = Foreign)
         | QAExplicit alpha => UnderlyingMatch Pi q n phi /\ parch q = alpha
         | QAAny => UnderlyingMatch Pi q n phi /\ classOf mu q = Allowed
         | QAGroup => pname q = n /\
             Debian.VersionFormula.satisfiesb (pver q) phi = true
         end).
    Proof.
      intros R Pi mu [[m alpha'] u] n y phi HqR Henum;
        set (q := ((m, alpha'), u)) in *.
      unfold Debian.Match; cbn [Debian.aname Debian.aform fst snd].
      split.
      - intros [[He Hv] | [v [Hin Hvt]]].
        + unfold embedPkg in He, Hv; cbn [fst snd] in He, Hv.
          injection He as <- <-.
          split; [left; split; [reflexivity | exact Hv] | left; reflexivity].
        + rewrite mem_reduceProv in Hin.
          destruct Hin as [[[p0 [m0 v0]] [HePi Hl]] | [p0 [Hp0 Hl]]].
          * apply in_declProv in Hl; destruct Hl as [y' [Heq Hy']].
            destruct (provElt_eq _ _ _ _ _ _ _ _ Heq) as [<- [<- [<- <-]]].
            destruct y as [alpha | alpha | |];
              try (split; [right; exists v; split; assumption | exact Hy']);
              try contradiction.
            split; [right; exists v; split; assumption |].
            destruct Hy' as [[_ Ha] | [Hf _]]; [left; exact Ha | right; exact Hf].
          * apply in_implProv in Hl; destruct Hl as [y' [Heq Hy']].
            destruct (provElt_eq _ _ _ _ _ _ _ _ Heq) as [<- [-> [<- ->]]].
            destruct y as [alpha | alpha | |];
              [ split;
                [ left; split; [reflexivity | exact Hvt]
                | right; exact (proj1 Hy') ]
              | split; [left; split; [reflexivity | exact Hvt] | exact Hy']
              | split; [left; split; [reflexivity | exact Hvt] | exact Hy']
              | split; [reflexivity | exact Hvt] ].
      - destruct y as [alpha | alpha | |].
        + intros [HB Harch].
          destruct HB as [[Hn Hv] | [v [HPi Hvt]]].
          * destruct Harch as [Halpha | Hf].
            -- subst n alpha; left; split; [reflexivity | exact Hv].
            -- subst n; right; exists (Debian.DTVal (pver q)); split;
                 [| exact Hv].
               rewrite mem_reduceProv; right; exists q; split; [exact HqR |].
               apply in_implProv; exists (QAArch alpha); split;
                 [reflexivity | split; [exact Hf | exact Henum]].
          * right; exists v; split; [| exact Hvt].
            rewrite mem_reduceProv; left; exists (q, (n, v)); split;
              [exact HPi |].
            apply in_declProv; exists (QAArch alpha); split; [reflexivity |].
            destruct (classOf mu q) eqn:Hc;
              first
                [ right; split; [reflexivity | exact Henum]
                | left; split;
                  [ discriminate
                  | destruct Harch as [Ha | Hf]; [exact Ha | congruence] ] ].
        + intros [HB Halpha]; subst alpha.
          destruct HB as [[Hn Hv] | [v [HPi Hvt]]].
          * subst n; right; exists (Debian.DTVal (pver q)); split; [| exact Hv].
            rewrite mem_reduceProv; right; exists q; split; [exact HqR |].
            apply in_implProv; exists (QAExplicit (parch q));
              split; reflexivity.
          * right; exists v; split; [| exact Hvt].
            rewrite mem_reduceProv; left; exists (q, (n, v)); split;
              [exact HPi |].
            apply in_declProv; exists (QAExplicit (parch q)); split;
              reflexivity.
        + intros [HB Hall].
          destruct HB as [[Hn Hv] | [v [HPi Hvt]]].
          * subst n; right; exists (Debian.DTVal (pver q)); split; [| exact Hv].
            rewrite mem_reduceProv; right; exists q; split; [exact HqR |].
            apply in_implProv; exists QAAny; split;
              [reflexivity | exact Hall].
          * right; exists v; split; [| exact Hvt].
            rewrite mem_reduceProv; left; exists (q, (n, v)); split;
              [exact HPi |].
            apply in_declProv; exists QAAny; split;
              [reflexivity | exact Hall].
        + intros [Hn Hv]; subst n.
          right; exists (Debian.DTVal (pver q)); split; [| exact Hv].
          rewrite mem_reduceProv; right; exists q; split; [exact HqR |].
          apply in_implProv; exists QAGroup; split; [reflexivity | exact I].
    Qed.

    Lemma match_transfer : forall R Pi mu alpha a q,
        PackageSet.In q R -> List.In alpha Architecture.enum ->
        (Match Pi mu alpha q a <->
         Debian.Match (reduceProv R Pi mu) (embedPkg q) (reduceAtom alpha a)).
    Proof.
      intros R Pi mu alpha [n [x phi]] [[m alpha'] u] HqR Ha.
      unfold Match, reduceAtom; cbn [aname aqual aform fst snd].
      set (q := ((m, alpha'), u)) in *.
      destruct x as [ | | x].
      - exact (iff_sym
          (debMatch_char R Pi mu q n (QAArch alpha) phi HqR Ha)).
      - exact (iff_sym
          (debMatch_char R Pi mu q n QAAny phi HqR I)).
      - exact (iff_sym
          (debMatch_char R Pi mu q n (QAExplicit x) phi HqR I)).
    Qed.

    Lemma conf_transfer : forall R Pi mu (p : Package.t) a q,
        PackageSet.In q R -> List.In (parch q) Architecture.enum ->
        ((exists q' a' e, List.In (q', (a', e)) (declConf (p, a)) /\
            Debian.Match (reduceProv R Pi mu) (embedPkg q) a') <->
         ConflictMatch Pi mu q a).
    Proof.
      intros R Pi mu p [n [x phi]] [[m alpha'] u] HqR Hq.
      enough (Hunq :
          (exists q' a' e,
             List.In (q', (a', e)) (declConf (p, (n, (QUnq, phi)))) /\
             Debian.Match (reduceProv R Pi mu) (embedPkg ((m, alpha'), u)) a')
          <-> ConflictMatch Pi mu ((m, alpha'), u) (n, (QUnq, phi))).
      { destruct x as [ | | x]; [exact Hunq | exact Hunq |].
        unfold ConflictMatch, declConf; cbn [fst snd aname aqual aform].
        set (q := ((m, alpha'), u)) in *.
        split.
        + intros [q' [a' [e [Hce HM]]]].
          destruct Hce as [E | []].
          injection E as _ <- _.
          exact (proj1 (debMatch_char R Pi mu q n (QAExplicit x)
                          phi HqR I) HM).
        + intros H.
          exists (embedPkg p), ((n, QAExplicit x), phi), true.
          split; [left; reflexivity |].
          exact (proj2 (debMatch_char R Pi mu q n (QAExplicit x)
                          phi HqR I) H). }
      unfold ConflictMatch, declConf; cbn [fst snd aname aqual aform].
      set (q := ((m, alpha'), u)) in *.
      split.
      - intros [q' [a' [e [Hce HM]]]].
        split; [| exact I].
        destruct Hce as [E | [E | Hce]].
        + injection E as _ <- _.
          destruct (proj1 (debMatch_char R Pi mu q n QAGroup
                             phi HqR I) HM) as [Hn Hv].
          left; split; assumption.
        + injection E as _ <- _.
          exact (proj1 (proj1 (debMatch_char R Pi mu q n QAAny
                                 phi HqR I) HM)).
        + apply in_map_iff in Hce; destruct Hce as [alpha [E Halpha]].
          injection E as _ <- _.
          exact (proj1 (proj1 (debMatch_char R Pi mu q n (QAArch alpha)
                                 phi HqR Halpha) HM)).
      - intros [HB _].
        destruct HB as [[Hn Hv] | [v [HPi Hvt]]].
        + exists (embedPkg p), ((n, QAGroup), phi), true.
          split; [left; reflexivity |].
          apply (proj2 (debMatch_char R Pi mu q n QAGroup
                          phi HqR I)).
          split; assumption.
        + exists (embedPkg p), ((n, QAArch (parch q)), phi), true.
          split.
          * right; right; apply in_map_iff.
            exists (parch q); split; [reflexivity | exact Hq].
          * apply (proj2 (debMatch_char R Pi mu q n
                            (QAArch (parch q)) phi HqR Hq)).
            split; [right; exists v; split; assumption | left; reflexivity].
    Qed.

    Lemma impl_conf_transfer : forall R Pi mu (p q : Package.t),
        PackageSet.In q R ->
        (Debian.Match (reduceProv R Pi mu) (embedPkg q)
           (fst (snd (implConf mu p))) <->
         (pname q = pname p /\
          match classOf mu p with
          | Same => pver q <> pver p
          | _ => True
          end)).
    Proof.
      pose proof Debian.VersionFormula.cmpOpEval_ne_iff as Hne.
      intros R Pi mu p q HqR.
      unfold implConf.
      destruct (classOf mu p) eqn:Hcls; cbn [fst snd].
      - split.
        + intro HM.
          destruct (proj1 (debMatch_char R Pi mu q (pname p) QAGroup
                             Debian.VersionFormula.FTop HqR I) HM) as [Hn _].
          split; [exact Hn | exact I].
        + intros [Hn _].
          apply (proj2 (debMatch_char R Pi mu q (pname p) QAGroup
                          Debian.VersionFormula.FTop HqR I)).
          split; [exact Hn | reflexivity].
      - split.
        + intro HM.
          destruct (proj1 (debMatch_char R Pi mu q (pname p) QAGroup
                             Debian.VersionFormula.FTop HqR I) HM) as [Hn _].
          split; [exact Hn | exact I].
        + intros [Hn _].
          apply (proj2 (debMatch_char R Pi mu q (pname p) QAGroup
                          Debian.VersionFormula.FTop HqR I)).
          split; [exact Hn | reflexivity].
      - split.
        + intro HM.
          destruct (proj1 (debMatch_char R Pi mu q (pname p) QAGroup
                             (Debian.VersionFormula.FCmp OpNe (pver p)) HqR I)
                               HM) as [Hn Hv].
          split; [exact Hn | exact (proj1 (Hne _ _) Hv)].
        + intros [Hn Hv].
          apply (proj2 (debMatch_char R Pi mu q (pname p) QAGroup
                          (Debian.VersionFormula.FCmp OpNe (pver p)) HqR I)).
          split; [exact Hn | exact (proj2 (Hne _ _) Hv)].
      - split.
        + intro HM.
          destruct (proj1 (debMatch_char R Pi mu q (pname p) QAGroup
                             Debian.VersionFormula.FTop HqR I) HM) as [Hn _].
          split; [exact Hn | exact I].
        + intros [Hn _].
          apply (proj2 (debMatch_char R Pi mu q (pname p) QAGroup
                          Debian.VersionFormula.FTop HqR I)).
          split; [exact Hn | reflexivity].
    Qed.

    Lemma declConf_pkg : forall p a p' a' e,
        List.In (p', (a', e)) (declConf (p, a)) -> p' = embedPkg p.
    Proof.
      intros p a p' a' e H; unfold declConf in H; cbn [fst snd] in H.
      destruct (aqual a) as [ | | x]; simpl in H;
        repeat (destruct H as [E | H]; [congruence |]);
        try contradiction;
        apply in_map_iff in H; destruct H as [alpha [E _]]; congruence.
    Qed.

    Lemma declConf_flag : forall p a p' a' e,
        List.In (p', (a', e)) (declConf (p, a)) -> e = true.
    Proof.
      intros p a p' a' e H; unfold declConf in H; cbn [fst snd] in H.
      destruct (aqual a) as [ | | x]; simpl in H;
        repeat (destruct H as [E | H]; [congruence |]);
        try contradiction;
        apply in_map_iff in H; destruct H as [alpha [E _]]; congruence.
    Qed.

    Lemma declConf_name : forall (p : Package.t) (a : Atom.t)
        (p' : Debian.VersionFormula.Source.Package.t)
          (m : N.t) (y : ReducedQualifier) phi (e : bool),
        List.In (p', (((m, y), phi), e)) (declConf (p, a)) ->
        m = aname a.
    Proof.
      intros p a p' m y phi e H; unfold declConf in H; cbn [fst snd] in H.
      destruct (aqual a) as [ | | x]; simpl in H;
        repeat (destruct H as [E | H];
                [injection E as _ E2 _; rewrite <- E2; reflexivity |]);
        try contradiction;
        apply in_map_iff in H; destruct H as [alpha [E _]];
        injection E as _ E2 _; rewrite <- E2; reflexivity.
    Qed.

    Lemma implConf_atomName : forall mu (p : Package.t),
        fst (fst (snd (implConf mu p))) = (pname p, QAGroup).
    Proof.
      intros mu p; unfold implConf; destruct (classOf mu p); reflexivity.
    Qed.

    Lemma implConf_pkg : forall mu p,
        implConf mu p = (embedPkg p, snd (implConf mu p)).
    Proof.
      intros mu p; unfold implConf; destruct (classOf mu p); reflexivity.
    Qed.

    Lemma implConf_flag : forall mu p,
        implConf mu p = (embedPkg p, (fst (snd (implConf mu p)), false)).
    Proof.
      intros mu p; unfold implConf; destruct (classOf mu p); reflexivity.
    Qed.

    Theorem multiarch_debian_soundness : forall I S,
        (forall p, PackageSet.In p (inst_real I) ->
           List.In (parch p) Architecture.enum) ->
        Debian.IsResolution (reduceInst I) S ->
        IsResolution I (multiarchResolution S).
    Proof.
      intros [R D Dopt Pi G mu r] S Henum HT; cbn [inst_real] in Henum.
      destruct HT as [Hsub Hroot Hcc Hca Hvu].
      cbn [reduceInst Debian.inst_real Debian.inst_deps Debian.inst_prov
        Debian.inst_conf
           Debian.inst_root inst_real inst_deps inst_prov inst_conf inst_cls
           inst_root] in Hsub, Hroot, Hcc, Hca.
      assert (HinR : forall q,
                 PackageSet.In q (multiarchResolution S) -> PackageSet.In q R).
      { intros q Hq.
        rewrite mem_multiarchResolution in Hq.
        apply Hsub in Hq; unfold reduceReal in Hq.
        exact (proj1 (SOmr.mem_map_inj _ _ _ embedPkg_injective) Hq). }
      constructor; cbn [inst_real inst_deps inst_conf inst_prov inst_cls
                        inst_root].
      - exact HinR.
      - rewrite mem_multiarchResolution; exact Hroot.
      - intros n alpha v HpS A HA; set (p := ((n, alpha), v)) in *.
        pose proof HpS as HpT; rewrite mem_multiarchResolution in HpT.
        assert (Hd :
          Debian.DependencyRel.In (embedPkg p, reduceClause (parch p) A)
                       (reduceDeps D)).
        { rewrite mem_reduceDeps; exists p, A; split;
            [exact HA | reflexivity]. }
        destruct (Hcc (embedPkg p) HpT _ Hd) as [a' [Ha' [q' [Hq'S Hq'M]]]].
        unfold reduceClause in Ha'; apply List.in_map_iff in Ha';
          destruct Ha' as [a [Hae Hat]]; subst a'.
        pose proof (Hsub _ Hq'S) as Hq'R.
        unfold reduceReal in *; rewrite SOmr.mem_map in Hq'R; destruct Hq'R as [q [HqR Hqe]]; subst q'.
        exists a; split; [exact Hat |].
        exists q; split.
        + rewrite mem_multiarchResolution; exact Hq'S.
        + exact (proj2 (match_transfer R Pi mu (parch p) a q HqR
                          (Henum p (HinR p HpS))) Hq'M).
      - intros n alpha v HpS a HG [m [alpha' [u [HqS [Hqp HCM]]]]].
        set (p := ((n, alpha), v)) in *; set (q := ((m, alpha'), u)) in *.
        pose proof HpS as HpT; rewrite mem_multiarchResolution in HpT.
        pose proof (HinR q HqS) as HqR.
        destruct (proj2 (conf_transfer R Pi mu p a q HqR (Henum q HqR)) HCM)
          as [p' [a' [e [Hce HM]]]].
        pose proof (declConf_pkg p a p' a' e Hce) as Hf; subst p'.
        pose proof (declConf_flag p a (embedPkg p) a' e Hce) as He;
          subst e.
        assert (HceG : Debian.ConflictRel.In (embedPkg p, (a', true)) (reduceConf R G mu)).
        { rewrite mem_reduceConf; left; exists (p, a); split;
            [exact HG | exact Hce]. }
        apply (Hca (pname p, QAArch (parch p)) (pver p) HpT a' true HceG).
        exists (pname q, QAArch (parch q)), (pver q); split;
          [ rewrite mem_multiarchResolution in HqS; exact HqS
          | split;
            [ intro E; apply Hqp; injection E; intros; assumption
            | split;
              [ intros _; apply Bool.not_true_is_false; intro Eg;
                apply Hqp;
                exact (proj1 (groupEq_iff (pname q) (pname p)
                                (QAArch (parch q)) (QAArch (parch p))) Eg)
              | exact HM ] ] ].
      - intros n alpha v alpha' u HpS HqS Harch.
        set (p := ((n, alpha), v)) in *; set (q := ((n, alpha'), u)) in *.
        assert (Hname : pname p = pname q) by reflexivity.
        pose proof (HinR p HpS) as HpR; pose proof (HinR q HqS) as HqR.
        pose proof HpS as HpT; rewrite mem_multiarchResolution in HpT.
        pose proof HqS as HqT; rewrite mem_multiarchResolution in HqT.
        assert (Hpq : embedPkg q <> embedPkg p).
        { intro E; apply Harch; unfold embedPkg, p, q in E; cbn in E;
            injection E; intros; congruence. }
        assert (HinCp : Debian.ConflictRel.In
                          (embedPkg p, (fst (snd (implConf mu p)), false))
                          (reduceConf R G mu)).
        { rewrite mem_reduceConf; right; exists p; split;
            [exact HpR | symmetry; apply implConf_flag]. }
        assert (HinCq : Debian.ConflictRel.In
                          (embedPkg q, (fst (snd (implConf mu q)), false))
                          (reduceConf R G mu)).
        { rewrite mem_reduceConf; right; exists q; split;
            [exact HqR | symmetry; apply implConf_flag]. }
        assert (HclsP : classOf mu p = Same).
        { destruct (classOf mu p) eqn:Hc; try reflexivity; exfalso;
            apply (Hca (pname p, QAArch (parch p)) (pver p) HpT _ _ HinCp);
            exists (pname q, QAArch (parch q)), (pver q);
            (split;
             [ exact HqT
             | split;
               [ exact Hpq
               | split;
                 [ intro He; discriminate He
                 | apply (proj2 (impl_conf_transfer R Pi mu p q HqR));
                   rewrite Hc; split;
                     [symmetry; exact Hname | exact I] ] ] ]). }
        assert (HclsQ : classOf mu q = Same).
        { destruct (classOf mu q) eqn:Hc; try reflexivity; exfalso;
            apply (Hca (pname q, QAArch (parch q)) (pver q) HqT _ _ HinCq);
            exists (pname p, QAArch (parch p)), (pver p);
            (split;
             [ exact HpT
             | split;
               [ intro E; apply Hpq; symmetry; exact E
               | split;
                 [ intro He; discriminate He
                 | apply (proj2 (impl_conf_transfer R Pi mu q p HpR));
                   rewrite Hc; split; [exact Hname | exact I] ] ] ]). }
        destruct (V.eq_dec (pver p) (pver q)) as [Hv | Hv].
        + split; [exact HclsP | split; [exact HclsQ | exact Hv]].
        + exfalso.
          apply (Hca (pname p, QAArch (parch p)) (pver p) HpT _ _ HinCp).
          exists (pname q, QAArch (parch q)), (pver q); split;
            [ exact HqT
            | split;
              [ exact Hpq
              | split;
                [ intro He; discriminate He
                | apply (proj2 (impl_conf_transfer R Pi mu p q HqR));
                  rewrite HclsP; split;
                  [ symmetry; exact Hname
                  | intro E; apply Hv; symmetry; exact E ] ] ] ].
      - intros n v v' Hv Hv'.
        rewrite mem_multiarchResolution in Hv, Hv'.
        destruct n as [n alpha].
        exact (Hvu (n, QAArch alpha) v v' Hv Hv').
    Qed.

    Definition coreResolution (S : PackageSet.t) :
        Debian.VersionFormula.Source.PackageSet.t :=
      reduceReal S.

    Theorem multiarch_debian_completeness : forall I S,
        (forall p, PackageSet.In p (inst_real I) ->
           List.In (parch p) Architecture.enum) ->
        IsResolution I S ->
        Debian.IsResolution (reduceInst I) (coreResolution S).
    Proof.
      unfold coreResolution.
      intros [R D Dopt Pi G mu r] S Henum HS; cbn [inst_real] in Henum.
      destruct HS as [HSsub HSroot HScc HSca HSci HSvu].
      cbn [inst_real inst_deps inst_prov inst_conf inst_cls inst_root]
        in HSsub, HSroot, HScc, HSca, HSci.
      constructor;
        cbn [reduceInst Debian.inst_real Debian.inst_deps Debian.inst_prov
          Debian.inst_conf
             Debian.inst_root inst_real inst_deps inst_prov inst_conf inst_cls
             inst_root].
      - exact (SOmr.map_mono _ _ _ _ HSsub (fun _ => eq_refl)).
      - unfold reduceReal; apply (SOmr.mem_map_inj _ _ _ embedPkg_injective).
        exact HSroot.
      - intros p' Hp'T A' HA'.
        unfold reduceReal in *; rewrite SOmr.mem_map in Hp'T; destruct Hp'T as [p [HpS Hpe]]; subst p'.
        rewrite mem_reduceDeps in HA'.
        destruct HA' as [p0 [A [HD Heq]]].
        pose proof (f_equal fst Heq) as Hp2;
          pose proof (f_equal snd Heq) as HA2;
          cbn [fst snd] in Hp2, HA2.
        apply embedPkg_injective in Hp2; subst p0 A'.
        destruct p as [[n alpha] v]; set (p := ((n, alpha), v)) in *.
        destruct (HScc n alpha v HpS A HD) as [a [Hat [q [HqS HqM]]]].
        exists (reduceAtom (parch p) a); split.
        { apply List.in_map; exact Hat. }
        exists (embedPkg q); split.
        { unfold reduceReal; apply (SOmr.mem_map_inj _ _ _ embedPkg_injective).
          exact HqS. }
        exact (proj1 (match_transfer R Pi mu (parch p) a q (HSsub q HqS)
                        (Henum p (HSsub p HpS))) HqM).
      - intros n' v' Hp'T a' e' HaG [m' [u' [Hq'T [Hne [He' HM]]]]].
        unfold reduceReal in *; rewrite SOmr.mem_map in Hp'T; destruct Hp'T as [p1 [Hp1S Hp1e]].
        unfold reduceReal in *; rewrite SOmr.mem_map in Hq'T.
        destruct Hq'T as [q [HqS Hqe]].
        injection Hqe as -> ->.
        set (p' := (n', v')) in *.
        change ((pname q, QAArch (parch q), pver q) <> p') in Hne.
        change (Debian.Match (reduceProv R Pi mu) (embedPkg q) a') in HM.
        change (e' = true ->
          NameGroup.groupEq (fst (embedPkg q)) (fst p') = false)
          in He'.
        clearbody p'.
        rewrite mem_reduceConf in HaG.
        destruct HaG as [[e [HG Hce]] | [p0 [Hp0R Heq]]].
        + destruct e as [p0 a].
          pose proof (declConf_pkg p0 a p' a' e' Hce) as Hf.
          rewrite Hp1e in Hf; apply embedPkg_injective in Hf; subst p1.
          subst p'.
          pose proof (declConf_flag p0 a (embedPkg p0) a' e' Hce) as He'';
            subst e'.
          assert (Hnp : pname q <> pname p0).
          { intro En.
            specialize (He' eq_refl).
            unfold embedPkg in He'; cbn [fst] in He'.
            rewrite (proj2 (groupEq_iff (pname q) (pname p0)
                              (QAArch (parch q)) (QAArch (parch p0))) En)
              in He'.
            discriminate. }
          destruct p0 as [[n alpha] v]; set (p0 := ((n, alpha), v)) in *.
          apply (HSca n alpha v Hp1S a HG).
          destruct q as [[m alpha'] u]; set (q := ((m, alpha'), u)) in *.
          exists m, alpha', u; split;
            [ exact HqS
            | split;
              [ exact Hnp
              | apply (proj1 (conf_transfer R Pi mu p0 a q (HSsub q HqS)
                               (Henum q (HSsub q HqS))));
                exists (embedPkg p0), a', true; split;
                [exact Hce | exact HM] ] ].
        + rewrite implConf_pkg in Heq.
          pose proof (f_equal fst Heq) as Hf;
            pose proof (f_equal snd Heq) as Hs;
            cbn [fst snd] in Hf, Hs.
          rewrite Hp1e in Hf; apply embedPkg_injective in Hf; subst p1.
          subst p'.
          pose proof (f_equal fst Hs) as Ha; cbn [fst] in Ha; subst a'.
          pose proof (HSsub q HqS) as HqR.
          destruct (proj1 (impl_conf_transfer R Pi mu p0 q HqR) HM)
            as [Hnm Hcm].
          assert (Hqp : q <> p0).
          { intro E; apply Hne; rewrite E; reflexivity. }
          destruct p0 as [[n alpha] v]; destruct q as [[m alpha'] u].
          unfold pname, parch, pver in Hnm, Hcm; cbn [fst snd] in Hnm, Hcm.
          destruct (Architecture.eq_dec alpha' alpha) as [Ea | Ea].
          * subst alpha'.
            assert (Hin2 : PackageSet.In ((m, alpha), v) S)
              by (rewrite Hnm; exact Hp1S).
            pose proof (HSvu (m, alpha) u v HqS Hin2) as Hvv.
            apply Hqp; congruence.
          * subst m.
            destruct (HSci n alpha v alpha' u Hp1S HqS (fun E => Ea (eq_sym E)))
              as [Hc0 [Hcq Hveq]].
            rewrite Hc0 in Hcm.
            exact (Hcm (eq_sym Hveq)).
      - intros n' v' v'' Hv' Hv''.
        unfold reduceReal in *; rewrite SOmr.mem_map in Hv', Hv''.
        destruct Hv' as [p [HpS Hpe]]; destruct Hv'' as [p' [Hp'S Hp'e]].
        destruct p as [[n alpha] v]; destruct p' as [[n'' alpha'] v'''].
        unfold embedPkg, pname, parch, pver in Hpe, Hp'e;
          cbn [fst snd] in Hpe, Hp'e.
        pose proof (f_equal fst Hpe) as Hn1;
          pose proof (f_equal snd Hpe) as Hv1;
          pose proof (f_equal fst Hp'e) as Hn2;
          pose proof (f_equal snd Hp'e) as Hv2;
          cbn [fst snd] in Hn1, Hv1, Hn2, Hv2.
        subst v' v''.
        rewrite Hn1 in Hn2.
        pose proof (f_equal fst Hn2) as Hnn;
          pose proof (f_equal snd Hn2) as Haa;
          cbn [fst snd] in Hnn, Haa.
        injection Haa as Haa.
        subst n'' alpha'.
        exact (HSvu (n, alpha) v v''' HpS Hp'S).
    Qed.

    Corollary multiarch_debian_core_soundness : forall I S,
        (forall p, PackageSet.In p (inst_real I) ->
           List.In (parch p) Architecture.enum) ->
        Debian.Reduction.Reduced.IsResolution
          (Debian.Reduction.reduceReal (reduceInst I))
          (Debian.Reduction.reduceDeps (reduceInst I))
          (Debian.Reduction.embedPkg (embedPkg (inst_root I))) S ->
        IsResolution I
          (multiarchResolution (Debian.Reduction.debianResolution S)).
    Proof.
      intros I S Henum H.
      exact (multiarch_debian_soundness I (Debian.Reduction.debianResolution S)
               Henum (Debian.Reduction.debian_soundness (reduceInst I) S H)).
    Qed.

    Corollary multiarch_debian_core_completeness : forall I S,
        (forall p, PackageSet.In p (inst_real I) ->
           List.In (parch p) Architecture.enum) ->
        IsResolution I S ->
        Debian.Reduction.Reduced.IsResolution
          (Debian.Reduction.reduceReal (reduceInst I))
          (Debian.Reduction.reduceDeps (reduceInst I))
          (Debian.Reduction.embedPkg (embedPkg (inst_root I)))
          (Debian.Reduction.coreResolution (reduceInst I) (coreResolution S)).
    Proof.
      intros I S Henum H.
      exact (Debian.Reduction.debian_completeness (reduceInst I)
        (coreResolution S)
               (multiarch_debian_completeness I S Henum H)).
    Qed.

    Module Lookup.
      Module NSet := FSetUOT N.
      Module PackageSetFibred := FibredRel NArchitecture V Package PackageSet.
      Module PackageSetKeyPreimage := PreimageOfKeys N Package NSet PackageSet.
      Module ProvidesRelFibred :=
        FibredLabelledRel Package N Debian.ProvidedVersionOT ProvidesElt
        ProvidesRel.
      Module ProvidesRelKeyPreimage :=
        PreimageOfKeys N ProvidesElt NSet ProvidesRel.
      Module DependencyRelFibred :=
        FibredRel Package Clause DependencyElt DependencyRel.
      Module ConflictRelFibred :=
        FibredRel Package Atom ConflictElt ConflictRel.
      Module ClassRelKeyPreimage :=
        PreimageOfKeys Package ClassElt PackageSet ClassRel.

      Definition realAt (R : PackageSet.t) (n : N.t) (alpha : Architecture.t) :
          PackageSet.t :=
        PackageSetFibred.tailFibre R (n, alpha).
      Definition realPreimage (R : PackageSet.t) (ns : NSet.t) : PackageSet.t :=
        PackageSetKeyPreimage.ofKeys pname ns R.
      Definition provPreimage (Pi : ProvidesRel.t) (ns : NSet.t) :
          ProvidesRel.t :=
        ProvidesRelKeyPreimage.ofKeys ProvidesRelFibred.node ns Pi.
      Definition provFibre (Pi : ProvidesRel.t) (p : Package.t) :
          ProvidesRel.t :=
        ProvidesRelFibred.tailFibre Pi p.
      Definition depsFibre (D : DependencyRel.t) (p : Package.t) :
          DependencyRel.t :=
        DependencyRelFibred.tailFibre D p.
      Definition confFibre (G : ConflictRel.t) (p : Package.t) :
          ConflictRel.t :=
        ConflictRelFibred.tailFibre G p.
      Definition clsPreimage (mu : ClassRel.t) (ps : PackageSet.t) :
          ClassRel.t :=
        ClassRelKeyPreimage.ofKeys fst ps mu.

      Lemma mem_realAt : forall R (n : N.t) (alpha : Architecture.t) m alpha' u,
          PackageSet.In ((m, alpha'), u) (realAt R n alpha) <->
          PackageSet.In ((m, alpha'), u) R /\ (m, alpha') = (n, alpha).
      Proof.
        intros R n alpha m alpha' u; unfold realAt.
        rewrite PackageSetFibred.mem_tailFibre; cbn [fst]; reflexivity.
      Qed.

      Lemma mem_realPreimage : forall R ns q,
          PackageSet.In q (realPreimage R ns) <->
          PackageSet.In q R /\ NSet.In (pname q) ns.
      Proof.
        intros R ns q; unfold realPreimage;
          apply PackageSetKeyPreimage.mem_ofKeys.
      Qed.

      Lemma mem_provPreimage : forall Pi ns (q : Package.t) (m : N.t) v,
          ProvidesRel.In (q, (m, v)) (provPreimage Pi ns) <->
          ProvidesRel.In (q, (m, v)) Pi /\ NSet.In m ns.
      Proof.
        intros Pi ns q m v; unfold provPreimage;
          apply ProvidesRelKeyPreimage.mem_ofKeys.
      Qed.

      Lemma mem_provFibre : forall Pi (p q : Package.t) (m : N.t) v,
          ProvidesRel.In (q, (m, v)) (provFibre Pi p) <->
          ProvidesRel.In (q, (m, v)) Pi /\ q = p.
      Proof.
        intros Pi p q m v; unfold provFibre;
          apply ProvidesRelFibred.mem_tailFibre.
      Qed.

      Lemma mem_depsFibre : forall D (p q : Package.t) A,
          DependencyRel.In (q, A) (depsFibre D p) <->
            DependencyRel.In (q, A) D /\ q = p.
      Proof.
        intros D p q A; unfold depsFibre;
          apply DependencyRelFibred.mem_tailFibre.
      Qed.

      Lemma mem_confFibre : forall G (p q : Package.t) a,
          ConflictRel.In (q, a) (confFibre G p) <->
            ConflictRel.In (q, a) G /\ q = p.
      Proof.
        intros G p q a; unfold confFibre; apply ConflictRelFibred.mem_tailFibre.
      Qed.

      Lemma mem_clsPreimage : forall mu ps p c,
          ClassRel.In (p, c) (clsPreimage mu ps) <-> ClassRel.In (p, c) mu /\
            PackageSet.In p ps.
      Proof. intros mu ps p c; unfold clsPreimage;
        apply ClassRelKeyPreimage.mem_ofKeys. Qed.

      Lemma reduceProv_class_sub : forall R Pi mu mu',
          (forall p, PackageSet.In p R -> classOf mu' p = classOf mu p) ->
          (forall (q : Package.t) (m : N.t) v,
              ProvidesRel.In (q, (m, v)) Pi -> classOf mu' q = classOf mu q) ->
          Debian.ProvidesRel.Subset (reduceProv R Pi mu') (reduceProv R Pi mu).
      Proof.
        intros R Pi mu mu' H1 H2 y Hy.
        rewrite mem_reduceProv in Hy |- *.
        destruct Hy as [[[q [m v]] [He Hl]] | [p0 [Hp0 Hl]]].
        - left; exists (q, (m, v)); split; [exact He |].
          unfold declProv in Hl |- *; cbn [fst snd] in Hl |- *.
          rewrite <- (H2 q m v He); exact Hl.
        - right; exists p0; split; [exact Hp0 |].
          unfold implProv in Hl |- *.
          rewrite <- (H1 p0 Hp0); exact Hl.
      Qed.

      Lemma reduceConf_class_sub : forall R G mu mu',
          (forall p, PackageSet.In p R -> classOf mu' p = classOf mu p) ->
          Debian.ConflictRel.Subset (reduceConf R G mu') (reduceConf R G mu).
      Proof.
        intros R G mu mu' H1 y Hy; rewrite mem_reduceConf in Hy |- *.
        destruct Hy as [[e [He Hl]] | [p0 [Hp0 Hl]]].
        - left; exists e; split; [exact He | exact Hl].
        - right; exists p0; split; [exact Hp0 |].
          unfold implConf in Hl |- *.
          rewrite <- (H1 p0 Hp0); exact Hl.
      Qed.

      Lemma classOf_clsPreimage : forall mu ps p,
          PackageSet.In p ps -> classOf (clsPreimage mu ps) p = classOf mu p.
      Proof.
        intros mu ps p Hp; unfold classOf.
        assert (E : ClassRelFibred.tailFibre (clsPreimage mu ps) p
                    = ClassRelFibred.tailFibre mu p).
        { apply ClassRel.ext; intros [q c].
          rewrite !ClassRelFibred.mem_tailFibre, mem_clsPreimage; cbn [fst].
          split.
          - intros [[Hm _] Hq]; split; assumption.
          - intros [Hm Hq]; split; [split; [exact Hm |] | exact Hq].
            rewrite Hq; exact Hp. }
        rewrite E; reflexivity.
      Qed.

      Lemma reduceProv_class : forall R Pi mu mu',
          (forall p, PackageSet.In p R -> classOf mu' p = classOf mu p) ->
          (forall (q : Package.t) (m : N.t) v,
              ProvidesRel.In (q, (m, v)) Pi -> classOf mu' q = classOf mu q) ->
          reduceProv R Pi mu' = reduceProv R Pi mu.
      Proof.
        intros R Pi mu mu' H1 H2; apply Debian.ProvidesRel.ext; intro y;
          split; intro Hy.
        - exact (reduceProv_class_sub R Pi mu mu' H1 H2 y Hy).
        - refine (reduceProv_class_sub R Pi mu' mu _ _ y Hy);
            [intros p Hp; symmetry; exact (H1 p Hp)
            | intros q m v He; symmetry; exact (H2 q m v He)].
      Qed.

      Lemma reduceConf_class : forall R G mu mu',
          (forall p, PackageSet.In p R -> classOf mu' p = classOf mu p) ->
          reduceConf R G mu' = reduceConf R G mu.
      Proof.
        intros R G mu mu' H1; apply Debian.ConflictRel.ext; intro y;
          split; intro Hy.
        - exact (reduceConf_class_sub R G mu mu' H1 y Hy).
        - refine (reduceConf_class_sub R G mu' mu _ y Hy).
          intros p Hp; symmetry; exact (H1 p Hp).
      Qed.

      Module SOpo := SetOps ProvidesElt Package ProvidesRel PackageSet.
      Definition provOwners (Pi : ProvidesRel.t) : PackageSet.t :=
          SOpo.map fst Pi.

      Lemma mem_provOwners : forall Pi q,
          PackageSet.In q (provOwners Pi) <->
          exists (m : N.t) v, ProvidesRel.In (q, (m, v)) Pi.
      Proof.
        intros Pi q; unfold provOwners; rewrite SOpo.mem_map; split.
        - intros [[q' [m v]] [He ->]]; exists m, v; exact He.
        - intros [m [v He]]; exists (q, (m, v)).
          split; [exact He | reflexivity].
      Qed.

      Definition provClsPreimage (mu : ClassRel.t) (Rp : PackageSet.t)
          (Pis : ProvidesRel.t) :
          ClassRel.t :=
        clsPreimage mu (PackageSet.union Rp (provOwners Pis)).

      Lemma reduceProv_provClsPreimage : forall Rp Pis mu,
          reduceProv Rp Pis (provClsPreimage mu Rp Pis) = reduceProv Rp Pis mu.
      Proof.
        intros Rp Pis mu; apply reduceProv_class.
        - intros p Hp; apply classOf_clsPreimage.
          apply PackageSet.union_spec; left; exact Hp.
        - intros q m v He; apply classOf_clsPreimage.
          apply PackageSet.union_spec; right; apply mem_provOwners.
          exists m, v; exact He.
      Qed.

      Lemma reduceConf_provClsPreimage : forall Rc Gs mu Rp Pis,
          PackageSet.Subset Rc Rp ->
          reduceConf Rc Gs (provClsPreimage mu Rp Pis) = reduceConf Rc Gs mu.
      Proof.
        intros Rc Gs mu Rp Pis Hsub; apply reduceConf_class.
        intros p Hp; apply classOf_clsPreimage.
        apply PackageSet.union_spec; left; exact (Hsub _ Hp).
      Qed.

      Lemma mem_reduceReal : forall R p,
          Debian.PackageSet.In p (reduceReal R) <->
          exists q : Package.t, PackageSet.In q R /\ p = embedPkg q.
      Proof. intros R p; unfold reduceReal; apply SOmr.mem_map. Qed.

      Lemma reduceReal_arch :
          forall R (n : N.t) (y : ReducedQualifier) (v : V.t),
          Debian.PackageSet.In ((n, y), v) (reduceReal R) -> exists alpha,
            y = QAArch alpha.
      Proof.
        intros R n y v H; rewrite mem_reduceReal in H.
        destruct H as [q [_ Hq]]; exists (parch q).
        unfold embedPkg in Hq; injection Hq as _ Hy _; exact Hy.
      Qed.

      Lemma versions_restrict : forall R Rs (n : QualifiedName.t),
          PackageSet.Subset Rs R ->
          (forall q, PackageSet.In q R ->
             (pname q, QAArch (parch q)) = n -> PackageSet.In q Rs) ->
          Debian.Source.versions (reduceReal Rs) n =
          Debian.Source.versions (reduceReal R) n.
      Proof.
        intros R Rs n Hsub Hcov; apply Debian.VSet.ext; intro v.
        rewrite !Debian.Source.mem_versions, !mem_reduceReal.
        split; intros [q [HqR Hq]]; exists q; (split; [| exact Hq]).
        - exact (Hsub _ HqR).
        - apply Hcov; [exact HqR | exact (f_equal fst (eq_sym Hq))].
      Qed.

      Definition ProvSubInst (I : Inst) (ns : NSet.t) (I' : Inst) : Prop :=
        PackageSet.Subset (inst_real I') (inst_real I) /\
        ProvidesRel.Subset (inst_prov I') (inst_prov I) /\
        (forall q, PackageSet.In q (inst_real I) -> NSet.In (pname q) ns ->
           PackageSet.In q (inst_real I')) /\
        (forall (q : Package.t) (m : N.t) v,
            ProvidesRel.In (q, (m, v)) (inst_prov I) -> NSet.In m ns ->
            ProvidesRel.In (q, (m, v)) (inst_prov I')).


      Lemma declProv_shape : forall mu (p0 : Package.t) (m0 : N.t) v0
          (q : Debian.Package.t) (n : N.t) (y : ReducedQualifier) v,
          List.In (q, ((n, y), v)) (declProv mu (p0, (m0, v0))) ->
          q = embedPkg p0 /\ n = m0.
      Proof.
        intros mu p0 m0 v0 q n y v H.
        apply in_declProv in H; destruct H as [y' [E _]].
        injection E as -> -> _ _; split; reflexivity.
      Qed.

      Lemma implProv_shape : forall mu (p0 : Package.t)
          (q : Debian.Package.t) (n : N.t) (y : ReducedQualifier) v,
          List.In (q, ((n, y), v)) (implProv mu p0) ->
          q = embedPkg p0 /\ n = pname p0.
      Proof.
        intros mu p0 q n y v H.
        apply in_implProv in H; destruct H as [y' [E _]].
        injection E as -> -> _ _; split; reflexivity.
      Qed.

      Lemma reduceProv_mono : forall R Rp Pi Pis mu,
          PackageSet.Subset Rp R -> ProvidesRel.Subset Pis Pi ->
          Debian.ProvidesRel.Subset (reduceProv Rp Pis mu) (reduceProv R Pi mu).
      Proof.
        intros R Rp Pi Pis mu Hr Hp y Hy.
        rewrite mem_reduceProv in Hy |- *.
        destruct Hy as [[e [He Hl]] | [p0 [Hp0 Hl]]];
          [left; exists e; split; [exact (Hp _ He) | exact Hl]
          | right; exists p0; split; [exact (Hr _ Hp0) | exact Hl]].
      Qed.

      Lemma reduceProv_node : forall I ns I'
          (q : Debian.Package.t) (m : N.t) (y : ReducedQualifier) v,
          ProvSubInst I ns I' -> NSet.In m ns ->
          (Debian.ProvidesRel.In (q, ((m, y), v))
             (reduceProv (inst_real I) (inst_prov I) (inst_cls I)) <->
           Debian.ProvidesRel.In (q, ((m, y), v))
             (reduceProv (inst_real I') (inst_prov I') (inst_cls I))).
      Proof.
        intros I ns I' q m y v [Hr [Hp [Hcr Hcp]]] Hm.
        split; [| exact (reduceProv_mono _ _ _ _ (inst_cls I) Hr Hp _)].
        rewrite !mem_reduceProv.
        intros [[[e1 [e2 e3]] [He Hl]] | [p0 [Hp0 Hl]]].
        - destruct (declProv_shape (inst_cls I) e1 e2 e3 q m y v Hl)
            as [_ Hn].
          cbn [fst] in Hn.
          left; exists (e1, (e2, e3)); split; [| exact Hl].
          apply (Hcp e1 e2 e3 He); rewrite <- Hn; exact Hm.
        - destruct (implProv_shape (inst_cls I) p0 q m y v Hl) as [_ Hn].
          cbn [fst] in Hn.
          right; exists p0; split; [| exact Hl].
          apply (Hcr p0 Hp0); rewrite <- Hn; exact Hm.
      Qed.

      Lemma provb_restrict : forall I ns I' (m : N.t) (y : ReducedQualifier)
          phi,
          ProvSubInst I ns I' -> NSet.In m ns ->
          Debian.Reduction.provb
            (reduceProv (inst_real I') (inst_prov I') (inst_cls I))
            ((m, y), phi) =
          Debian.Reduction.provb
            (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
            ((m, y), phi).
      Proof.
        intros I ns I' m y phi Hsl Hm.
        assert (Hsub := Hsl); destruct Hsub as [Hr [Hp _]].
        unfold Debian.Reduction.provb.
        apply Debian.ProvidesRel.exists_restrict.
        - exact (reduceProv_mono _ _ _ _ (inst_cls I) Hr Hp).
        - intros [q [m' v]] Hin Hb;
            cbn [Debian.aname Debian.aform fst snd] in Hb.
          apply andb_prop in Hb; destruct Hb as [Hn _].
          apply Debian.NEqb.eqb_true_iff in Hn as ->.
          apply (reduceProv_node I ns I' q m y v Hsl Hm); exact Hin.
      Qed.

      Lemma us_restrict : forall I ns Rr I' (m : N.t) (y : ReducedQualifier)
          phi,
          PackageSet.Subset Rr (inst_real I) ->
          (forall q, PackageSet.In q (inst_real I) -> NSet.In (pname q) ns ->
             PackageSet.In q Rr) ->
          ProvSubInst I ns I' -> NSet.In m ns ->
          Debian.Reduction.us (reduceReal Rr)
            (reduceProv (inst_real I') (inst_prov I') (inst_cls I))
            ((m, y), phi) =
          Debian.Reduction.us (reduceReal (inst_real I))
            (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
            ((m, y), phi).
      Proof.
        intros I ns Rr I' m y phi Hrr Hcr Hsl Hm.
        assert (Hsub := Hsl); destruct Hsub as [Hr [Hp _]].
        assert (Hev : Debian.Reduction.evalAt (reduceReal Rr) ((m, y), phi)
                      = Debian.Reduction.evalAt (reduceReal (inst_real I))
                        ((m, y), phi)).
        { unfold Debian.Reduction.evalAt;
            cbn [Debian.aname Debian.aform fst snd].
          rewrite (versions_restrict (inst_real I) Rr (m, y) Hrr);
            [reflexivity |].
          intros q HqR Hq.
          assert (Hq2 : pname q = m) by exact (f_equal fst Hq).
          apply (Hcr q HqR); rewrite Hq2; exact Hm. }
        apply Debian.Reduction.Reduced.VSet.ext; intro u';
          unfold Debian.Reduction.us.
        rewrite !Debian.Reduction.Reduced.VSet.union_spec, Hev.
        apply or_iff_compat_l.
        apply Debian.Reduction.SOew.filterMap_restrict.
        - exact (reduceProv_mono _ _ _ _ (inst_cls I) Hr Hp).
        - intros [q [m' v]] Hin Hf;
            cbn [fst snd Debian.aname Debian.aform] in Hf.
          rewrite if_some_iff, Bool.andb_true_iff,
            Debian.NEqb.eqb_true_iff in Hf.
          destruct Hf as [[-> _] _].
          apply (reduceProv_node I ns I' q m y v Hsl Hm); exact Hin.
      Qed.

      Lemma dependee_restrict : forall I ns Rr I' (m : N.t)
          (y : ReducedQualifier) phi,
          PackageSet.Subset Rr (inst_real I) ->
          (forall q, PackageSet.In q (inst_real I) -> NSet.In (pname q) ns ->
             PackageSet.In q Rr) ->
          ProvSubInst I ns I' -> NSet.In m ns ->
          Debian.Reduction.dependee (reduceReal Rr)
            (reduceProv (inst_real I') (inst_prov I') (inst_cls I))
            ((m, y), phi) =
          Debian.Reduction.dependee (reduceReal (inst_real I))
            (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
            ((m, y), phi).
      Proof.
        intros I ns Rr I' m y phi Hrr Hcr Hsl Hm;
          unfold Debian.Reduction.dependee.
        rewrite (provb_restrict I ns I' m y phi Hsl Hm),
          (us_restrict I ns Rr I' m y phi Hrr Hcr Hsl Hm).
        destruct (Debian.Reduction.provb
                    (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
                    ((m, y), phi)); [reflexivity |].
        unfold Debian.Reduction.evalAt.
        rewrite (versions_restrict (inst_real I) Rr
                   (Debian.aname ((m, y), phi)) Hrr);
          [reflexivity |].
        intros q HqR Hq.
        assert (Hq2 : pname q = m) by exact (f_equal fst Hq).
        apply (Hcr q HqR); rewrite Hq2; exact Hm.
      Qed.

      Lemma reduceConf_mono : forall R Rc G Gs mu,
          PackageSet.Subset Rc R -> ConflictRel.Subset Gs G ->
          Debian.ConflictRel.Subset (reduceConf Rc Gs mu) (reduceConf R G mu).
      Proof.
        intros R Rc G Gs mu Hr Hg y Hy.
        rewrite mem_reduceConf in Hy |- *.
        destruct Hy as [[e [He Hl]] | [p0 [Hp0 Hl]]];
          [left; exists e; split; [exact (Hg _ He) | exact Hl]
          | right; exists p0; split; [exact (Hr _ Hp0) | exact Hl]].
      Qed.

      Lemma reduceConf_pkg : forall R G mu (p : Package.t) Rc Gs a' e,
          PackageSet.Subset Rc R -> ConflictRel.Subset Gs G ->
            PackageSet.In p Rc ->
          (forall a, ConflictRel.In (p, a) G -> ConflictRel.In (p, a) Gs) ->
          (Debian.ConflictRel.In (embedPkg p, (a', e)) (reduceConf R G mu) <->
           Debian.ConflictRel.In (embedPkg p, (a', e)) (reduceConf Rc Gs mu)).
      Proof.
        intros R G mu p Rc Gs a' e Hr Hg Hin Hown.
        split; [| exact (reduceConf_mono R Rc G Gs mu Hr Hg _)].
        rewrite !mem_reduceConf.
        intros [[[p0 a0] [He Hl]] | [p0 [Hp0 He]]].
        - pose proof (declConf_pkg p0 a0 (embedPkg p) a' e Hl) as Hq.
          apply embedPkg_injective in Hq; subst p0.
          left; exists (p, a0); split;
            [exact (Hown a0 He) | exact Hl].
        - rewrite (implConf_pkg mu p0) in He.
          pose proof (f_equal fst He) as Hq; cbn [fst] in Hq.
          apply embedPkg_injective in Hq; subst p0.
          right; exists p; split; [exact Hin |].
          rewrite (implConf_pkg mu p); exact He.
      Qed.

      Lemma match_name : forall R Pi mu (p : Package.t) (m : N.t) (y : ReducedQualifier) phi,
          PackageSet.In p R ->
          Debian.Match (reduceProv R Pi mu) (embedPkg p) ((m, y), phi) ->
          m = pname p \/ exists v, ProvidesRel.In (p, (m, v)) Pi.
      Proof.
        intros R Pi mu [[n0 alpha'] u] m y phi _ HM.
        unfold Debian.Match in HM; cbn [Debian.aname Debian.aform fst snd] in HM.
        destruct HM as [[He _] | [v [Hin _]]].
        - unfold embedPkg in He; cbn [fst snd] in He.
          injection He as Hm _; left; symmetry; exact Hm.
        - rewrite mem_reduceProv in Hin.
          destruct Hin as [[[p0 [m0 v0]] [HPi Hl]] | [p0 [_ Hl]]].
          + destruct (declProv_shape mu p0 m0 v0 _ _ _ _ Hl) as [Hq Hn].
            apply embedPkg_injective in Hq; subst p0 m0.
            right; exists v0; exact HPi.
          + destruct (implProv_shape mu p0 _ _ _ _ Hl) as [Hq Hn].
            apply embedPkg_injective in Hq; subst p0.
            left; exact Hn.
      Qed.

      Lemma realPreimage_sub : forall R ns,
          PackageSet.Subset (realPreimage R ns) R.
      Proof.
        intros R ns q Hq; exact (proj1 (proj1 (mem_realPreimage R ns q) Hq)).
      Qed.

      Lemma realPreimage_cov : forall R ns q,
          PackageSet.In q R -> NSet.In (pname q) ns ->
          PackageSet.In q (realPreimage R ns).
      Proof. intros R ns q H1 H2; apply mem_realPreimage; split;
        assumption. Qed.

      Lemma provPreimage_sub : forall Pi ns,
        ProvidesRel.Subset (provPreimage Pi ns) Pi.
      Proof.
        intros Pi ns [q [m v]] He;
          exact (proj1 (proj1 (mem_provPreimage Pi ns q m v) He)).
      Qed.

      Lemma preimageProvSubInst : forall I ns,
          ProvSubInst I ns
            (MkInst (realPreimage (inst_real I) ns) (inst_deps I) (inst_rec I)
               (provPreimage (inst_prov I) ns) (inst_conf I) (inst_cls I)
               (inst_root I)).
      Proof.
        intros I ns; unfold ProvSubInst; cbn [inst_real inst_prov];
          repeat split.
        - apply realPreimage_sub.
        - apply provPreimage_sub.
        - apply realPreimage_cov.
        - intros q m v He Hm; apply mem_provPreimage; split; assumption.
      Qed.

      Module SOan := SetOps Atom N AtomSet NSet.
      Definition clauseNames (A : Clause.t) : NSet.t :=
        SOan.map aname (clauseAtoms A).

      Lemma mem_clauseNames : forall A (m : N.t),
          NSet.In m (clauseNames A) <->
          exists a, List.In a A /\ aname a = m.
      Proof.
        intros A m; unfold clauseNames; rewrite SOan.mem_map.
        split; intros [a [Ha Hm]]; exists a; rewrite mem_clauseAtoms in *;
          split; solve [exact Ha | symmetry; exact Hm].
      Qed.

      Module SOcn := SetOps DependencyElt N DependencyRel NSet.
      Definition atomNames (D : DependencyRel.t) (p : Package.t) : NSet.t :=
        SOcn.unionMap (fun c =>
            if Package.eq_dec (fst c) p then clauseNames (snd c)
              else NSet.empty)
          D.

      Lemma mem_atomNames : forall D (p : Package.t) (m : N.t),
          NSet.In m (atomNames D p) <->
          exists A, DependencyRel.In (p, A) D /\ NSet.In m (clauseNames A).
      Proof.
        intros D p m; unfold atomNames; rewrite SOcn.mem_unionMap_dec.
        split; [intros [[q A] [Hc [Hq Hm]]]; cbn in Hq; subst q; eauto |].
        intros [A [Hc Hm]]; exists (p, A); auto.
      Qed.

      Module SOpn := SetOps ProvidesElt N ProvidesRel NSet.
      Definition providerNames (Pi : ProvidesRel.t) (n : N.t) : NSet.t :=
        SOpn.filterMap (fun e =>
            if N.eq_dec (fst (snd e)) n then Some (pname (fst e)) else None) Pi.

      Lemma mem_providerNames : forall Pi (n m : N.t),
          NSet.In m (providerNames Pi n) <->
          exists q v, ProvidesRel.In (q, (n, v)) Pi /\ pname q = m.
      Proof.
        intros Pi n m; unfold providerNames; rewrite SOpn.mem_filterMap_dec.
        split; [intros [[q [m0 v]] [He [Hm ->]]]; cbn in Hm; subst m0; eauto |].
        intros [q [v [He <-]]]; exists (q, (n, v)); auto.
      Qed.

      Module SOgn := SetOps ConflictElt N ConflictRel NSet.
      Definition confAtomNames (G : ConflictRel.t) (p : Package.t) : NSet.t :=
        NSet.add (pname p)
          (SOgn.unionMap (fun e =>
               if Package.eq_dec (fst e) p then NSet.singleton (aname (snd e))
               else NSet.empty)
             G).

      Lemma mem_confAtomNames : forall G (p : Package.t) (m : N.t),
          NSet.In m (confAtomNames G p) <->
          m = pname p \/ exists a, ConflictRel.In (p, a) G /\ m = aname a.
      Proof.
        intros G p m; unfold confAtomNames.
        rewrite NSet.add_spec, SOgn.mem_unionMap_dec.
        apply or_iff_compat_l; setoid_rewrite NSet.singleton_spec.
        split; [intros [[q a] [Hg [Hq Hm]]]; cbn in Hq; subst q; eauto |].
        intros [a [Hg Hm]]; exists (p, a); auto.
      Qed.

      Module SOnn := SetOps N N NSet NSet.
      Definition confRead (Pi : ProvidesRel.t) (G : ConflictRel.t)
          (p : Package.t) : NSet.t :=
        SOnn.unionMap (fun n => NSet.add n (providerNames Pi n))
          (confAtomNames G p).

      Lemma mem_confRead : forall Pi G (p : Package.t) (m : N.t),
          NSet.In m (confRead Pi G p) <->
          exists n, NSet.In n (confAtomNames G p) /\
                    (m = n \/ NSet.In m (providerNames Pi n)).
      Proof.
        intros Pi G p m; unfold confRead; rewrite SOnn.mem_unionMap.
        split; intros [n [Hm Hm']]; exists n; (split; [exact Hm |]);
          [apply NSet.add_spec in Hm'; exact Hm' | apply NSet.add_spec; exact Hm'].
      Qed.

      Definition readNames (Pi : ProvidesRel.t) (D : DependencyRel.t)
          (G : ConflictRel.t) (p : Package.t)
        : NSet.t :=
        NSet.union (atomNames D p) (confRead Pi G p).

      Lemma reduceConf_confAtom :
          forall R G mu (p : Package.t) (m : N.t) (y : ReducedQualifier) phi e,
          Debian.ConflictRel.In (embedPkg p, (((m, y), phi), e))
            (reduceConf R G mu) ->
          NSet.In m (confAtomNames G p).
      Proof.
        intros R G mu p m y phi e H; rewrite mem_reduceConf in H.
        apply mem_confAtomNames.
        destruct H as [[[p0 a0] [He Hl]] | [p0 [_ He]]].
        - pose proof (declConf_pkg p0 a0 (embedPkg p) ((m, y), phi) e Hl)
            as Hq.
          apply embedPkg_injective in Hq; subst p0.
          right; exists a0; split;
            [exact He | exact (declConf_name p a0 (embedPkg p) m y phi e Hl)].
        - left.
          pose proof (f_equal (fun e => fst (fst (snd e))) He) as Hn.
          cbn [fst snd] in Hn; rewrite (implConf_atomName mu p0) in Hn.
          rewrite (implConf_pkg mu p0) in He.
          pose proof (f_equal fst He) as Hq; cbn [fst] in Hq.
          apply embedPkg_injective in Hq; subst p0.
          exact (f_equal fst Hn).
      Qed.

      Lemma matchb_node_restrict : forall I ns I' (q : Debian.Package.t)
          (m : N.t) (y : ReducedQualifier) phi,
          ProvSubInst I ns I' -> NSet.In m ns ->
          Debian.matchb (reduceProv (inst_real I') (inst_prov I') (inst_cls I))
            q ((m, y), phi) =
          Debian.matchb
            (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
            q ((m, y), phi).
      Proof.
        intros I ns I' q m y phi Hsl Hm.
        assert (Hsub := Hsl); destruct Hsub as [Hr [Hp _]].
        destruct q as [n' u]; unfold Debian.matchb; f_equal.
        apply Debian.ProvidesRel.exists_restrict.
        - exact (reduceProv_mono _ _ _ _ (inst_cls I) Hr Hp).
        - intros [q' [m' v]] Hin Hb;
            cbn [fst snd Debian.aname Debian.aform] in Hb.
          apply andb_prop in Hb; destruct Hb as [Hq Hb].
          apply andb_prop in Hb; destruct Hb as [Hn _].
          apply Debian.PackageEqb.eqb_true_iff in Hq as ->.
          apply Debian.NEqb.eqb_true_iff in Hn as ->.
          apply (reduceProv_node I ns I' (n', u) m y v Hsl Hm); exact Hin.
      Qed.

      Lemma confNames_restrict : forall I ns Rr I' (m : N.t)
          (y : ReducedQualifier) phi,
          PackageSet.Subset Rr (inst_real I) ->
          (forall q, PackageSet.In q (inst_real I) -> NSet.In (pname q) ns ->
             PackageSet.In q Rr) ->
          ProvSubInst I ns I' -> NSet.In m ns ->
          (forall (q : Package.t) v,
            ProvidesRel.In (q, (m, v)) (inst_prov I) ->
                                  NSet.In (pname q) ns) ->
          Debian.Reduction.confNames (reduceReal Rr)
            (reduceProv (inst_real I') (inst_prov I') (inst_cls I))
            ((m, y), phi) =
          Debian.Reduction.confNames (reduceReal (inst_real I))
            (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
            ((m, y), phi).
      Proof.
        intros I ns Rr I' m y phi Hrr Hcr Hsl Hm Hpn.
        apply Debian.Reduction.NSet.ext; intro m';
          rewrite !Debian.Reduction.mem_confNames.
        split; intros [u [HR Hmb]]; exists u.
        - rewrite mem_reduceReal in HR |- *.
          destruct HR as [q [Hq Hqe]].
          split; [exists q; split; [exact (Hrr _ Hq) | exact Hqe] |].
          rewrite <- (matchb_node_restrict I ns I' _ m y phi Hsl Hm);
            exact Hmb.
        - rewrite (matchb_node_restrict I ns I' _ m y phi Hsl Hm).
          split; [| exact Hmb].
          rewrite mem_reduceReal in HR |- *.
          destruct HR as [q [Hq Hqe]]; exists q; split; [| exact Hqe].
          apply Hcr; [exact Hq |].
          rewrite Hqe in Hmb.
          apply Debian.matchb_iff in Hmb.
          destruct
            (match_name (inst_real I) (inst_prov I) (inst_cls I) q m y phi
                      Hq Hmb) as [-> | [v Hin]];
            [exact Hm | exact (Hpn q v Hin)].
      Qed.

      Lemma confNames_inNs :
          forall R Pi mu ns (m : N.t) (y : ReducedQualifier) phi (n : N.t)
            (y' : ReducedQualifier),
          NSet.In m ns ->
          (forall (q : Package.t) v, ProvidesRel.In (q, (m, v)) Pi ->
                                  NSet.In (pname q) ns) ->
          Debian.Reduction.NSet.In (n, y')
            (Debian.Reduction.confNames (reduceReal R)
              (reduceProv R Pi mu) ((m, y), phi)) ->
          NSet.In n ns.
      Proof.
        intros R Pi mu ns m y phi n y' Hm Hpn Hn.
        apply Debian.Reduction.mem_confNames in Hn;
          destruct Hn as [u [HR Hmb]].
        rewrite mem_reduceReal in HR; destruct HR as [q [Hq Hqe]].
        assert (E : n = pname q).
        { pose proof Hqe as E1; unfold embedPkg in E1;
          injection E1 as E1 _ _; exact E1. }
        rewrite E; rewrite Hqe in Hmb.
        apply Debian.matchb_iff in Hmb.
        destruct (match_name R Pi mu q m y phi Hq Hmb) as [-> | [v Hin]];
          [exact Hm | exact (Hpn q v Hin)].
      Qed.

      Lemma complementVS_restrict : forall I ns Rr I' (m : N.t)
          (y : ReducedQualifier) phi (n : N.t) (y' : ReducedQualifier),
          PackageSet.Subset Rr (inst_real I) ->
          (forall q, PackageSet.In q (inst_real I) -> NSet.In (pname q) ns ->
             PackageSet.In q Rr) ->
          ProvSubInst I ns I' -> NSet.In m ns ->
          NSet.In n ns ->
          Debian.Reduction.complementVS (reduceReal Rr)
            (reduceProv (inst_real I') (inst_prov I') (inst_cls I))
            ((m, y), phi) (n, y') =
          Debian.Reduction.complementVS (reduceReal (inst_real I))
            (reduceProv (inst_real I) (inst_prov I) (inst_cls I))
            ((m, y), phi) (n, y').
      Proof.
        intros I ns Rr I' m y phi n y' Hrr Hcr Hsl Hm Hn.
        apply Debian.Reduction.Reduced.VSet.ext; intro w;
          rewrite !Debian.Reduction.mem_complementVS.
        apply or_iff_compat_l.
        split; intros [u [HR [Hmb Hw]]]; exists u;
          rewrite mem_reduceReal in HR |- *; destruct HR as [q [Hq Hqe]].
        - rewrite <- (matchb_node_restrict I ns I' _ m y phi Hsl Hm).
          split; [exists q; split; [exact (Hrr _ Hq) | exact Hqe] | auto].
        - rewrite (matchb_node_restrict I ns I' _ m y phi Hsl Hm).
          split; [| auto].
          exists q; split; [| exact Hqe].
          apply Hcr; [exact Hq |].
          assert (E : n = pname q).
          { pose proof Hqe as E1; unfold embedPkg in E1;
            injection E1 as E1 _ _; exact E1. }
          rewrite <- E; exact Hn.
      Qed.

      Lemma reduceDeps_fibre : forall D (p : Package.t) A',
          Debian.DependencyRel.In (embedPkg p, A') (reduceDeps D) <->
          Debian.DependencyRel.In (embedPkg p, A') (reduceDeps (depsFibre D p)).
      Proof.
        intros D p A'; rewrite !mem_reduceDeps; split.
        - intros [p0 [A [HD Heq]]].
          pose proof (f_equal fst Heq) as Hf; cbn [fst] in Hf.
          apply embedPkg_injective in Hf; subst p0.
          exists p, A; split; [| exact Heq].
          apply mem_depsFibre; split; [exact HD | reflexivity].
        - intros [p0 [A [HD Heq]]].
          apply mem_depsFibre in HD; destruct HD as [HD _].
          exists p0, A; split; [exact HD | exact Heq].
      Qed.

      Lemma reduceDeps_atomNames :
          forall D (p : Package.t) A' (m : N.t) (y : ReducedQualifier) phi,
          Debian.DependencyRel.In (embedPkg p, A') (reduceDeps D) ->
          Debian.AtomSet.In ((m, y), phi) (Debian.clauseAtoms A') ->
          NSet.In m (atomNames D p).
      Proof.
        intros D p A' m y phi HA' Ha.
        rewrite mem_reduceDeps in HA'; destruct HA' as [p0 [A [HD Heq]]].
        pose proof (f_equal fst Heq) as Hf; cbn [fst] in Hf.
        apply embedPkg_injective in Hf; subst p0.
        pose proof (f_equal snd Heq) as Hs; cbn [snd] in Hs; subst A'.
        rewrite mem_reduceClause in Ha.
        destruct Ha as [a0 [Ha0 Ea]].
        unfold reduceAtom in Ea; injection Ea as Em _ _.
        apply mem_atomNames; exists A; split; [exact HD |].
        apply mem_clauseNames; exists a0;
          split; [exact Ha0 | symmetry; exact Em].
      Qed.

      Theorem versions_lookupOrig : forall I (n : N.t) (alpha : Architecture.t),
          Debian.Reduction.versions (reduceInst I)
            (Debian.Reduction.Name.Orig (n, QAArch alpha)) =
          Debian.Reduction.versions
            (Debian.MkInst (reduceReal (realAt (inst_real I) n alpha))
               Debian.DependencyRel.empty Debian.DependencyRel.empty
                 Debian.ProvidesRel.empty Debian.ConflictRel.empty
               (embedPkg (inst_root I)))
            (Debian.Reduction.Name.Orig (n, QAArch alpha)).
      Proof.
        intros I n alpha;
          cbn [Debian.Reduction.versions reduceInst Debian.inst_real].
        rewrite (versions_restrict (inst_real I) (realAt (inst_real I) n alpha)
                   (n, QAArch alpha));
          [reflexivity | |].
        - intros [[m alpha'] u] Hq;
            exact (proj1 (proj1 (mem_realAt (inst_real I) n alpha m alpha' u)
                            Hq)).
        - intros [[m alpha'] u] HqR Hq; apply mem_realAt; split; [exact HqR |].
          unfold pname, parch in Hq; cbn [fst snd] in Hq.
          injection Hq as -> ->; reflexivity.
      Qed.

      Theorem versions_lookupOrig_pseudo :
        forall I (n : N.t) (y : ReducedQualifier),
          (forall alpha, y <> QAArch alpha) ->
          Debian.Reduction.versions (reduceInst I)
            (Debian.Reduction.Name.Orig (n, y)) =
          Debian.Reduction.Reduced.VSet.empty.
      Proof.
        intros I n y Hy;
          cbn [Debian.Reduction.versions reduceInst Debian.inst_real].
        destruct (Debian.VSet.is_empty
                    (Debian.Source.versions (reduceReal (inst_real I))
                      (n, y))) eqn:He;
          [reflexivity | exfalso].
        destruct (Debian.VSet.choose
                    (Debian.Source.versions (reduceReal (inst_real I)) (n, y)))
          as [v |] eqn:Hc.
        - apply Debian.VSet.choose_spec1, Debian.Source.mem_versions in Hc.
          destruct (reduceReal_arch (inst_real I) n y v Hc) as [alpha Halpha].
          exact (Hy alpha Halpha).
        - apply Debian.VSet.choose_spec2, Debian.VSet.is_empty_spec in Hc.
          congruence.
      Qed.

      Theorem dependees_lookupOrig : forall I (p : Package.t),
          PackageSet.In p (inst_real I) ->
          Debian.Reduction.dependees (reduceInst I)
            (Debian.Reduction.embedPkg (embedPkg p)) =
          let ms := readNames (inst_prov I) (inst_deps I) (inst_conf I) p in
          let Rp := PackageSet.add p (realPreimage (inst_real I) ms) in
          let Pi' := ProvidesRel.union (provPreimage (inst_prov I) ms)
                       (provFibre (inst_prov I) p) in
          let Mp := provClsPreimage (inst_cls I) Rp Pi' in
          Debian.Reduction.dependees
            (Debian.MkInst (reduceReal (realPreimage (inst_real I) ms))
               (reduceDeps (depsFibre (inst_deps I) p))
               (reduceRec (depsFibre (inst_rec I) p))
               (reduceProv Rp Pi' Mp)
               (reduceConf (PackageSet.singleton p)
                 (confFibre (inst_conf I) p) Mp)
               (embedPkg (inst_root I)))
            (Debian.Reduction.embedPkg (embedPkg p)).
      Proof.
        intros I p HpR; cbv zeta.
        rewrite reduceProv_provClsPreimage, reduceConf_provClsPreimage
          by (intros q Hq; apply PackageSet.singleton_spec in Hq;
              apply PackageSet.add_spec; left; exact Hq).
        set (ms := readNames (inst_prov I) (inst_deps I) (inst_conf I) p).
        set (R' := realPreimage (inst_real I) ms).
        set (Rp := PackageSet.add p R').
        set (Pi' := ProvidesRel.union (provPreimage (inst_prov I) ms)
                      (provFibre (inst_prov I) p)).
        set (Rc := PackageSet.singleton p).
        set (Gs := confFibre (inst_conf I) p).
        assert (HR' : PackageSet.Subset R' (inst_real I)) by apply
          realPreimage_sub.
        assert (HcovR' : forall q, PackageSet.In q (inst_real I) ->
                          NSet.In (pname q) ms ->
                          PackageSet.In q R') by apply realPreimage_cov.
        assert (HRp : PackageSet.Subset Rp (inst_real I)).
        { intros q Hq; apply PackageSet.add_spec in Hq;
            destruct Hq as [-> | Hq]; [exact HpR | exact (HR' _ Hq)]. }
        assert (HPi' : ProvidesRel.Subset Pi' (inst_prov I)).
        { intros [q [m v]] He; apply ProvidesRel.union_spec in He;
            destruct He as [He | He];
            [ exact (proj1 (proj1 (mem_provPreimage (inst_prov I) ms q m v) He))
            | exact
              (proj1 (proj1 (mem_provFibre (inst_prov I) p q m v) He)) ]. }
        set (Ip := MkInst Rp (inst_deps I) (inst_rec I) Pi' (inst_conf I)
                     (inst_cls I) (inst_root I)).
        assert (Hsl : ProvSubInst I ms Ip).
        { unfold ProvSubInst, Ip; cbn [inst_real inst_prov]; repeat split;
            [ exact HRp | exact HPi'
            | intros q Hq Hn; apply PackageSet.add_spec; right;
              exact (HcovR' q Hq Hn)
            | intros q m v He Hn; apply ProvidesRel.union_spec; left;
              apply mem_provPreimage; split; [exact He | exact Hn] ]. }
        assert (Hinp : PackageSet.In p Rc)
          by (apply PackageSet.singleton_spec; reflexivity).
        assert (HRc : PackageSet.Subset Rc (inst_real I)).
        { intros q Hq; apply PackageSet.singleton_spec in Hq; rewrite Hq;
           exact HpR. }
        assert (HGs : ConflictRel.Subset Gs (inst_conf I)).
        { intros [q a0] He;
            exact (proj1 (proj1 (mem_confFibre (inst_conf I) p q a0) He)). }
        assert (Hown : forall a, ConflictRel.In (p, a) (inst_conf I) ->
                       ConflictRel.In (p, a) Gs).
        { intros a0 He; apply mem_confFibre; split;
            [exact He | reflexivity]. }
        assert (Hatom : forall o,
                   NSet.In o (atomNames (inst_deps I) p) -> NSet.In o ms)
          by (intros o Ha; apply NSet.union_spec; left; exact Ha).
        assert (Hcn : forall (a' : Debian.Atom.t) e,
                   Debian.ConflictRel.In (embedPkg p, (a', e))
                     (reduceConf (inst_real I) (inst_conf I) (inst_cls I)) ->
                   NSet.In (fst (fst a')) ms).
        { intros [[m y] phi] e Hg; apply NSet.union_spec; right;
            apply mem_confRead.
          exists m; split;
            [exact (reduceConf_confAtom _ _ _ p m y phi e Hg)
            | left; reflexivity]. }
        assert (Hcp : forall (a' : Debian.Atom.t) e,
                   Debian.ConflictRel.In (embedPkg p, (a', e))
                     (reduceConf (inst_real I) (inst_conf I) (inst_cls I)) ->
                   forall (q : Package.t) v,
                     ProvidesRel.In (q, (fst (fst a'), v)) (inst_prov I) ->
                     NSet.In (pname q) ms).
        { intros [[m y] phi] e Hg q v Hin; apply NSet.union_spec; right.
          apply mem_confRead; exists m; split;
            [exact (reduceConf_confAtom _ _ _ p m y phi e Hg) | right].
          apply mem_providerNames; exists q, v; split;
            [exact Hin | reflexivity]. }
        replace (Debian.Reduction.embedPkg (embedPkg p))
          with (Debian.Reduction.Name.Orig (pname p, QAArch (parch p)),
                Debian.Reduction.Version.Orig (pver p)) by reflexivity.
        apply Debian.Reduction.Reduced.DependeeSet.ext; intro y.
        rewrite !Debian.Reduction.dependees_orig_spec.
        cbn [reduceInst Debian.inst_real Debian.inst_deps Debian.inst_rec
          Debian.inst_prov
             Debian.inst_conf].
        change (reduceProv Rp Pi' (inst_cls I))
          with (reduceProv (inst_real Ip) (inst_prov Ip) (inst_cls I)).
        split.
        - intros [[A [HA Hcase]] |
                  [[A [HA Hy]] |
                   [a0 [e [m' [Hg [Hm' [Hne [He Hy]]]]]]]]].
          + left; exists A; split;
              [exact (proj1 (reduceDeps_fibre (inst_deps I) p A) HA) |].
            destruct Hcase as [[Hcard [a1 [Hmin Hy]]] | [Hcard Hy]].
            * left; split; [exact Hcard |].
              exists a1; split; [exact Hmin |].
              rewrite Hy; symmetry; destruct a1 as [[m y'] phi].
              apply (dependee_restrict I ms R' _ m y' phi HR' HcovR' Hsl).
              exact (Hatom _ (reduceDeps_atomNames (inst_deps I) p A m y' phi
                                HA (Debian.AtomSet.min_elt_spec1 Hmin))).
            * right; split; [exact Hcard | exact Hy].
          + right; left; exists A; split;
              [exact (proj1 (reduceDeps_fibre (inst_rec I) p A) HA) | exact Hy].
          + right; right; exists a0, e, m'.
            split;
              [exact
                (proj1 (reduceConf_pkg _ _ _ p Rc Gs a0 e HRc HGs Hinp Hown)
                        Hg) |].
            destruct a0 as [[m y'] phi]; destruct m' as [n y''].
            split;
              [exact (eq_ind_r (fun s => Debian.Reduction.NSet.In (n, y'') s)
                        Hm'
                        (confNames_restrict I ms R' _ m y' phi HR' HcovR' Hsl
                           (Hcn _ e Hg) (Hcp _ e Hg))) |].
            split; [exact Hne |].
            split; [exact He |].
            exact (eq_ind_r
                     (fun s => y = (Debian.Reduction.Name.Orig (n, y''), s)) Hy
                     (complementVS_restrict I ms R' _ m y' phi n y'' HR' HcovR'
                        Hsl (Hcn _ e Hg)
                        (confNames_inNs _ _ _ ms m y' phi n y'' (Hcn _ e Hg)
                           (Hcp _ e Hg)
                           Hm'))).
        - intros [[A [HA Hcase]] |
                  [[A [HA Hy]] |
                   [a0 [e [m' [Hg [Hm' [Hne [He Hy]]]]]]]]].
          + assert (HA' : Debian.DependencyRel.In (embedPkg p, A)
                            (reduceDeps (inst_deps I)))
              by exact (proj2 (reduceDeps_fibre (inst_deps I) p A) HA).
            left; exists A; split; [exact HA' |].
            destruct Hcase as [[Hcard [a1 [Hmin Hy]]] | [Hcard Hy]].
            * left; split; [exact Hcard |].
              exists a1; split; [exact Hmin |].
              rewrite Hy; destruct a1 as [[m y'] phi].
              apply (dependee_restrict I ms R' _ m y' phi HR' HcovR' Hsl).
              exact (Hatom _ (reduceDeps_atomNames (inst_deps I) p A m y' phi
                                HA' (Debian.AtomSet.min_elt_spec1 Hmin))).
            * right; split; [exact Hcard | exact Hy].
          + right; left; exists A; split;
              [exact (proj2 (reduceDeps_fibre (inst_rec I) p A) HA) | exact Hy].
          + assert (Hg' : Debian.ConflictRel.In (embedPkg p, (a0, e))
                            (reduceConf (inst_real I) (inst_conf I)
                               (inst_cls I)))
              by exact (proj2 (reduceConf_pkg _ _ _ p Rc Gs a0 e HRc HGs Hinp
                                 Hown)
                          Hg).
            destruct a0 as [[m y'] phi]; destruct m' as [n y''].
            apply (fun H =>
                     eq_ind _ (fun s => Debian.Reduction.NSet.In (n, y'') s)
                      H _ (confNames_restrict I ms R' _ m y' phi HR' HcovR' Hsl
                             (Hcn _ e Hg') (Hcp _ e Hg'))) in Hm'.
            apply (fun H => eq_ind _
                      (fun s => y = (Debian.Reduction.Name.Orig (n, y''), s))
                      H _
                      (complementVS_restrict I ms R' _ m y' phi n y'' HR' HcovR'
                         Hsl (Hcn _ e Hg')
                         (confNames_inNs _ _ _ ms m y' phi n y'' (Hcn _ e Hg')
                            (Hcp _ e Hg') Hm'))) in Hy.
            right; right; exists ((m, y'), phi), e, (n, y'').
            split; [exact Hg' |].
            split; [exact Hm' |].
            split; [exact Hne |].
            split; [exact He | exact Hy].
      Qed.

      Theorem dependees_lookupDisjunct :
        forall I (alpha : Architecture.t) A (m : N.t) (y : ReducedQualifier)
               (phi : Debian.VersionFormula.Formula),
          Debian.Reduction.dependees (reduceInst I)
            (Debian.Reduction.Name.Disjunct (reduceClause alpha A),
             Debian.Reduction.Version.Atom ((m, y), phi)) =
          let R_m := realPreimage (inst_real I) (NSet.singleton m) in
          let Pis := provPreimage (inst_prov I) (NSet.singleton m) in
          Debian.Reduction.dependees
            (Debian.MkInst (reduceReal R_m) Debian.DependencyRel.empty
              Debian.DependencyRel.empty
               (reduceProv R_m Pis (provClsPreimage (inst_cls I) R_m Pis))
               Debian.ConflictRel.empty (embedPkg (inst_root I)))
            (Debian.Reduction.Name.Disjunct (reduceClause alpha A),
             Debian.Reduction.Version.Atom ((m, y), phi)).
      Proof.
        intros I alpha A m y phi; cbv zeta.
        rewrite reduceProv_provClsPreimage.
        assert (Hm : NSet.In m (NSet.singleton m))
          by (apply NSet.singleton_spec; reflexivity).
        cbn [Debian.Reduction.dependees Debian.inst_real Debian.inst_prov].
        f_equal; symmetry.
        exact (dependee_restrict I (NSet.singleton m)
                 (realPreimage (inst_real I) (NSet.singleton m)) _ m y phi
                 (realPreimage_sub _ _) (realPreimage_cov _ _)
                 (preimageProvSubInst I _) Hm).
      Qed.

      Theorem versions_lookupSoft :
        forall I (alpha : Architecture.t) A,
          Debian.Reduction.versions (reduceInst I)
            (Debian.Reduction.Name.Soft (reduceClause alpha A)) =
          Debian.Reduction.versionsSoft (reduceClause alpha A).
      Proof. intros; reflexivity. Qed.

      Theorem dependees_lookupSoft :
        forall I (alpha : Architecture.t) A (m : N.t) (y : ReducedQualifier)
               (phi : Debian.VersionFormula.Formula),
          Debian.Reduction.dependees (reduceInst I)
            (Debian.Reduction.Name.Soft (reduceClause alpha A),
             Debian.Reduction.Version.Atom ((m, y), phi)) =
          let R_m := realPreimage (inst_real I) (NSet.singleton m) in
          let Pis := provPreimage (inst_prov I) (NSet.singleton m) in
          Debian.Reduction.dependees
            (Debian.MkInst (reduceReal R_m) Debian.DependencyRel.empty
              Debian.DependencyRel.empty
               (reduceProv R_m Pis (provClsPreimage (inst_cls I) R_m Pis))
               Debian.ConflictRel.empty (embedPkg (inst_root I)))
            (Debian.Reduction.Name.Soft (reduceClause alpha A),
             Debian.Reduction.Version.Atom ((m, y), phi)).
      Proof.
        intros I alpha A m y phi; cbv zeta.
        rewrite reduceProv_provClsPreimage.
        assert (Hm : NSet.In m (NSet.singleton m))
          by (apply NSet.singleton_spec; reflexivity).
        cbn [Debian.Reduction.dependees Debian.inst_real Debian.inst_prov].
        f_equal; symmetry.
        exact (dependee_restrict I (NSet.singleton m)
                 (realPreimage (inst_real I) (NSet.singleton m)) _ m y phi
                 (realPreimage_sub _ _) (realPreimage_cov _ _)
                 (preimageProvSubInst I _) Hm).
      Qed.

      Theorem versions_lookupSelector :
        forall I (alpha : Architecture.t) (m : N.t) (x : ArchitectureQualifier)
          (phi : Debian.VersionFormula.Formula),
          Debian.Reduction.versions (reduceInst I)
            (Debian.Reduction.Name.Selector (reduceAtom alpha (m, (x, phi)))) =
          let R_m := realPreimage (inst_real I) (NSet.singleton m) in
          let Pis := provPreimage (inst_prov I) (NSet.singleton m) in
          Debian.Reduction.versions
            (Debian.MkInst (reduceReal R_m) Debian.DependencyRel.empty
              Debian.DependencyRel.empty
               (reduceProv R_m Pis (provClsPreimage (inst_cls I) R_m Pis))
               Debian.ConflictRel.empty (embedPkg (inst_root I)))
            (Debian.Reduction.Name.Selector (reduceAtom alpha (m, (x, phi)))).
      Proof.
        intros I alpha m x phi; cbv zeta.
        rewrite reduceProv_provClsPreimage.
        remember (reduceAtom alpha (m, (x, phi))) as a' eqn:Ea.
        destruct a' as [[m' y] phi'].
        assert (Hm : NSet.In m' (NSet.singleton m)).
        { apply NSet.singleton_spec; unfold reduceAtom in Ea;
            cbn [aname fst] in Ea.
          injection Ea as Em _ _; exact Em. }
        assert (Hus := us_restrict I (NSet.singleton m)
                         (realPreimage (inst_real I) (NSet.singleton m))
                         _ m' y phi'
                         (realPreimage_sub _ _)
                         (realPreimage_cov _ _) (preimageProvSubInst I _) Hm).
        cbn [inst_real inst_prov] in Hus.
        cbn [Debian.Reduction.versions reduceInst Debian.inst_real
          Debian.inst_prov].
        exact (eq_sym Hus).
      Qed.

      Theorem dependees_lookupSelector :
        forall I (alpha : Architecture.t) (m : N.t) (x : ArchitectureQualifier)
          (phi : Debian.VersionFormula.Formula)
               (w : Debian.Reduction.Version.t),
          Debian.Reduction.dependees (reduceInst I)
            (Debian.Reduction.Name.Selector
              (reduceAtom alpha (m, (x, phi))), w) =
          let R_m := realPreimage (inst_real I) (NSet.singleton m) in
          let Pis := provPreimage (inst_prov I) (NSet.singleton m) in
          Debian.Reduction.dependees
            (Debian.MkInst (reduceReal R_m) Debian.DependencyRel.empty
              Debian.DependencyRel.empty
               (reduceProv R_m Pis (provClsPreimage (inst_cls I) R_m Pis))
               Debian.ConflictRel.empty (embedPkg (inst_root I)))
            (Debian.Reduction.Name.Selector
              (reduceAtom alpha (m, (x, phi))), w).
      Proof. intros I alpha m x phi w; destruct w; reflexivity. Qed.

    End Lookup.

    Theorem multiarch_debian_retraction : forall S,
        multiarchResolution (coreResolution S) = S.
    Proof.
      intro S; apply PackageSet.ext; intro q.
      rewrite mem_multiarchResolution; unfold coreResolution, reduceReal.
      exact (SOmr.mem_map_inj _ _ _ embedPkg_injective).
    Qed.

    Corollary multiarch_debian_core_retraction : forall I S,
        multiarchResolution
          (Debian.Reduction.debianResolution
             (Debian.Reduction.coreResolution (reduceInst I)
               (coreResolution S))) =
               S.
    Proof.
      intros I S.
      rewrite Debian.Reduction.debian_retraction.
      apply multiarch_debian_retraction.
    Qed.
  End Reduction.
End MultiarchDebian.
