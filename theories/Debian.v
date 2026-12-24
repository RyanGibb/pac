From Stdlib Require Import MSets Lia PeanoNat.
From PackageCalculus Require Import Prelude Core VersionFormula.
From PackageCalculus Require Signatures.

Create HintDb cmp_deb.
Create Rewrite HintDb cmp_deb.

Module Debian (N V : UsualOrderedType).
  Module VersionFormula := VersionFormula N V.
  Module Source := VersionFormula.Source.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.

  Inductive DTop : Type :=
  | DTVal (v : V.t)
  | DTTop.

  Module VFacts := UOTCompareFacts V.
  #[local] Hint Rewrite VFacts.compare_eq_iff : cmp_deb.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_antisym : cmp_deb.
  #[local] Hint Extern 1 => cmp_by VFacts.compare_lt_trans : cmp_deb.

  Module ProvidedVersionComp <: ComparableType.
    Definition t := DTop.
    Definition compare (x y : t) : comparison :=
      match x, y with
      | DTVal v1, DTVal v2 => V.compare v1 v2
      | DTVal _, DTTop => Lt
      | DTTop, DTVal _ => Gt
      | DTTop, DTTop => Eq
      end.
    Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
    Proof. cmp_eq_iff cmp_deb. Qed.
    Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
    Proof. cmp_antisym cmp_deb. Qed.
    Lemma compare_lt_trans : forall x y z,
        compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
    Proof. cmp_lt_trans cmp_deb. Qed.
  End ProvidedVersionComp.

  Module VersionFormulaEqb := UOTEqb VersionFormula.VersionFormulaOT.
  Definition vtMatchb (v : DTop) (phi : VersionFormula.Formula) : bool :=
    match v with
    | DTVal u => VersionFormula.satisfiesb u phi
    | DTTop => VersionFormulaEqb.eqb phi VersionFormula.FTop
    end.

  Module Atom := PairUOT N VersionFormula.VersionFormulaOT.

  Definition aname (a : Atom.t) : N.t := fst a.
  Definition aform (a : Atom.t) : VersionFormula.Formula := snd a.

  Module AtomSet := FSetUOT Atom.
  Module Clause := ListUOT Atom.
  Definition clauseAtoms (as_ : Clause.t) : AtomSet.t := AtomSet.ofList as_.

  Lemma mem_clauseAtoms : forall as_ a,
      AtomSet.In a (clauseAtoms as_) <-> List.In a as_.
  Proof. intros as_ a; apply AtomSet.mem_ofList. Qed.

  Module DependencyElt := PairUOT Package Clause.
  Module DependencyRel := FSetUOT DependencyElt.

  Module ProvidedVersionOT := UOTFromCompare ProvidedVersionComp.
  Module Provided := PairUOT N ProvidedVersionOT.
  Module ProvidesElt := PairUOT Package Provided.
  Module ProvidesRel := FSetUOT ProvidesElt.

  Module ConflictElt := PairUOT Package Atom.
  Module ConflictRel := FSetUOT ConflictElt.

  Definition Match (Pi : ProvidesRel.t) '((m, u) : Package.t)
      '((n, phi) : Atom.t)
      : Prop :=
    (m = n /\ VersionFormula.satisfiesb u phi = true) \/
    (exists v, ProvidesRel.In ((m, u), (n, v)) Pi /\ vtMatchb v phi = true).

  Module NEqb := UOTEqb N.
  Module PackageEqb := UOTEqb Package.

  Definition matchb (Pi : ProvidesRel.t) '((m, u) : Package.t) (a : Atom.t)
      : bool :=
    orb
      (andb (NEqb.eqb m (aname a))
        (VersionFormula.satisfiesb u (aform a)))
      (ProvidesRel.exists_ (fun '(p, (n, v)) =>
           andb (PackageEqb.eqb p (m, u))
             (andb (NEqb.eqb n (aname a)) (vtMatchb v (aform a))))
         Pi).

  Lemma matchb_iff : forall Pi q a, matchb Pi q a = true <-> Match Pi q a.
  Proof.
    intros Pi [m u] [n phi]; unfold matchb, Match, aname, aform.
    cbn [fst snd].
    rewrite Bool.orb_true_iff, Bool.andb_true_iff.
    rewrite ProvidesRel.exists_spec'.
    unfold ProvidesRel.Exists; split.
    - intros [[He Hv] | [e [He Hb]]].
      + left; split; [apply NEqb.eqb_true_iff; exact He | exact Hv].
      + right; destruct e as [q' [n' v]]; cbn beta iota in Hb.
        apply andb_prop in Hb; destruct Hb as [Hq Hb].
        apply andb_prop in Hb; destruct Hb as [Hn Hm].
        apply PackageEqb.eqb_true_iff in Hq as ->.
        apply NEqb.eqb_true_iff in Hn as ->.
        exists v; split; assumption.
    - intros [[He Hv] | [v [Hin Hm]]].
      + left; split; [apply NEqb.eqb_true_iff; exact He | exact Hv].
      + right; exists ((m, u), (n, v)); split; [exact Hin | cbn [fst snd]].
        rewrite PackageEqb.eqb_refl, NEqb.eqb_refl; cbn [andb]; exact Hm.
  Qed.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : DependencyRel.t
    ; inst_rec : DependencyRel.t
    ; inst_prov : ProvidesRel.t
    ; inst_conf : ConflictRel.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) : Prop :=
    { res_subset : PackageSet.Subset S (inst_real I)
    ; res_root_mem : PackageSet.In (inst_root I) S
    ; res_dep_closure :
        forall p, PackageSet.In p S ->
        forall as_, DependencyRel.In (p, as_) (inst_deps I) ->
        exists a, List.In a as_ /\
          exists q, PackageSet.In q S /\ Match (inst_prov I) q a
    ; res_conflict_avoidance :
        forall n v, PackageSet.In (n, v) S ->
        forall a, ConflictRel.In ((n, v), a) (inst_conf I) ->
        ~ exists m u, PackageSet.In (m, u) S /\ (m, u) <> (n, v) /\
            Match (inst_prov I) (m, u) a
    ; res_version_unique : Source.VersionUnique S }.

  Module Reduction.
    Module AtomFacts := UOTCompareFacts Atom.

    Module NFacts := UOTCompareFacts N.
    Module ClauseFacts := UOTCompareFacts Clause.
    Module ConflictEltFacts := UOTCompareFacts ConflictElt.
    #[local] Hint Rewrite AtomFacts.compare_eq_iff NFacts.compare_eq_iff
      ClauseFacts.compare_eq_iff ConflictEltFacts.compare_eq_iff : cmp_deb.
    #[local] Hint Extern 1 => cmp_by AtomFacts.compare_antisym : cmp_deb.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_antisym : cmp_deb.
    #[local] Hint Extern 1 => cmp_by ClauseFacts.compare_antisym : cmp_deb.
    #[local] Hint Extern 1 => cmp_by ConflictEltFacts.compare_antisym : cmp_deb.
    #[local] Hint Extern 1 => cmp_by AtomFacts.compare_lt_trans : cmp_deb.
    #[local] Hint Extern 1 => cmp_by NFacts.compare_lt_trans : cmp_deb.
    #[local] Hint Extern 1 => cmp_by ClauseFacts.compare_lt_trans : cmp_deb.
    #[local] Hint Extern 1 =>
      cmp_by ConflictEltFacts.compare_lt_trans : cmp_deb.

    Module ReducedN.
      Inductive name : Type :=
      | Orig (n : N.t)
      | Disjunct (as_ : Clause.t)
      | Soft (as_ : Clause.t)
      | Selector (a : Atom.t).
      Definition t := name.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig n1, Orig n2 => N.compare n1 n2
        | Orig _, _ => Lt
        | Disjunct _, Orig _ => Gt
        | Disjunct as_1, Disjunct as_2 => Clause.compare as_1 as_2
        | Disjunct _, _ => Lt
        | Soft _, Orig _ => Gt
        | Soft _, Disjunct _ => Gt
        | Soft as_1, Soft as_2 => Clause.compare as_1 as_2
        | Soft _, _ => Lt
        | Selector a1, Selector a2 => Atom.compare a1 a2
        | Selector _, _ => Gt
        end.
      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_deb. Qed.
      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_deb. Qed.
      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_deb. Qed.
    End ReducedN.

    Module ProviderVersion := PairUOT N V.
    Module ProviderVersionFacts := UOTCompareFacts ProviderVersion.
    #[local] Hint Rewrite ProviderVersionFacts.compare_eq_iff : cmp_deb.
    #[local] Hint Extern 1 =>
      cmp_by ProviderVersionFacts.compare_antisym : cmp_deb.
    #[local] Hint Extern 1 =>
      cmp_by ProviderVersionFacts.compare_lt_trans : cmp_deb.

    Module ReducedV.
      Inductive version : Type :=
      | Orig (v : V.t)
      | OfAtom (a : Atom.t)
      | Ref (m : N.t) (w : V.t)
      | RefReal (u : V.t)
      | Zero
      | Bot.
      Definition t := version.

      Definition compare (x y : t) : comparison :=
        match x, y with
        | Orig v1, Orig v2 => V.compare v1 v2
        | Orig _, _ => Lt
        | OfAtom _, Orig _ => Gt
        | OfAtom a1, OfAtom a2 => Atom.compare a1 a2
        | OfAtom _, _ => Lt
        | Ref m1 w1, Ref m2 w2 => ProviderVersion.compare (m1, w1) (m2, w2)
        | Ref _ _, Orig _ => Gt
        | Ref _ _, OfAtom _ => Gt
        | Ref _ _, _ => Lt
        | RefReal w1, RefReal w2 => V.compare w1 w2
        | RefReal _, Zero => Lt
        | RefReal _, Bot => Lt
        | RefReal _, _ => Gt
        | Zero, Bot => Lt
        | Zero, Zero => Eq
        | Zero, _ => Gt
        | Bot, Bot => Eq
        | Bot, _ => Gt
        end.
      Lemma compare_eq_iff : forall x y, compare x y = Eq <-> x = y.
      Proof. cmp_eq_iff cmp_deb. Qed.
      Lemma compare_antisym : forall x y, compare y x = CompOpp (compare x y).
      Proof. cmp_antisym cmp_deb. Qed.
      Lemma compare_lt_trans : forall x y z,
          compare x y = Lt -> compare y z = Lt -> compare x z = Lt.
      Proof. cmp_lt_trans cmp_deb. Qed.
    End ReducedV.

    Module ReducedN_OT := UOTFromCompare ReducedN.
    Module ReducedV_OT := UOTFromCompare ReducedV.
    Module Reduced := Core ReducedN_OT ReducedV_OT.

    Module SOvw := SetOps V ReducedV_OT VSet Reduced.VSet.
    Definition embedVS (vs : VSet.t) : Reduced.VSet.t :=
      SOvw.map ReducedV.Orig vs.

    Definition evalAt (R : PackageSet.t) (a : Atom.t) : VSet.t :=
      VersionFormula.eval (aform a) (Source.versions R (aname a)).

    Definition Prov (Pi : ProvidesRel.t) '((n, phi) : Atom.t) : Prop :=
      exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\
        vtMatchb v phi = true.

    Definition provb (Pi : ProvidesRel.t) (a : Atom.t) : bool :=
      ProvidesRel.exists_ (fun '(_, (n, v)) =>
          andb (NEqb.eqb n (aname a)) (vtMatchb v (aform a)))
        Pi.

    Lemma provb_iff : forall Pi a, provb Pi a = true <-> Prov Pi a.
    Proof.
      intros Pi [n phi]; unfold provb, Prov; cbn [fst snd].
      rewrite ProvidesRel.exists_spec'.
      unfold ProvidesRel.Exists; split.
      - intros [e [He Hb]]; destruct e as [[m w] [n' v]];
          cbn [aname aform fst snd] in Hb.
        apply andb_prop in Hb; destruct Hb as [Hn Hm].
        apply NEqb.eqb_true_iff in Hn as ->.
        exists m, w, v; split; assumption.
      - intros [m [w [v [Hin Hm]]]].
        exists ((m, w), (n, v)); split; [exact Hin | cbn [aname aform fst snd]].
        rewrite NEqb.eqb_refl; cbn [andb]; exact Hm.
    Qed.

    Module SOew := SetOps ProvidesElt ReducedV_OT ProvidesRel Reduced.VSet.
    Definition selectorVersions (R : PackageSet.t) (Pi : ProvidesRel.t)
        (a : Atom.t) :
        Reduced.VSet.t :=
      Reduced.VSet.union
        (SOvw.map (fun u => ReducedV.RefReal u) (evalAt R a))
        (SOew.filterMap (fun e =>
             if andb (NEqb.eqb (fst (snd e)) (aname a))
                  (vtMatchb (snd (snd e)) (aform a))
             then Some (ReducedV.Ref (fst (fst e)) (snd (fst e)))
             else None)
           Pi).

    Definition dependee (R : PackageSet.t) (Pi : ProvidesRel.t) (a : Atom.t) :
        ReducedN.t * Reduced.VSet.t :=
      if provb Pi a
      then (ReducedN.Selector a, selectorVersions R Pi a)
      else (ReducedN.Orig (aname a), embedVS (evalAt R a)).

    Module NSet := Source.NSet.
    Module SOan := SetOps Atom N AtomSet NSet.
    Definition clauseNames (as_ : Clause.t) : NSet.t :=
      SOan.map (fun '(n, _) => n) (clauseAtoms as_).

    Module SOgn := SetOps ConflictElt N ConflictRel NSet.
    Module SOpin := SetOps ProvidesElt N ProvidesRel NSet.

    Module SOrn := SetOps Package N PackageSet NSet.
    Definition repoNames (R : PackageSet.t) : NSet.t := SOrn.map fst R.

    Module SOaw := SetOps Atom ReducedV_OT AtomSet Reduced.VSet.
    Definition versionsDisj (as_ : Clause.t) : Reduced.VSet.t :=
      SOaw.map (fun a => ReducedV.OfAtom a) (clauseAtoms as_).

    Definition versionsSoft (as_ : Clause.t) : Reduced.VSet.t :=
      Reduced.VSet.add ReducedV.Zero (versionsDisj as_).

    Definition allClauses (D Dopt : DependencyRel.t) : DependencyRel.t :=
        DependencyRel.union D Dopt.

    Definition complement (R : PackageSet.t) (Pi : ProvidesRel.t)
        (a : Atom.t) (m : N.t)
      : Reduced.VSet.t :=
      Reduced.VSet.add ReducedV.Bot
        (embedVS (VSet.filter (fun w => negb (matchb Pi (m, w) a))
                    (Source.versions R m))).

    Definition confNames (R : PackageSet.t) (Pi : ProvidesRel.t)
        (a : Atom.t) : NSet.t :=
      SOrn.filterMap (fun q => if matchb Pi q a then Some (fst q) else None) R.

    Module ProvidesRelFibred :=
      FibredLabelledRel Package N ProvidedVersionOT ProvidesElt ProvidesRel.
    Module SOnd := SetOps N Reduced.Dependee NSet Reduced.DependeeSet.
    Definition confEdges (R : PackageSet.t) (Pi : ProvidesRel.t) (p : Package.t)
        (a : Atom.t) : Reduced.DependeeSet.t :=
      let Pi := ProvidesRelFibred.nodeFibre Pi (aname a) in
      SOnd.filterMap
        (fun m =>
           if NEqb.eqb m (fst p) then None
           else Some (ReducedN.Orig m, complement R Pi a m))
        (confNames R Pi a).

    Definition versions (I : Inst) (n : ReducedN.t) : Reduced.VSet.t :=
      match n with
      | ReducedN.Orig n =>
          let vs := Source.versions (inst_real I) n in
          if VSet.is_empty vs then Reduced.VSet.empty
          else Reduced.VSet.add ReducedV.Bot (embedVS vs)
      | ReducedN.Disjunct as_ => versionsDisj as_
      | ReducedN.Soft as_ => versionsSoft as_
      | ReducedN.Selector a => selectorVersions (inst_real I) (inst_prov I) a
      end.

    Module SOde :=
      SetOps DependencyElt Reduced.Dependee DependencyRel Reduced.DependeeSet.
    Module SOge :=
      SetOps ConflictElt Reduced.Dependee ConflictRel Reduced.DependeeSet.
    Definition dependees (I : Inst) (p : Reduced.Package.t) :
        Reduced.DependeeSet.t :=
      match p with
      | (ReducedN.Orig n, ReducedV.Orig v) =>
          Reduced.DependeeSet.union
            (SOde.filterMap (fun c =>
                 if Package.eq_dec (fst c) (n, v)
                 then if AtomSet.cardinal (clauseAtoms (snd c)) =? 1
                      then match AtomSet.min_elt (clauseAtoms (snd c)) with
                           | Some a =>
                               Some (dependee (inst_real I) (inst_prov I) a)
                           | None => None
                           end
                      else Some (ReducedN.Disjunct (snd c),
                                 versionsDisj (snd c))
                 else None)
               (inst_deps I))
            (Reduced.DependeeSet.union
               (SOde.filterMap (fun c =>
                    if Package.eq_dec (fst c) (n, v)
                    then Some (ReducedN.Soft (snd c), versionsSoft (snd c))
                    else None)
                  (inst_rec I))
               (SOge.unionMap (fun e =>
                    if Package.eq_dec (fst e) (n, v)
                    then confEdges (inst_real I) (inst_prov I) (n, v) (snd e)
                    else Reduced.DependeeSet.empty)
                  (inst_conf I)))
      | (ReducedN.Disjunct _, ReducedV.OfAtom a) =>
          Reduced.DependeeSet.singleton (dependee (inst_real I) (inst_prov I) a)
      | (ReducedN.Soft _, ReducedV.OfAtom a) =>
          Reduced.DependeeSet.singleton (dependee (inst_real I) (inst_prov I) a)
      | (ReducedN.Selector _, ReducedV.Ref m w) =>
          Reduced.DependeeSet.singleton
            (ReducedN.Orig m, Reduced.VSet.singleton (ReducedV.Orig w))
      | (ReducedN.Selector a, ReducedV.RefReal u) =>
          Reduced.DependeeSet.singleton
            (ReducedN.Orig (aname a), Reduced.VSet.singleton (ReducedV.Orig u))
      | _ => Reduced.DependeeSet.empty
      end.

    Definition embedPkg (p : Package.t) : Reduced.Package.t :=
      (ReducedN.Orig (fst p), ReducedV.Orig (snd p)).

    Module SOrp := SetOps Package Reduced.Package PackageSet Reduced.PackageSet.
    Definition realOrig (R : PackageSet.t) : Reduced.PackageSet.t :=
      SOrp.map embedPkg R.

    Module SOap := SetOps Atom Reduced.Package AtomSet Reduced.PackageSet.
    Definition disjunctAtoms (as_ : Clause.t) : Reduced.PackageSet.t :=
      SOap.map (fun a => (ReducedN.Disjunct as_, ReducedV.OfAtom a))
        (clauseAtoms as_).

    Module SOcp :=
      SetOps DependencyElt Reduced.Package DependencyRel Reduced.PackageSet.
    Definition realDisjunct (D : DependencyRel.t) : Reduced.PackageSet.t :=
      SOcp.unionMap (fun '(_, as_) =>
          if 2 <=? AtomSet.cardinal (clauseAtoms as_)
          then disjunctAtoms as_
          else Reduced.PackageSet.empty)
        D.

    Definition softAtoms (as_ : Clause.t) : Reduced.PackageSet.t :=
      SOap.map (fun a => (ReducedN.Soft as_, ReducedV.OfAtom a))
        (clauseAtoms as_).

    Definition realSoft (Dopt : DependencyRel.t) : Reduced.PackageSet.t :=
      SOcp.unionMap (fun '(_, as_) =>
          Reduced.PackageSet.add (ReducedN.Soft as_, ReducedV.Zero)
            (softAtoms as_))
        Dopt.

    Module SOwp :=
      SetOps ReducedV_OT Reduced.Package Reduced.VSet Reduced.PackageSet.
    Definition selectorVers (a : Atom.t) (vs : Reduced.VSet.t) :
        Reduced.PackageSet.t :=
      SOwp.map (fun v => (ReducedN.Selector a, v)) vs.

    Definition selectorAtoms (R : PackageSet.t) (Pi : ProvidesRel.t)
        (as_ : Clause.t) :
        Reduced.PackageSet.t :=
      SOap.unionMap (fun a =>
          if provb Pi a
          then selectorVers a (selectorVersions R Pi a)
          else Reduced.PackageSet.empty)
        (clauseAtoms as_).

    Definition realSelector (R : PackageSet.t) (D : DependencyRel.t)
        (Pi : ProvidesRel.t) :
        Reduced.PackageSet.t :=
      SOcp.unionMap (fun '(_, as_) => selectorAtoms R Pi as_) D.

    Module SOnt := SetOps N Reduced.Package NSet Reduced.PackageSet.
    Definition absentPkgs (ns : NSet.t) : Reduced.PackageSet.t :=
      SOnt.map (fun n => (ReducedN.Orig n, ReducedV.Bot)) ns.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union (realOrig (inst_real I))
        (Reduced.PackageSet.union (realDisjunct (inst_deps I))
           (Reduced.PackageSet.union (realSoft (inst_rec I))
              (Reduced.PackageSet.union
                 (realSelector (inst_real I)
                    (allClauses (inst_deps I) (inst_rec I)) (inst_prov I))
                 (absentPkgs (repoNames (inst_real I)))))).

    Module SOee :=
      SetOps Reduced.Dependee Reduced.DependencyElt Reduced.DependeeSet
      Reduced.DependencyRel.
    Definition depEdges (p : Reduced.Package.t) (es : Reduced.DependeeSet.t) :
        Reduced.DependencyRel.t :=
      SOee.map (fun e => (p, e)) es.

    Module SOse :=
      SetOps Reduced.Package Reduced.DependencyElt Reduced.PackageSet
      Reduced.DependencyRel.
    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      SOse.unionMap (fun p => depEdges p (dependees I p)) (reduceReal I).

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I) (embedPkg (inst_root I)).

    Lemma mem_selectorVersions :
        forall R Pi (n : N.t) (phi : VersionFormula.Formula) u',
        Reduced.VSet.In u' (selectorVersions R Pi (n, phi)) <->
        (exists u, VSet.In u (evalAt R (n, phi)) /\ u' = ReducedV.RefReal u) \/
        (exists m w v, ProvidesRel.In ((m, w), (n, v)) Pi /\
           vtMatchb v phi = true /\ u' = ReducedV.Ref m w).
    Proof.
      intros R Pi n phi u'; unfold selectorVersions; cbn [aname aform fst snd].
      rewrite Reduced.VSet.union_spec, SOvw.mem_map, SOew.mem_filterMap.
      split.
      - intros [[u [Hu Hy]] | [[[m w] [n' v]] [He Hy]]].
        + left; exists u; split; assumption.
        + cbn [fst snd] in Hy.
          destruct (andb (NEqb.eqb n' n) (vtMatchb v phi)) eqn:Hc;
            [| discriminate].
          apply andb_prop in Hc; destruct Hc as [Hn Hm].
          apply NEqb.eqb_true_iff in Hn as ->.
          injection Hy as <-.
          right; exists m, w, v; repeat split; assumption.
      - intros [[u [Hu ->]] | [m [w [v [Hin [Hm ->]]]]]].
        + left; exists u; split; [exact Hu | reflexivity].
        + right; exists ((m, w), (n, v)); split;
            [exact Hin | cbn [fst snd]].
          rewrite NEqb.eqb_refl, Hm; reflexivity.
    Qed.

    Lemma allClauses_inL : forall D Dopt (p : Package.t) as_,
        DependencyRel.In (p, as_) D ->
          DependencyRel.In (p, as_) (allClauses D Dopt).
    Proof. intros D Dopt p as_ H; apply DependencyRel.union_spec; left;
      exact H. Qed.

    Lemma allClauses_inR : forall D Dopt (p : Package.t) as_,
        DependencyRel.In (p, as_) Dopt ->
          DependencyRel.In (p, as_) (allClauses D Dopt).
    Proof. intros D Dopt p as_ H; apply DependencyRel.union_spec; right;
      exact H. Qed.

    Lemma mem_clauseNames : forall as_ (n : N.t),
        NSet.In n (clauseNames as_) <->
          exists phi, AtomSet.In (n, phi) (clauseAtoms as_).
    Proof.
      intros as_ n; unfold clauseNames; rewrite SOan.mem_map.
      split.
      - intros [[m phi] [Ha Hn]].
        cbn beta iota in Hn; subst m; exists phi; exact Ha.
      - intros [phi Ha].
        exists (n, phi); split; [exact Ha | reflexivity].
    Qed.

    Lemma mem_repoNames : forall R (n : N.t),
        NSet.In n (repoNames R) <-> exists v, PackageSet.In (n, v) R.
    Proof.
      intros R n; unfold repoNames; rewrite SOrn.mem_map.
      split; [intros [[m v] [HR Hm]]; cbn [fst] in Hm; subst m; eauto |].
      intros [v HR]; exists (n, v); auto.
    Qed.

    Lemma mem_absentPkgs : forall ns (p : Reduced.Package.t),
        Reduced.PackageSet.In p (absentPkgs ns) <->
        exists n, NSet.In n ns /\ p = (ReducedN.Orig n, ReducedV.Bot).
    Proof. intros ns p; unfold absentPkgs; apply SOnt.mem_map. Qed.

    Lemma mem_complement : forall R Pi a m (w' : ReducedV.t),
        Reduced.VSet.In w' (complement R Pi a m) <->
        w' = ReducedV.Bot \/
        exists w, PackageSet.In (m, w) R /\ matchb Pi (m, w) a = false /\
                  w' = ReducedV.Orig w.
    Proof.
      intros R Pi a m w'; unfold complement.
      rewrite SOvw.add_in; unfold embedVS; rewrite SOvw.mem_map.
      split.
      - intros [-> | [w [Hu ->]]]; [left; reflexivity | right].
        apply VSet.filter_spec' in Hu; destruct Hu as [Hu Hm].
        apply Bool.negb_true_iff in Hm.
        exists w; split; [apply Source.mem_versions; exact Hu | auto].
      - intros [-> | [w [HR [Hm ->]]]]; [left; reflexivity | right].
        exists w; split; [| reflexivity].
        apply VSet.filter_spec'; split;
          [apply Source.mem_versions; exact HR
          | apply Bool.negb_true_iff; exact Hm].
    Qed.

    Lemma mem_confNames : forall R Pi a (m : N.t),
        NSet.In m (confNames R Pi a) <->
        exists u, PackageSet.In (m, u) R /\ matchb Pi (m, u) a = true.
    Proof.
      intros R Pi a m; unfold confNames; rewrite SOrn.mem_filterMap_if.
      split; [intros [[m' u] [HR [Hm ->]]]; exists u; auto |].
      intros [u [HR Hm]]; exists (m, u); auto.
    Qed.

    Lemma matchb_nodeFibre :
        forall Pi q (n : N.t) (phi : VersionFormula.Formula),
        matchb (ProvidesRelFibred.nodeFibre Pi n) q (n, phi) =
          matchb Pi q (n, phi).
    Proof.
      intros Pi [m' u] n phi; unfold matchb; f_equal.
      apply ProvidesRel.exists_restrict;
        [apply ProvidesRelFibred.nodeFibre_subset |].
      intros [q' [m v]] Hin Hb; cbn beta iota in Hb.
      apply andb_prop in Hb; destruct Hb as [_ Hb].
      apply andb_prop in Hb; destruct Hb as [Hn _].
      apply ProvidesRelFibred.mem_nodeFibre; split;
        [exact Hin | apply NEqb.eqb_true_iff; exact Hn].
    Qed.

    Lemma mem_confEdges :
      forall R Pi (n : N.t) (v : V.t) a (h : Reduced.Dependee.t),
        Reduced.DependeeSet.In h (confEdges R Pi (n, v) a) <->
        exists m, NSet.In m (confNames R Pi a) /\ m <> n /\
                   h = (ReducedN.Orig m, complement R Pi a m).
    Proof.
      intros R Pi n v a h; unfold confEdges; cbv zeta; cbn [fst].
      assert (HN : confNames R (ProvidesRelFibred.nodeFibre Pi (aname a)) a =
                   confNames R Pi a).
      { destruct a as [n' phi]; cbn [aname fst].
        apply NSet.ext; intro m; rewrite !mem_confNames.
        split; intros [u [HR Hm]]; exists u; rewrite matchb_nodeFibre in *;
          auto. }
      assert (HC : forall m,
                 complement R (ProvidesRelFibred.nodeFibre Pi (aname a)) a m =
                 complement R Pi a m).
      { destruct a as [n' phi]; cbn [aname fst].
        intro m; apply Reduced.VSet.ext; intro w; rewrite !mem_complement.
        apply or_iff_compat_l.
        split; intros [u [HR [Hm Hw]]]; exists u; rewrite matchb_nodeFibre in *;
          auto. }
      rewrite HN, SOnd.mem_filterMap.
      split.
      - intros [m [Hqn Hf]].
        destruct (NEqb.eqb m n) eqn:Hn; [discriminate |].
        injection Hf as <-.
        exists m; split; [exact Hqn |].
        split; [apply NEqb.eqb_false_iff; exact Hn | rewrite HC; reflexivity].
      - intros [m [Hqn [Hn ->]]]; exists m; split; [exact Hqn |].
        replace (NEqb.eqb m n) with false
          by (symmetry; apply NEqb.eqb_false_iff; exact Hn).
        rewrite HC; reflexivity.
    Qed.

    Lemma mem_realOrig : forall R p,
        Reduced.PackageSet.In p (realOrig R) <->
        exists n v, PackageSet.In (n, v) R /\ p =
          (ReducedN.Orig n, ReducedV.Orig v).
    Proof.
      intros R p; unfold realOrig; rewrite SOrp.mem_map.
      split.
      - intros [[n v] [Hp Hy]]; unfold embedPkg in Hy; cbn [fst snd] in Hy.
        exists n, v; split; assumption.
      - intros [n [v [Hp ->]]]; exists (n, v); split; [exact Hp | reflexivity].
    Qed.

    Lemma mem_disjunctAtoms : forall as_ p,
        Reduced.PackageSet.In p (disjunctAtoms as_) <->
        exists a, AtomSet.In a (clauseAtoms as_) /\
          p = (ReducedN.Disjunct as_, ReducedV.OfAtom a).
    Proof.
      intros as_ p; unfold disjunctAtoms; rewrite SOap.mem_map; tauto.
    Qed.

    Lemma mem_realDisjunct : forall D q,
        Reduced.PackageSet.In q (realDisjunct D) <->
        exists p as_, DependencyRel.In (p, as_) D /\
          (2 <=? AtomSet.cardinal (clauseAtoms as_)) = true /\
          exists a, AtomSet.In a (clauseAtoms as_) /\
            q = (ReducedN.Disjunct as_, ReducedV.OfAtom a).
    Proof.
      intros D q; unfold realDisjunct; rewrite SOcp.mem_unionMap.
      split.
      - intros [[p as_] [Hc Hy]]; cbn beta iota in Hy.
        apply SOcp.in_if_empty in Hy as [Hcard Hy].
        apply mem_disjunctAtoms in Hy; eauto.
      - intros [p [as_ [Hc [Hcard Ha]]]].
        exists (p, as_); split; [exact Hc | cbn beta iota].
        apply SOcp.in_if_empty; rewrite mem_disjunctAtoms; auto.
    Qed.

    Lemma mem_versionsSoft : forall as_ v,
        Reduced.VSet.In v (versionsSoft as_) <->
        v = ReducedV.Zero \/
        exists a, AtomSet.In a (clauseAtoms as_) /\ v = ReducedV.OfAtom a.
    Proof.
      intros as_ v; unfold versionsSoft, versionsDisj.
      rewrite SOvw.add_in, SOaw.mem_map; reflexivity.
    Qed.

    Lemma mem_softAtoms : forall as_ p,
        Reduced.PackageSet.In p (softAtoms as_) <->
        exists a, AtomSet.In a (clauseAtoms as_) /\
          p = (ReducedN.Soft as_, ReducedV.OfAtom a).
    Proof.
      intros as_ p; unfold softAtoms; rewrite SOap.mem_map; tauto.
    Qed.

    Lemma mem_realSoft : forall Dopt q,
        Reduced.PackageSet.In q (realSoft Dopt) <->
        exists p as_, DependencyRel.In (p, as_) Dopt /\
          (q = (ReducedN.Soft as_, ReducedV.Zero) \/
           exists a, AtomSet.In a (clauseAtoms as_) /\
             q = (ReducedN.Soft as_, ReducedV.OfAtom a)).
    Proof.
      intros Dopt q; unfold realSoft; rewrite SOcp.mem_unionMap.
      split.
      - intros [[p as_] [Hc Hy]]; cbn beta iota in Hy.
        rewrite SOcp.add_in, mem_softAtoms in Hy; eauto.
      - intros [p [as_ [Hc Hy]]].
        exists (p, as_); split; [exact Hc | cbn beta iota].
        rewrite SOcp.add_in, mem_softAtoms; exact Hy.
    Qed.

    Lemma mem_selectorVers : forall a vs p,
        Reduced.PackageSet.In p (selectorVers a vs) <->
        exists v, Reduced.VSet.In v vs /\ p = (ReducedN.Selector a, v).
    Proof.
      intros a vs p; unfold selectorVers; rewrite SOwp.mem_map; tauto.
    Qed.

    Lemma mem_selectorAtoms : forall R Pi as_ p,
        Reduced.PackageSet.In p (selectorAtoms R Pi as_) <->
        exists a, AtomSet.In a (clauseAtoms as_) /\ provb Pi a = true /\
          exists v, Reduced.VSet.In v (selectorVersions R Pi a) /\
            p = (ReducedN.Selector a, v).
    Proof.
      intros R Pi as_ p; unfold selectorAtoms; rewrite SOap.mem_unionMap_if.
      split; intros [a [Ha [Hp Hy]]]; exists a; rewrite mem_selectorVers in *;
        auto.
    Qed.

    Lemma mem_realSelector : forall R D Pi q,
        Reduced.PackageSet.In q (realSelector R D Pi) <->
        exists p as_, DependencyRel.In (p, as_) D /\
          exists a, AtomSet.In a (clauseAtoms as_) /\ provb Pi a = true /\
            exists v, Reduced.VSet.In v (selectorVersions R Pi a) /\
              q = (ReducedN.Selector a, v).
    Proof.
      intros R D Pi q; unfold realSelector; rewrite SOcp.mem_unionMap.
      split; [intros [[p as_] [Hc Hy]] | intros [p [as_ [Hc Hy]]];
              exists (p, as_)]; cbn beta iota in *;
        rewrite mem_selectorAtoms in *; eauto.
    Qed.

    Lemma versions_orig_spec : forall I n v',
        Reduced.VSet.In v' (versions I (ReducedN.Orig n)) <->
        (exists v, PackageSet.In (n, v) (inst_real I) /\ v' =
         ReducedV.Orig v) \/
        ((exists v, PackageSet.In (n, v) (inst_real I)) /\ v' = ReducedV.Bot).
    Proof.
      intros I n v'; cbn [versions].
      destruct (VSet.is_empty (Source.versions (inst_real I) n)) eqn:He.
      - apply VSet.is_empty_spec in He.
        split; [intro H; exfalso; exact (SOvw.empty_in _ H) |].
        intros [[v [Hv _]] | [[v Hv] _]];
          exfalso; apply (He v), Source.mem_versions; exact Hv.
      - assert (Hne : exists v, PackageSet.In (n, v) (inst_real I)).
        { destruct (VSet.choose (Source.versions (inst_real I) n)) as
            [v |] eqn:Hc.
          - exists v; apply Source.mem_versions, VSet.choose_spec1; exact Hc.
          - apply VSet.choose_spec2, VSet.is_empty_spec in Hc; congruence. }
        rewrite SOvw.add_in; unfold embedVS; rewrite SOvw.mem_map.
        split.
        + intros [-> | [v [Hv ->]]]; [right; auto | left].
          exists v; split; [apply Source.mem_versions; exact Hv | reflexivity].
        + intros [[v [Hv ->]] | [_ ->]]; [right | left; reflexivity].
          exists v; split; [apply Source.mem_versions; exact Hv | reflexivity].
    Qed.

    Lemma mem_reduceReal : forall I (n : ReducedN.t) (v : ReducedV.t),
        Reduced.PackageSet.In (n, v) (reduceReal I) ->
          Reduced.VSet.In v (versions I n).
    Proof.
      intros I n v H; unfold reduceReal in H.
      rewrite !Reduced.PackageSet.union_spec, mem_realOrig, mem_realDisjunct,
        mem_realSoft, mem_realSelector, mem_absentPkgs in H.
      setoid_rewrite mem_repoNames in H.
      destruct n; [apply versions_orig_spec | cbn [versions] ..];
        rewrite ?mem_versionsSoft;
        try (unfold versionsDisj; rewrite SOaw.mem_map);
        repeat match goal with
               | H : _ \/ _ |- _ => destruct H
               | H : exists _, _ |- _ => destruct H
               | H : _ /\ _ |- _ => destruct H
               end;
        mem_destruct; try discriminate; eauto 20.
    Qed.

    Lemma mem_reduceDeps :
        forall I (p : Reduced.Package.t) (h : Reduced.Dependee.t),
        Reduced.DependencyRel.In (p, h) (reduceDeps I) <->
        Reduced.PackageSet.In p (reduceReal I) /\
        Reduced.DependeeSet.In h (dependees I p).
    Proof.
      intros I p [n vs]; unfold reduceDeps;
        rewrite SOse.mem_unionMap.
      split.
      - intros [p0 [Hs0 Hy]]; cbn beta iota in Hy.
        unfold depEdges in Hy; apply SOee.mem_map in Hy.
        destruct Hy as [e [He Hy]].
        injection Hy as -> He2.
        rewrite <- He2 in He.
        split; assumption.
      - intros [Hs He].
        exists p; split; [exact Hs | cbn beta iota].
        unfold depEdges; apply SOee.mem_map.
        exists (n, vs); split; [exact He | reflexivity].
    Qed.

    Definition tryInvPkg (p : Reduced.Package.t) : option Package.t :=
      match p with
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
    Definition debianResolution (S : Reduced.PackageSet.t) : PackageSet.t :=
      SOtp.filterMap tryInvPkg S.

    Lemma mem_debianResolution :
        forall (S : Reduced.PackageSet.t) (p : Package.t),
        PackageSet.In p (debianResolution S) <->
          Reduced.PackageSet.In (embedPkg p) S.
    Proof.
      unfold debianResolution.
      exact (SOtp.mem_filterMap_inv tryInvPkg embedPkg tryInvPkg_embed
               tryInvPkg_some).
    Qed.

    Lemma dependees_orig_spec : forall I (n : N.t) (v : V.t) h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.Orig n, ReducedV.Orig v)) <->
        (exists as_, DependencyRel.In ((n, v), as_) (inst_deps I) /\
           (((AtomSet.cardinal (clauseAtoms as_) =? 1) = true /\
             exists a, AtomSet.min_elt (clauseAtoms as_) = Some a /\
               h = dependee (inst_real I) (inst_prov I) a) \/
            ((AtomSet.cardinal (clauseAtoms as_) =? 1) = false /\
             h = (ReducedN.Disjunct as_, versionsDisj as_)))) \/
        (exists as_, DependencyRel.In ((n, v), as_) (inst_rec I) /\
           h = (ReducedN.Soft as_, versionsSoft as_)) \/
        (exists a m, ConflictRel.In ((n, v), a) (inst_conf I) /\
           NSet.In m (confNames (inst_real I) (inst_prov I) a) /\ m <> n /\
           h = (ReducedN.Orig m, complement (inst_real I) (inst_prov I) a m)).
    Proof.
      intros I n v h; cbn [dependees].
      rewrite !Reduced.DependeeSet.union_spec, !SOde.mem_filterMap,
        SOge.mem_unionMap.
      split.
      - intros [[[p as_] [Hc Hh]] |
                [[[p as_] [Hr Hh]] |
                 [[p a] [He Hh]]]];
          cbn [fst snd] in Hh.
        + destruct (Package.eq_dec p (n, v)) as [-> | NE]; [| discriminate].
          destruct (AtomSet.cardinal (clauseAtoms as_) =? 1) eqn:Hcard.
          * destruct (AtomSet.min_elt (clauseAtoms as_)) as [a0 |] eqn:Hmin;
              [| discriminate].
            injection Hh as <-.
            left; exists as_; split; [exact Hc |].
            left; split; [exact Hcard |].
            exists a0; split; [exact Hmin | reflexivity].
          * injection Hh as <-.
            left; exists as_; split; [exact Hc |].
            right; split; [exact Hcard | reflexivity].
        + destruct (Package.eq_dec p (n, v)) as [-> | NE]; [| discriminate].
          injection Hh as <-.
          right; left; exists as_; split; [exact Hr | reflexivity].
        + destruct (Package.eq_dec p (n, v)) as [-> | NE];
            [| exfalso; exact (SOde.empty_in _ Hh)].
          apply mem_confEdges in Hh; destruct Hh as [m [Hqn [Hne ->]]].
          right; right; exists a, m.
          split; [exact He | split; [exact Hqn | split; [exact Hne |]]].
          reflexivity.
      - intros [[as_ [HA Hcase]] |
                [[as_ [HA ->]] |
                 [a0 [m [Ha0 [Hqn [Hne ->]]]]]]].
        + left; exists ((n, v), as_); split; [exact HA |].
          cbn [fst snd]; rewrite dec_refl.
          destruct Hcase as [[Hcard [a0 [Hmin ->]]] | [Hcard ->]];
            rewrite Hcard; [rewrite Hmin |]; reflexivity.
        + right; left; exists ((n, v), as_); split; [exact HA |].
          cbn [fst snd]; rewrite dec_refl; reflexivity.
        + right; right; exists ((n, v), a0); split; [exact Ha0 |].
          cbn [fst snd]; rewrite dec_refl.
          apply mem_confEdges; exists m.
          split; [exact Hqn | split; [exact Hne | reflexivity]].
    Qed.

    Lemma dependees_disjunct_spec : forall I as_ a h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.Disjunct as_, ReducedV.OfAtom a)) <->
        h = dependee (inst_real I) (inst_prov I) a.
    Proof. intros; apply SOde.singleton_in. Qed.

    Lemma dependees_soft_spec : forall I as_ a h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.Soft as_, ReducedV.OfAtom a)) <->
        h = dependee (inst_real I) (inst_prov I) a.
    Proof. intros; apply SOde.singleton_in. Qed.

    Lemma dependees_soft_escape : forall I as_,
        dependees I (ReducedN.Soft as_, ReducedV.Zero) =
        Reduced.DependeeSet.empty.
    Proof. reflexivity. Qed.

    Lemma dependees_selector_spec : forall I a (m : N.t) (w : V.t) h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.Selector a, ReducedV.Ref m w)) <->
        h = (ReducedN.Orig m, Reduced.VSet.singleton (ReducedV.Orig w)).
    Proof. intros; apply SOde.singleton_in. Qed.

    Lemma dependees_selector_real_spec :
      forall I (n : N.t) (phi : VersionFormula.Formula) (u : V.t) h,
        Reduced.DependeeSet.In h
          (dependees I (ReducedN.Selector (n, phi), ReducedV.RefReal u)) <->
        h = (ReducedN.Orig n, Reduced.VSet.singleton (ReducedV.Orig u)).
    Proof. intros; apply SOde.singleton_in. Qed.

    Lemma cardinal_in : forall as_ (a : Atom.t),
        AtomSet.In a (clauseAtoms as_) ->
        1 <= AtomSet.cardinal (clauseAtoms as_).
    Proof.
      intros as_ a Ha.
      rewrite AtomSet.cardinal_spec.
      apply SOap.elements_in in Ha.
      destruct (AtomSet.elements (clauseAtoms as_)); [destruct Ha | cbn; lia].
    Qed.

    Theorem debian_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I (debianResolution S).
    Proof.
      unfold reduce.
      intros I S [Hsub Hroot Hdep Huniq].
      assert (Hdependee : forall (p : Reduced.Package.t) (a : Atom.t),
          Reduced.PackageSet.In p S ->
          Reduced.DependeeSet.In (dependee (inst_real I) (inst_prov I) a)
            (dependees I p) ->
          exists q, PackageSet.In q (debianResolution S) /\
            Match (inst_prov I) q a).
      { intros p [n phi] HpS Hedge.
        assert (HpReal := Hsub _ HpS).
        unfold dependee in Hedge.
        destruct (provb (inst_prov I) (n, phi)) eqn:Hpb; rewrite ?Hpb in Hedge.
        - assert (Hd : Reduced.DependencyRel.In
              (p, (ReducedN.Selector (n, phi),
                   selectorVersions (inst_real I) (inst_prov I) (n, phi)))
              (reduceDeps I))
            by (apply mem_reduceDeps; split; [exact HpReal | exact Hedge]).
          destruct (Hdep _ HpS _ _ Hd) as [v [Hv HvS]].
          apply mem_selectorVersions in Hv.
          destruct Hv as [[u [Hu ->]] | [m0 [u0 [v' [Hin [Hv' ->]]]]]].
          + assert (Hedge2 : Reduced.DependeeSet.In
                (ReducedN.Orig n, Reduced.VSet.singleton (ReducedV.Orig u))
                (dependees I
                   (ReducedN.Selector (n, phi), ReducedV.RefReal u)))
              by (apply dependees_selector_real_spec; reflexivity).
            assert (Hd2 : Reduced.DependencyRel.In
                ((ReducedN.Selector (n, phi), ReducedV.RefReal u),
                 (ReducedN.Orig n, Reduced.VSet.singleton (ReducedV.Orig u)))
                (reduceDeps I))
              by (apply mem_reduceDeps; split;
                  [apply Hsub; exact HvS | exact Hedge2]).
            destruct (Hdep _ HvS _ _ Hd2) as [v2 [Hv2 Hv2S]].
            apply Reduced.VSet.singleton_spec in Hv2; rewrite Hv2 in Hv2S.
            exists (n, u); split.
            { apply mem_debianResolution; exact Hv2S. }
            { left; cbn [aname aform fst snd]; split; [reflexivity |].
              unfold evalAt, VersionFormula.eval in Hu;
                apply VSet.filter_spec' in Hu.
              destruct Hu as [_ Hh]; exact Hh. }
          + assert (Hedge2 : Reduced.DependeeSet.In
                (ReducedN.Orig m0, Reduced.VSet.singleton (ReducedV.Orig u0))
                (dependees I
                   (ReducedN.Selector (n, phi), ReducedV.Ref m0 u0)))
              by (apply dependees_selector_spec; reflexivity).
            assert (Hd2 : Reduced.DependencyRel.In
                ((ReducedN.Selector (n, phi), ReducedV.Ref m0 u0),
                 (ReducedN.Orig m0, Reduced.VSet.singleton (ReducedV.Orig u0)))
                (reduceDeps I))
              by (apply mem_reduceDeps; split;
                  [apply Hsub; exact HvS | exact Hedge2]).
            destruct (Hdep _ HvS _ _ Hd2) as [v2 [Hv2 Hv2S]].
            apply Reduced.VSet.singleton_spec in Hv2; rewrite Hv2 in Hv2S.
            exists (m0, u0); split.
            { apply mem_debianResolution; exact Hv2S. }
            { right; exists v'; split; [exact Hin | exact Hv']. }
        - assert (Hd : Reduced.DependencyRel.In
              (p, (ReducedN.Orig n, embedVS (evalAt (inst_real I) (n, phi))))
              (reduceDeps I))
            by (apply mem_reduceDeps; split; [exact HpReal | exact Hedge]).
          destruct (Hdep _ HpS _ _ Hd) as [v [Hv HvS]].
          unfold embedVS in Hv; apply SOvw.mem_map in Hv;
            destruct Hv as [u [Hu ->]].
          exists (n, u); split.
          { apply mem_debianResolution; exact HvS. }
          { left; cbn [aname aform fst snd]; split; [reflexivity |].
            unfold evalAt, VersionFormula.eval in Hu;
              apply VSet.filter_spec' in Hu.
            destruct Hu as [_ Hh]; exact Hh. } }
      constructor.
      - intros p Hp.
        apply mem_debianResolution in Hp.
        apply Hsub in Hp.
        rewrite (surjective_pairing p).
        assert (Hv := mem_reduceReal I
                        (ReducedN.Orig (fst p)) (ReducedV.Orig (snd p)) Hp).
        apply versions_orig_spec in Hv.
        destruct Hv as [[v [HvR Hv]] | [_ Hv]]; [| discriminate Hv].
        injection Hv as Hv; subst v.
        exact HvR.
      - apply mem_debianResolution; exact Hroot.
      - intros p Hp as_ HA.
        apply mem_debianResolution in Hp.
        destruct (AtomSet.cardinal (clauseAtoms as_) =? 1) eqn:Hcard.
        + destruct (AtomSet.min_elt (clauseAtoms as_)) as [a |] eqn:Hmin.
          * assert (HaA : AtomSet.In a (clauseAtoms as_))
              by (apply AtomSet.min_elt_spec1; exact Hmin).
            assert (Hedge : Reduced.DependeeSet.In
                              (dependee (inst_real I) (inst_prov I) a)
                              (dependees I (embedPkg p))).
            { apply (dependees_orig_spec I (fst p) (snd p)).
              left; exists as_; split.
              - rewrite <- (surjective_pairing p); exact HA.
              - left; split; [exact Hcard |].
                exists a; split; [exact Hmin | reflexivity]. }
            destruct (Hdependee (embedPkg p) a Hp Hedge) as [q [HqS HqM]].
            exists a; split; [apply mem_clauseAtoms; exact HaA |].
            exists q; split; assumption.
          * exfalso.
            apply AtomSet.min_elt_spec3 in Hmin.
            apply Nat.eqb_eq in Hcard.
            rewrite AtomSet.cardinal_spec in Hcard.
            destruct (AtomSet.elements (clauseAtoms as_)) as [| a l] eqn:He;
              [discriminate |].
            apply (Hmin a).
            apply SOap.elements_in.
            rewrite He; left; reflexivity.
        + assert (Hedge :
            Reduced.DependeeSet.In (ReducedN.Disjunct as_, versionsDisj as_)
                            (dependees I (embedPkg p))).
          { apply (dependees_orig_spec I (fst p) (snd p)).
            left; exists as_; split.
            - rewrite <- (surjective_pairing p); exact HA.
            - right; split; [exact Hcard | reflexivity]. }
          assert (Hd : Reduced.DependencyRel.In
                         (embedPkg p, (ReducedN.Disjunct as_, versionsDisj as_))
                         (reduceDeps I))
            by (apply mem_reduceDeps; split;
                [apply Hsub; exact Hp | exact Hedge]).
          destruct (Hdep _ Hp _ _ Hd) as [v [Hv HvS]].
          unfold versionsDisj in Hv; apply SOaw.mem_map in Hv;
            destruct Hv as [a [HaA ->]].
          assert (Hedge2 : Reduced.DependeeSet.In
                             (dependee (inst_real I) (inst_prov I) a)
                             (dependees I
                                (ReducedN.Disjunct as_, ReducedV.OfAtom a)))
            by (apply dependees_disjunct_spec; reflexivity).
          destruct
            (Hdependee (ReducedN.Disjunct as_, ReducedV.OfAtom a) a HvS Hedge2)
            as [q [HqS HqM]].
          exists a; split; [apply mem_clauseAtoms; exact HaA |].
          exists q; split; assumption.
      - intros n v Hp a HaG [m [u [HqS [Hqp HqM]]]].
        apply mem_debianResolution in Hp.
        apply mem_debianResolution in HqS.
        destruct (N.eq_dec m n) as [-> | Hne].
        { assert (E :=
                  Huniq (ReducedN.Orig n) (ReducedV.Orig u) (ReducedV.Orig v)
                         HqS Hp).
          injection E as E; apply Hqp; rewrite E; reflexivity. }
        assert (Hmb : matchb (inst_prov I) (m, u) a = true)
          by (apply matchb_iff; exact HqM).
        assert (HqR : PackageSet.In (m, u) (inst_real I)).
        { assert (H := Hsub _ HqS).
          apply mem_reduceReal, versions_orig_spec in H.
          destruct H as [[v' [Hv'R Hv']] | [_ Hv']]; [| discriminate Hv'].
          injection Hv' as ->; exact Hv'R. }
        assert (Hqn : NSet.In m (confNames (inst_real I) (inst_prov I) a))
          by (apply mem_confNames; exists u; auto).
        assert (Hedge : Reduced.DependeeSet.In
                          (ReducedN.Orig m,
                           complement (inst_real I) (inst_prov I) a m)
                          (dependees I (embedPkg (n, v)))).
        { apply (dependees_orig_spec I n v).
          right; right; exists a, m; auto 6. }
        assert (Hd : Reduced.DependencyRel.In
                       (embedPkg (n, v),
                        (ReducedN.Orig m,
                         complement (inst_real I) (inst_prov I) a m))
                       (reduceDeps I))
          by (apply mem_reduceDeps; split;
              [apply Hsub; exact Hp | exact Hedge]).
        destruct (Hdep _ Hp _ _ Hd) as [u' [Hu' Hu'S]].
        assert (E := Huniq (ReducedN.Orig m) u' (ReducedV.Orig u) Hu'S HqS);
          subst u'.
        apply mem_complement in Hu'.
        destruct Hu' as [Hu' | [u' [_ [Hmu' E]]]]; [discriminate Hu' |].
        injection E as <-; congruence.
      - intros n v v' Hv Hv'.
        apply mem_debianResolution in Hv; apply mem_debianResolution in Hv'.
        assert (H := Huniq (ReducedN.Orig n)
                       (ReducedV.Orig v) (ReducedV.Orig v') Hv Hv').
        injection H as H; exact H.
    Qed.

    Definition sat (Pi : ProvidesRel.t) (S : PackageSet.t) (a : Atom.t) :
        option Package.t :=
      PackageSet.min_elt (PackageSet.filter (fun q => matchb Pi q a) S).

    Definition satAtoms (Pi : ProvidesRel.t) (S : PackageSet.t)
        (as_ : Clause.t) : AtomSet.t :=
      AtomSet.filter (fun a =>
          PackageSet.exists_ (fun q => matchb Pi q a) S)
        (clauseAtoms as_).

    Definition satClause (Pi : ProvidesRel.t) (S : PackageSet.t)
        (as_ : Clause.t) :
        option Atom.t :=
      AtomSet.min_elt (satAtoms Pi S as_).

    Definition rmatchb '((m, u) : Package.t) (a : Atom.t) : bool :=
      andb (NEqb.eqb m (aname a)) (VersionFormula.satisfiesb u (aform a)).

    Definition chosenVersion '((m, w) : Package.t) (a : Atom.t) : ReducedV.t :=
      if rmatchb (m, w) a then ReducedV.RefReal w else ReducedV.Ref m w.

    Definition chooseSatisfier (Pi : ProvidesRel.t) (S : PackageSet.t)
        (a : Atom.t) :
        option ReducedV.t :=
      match sat Pi S a with
      | Some q => Some (chosenVersion q a)
      | None => None
      end.

    Definition cwSelector (Pi : ProvidesRel.t) (S : PackageSet.t)
        (as_ : Clause.t) :
        Reduced.PackageSet.t :=
      SOap.filterMap (fun a =>
          if provb Pi a
          then match chooseSatisfier Pi S a with
               | Some v => Some (ReducedN.Selector a, v)
               | None => None
               end
          else None)
        (clauseAtoms as_).

    Definition cwSoft (Pi : ProvidesRel.t) (S : PackageSet.t) (as_ : Clause.t) :
        ReducedV.t :=
      match satClause Pi S as_ with
      | Some a => ReducedV.OfAtom a
      | None => ReducedV.Zero
      end.

    Definition coreResolution (I : Inst) (S : PackageSet.t) :
        Reduced.PackageSet.t :=
      Reduced.PackageSet.union (SOrp.map embedPkg S)
        (Reduced.PackageSet.union
           (SOcp.filterMap (fun c =>
                if andb (PackageSet.mem (fst c) S)
                     (2 <=? AtomSet.cardinal (clauseAtoms (snd c)))
                then match satClause (inst_prov I) S (snd c) with
                     | Some a => Some
                       (ReducedN.Disjunct (snd c), ReducedV.OfAtom a)
                     | None => None
                     end
                else None)
              (inst_deps I))
           (Reduced.PackageSet.union
              (SOcp.filterMap (fun c =>
                   if PackageSet.mem (fst c) S
                   then Some (ReducedN.Soft (snd c),
                              cwSoft (inst_prov I) S (snd c))
                   else None)
                 (inst_rec I))
              (Reduced.PackageSet.union
                 (SOcp.unionMap (fun '(p, as_) =>
                      if PackageSet.mem p S
                      then cwSelector (inst_prov I) S as_
                      else Reduced.PackageSet.empty)
                    (allClauses (inst_deps I) (inst_rec I)))
                 (absentPkgs (Source.absentIn S (repoNames (inst_real I))))))).

    Lemma cardinal1_eq : forall as_ (a a' : Atom.t),
        AtomSet.cardinal (clauseAtoms as_) = 1 ->
        AtomSet.In a (clauseAtoms as_) -> AtomSet.In a' (clauseAtoms as_) ->
        a = a'.
    Proof.
      intros as_ a a' Hcard Ha Ha'.
      rewrite AtomSet.cardinal_spec in Hcard.
      apply SOap.elements_in in Ha; apply SOap.elements_in in Ha'.
      destruct (AtomSet.elements (clauseAtoms as_)) as [| a'' l]; [discriminate |].
      destruct l; [| discriminate].
      destruct Ha as [Ha | []]; destruct Ha' as [Ha' | []]; subst; reflexivity.
    Qed.

    Lemma mem_satAtoms : forall Pi S as_ a,
        AtomSet.In a (satAtoms Pi S as_) <->
        AtomSet.In a (clauseAtoms as_) /\
        exists q, PackageSet.In q S /\ matchb Pi q a = true.
    Proof.
      intros Pi S as_ a; unfold satAtoms.
      rewrite AtomSet.filter_spec'.
      rewrite PackageSet.exists_spec'.
      unfold PackageSet.Exists; reflexivity.
    Qed.

    Lemma chooseSatisfier_spec : forall Pi S a v,
        chooseSatisfier Pi S a = Some v ->
        exists m w, PackageSet.In (m, w) S /\ matchb Pi (m, w) a = true /\
          v = chosenVersion (m, w) a.
    Proof.
      intros Pi S a v H; unfold chooseSatisfier, sat in H.
      destruct (PackageSet.min_elt
        (PackageSet.filter (fun q => matchb Pi q a) S))
        as [q |] eqn:Hmin; [| discriminate].
      injection H as <-.
      apply PackageSet.min_elt_spec1 in Hmin.
      rewrite PackageSet.filter_spec' in Hmin.
      destruct Hmin as [HqS Hm].
      destruct q as [m w].
      exists m, w; split; [exact HqS | split; [exact Hm | reflexivity]].
    Qed.

    Lemma chooseSatisfier_some : forall Pi S a (q : Package.t),
        PackageSet.In q S -> matchb Pi q a = true ->
        exists v, chooseSatisfier Pi S a = Some v.
    Proof.
      intros Pi S a q HqS Hm; unfold chooseSatisfier, sat.
      destruct (PackageSet.min_elt
        (PackageSet.filter (fun q0 => matchb Pi q0 a) S))
        as [q1 |] eqn:Hmin.
      - exists (chosenVersion q1 a); reflexivity.
      - exfalso.
        apply PackageSet.min_elt_spec3 in Hmin.
        apply (Hmin q).
        rewrite PackageSet.filter_spec'.
        split; assumption.
    Qed.

    Lemma mem_cwSelector : forall Pi S as_ p,
        Reduced.PackageSet.In p (cwSelector Pi S as_) <->
        exists a, AtomSet.In a (clauseAtoms as_) /\ provb Pi a = true /\
          exists v, chooseSatisfier Pi S a = Some v /\ p =
            (ReducedN.Selector a, v).
    Proof.
      intros Pi S as_ p; unfold cwSelector.
      rewrite SOap.mem_filterMap.
      split.
      - intros [a [Ha Hy]]; cbn beta iota in Hy.
        destruct (provb Pi a) eqn:Hp; [| discriminate].
        destruct (chooseSatisfier Pi S a) as [w0 |] eqn:Hcs; [| discriminate].
        injection Hy as <-; eauto 6.
      - intros [a [Ha [Hp [w0 [Hcs ->]]]]].
        exists a; split; [exact Ha | cbn beta iota].
        rewrite Hp, Hcs; reflexivity.
    Qed.

    Lemma cwSoft_versionsSoft : forall Pi S as_,
        Reduced.VSet.In (cwSoft Pi S as_) (versionsSoft as_).
    Proof.
      intros Pi S as_; unfold cwSoft, satClause.
      destruct (AtomSet.min_elt (satAtoms Pi S as_)) as [a |] eqn:Hmin;
        apply mem_versionsSoft; [right | left; reflexivity].
      apply AtomSet.min_elt_spec1, mem_satAtoms in Hmin.
      exists a; split; [exact (proj1 Hmin) | reflexivity].
    Qed.

    Inductive CoreMem (I : Inst) (S : PackageSet.t) :
        Reduced.Package.t -> Prop :=
    | CoreReal : forall n v, PackageSet.In (n, v) S ->
        CoreMem I S (ReducedN.Orig n, ReducedV.Orig v)
    | CoreDisjunct : forall p as_ a, DependencyRel.In (p, as_) (inst_deps I) ->
        PackageSet.mem p S = true ->
        (2 <=? AtomSet.cardinal (clauseAtoms as_)) = true ->
        AtomSet.min_elt (satAtoms (inst_prov I) S as_) = Some a ->
        CoreMem I S (ReducedN.Disjunct as_, ReducedV.OfAtom a)
    | CoreSoft : forall p as_, DependencyRel.In (p, as_) (inst_rec I) ->
        PackageSet.mem p S = true ->
        CoreMem I S (ReducedN.Soft as_, cwSoft (inst_prov I) S as_)
    | CoreSelector : forall p as_ a v,
        DependencyRel.In (p, as_) (allClauses (inst_deps I) (inst_rec I)) ->
        PackageSet.mem p S = true -> AtomSet.In a (clauseAtoms as_) ->
        provb (inst_prov I) a = true ->
        chooseSatisfier (inst_prov I) S a = Some v ->
        CoreMem I S (ReducedN.Selector a, v)
    | CoreAbsent : forall n u, PackageSet.In (n, u) (inst_real I) ->
        (forall v, ~ PackageSet.In (n, v) S) ->
        CoreMem I S (ReducedN.Orig n, ReducedV.Bot).

    Lemma mem_coreResolution : forall I S q,
        Reduced.PackageSet.In q (coreResolution I S) <->
        CoreMem I S q.
    Proof.
      intros I S q; unfold coreResolution, satClause.
      rewrite !Reduced.PackageSet.union_spec, SOrp.mem_map,
        SOcp.mem_filterMap_if,
        SOcp.mem_filterMap, SOcp.mem_unionMap, mem_absentPkgs.
      split.
      - intros [[[n v] [Hp ->]] | [[[p as_] [Hc Hy]] | [[[p as_] [Hc [Hm ->]]]
               | [[[p as_] [Hc Hy]] | [n [Hn ->]]]]]].
        + apply CoreReal; exact Hp.
        + cbn [fst snd] in Hy.
          destruct (andb (PackageSet.mem p S)
                      (2 <=? AtomSet.cardinal (clauseAtoms as_)))
            eqn:Hg; [| discriminate].
          destruct (AtomSet.min_elt (satAtoms (inst_prov I) S as_))
            as [a |] eqn:Hmin;
            [| discriminate].
          injection Hy as <-; apply andb_prop in Hg as [Hm Hcard].
          eapply CoreDisjunct; eassumption.
        + eapply CoreSoft; eassumption.
        + cbn beta iota in Hy; apply SOcp.in_if_empty in Hy as [Hm Hy].
          apply mem_cwSelector in Hy; mem_destruct.
          eapply CoreSelector; eassumption.
        + apply Source.mem_absentIn in Hn as [Hn Hnone].
          apply mem_repoNames in Hn as [u Hu]; eapply CoreAbsent; eassumption.
      - destruct 1 as [n v Hp | p as_ a Hc Hm Hcard Hmin | p as_ Hc Hm
                      | p as_ a w Hc Hm Ha Hpv Hcs | n u Hn Hnone].
        + left; exists (n, v); auto.
        + right; left; exists (p, as_); split; [exact Hc | cbn [fst snd]].
          rewrite Hm, Hcard, Hmin; reflexivity.
        + right; right; left; exists (p, as_); auto.
        + right; right; right; left; exists (p, as_); split; [exact Hc |].
          cbn beta iota; rewrite Hm; apply mem_cwSelector; eauto 7.
        + right; right; right; right; exists n; split; [| reflexivity].
          apply Source.mem_absentIn; split; [apply mem_repoNames; eauto | exact Hnone].
    Qed.

    Theorem debian_completeness :
      forall I (S : PackageSet.t),
        IsResolution I S ->
        Reduced.IsResolution (reduce I) (coreResolution I S).
    Proof.
      unfold reduce.
      intros I S [Hsub Hroot Hclo Hconf Huniq].
      assert (Hus : forall (q : Package.t) (a : Atom.t),
          PackageSet.In q S -> Match (inst_prov I) q a ->
          Reduced.VSet.In (chosenVersion q a)
            (selectorVersions (inst_real I) (inst_prov I) a)).
      { intros [m w] [n phi] HqS HM.
        unfold chosenVersion, rmatchb; cbn [aname aform fst snd].
        destruct (andb (NEqb.eqb m n)
          (VersionFormula.satisfiesb w phi)) eqn:Hr;
          apply mem_selectorVersions.
        - apply andb_prop in Hr; destruct Hr as [Hn Hh].
          apply NEqb.eqb_true_iff in Hn as ->.
          left; exists w; split; [| reflexivity].
          unfold evalAt, VersionFormula.eval; cbn [aname aform fst snd].
          apply VSet.filter_spec'.
          split; [| exact Hh].
          apply Source.mem_versions.
          apply Hsub; exact HqS.
        - destruct HM as [[Hfq Hh] | [v [Hin Hv]]].
          + exfalso; cbn [aname aform fst snd] in Hfq, Hh.
            subst m; rewrite NEqb.eqb_refl, Hh in Hr; discriminate Hr.
          + right; exists m, w, v.
            split; [exact Hin | split; [exact Hv | reflexivity]]. }
      assert (Hfwd : forall (a : Atom.t) (q : Package.t) n vs,
          PackageSet.In q S -> Match (inst_prov I) q a ->
          (exists p as_,
            DependencyRel.In (p, as_) (allClauses (inst_deps I) (inst_rec I)) /\
             PackageSet.In p S /\
             AtomSet.In a (clauseAtoms as_)) ->
          (n, vs) = dependee (inst_real I) (inst_prov I) a ->
          exists v, Reduced.VSet.In v vs /\
            Reduced.PackageSet.In (n, v) (coreResolution I S)).
      { intros a q n vs HqS HM Hcl Heq.
        unfold dependee in Heq.
        destruct (provb (inst_prov I) a) eqn:Hpb; cbn [andb] in Heq;
          injection Heq as -> ->.
        - assert (Hmb : matchb (inst_prov I) q a = true)
            by (apply matchb_iff; exact HM).
          destruct (chooseSatisfier_some (inst_prov I) S a q HqS Hmb) as
            [w0 Hcs].
          pose proof (chooseSatisfier_spec (inst_prov I) S a w0 Hcs)
            as [m [w [Hq0S [Hq0m ->]]]].
          exists (chosenVersion (m, w) a); split.
          + apply (Hus (m, w)); [exact Hq0S | apply matchb_iff; exact Hq0m].
          + destruct Hcl as [p [as_ [Hc [HpS HaA]]]].
            apply mem_coreResolution; eapply CoreSelector; try eassumption.
            apply PackageSet.mem_spec; exact HpS.
        - destruct q as [m u], a as [n phi].
          destruct HM as [[Hfq Hh] | [v [Hin Hv]]].
          2:{ exfalso.
              assert (Hpb2 : provb (inst_prov I) (n, phi) = true)
                by (apply provb_iff; exists m, u, v; split; assumption).
              congruence. }
          exists (ReducedV.Orig u); split.
          + unfold embedVS; apply SOvw.mem_map;
              exists u; split; [| reflexivity].
            unfold evalAt, VersionFormula.eval; apply VSet.filter_spec'.
            split; [| exact Hh].
            apply Source.mem_versions.
            rewrite <- Hfq.
            apply Hsub; exact HqS.
          + rewrite <- Hfq; apply mem_coreResolution, CoreReal; exact HqS. }
      constructor; cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros p' Hp'.
        apply mem_coreResolution in Hp'; unfold reduceReal.
        rewrite !Reduced.PackageSet.union_spec, mem_realOrig, mem_realDisjunct,
          mem_realSoft, mem_realSelector, mem_absentPkgs.
        destruct Hp' as [n v Hp | p as_ a0 Hc Hm Hcard Hmin | p as_ Hc Hm
                       | p as_ a0 w0 Hc Hm Ha0 Hp0 Hcs | n0 v0 Hn0 _].
        + left; exists n, v; split; [apply Hsub; exact Hp | reflexivity].
        + right; left; exists p, as_; split; [exact Hc |].
          split; [exact Hcard |].
          apply AtomSet.min_elt_spec1, mem_satAtoms in Hmin.
          exists a0; split; [exact (proj1 Hmin) | reflexivity].
        + right; right; left; exists p, as_; split; [exact Hc |].
          pose proof (cwSoft_versionsSoft (inst_prov I) S as_) as Hw.
          apply mem_versionsSoft in Hw.
          destruct Hw as [-> | [a [Ha ->]]]; [left; reflexivity |].
          right; exists a; split; [exact Ha | reflexivity].
        + right; right; right; left; exists p, as_; split; [exact Hc |].
          exists a0; split; [exact Ha0 |]; split; [exact Hp0 |].
          exists w0; split; [| reflexivity].
          apply chooseSatisfier_spec in Hcs.
          destruct Hcs as [m [w [HqS [Hqm ->]]]].
          apply (Hus (m, w)); [exact HqS | apply matchb_iff; exact Hqm].
        + right; right; right; right; exists n0; split; [| reflexivity].
          apply mem_repoNames; exists v0; exact Hn0.
      - revert Hroot; destruct (inst_root I) as [n_r v_r]; intro Hroot.
        apply mem_coreResolution, CoreReal; exact Hroot.
      - intros p' Hp' n' vs Hd.
        apply mem_coreResolution in Hp'.
        apply mem_reduceDeps in Hd; destruct Hd as [_ Hout].
        destruct Hp' as [n v HpS | p as_ a0 Hc Hmem Hcard Hmin | p as_ Hc Hmem
                       | p as_ a0 w0 Hc Hmem Ha0 Hpv Hcs | n0 _ _ _].
        + apply (dependees_orig_spec I n v) in Hout.
          destruct Hout as [[as_ [HA Hcase]] |
                            [[as_ [HA Heq]] |
                             [a0 [m [Ha0 [Hqn [Hne Heq]]]]]]].
          * assert (HpA : DependencyRel.In ((n, v), as_) (inst_deps I))
              by exact HA.
            destruct (Hclo (n, v) HpS as_ HpA) as [a [HaA [q [HqS HqM]]]].
            apply mem_clauseAtoms in HaA.
            destruct Hcase as [[Hcard [a' [Hmin Heq]]] | [Hcard Heq]].
            { assert (Ha'A : AtomSet.In a' (clauseAtoms as_))
                by (apply AtomSet.min_elt_spec1; exact Hmin).
              assert (Ha : a = a')
                by (apply Nat.eqb_eq in Hcard;
                    exact (cardinal1_eq as_ a a' Hcard HaA Ha'A)).
              subst a.
              apply (Hfwd a' q n' vs HqS HqM); [| exact Heq].
              exists (n, v), as_.
              split; [apply allClauses_inL; exact HpA |].
              split; [exact HpS | exact Ha'A]. }
            { injection Heq as -> ->.
              assert (Hsat : AtomSet.In a (satAtoms (inst_prov I) S as_)).
              { apply mem_satAtoms; split; [exact HaA |].
                exists q; split; [exact HqS | apply matchb_iff; exact HqM]. }
              destruct (AtomSet.min_elt (satAtoms (inst_prov I) S as_))
                as [a' |] eqn:Hmin.
              2:{ exfalso; apply AtomSet.min_elt_spec3 in Hmin.
                  exact (Hmin a Hsat). }
              assert (Hmin1 := AtomSet.min_elt_spec1 Hmin).
              apply mem_satAtoms in Hmin1; destruct Hmin1 as [Ha'A _].
              exists (ReducedV.OfAtom a'); split.
              - unfold versionsDisj; apply SOaw.mem_map; exists a'; split;
                  [exact Ha'A | reflexivity].
              - apply mem_coreResolution; eapply CoreDisjunct;
                  [exact HpA | apply PackageSet.mem_spec;
                    exact HpS | | exact Hmin].
                apply Nat.leb_le; apply Nat.eqb_neq in Hcard.
                assert (Hle := cardinal_in as_ a HaA); lia. }
          * injection Heq as -> ->.
            exists (cwSoft (inst_prov I) S as_);
              split; [apply cwSoft_versionsSoft |].
            apply mem_coreResolution; eapply CoreSoft;
              [exact HA | apply PackageSet.mem_spec; exact HpS].
          * injection Heq as -> ->.
            destruct (Source.hasNameb S m) eqn:Hh.
            { apply Source.hasNameb_true in Hh; destruct Hh as [u Hu].
              exists (ReducedV.Orig u); split.
              - apply mem_complement; right; exists u.
                split; [apply Hsub; exact Hu |]; split; [| reflexivity].
                destruct (matchb (inst_prov I) (m, u) a0) eqn:Hm; [| exact Hm].
                exfalso; apply (Hconf n v HpS a0 Ha0).
                exists m, u; split; [exact Hu |].
                split; [intro E; injection E as E _; exact (Hne E) |].
                apply matchb_iff; exact Hm.
              - apply mem_coreResolution, CoreReal; exact Hu. }
            { assert (Hnone := proj1 (Source.hasNameb_false S m) Hh).
              exists ReducedV.Bot; split; [apply mem_complement; left; reflexivity |].
              apply mem_confNames in Hqn; destruct Hqn as [u [HuR _]].
              apply mem_coreResolution; exact (CoreAbsent I S m u HuR Hnone). }
        + apply dependees_disjunct_spec in Hout; rename Hout into Heq.
          assert (Hmin1 := AtomSet.min_elt_spec1 Hmin).
          apply mem_satAtoms in Hmin1; destruct Hmin1 as [Ha0A [q [HqS Hqm]]].
          apply (Hfwd a0 q n' vs HqS);
            [apply matchb_iff; exact Hqm | | exact Heq].
          exists p, as_; split; [apply allClauses_inL; exact Hc |].
          split; [apply PackageSet.mem_spec; exact Hmem | exact Ha0A].
        + unfold cwSoft, satClause in Hout.
          destruct (AtomSet.min_elt (satAtoms (inst_prov I) S as_))
            as [a0 |] eqn:Hmin.
          * apply dependees_soft_spec in Hout; rename Hout into Heq.
            assert (Hmin1 := AtomSet.min_elt_spec1 Hmin).
            apply mem_satAtoms in Hmin1; destruct Hmin1 as [Ha0A [q [HqS Hqm]]].
            apply (Hfwd a0 q n' vs HqS);
              [apply matchb_iff; exact Hqm | | exact Heq].
            exists p, as_; split; [apply allClauses_inR; exact Hc |].
            split; [apply PackageSet.mem_spec; exact Hmem | exact Ha0A].
          * rewrite dependees_soft_escape in Hout.
            exfalso; exact (SOde.empty_in _ Hout).
        + pose proof (chooseSatisfier_spec (inst_prov I) S a0 w0 Hcs)
            as [m [w [Hq0S [Hq0m Ew]]]].
          subst w0.
          unfold chosenVersion, rmatchb in Hout; cbn [fst snd] in Hout.
          destruct (andb (NEqb.eqb m (aname a0))
                      (VersionFormula.satisfiesb w (aform a0)))
            eqn:Hr.
          * destruct a0 as [n phi].
            apply dependees_selector_real_spec in Hout.
            injection Hout as -> ->.
            apply andb_prop in Hr; destruct Hr as [Hn _].
            apply NEqb.eqb_true_iff in Hn; cbn [aname fst] in Hn.
            exists (ReducedV.Orig w); split.
            { apply Reduced.VSet.singleton_spec; reflexivity. }
            { rewrite <- Hn; apply mem_coreResolution, CoreReal.
              exact Hq0S. }
          * apply dependees_selector_spec in Hout.
            injection Hout as -> ->.
            exists (ReducedV.Orig w); split.
            { apply Reduced.VSet.singleton_spec; reflexivity. }
            { apply mem_coreResolution, CoreReal; exact Hq0S. }
        + cbn [dependees] in Hout; exfalso; exact (SOde.empty_in _ Hout).
      - intros n v v' H1 H2.
        apply mem_coreResolution in H1, H2.
        inversion H1 as [n1 v1 Hp1 | | | | n1]; subst;
          inversion H2 as [n2 v2 Hp2 | | | | n2]; subst;
          try congruence;
          try (exfalso; match goal with
                        | Hnone : forall v, ~ PackageSet.In _ S |- _ =>
                            eapply Hnone
                        end; eassumption).
        rewrite (Huniq n1 v1 v2 Hp1 Hp2); reflexivity.
    Qed.

    Module Locality.

      Module SOcn := SetOps DependencyElt N DependencyRel NSet.
      Definition atomNames (D : DependencyRel.t) (p : Package.t) : NSet.t :=
        SOcn.unionMap (fun '(q, as_) =>
            if Package.eq_dec q p then clauseNames as_ else NSet.empty)
          D.

      Module PackageSetFibred := FibredRel N V Package PackageSet.
      Lemma versions_tailFibre : forall R n,
          Source.versions (PackageSetFibred.tailFibre R n) n =
            Source.versions R n.
      Proof.
        intros R n; apply VSet.ext; intro v.
        rewrite !Source.mem_versions.
        split; [exact (PackageSetFibred.tailFibre_subset R n (n, v)) |].
        intro H; apply PackageSetFibred.mem_tailFibre; split;
          [exact H | reflexivity].
      Qed.

      Lemma evalAt_tailFibre :
          forall R (n : N.t) (phi : VersionFormula.Formula),
          evalAt (PackageSetFibred.tailFibre R n) (n, phi) = evalAt R (n, phi).
      Proof.
        intros R n phi; unfold evalAt.
        rewrite versions_tailFibre; reflexivity.
      Qed.

      Lemma provb_nodeFibre :
          forall Pi (n : N.t) (phi : VersionFormula.Formula),
          provb (ProvidesRelFibred.nodeFibre Pi n) (n, phi) = provb Pi (n, phi).
      Proof.
        intros Pi n phi; unfold provb.
        apply ProvidesRel.exists_restrict;
          [apply ProvidesRelFibred.nodeFibre_subset |].
        intros [q [m v]] Hin Hb; cbn [aname aform fst snd] in Hb.
        apply andb_prop in Hb; destruct Hb as [Hn _].
        apply ProvidesRelFibred.mem_nodeFibre; split;
          [exact Hin | apply NEqb.eqb_true_iff; exact Hn].
      Qed.

      Lemma selectorVersions_filter :
          forall R Pi (n : N.t) (phi : VersionFormula.Formula),
          selectorVersions (PackageSetFibred.tailFibre R n)
            (ProvidesRelFibred.nodeFibre Pi n) (n, phi) =
          selectorVersions R Pi (n, phi).
      Proof.
        intros R Pi n phi; apply Reduced.VSet.ext; intro u';
          unfold selectorVersions.
        rewrite !Reduced.VSet.union_spec, evalAt_tailFibre.
        apply or_iff_compat_l.
        apply SOew.filterMap_restrict;
          [apply ProvidesRelFibred.nodeFibre_subset |].
        intros [q [m v]] Hin Hf; cbn [fst snd aname aform] in Hf.
        destruct (NEqb.eqb m n) eqn:Hn; [| discriminate Hf].
        apply ProvidesRelFibred.mem_nodeFibre; split;
          [exact Hin | apply NEqb.eqb_true_iff; exact Hn].
      Qed.

      Lemma dependee_filter :
          forall R Pi (n : N.t) (phi : VersionFormula.Formula),
          dependee (PackageSetFibred.tailFibre R n)
            (ProvidesRelFibred.nodeFibre Pi n)
            (n, phi) =
          dependee R Pi (n, phi).
      Proof.
        intros R Pi n phi; unfold dependee.
        rewrite provb_nodeFibre, selectorVersions_filter, evalAt_tailFibre;
          reflexivity.
      Qed.

      Lemma mem_atomNames : forall D (p : Package.t) (n : N.t),
          NSet.In n (atomNames D p) <->
          exists as_, DependencyRel.In (p, as_) D /\
            exists phi, AtomSet.In (n, phi) (clauseAtoms as_).
      Proof.
        intros D p n; unfold atomNames; rewrite SOcn.mem_unionMap.
        split.
        - intros [[q as_] [Hc Hn]]; cbn beta iota in Hn.
          destruct (Package.eq_dec q p) as [-> | NE];
            [| exfalso; exact (SOcn.empty_in _ Hn)].
          apply mem_clauseNames in Hn.
          exists as_; split; assumption.
        - intros [as_ [Hc Hf]].
          exists (p, as_); split; [exact Hc | cbn beta iota; rewrite dec_refl].
          apply mem_clauseNames; exact Hf.
      Qed.

      Module ProvidesRelKeyPreimage :=
        PreimageOfKeys N ProvidesElt NSet ProvidesRel.
      Definition provPreimage (Pi : ProvidesRel.t) (ns : NSet.t) :
          ProvidesRel.t :=
        ProvidesRelKeyPreimage.ofKeys ProvidesRelFibred.node ns Pi.

      Lemma evalAt_namePreimage :
          forall R ns (n : N.t) (phi : VersionFormula.Formula),
          NSet.In n ns ->
          evalAt (Source.namePreimage R ns) (n, phi) = evalAt R (n, phi).
      Proof.
        intros R ns n phi Hm; unfold evalAt.
        rewrite Source.versions_namePreimage by exact Hm; reflexivity.
      Qed.

      Lemma provRestrict_sub : forall Pi ns (p : Package.t),
          ProvidesRel.Subset
            (ProvidesRel.union (provPreimage Pi ns)
              (ProvidesRelFibred.tailFibre Pi p)) Pi.
      Proof.
        intros Pi ns p e He; apply ProvidesRel.union_spec in He.
        destruct He as [He | He];
          [exact (ProvidesRelKeyPreimage.ofKeys_subset _ _ _ _ He)
          | exact (ProvidesRelFibred.tailFibre_subset _ _ _ He)].
      Qed.

      Lemma provb_union_restrict :
        forall Pi ns (p : Package.t) (n : N.t) (phi : VersionFormula.Formula),
          NSet.In n ns ->
          provb (ProvidesRel.union (provPreimage Pi ns)
            (ProvidesRelFibred.tailFibre Pi p))
            (n, phi)
          = provb Pi (n, phi).
      Proof.
        intros Pi ns p n phi Hm; unfold provb.
        apply ProvidesRel.exists_restrict; [apply provRestrict_sub |].
        intros [q [m v]] Hin Hb; cbn [aname aform fst snd] in Hb.
        apply andb_prop in Hb; destruct Hb as [Hn _].
        apply NEqb.eqb_true_iff in Hn as ->.
        apply ProvidesRel.union_spec; left; unfold provPreimage.
        apply ProvidesRelKeyPreimage.mem_ofKeys; split; [exact Hin | exact Hm].
      Qed.

      Lemma us_union_restrict :
        forall R Pi ns (p : Package.t) (n : N.t) (phi : VersionFormula.Formula),
          NSet.In n ns ->
          selectorVersions (Source.namePreimage R ns)
            (ProvidesRel.union (provPreimage Pi ns)
              (ProvidesRelFibred.tailFibre Pi p))
            (n, phi)
          = selectorVersions R Pi (n, phi).
      Proof.
        intros R Pi ns p n phi Hm; apply Reduced.VSet.ext; intro u';
          unfold selectorVersions.
        rewrite !Reduced.VSet.union_spec, evalAt_namePreimage by exact Hm.
        apply or_iff_compat_l.
        apply SOew.filterMap_restrict; [apply provRestrict_sub |].
        intros [q [m v]] Hin Hf; cbn [fst snd aname aform] in Hf.
        destruct (NEqb.eqb m n) eqn:Hn; [| discriminate Hf].
        apply NEqb.eqb_true_iff in Hn as ->.
        apply ProvidesRel.union_spec; left; unfold provPreimage.
        apply ProvidesRelKeyPreimage.mem_ofKeys; split; [exact Hin | exact Hm].
      Qed.

      Lemma dependee_union_restrict :
        forall R Pi ns (p : Package.t) (n : N.t) (phi : VersionFormula.Formula),
          NSet.In n ns ->
          dependee (Source.namePreimage R ns)
            (ProvidesRel.union (provPreimage Pi ns)
              (ProvidesRelFibred.tailFibre Pi p))
            (n, phi)
          = dependee R Pi (n, phi).
      Proof.
        intros R Pi ns p n phi Hm; unfold dependee.
        rewrite provb_union_restrict, us_union_restrict, evalAt_namePreimage
          by exact Hm.
        reflexivity.
      Qed.

      Module DependencyRelFibred :=
        FibredRel Package Clause DependencyElt DependencyRel.
      Module ConflictRelFibred :=
        FibredRel Package Atom ConflictElt ConflictRel.
      Theorem versions_lookupOrig : forall I (n : N.t),
          versions I (ReducedN.Orig n) =
          versions
            (MkInst (PackageSetFibred.tailFibre (inst_real I) n)
              DependencyRel.empty DependencyRel.empty
               ProvidesRel.empty ConflictRel.empty (inst_root I))
            (ReducedN.Orig n).
      Proof.
        intros I n; cbn [versions inst_real]; rewrite versions_tailFibre.
        reflexivity.
      Qed.

      Theorem dependees_lookupAbsent : forall I (n : N.t),
          dependees I (ReducedN.Orig n, ReducedV.Bot) =
            Reduced.DependeeSet.empty.
      Proof. intros; reflexivity. Qed.

      Definition providerNames (Pi : ProvidesRel.t) (n : N.t) : NSet.t :=
        SOpin.filterMap
          (fun e => if N.eq_dec (fst (snd e)) n then Some (fst (fst e)) else
             None)
          Pi.

      Lemma mem_providerNames : forall Pi (n m : N.t),
          NSet.In m (providerNames Pi n) <->
          exists w v, ProvidesRel.In ((m, w), (n, v)) Pi.
      Proof.
        intros Pi n m; unfold providerNames; rewrite SOpin.mem_filterMap_dec.
        split;
          [intros [[[m1 u] [m0 v]] [He [Hm ->]]]; cbn in Hm |- *; subst m0;
           eauto |].
        intros [u [v He]]; exists ((m, u), (n, v)); auto.
      Qed.

      Definition confRead (Pi : ProvidesRel.t) (G : ConflictRel.t)
          (p : Package.t) : NSet.t :=
        SOgn.unionMap
          (fun e =>
             if Package.eq_dec (fst e) p
             then NSet.add (aname (snd e)) (providerNames Pi (aname (snd e)))
             else NSet.empty)
          G.

      Lemma mem_confRead : forall Pi G (p : Package.t) (m : N.t),
          NSet.In m (confRead Pi G p) <->
          exists a, ConflictRel.In (p, a) G /\
                    (m = aname a \/ NSet.In m (providerNames Pi (aname a))).
      Proof.
        intros Pi G p m; unfold confRead; rewrite SOgn.mem_unionMap_dec.
        split.
        - intros [[q a] [Hg [Hq Hm]]]; cbn [fst snd] in Hq, Hm; subst q.
          apply NSet.add_spec in Hm; eauto.
        - intros [a [Hg Hm]]; exists (p, a); cbn [fst snd].
          rewrite NSet.add_spec; auto.
      Qed.

      Definition readNames (Pi : ProvidesRel.t) (D : DependencyRel.t)
          (G : ConflictRel.t) (p : Package.t)
        : NSet.t :=
        NSet.union (atomNames D p) (confRead Pi G p).

      Lemma matchb_provPreimage : forall Pi ns (p q : Package.t) a,
          NSet.In (aname a) ns ->
          matchb (ProvidesRel.union (provPreimage Pi ns)
            (ProvidesRelFibred.tailFibre Pi p))
            q a
          = matchb Pi q a.
      Proof.
        intros Pi ns p [m' u] a Hm; unfold matchb; f_equal.
        apply ProvidesRel.exists_restrict; [apply provRestrict_sub |].
        intros [q' [m v]] Hin Hb; cbn [fst snd aname aform] in Hb.
        apply andb_prop in Hb; destruct Hb as [_ Hb].
        apply andb_prop in Hb; destruct Hb as [Hn _].
        apply NEqb.eqb_true_iff in Hn as ->.
        apply ProvidesRel.union_spec; left; unfold provPreimage.
        apply ProvidesRelKeyPreimage.mem_ofKeys; split; [exact Hin | exact Hm].
      Qed.

      Theorem dependees_lookupOrig : forall I (n : N.t) (v : V.t),
          dependees I (ReducedN.Orig n, ReducedV.Orig v) =
          let ms :=
            readNames (inst_prov I) (inst_deps I) (inst_conf I) (n, v) in
          dependees
            (MkInst (Source.namePreimage (inst_real I) ms)
               (DependencyRelFibred.tailFibre (inst_deps I) (n, v))
               (DependencyRelFibred.tailFibre (inst_rec I) (n, v))
               (ProvidesRel.union (provPreimage (inst_prov I) ms)
                  (ProvidesRelFibred.tailFibre (inst_prov I) (n, v)))
               (ConflictRelFibred.tailFibre (inst_conf I) (n, v))
               (inst_root I))
            (ReducedN.Orig n, ReducedV.Orig v).
      Proof.
        intros I n v; cbv zeta; apply Reduced.DependeeSet.ext; intro h.
        set (ms := readNames (inst_prov I) (inst_deps I) (inst_conf I) (n, v)).
        rewrite !dependees_orig_spec.
        cbn [inst_real inst_deps inst_rec inst_prov inst_conf].
        assert (Hfib : forall (D : DependencyRel.t) as_,
                   DependencyRel.In ((n, v), as_)
                     (DependencyRelFibred.tailFibre D (n, v)) <->
                   DependencyRel.In ((n, v), as_) D).
        { intros D as_; unfold DependencyRelFibred.tailFibre.
          rewrite DependencyRel.filter_spec';
            cbn [DependencyRelFibred.tail fst].
          split.
          - intros [HA _]; exact HA.
          - intro HA; split; [exact HA |].
            apply dec_refl. }
        assert (Hcfib : forall a,
                   ConflictRel.In ((n, v), a)
                     (ConflictRelFibred.tailFibre (inst_conf I) (n, v)) <->
                   ConflictRel.In ((n, v), a) (inst_conf I)).
        { intros a; unfold ConflictRelFibred.tailFibre.
          rewrite ConflictRel.filter_spec'; cbn [ConflictRelFibred.tail fst].
          split.
          - intros [H _]; exact H.
          - intro H; split; [exact H |].
            apply dec_refl. }
        assert (Hatom : forall m,
                   NSet.In m (atomNames (inst_deps I) (n, v)) -> NSet.In m ms)
          by (intros m H; apply NSet.union_spec; left; exact H).
        assert (Hcn : forall a,
          ConflictRel.In ((n, v), a) (inst_conf I) -> NSet.In (aname a) ms).
        { intros a Hg; apply NSet.union_spec; right; apply mem_confRead.
          exists a; split; [exact Hg | left; reflexivity]. }
        assert (Hcp : forall a (m : N.t) w v',
                   ConflictRel.In ((n, v), a) (inst_conf I) ->
                   ProvidesRel.In ((m, w), (aname a, v')) (inst_prov I) ->
                   NSet.In m ms).
        { intros a m w v' Hg Hin; apply NSet.union_spec; right.
          apply mem_confRead; exists a; split; [exact Hg | right].
          apply mem_providerNames; exists w, v'; auto. }
        assert (Hmatch : forall a (m : N.t) u,
                   ConflictRel.In ((n, v), a) (inst_conf I) ->
                   matchb (inst_prov I) (m, u) a = true -> NSet.In m ms).
        { intros [n' phi] m u Hg Hm; apply matchb_iff in Hm.
          destruct Hm as [[Hn _] | [v' [Hin _]]].
          - rewrite Hn; exact (Hcn (n', phi) Hg).
          - exact (Hcp (n', phi) m u v' Hg Hin). }
        assert (HconfN : forall a,
          ConflictRel.In ((n, v), a) (inst_conf I) ->
                   confNames (Source.namePreimage (inst_real I) ms)
                     (ProvidesRel.union (provPreimage (inst_prov I) ms)
                        (ProvidesRelFibred.tailFibre (inst_prov I) (n, v))) a
                   = confNames (inst_real I) (inst_prov I) a).
        { intros a Hg; apply NSet.ext; intro m; rewrite !mem_confNames.
          split; intros [u [HR Hm]]; exists u.
          - apply Source.mem_namePreimage in HR.
            destruct HR as [HR _].
            rewrite matchb_provPreimage in Hm by exact (Hcn a Hg).
            auto.
          - split;
              [| rewrite matchb_provPreimage by exact (Hcn a Hg); exact Hm].
            apply Source.mem_namePreimage; split;
              [exact HR | cbn [fst]; exact (Hmatch a m u Hg Hm)]. }
        assert (Hadm : forall a (m : N.t),
                   ConflictRel.In ((n, v), a) (inst_conf I) ->
                   NSet.In m (confNames (inst_real I) (inst_prov I) a) ->
                   complement (Source.namePreimage (inst_real I) ms)
                     (ProvidesRel.union (provPreimage (inst_prov I) ms)
                        (ProvidesRelFibred.tailFibre (inst_prov I) (n, v))) a m
                   = complement (inst_real I) (inst_prov I) a m).
        { intros a m Hg Hqn.
          assert (Hqn' : NSet.In m ms).
          { apply mem_confNames in Hqn; destruct Hqn as [u [_ Hm]].
            exact (Hmatch a m u Hg Hm). }
          apply Reduced.VSet.ext; intro w; rewrite !mem_complement.
          apply or_iff_compat_l.
          split; intros [u [HR [Hm Hw]]]; exists u.
          - apply Source.mem_namePreimage in HR.
            destruct HR as [HR _].
            rewrite matchb_provPreimage in Hm by exact (Hcn a Hg).
            auto.
          - split; [| split; [| exact Hw]].
            + apply Source.mem_namePreimage; split;
                [exact HR | exact Hqn'].
            + rewrite matchb_provPreimage by exact (Hcn a Hg); exact Hm. }
        split.
        - intros [[as_ [HA Hcase]] |
                  [[as_ [HA Hh]] |
                   [a [m [Hg [Hqn [Hne Hh]]]]]]].
          + left; exists as_; split;
              [apply (proj2 (Hfib (inst_deps I) as_)); exact HA |].
            destruct Hcase as [[Hcard [a0 [Hmin Hh]]] | [Hcard Hh]].
            * destruct a0 as [m phi].
              assert (Hin : NSet.In m ms).
              { apply Hatom, mem_atomNames; exists as_; split; [exact HA |].
                exists phi; exact (AtomSet.min_elt_spec1 Hmin). }
              left; split; [exact Hcard |].
              exists (m, phi); split; [exact Hmin |].
              rewrite dependee_union_restrict by exact Hin.
              exact Hh.
            * right; split; [exact Hcard | exact Hh].
          + right; left; exists as_; split;
              [apply (proj2 (Hfib (inst_rec I) as_)); exact HA | exact Hh].
          + right; right; exists a, m.
            split; [apply Hcfib; exact Hg |].
            split; [rewrite (HconfN a Hg); exact Hqn |].
            split; [exact Hne |].
            rewrite (Hadm a m Hg Hqn); exact Hh.
        - intros [[as_ [HA Hcase]] |
                  [[as_ [HA Hh]] |
                   [a [m [Hg [Hqn [Hne Hh]]]]]]].
          + apply (proj1 (Hfib (inst_deps I) as_)) in HA.
            left; exists as_; split; [exact HA |].
            destruct Hcase as [[Hcard [a0 [Hmin Hh]]] | [Hcard Hh]].
            * destruct a0 as [m phi].
              assert (Hin : NSet.In m ms).
              { apply Hatom, mem_atomNames; exists as_; split; [exact HA |].
                exists phi; exact (AtomSet.min_elt_spec1 Hmin). }
              left; split; [exact Hcard |].
              exists (m, phi); split; [exact Hmin |].
              rewrite dependee_union_restrict in Hh by exact Hin.
              exact Hh.
            * right; split; [exact Hcard | exact Hh].
          + right; left; exists as_; split;
              [apply (proj1 (Hfib (inst_rec I) as_)); exact HA | exact Hh].
          + apply Hcfib in Hg.
            rewrite (HconfN a Hg) in Hqn.
            right; right; exists a, m.
            split; [exact Hg |].
            split; [exact Hqn |].
            split; [exact Hne |].
            rewrite (Hadm a m Hg Hqn) in Hh; exact Hh.
      Qed.

      Theorem versions_lookupDisjunct : forall I (as_ : Clause.t),
          versions I (ReducedN.Disjunct as_) = versionsDisj as_.
      Proof. intros; reflexivity. Qed.

      Theorem dependees_lookupDisjunct :
        forall I (as_ : Clause.t) (n : N.t) (phi : VersionFormula.Formula),
          dependees I (ReducedN.Disjunct as_, ReducedV.OfAtom (n, phi)) =
          dependees
            (MkInst (PackageSetFibred.tailFibre (inst_real I) n)
              DependencyRel.empty DependencyRel.empty
               (ProvidesRelFibred.nodeFibre (inst_prov I) n) ConflictRel.empty
                 (inst_root I))
            (ReducedN.Disjunct as_, ReducedV.OfAtom (n, phi)).
      Proof.
        intros I as_ n phi; cbn [dependees inst_real inst_prov].
        rewrite dependee_filter; reflexivity.
      Qed.

      Theorem versions_lookupSoft : forall I (as_ : Clause.t),
          versions I (ReducedN.Soft as_) = versionsSoft as_.
      Proof. intros; reflexivity. Qed.

      Theorem dependees_lookupSoft :
        forall I (as_ : Clause.t) (n : N.t) (phi : VersionFormula.Formula),
          dependees I (ReducedN.Soft as_, ReducedV.OfAtom (n, phi)) =
          dependees
            (MkInst (PackageSetFibred.tailFibre (inst_real I) n)
              DependencyRel.empty DependencyRel.empty
               (ProvidesRelFibred.nodeFibre (inst_prov I) n) ConflictRel.empty
                 (inst_root I))
            (ReducedN.Soft as_, ReducedV.OfAtom (n, phi)).
      Proof.
        intros I as_ n phi; cbn [dependees inst_real inst_prov].
        rewrite dependee_filter; reflexivity.
      Qed.

      Theorem versions_lookupSelector :
        forall I (n : N.t) (phi : VersionFormula.Formula),
          versions I (ReducedN.Selector (n, phi)) =
          versions
            (MkInst (PackageSetFibred.tailFibre (inst_real I) n)
              DependencyRel.empty DependencyRel.empty
               (ProvidesRelFibred.nodeFibre (inst_prov I) n) ConflictRel.empty
                 (inst_root I))
            (ReducedN.Selector (n, phi)).
      Proof.
        intros I n phi; cbn [versions inst_real inst_prov].
        symmetry; apply selectorVersions_filter.
      Qed.

      Theorem dependees_lookupSelector :
        forall I (n : N.t) (phi : VersionFormula.Formula) (v : ReducedV.t),
          dependees I (ReducedN.Selector (n, phi), v) =
          match v with
          | ReducedV.Ref m w =>
              Reduced.DependeeSet.singleton
                (ReducedN.Orig m, Reduced.VSet.singleton (ReducedV.Orig w))
          | ReducedV.RefReal u =>
              Reduced.DependeeSet.singleton
                (ReducedN.Orig n, Reduced.VSet.singleton (ReducedV.Orig u))
          | _ => Reduced.DependeeSet.empty
          end.
      Proof. intros I n phi v; destruct v; reflexivity. Qed.

    End Locality.

    Theorem debian_retraction : forall I S,
        debianResolution (coreResolution I S) = S.
    Proof.
      intros I S; apply PackageSet.ext; intros [n v].
      rewrite mem_debianResolution, mem_coreResolution.
      unfold embedPkg; cbn [fst snd].
      split; [intro H; inversion H; assumption | apply CoreReal].
    Qed.
  End Reduction.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := PackageSet.t.
    Definition IsResolution := IsResolution.
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (_ : Inst) := Reduction.debianResolution.
    Definition encode := Reduction.coreResolution.
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.debian_soundness I S.
    Definition completeness I S (_ : CompletenessHyp I) :=
      Reduction.debian_completeness I S.
  End AsReduction.
End Debian.
