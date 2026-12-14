From Stdlib Require Import Orders OrdersEx List Bool.
From PackageCalculus Require Import Prelude Core Feature ConcurrentFeature.
From PackageCalculus Require Signatures.

(* Concurrent Feature's lift.  W is Concurrent Feature over the
   wider names Orig N + Carried ReducedN and versions Orig V + Carried V.  An
   original package (n, v) is (Orig n, Orig v), of granule g v: one name
   spans every granule, as a dependency needs.  A carried core package
   (h, u) is (Carried h, Carried u), of the one granule every carried
   version shares, so that it has one version, as in the core.  A granular
   package is read as original exactly when the instance has an original
   package of its name and it is at g. *)
Module CarryConcurrentFeature (N V F G : UsualOrderedType).
  Module CF := ConcurrentFeature N V F G.
  Module C := CF.Reduction.Reduced.

  Module Codec <: Signatures.CarryingCodec C.AsCalculus CF.AsReduction.
    Import CF.Reduction.
    Module NW := LiftedUOT N CF.Reduction.ReducedN_OT.
    Module VW := LiftedUOT V V.
    Module GW := SumUOT G UnitOT.
    Module Wide := ConcurrentFeature NW VW F GW.
    Module W := Wide.AsReduction.
    Module NEqb := UOTEqb N.
    Module VEqb := UOTEqb V.
    Module FEqb := UOTEqb F.
    Module GEqb := UOTEqb G.
    Module WPEqb := UOTEqb Wide.Package.

    (* The lift takes only what the reduction erases, the granularity. *)
    Definition CarryInput := (V.t -> G.t)%type.
    Definition carryInput (I : CF.Inst) : CarryInput := CF.inst_gran I.

    Definition granW (g : V.t -> G.t) (x : VW.t) : GW.t :=
      match x with VW.Orig v => inl (g v) | VW.Carried _ => inr tt end.

    (* The codec sees only W, so it reads g off W's granularity. *)
    Definition granAt (J : Wide.Inst) (v : V.t) : option G.t :=
      match Wide.inst_gran J (VW.Orig v) with
      | inl w => Some w
      | inr _ => None
      end.

    Definition atGran (J : Wide.Inst) (v : V.t) (w : G.t) : bool :=
      match granAt J v with Some w' => GEqb.eqb w w' | None => false end.

    Definition toCore (J : Wide.Inst) (p : Wide.Package.t) :
        option C.Package.t :=
      match p with
      | (NW.Orig n, VW.Orig v) =>
          match granAt J v with
          | Some w => Some (ReducedN.GranularOrig n w, v)
          | None => None
          end
      | (NW.Carried h, VW.Carried u) => Some (h, u)
      | _ => None
      end.

    Definition recName (J : Wide.Inst) (n : N.t) : bool :=
      Wide.PackageSet.exists_ (fun p =>
          match p with
          | (NW.Orig n', VW.Orig _) => NEqb.eqb n n'
          | _ => false
          end)
        (Wide.inst_real J).

    Definition origAt (J : Wide.Inst) (n : N.t) (w : G.t) (v : V.t) : bool :=
      recName J n && atGran J v w.

    Definition fromCore (J : Wide.Inst) (q : C.Package.t) : Wide.Package.t :=
      match q with
      | (ReducedN.GranularOrig n w, v) =>
          if origAt J n w v then (NW.Orig n, VW.Orig v)
          else (NW.Carried (fst q), VW.Carried v)
      | (h, u) => (NW.Carried h, VW.Carried u)
      end.

    Definition Consistent (J : Wide.Inst) (p : Wide.Package.t) : Prop :=
      match p with
      | (NW.Orig n, VW.Orig v) => recName J n = true /\ granAt J v <> None
      | (NW.Carried (ReducedN.GranularOrig n w), VW.Carried v) =>
          origAt J n w v = false
      | (NW.Carried _, VW.Carried _) => True
      | _ => False
      end.

    (* An instance of Concurrent Feature, read in the wider types. *)
    Definition embedPkgW (p : CF.Package.t) : Wide.Package.t :=
      (NW.Orig (fst p), VW.Orig (snd p)).

    Module SOv := SetOps V VW CF.VSet Wide.VSet.
    Definition embedVSW (vs : CF.VSet.t) : Wide.VSet.t :=
      SOv.map VW.Orig vs.

    Module SOf := SetOps F F CF.Feature.FSet Wide.Feature.FSet.
    Definition embedFS (fs : CF.Feature.FSet.t) : Wide.Feature.FSet.t :=
      SOf.map (fun f => f) fs.

    Module SOp := SetOps CF.Package Wide.Package CF.PackageSet Wide.PackageSet.
    Module SOs := SetOps CF.Feature.PackageF Wide.Feature.PackageF
      CF.Feature.SupportRel Wide.Feature.SupportRel.
    Module SOdF := SetOps CF.Feature.ParameterisedDependencyElt
      Wide.Feature.ParameterisedDependencyElt
      CF.Feature.ParameterisedDependencyRel
      Wide.Feature.ParameterisedDependencyRel.
    Module SOdA := SetOps CF.Feature.AdditionalDependencyElt
      Wide.Feature.AdditionalDependencyElt CF.Feature.AdditionalDependencyRel
      Wide.Feature.AdditionalDependencyRel.

    Definition embedW (I : CF.Inst) : Wide.Inst :=
      Wide.MkInst (SOp.map embedPkgW (CF.inst_real I))
        (SOs.map (fun '(p, f) => (embedPkgW p, f)) (CF.inst_support I))
        (SOdF.map (fun '(p, (m, (vs, fs))) =>
             (embedPkgW p, (NW.Orig m, (embedVSW vs, embedFS fs))))
           (CF.inst_depsF I))
        (SOdA.map (fun '((p, f), (m, (vs, fs))) =>
             ((embedPkgW p, f), (NW.Orig m, (embedVSW vs, embedFS fs))))
           (CF.inst_depsA I))
        (granW (CF.inst_gran I)) (embedPkgW (CF.inst_root I)).

    Module SOr := SetOps CF.Feature.Featured Wide.Feature.Featured
      CF.Feature.FeaturedSet Wide.Feature.FeaturedSet.
    Module SOpi := SetOps CF.ParentElt Wide.ParentElt CF.ParentRel
        Wide.ParentRel.

    Definition embedRes (x : CF.AsReduction.Resolution) : W.Resolution :=
      (SOr.map (fun '(p, fs) => (embedPkgW p, embedFS fs)) (fst x),
       SOpi.map (fun '(q, p) => (embedPkgW q, embedPkgW p)) (snd x)).

    (* What an instance recognises, read off it alone: a feature it supports,
       an intermediate of one of its dependencies between originals, and a
       feature intermediate of such a dependency's features. *)
    Definition recGFP (J : Wide.Inst) (n : N.t) (f : F.t) (w : G.t) (v : V.t) :
        bool :=
      Wide.Feature.SupportRel.mem ((NW.Orig n, VW.Orig v), f)
        (Wide.inst_support J) && atGran J v w.

    Definition isParent (n : N.t) (v : V.t) (p : Wide.Package.t) : bool :=
      match p with
      | (NW.Orig n', VW.Orig v') => NEqb.eqb n n' && VEqb.eqb v v'
      | _ => false
      end.

    Definition isOrigName (m : N.t) (a : NW.t) : bool :=
      match a with NW.Orig m' => NEqb.eqb m m' | NW.Carried _ => false end.

    Definition recInt (J : Wide.Inst) (n : N.t) (v : V.t) (m : N.t) : bool :=
      Wide.Feature.ParameterisedDependencyRel.exists_ (fun '(p, (a, _)) =>
          isParent n v p && isOrigName m a) (Wide.inst_depsF J) ||
      Wide.Feature.AdditionalDependencyRel.exists_ (fun '((p, _), (a, _)) =>
          isParent n v p && isOrigName m a) (Wide.inst_depsA J).

    Definition recIntF (J : Wide.Inst) (n : N.t) (v : V.t) (m : N.t) (f : F.t) :
        bool :=
      Wide.Feature.ParameterisedDependencyRel.exists_ (fun '(p, (a, (_, fs))) =>
          isParent n v p && isOrigName m a && Wide.Feature.FSet.mem f fs)
        (Wide.inst_depsF J).

    Definition recIntA (J : Wide.Inst) (n : N.t) (v : V.t) (f : F.t) (m : N.t)
        (f' : F.t) : bool :=
      Wide.Feature.AdditionalDependencyRel.exists_
        (fun '((p, f0), (a, (_, fs))) =>
           isParent n v p && FEqb.eqb f f0 && isOrigName m a &&
           Wide.Feature.FSet.mem f' fs)
        (Wide.inst_depsA J).

    Definition recognised (J : Wide.Inst) (q : C.Package.t) : bool :=
      match q with
      | (ReducedN.Orig _, _) => false
      | (ReducedN.GranularOrig n w, v) => origAt J n w v
      | (ReducedN.GranularFeaturePackage n f w, v) => recGFP J n f w v
      | (ReducedN.Intermediate n v m, _) => recInt J n v m
      | (ReducedN.IntermediateF n v m f, _) => recIntF J n v m f
      | (ReducedN.IntermediateA n v f m f', _) => recIntA J n v f m f'
      end.

    Definition isGO (q : C.Package.t) : bool :=
      match q with (ReducedN.GranularOrig _ _, _) => true | _ => false end.

    (* Kept by decode, as a package: every granular package, and every other
       package that is not recognised. *)
    Definition kept (J : Wide.Inst) (q : C.Package.t) : bool :=
      isGO q || negb (recognised J q).

    Module SOcf := SetOps C.Package F C.PackageSet Wide.Feature.FSet.
    Definition featsW (J : Wide.Inst) (n : N.t) (w : G.t) (v : V.t)
        (S' : C.PackageSet.t) : Wide.Feature.FSet.t :=
      SOcf.filterMap (fun q =>
          match q with
          | (ReducedN.GranularFeaturePackage n' f w', v') =>
              if C.Package.eq_dec q (ReducedN.GranularFeaturePackage n f w, v)
              then if recGFP J n f w v then Some f else None
              else None
          | _ => None
          end) S'.

    Definition featsDec (J : Wide.Inst) (q : C.Package.t)
        (S' : C.PackageSet.t) : Wide.Feature.FSet.t :=
      match q with
      | (ReducedN.GranularOrig n w, v) =>
          if origAt J n w v then featsW J n w v S'
          else Wide.Feature.FSet.empty
      | _ => Wide.Feature.FSet.empty
      end.

    Module SOcF := SetOps C.Package Wide.Feature.Featured C.PackageSet
      Wide.Feature.FeaturedSet.
    Definition decSet (J : Wide.Inst) (S' : C.PackageSet.t) :
        Wide.Feature.FeaturedSet.t :=
      SOcF.filterMap (fun q =>
          if kept J q then Some (fromCore J q, featsDec J q S') else None) S'.

    (* A W package is in the decoded set when it is the image of a kept
       package of S'. *)
    Definition inDec (J : Wide.Inst) (S' : C.PackageSet.t)
        (p : Wide.Package.t) : bool :=
      match toCore J p with
      | Some q => C.PackageSet.mem q S' && WPEqb.eqb (fromCore J q) p &&
                  kept J q
      | None => false
      end.

    Definition hasFeat (J : Wide.Inst) (S' : C.PackageSet.t)
        (p : Wide.Package.t) (f : F.t) : bool :=
      inDec J S' p &&
      match p with
      | (NW.Orig n, VW.Orig v) =>
          match granAt J v with
          | Some w =>
              C.PackageSet.mem (ReducedN.GranularFeaturePackage n f w, v) S' &&
              recGFP J n f w v
          | None => false
          end
      | _ => false
      end.

    Module SOxp := SetOps VW Wide.ParentElt Wide.VSet Wide.ParentRel.
    (* The reduction's parents: a version whose intermediate is chosen. *)
    Definition chosenInt (S' : C.PackageSet.t) (n : N.t) (v : V.t) (m : N.t)
        (p : Wide.Package.t) (a : NW.t) (vs : Wide.VSet.t) : Wide.ParentRel.t :=
      SOxp.filterMap (fun x =>
          match x with
          | VW.Orig u =>
              if C.PackageSet.mem (ReducedN.Intermediate n v m, u) S'
              then Some ((a, x), p) else None
          | VW.Carried _ => None
          end) vs.

    (* A carried dependency's parent: whichever version is chosen. *)
    Definition chosenAny (J : Wide.Inst) (S' : C.PackageSet.t)
        (p : Wide.Package.t)
        (a : NW.t) (vs : Wide.VSet.t) : Wide.ParentRel.t :=
      SOxp.filterMap (fun x =>
          if inDec J S' (a, x) then Some ((a, x), p) else None) vs.

    Module SOpF := SetOps Wide.Feature.ParameterisedDependencyElt Wide.ParentElt
      Wide.Feature.ParameterisedDependencyRel Wide.ParentRel.
    Module SOpA := SetOps Wide.Feature.AdditionalDependencyElt Wide.ParentElt
      Wide.Feature.AdditionalDependencyRel Wide.ParentRel.

    Definition decPi (J : Wide.Inst) (S' : C.PackageSet.t) : Wide.ParentRel.t :=
      Wide.ParentRel.union
        (SOpF.unionMap (fun '(p, (a, (vs, _))) =>
             match p, a with
             | (NW.Orig n, VW.Orig v), NW.Orig m =>
                 match granAt J v with
                 | Some w =>
                     if C.PackageSet.mem (ReducedN.GranularOrig n w, v) S'
                     then chosenInt S' n v m p a vs else Wide.ParentRel.empty
                 | None => Wide.ParentRel.empty
                 end
             | _, _ =>
                 if inDec J S' p then chosenAny J S' p a vs
                 else Wide.ParentRel.empty
             end) (Wide.inst_depsF J))
        (SOpA.unionMap (fun '((p, f), (a, (vs, _))) =>
             match p, a with
             | (NW.Orig n, VW.Orig v), NW.Orig m =>
                 match granAt J v with
                 | Some w =>
                     if C.PackageSet.mem
                          (ReducedN.GranularFeaturePackage n f w, v) S'
                     then chosenInt S' n v m p a vs else Wide.ParentRel.empty
                 | None => Wide.ParentRel.empty
                 end
             | _, _ =>
                 if hasFeat J S' p f then chosenAny J S' p a vs
                 else Wide.ParentRel.empty
             end) (Wide.inst_depsA J)).

    Definition decodeW (J : Wide.Inst) (S' : C.PackageSet.t) :
        W.Resolution :=
      (decSet J S', decPi J S').

    (* Encode: each chosen package by toCore, the feature packages of the
       chosen originals' features, and the reduction's intermediates for
       each active dependency between originals.  A carried dependency adds
       nothing: its target is itself chosen. *)
    Module SOwc := SetOps Wide.Feature.Featured C.Package
        Wide.Feature.FeaturedSet
      C.PackageSet.
    Module SOfc := SetOps F C.Package Wide.Feature.FSet C.PackageSet.
    Module SOxc := SetOps VW C.Package Wide.VSet C.PackageSet.
    Module SOdc := SetOps Wide.Feature.ParameterisedDependencyElt C.Package
      Wide.Feature.ParameterisedDependencyRel C.PackageSet.
    Module SOac := SetOps Wide.Feature.AdditionalDependencyElt C.Package
      Wide.Feature.AdditionalDependencyRel C.PackageSet.

    Definition activeInts (S : Wide.Feature.FeaturedSet.t)
        (pi : Wide.ParentRel.t)
        (p : Wide.Package.t) (fs : Wide.Feature.FSet.t) (a : NW.t)
        (vs : Wide.VSet.t)
        (h : V.t -> C.PackageSet.t) : C.PackageSet.t :=
      SOxc.unionMap (fun x =>
          match x with
          | VW.Orig u =>
              if Wide.Reduction.activeb S pi p fs a x then h u
              else C.PackageSet.empty
          | VW.Carried _ => C.PackageSet.empty
          end) vs.

    Definition encodeW (J : Wide.Inst) (x : W.Resolution) :
        C.PackageSet.t :=
      let S := fst x in
      let pi := snd x in
      C.PackageSet.union
        (SOwc.filterMap (fun '(p, _) => toCore J p) S)
      (C.PackageSet.union
        (SOwc.unionMap (fun '(p, fs) =>
             match p with
             | (NW.Orig n, VW.Orig v) =>
                 match granAt J v with
                 | Some w =>
                     SOfc.map (fun f =>
                               (ReducedN.GranularFeaturePackage n f w, v))
                       fs
                 | None => C.PackageSet.empty
                 end
             | _ => C.PackageSet.empty
             end) S)
      (C.PackageSet.union
        (SOdc.unionMap (fun '(p, (a, (vs, fs))) =>
             match p, a with
             | (NW.Orig n, VW.Orig v), NW.Orig m =>
                 activeInts S pi p fs a vs (fun u =>
                   C.PackageSet.add (ReducedN.Intermediate n v m, u)
                     (SOfc.map (fun f => (ReducedN.IntermediateF n v m f, u))
                      fs))
             | _, _ => C.PackageSet.empty
             end) (Wide.inst_depsF J))
        (SOac.unionMap (fun '((p, f), (a, (vs, fs))) =>
             match p, a with
             | (NW.Orig n, VW.Orig v), NW.Orig m =>
                 activeInts S pi p fs a vs (fun u =>
                   C.PackageSet.add (ReducedN.Intermediate n v m, u)
                     (SOfc.map (fun f' =>
                                (ReducedN.IntermediateA n v f m f', u))
                        fs))
             | _, _ => C.PackageSet.empty
             end) (Wide.inst_depsA J)))).

    (* fromCore J is a bijection from core packages onto the W packages
       consistent with J, with toCore J as its inverse. *)
    Lemma toCore_fromCore : forall J q, toCore J (fromCore J q) = Some q.
    Proof.
      intros J [[n0 | n w | n f w | n v m | n v m f | n v f m f'] u];
        cbn [fromCore toCore fst]; try reflexivity.
      destruct (origAt J n w u) eqn:E; [| reflexivity].
      unfold origAt, atGran in E; apply andb_true_iff in E; destruct E as [_ E].
      cbn [toCore]; destruct (granAt J u) as [w' |]; [| discriminate E].
      apply GEqb.eqb_true_iff in E; subst w'; reflexivity.
    Qed.

    Lemma fromCore_consistent : forall J q, Consistent J (fromCore J q).
    Proof.
      intros J [[n0 | n w | n f w | n v m | n v m f | n v f m f'] u];
        cbn [fromCore Consistent fst]; try exact I.
      destruct (origAt J n w u) eqn:E; cbn [Consistent]; [| exact E].
      unfold origAt, atGran in E; apply andb_true_iff in E.
      destruct E as [E1 E].
      split; [exact E1 |]; destruct (granAt J u); [discriminate | ].
      discriminate E.
    Qed.

    Lemma fromCore_toCore : forall J p q, Consistent J p ->
        toCore J p = Some q -> fromCore J q = p.
    Proof.
      intros J [[n | h] [v | u]] q Hc E; cbn [Consistent] in Hc;
        cbn [toCore] in E; try discriminate E; try contradiction.
      - destruct (granAt J v) as [w |] eqn:Eg; [| discriminate E].
        injection E as <-; cbn [fromCore]; unfold origAt, atGran.
        rewrite (proj1 Hc), Eg, GEqb.eqb_refl; reflexivity.
      - injection E as <-.
        destruct h as [n0 | n w | n f w | n v m | n v m f | n v f m f'];
          cbn [fromCore fst] in Hc |- *; try reflexivity.
        rewrite Hc; reflexivity.
    Qed.

    Lemma embedPkgW_inj : forall p q, embedPkgW p = embedPkgW q -> p = q.
    Proof.
      intros [n v] [n' v'] E; cbn in E; injection E; intros; subst.
      reflexivity.
    Qed.

    Lemma mem_embedVSW : forall vs x, Wide.VSet.In x (embedVSW vs) <->
        exists u, x = VW.Orig u /\ CF.VSet.In u vs.
    Proof.
      intros vs x; unfold embedVSW; rewrite SOv.mem_map.
      split; intros [u [H1 H2]]; exists u; auto.
    Qed.

    Lemma mem_embedVSW_orig : forall vs u,
        Wide.VSet.In (VW.Orig u) (embedVSW vs) <-> CF.VSet.In u vs.
    Proof.
      intros vs u; rewrite mem_embedVSW; split.
      - intros [u' [E H]]; injection E as ->; exact H.
      - intro H; exists u; auto.
    Qed.

    Lemma mem_embedFS : forall fs f, Wide.Feature.FSet.In f (embedFS fs) <->
        CF.Feature.FSet.In f fs.
    Proof.
      intros fs f; unfold embedFS.
      exact (SOf.mem_map_inj (fun f => f) fs f (fun a b H => H)).
    Qed.

    Lemma embedFS_inj : forall fs fs', embedFS fs = embedFS fs' -> fs = fs'.
    Proof.
      intros fs fs' E; apply CF.Feature.FSet.ext; intro f.
      rewrite <- !mem_embedFS, E; reflexivity.
    Qed.

    Lemma embedFS_empty : embedFS CF.Feature.FSet.empty =
        Wide.Feature.FSet.empty.
    Proof.
      apply Wide.Feature.FSet.ext; intro f; rewrite mem_embedFS; split; intro H;
        [destruct (CF.Feature.FSet.empty_spec H)
        | destruct (Wide.Feature.FSet.empty_spec H)].
    Qed.

    Lemma embedFS_subset : forall fs fs',
        Wide.Feature.FSet.Subset (embedFS fs) (embedFS fs') <->
        CF.Feature.FSet.Subset fs fs'.
    Proof.
      intros fs fs'; split; intros H f Hf;
        apply mem_embedFS; apply H; apply mem_embedFS; exact Hf.
    Qed.

    Section EmbedInst.
      Variable J : CF.Inst.
      Let g := CF.inst_gran J.

      Lemma granAt_embedW : forall v, granAt (embedW J) v = Some (g v).
      Proof. reflexivity. Qed.

      Lemma mem_embedReal : forall n v,
          Wide.PackageSet.In (NW.Orig n, VW.Orig v)
            (Wide.inst_real (embedW J)) <->
          CF.PackageSet.In (n, v) (CF.inst_real J).
      Proof.
        intros n v; cbn [embedW Wide.inst_real]; rewrite SOp.mem_map; split.
        - intros [[n' v'] [H E]]; cbn in E; injection E as -> ->; auto.
        - intro H; exists (n, v); auto.
      Qed.

      Lemma mem_embedSupport : forall n v f,
          Wide.Feature.SupportRel.In ((NW.Orig n, VW.Orig v), f)
            (Wide.inst_support (embedW J)) <->
          CF.Feature.SupportRel.In ((n, v), f) (CF.inst_support J).
      Proof.
        intros n v f; cbn [embedW Wide.inst_support]; rewrite SOs.mem_map.
        split.
        - intros [[[n' v'] f'] [H E]]; cbn in E; injection E as -> -> ->.
          auto.
        - intro H; exists ((n, v), f); auto.
      Qed.

      Lemma mem_embedDepsF : forall p a vs fs,
          Wide.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
            (Wide.inst_depsF (embedW J)) <->
          exists n v m vs0 fs0, p = (NW.Orig n, VW.Orig v) /\ a = NW.Orig m /\
            vs = embedVSW vs0 /\ fs = embedFS fs0 /\
            CF.Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs0, fs0)))
              (CF.inst_depsF J).
      Proof.
        intros p a vs fs; cbn [embedW Wide.inst_depsF]; rewrite SOdF.mem_map.
        split.
        - intros [[[n v] [m [vs0 fs0]]] [H E]]; cbn in E.
          injection E as -> -> -> ->; exists n, v, m, vs0, fs0; auto.
        - intros (n & v & m & vs0 & fs0 & -> & -> & -> & -> & H).
          exists ((n, v), (m, (vs0, fs0))); auto.
      Qed.

      Lemma mem_embedDepsA : forall p f a vs fs,
          Wide.Feature.AdditionalDependencyRel.In ((p, f), (a, (vs, fs)))
            (Wide.inst_depsA (embedW J)) <->
          exists n v m vs0 fs0, p = (NW.Orig n, VW.Orig v) /\ a = NW.Orig m /\
            vs = embedVSW vs0 /\ fs = embedFS fs0 /\
            CF.Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs0, fs0)))
              (CF.inst_depsA J).
      Proof.
        intros p f a vs fs; cbn [embedW Wide.inst_depsA]; rewrite SOdA.mem_map.
        split.
        - intros [[[[n v] f'] [m [vs0 fs0]]] [H E]]; cbn in E.
          injection E as -> -> -> -> ->; exists n, v, m, vs0, fs0; auto.
        - intros (n & v & m & vs0 & fs0 & -> & -> & -> & -> & H).
          exists (((n, v), f), (m, (vs0, fs0))); auto.
      Qed.

      Lemma recName_embedW : forall n v,
          CF.PackageSet.In (n, v) (CF.inst_real J) ->
          recName (embedW J) n = true.
      Proof.
        intros n v H; unfold recName; apply Wide.PackageSet.exists_spec'.
        exists (NW.Orig n, VW.Orig v); split;
          [apply mem_embedReal; auto | apply NEqb.eqb_refl].
      Qed.

      Lemma origAt_embedW : forall n v,
          CF.PackageSet.In (n, v) (CF.inst_real J) ->
          origAt (embedW J) n (g v) v = true.
      Proof.
        intros n v H; unfold origAt, atGran; rewrite (recName_embedW n v H).
        rewrite granAt_embedW; apply GEqb.eqb_refl.
      Qed.

      Lemma recGFP_embedW : forall n f v,
          CF.Feature.SupportRel.In ((n, v), f) (CF.inst_support J) ->
          recGFP (embedW J) n f (g v) v = true.
      Proof.
        intros n f v H; unfold recGFP, atGran; rewrite granAt_embedW.
        rewrite GEqb.eqb_refl, andb_true_r.
        apply Wide.Feature.SupportRel.mem_spec, mem_embedSupport; exact H.
      Qed.

      Lemma isParent_refl : forall n v,
          isParent n v (NW.Orig n, VW.Orig v) = true.
      Proof.
        intros n v; cbn; rewrite NEqb.eqb_refl, VEqb.eqb_refl; reflexivity.
      Qed.

      Lemma isOrigName_refl : forall m, isOrigName m (NW.Orig m) = true.
      Proof. intro m; cbn; apply NEqb.eqb_refl. Qed.

      Lemma recInt_embedW_F : forall n v m vs fs,
          CF.Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
            (CF.inst_depsF J) ->
          recInt (embedW J) n v m = true.
      Proof.
        intros n v m vs fs H; unfold recInt; apply orb_true_iff; left.
        apply Wide.Feature.ParameterisedDependencyRel.exists_spec'.
        exists ((NW.Orig n, VW.Orig v), (NW.Orig m, (embedVSW vs, embedFS fs))).
        split; [apply mem_embedDepsF; exists n, v, m, vs, fs; auto |].
        cbn beta iota; rewrite isParent_refl, isOrigName_refl; reflexivity.
      Qed.

      Lemma recInt_embedW_A : forall n v f m vs fs,
          CF.Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
            (CF.inst_depsA J) ->
          recInt (embedW J) n v m = true.
      Proof.
        intros n v f m vs fs H; unfold recInt; apply orb_true_iff; right.
        apply Wide.Feature.AdditionalDependencyRel.exists_spec'.
        exists (((NW.Orig n, VW.Orig v), f),
          (NW.Orig m, (embedVSW vs, embedFS fs))).
        split; [apply mem_embedDepsA; exists n, v, m, vs, fs; auto |].
        cbn beta iota; rewrite isParent_refl, isOrigName_refl; reflexivity.
      Qed.

      Lemma recIntF_embedW : forall n v m vs fs f,
          CF.Feature.ParameterisedDependencyRel.In ((n, v), (m, (vs, fs)))
            (CF.inst_depsF J) -> CF.Feature.FSet.In f fs ->
          recIntF (embedW J) n v m f = true.
      Proof.
        intros n v m vs fs f H Hf; unfold recIntF.
        apply Wide.Feature.ParameterisedDependencyRel.exists_spec'.
        exists ((NW.Orig n, VW.Orig v), (NW.Orig m, (embedVSW vs, embedFS fs))).
        split; [apply mem_embedDepsF; exists n, v, m, vs, fs; auto |].
        cbn beta iota; rewrite isParent_refl, isOrigName_refl.
        apply Wide.Feature.FSet.mem_spec, mem_embedFS; exact Hf.
      Qed.

      Lemma recIntA_embedW : forall n v f m vs fs f',
          CF.Feature.AdditionalDependencyRel.In (((n, v), f), (m, (vs, fs)))
            (CF.inst_depsA J) -> CF.Feature.FSet.In f' fs ->
          recIntA (embedW J) n v f m f' = true.
      Proof.
        intros n v f m vs fs f' H Hf; unfold recIntA.
        apply Wide.Feature.AdditionalDependencyRel.exists_spec'.
        exists (((NW.Orig n, VW.Orig v), f),
          (NW.Orig m, (embedVSW vs, embedFS fs))).
        split; [apply mem_embedDepsA; exists n, v, m, vs, fs; auto |].
        cbn beta iota; rewrite isParent_refl, isOrigName_refl, FEqb.eqb_refl.
        apply Wide.Feature.FSet.mem_spec, mem_embedFS; exact Hf.
      Qed.

      (* Every package of the reduction's output is recognised by the
         embedding of its input. *)
      Lemma recognised_real : forall q,
          C.PackageSet.In q (reduceReal J) -> recognised (embedW J) q = true.
      Proof.
        intros q H; apply mem_reduceReal in H.
        destruct H as [n v H | n f v H | n v m vs fs u H Hu
          | n v m vs fs u f H Hu Hf | n v f m vs fs u H Hu
          | n v f m vs fs u f' H Hu Hf]; cbn [recognised].
        - apply CF.Feature.Reduction.mem_reduceReal_orig in H.
          exact (origAt_embedW n v H).
        - apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H.
          exact (recGFP_embedW n f v (proj1 H)).
        - exact (recInt_embedW_F n v m vs fs H).
        - exact (recIntF_embedW n v m vs fs f H Hf).
        - exact (recInt_embedW_A n v f m vs fs H).
        - exact (recIntA_embedW n v f m vs fs f' H Hf).
      Qed.
    End EmbedInst.

    Lemma mem_featsW : forall J n w v S' f,
        Wide.Feature.FSet.In f (featsW J n w v S') <->
        C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v) S' /\
        recGFP J n f w v = true.
    Proof.
      intros J n w v S' f; unfold featsW; rewrite SOcf.mem_filterMap; split.
      - intros [[[n0 | n' w' | n' f' w' | n' v' m | n' v' m f'
                 | n' v' f' m f''] u] [Hq E]];
          cbn beta iota in E; try discriminate E.
        destruct (C.Package.eq_dec _ _) as [Eq | _]; [| discriminate E].
        injection Eq as -> -> ->.
        destruct (recGFP J n f' w v) eqn:Hr; [| discriminate E].
        injection E as <-; auto.
      - intros [Hq Hr]; exists (ReducedN.GranularFeaturePackage n f w, v).
        split; [exact Hq | cbn beta iota].
        rewrite dec_refl, Hr; reflexivity.
    Qed.

    Lemma mem_decSet : forall J S' p fs,
        Wide.Feature.FeaturedSet.In (p, fs) (decSet J S') <->
        exists q, C.PackageSet.In q S' /\ kept J q = true /\
          p = fromCore J q /\ fs = featsDec J q S'.
    Proof.
      intros J S' p fs; unfold decSet; rewrite SOcF.mem_filterMap_if; split.
      - intros [q [Hq [Hk E]]]; injection E as -> ->; exists q; auto.
      - intros (q & Hq & Hk & -> & ->); exists q; auto.
    Qed.

    Lemma mem_chosenInt : forall S' n v m p a vs e,
        Wide.ParentRel.In e (chosenInt S' n v m p a vs) <->
        exists u, e = ((a, VW.Orig u), p) /\ Wide.VSet.In (VW.Orig u) vs /\
          C.PackageSet.In (ReducedN.Intermediate n v m, u) S'.
    Proof.
      intros S' n v m p a vs e; unfold chosenInt; rewrite SOxp.mem_filterMap.
      split.
      - intros [[u | u] [Hx E]]; cbn beta iota in E; [| discriminate E].
        destruct (C.PackageSet.mem _ S') eqn:Hm; [| discriminate E].
        injection E as <-; exists u; split; [reflexivity |].
        split; [exact Hx | apply C.PackageSet.mem_spec; exact Hm].
      - intros (u & -> & Hx & Hm); exists (VW.Orig u).
        split; [exact Hx | cbn beta iota].
        rewrite (proj2 (C.PackageSet.mem_spec _ _) Hm); reflexivity.
    Qed.

    Definition OrigDep (p : Wide.Package.t) (a : NW.t) : bool :=
      match p, a with
      | (NW.Orig _, VW.Orig _), NW.Orig _ => true
      | _, _ => false
      end.

    Lemma mem_decPi : forall J S' e,
        Wide.ParentRel.In e (decPi J S') <->
        (exists n v w m vs fs,
           Wide.Feature.ParameterisedDependencyRel.In
             ((NW.Orig n, VW.Orig v), (NW.Orig m, (vs, fs)))
             (Wide.inst_depsF J) /\
           granAt J v = Some w /\
           C.PackageSet.In (ReducedN.GranularOrig n w, v) S' /\
           Wide.ParentRel.In e
             (chosenInt S' n v m (NW.Orig n, VW.Orig v) (NW.Orig m) vs))
        \/
        (exists p a vs fs,
           Wide.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
             (Wide.inst_depsF J) /\
           OrigDep p a = false /\ inDec J S' p = true /\
           Wide.ParentRel.In e (chosenAny J S' p a vs))
        \/
        (exists n v w f m vs fs,
           Wide.Feature.AdditionalDependencyRel.In
             (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs)))
             (Wide.inst_depsA J) /\
           granAt J v = Some w /\
           C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v) S' /\
           Wide.ParentRel.In e
             (chosenInt S' n v m (NW.Orig n, VW.Orig v) (NW.Orig m) vs))
        \/
        (exists p f a vs fs,
           Wide.Feature.AdditionalDependencyRel.In ((p, f), (a, (vs, fs)))
             (Wide.inst_depsA J) /\
           OrigDep p a = false /\ hasFeat J S' p f = true /\
           Wide.ParentRel.In e (chosenAny J S' p a vs)).
    Proof.
      intros J S' e; unfold decPi.
      rewrite Wide.ParentRel.union_spec, SOpF.mem_unionMap, SOpA.mem_unionMap.
      split.
      - intros [[[p [a [vs fs]]] [Hd He]] | [[[p f] [a [vs fs]]] [Hd He]]].
        + destruct p as [[n | h] [v | u]], a as [m | h'];
            cbn beta iota in He.
          1: { destruct (granAt J v) as [w |] eqn:Eg;
                 [| destruct (Wide.ParentRel.empty_spec He)].
               apply SOpF.in_if_empty in He; destruct He as [Hb He].
               left; apply C.PackageSet.mem_spec in Hb;
               exists n, v, w, m, vs, fs; auto. }
          all: apply SOpF.in_if_empty in He; destruct He as [Hb He];
            right; left; do 4 eexists;
            split; [exact Hd | split; [reflexivity | split; eassumption]].
        + destruct p as [[n | h] [v | u]], a as [m | h'];
            cbn beta iota in He.
          1: { destruct (granAt J v) as [w |] eqn:Eg;
                 [| destruct (Wide.ParentRel.empty_spec He)].
               apply SOpA.in_if_empty in He; destruct He as [Hb He].
               right; right; left; apply C.PackageSet.mem_spec in Hb;
               exists n, v, w, f, m, vs, fs; auto. }
          all: apply SOpA.in_if_empty in He; destruct He as [Hb He];
            right; right; right; do 5 eexists;
            split; [exact Hd | split; [reflexivity | split; eassumption]].
      - intros [(n & v & w & m & vs & fs & Hd & Eg & Hs & He)
               | [(p & a & vs & fs & Hd & Ho & Hp & He)
               | [(n & v & w & f & m & vs & fs & Hd & Eg & Hs & He)
               | (p & f & a & vs & fs & Hd & Ho & Hp & He)]]].
        + left; exists ((NW.Orig n, VW.Orig v), (NW.Orig m, (vs, fs))).
          split; [exact Hd | cbn beta iota; rewrite Eg].
          apply SOpF.in_if_empty; split;
            [apply C.PackageSet.mem_spec; exact Hs | exact He].
        + left; exists (p, (a, (vs, fs))); split; [exact Hd |].
          destruct p as [[n | h] [v | u]], a as [m | h'];
            cbn in Ho; try discriminate Ho; cbn beta iota;
            apply SOpF.in_if_empty; split; assumption.
        + right; exists (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs))).
          split; [exact Hd | cbn beta iota; rewrite Eg].
          apply SOpA.in_if_empty; split;
            [apply C.PackageSet.mem_spec; exact Hs | exact He].
        + right; exists ((p, f), (a, (vs, fs))); split; [exact Hd |].
          destruct p as [[n | h] [v | u]], a as [m | h'];
            cbn in Ho; try discriminate Ho; cbn beta iota;
            apply SOpA.in_if_empty; split; assumption.
    Qed.

    Inductive EncW (J : Wide.Inst) (S : Wide.Feature.FeaturedSet.t)
        (pi : Wide.ParentRel.t) : C.Package.t -> Prop :=
    | EncPkg : forall p fs q, Wide.Feature.FeaturedSet.In (p, fs) S ->
        toCore J p = Some q -> EncW J S pi q
    | EncFeat : forall n v w fs f,
        Wide.Feature.FeaturedSet.In ((NW.Orig n, VW.Orig v), fs) S ->
        granAt J v = Some w -> Wide.Feature.FSet.In f fs ->
        EncW J S pi (ReducedN.GranularFeaturePackage n f w, v)
    | EncFInt : forall n v m vs fs u,
        Wide.Feature.ParameterisedDependencyRel.In
          ((NW.Orig n, VW.Orig v), (NW.Orig m, (vs, fs))) (Wide.inst_depsF J) ->
        Wide.VSet.In (VW.Orig u) vs ->
        Wide.Reduction.activeb S pi (NW.Orig n, VW.Orig v) fs (NW.Orig m)
          (VW.Orig u) = true ->
        EncW J S pi (ReducedN.Intermediate n v m, u)
    | EncFIntF : forall n v m vs fs u f,
        Wide.Feature.ParameterisedDependencyRel.In
          ((NW.Orig n, VW.Orig v), (NW.Orig m, (vs, fs))) (Wide.inst_depsF J) ->
        Wide.VSet.In (VW.Orig u) vs ->
        Wide.Reduction.activeb S pi (NW.Orig n, VW.Orig v) fs (NW.Orig m)
          (VW.Orig u) = true ->
        Wide.Feature.FSet.In f fs ->
        EncW J S pi (ReducedN.IntermediateF n v m f, u)
    | EncAInt : forall n v f m vs fs u,
        Wide.Feature.AdditionalDependencyRel.In
          (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs)))
          (Wide.inst_depsA J) ->
        Wide.VSet.In (VW.Orig u) vs ->
        Wide.Reduction.activeb S pi (NW.Orig n, VW.Orig v) fs (NW.Orig m)
          (VW.Orig u) = true ->
        EncW J S pi (ReducedN.Intermediate n v m, u)
    | EncAIntA : forall n v f m vs fs u f',
        Wide.Feature.AdditionalDependencyRel.In
          (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs)))
          (Wide.inst_depsA J) ->
        Wide.VSet.In (VW.Orig u) vs ->
        Wide.Reduction.activeb S pi (NW.Orig n, VW.Orig v) fs (NW.Orig m)
          (VW.Orig u) = true ->
        Wide.Feature.FSet.In f' fs ->
        EncW J S pi (ReducedN.IntermediateA n v f m f', u).

    Lemma mem_encodeW : forall J x q,
        C.PackageSet.In q (encodeW J x) <-> EncW J (fst x) (snd x) q.
    Proof.
      intros J x q; unfold encodeW; cbv zeta.
      rewrite !C.PackageSet.union_spec, SOwc.mem_filterMap, SOwc.mem_unionMap,
        SOdc.mem_unionMap, SOac.mem_unionMap.
      split.
      - intros [[[p fs] [H E]] | [[[p fs] [H Hq]] |
                [[[p [a [vs fs]]] [H Hq]] | [[[p f] [a [vs fs]]] [H Hq]]]]].
        + exact (EncPkg _ _ _ p fs q H E).
        + destruct p as [[n | h] [v | u]]; cbn beta iota in Hq;
            try destruct (SOfc.empty_in _ Hq).
          destruct (granAt J v) as [w |] eqn:Eg;
            [| destruct (SOfc.empty_in _ Hq)].
          apply SOfc.mem_map in Hq; destruct Hq as [f [Hf ->]].
          exact (EncFeat _ _ _ n v w fs f H Eg Hf).
        + destruct p as [[n | h] [v | u]], a as [m | h'];
            cbn beta iota in Hq; try destruct (SOfc.empty_in _ Hq).
          unfold activeInts in Hq; apply SOxc.mem_unionMap in Hq.
          destruct Hq as [[u | u] [Hx Hq]]; cbn beta iota in Hq;
            [| destruct (SOfc.empty_in _ Hq)].
          destruct (Wide.Reduction.activeb _ _ _ _ _ _) eqn:Ha;
            [| destruct (SOfc.empty_in _ Hq)].
          apply C.PackageSet.add_spec in Hq; destruct Hq as [-> | Hq].
          * exact (EncFInt _ _ _ n v m vs fs u H Hx Ha).
          * apply SOfc.mem_map in Hq; destruct Hq as [f [Hf ->]].
            exact (EncFIntF _ _ _ n v m vs fs u f H Hx Ha Hf).
        + destruct p as [[n | h] [v | u]], a as [m | h'];
            cbn beta iota in Hq; try destruct (SOfc.empty_in _ Hq).
          unfold activeInts in Hq; apply SOxc.mem_unionMap in Hq.
          destruct Hq as [[u | u] [Hx Hq]]; cbn beta iota in Hq;
            [| destruct (SOfc.empty_in _ Hq)].
          destruct (Wide.Reduction.activeb _ _ _ _ _ _) eqn:Ha;
            [| destruct (SOfc.empty_in _ Hq)].
          apply C.PackageSet.add_spec in Hq; destruct Hq as [-> | Hq].
          * exact (EncAInt _ _ _ n v f m vs fs u H Hx Ha).
          * apply SOfc.mem_map in Hq; destruct Hq as [f' [Hf ->]].
            exact (EncAIntA _ _ _ n v f m vs fs u f' H Hx Ha Hf).
      - intros [p fs q' H E | n v w fs f H Hg Hf | n v m vs fs u H Hx Ha
               | n v m vs fs u f H Hx Ha Hf | n v f m vs fs u H Hx Ha
               | n v f m vs fs u f' H Hx Ha Hf].
        + left; exists (p, fs); split; [exact H | exact E].
        + right; left; exists ((NW.Orig n, VW.Orig v), fs); split; [exact H |].
          cbn beta iota; rewrite Hg; apply SOfc.mem_map; exists f; auto.
        + right; right; left;
          exists ((NW.Orig n, VW.Orig v), (NW.Orig m, (vs, fs))).
          split; [exact H | cbn beta iota; unfold activeInts].
          apply SOxc.mem_unionMap; exists (VW.Orig u); split; [exact Hx |].
          cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; left.
          reflexivity.
        + right; right; left;
          exists ((NW.Orig n, VW.Orig v), (NW.Orig m, (vs, fs))).
          split; [exact H | cbn beta iota; unfold activeInts].
          apply SOxc.mem_unionMap; exists (VW.Orig u); split; [exact Hx |].
          cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; right.
          apply SOfc.mem_map; exists f; auto.
        + right; right; right.
          exists (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs))).
          split; [exact H | cbn beta iota; unfold activeInts].
          apply SOxc.mem_unionMap; exists (VW.Orig u); split; [exact Hx |].
          cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; left.
          reflexivity.
        + right; right; right.
          exists (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs))).
          split; [exact H | cbn beta iota; unfold activeInts].
          apply SOxc.mem_unionMap; exists (VW.Orig u); split; [exact Hx |].
          cbn beta iota; rewrite Ha; apply C.PackageSet.add_spec; right.
          apply SOfc.mem_map; exists f'; auto.
    Qed.

    Lemma mem_embedS : forall x p' fs',
        Wide.Feature.FeaturedSet.In (p', fs') (fst (embedRes x)) <->
        exists p fs, p' = embedPkgW p /\ fs' = embedFS fs /\
          CF.Feature.FeaturedSet.In (p, fs) (fst x).
    Proof.
      intros x p' fs'; unfold embedRes; cbn [fst]; rewrite SOr.mem_map.
      split.
      - intros [[p fs] [H E]]; cbn beta iota in E; injection E as -> ->.
        exists p, fs; auto.
      - intros (p & fs & -> & -> & H); exists (p, fs); auto.
    Qed.

    Lemma mem_embedPi : forall x q' p',
        Wide.ParentRel.In (q', p') (snd (embedRes x)) <->
        exists q p, q' = embedPkgW q /\ p' = embedPkgW p /\
          CF.ParentRel.In (q, p) (snd x).
    Proof.
      intros x q' p'; unfold embedRes; cbn [snd]; rewrite SOpi.mem_map.
      split.
      - intros [[q p] [H E]]; cbn beta iota in E; injection E as -> ->.
        exists q, p; auto.
      - intros (q & p & -> & -> & H); exists (q, p); auto.
    Qed.

    Lemma activeb_embed : forall x n v fs m u,
        Wide.Reduction.activeb (fst (embedRes x)) (snd (embedRes x))
          (NW.Orig n, VW.Orig v) (embedFS fs) (NW.Orig m) (VW.Orig u) =
        CF.Reduction.activeb (fst x) (snd x) (n, v) fs m u.
    Proof.
      intros x n v fs m u; apply Bool.eq_iff_eq_true.
      rewrite Wide.Reduction.activeb_iff, CF.Reduction.activeb_iff.
      split.
      - intros ([fs_p Hp] & [fs' [Hs Ht]] & Hpi).
        apply mem_embedS in Hp; destruct Hp as (p0 & fs0 & E & _ & Hp).
        apply (embedPkgW_inj (n, v)) in E; subst p0.
        apply mem_embedS in Ht; destruct Ht as (q0 & fs1 & E & -> & Ht).
        apply (embedPkgW_inj (m, u)) in E; subst q0.
        apply mem_embedPi in Hpi; destruct Hpi as (q1 & p1 & E1 & E2 & Hpi).
        apply (embedPkgW_inj (m, u)) in E1.
        apply (embedPkgW_inj (n, v)) in E2; subst q1 p1.
        split; [exists fs0; exact Hp |].
        split; [exists fs1; split; [apply embedFS_subset; exact Hs | exact Ht]
               | exact Hpi].
      - intros ([fs_p Hp] & [fs' [Hs Ht]] & Hpi).
        split; [exists (embedFS fs_p); apply mem_embedS;
                exists (n, v), fs_p; auto |].
        split.
        + exists (embedFS fs'); split; [apply embedFS_subset; exact Hs |].
          apply mem_embedS; exists (m, u), fs'; auto.
        + apply mem_embedPi; exists (m, u), (n, v); auto.
    Qed.

    (* The codec on the embedding of any instance is the reduction's: encode
       always, decode on sets of the reduction's real packages. *)
    Theorem encodeW_embedW : forall J x,
        encodeW (embedW J) (embedRes x) =
        CF.Reduction.coreResolution J (fst x) (snd x).
    Proof.
      intros J x; apply C.PackageSet.ext; intro q.
      rewrite mem_encodeW, mem_coreResolution.
      split.
      - intros [p fs q' H E | n v w fs f H Hg Hf | n v m vs fs u H Hx Ha
               | n v m vs fs u f H Hx Ha Hf | n v f m vs fs u H Hx Ha
               | n v f m vs fs u f' H Hx Ha Hf].
        + apply mem_embedS in H; destruct H as ([n v] & fs0 & -> & -> & H).
          cbn in E; injection E as <-.
          exact (CoreOrig _ _ _ n v fs0 H).
        + apply mem_embedS in H; destruct H as ([n0 v0] & fs0 & E & -> & H).
          cbn in E; injection E as -> ->.
          rewrite granAt_embedW in Hg; injection Hg as <-.
          apply mem_embedFS in Hf.
          exact (CoreFeaturePackage _ _ _ n0 v0 fs0 f H Hf).
        + apply mem_embedDepsF in H.
          destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
          injection E1 as -> ->; injection E2 as ->.
          apply mem_embedVSW_orig in Hx.
          rewrite activeb_embed in Ha.
          exact (CoreFIntermediate _ _ _ n0 v0 m0 vs0 fs0 u Hd Hx Ha).
        + apply mem_embedDepsF in H.
          destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
          injection E1 as -> ->; injection E2 as ->.
          apply mem_embedVSW_orig in Hx.
          rewrite activeb_embed in Ha; apply mem_embedFS in Hf.
          exact (CoreFIntermediateF _ _ _ n0 v0 m0 vs0 fs0 f u Hd Hf Hx Ha).
        + apply mem_embedDepsA in H.
          destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
          injection E1 as -> ->; injection E2 as ->.
          apply mem_embedVSW_orig in Hx.
          rewrite activeb_embed in Ha.
          exact (CoreAIntermediate _ _ _ n0 v0 f m0 vs0 fs0 u Hd Hx Ha).
        + apply mem_embedDepsA in H.
          destruct H as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
          injection E1 as -> ->; injection E2 as ->.
          apply mem_embedVSW_orig in Hx.
          rewrite activeb_embed in Ha; apply mem_embedFS in Hf.
          exact (CoreAIntermediateA _ _ _ n0 v0 f m0 vs0 fs0 f' u Hd Hf Hx Ha).
      - intros [n v fs H | n v fs f H Hf | n v m vs fs u H Hu Ha
               | n v f m vs fs u H Hu Ha | n v m vs fs f u H Hf Hu Ha
               | n v f m vs fs f' u H Hf Hu Ha].
        + apply (EncPkg _ _ _ (embedPkgW (n, v)) (embedFS fs));
            [apply mem_embedS; exists (n, v), fs; auto | reflexivity].
        + apply (EncFeat _ _ _ n v (CF.inst_gran J v) (embedFS fs) f);
            [apply mem_embedS; exists (n, v), fs; auto | reflexivity
            | apply mem_embedFS; exact Hf].
        + apply (EncFInt _ _ _ n v m (embedVSW vs) (embedFS fs) u).
          * apply mem_embedDepsF; exists n, v, m, vs, fs; auto.
          * apply mem_embedVSW_orig; exact Hu.
          * rewrite activeb_embed; exact Ha.
        + apply (EncAInt _ _ _ n v f m (embedVSW vs) (embedFS fs) u).
          * apply mem_embedDepsA; exists n, v, m, vs, fs; auto.
          * apply mem_embedVSW_orig; exact Hu.
          * rewrite activeb_embed; exact Ha.
        + apply (EncFIntF _ _ _ n v m (embedVSW vs) (embedFS fs) u f).
          * apply mem_embedDepsF; exists n, v, m, vs, fs; auto.
          * apply mem_embedVSW_orig; exact Hu.
          * rewrite activeb_embed; exact Ha.
          * apply mem_embedFS; exact Hf.
        + apply (EncAIntA _ _ _ n v f m (embedVSW vs) (embedFS fs) u f').
          * apply mem_embedDepsA; exists n, v, m, vs, fs; auto.
          * apply mem_embedVSW_orig; exact Hu.
          * rewrite activeb_embed; exact Ha.
          * apply mem_embedFS; exact Hf.
    Qed.

    Lemma featsW_embedW : forall J n v S',
        C.PackageSet.Subset S' (reduceReal J) ->
        featsW (embedW J) n (CF.inst_gran J v) v S' =
        embedFS (featsOf (CF.inst_gran J) n v S').
    Proof.
      intros J n v S' Hsub; apply Wide.Feature.FSet.ext; intro f.
      rewrite mem_featsW, mem_embedFS, featsOf_spec; split; [tauto |].
      intro H; split; [exact H |].
      exact (recognised_real J _ (Hsub _ H)).
    Qed.

    Theorem decodeW_embedW : forall J S',
        C.PackageSet.Subset S' (reduceReal J) ->
        decodeW (embedW J) S' = embedRes (CF.AsReduction.decode J S').
    Proof.
      intros J S' Hsub; unfold decodeW, embedRes, CF.AsReduction.decode.
      cbn [fst snd]; f_equal.
      - apply Wide.Feature.FeaturedSet.ext; intros [p fs].
        rewrite mem_decSet, SOr.mem_map; split.
        + intros (q & Hq & Hk & -> & ->).
          pose proof (recognised_real J q (Hsub _ Hq)) as Hr.
          pose proof (Hsub _ Hq) as Hm; apply mem_reduceReal in Hm.
          destruct Hm as [n v _ | n f v _ | n v m vs fs u _ _
            | n v m vs fs u f _ _ _ | n v f m vs fs u _ _
            | n v f m vs fs u f' _ _ _];
            try (unfold kept in Hk; rewrite Hr in Hk; cbn in Hk;
                 discriminate Hk).
          exists ((n, v), featsOf (CF.inst_gran J) n v S'); split;
            [apply mem_concurrentFeatureResolution; auto |].
          cbn [recognised] in Hr; cbn [fromCore featsDec]; rewrite Hr.
          rewrite featsW_embedW by exact Hsub; reflexivity.
        + intros [[[n v] fs0] [Hy E]].
          apply mem_concurrentFeatureResolution in Hy.
          destruct Hy as [Hq ->]; cbn beta iota in E; injection E as -> ->.
          exists (ReducedN.GranularOrig n (CF.inst_gran J v), v).
          pose proof (recognised_real J _ (Hsub _ Hq)) as Hr.
          cbn [recognised] in Hr.
          split; [exact Hq |]; split; [reflexivity |].
          cbn [fromCore featsDec]; rewrite Hr, featsW_embedW by exact Hsub.
          split; reflexivity.
      - apply Wide.ParentRel.ext; intros [[a x] p].
        rewrite mem_decPi, SOpi.mem_map; split.
        + intros [(n & v & w & m & vs & fs & Hd & Eg & Hs & He)
                 | [(p' & a' & vs & fs & Hd & Ho & _ & _)
                 | [(n & v & w & f & m & vs & fs & Hd & Eg & Hs & He)
                 | (p' & f & a' & vs & fs & Hd & Ho & _ & _)]]].
          * apply mem_embedDepsF in Hd.
            destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
            injection E1 as -> ->; injection E2 as ->.
            rewrite granAt_embedW in Eg; injection Eg as <-.
            apply mem_chosenInt in He; destruct He as (u & E & Hx & Hi).
            apply mem_embedVSW_orig in Hx.
            injection E as -> -> ->.
            exists ((m0, u), (n0, v0)); split; [| reflexivity].
            apply mem_parents; split; [exact Hi |].
            left; exists vs0, fs0; auto.
          * apply mem_embedDepsF in Hd.
            destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & -> & -> & _ & _ & _).
            discriminate Ho.
          * apply mem_embedDepsA in Hd.
            destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & E1 & E2 & -> & -> & Hd).
            injection E1 as -> ->; injection E2 as ->.
            rewrite granAt_embedW in Eg; injection Eg as <-.
            apply mem_chosenInt in He; destruct He as (u & E & Hx & Hi).
            apply mem_embedVSW_orig in Hx.
            injection E as -> -> ->.
            exists ((m0, u), (n0, v0)); split; [| reflexivity].
            apply mem_parents; split; [exact Hi |].
            right; exists f, vs0, fs0; auto.
          * apply mem_embedDepsA in Hd.
            destruct Hd as (n0 & v0 & m0 & vs0 & fs0 & -> & -> & _ & _ & _).
            discriminate Ho.
        + intros [[[m u] [n v]] [Hy E]]; cbn in E; injection E as -> -> ->.
          apply mem_parents in Hy.
          destruct Hy as [Hi [(vs & fs & Hd & Hu & Hs)
                             | (f & vs & fs & Ha & Hu & Hs)]].
          * left; exists n, v, (CF.inst_gran J v), m,
              (embedVSW vs), (embedFS fs).
            split; [apply mem_embedDepsF; exists n, v, m, vs, fs; auto |].
            split; [reflexivity |].
            split; [exact Hs |].
            apply mem_chosenInt; exists u.
            split; [reflexivity |].
            split; [apply mem_embedVSW_orig; exact Hu | exact Hi].
          * right; right; left; exists n, v, (CF.inst_gran J v), f, m,
              (embedVSW vs), (embedFS fs).
            split; [apply mem_embedDepsA; exists n, v, m, vs, fs; auto |].
            split; [reflexivity |].
            split; [exact Hs |].
            apply mem_chosenInt; exists u.
            split; [reflexivity |].
            split; [apply mem_embedVSW_orig; exact Hu | exact Hi].
    Qed.

    Lemma decode_normalForm : forall I S',
        CF.AsReduction.decode (Lifting.normalForm I) S' =
        CF.AsReduction.decode I S'.
    Proof.
      intros I S'; unfold CF.AsReduction.decode; f_equal; try reflexivity.
      apply CF.ParentRel.ext; intros [[m u] [n v]]; rewrite !mem_parents.
      unfold Lifting.normalForm.
      cbn [CF.inst_depsF CF.inst_depsA CF.inst_gran].
      split; intros [Hi [(vs & fs & Hd & Hu & Hs)
                        | (f & vs & fs & Ha & Hu & Hs)]];
        (split; [exact Hi |]).
      - apply Lifting.mem_mergeDepsF in Hd; destruct Hd as [[fs0 Hd] _].
        left; exists vs, fs0; auto.
      - apply Lifting.mem_mergeDepsA in Ha; destruct Ha as [[fs0 Ha] _].
        right; exists f, vs, fs0; auto.
      - left; exists vs, (Lifting.mergedFsF (CF.inst_depsF I) (n, v) m vs).
        split; [exact (Lifting.mergeDepsF_of _ _ _ _ _ Hd) | auto].
      - right; exists f, vs,
          (Lifting.mergedFsA (CF.inst_depsA I) ((n, v), f) m vs).
        split; [exact (Lifting.mergeDepsA_of _ _ _ _ _ Ha) | auto].
    Qed.

    (* On a reduction output: decode at the embedded normal form is the
       reduction's decode at I, embedded. *)
    Theorem codec_decode : forall I S',
        C.PackageSet.Subset S' (C.inst_real (CF.AsReduction.reduce I)) ->
        decodeW (embedW (Lifting.normalForm I)) S' =
        embedRes (CF.AsReduction.decode I S').
    Proof.
      intros I S' Hsub; rewrite decodeW_embedW.
      - rewrite decode_normalForm; reflexivity.
      - intros q Hq.
        rewrite (proj1 (Lifting.concurrent_feature_reduce_lift_reduce I)).
        exact (Hsub q Hq).
    Qed.

    (* Encode at the embedded normal form is the reduction's encode at the
       normal form.  It is not always the reduction's encode at I: see
       EncodeAtI below. *)
    Theorem codec_encode : forall I x,
        encodeW (embedW (Lifting.normalForm I)) (embedRes x) =
        CF.AsReduction.encode (Lifting.normalForm I) x.
    Proof. intros I x; exact (encodeW_embedW (Lifting.normalForm I) x). Qed.
  End Codec.

  Module K := Signatures.Carrying C.AsCalculus CF.AsReduction Codec.

  Module Lift <: K.IsLift.
    Import CF.Reduction Codec.

    Definition RoundTripHyp (I : CF.AsReduction.Inst) :=
      forall f,
        ~ CF.Feature.SupportRel.In (CF.inst_root I, f) (CF.inst_support I).
    Definition ResolutionsHyp (_ : CF.AsReduction.Inst)
        (_ : CF.AsReduction.Resolution) := True.
    Definition normalForm := Lifting.normalForm.
    Definition lift_resolutions I x (_ : ResolutionsHyp I x) :=
      Lifting.concurrent_feature_lift_resolutions I (fst x) (snd x).
    Definition lift_idempotent :=
      Lifting.concurrent_feature_lift_idempotent.

    Module CPF := UOTCompareFacts C.Package.
    Module NmEqb := UOTEqb CF.Reduction.ReducedN_OT.

    Module SOcw := SetOps C.Package Wide.Package C.PackageSet Wide.PackageSet.
    Module SOcs := SetOps C.Package Wide.Feature.PackageF C.PackageSet
      Wide.Feature.SupportRel.
    Module SOvx := SetOps V VW C.VSet Wide.VSet.
    Module SOeF := SetOps C.DependencyElt
        Wide.Feature.ParameterisedDependencyElt
      C.DependencyRel Wide.Feature.ParameterisedDependencyRel.
    Module SOeA := SetOps C.DependencyElt Wide.Feature.AdditionalDependencyElt
      C.DependencyRel Wide.Feature.AdditionalDependencyRel.

    Definition isInter (h : ReducedN.t) : bool :=
      match h with
      | ReducedN.GranularOrig _ _ | ReducedN.GranularFeaturePackage _ _ _ =>
        false
      | _ => true
      end.

    Definition granOf (n : N.t) (h : ReducedN.t) : option G.t :=
      match h with
      | ReducedN.GranularOrig n' w => if NEqb.eqb n n' then Some w else None
      | ReducedN.GranularFeaturePackage n' _ w =>
          if NEqb.eqb n n' then Some w else None
      | _ => None
      end.

    Definition sameGran (o1 o2 : option G.t) : bool :=
      match o1, o2 with Some w1, Some w2 => GEqb.eqb w1 w2 | _, _ => true end.

    Definition famOf (h : ReducedN.t) : option (N.t * V.t * N.t) :=
      match h with
      | ReducedN.Intermediate n v m => Some (n, v, m)
      | ReducedN.IntermediateF n v m _ => Some (n, v, m)
      | ReducedN.IntermediateA n v _ m _ => Some (n, v, m)
      | _ => None
      end.

    Definition famIs (h : ReducedN.t) (n : N.t) (v : V.t) (m : N.t) : bool :=
      match famOf h with
      | Some (n', v', m') => NEqb.eqb n n' && VEqb.eqb v v' && NEqb.eqb m m'
      | None => false
      end.

    (* Equalities by compare: the eq_dec of a pair over ReducedN casts through
       an opaque proof, so it does not compute. *)
    Definition pkEqb (p q : C.Package.t) : bool :=
      match C.Package.compare p q with Eq => true | _ => false end.

    Lemma pkEqb_true_iff : forall p q, pkEqb p q = true <-> p = q.
    Proof.
      intros p q; unfold pkEqb; split.
      - intro H; destruct (C.Package.compare p q) eqn:E; try discriminate H.
        apply CPF.compare_eq_iff; exact E.
      - intro E; subst q.
        assert (H : C.Package.compare p p = Eq)
          by (apply CPF.compare_eq_iff; reflexivity).
        rewrite H; reflexivity.
    Qed.

    Lemma pkEqb_refl : forall p, pkEqb p p = true.
    Proof. intro p; apply pkEqb_true_iff; reflexivity. Qed.

    Definition depEqb (h : ReducedN.t) (ws : C.VSet.t) (e : C.Dependee.t) :
      bool :=
      NmEqb.eqb h (fst e) && C.VSet.equal ws (snd e).

    Section Recognise.
      Variable g : V.t -> G.t.
      Variable I' : C.Inst.

      Definition realb (q : C.Package.t) : bool :=
        C.PackageSet.mem q (C.inst_real I').

      Definition edgesFrom (q : C.Package.t)
        (P : ReducedN.t -> C.VSet.t -> bool)
          : bool :=
        C.DependencyRel.for_all (fun '(q', (h, ws)) =>
            negb (pkEqb q' q) || P h ws) (C.inst_deps I').

      Definition go (n : N.t) (v : V.t) : C.Package.t :=
        (ReducedN.GranularOrig n (g v), v).
      Definition gfp (n : N.t) (f : F.t) (v : V.t) : C.Package.t :=
        (ReducedN.GranularFeaturePackage n f (g v), v).

      (* A name is recognised when its packages are originals at g, with
         edges only into names that are not granular, and no package has
         edges into two of its granules. *)
      Definition nameGood (n : N.t) : bool :=
        C.PackageSet.for_all (fun q =>
            match q with
            | (ReducedN.GranularOrig n' w, v) =>
                negb (NEqb.eqb n n') ||
                (GEqb.eqb w (g v) && edgesFrom q (fun h _ => isInter h))
            | _ => true
            end) (C.inst_real I') &&
        C.DependencyRel.for_all (fun '(q, (h1, _)) =>
            negb (realb q) ||
            edgesFrom q (fun h2 _ => sameGran (granOf n h1) (granOf n h2)))
          (C.inst_deps I').

      Definition gfpEdge (n : N.t) (w : G.t) (v : V.t) (h : ReducedN.t)
          (ws : C.VSet.t) : bool :=
        match h with
        | ReducedN.GranularOrig n' w' =>
            NEqb.eqb n n' && GEqb.eqb w w' && C.VSet.mem v ws
        | ReducedN.GranularFeaturePackage _ _ _ => false
        | _ => true
        end.

      Definition isGFP (n : N.t) (f : F.t) (w : G.t) (h : ReducedN.t) : bool :=
        match h with
        | ReducedN.GranularFeaturePackage n' f' w' =>
            NEqb.eqb n n' && FEqb.eqb f f' && GEqb.eqb w w'
        | _ => false
        end.

      (* A feature package is recognised when its name is, it is at g, it
         has its support edge, and its other edges go to intermediates; not
         when the core root's own package of that name is real, which a
         resolution could take, and decode would give the root a feature. *)
      (* A feature name of which the core root's own package is real. *)
      Definition rootOwn (n : N.t) (f : F.t) (w : G.t) : bool :=
        match C.inst_root I' with
        | (ReducedN.GranularOrig n' w', v) =>
            NEqb.eqb n n' && GEqb.eqb w w' &&
            realb (ReducedN.GranularFeaturePackage n f w, v)
        | _ => false
        end.

      Definition gfpGood (n : N.t) (f : F.t) (w : G.t) : bool :=
        nameGood n && negb (isGFP n f w (fst (C.inst_root I'))) &&
        negb (rootOwn n f w) &&
        C.PackageSet.for_all (fun q =>
            negb (isGFP n f w (fst q)) ||
            (GEqb.eqb w (g (snd q)) &&
             C.DependencyRel.mem
               (q, (ReducedN.GranularOrig n w, singVS (snd q)))
               (C.inst_deps I') &&
             edgesFrom q (gfpEdge n w (snd q)))) (C.inst_real I').

      (* An edge that gives a dependency of the family (n, v, m): from the
         original or one of its feature packages, to the intermediate or a
         feature intermediate. *)
      Definition keyF (n : N.t) (v : V.t) (m : N.t) (e : C.DependencyElt.t) :
          bool :=
        let '(q, (h, _)) := e in
        pkEqb q (go n v) &&
        match h with
        | ReducedN.Intermediate _ _ _ | ReducedN.IntermediateF _ _ _ _ =>
          famIs h n v m
        | _ => false
        end.

      Definition keyA (n : N.t) (v : V.t) (m : N.t) (e : C.DependencyElt.t) :
          bool :=
        let '(q, (h, _)) := e in
        match h with
        | ReducedN.Intermediate _ _ _ =>
            match fst q with
            | ReducedN.GranularFeaturePackage _ f _ =>
                pkEqb q (gfp n f v) && famIs h n v m
            | _ => false
            end
        | ReducedN.IntermediateA _ _ f _ _ =>
            pkEqb q (gfp n f v) && famIs h n v m
        | _ => false
        end.

      Definition allowedIn (n : N.t) (v : V.t) (m : N.t) (q : C.Package.t)
          (h : ReducedN.t) : bool :=
        match h with
        | ReducedN.Intermediate _ _ _ =>
            pkEqb q (go n v) ||
            match q with
            | (ReducedN.GranularFeaturePackage _ f _, _) =>
                pkEqb q (gfp n f v) && gfpGood n f (g v)
            | (ReducedN.IntermediateF _ _ _ _, _)
            | (ReducedN.IntermediateA _ _ _ _ _, _) => famIs (fst q) n v m
            | _ => false
            end
        | ReducedN.IntermediateF _ _ _ _ => pkEqb q (go n v)
        | ReducedN.IntermediateA _ _ f _ _ =>
            pkEqb q (gfp n f v) && gfpGood n f (g v)
        | _ => false
        end.

      Definition hasE4 (n : N.t) (v : V.t) (m : N.t) (f : F.t) : bool :=
        C.DependencyRel.exists_ (fun '(q, (h, _)) =>
            pkEqb q (go n v) && NmEqb.eqb h (ReducedN.IntermediateF n v m f))
          (C.inst_deps I').

      Definition hasE9 (n : N.t) (v : V.t) (f : F.t) (m : N.t) (f' : F.t) :
          bool :=
        C.DependencyRel.exists_ (fun '(q, (h, _)) =>
            pkEqb q (gfp n f v) &&
            NmEqb.eqb h (ReducedN.IntermediateA n v f m f'))
          (C.inst_deps I').

      (* The family's packages have exactly the reduction's edges. *)
      Definition pkgOK (n : N.t) (v : V.t) (m : N.t) (q : C.Package.t) : bool :=
        let u := snd q in
        let e3 := (ReducedN.GranularOrig m (g u), singVS u) in
        match fst q with
        | ReducedN.Intermediate _ _ _ =>
            C.DependencyRel.mem (q, e3) (C.inst_deps I') &&
            edgesFrom q (fun h ws => depEqb h ws e3)
        | ReducedN.IntermediateF _ _ _ f =>
            let e5 := (ReducedN.GranularFeaturePackage m f (g u), singVS u) in
            let e6 := (ReducedN.Intermediate n v m, singVS u) in
            C.DependencyRel.mem (q, e5) (C.inst_deps I') &&
            C.DependencyRel.mem (q, e6) (C.inst_deps I') &&
            edgesFrom q (fun h ws => depEqb h ws e5 || depEqb h ws e6)
            && gfpGood m f (g u) && hasE4 n v m f
        | ReducedN.IntermediateA _ _ f _ f' =>
            let e10 := (ReducedN.GranularFeaturePackage m f' (g u), singVS u) in
            let e11 := (ReducedN.Intermediate n v m, singVS u) in
            C.DependencyRel.mem (q, e10) (C.inst_deps I') &&
            C.DependencyRel.mem (q, e11) (C.inst_deps I') &&
            edgesFrom q (fun h ws => depEqb h ws e10 || depEqb h ws e11)
            && gfpGood m f' (g u) && hasE9 n v f m f'
        | _ => true
        end.

      (* A family is recognised when both names are, it has a dependency,
         every edge into it comes from its depender, every version of a
         dependency has its intermediates, and every package of it has
         exactly the reduction's edges. *)
      Definition famGood (n : N.t) (v : V.t) (m : N.t) : bool :=
        nameGood n && nameGood m &&
        C.DependencyRel.exists_ (fun e => keyF n v m e || keyA n v m e)
          (C.inst_deps I') &&
        C.DependencyRel.for_all (fun '(q, (h, _)) =>
            negb (realb q) || negb (famIs h n v m) || allowedIn n v m q h)
          (C.inst_deps I') &&
        C.DependencyRel.for_all (fun e =>
            negb (keyF n v m e || keyA n v m e) ||
            let '(_, (h, ws)) := e in
            C.VSet.for_all (fun u =>
              realb (ReducedN.Intermediate n v m, u) && realb (h, u)) ws)
          (C.inst_deps I') &&
        C.PackageSet.for_all (fun q =>
            negb (famIs (fst q) n v m) || pkgOK n v m q) (C.inst_real I') &&
        negb (famIs (fst (C.inst_root I')) n v m).

      Definition famGoodOf (h : ReducedN.t) : bool :=
        match famOf h with Some (n, v, m) => famGood n v m | None => false end.

      Definition isGoodGFP (q : C.Package.t) : bool :=
        match q with
        | (ReducedN.GranularFeaturePackage n f w, _) => gfpGood n f w
        | _ => false
        end.

      (* What the lift keeps as a package: every granular original, and every
         other package it does not recognise. *)
      Definition keptL (q : C.Package.t) : bool :=
        match fst q with
        | ReducedN.GranularOrig _ _ => true
        | ReducedN.GranularFeaturePackage _ _ _ => negb (isGoodGFP q)
        | h => negb (famGoodOf h)
        end.

      Definition fromL (q : C.Package.t) : Wide.Package.t :=
        match q with
        | (ReducedN.GranularOrig n w, v) =>
            if nameGood n && GEqb.eqb w (g v) then (NW.Orig n, VW.Orig v)
            else (NW.Carried (fst q), VW.Carried v)
        | (h, u) => (NW.Carried h, VW.Carried u)
        end.

      Definition liftReal : Wide.PackageSet.t :=
        SOcw.filterMap (fun q => if keptL q then Some (fromL q) else None)
          (C.inst_real I').

      Definition liftSupport : Wide.Feature.SupportRel.t :=
        SOcs.filterMap (fun q =>
            match q with
            | (ReducedN.GranularFeaturePackage n f w, v) =>
                if gfpGood n f w then Some ((NW.Orig n, VW.Orig v), f) else None
            | _ => None
            end) (C.inst_real I').

      Definition VSW (ws : C.VSet.t) : Wide.VSet.t := SOvx.map VW.Orig ws.

      Definition mkRF (q : C.Package.t) (n : N.t) (v : V.t) (m : N.t)
          (ws : C.VSet.t) : option Wide.Feature.ParameterisedDependencyElt.t :=
        if pkEqb q (go n v) && famGood n v m
        then Some ((NW.Orig n, VW.Orig v),
                   (NW.Orig m, (VSW ws,
                     embedFS (Lifting.gatherF (C.inst_deps I') q n v m ws))))
        else None.

      Definition recF (e : C.DependencyElt.t) :
          option Wide.Feature.ParameterisedDependencyElt.t :=
        match e with
        | (q, (ReducedN.Intermediate n v m, ws)) => mkRF q n v m ws
        | (q, (ReducedN.IntermediateF n v m _, ws)) => mkRF q n v m ws
        | _ => None
        end.

      Definition mkRA (q : C.Package.t) (n : N.t) (v : V.t) (f : F.t)
          (m : N.t) (ws : C.VSet.t) :
          option Wide.Feature.AdditionalDependencyElt.t :=
        if pkEqb q (gfp n f v) && famGood n v m
        then Some (((NW.Orig n, VW.Orig v), f),
                   (NW.Orig m, (VSW ws,
                     embedFS (Lifting.gatherA (C.inst_deps I') q n v f m ws))))
        else None.

      Definition recA (e : C.DependencyElt.t) :
          option Wide.Feature.AdditionalDependencyElt.t :=
        match e with
        | (q, (ReducedN.Intermediate n v m, ws)) =>
            match fst q with
            | ReducedN.GranularFeaturePackage _ f _ => mkRA q n v f m ws
            | _ => None
            end
        | (q, (ReducedN.IntermediateA n v f m _, ws)) => mkRA q n v f m ws
        | _ => None
        end.

      (* Edges the recognised structure stands for: into or out of a
         recognised family, and a recognised feature package's edge to its
         own original. *)
      Definition absorbed (e : C.DependencyElt.t) : bool :=
        let '(q, (h, _)) := e in
        famGoodOf h || famGoodOf (fst q) ||
        match q, h with
        | (ReducedN.GranularFeaturePackage n f w, _),
          ReducedN.GranularOrig n' w' =>
            gfpGood n f w && NEqb.eqb n n' && GEqb.eqb w w'
        | _, _ => false
        end.

      (* The versions of a granule: those at g, as only they are real. *)
      Definition VW1 (w : G.t) (ws : C.VSet.t) : Wide.VSet.t :=
        SOvx.filterMap (fun u =>
            if GEqb.eqb (g u) w then Some (VW.Orig u) else None) ws.
      Definition carriedV (ws : C.VSet.t) : Wide.VSet.t :=
        SOvx.map VW.Carried ws.

      (* A carried edge's target: a recognised original, a recognised feature
         of one, or a carried name. *)
      Definition tgt (h : ReducedN.t) (ws : C.VSet.t) :
          NW.t * (Wide.VSet.t * Wide.Feature.FSet.t) :=
        match h with
        | ReducedN.GranularOrig m w =>
            if nameGood m then (NW.Orig m, (VW1 w ws, Wide.Feature.FSet.empty))
            else (NW.Carried h, (carriedV ws, Wide.Feature.FSet.empty))
        | ReducedN.GranularFeaturePackage m f w =>
            if gfpGood m f w
            then (NW.Orig m, (VW1 w ws, Wide.Feature.FSet.singleton f))
            else (NW.Carried h, (carriedV ws, Wide.Feature.FSet.empty))
        | _ => (NW.Carried h, (carriedV ws, Wide.Feature.FSet.empty))
        end.

      Definition carF (e : C.DependencyElt.t) :
          option Wide.Feature.ParameterisedDependencyElt.t :=
        let '(q, (h, ws)) := e in
        if realb q && negb (absorbed e) && negb (isGoodGFP q)
        then Some (fromL q, tgt h ws) else None.

      Definition carA (e : C.DependencyElt.t) :
          option Wide.Feature.AdditionalDependencyElt.t :=
        let '(q, (h, ws)) := e in
        match q with
        | (ReducedN.GranularFeaturePackage n f w, v) =>
            if realb q && negb (absorbed e) && gfpGood n f w
            then Some (((NW.Orig n, VW.Orig v), f), tgt h ws) else None
        | _ => None
        end.

      Definition liftDepsF : Wide.Feature.ParameterisedDependencyRel.t :=
        Wide.Feature.ParameterisedDependencyRel.union
          (SOeF.filterMap recF (C.inst_deps I'))
          (SOeF.filterMap carF (C.inst_deps I')).

      Definition liftDepsA : Wide.Feature.AdditionalDependencyRel.t :=
        Wide.Feature.AdditionalDependencyRel.union
          (SOeA.filterMap recA (C.inst_deps I'))
          (SOeA.filterMap carA (C.inst_deps I')).
    End Recognise.

    Definition lift (g : CarryInput) (I' : C.Inst) : Wide.Inst :=
      Wide.MkInst (liftReal g I') (liftSupport g I')
        (liftDepsF g I') (liftDepsA g I') (granW g)
        (fromL g I' (C.inst_root I')).

    Lemma famIs_spec : forall h n v m,
        famIs h n v m = true <-> famOf h = Some (n, v, m).
    Proof.
      intros [nO | n' w | n' f w | n' v' m' | n' v' m' f | n' v' f m' f'] n v m;
        cbn [famIs famOf]; try (split; intro H; discriminate H);
        rewrite !andb_true_iff, !NEqb.eqb_true_iff, VEqb.eqb_true_iff;
        (split; [intros [[-> ->] ->]; reflexivity
                | intro H; injection H as -> -> ->; auto]).
    Qed.

    Lemma isGFP_spec : forall n f w h,
        isGFP n f w h = true <-> h = ReducedN.GranularFeaturePackage n f w.
    Proof.
      intros n f w [nO | n' w' | n' f' w' | a b c | a b c d | a b c d e];
        cbn [isGFP]; try (split; intro H; discriminate H).
      rewrite !andb_true_iff, NEqb.eqb_true_iff, FEqb.eqb_true_iff,
        GEqb.eqb_true_iff.
      split; [intros [[-> ->] ->]; reflexivity
             | intro H; injection H as -> -> ->; auto].
    Qed.

    Lemma depEqb_spec : forall h ws e, depEqb h ws e = true <-> (h, ws) = e.
    Proof.
      intros h ws [h' ws']; unfold depEqb; cbn [fst snd].
      rewrite andb_true_iff, NmEqb.eqb_true_iff, C.VSet.equal_spec.
      split.
      - intros [-> E]; apply C.VSet.eq_leibniz in E; subst; reflexivity.
      - intro E; injection E as -> ->; split; reflexivity.
    Qed.

    Section Specs.
      Variable g : V.t -> G.t.
      Variable I' : C.Inst.

      Lemma realb_spec : forall q,
          realb I' q = true <-> C.PackageSet.In q (C.inst_real I').
      Proof. intro q; apply C.PackageSet.mem_spec. Qed.

      Lemma edgesFrom_spec : forall q P, edgesFrom I' q P = true <->
          forall h ws, C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
            P h ws = true.
      Proof.
        intros q P; unfold edgesFrom; rewrite C.DependencyRel.for_all_spec'.
        split.
        - intros H h ws Hd; specialize (H _ Hd); cbn beta iota in H.
          rewrite pkEqb_refl in H; exact H.
        - intros H [q' [h ws]] Hd; cbn beta iota.
          destruct (pkEqb q' q) eqn:E; [| reflexivity].
          apply pkEqb_true_iff in E; subst q'; exact (H _ _ Hd).
      Qed.

      Definition NameGood (n : N.t) : Prop :=
        (forall w v, C.PackageSet.In (ReducedN.GranularOrig n w, v)
                       (C.inst_real I') ->
           w = g v /\
           forall h ws,
             C.DependencyRel.In ((ReducedN.GranularOrig n w, v), (h, ws))
                          (C.inst_deps I') -> isInter h = true) /\
        (forall q h1 ws1 h2 ws2, C.PackageSet.In q (C.inst_real I') ->
           C.DependencyRel.In (q, (h1, ws1)) (C.inst_deps I') ->
           C.DependencyRel.In (q, (h2, ws2)) (C.inst_deps I') ->
           sameGran (granOf n h1) (granOf n h2) = true).

      Lemma nameGood_spec : forall n, nameGood g I' n = true <-> NameGood n.
      Proof.
        intro n; unfold nameGood, NameGood.
        rewrite andb_true_iff, C.PackageSet.for_all_spec',
          C.DependencyRel.for_all_spec'.
        split; intros [H1 H2]; split.
        - intros w v Hq; specialize (H1 _ Hq); cbn beta iota in H1.
          rewrite NEqb.eqb_refl in H1; cbn [negb orb] in H1.
          apply andb_true_iff in H1; destruct H1 as [Hw He].
          apply GEqb.eqb_true_iff in Hw; split; [exact Hw |].
          exact (proj1 (edgesFrom_spec _ _) He).
        - intros q h1 ws1 h2 ws2 Hq Hd1 Hd2; specialize (H2 _ Hd1).
          cbn beta iota in H2; rewrite (proj2 (realb_spec q) Hq) in H2.
          cbn [negb orb] in H2.
          exact (proj1 (edgesFrom_spec _ _) H2 h2 ws2 Hd2).
        - intros [[nO | n' w | n' f w | a b c | a b c d | a b c d e] v] Hq;
            cbn beta iota; try reflexivity.
          destruct (NEqb.eqb n n') eqn:E; [| reflexivity].
          apply NEqb.eqb_true_iff in E; subst n'.
          destruct (H1 _ _ Hq) as [Hw He]; subst w.
          rewrite GEqb.eqb_refl; cbn [negb orb andb].
          apply edgesFrom_spec; exact He.
        - intros [q [h1 ws1]] Hd; cbn beta iota.
          destruct (realb I' q) eqn:Hr; [| reflexivity].
          apply realb_spec in Hr; cbn [negb orb]; apply edgesFrom_spec.
          intros h2 ws2 Hd2; exact (H2 _ _ _ _ _ Hr Hd Hd2).
      Qed.

      Definition GfpGood (n : N.t) (f : F.t) (w : G.t) : Prop :=
        NameGood n /\
        ((forall v, C.inst_root I' <>
          (ReducedN.GranularFeaturePackage n f w, v))
         /\ (forall v, C.inst_root I' = (ReducedN.GranularOrig n w, v) ->
                ~ C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
                    (C.inst_real I'))) /\
        (forall v, C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
                     (C.inst_real I') ->
           w = g v /\
           C.DependencyRel.In ((ReducedN.GranularFeaturePackage n f w, v),
             (ReducedN.GranularOrig n w, singVS v)) (C.inst_deps I') /\
           forall h ws, C.DependencyRel.In
             ((ReducedN.GranularFeaturePackage n f w, v), (h, ws))
               (C.inst_deps I')
             -> gfpEdge n w v h ws = true).

      Lemma rootOwn_spec : forall n f w, rootOwn I' n f w = false <->
          forall v, C.inst_root I' = (ReducedN.GranularOrig n w, v) ->
            ~ C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
                (C.inst_real I').
      Proof.
        intros n f w; unfold rootOwn.
        destruct (C.inst_root I') as [[nO | n' w' | a b c | a b c | a b c d
                                       | a b c d e] v];
          try (split; [intros _ v' E; discriminate E | reflexivity]).
        split.
        - intros H v' E Hq; injection E as -> -> ->.
          rewrite NEqb.eqb_refl, GEqb.eqb_refl, (proj2 (realb_spec _) Hq)
            in H; discriminate H.
        - intro H; destruct (NEqb.eqb n n') eqn:E1; [| reflexivity].
          destruct (GEqb.eqb w w') eqn:E2; [| reflexivity].
          destruct (realb I' (ReducedN.GranularFeaturePackage n f w, v)) eqn:E3;
            [| reflexivity].
          apply NEqb.eqb_true_iff in E1; apply GEqb.eqb_true_iff in E2.
          subst n' w'; apply realb_spec in E3; destruct (H v eq_refl E3).
      Qed.

      Lemma gfpGood_spec : forall n f w, gfpGood g I' n f w = true <->
          GfpGood n f w.
      Proof.
        intros n f w; unfold gfpGood, GfpGood.
        rewrite !andb_true_iff, !negb_true_iff, nameGood_spec,
          C.PackageSet.for_all_spec', rootOwn_spec.
        split.
        - intros [[[Hn Hr] Ho] H]; split; [exact Hn |]; split; [split |].
          + intros v E; rewrite E in Hr; cbn [fst] in Hr.
            rewrite (proj2 (isGFP_spec _ _ _ _) eq_refl) in Hr.
            discriminate Hr.
          + exact Ho.
          + intros v Hq; specialize (H _ Hq); cbn [fst snd] in H.
            rewrite (proj2 (isGFP_spec _ _ _ _) eq_refl) in H.
            cbn [negb orb] in H; rewrite !andb_true_iff in H.
            destruct H as [[Hw He1] He].
            apply GEqb.eqb_true_iff in Hw; split; [exact Hw |].
            split; [apply C.DependencyRel.mem_spec; exact He1 |].
            exact (proj1 (edgesFrom_spec _ _) He).
        - intros [Hn [[Hr Ho] H]]; split; [split; [split; [exact Hn |] |] |].
          + destruct (isGFP n f w (fst (C.inst_root I'))) eqn:E;
              [| reflexivity].
            apply isGFP_spec in E; exfalso.
            apply (Hr (snd (C.inst_root I'))).
            destruct (C.inst_root I') as [h v]; cbn [fst snd] in *.
            subst h; reflexivity.
          + exact Ho.
          + intros [h v] Hq; cbn [fst snd].
            destruct (isGFP n f w h) eqn:E; [| reflexivity].
            apply isGFP_spec in E; subst h.
            destruct (H _ Hq) as [Hw [He1 He]]; subst w; cbn [negb orb].
            apply andb_true_iff; split; [apply andb_true_iff; split |].
            * apply GEqb.eqb_refl.
            * apply C.DependencyRel.mem_spec; exact He1.
            * apply edgesFrom_spec; exact He.
      Qed.

      Lemma keyF_spec : forall n v m e, keyF g n v m e = true <->
          exists ws, e = (go g n v, (ReducedN.Intermediate n v m, ws)) \/
            exists f, e = (go g n v, (ReducedN.IntermediateF n v m f, ws)).
      Proof.
        intros n v m [q [h ws]]; unfold keyF; cbn beta iota.
        destruct h as [nO | a b | a b c | a b c | a b c f | a b c d e];
          try (split; [intro H; apply andb_true_iff in H; destruct H as [_ H];
                       discriminate H
                      | intros [ws' [E | [f E]]]; discriminate E]);
          rewrite andb_true_iff, pkEqb_true_iff, famIs_spec; cbn [famOf].
        - split.
          + intros [-> E]; injection E as -> -> ->; exists ws; left; auto.
          + intros [ws' [E | [f E]]]; inversion E; subst; auto.
        - split.
          + intros [-> E]; injection E as -> -> ->; exists ws; right.
            exists f; auto.
          + intros [ws' [E | [f' E]]]; inversion E; subst; auto.
      Qed.

      Lemma keyA_spec : forall n v m e, keyA g n v m e = true <->
          exists ws f, e = (gfp g n f v, (ReducedN.Intermediate n v m, ws)) \/
            exists f', e =
              (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws)).
      Proof.
        intros n v m [q [h ws]]; unfold keyA; cbn beta iota.
        destruct h as [nO | a b | a b c | a b c | a b c f0 | a b f c f'].
        - split; [intro H; discriminate H |].
          intros (ws' & f & [E | [f' E]]); discriminate E.
        - split; [intro H; discriminate H |].
          intros (ws' & f & [E | [f' E]]); discriminate E.
        - split; [intro H; discriminate H |].
          intros (ws' & f & [E | [f' E]]); discriminate E.
        - destruct q as [[nO | a0 b0 | n0 f w | a0 b0 c0 | a0 b0 c0 d0
                          | a0 b0 c0 d0 e0] u]; cbn [fst];
            try (split; [intro H; discriminate H |];
                 intros (ws' & f' & [E | [f'' E]]); unfold gfp in E;
                 discriminate E).
          rewrite andb_true_iff, pkEqb_true_iff, famIs_spec; cbn [famOf].
          split.
          + intros [E E']; injection E' as -> -> ->; exists ws, f; left.
            rewrite E; reflexivity.
          + intros (ws' & f' & [E | [f'' E]]); unfold gfp in E;
              inversion E; subst; split; reflexivity.
        - split; [intro H; discriminate H |].
          intros (ws' & f & [E | [f' E]]); discriminate E.
        - rewrite andb_true_iff, pkEqb_true_iff, famIs_spec; cbn [famOf].
          split.
          + intros [E E']; injection E' as -> -> ->; exists ws, f; right.
            exists f'; rewrite E; reflexivity.
          + intros (ws' & f0 & [E | [f'' E]]); unfold gfp in E;
              inversion E; subst; split; reflexivity.
      Qed.
      Definition FamGood (n : N.t) (v : V.t) (m : N.t) : Prop :=
        NameGood n /\ NameGood m /\
        (exists e, C.DependencyRel.In e (C.inst_deps I') /\
           (keyF g n v m e = true \/ keyA g n v m e = true)) /\
        (forall q h ws, C.PackageSet.In q (C.inst_real I') ->
           C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
           famIs h n v m = true -> allowedIn g I' n v m q h = true) /\
        (forall q h ws, C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
           keyF g n v m (q, (h, ws)) = true \/
           keyA g n v m (q, (h, ws)) = true ->
           forall u, C.VSet.In u ws ->
           C.PackageSet.In (ReducedN.Intermediate n v m, u) (C.inst_real I') /\
           C.PackageSet.In (h, u) (C.inst_real I')) /\
        (forall q, C.PackageSet.In q (C.inst_real I') ->
           famIs (fst q) n v m = true -> pkgOK g I' n v m q = true) /\
        famIs (fst (C.inst_root I')) n v m = false.

      Lemma famGood_spec : forall n v m,
          famGood g I' n v m = true <-> FamGood n v m.
      Proof.
        intros n v m; unfold famGood, FamGood.
        rewrite !andb_true_iff, !nameGood_spec, negb_true_iff,
          C.DependencyRel.exists_spec', !C.DependencyRel.for_all_spec',
          C.PackageSet.for_all_spec'.
        split.
        - intros [[[[[[Hn Hm] Hk] Hin] Hks] Hp] Hr].
          split; [exact Hn |]; split; [exact Hm |]; split.
          { destruct Hk as [e [He Hb]]; exists e; split; [exact He |].
            apply orb_true_iff; exact Hb. }
          split.
          { intros q h ws Hq Hd Hf; specialize (Hin _ Hd); cbn beta iota in Hin.
            rewrite (proj2 (realb_spec q) Hq), Hf in Hin; exact Hin. }
          split.
          { intros q h ws Hd Hk' u Hu; specialize (Hks _ Hd).
            cbn beta iota in Hks.
            rewrite (proj2 (orb_true_iff _ _) Hk') in Hks;
              cbn [negb orb] in Hks.
            pose proof (proj1 (C.VSet.for_all_spec' _ ws) Hks u Hu) as Hu'.
            clear Hks; rename Hu' into Hks; cbn beta in Hks.
            apply andb_true_iff in Hks; destruct Hks as [H1 H2].
            split; apply realb_spec; assumption. }
          split; [| exact Hr].
          intros q Hq Hf; specialize (Hp _ Hq); rewrite Hf in Hp; exact Hp.
        - intros (Hn & Hm & [e [He Hb]] & Hin & Hks & Hp & Hr).
          refine (conj (conj (conj (conj (conj (conj Hn Hm) _) _) _) _) Hr).
          + exists e; split; [exact He | apply orb_true_iff; exact Hb].
          + intros [q [h ws]] Hd; cbn beta iota.
            destruct (realb I' q) eqn:Er; [| reflexivity].
            destruct (famIs h n v m) eqn:Ef; [| reflexivity].
            apply realb_spec in Er; exact (Hin _ _ _ Er Hd Ef).
          + intros [q [h ws]] Hd; cbn beta iota.
            destruct (keyF g n v m (q, (h, ws)) || keyA g n v m (q, (h, ws)))
              eqn:Eb; [| reflexivity].
            cbn [negb orb]; apply (proj2 (C.VSet.for_all_spec' _ ws)).
            intros u Hu.
            apply orb_true_iff in Eb.
            destruct (Hks _ _ _ Hd Eb u Hu) as [H1 H2].
            apply andb_true_iff; split; apply realb_spec; assumption.
          + intros q Hq; destruct (famIs (fst q) n v m) eqn:Ef; [| reflexivity].
            exact (Hp _ Hq Ef).
      Qed.

      Lemma hasE4_spec : forall n v m f, hasE4 g I' n v m f = true <->
          exists ws, C.DependencyRel.In
            (go g n v, (ReducedN.IntermediateF n v m f, ws)) (C.inst_deps I').
      Proof.
        intros n v m f; unfold hasE4; rewrite C.DependencyRel.exists_spec'.
        split.
        - intros [[q [h ws]] [Hd Hb]]; cbn beta iota in Hb.
          apply andb_true_iff in Hb; destruct Hb as [Hq Hh].
          apply pkEqb_true_iff in Hq; apply NmEqb.eqb_true_iff in Hh; subst.
          exists ws; exact Hd.
        - intros [ws Hd];
          exists (go g n v, (ReducedN.IntermediateF n v m f, ws)).
          split; [exact Hd | cbn beta iota].
          rewrite pkEqb_refl, NmEqb.eqb_refl; reflexivity.
      Qed.

      Lemma hasE9_spec : forall n v f m f', hasE9 g I' n v f m f' = true <->
          exists ws, C.DependencyRel.In
            (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws))
              (C.inst_deps I').
      Proof.
        intros n v f m f'; unfold hasE9; rewrite C.DependencyRel.exists_spec'.
        split.
        - intros [[q [h ws]] [Hd Hb]]; cbn beta iota in Hb.
          apply andb_true_iff in Hb; destruct Hb as [Hq Hh].
          apply pkEqb_true_iff in Hq; apply NmEqb.eqb_true_iff in Hh; subst.
          exists ws; exact Hd.
        - intros [ws Hd].
          exists (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws)).
          split; [exact Hd | cbn beta iota].
          rewrite pkEqb_refl, NmEqb.eqb_refl; reflexivity.
      Qed.

      Lemma pkgOK_Int : forall n v m a b c u,
          pkgOK g I' n v m (ReducedN.Intermediate a b c, u) = true <->
          C.DependencyRel.In ((ReducedN.Intermediate a b c, u),
            (ReducedN.GranularOrig m (g u), singVS u)) (C.inst_deps I') /\
          forall h ws, C.DependencyRel.In
            ((ReducedN.Intermediate a b c, u), (h, ws))
            (C.inst_deps I') -> (h, ws) =
              (ReducedN.GranularOrig m (g u), singVS u).
      Proof.
        intros n v m a b c u; unfold pkgOK; cbn [fst snd].
        rewrite andb_true_iff, C.DependencyRel.mem_spec, edgesFrom_spec.
        split; intros [H1 H2]; split; try exact H1;
          intros h ws Hd; apply depEqb_spec; exact (H2 _ _ Hd).
      Qed.

      Lemma pkgOK_IntF : forall n v m a b c f u,
          pkgOK g I' n v m (ReducedN.IntermediateF a b c f, u) = true <->
          C.DependencyRel.In ((ReducedN.IntermediateF a b c f, u),
            (ReducedN.GranularFeaturePackage m f (g u), singVS u))
              (C.inst_deps I')
          /\
          C.DependencyRel.In ((ReducedN.IntermediateF a b c f, u),
            (ReducedN.Intermediate n v m, singVS u)) (C.inst_deps I') /\
          (forall h ws, C.DependencyRel.In ((ReducedN.IntermediateF a b c f, u),
             (h, ws)) (C.inst_deps I') ->
             (h, ws) = (ReducedN.GranularFeaturePackage m f (g u), singVS u) \/
             (h, ws) = (ReducedN.Intermediate n v m, singVS u)) /\
          gfpGood g I' m f (g u) = true /\ hasE4 g I' n v m f = true.
      Proof.
        intros n v m a b c f u; unfold pkgOK; cbn [fst snd].
        rewrite !andb_true_iff, !C.DependencyRel.mem_spec, edgesFrom_spec.
        split.
        - intros [[[[H1 H2] H3] H4] H5]; split; [exact H1 |].
          split; [exact H2 |]; split; [| split; assumption].
          intros h ws Hd; specialize (H3 _ _ Hd).
          apply orb_true_iff in H3; destruct H3 as [E | E];
            apply depEqb_spec in E; [left | right]; exact E.
        - intros (H1 & H2 & H3 & H4 & H5).
          refine (conj (conj (conj (conj H1 H2) _) H4) H5).
          intros h ws Hd; apply orb_true_iff.
          destruct (H3 _ _ Hd) as [E | E]; [left | right];
            apply depEqb_spec; exact E.
      Qed.

      Lemma pkgOK_IntA : forall n v m a b f c f' u,
          pkgOK g I' n v m (ReducedN.IntermediateA a b f c f', u) = true <->
          C.DependencyRel.In ((ReducedN.IntermediateA a b f c f', u),
            (ReducedN.GranularFeaturePackage m f' (g u), singVS u))
              (C.inst_deps I')
          /\
          C.DependencyRel.In ((ReducedN.IntermediateA a b f c f', u),
            (ReducedN.Intermediate n v m, singVS u)) (C.inst_deps I') /\
          (forall h ws,
           C.DependencyRel.In ((ReducedN.IntermediateA a b f c f', u),
             (h, ws)) (C.inst_deps I') ->
             (h, ws) = (ReducedN.GranularFeaturePackage m f' (g u), singVS u) \/
             (h, ws) = (ReducedN.Intermediate n v m, singVS u)) /\
          gfpGood g I' m f' (g u) = true /\ hasE9 g I' n v f m f' = true.
      Proof.
        intros n v m a b f c f' u; unfold pkgOK; cbn [fst snd].
        rewrite !andb_true_iff, !C.DependencyRel.mem_spec, edgesFrom_spec.
        split.
        - intros [[[[H1 H2] H3] H4] H5]; split; [exact H1 |].
          split; [exact H2 |]; split; [| split; assumption].
          intros h ws Hd; specialize (H3 _ _ Hd).
          apply orb_true_iff in H3; destruct H3 as [E | E];
            apply depEqb_spec in E; [left | right]; exact E.
        - intros (H1 & H2 & H3 & H4 & H5).
          refine (conj (conj (conj (conj H1 H2) _) H4) H5).
          intros h ws Hd; apply orb_true_iff.
          destruct (H3 _ _ Hd) as [E | E]; [left | right];
            apply depEqb_spec; exact E.
      Qed.

      (* Membership in the lift's parts. *)
      Lemma mem_liftReal : forall p,
          Wide.PackageSet.In p (liftReal g I') <->
          exists q, C.PackageSet.In q (C.inst_real I') /\
            keptL g I' q = true /\ p = fromL g I' q.
      Proof. intro p; unfold liftReal; apply SOcw.mem_filterMap_if. Qed.

      Lemma mem_liftSupport : forall p f,
          Wide.Feature.SupportRel.In (p, f) (liftSupport g I') <->
          exists n w v, p = (NW.Orig n, VW.Orig v) /\
            C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
              (C.inst_real I') /\ gfpGood g I' n f w = true.
      Proof.
        intros p f; unfold liftSupport; rewrite SOcs.mem_filterMap; split.
        - intros [[[nO | n0 w0 | n0 f0 w0 | a b c | a b c d | a b c d e] v0]
                   [Hq E]]; cbn beta iota in E; try discriminate E.
          match type of E with
          | (if ?b then _ else _) = _ => destruct b eqn:Eg
          end; [| cbn iota in E; discriminate E].
          injection E as E1; subst; exists n0, w0, v0; auto.
        - intros (n & w & v & -> & Hq & Hg).
          exists (ReducedN.GranularFeaturePackage n f w, v).
          split; [exact Hq | cbn beta iota; rewrite Hg; reflexivity].
      Qed.

      Lemma mem_recF : forall d,
          Wide.Feature.ParameterisedDependencyRel.In d
            (SOeF.filterMap (recF g I') (C.inst_deps I')) <->
          exists n v m ws,
            (C.DependencyRel.In (go g n v, (ReducedN.Intermediate n v m, ws))
               (C.inst_deps I') \/
             exists f, C.DependencyRel.In
               (go g n v, (ReducedN.IntermediateF n v m f, ws))
                 (C.inst_deps I')) /\
            famGood g I' n v m = true /\
            d = ((NW.Orig n, VW.Orig v),
                 (NW.Orig m, (VSW ws, embedFS
                   (Lifting.gatherF (C.inst_deps I') (go g n v) n v m ws)))).
      Proof.
        intro d; rewrite SOeF.mem_filterMap; split.
        - intros [[q [h ws]] [Hd E]]; unfold recF in E.
          destruct h as [nO | a b | a b c | n v m | n v m f | a b c d' e];
            cbn beta iota in E; try discriminate E; unfold mkRF in E;
            match type of E with
            | (if ?b then _ else _) = _ => destruct b eqn:Eb
            end; try (cbn iota in E; discriminate E); apply andb_true_iff in Eb;
            destruct Eb as [Eq Eg]; apply pkEqb_true_iff in Eq; subst q;
            injection E as <-; exists n, v, m, ws;
            (split; [| split; [exact Eg | reflexivity]]).
          + left; exact Hd.
          + right; exists f; exact Hd.
        - intros (n & v & m & ws & [Hd | [f Hd]] & Eg & ->);
            [exists (go g n v, (ReducedN.Intermediate n v m, ws))
            | exists (go g n v, (ReducedN.IntermediateF n v m f, ws))];
            (split; [exact Hd |]); unfold recF, mkRF; cbn beta iota;
            rewrite pkEqb_refl, Eg; reflexivity.
      Qed.

      Lemma mem_recA : forall d,
          Wide.Feature.AdditionalDependencyRel.In d
            (SOeA.filterMap (recA g I') (C.inst_deps I')) <->
          exists n v f m ws,
            (C.DependencyRel.In (gfp g n f v, (ReducedN.Intermediate n v m, ws))
               (C.inst_deps I') \/
             exists f', C.DependencyRel.In
               (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws))
               (C.inst_deps I')) /\
            famGood g I' n v m = true /\
            d = (((NW.Orig n, VW.Orig v), f),
                 (NW.Orig m, (VSW ws, embedFS
                   (Lifting.gatherA (C.inst_deps I') (gfp g n f v) n v f m
                      ws)))).
      Proof.
        intro d; rewrite SOeA.mem_filterMap; split.
        - intros [[[hq u] [h ws]] [Hd E]]; unfold recA in E.
          destruct h as [nO | a b | a b c | n v m | a b c d' | n v f m f'];
            cbn beta iota in E; try discriminate E.
          + destruct hq as [nO | a b | n0 f w | a b c | a b c d' | a b c d' e];
              cbn [fst] in E; try discriminate E; unfold mkRA in E.
            match type of E with
            | (if ?b then _ else _) = _ => destruct b eqn:Eb
            end; [| cbn iota in E; discriminate E].
            apply andb_true_iff in Eb; destruct Eb as [Eq Eg].
            apply pkEqb_true_iff in Eq; rewrite Eq in Hd, E.
            injection E as <-; exists n, v, f, m, ws.
            split; [left; exact Hd | split; [exact Eg | reflexivity]].
          + unfold mkRA in E.
            match type of E with
            | (if ?b then _ else _) = _ => destruct b eqn:Eb
            end; [| cbn iota in E; discriminate E].
            apply andb_true_iff in Eb; destruct Eb as [Eq Eg].
            apply pkEqb_true_iff in Eq; rewrite Eq in Hd, E.
            injection E as <-; exists n, v, f, m, ws.
            split;
              [right; exists f'; exact Hd | split; [exact Eg | reflexivity]].
        - intros (n & v & f & m & ws & [Hd | [f' Hd]] & Eg & ->);
            [exists (gfp g n f v, (ReducedN.Intermediate n v m, ws))
            | exists (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws))];
            (split; [exact Hd |]); unfold recA, mkRA, gfp; cbn [fst];
            rewrite pkEqb_refl, Eg; reflexivity.
      Qed.

      Lemma mem_carF : forall d,
          Wide.Feature.ParameterisedDependencyRel.In d
            (SOeF.filterMap (carF g I') (C.inst_deps I')) <->
          exists q h ws, C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
            C.PackageSet.In q (C.inst_real I') /\
            absorbed g I' (q, (h, ws)) = false /\
            isGoodGFP g I' q = false /\ d = (fromL g I' q, tgt g I' h ws).
      Proof.
        intro d; rewrite SOeF.mem_filterMap; split.
        - intros [[q [h ws]] [Hd E]]; unfold carF in E; cbn beta iota in E.
          match type of E with
          | (if ?b then _ else _) = _ => destruct b eqn:Eb
          end; [| cbn iota in E; discriminate E].
          rewrite !andb_true_iff, !negb_true_iff in Eb.
          destruct Eb as [[Hr Ha] Hg]; apply realb_spec in Hr.
          injection E as <-; exists q, h, ws; auto.
        - intros (q & h & ws & Hd & Hq & Ha & Hg & ->).
          exists (q, (h, ws)); split; [exact Hd |].
          unfold carF; cbn beta iota.
          rewrite (proj2 (realb_spec q) Hq), Ha, Hg; reflexivity.
      Qed.

      Lemma mem_carA : forall d,
          Wide.Feature.AdditionalDependencyRel.In d
            (SOeA.filterMap (carA g I') (C.inst_deps I')) <->
          exists n f w v h ws, C.DependencyRel.In
            ((ReducedN.GranularFeaturePackage n f w, v), (h, ws))
            (C.inst_deps I') /\
            C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
              (C.inst_real I') /\
            absorbed g I' ((ReducedN.GranularFeaturePackage n f w, v), (h, ws))
              = false /\
            gfpGood g I' n f w = true /\
            d = (((NW.Orig n, VW.Orig v), f), tgt g I' h ws).
      Proof.
        intro d; rewrite SOeA.mem_filterMap; split.
        - intros [[q [h ws]] [Hd E]]; unfold carA in E; cbn beta iota in E.
          destruct q as [[nO | a b | n f w | a b c | a b c d' | a b c d' e] v];
            try discriminate E.
          match type of E with
          | (if ?b then _ else _) = _ =>
              destruct b eqn:Eb; [| cbn iota in E; discriminate E]
          end.
          rewrite !andb_true_iff, negb_true_iff in Eb.
          destruct Eb as [[Hr Ha] Hg]; apply realb_spec in Hr.
          injection E as <-; exists n, f, w, v, h, ws; auto.
        - intros (n & f & w & v & h & ws & Hd & Hq & Ha & Hg & ->).
          exists ((ReducedN.GranularFeaturePackage n f w, v), (h, ws)).
          split; [exact Hd |]; unfold carA; cbn beta iota.
          rewrite (proj2 (realb_spec _) Hq), Ha, Hg; reflexivity.
      Qed.

      Lemma mem_VW1 : forall w ws x,
          Wide.VSet.In x (VW1 g w ws) <->
          exists u, x = VW.Orig u /\ g u = w /\ C.VSet.In u ws.
      Proof.
        intros w ws x; unfold VW1; rewrite SOvx.mem_filterMap_if; split.
        - intros (u & Hu & Hg & ->); apply GEqb.eqb_true_iff in Hg.
          exists u; auto.
        - intros (u & -> & Hg & Hu); exists u; split; [exact Hu |].
          split; [apply GEqb.eqb_true_iff; exact Hg | reflexivity].
      Qed.

      Lemma mem_carriedV : forall ws x,
          Wide.VSet.In x (carriedV ws) <->
          exists u, x = VW.Carried u /\ C.VSet.In u ws.
      Proof.
        intros ws x; unfold carriedV; rewrite SOvx.mem_map.
        split; intros [u [H E]]; exists u; auto.
      Qed.

      Lemma mem_VSW : forall ws x,
          Wide.VSet.In x (VSW ws) <->
          exists u, x = VW.Orig u /\ C.VSet.In u ws.
      Proof.
        intros ws x; unfold VSW; rewrite SOvx.mem_map.
        split; intros [u [H E]]; exists u; auto.
      Qed.

      Lemma tgt_inter : forall h ws, isInter h = true ->
          tgt g I' h ws =
          (NW.Carried h, (carriedV ws, Wide.Feature.FSet.empty)).
      Proof.
        intros [nO | a b | a b c | a b c | a b c d | a b c d e] ws H;
          try discriminate H; reflexivity.
      Qed.

      Lemma toCore_fromL : forall q, toCore (lift g I') (fromL g I' q) = Some q.
      Proof.
        intros [[nO | n w | n f w | a b c | a b c d | a b c d e] u];
          cbn [fromL toCore fst]; try reflexivity.
        destruct (nameGood g I' n && GEqb.eqb w (g u)) eqn:E; [| reflexivity].
        apply andb_true_iff in E; destruct E as [_ E].
        apply GEqb.eqb_true_iff in E; subst w; reflexivity.
      Qed.

      Lemma fromL_inj : forall q q', fromL g I' q = fromL g I' q' -> q = q'.
      Proof.
        intros q q' E; pose proof (toCore_fromL q) as E1.
        rewrite E, toCore_fromL in E1; injection E1 as ->; reflexivity.
      Qed.

      Lemma fromL_real_go : forall n w v, nameGood g I' n = true ->
          C.PackageSet.In (ReducedN.GranularOrig n w, v) (C.inst_real I') ->
          w = g v /\
          fromL g I' (ReducedN.GranularOrig n w, v) = (NW.Orig n, VW.Orig v).
      Proof.
        intros n w v Hg Hq.
        pose proof Hg as Hg'; apply nameGood_spec in Hg'.
        destruct (proj1 Hg' _ _ Hq) as [-> _]; split; [reflexivity |].
        unfold fromL; rewrite Hg, GEqb.eqb_refl; reflexivity.
      Qed.

      (* A carried dependency from an original goes to an intermediate. *)
      Lemma carF_orig_inter : forall q h ws n x,
          C.PackageSet.In q (C.inst_real I') ->
          C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
          fromL g I' q = (NW.Orig n, x) -> isInter h = true.
      Proof.
        intros [[nO | n0 w | n0 f w | a b c | a b c d | a b c d e] v]
          h ws n x Hq Hd E; cbn [fromL fst] in E; try discriminate E.
        destruct (nameGood g I' n0) eqn:Eg; [| discriminate E].
        apply nameGood_spec in Eg; destruct Eg as [Eg _].
        exact (proj2 (Eg _ _ Hq) _ _ Hd).
      Qed.

      Lemma carA_inter : forall n f w v h ws,
          C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
            (C.inst_real I') ->
          C.DependencyRel.In
            ((ReducedN.GranularFeaturePackage n f w, v), (h, ws))
            (C.inst_deps I') ->
          absorbed g I' ((ReducedN.GranularFeaturePackage n f w, v), (h, ws))
            = false ->
          gfpGood g I' n f w = true -> isInter h = true.
      Proof.
        intros n f w v h ws Hq Hd Ha Hg.
        pose proof Hg as Hg'; apply gfpGood_spec in Hg'.
        destruct Hg' as [_ [_ Hg']]; destruct (Hg' _ Hq) as [_ [_ He]].
        specialize (He _ _ Hd).
        destruct h as [nO | n' w' | a b c | a b c | a b c d | a b c d e];
          try reflexivity; try discriminate He.
        unfold gfpEdge in He; rewrite !andb_true_iff in He.
        destruct He as [[En Ew] _].
        unfold absorbed in Ha; cbn beta iota in Ha.
        rewrite Hg, En, Ew in Ha; rewrite !orb_true_r in Ha; discriminate Ha.
      Qed.

    End Specs.

    Section Main.
      Variable g : V.t -> G.t.
      Variable I' : C.Inst.

      Lemma recName_lift : forall n,
          recName (lift g I') n = true <->
          nameGood g I' n = true /\
          exists w v, C.PackageSet.In (ReducedN.GranularOrig n w, v)
                        (C.inst_real I').
      Proof.
        intro n; unfold recName; rewrite Wide.PackageSet.exists_spec'.
        cbn [lift Wide.inst_real fst]; split.
        - intros [p [Hp Hb]]; apply mem_liftReal in Hp.
          destruct Hp as (q & Hq & _ & ->).
          destruct q as [[nO | n' w | a b c | a b c | a b c d | a b c d e] v];
            unfold fromL in Hb; cbn beta iota in Hb; try discriminate Hb.
          destruct (nameGood g I' n') eqn:Eg; cbn [andb] in Hb;
            [| discriminate Hb].
          destruct (GEqb.eqb w (g v)); cbn beta iota in Hb;
            [| discriminate Hb].
          apply NEqb.eqb_true_iff in Hb; subst n'.
          split; [exact Eg | exists w, v; exact Hq].
        - intros [Hg (w & v & Hq)]; exists (NW.Orig n, VW.Orig v); split.
          + apply mem_liftReal; exists (ReducedN.GranularOrig n w, v).
            split; [exact Hq |]; split; [reflexivity |].
            symmetry; exact (proj2 (fromL_real_go g I' n w v Hg Hq)).
          + cbn beta iota; apply NEqb.eqb_refl.
      Qed.

      Lemma fromCore_lift : forall q, C.PackageSet.In q (C.inst_real I') ->
          fromCore (lift g I') q = fromL g I' q.
      Proof.
        intros [[nO | n w | a b c | a b c | a b c d | a b c d e] v] Hq;
          try reflexivity.
        unfold fromCore, fromL, origAt; cbn beta iota.
        replace (atGran (lift g I') v w) with (GEqb.eqb w (g v))
          by reflexivity.
        destruct (nameGood g I' n) eqn:Eg.
        - rewrite (proj2 (recName_lift n)
                     (conj Eg (ex_intro _ w (ex_intro _ v Hq)))).
          reflexivity.
        - destruct (recName (lift g I') n) eqn:Er; [| reflexivity].
          apply recName_lift in Er; rewrite Eg in Er; destruct Er as [Er _].
          discriminate Er.
      Qed.

      Lemma recGFP_lift : forall n f w v,
          recGFP (lift g I') n f w v = true <->
          C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
            (C.inst_real I') /\ gfpGood g I' n f w = true.
      Proof.
        intros n f w v; unfold recGFP.
        replace (atGran (lift g I') v w) with (GEqb.eqb w (g v))
          by reflexivity.
        rewrite andb_true_iff, Wide.Feature.SupportRel.mem_spec,
          GEqb.eqb_true_iff.
        cbn [lift Wide.inst_support fst]; rewrite mem_liftSupport; split.
        - intros [(n' & w' & v' & E & Hq & Hg) Hw]; injection E as E1 E2.
          subst n' v'; pose proof Hg as Hg'; apply gfpGood_spec in Hg'.
          destruct Hg' as (_ & _ & Hv); destruct (Hv _ Hq) as [Hw' _].
          subst w w'; auto.
        - intros [Hq Hg]; split; [exists n, w, v; auto |].
          apply gfpGood_spec in Hg; destruct Hg as (_ & _ & Hv).
          exact (proj1 (Hv _ Hq)).
      Qed.

      Lemma depF_lift : forall d,
          Wide.Feature.ParameterisedDependencyRel.In d
            (Wide.inst_depsF (lift g I')) <->
          Wide.Feature.ParameterisedDependencyRel.In d
            (SOeF.filterMap (recF g I') (C.inst_deps I')) \/
          Wide.Feature.ParameterisedDependencyRel.In d
            (SOeF.filterMap (carF g I') (C.inst_deps I')).
      Proof.
        intro d; cbn [lift Wide.inst_depsF fst]; unfold liftDepsF.
        apply Wide.Feature.ParameterisedDependencyRel.union_spec.
      Qed.

      Lemma depA_lift : forall d,
          Wide.Feature.AdditionalDependencyRel.In d
            (Wide.inst_depsA (lift g I')) <->
          Wide.Feature.AdditionalDependencyRel.In d
            (SOeA.filterMap (recA g I') (C.inst_deps I')) \/
          Wide.Feature.AdditionalDependencyRel.In d
            (SOeA.filterMap (carA g I') (C.inst_deps I')).
      Proof.
        intro d; cbn [lift Wide.inst_depsA fst]; unfold liftDepsA.
        apply Wide.Feature.AdditionalDependencyRel.union_spec.
      Qed.

      (* A dependency of the lift between originals is a recognised one. *)
      Lemma recDepF : forall n v m vs fs,
          Wide.Feature.ParameterisedDependencyRel.In
            ((NW.Orig n, VW.Orig v), (NW.Orig m, (vs, fs)))
            (Wide.inst_depsF (lift g I')) ->
          famGood g I' n v m = true /\
          exists ws, vs = VSW ws /\
            fs = embedFS (Lifting.gatherF (C.inst_deps I') (go g n v) n v m ws)
            /\
            (C.DependencyRel.In (go g n v, (ReducedN.Intermediate n v m, ws))
               (C.inst_deps I') \/
             exists f, C.DependencyRel.In
               (go g n v, (ReducedN.IntermediateF n v m f, ws))
                 (C.inst_deps I')).
      Proof.
        intros n v m vs fs Hd; apply depF_lift in Hd.
        destruct Hd as [Hd | Hd].
        - apply mem_recF in Hd;
            destruct Hd as (n' & v' & m' & ws & Hk & Hg & E).
          injection E as -> -> -> -> ->.
          split; [exact Hg |]; exists ws; auto.
        - apply mem_carF in Hd.
          destruct Hd as (q & h & ws & Hd & Hq & _ & _ & E).
          assert (E1 : fromL g I' q = (NW.Orig n, VW.Orig v)) by congruence.
          pose proof (carF_orig_inter g I' _ _ _ _ _ Hq Hd E1) as Hi.
          rewrite (tgt_inter g I' _ ws Hi) in E; discriminate E.
      Qed.

      Lemma recDepA : forall n v f m vs fs,
          Wide.Feature.AdditionalDependencyRel.In
            (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs)))
            (Wide.inst_depsA (lift g I')) ->
          famGood g I' n v m = true /\
          exists ws, vs = VSW ws /\
            fs = embedFS
                   (Lifting.gatherA (C.inst_deps I') (gfp g n f v) n v f m ws)
            /\
            (C.DependencyRel.In (gfp g n f v, (ReducedN.Intermediate n v m, ws))
               (C.inst_deps I') \/
             exists f', C.DependencyRel.In
               (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws))
               (C.inst_deps I')).
      Proof.
        intros n v f m vs fs Hd; apply depA_lift in Hd.
        destruct Hd as [Hd | Hd].
        - apply mem_recA in Hd.
          destruct Hd as (n' & v' & f' & m' & ws & Hk & Hg & E).
          injection E as -> -> -> -> -> ->.
          split; [exact Hg |]; exists ws; auto.
        - apply mem_carA in Hd.
          destruct Hd as (n' & f' & w' & v' & h & ws & Hd & Hq & Ha & Hg & E).
          pose proof (carA_inter g I' _ _ _ _ _ _ Hq Hd Ha Hg) as Hi.
          rewrite (tgt_inter g I' _ ws Hi) in E; discriminate E.
      Qed.

      Lemma recInt_lift : forall n v m,
          recInt (lift g I') n v m = famGood g I' n v m.
      Proof.
        intros n v m; apply Bool.eq_iff_eq_true; split.
        - unfold recInt; intro H; apply orb_true_iff in H.
          destruct H as [H | H].
          + apply Wide.Feature.ParameterisedDependencyRel.exists_spec' in H.
            destruct H as [[p [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
            apply andb_true_iff in Hb; destruct Hb as [Hp Ha].
            destruct p as [[n' | h'] [v' | u]]; cbn [isParent] in Hp;
              try discriminate Hp.
            destruct a as [m' | h'']; cbn [isOrigName] in Ha;
              [| discriminate Ha].
            apply andb_true_iff in Hp; destruct Hp as [E1 E2].
            apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
            apply NEqb.eqb_true_iff in Ha; subst.
            exact (proj1 (recDepF _ _ _ _ _ Hd)).
          + apply Wide.Feature.AdditionalDependencyRel.exists_spec' in H.
            destruct H as [[[p f] [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
            apply andb_true_iff in Hb; destruct Hb as [Hp Ha].
            destruct p as [[n' | h'] [v' | u]]; cbn [isParent] in Hp;
              try discriminate Hp.
            destruct a as [m' | h'']; cbn [isOrigName] in Ha;
              [| discriminate Ha].
            apply andb_true_iff in Hp; destruct Hp as [E1 E2].
            apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
            apply NEqb.eqb_true_iff in Ha; subst.
            exact (proj1 (recDepA _ _ _ _ _ _ Hd)).
        - intro Hg; pose proof Hg as Hg'; apply famGood_spec in Hg'.
          destruct Hg' as (_ & _ & [e [He [Hk | Hk]]] & _); unfold recInt;
            apply orb_true_iff.
          + apply keyF_spec in Hk; destruct Hk as [ws Hk]; left.
            apply Wide.Feature.ParameterisedDependencyRel.exists_spec'.
            eexists; split.
            * apply depF_lift; left; apply mem_recF; exists n, v, m, ws.
              split; [destruct Hk as [-> | [f ->]];
                      [left | right; exists f]; exact He |].
              split; [exact Hg | reflexivity].
            * cbn beta iota; rewrite isParent_refl, isOrigName_refl.
              reflexivity.
          + apply keyA_spec in Hk; destruct Hk as [ws [f Hk]]; right.
            apply Wide.Feature.AdditionalDependencyRel.exists_spec'.
            eexists; split.
            * apply depA_lift; left; apply mem_recA; exists n, v, f, m, ws.
              split; [destruct Hk as [-> | [f' ->]];
                      [left | right; exists f']; exact He |].
              split; [exact Hg | reflexivity].
            * cbn beta iota; rewrite isParent_refl, isOrigName_refl.
              reflexivity.
      Qed.

      Lemma recIntF_lift : forall n v m f u,
          C.PackageSet.In (ReducedN.IntermediateF n v m f, u)
            (C.inst_real I') ->
          recIntF (lift g I') n v m f = famGood g I' n v m.
      Proof.
        intros n v m f u Hq; apply Bool.eq_iff_eq_true; split.
        - unfold recIntF; intro H.
          apply Wide.Feature.ParameterisedDependencyRel.exists_spec' in H.
          destruct H as [[p [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
          apply andb_true_iff in Hb; destruct Hb as [Hb _].
          apply andb_true_iff in Hb; destruct Hb as [Hp Ha].
          destruct p as [[n' | h'] [v' | u']]; cbn [isParent] in Hp;
            try discriminate Hp.
          destruct a as [m' | h'']; cbn [isOrigName] in Ha; [| discriminate Ha].
          apply andb_true_iff in Hp; destruct Hp as [E1 E2].
          apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
          apply NEqb.eqb_true_iff in Ha; subst.
          exact (proj1 (recDepF _ _ _ _ _ Hd)).
        - intro Hg; pose proof Hg as Hg'; apply famGood_spec in Hg'.
          destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
          assert (Hf : famIs (fst (ReducedN.IntermediateF n v m f, u)) n v m =
                  true)
            by (apply famIs_spec; reflexivity).
          specialize (Hp _ Hq Hf); apply pkgOK_IntF in Hp.
          destruct Hp as (_ & _ & _ & _ & H4); apply hasE4_spec in H4.
          destruct H4 as [ws Hd]; unfold recIntF.
          apply Wide.Feature.ParameterisedDependencyRel.exists_spec'.
          eexists; split.
          + apply depF_lift; left; apply mem_recF; exists n, v, m, ws.
            split; [right; exists f; exact Hd |].
            split; [exact Hg | reflexivity].
          + cbn beta iota; rewrite isParent_refl, isOrigName_refl.
            apply Wide.Feature.FSet.mem_spec, mem_embedFS, Lifting.mem_gatherF.
            exact Hd.
      Qed.

      Lemma recIntA_lift : forall n v f m f' u,
          C.PackageSet.In (ReducedN.IntermediateA n v f m f', u)
            (C.inst_real I') ->
          recIntA (lift g I') n v f m f' = famGood g I' n v m.
      Proof.
        intros n v f m f' u Hq; apply Bool.eq_iff_eq_true; split.
        - unfold recIntA; intro H.
          apply Wide.Feature.AdditionalDependencyRel.exists_spec' in H.
          destruct H as [[[p f0] [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb.
          apply andb_true_iff in Hb; destruct Hb as [Hb _].
          apply andb_true_iff in Hb; destruct Hb as [Hb Ha].
          apply andb_true_iff in Hb; destruct Hb as [Hp _].
          destruct p as [[n' | h'] [v' | u']]; cbn [isParent] in Hp;
            try discriminate Hp.
          destruct a as [m' | h'']; cbn [isOrigName] in Ha; [| discriminate Ha].
          apply andb_true_iff in Hp; destruct Hp as [E1 E2].
          apply NEqb.eqb_true_iff in E1; apply VEqb.eqb_true_iff in E2.
          apply NEqb.eqb_true_iff in Ha; subst.
          exact (proj1 (recDepA _ _ _ _ _ _ Hd)).
        - intro Hg; pose proof Hg as Hg'; apply famGood_spec in Hg'.
          destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
          assert (Hf : famIs (fst (ReducedN.IntermediateA n v f m f', u)) n v m
                       = true) by (apply famIs_spec; reflexivity).
          specialize (Hp _ Hq Hf); apply pkgOK_IntA in Hp.
          destruct Hp as (_ & _ & _ & _ & H4); apply hasE9_spec in H4.
          destruct H4 as [ws Hd]; unfold recIntA.
          apply Wide.Feature.AdditionalDependencyRel.exists_spec'.
          eexists; split.
          + apply depA_lift; left; apply mem_recA; exists n, v, f, m, ws.
            split; [right; exists f'; exact Hd |].
            split; [exact Hg | reflexivity].
          + cbn beta iota; rewrite isParent_refl, isOrigName_refl,
              FEqb.eqb_refl.
            apply Wide.Feature.FSet.mem_spec, mem_embedFS, Lifting.mem_gatherA.
            exact Hd.
      Qed.

      Lemma kept_lift : forall q, C.PackageSet.In q (C.inst_real I') ->
          kept (lift g I') q = keptL g I' q.
      Proof.
        intros [[nO | n w | n f w | n v m | n v m f | n v f m f'] u] Hq;
          unfold kept, keptL; cbn [isGO fst orb recognised].
        - reflexivity.
        - reflexivity.
        - cbn [isGoodGFP]; f_equal; apply Bool.eq_iff_eq_true.
          rewrite recGFP_lift; split; [intros [_ H]; exact H | auto].
        - cbn [famGoodOf famOf]; f_equal; apply recInt_lift.
        - cbn [famGoodOf famOf]; f_equal; exact (recIntF_lift _ _ _ _ u Hq).
        - cbn [famGoodOf famOf]; f_equal; exact (recIntA_lift _ _ _ _ _ u Hq).
      Qed.

      Lemma keysReal_F : forall n v m h ws u, famGood g I' n v m = true ->
          C.DependencyRel.In (go g n v, (h, ws)) (C.inst_deps I') ->
          (h = ReducedN.Intermediate n v m \/
           exists f, h = ReducedN.IntermediateF n v m f) ->
          C.VSet.In u ws ->
          C.PackageSet.In (ReducedN.Intermediate n v m, u) (C.inst_real I') /\
          C.PackageSet.In (h, u) (C.inst_real I').
      Proof.
        intros n v m h ws u Hg Hd Hh Hu; apply famGood_spec in Hg.
        destruct Hg as (_ & _ & _ & _ & Hks & _).
        apply (Hks _ _ _ Hd); [left | exact Hu].
        apply keyF_spec; exists ws.
        destruct Hh as [-> | [f ->]]; [left | right; exists f]; reflexivity.
      Qed.

      Lemma keysReal_A : forall n v f m h ws u, famGood g I' n v m = true ->
          C.DependencyRel.In (gfp g n f v, (h, ws)) (C.inst_deps I') ->
          (h = ReducedN.Intermediate n v m \/
           exists f', h = ReducedN.IntermediateA n v f m f') ->
          C.VSet.In u ws ->
          C.PackageSet.In (ReducedN.Intermediate n v m, u) (C.inst_real I') /\
          C.PackageSet.In (h, u) (C.inst_real I').
      Proof.
        intros n v f m h ws u Hg Hd Hh Hu; apply famGood_spec in Hg.
        destruct Hg as (_ & _ & _ & _ & Hks & _).
        apply (Hks _ _ _ Hd); [right | exact Hu].
        apply keyA_spec; exists ws, f.
        destruct Hh as [-> | [f' ->]]; [left | right; exists f']; reflexivity.
      Qed.

      Lemma allowed_kept : forall n v m q h,
          famGood g I' n v m = true -> keptL g I' q = true ->
          allowedIn g I' n v m q h = true -> famIs h n v m = true ->
          q = go g n v /\ (h = ReducedN.Intermediate n v m \/
                           exists f, h = ReducedN.IntermediateF n v m f).
      Proof.
        intros n v m q h Hg Hk Ha Hf; apply famIs_spec in Hf.
        destruct h as [nO | a b | a b c | a b c | a b c f | a b f c f'];
          cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
          unfold allowedIn in Ha.
        - apply orb_true_iff in Ha; destruct Ha as [Ha | Ha].
          + apply pkEqb_true_iff in Ha; auto.
          + exfalso.
            destruct q as [[nO | a b | n' f w | a b c | a b c d | a b c d e] u];
              cbn beta iota in Ha; try discriminate Ha; unfold keptL in Hk;
              cbn [fst] in Hk.
            * apply andb_true_iff in Ha; destruct Ha as [Ha Hg'].
              apply pkEqb_true_iff in Ha; unfold gfp in Ha.
              injection Ha as -> -> ->; cbn [isGoodGFP] in Hk.
              rewrite Hg' in Hk; discriminate Hk.
            * cbn [fst] in Ha; apply famIs_spec in Ha; cbn [famOf] in Ha.
              injection Ha as -> -> ->; cbn [famGoodOf famOf] in Hk.
              rewrite Hg in Hk; discriminate Hk.
            * cbn [fst] in Ha; apply famIs_spec in Ha; cbn [famOf] in Ha.
              injection Ha as -> -> ->; cbn [famGoodOf famOf] in Hk.
              rewrite Hg in Hk; discriminate Hk.
        - apply pkEqb_true_iff in Ha; split; [exact Ha | right; exists f].
          reflexivity.
        - exfalso; apply andb_true_iff in Ha; destruct Ha as [Ha Hg'].
          apply pkEqb_true_iff in Ha; subst q; unfold keptL, gfp in Hk.
          cbn [fst isGoodGFP] in Hk; rewrite Hg' in Hk; discriminate Hk.
      Qed.

      Lemma allowed_gfp : forall n v m n' f w v' h,
          allowedIn g I' n v m (ReducedN.GranularFeaturePackage n' f w, v') h
            = true -> famIs h n v m = true ->
          (ReducedN.GranularFeaturePackage n' f w, v') = gfp g n f v /\
          (h = ReducedN.Intermediate n v m \/
           exists f', h = ReducedN.IntermediateA n v f m f').
      Proof.
        intros n v m n' f w v' h Ha Hf; apply famIs_spec in Hf.
        destruct h as [nO | a b | a b c | a b c | a b c f0 | a b f0 c f''];
          cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
          unfold allowedIn in Ha.
        - apply orb_true_iff in Ha; destruct Ha as [Ha | Ha].
          + apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
          + cbn beta iota in Ha; apply andb_true_iff in Ha.
            destruct Ha as [Ha _]; apply pkEqb_true_iff in Ha; auto.
        - apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
        - apply andb_true_iff in Ha; destruct Ha as [Ha _].
          apply pkEqb_true_iff in Ha; pose proof Ha as Ha'.
          unfold gfp in Ha'; injection Ha' as -> -> -> ->.
          split; [exact Ha | right; exists f''; reflexivity].
      Qed.

      Lemma tgt_sound : forall h ws Sx pi a vs0 fs0 x fs',
          tgt g I' h ws = (a, (vs0, fs0)) -> Wide.VSet.In x vs0 ->
          Wide.Feature.FeaturedSet.In ((a, x), fs') Sx ->
          Wide.Feature.FSet.Subset fs0 fs' ->
          exists u, C.VSet.In u ws /\ EncW (lift g I') Sx pi (h, u).
      Proof.
        intros h ws Sx pi a vs0 fs0 x fs' Et Hx HS Hs.
        assert (Hc : forall h', tgt g I' h ws =
                       (NW.Carried h',
                        (carriedV ws, Wide.Feature.FSet.empty)) ->
                     exists u, C.VSet.In u ws /\
                       EncW (lift g I') Sx pi (h', u)).
        { intros h' E; rewrite E in Et; injection Et as <- <- <-.
          apply mem_carriedV in Hx; destruct Hx as (u & -> & Hu).
          exists u; split; [exact Hu |].
          exact (EncPkg (lift g I') _ _ _ _ _ HS eq_refl). }
        destruct h as [nO | m w | m f w | a1 b c | a1 b c d | a1 b c d e];
          try (apply Hc; reflexivity); cbn [tgt] in Et, Hc.
        - destruct (nameGood g I' m); [| apply Hc; reflexivity].
          injection Et as <- <- <-.
          apply mem_VW1 in Hx; destruct Hx as (u & -> & <- & Hu).
          exists u; split; [exact Hu |].
          exact (EncPkg (lift g I') _ _ _ _ _ HS eq_refl).
        - destruct (gfpGood g I' m f w); [| apply Hc; reflexivity].
          injection Et as <- <- <-.
          apply mem_VW1 in Hx; destruct Hx as (u & -> & <- & Hu).
          exists u; split; [exact Hu |].
          apply (EncFeat (lift g I') _ _ m u (g u) fs' f HS eq_refl); apply Hs.
          apply Wide.Feature.FSet.singleton_spec; reflexivity.
      Qed.

      (* What an encoded package comes from. *)
      Lemma enc_view : forall Sx pi q,
          W.IsResolution (lift g I') (Sx, pi) ->
          EncW (lift g I') Sx pi q ->
          (exists fs, Wide.Feature.FeaturedSet.In (fromL g I' q, fs) Sx /\
             keptL g I' q = true /\ C.PackageSet.In q (C.inst_real I')) \/
          (exists n f w v fs, q = (ReducedN.GranularFeaturePackage n f w, v) /\
             Wide.Feature.FeaturedSet.In ((NW.Orig n, VW.Orig v), fs) Sx /\
             Wide.Feature.FSet.In f fs /\ gfpGood g I' n f w = true /\
             C.PackageSet.In q (C.inst_real I')) \/
          (exists n v m, famOf (fst q) = Some (n, v, m) /\
             famGood g I' n v m = true /\
             Wide.ParentRel.In ((NW.Orig m, VW.Orig (snd q)),
                             (NW.Orig n, VW.Orig v)) pi /\
             C.PackageSet.In q (C.inst_real I')).
      Proof.
        intros Sx pi q HW Hq.
        destruct HW as [Hsub _ _ _ _ _ Hsupp _]; cbn [fst snd] in Hsub, Hsupp.
        destruct Hq as [p fs q H E | n v w fs f H Hw Hf
               | n v m vs fs u Hd Hx Ha
               | n v m vs fs u f Hd Hx Ha Hf
               | n v f m vs fs u Hd Hx Ha
               | n v f m vs fs u f' Hd Hx Ha Hf].
        - left; pose proof (Hsub _ _ H) as Hp.
          cbn [lift Wide.inst_real fst] in Hp; apply mem_liftReal in Hp.
          destruct Hp as (q0 & Hq0 & Hk & ->).
          rewrite toCore_fromL in E; injection E as <-.
          exists fs; auto.
        - right; left; pose proof (Hsupp _ _ _ H Hf) as Hs.
          cbn [lift Wide.inst_support fst] in Hs; apply mem_liftSupport in Hs.
          destruct Hs as (n' & w' & v' & E & Hq & Hg).
          injection E as <- <-; change (Some (g v) = Some w) in Hw.
          injection Hw as Hw; pose proof Hg as Hg'; apply gfpGood_spec in Hg'.
          destruct Hg' as (_ & _ & Hv); destruct (Hv _ Hq) as [Hw' _].
          assert (w' = w) as -> by congruence.
          exists n, f, w, v, fs; auto.
        - right; right.
          destruct (recDepF _ _ _ _ _ Hd) as (Hg & ws & -> & _ & Hk).
          apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
          injection E as E1; subst u0.
          apply Wide.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
          exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
          split; [exact Hpi |].
          destruct Hk as [Hk | [f0 Hk]];
            exact (proj1 (keysReal_F _ _ _ _ _ _ Hg Hk
                            ltac:(eauto) Hu)).
        - right; right.
          destruct (recDepF _ _ _ _ _ Hd) as (Hg & ws & -> & -> & _).
          apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
          injection E as E1; subst u0.
          apply Wide.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
          exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
          split; [exact Hpi |].
          apply mem_embedFS, Lifting.mem_gatherF in Hf.
          exact (proj2 (keysReal_F _ _ _ _ _ _ Hg Hf
                          (or_intror (ex_intro _ f eq_refl)) Hu)).
        - right; right.
          destruct (recDepA _ _ _ _ _ _ Hd) as (Hg & ws & -> & _ & Hk).
          apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
          injection E as E1; subst u0.
          apply Wide.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
          exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
          split; [exact Hpi |].
          destruct Hk as [Hk | [f0 Hk]];
            exact (proj1 (keysReal_A _ _ _ _ _ _ _ Hg Hk
                            ltac:(eauto) Hu)).
        - right; right.
          destruct (recDepA _ _ _ _ _ _ Hd) as (Hg & ws & -> & -> & _).
          apply mem_VSW in Hx; destruct Hx as (u0 & E & Hu).
          injection E as E1; subst u0.
          apply Wide.Reduction.activeb_iff in Ha; destruct Ha as (_ & _ & Hpi).
          exists n, v, m; split; [reflexivity |]; split; [exact Hg |].
          split; [exact Hpi |].
          apply mem_embedFS, Lifting.mem_gatherA in Hf.
          exact (proj2 (keysReal_A _ _ _ _ _ _ _ Hg Hf
                          (or_intror (ex_intro _ f' eq_refl)) Hu)).
      Qed.

      Lemma enc_real : forall Sx pi q,
          W.IsResolution (lift g I') (Sx, pi) ->
          EncW (lift g I') Sx pi q -> C.PackageSet.In q (C.inst_real I').
      Proof.
        intros Sx pi q HW Hq.
        destruct (enc_view _ _ _ HW Hq)
          as [(_ & _ & _ & H) | [(_ & _ & _ & _ & _ & _ & _ & _ & _ & H)
                                | (_ & _ & _ & _ & _ & _ & H)]]; exact H.
      Qed.

      Lemma fromL_same : forall h u1 u2,
          C.PackageSet.In (h, u1) (C.inst_real I') ->
          C.PackageSet.In (h, u2) (C.inst_real I') ->
          exists a x1 x2,
          fromL g I' (h, u1) = (a, x1) /\ fromL g I' (h, u2) = (a, x2) /\
          granW g x1 = granW g x2 /\ (x1 = x2 -> u1 = u2).
      Proof.
        intros [nO | n w | a b c | a b c | a b c d | a b c d e] u1 u2 H1 H2;
          try (do 3 eexists; split; [reflexivity |];
            split; [reflexivity |]; split; [reflexivity |];
            intro E; injection E as ->; reflexivity).
        destruct (nameGood g I' n) eqn:Eg.
        - destruct (fromL_real_go g I' n w u1 Eg H1) as [E1 F1].
          destruct (fromL_real_go g I' n w u2 Eg H2) as [E2 F2].
          exists (NW.Orig n), (VW.Orig u1), (VW.Orig u2).
          split; [exact F1 |]; split; [exact F2 |].
          split; [cbn [granW]; congruence |].
          intro E; injection E as ->; reflexivity.
        - do 3 eexists; split; [cbn [fromL fst]; rewrite Eg; reflexivity |].
          split; [cbn [fromL fst]; rewrite Eg; reflexivity |].
          split; [reflexivity |]; intro E; injection E as ->; reflexivity.
      Qed.

      Lemma keptL_inter : forall h u n v m, famOf h = Some (n, v, m) ->
          famGood g I' n v m = true -> keptL g I' (h, u) = false.
      Proof.
        intros [nO | a b | a b c | a b c | a b c d | a b c d e] u n v m E Hg;
          cbn [famOf] in E; try discriminate E; injection E as -> -> ->;
          unfold keptL; cbn [fst famGoodOf famOf]; rewrite Hg; reflexivity.
      Qed.

      Theorem lift_sound : K.Sound (lift g I') I'.
      Proof.
        intros [Sx pi] HW.
        pose proof HW as [Hsub Hroot [Hcf Hca] Hfun Hgran Hunif Hsupp Hps].
        cbn [fst snd] in Hsub, Hroot, Hcf, Hca, Hfun, Hgran, Hunif, Hsupp, Hps.
        constructor.
        - intros q Hq; apply mem_encodeW in Hq; exact (enc_real _ _ _ HW Hq).
        - apply mem_encodeW; cbn [fst snd].
          exact (EncPkg _ _ _ _ _ _ Hroot (toCore_fromL g I' _)).
        - intros q Hq h ws Hd; apply mem_encodeW in Hq; cbn [fst snd] in Hq.
          assert (HqR := enc_real _ _ _ HW Hq).
          cut (exists u, C.VSet.In u ws /\ EncW (lift g I') Sx pi (h, u)).
          { intros [u [Hu He]]; exists u; split; [exact Hu |].
            apply mem_encodeW; exact He. }
          destruct Hq as [p fs q0 H E | n v w fs f H Hgw Hf
            | n v m vs fs u Hd' Hx Ha | n v m vs fs u f Hd' Hx Ha Hf
            | n v f m vs fs u Hd' Hx Ha
            | n v f m vs fs u f' Hd' Hx Ha Hf].
          + pose proof (Hsub _ _ H) as Hp; cbn [lift Wide.inst_real fst] in Hp.
            apply mem_liftReal in Hp; destruct Hp as (q1 & Hq1 & Hk & ->).
            rewrite toCore_fromL in E; injection E as <-.
            destruct (absorbed g I' (q1, (h, ws))) eqn:Ea.
            * unfold absorbed in Ea; cbn beta iota in Ea.
              apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
              1: apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
              -- unfold famGoodOf in Ea.
                 destruct (famOf h) as [[[n v] m] |] eqn:Ef;
                   [| discriminate Ea].
                 assert (Hfi : famIs h n v m = true)
                   by (apply famIs_spec; exact Ef).
                 pose proof Ea as Hg; apply famGood_spec in Hg.
                 destruct Hg as (Hn & _ & _ & Hin & _).
                 destruct (allowed_kept _ _ _ _ _ Ea Hk (Hin _ _ _ Hq1 Hd Hfi)
                             Hfi)
                   as [-> Hh].
                 assert (Ep : fromL g I' (go g n v) = (NW.Orig n, VW.Orig v)).
                 { cbn [fromL go fst].
                   rewrite (proj2 (nameGood_spec g I' n) Hn), GEqb.eqb_refl.
                   reflexivity. }
                 rewrite Ep in H.
                 set (fsd := embedFS
                   (Lifting.gatherF (C.inst_deps I') (go g n v) n v m ws)).
                 assert (Hdep : Wide.Feature.ParameterisedDependencyRel.In
                     ((NW.Orig n, VW.Orig v), (NW.Orig m, (VSW ws, fsd)))
                     (Wide.inst_depsF (lift g I'))).
                 { apply depF_lift; left; apply mem_recF; exists n, v, m, ws.
                   split; [destruct Hh as [-> | [f ->]];
                           [left | right; exists f]; exact Hd |].
                   split; [exact Ea | reflexivity]. }
                 destruct (Hcf _ _ H _ _ _ Hdep)
                   as (x & Hx & (fs' & Hs & HS) & Hpi).
                 apply mem_VSW in Hx; destruct Hx as (u & -> & Hu).
                 assert (Hact : Wide.Reduction.activeb Sx pi
                           (NW.Orig n, VW.Orig v) fsd (NW.Orig m) (VW.Orig u)
                           = true).
                 { apply Wide.Reduction.activeb_iff; split;
                     [exists fs; exact H |].
                   split; [exists fs'; auto | exact Hpi]. }
                 assert (Hx : Wide.VSet.In (VW.Orig u) (VSW ws))
                   by (apply mem_VSW; exists u; auto).
                 exists u; split; [exact Hu |].
                 destruct Hh as [-> | [f ->]].
                 ++ exact (EncFInt _ _ _ n v m _ fsd u Hdep Hx Hact).
                 ++ apply (EncFIntF _ _ _ n v m _ fsd u f Hdep Hx Hact).
                    apply mem_embedFS, Lifting.mem_gatherF; exact Hd.
              -- exfalso; destruct q1 as [h1 u1].
                 destruct (famOf h1) as [[[n v] m] |] eqn:Ef.
                 ++ unfold famGoodOf in Ea; cbn [fst] in Ea; rewrite Ef in Ea.
                    rewrite (keptL_inter _ _ _ _ _ Ef Ea) in Hk;
                      discriminate Hk.
                 ++ unfold famGoodOf in Ea; cbn [fst] in Ea; rewrite Ef in Ea.
                    discriminate Ea.
              -- exfalso.
                 destruct q1 as [[nO | a b | n f w | a b c | a b c d
                                  | a b c d e] v];
                   try discriminate Ea.
                 destruct h; try discriminate Ea.
                 apply andb_true_iff in Ea; destruct Ea as [Ea _].
                 apply andb_true_iff in Ea; destruct Ea as [Ea _].
                 unfold keptL in Hk; cbn [fst isGoodGFP] in Hk.
                 rewrite Ea in Hk; discriminate Hk.
            * assert (Hng : isGoodGFP g I' q1 = false).
              { destruct q1 as [[nO | a b | n f w | a b c | a b c d
                                 | a b c d e] v];
                  try reflexivity.
                unfold keptL in Hk; cbn [fst] in Hk.
                apply negb_true_iff in Hk; exact Hk. }
              destruct (tgt g I' h ws) as [a [vs0 fs0]] eqn:Et.
              assert (Hdep : Wide.Feature.ParameterisedDependencyRel.In
                  (fromL g I' q1, (a, (vs0, fs0)))
                  (Wide.inst_depsF (lift g I'))).
              { apply depF_lift; right; apply mem_carF.
                exists q1, h, ws; split; [exact Hd |]; split; [exact Hq1 |].
                split; [exact Ea |]; split;
                  [exact Hng | rewrite Et; reflexivity].
              }
              destruct (Hcf _ _ H _ _ _ Hdep) as (x & Hx & (fs' & Hs & HS) & _).
              exact (tgt_sound _ _ _ _ _ _ _ _ _ Et Hx HS Hs).
          + pose proof (Hsupp _ _ _ H Hf) as Hsp.
            cbn [lift Wide.inst_support fst] in Hsp;
              apply mem_liftSupport in Hsp.
            destruct Hsp as (n' & w' & v' & E & Hq' & Hg).
            injection E as <- <-; change (Some (g v) = Some w) in Hgw.
            injection Hgw as Hgw.
            pose proof Hg as Hg'; apply gfpGood_spec in Hg'.
            destruct Hg' as (_ & _ & Hgv);
              destruct (Hgv _ Hq') as (Hw & _ & He).
            assert (w' = w) as -> by congruence.
            destruct (absorbed g I'
                        ((ReducedN.GranularFeaturePackage n f w, v), (h, ws)))
              eqn:Ea.
            * unfold absorbed in Ea; cbn beta iota in Ea.
              apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
              1: apply orb_true_iff in Ea; destruct Ea as [Ea | Ea].
              -- unfold famGoodOf in Ea.
                 destruct (famOf h) as [[[n0 v0] m] |] eqn:Ef;
                   [| discriminate Ea].
                 assert (Hfi : famIs h n0 v0 m = true)
                   by (apply famIs_spec; exact Ef).
                 pose proof Ea as Hgf; apply famGood_spec in Hgf.
                 destruct Hgf as (_ & _ & _ & Hin & _).
                 destruct
                   (allowed_gfp _ _ _ _ _ _ _ _ (Hin _ _ _ Hq' Hd Hfi) Hfi)
                   as [Eq Hh].
                 unfold gfp in Eq; injection Eq as -> -> ->.
                 set (fsd := embedFS (Lifting.gatherA (C.inst_deps I')
                                        (gfp g n0 f v0) n0 v0 f m ws)).
                 assert (Hdep : Wide.Feature.AdditionalDependencyRel.In
                     (((NW.Orig n0, VW.Orig v0), f),
                      (NW.Orig m, (VSW ws, fsd)))
                     (Wide.inst_depsA (lift g I'))).
                 { apply depA_lift; left; apply mem_recA.
                   exists n0, v0, f, m, ws.
                   split; [destruct Hh as [-> | [f' ->]];
                           [left | right; exists f']; exact Hd |].
                   split; [exact Ea | reflexivity]. }
                 destruct (Hca _ _ H _ Hf _ _ _ Hdep)
                   as (x & Hx & (fs' & Hs & HS) & Hpi).
                 apply mem_VSW in Hx; destruct Hx as (u & -> & Hu).
                 assert (Hact : Wide.Reduction.activeb Sx pi
                           (NW.Orig n0, VW.Orig v0) fsd (NW.Orig m) (VW.Orig u)
                           = true).
                 { apply Wide.Reduction.activeb_iff; split;
                     [exists fs; exact H |].
                   split; [exists fs'; auto | exact Hpi]. }
                 assert (Hx : Wide.VSet.In (VW.Orig u) (VSW ws))
                   by (apply mem_VSW; exists u; auto).
                 exists u; split; [exact Hu |].
                 destruct Hh as [-> | [f' ->]].
                 ++ exact (EncAInt _ _ _ n0 v0 f m _ fsd u Hdep Hx Hact).
                 ++ apply (EncAIntA _ _ _ n0 v0 f m _ fsd u f' Hdep Hx Hact).
                    apply mem_embedFS, Lifting.mem_gatherA; exact Hd.
              -- discriminate Ea.
              -- destruct h as [nO | n' w'' | a b c | a b c | a b c d
                               | a b c d e];
                   try discriminate Ea.
                 rewrite !andb_true_iff in Ea; destruct Ea as [[_ En] Ew].
                 apply NEqb.eqb_true_iff in En; apply GEqb.eqb_true_iff in Ew.
                 subst n' w''; specialize (He _ _ Hd); unfold gfpEdge in He.
                 rewrite !andb_true_iff in He; destruct He as [_ Hv].
                 exists v; split; [apply C.VSet.mem_spec; exact Hv |].
                 rewrite <- Hgw; exact (EncPkg (lift g I') _ _ _ _ _ H eq_refl).
            * destruct (tgt g I' h ws) as [a [vs0 fs0]] eqn:Et.
              assert (Hdep : Wide.Feature.AdditionalDependencyRel.In
                  (((NW.Orig n, VW.Orig v), f), (a, (vs0, fs0)))
                  (Wide.inst_depsA (lift g I'))).
              { apply depA_lift; right; apply mem_carA.
                exists n, f, w, v, h, ws; split; [exact Hd |].
                split; [exact Hq' |]; split; [exact Ea |].
                split; [exact Hg | rewrite Et; reflexivity]. }
              destruct (Hca _ _ H _ Hf _ _ _ Hdep)
                as (x & Hx & (fs' & Hs & HS) & _).
              exact (tgt_sound _ _ _ _ _ _ _ _ _ Et Hx HS Hs).
          + destruct (recDepF _ _ _ _ _ Hd') as (Hg & ws' & -> & _ & _).
            apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
            injection E as E1; subst u0.
            apply famGood_spec in Hg;
              destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
            assert (Hf : famIs (fst (ReducedN.Intermediate n v m, u)) n v m =
                    true)
              by (apply famIs_spec; reflexivity).
            specialize (Hp _ HqR Hf); apply pkgOK_Int in Hp.
            destruct Hp as [_ Hp]; specialize (Hp _ _ Hd).
            injection Hp as -> ->.
            apply Wide.Reduction.activeb_iff in Ha.
            destruct Ha as (_ & (fs' & _ & HS) & _).
            exists u; split; [apply mem_singVS; reflexivity |].
            exact (EncPkg (lift g I') _ _ _ _ _ HS eq_refl).
          + destruct (recDepF _ _ _ _ _ Hd') as (Hg & ws' & -> & _ & _).
            pose proof Hx as Hx0.
            apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
            injection E as E1; subst u0.
            apply famGood_spec in Hg;
              destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
            assert (Hfi : famIs (fst (ReducedN.IntermediateF n v m f, u)) n v m
                          = true) by (apply famIs_spec; reflexivity).
            specialize (Hp _ HqR Hfi); apply pkgOK_IntF in Hp.
            destruct Hp as (_ & _ & Hp & _); specialize (Hp _ _ Hd).
            pose proof Ha as Ha'; apply Wide.Reduction.activeb_iff in Ha.
            destruct Ha as (_ & (fs' & Hs & HS) & _).
            destruct Hp as [E | E]; injection E as -> ->;
              (exists u; split; [apply mem_singVS; reflexivity |]).
            * exact (EncFeat (lift g I') _ _ m u (g u) fs' f HS eq_refl
                       (Hs _ Hf)).
            * exact (EncFInt _ _ _ n v m _ _ u Hd' Hx0 Ha').
          + destruct (recDepA _ _ _ _ _ _ Hd') as
              (Hg & ws' & -> & _ & _).
            apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
            injection E as E1; subst u0.
            apply famGood_spec in Hg;
              destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
            assert (Hf : famIs (fst (ReducedN.Intermediate n v m, u)) n v m =
                    true)
              by (apply famIs_spec; reflexivity).
            specialize (Hp _ HqR Hf); apply pkgOK_Int in Hp.
            destruct Hp as [_ Hp]; specialize (Hp _ _ Hd).
            injection Hp as -> ->.
            apply Wide.Reduction.activeb_iff in Ha.
            destruct Ha as (_ & (fs' & _ & HS) & _).
            exists u; split; [apply mem_singVS; reflexivity |].
            exact (EncPkg (lift g I') _ _ _ _ _ HS eq_refl).
          + destruct (recDepA _ _ _ _ _ _ Hd') as
              (Hg & ws' & -> & _ & _).
            pose proof Hx as Hx0.
            apply mem_VSW in Hx; destruct Hx as (u0 & E & _).
            injection E as E1; subst u0.
            apply famGood_spec in Hg;
              destruct Hg as (_ & _ & _ & _ & _ & Hp & _).
            assert (Hfi :
                    famIs (fst (ReducedN.IntermediateA n v f m f', u)) n v m
                          = true) by (apply famIs_spec; reflexivity).
            specialize (Hp _ HqR Hfi); apply pkgOK_IntA in Hp.
            destruct Hp as (_ & _ & Hp & _); specialize (Hp _ _ Hd).
            pose proof Ha as Ha'; apply Wide.Reduction.activeb_iff in Ha.
            destruct Ha as (_ & (fs' & Hs & HS) & _).
            destruct Hp as [E | E]; injection E as -> ->;
              (exists u; split; [apply mem_singVS; reflexivity |]).
            * exact (EncFeat (lift g I') _ _ m u (g u) fs' f' HS eq_refl
                       (Hs _ Hf)).
            * exact (EncAInt _ _ _ n v f m _ _ u Hd' Hx0 Ha').
        - intros h u1 u2 H1 H2.
          apply mem_encodeW in H1, H2; cbn [fst snd] in H1, H2.
          destruct (enc_view _ _ _ HW H1)
            as [(fs1 & S1 & K1 & R1)
               | [(n1 & f1 & w1 & v1 & fs1 & E1 & S1 & F1 & G1 & R1)
               | (n1 & v1 & m1 & Ef1 & G1 & P1 & R1)]];
          destruct (enc_view _ _ _ HW H2)
            as [(fs2 & S2 & K2 & R2)
               | [(n2 & f2 & w2 & v2 & fs2 & E2 & S2 & F2 & G2 & R2)
               | (n2 & v2 & m2 & Ef2 & G2 & P2 & R2)]].
          + destruct (fromL_same h u1 u2 R1 R2) as
              (a & x1 & x2 & Ex1 & Ex2 & Eg & Ei).
            rewrite Ex1 in S1; rewrite Ex2 in S2; apply Ei.
            destruct (VW.eq_dec x1 x2) as [E | Ne]; [exact E | exfalso].
            exact (Hgran _ _ _ _ _ S1 S2 Ne Eg).
          + injection E2 as -> ->; unfold keptL in K1;
              cbn [fst isGoodGFP] in K1.
            rewrite G2 in K1; discriminate K1.
          + cbn [fst] in Ef2; rewrite (keptL_inter _ _ _ _ _ Ef2 G2) in K1.
            discriminate K1.
          + injection E1 as -> ->; unfold keptL in K2;
              cbn [fst isGoodGFP] in K2.
            rewrite G1 in K2; discriminate K2.
          + injection E1 as -> ->; injection E2 as <- <- <- <-.
            destruct (V.eq_dec v1 u2) as [E | Ne]; [exact E | exfalso].
            apply (Hgran _ _ _ _ _ S1 S2);
              [intro E; injection E as E; exact (Ne E) |].
            apply gfpGood_spec in G1; destruct G1 as (_ & _ & Hv).
            cbn [lift Wide.inst_gran granW].
            rewrite <- (proj1 (Hv _ R1)), <- (proj1 (Hv _ R2)); reflexivity.
          + injection E1 as -> ->; cbn [fst famOf] in Ef2; discriminate Ef2.
          + cbn [fst] in Ef1; rewrite (keptL_inter _ _ _ _ _ Ef1 G1) in K2.
            discriminate K2.
          + injection E2 as -> ->; cbn [fst famOf] in Ef1; discriminate Ef1.
          + cbn [fst] in Ef1, Ef2; rewrite Ef1 in Ef2.
            injection Ef2 as <- <- <-; cbn [snd] in P1, P2.
            pose proof (Hfun _ _ _ _ P1 P2) as E; injection E as E; exact E.
      Qed.

      Lemma mem_chosenAny : forall J S' p a vs e,
          Wide.ParentRel.In e (chosenAny J S' p a vs) <->
          exists x, e = ((a, x), p) /\ Wide.VSet.In x vs /\
            inDec J S' (a, x) = true.
      Proof.
        intros J S' p a vs e; unfold chosenAny; rewrite SOxp.mem_filterMap_if.
        split; intros (x & H1 & H2 & H3); exists x; auto.
      Qed.

      Lemma fromL_orig : forall q n x, fromL g I' q = (NW.Orig n, x) ->
          exists v, q = (ReducedN.GranularOrig n (g v), v) /\ x = VW.Orig v /\
            nameGood g I' n = true.
      Proof.
        intros [[nO | n0 w | a b c | a b c | a b c d | a b c d e] v] n x E;
          cbn [fromL fst] in E; try discriminate E.
        destruct (nameGood g I' n0) eqn:Eg; [| discriminate E].
        destruct (GEqb.eqb w (g v)) eqn:Ew; [| discriminate E].
        apply GEqb.eqb_true_iff in Ew; subst w.
        injection E as -> <-; exists v; auto.
      Qed.

      Lemma fromL_carried : forall q h x, fromL g I' q = (NW.Carried h, x) ->
          exists u, q = (h, u) /\ x = VW.Carried u.
      Proof.
        intros [[nO | n0 w | a b c | a b c | a b c d | a b c d e] v] h x E;
          cbn [fromL fst] in E;
          try (injection E as <- <-; exists v; auto).
        destruct (nameGood g I' n0 && GEqb.eqb w (g v)); [discriminate E |].
        injection E as <- <-; exists v; auto.
      Qed.

      Lemma fromL_go : forall n v, nameGood g I' n = true ->
          fromL g I' (go g n v) = (NW.Orig n, VW.Orig v).
      Proof.
        intros n v Hn; cbn [fromL go fst]; rewrite Hn, GEqb.eqb_refl.
        reflexivity.
      Qed.

      Lemma allowed_gfp_good : forall n v m n' f w v' h,
          allowedIn g I' n v m (ReducedN.GranularFeaturePackage n' f w, v') h
            = true -> famIs h n v m = true -> gfpGood g I' n f (g v) = true.
      Proof.
        intros n v m n' f w v' h Ha Hf; apply famIs_spec in Hf.
        destruct h as [nO | a b | a b c | a b c | a b c f0 | a b f0 c f''];
          cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
          unfold allowedIn in Ha.
        - apply orb_true_iff in Ha; destruct Ha as [Ha | Ha].
          + apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
          + cbn beta iota in Ha; apply andb_true_iff in Ha; exact (proj2 Ha).
        - apply pkEqb_true_iff in Ha; unfold go in Ha; discriminate Ha.
        - apply andb_true_iff in Ha; destruct Ha as [Ha Hg].
          apply pkEqb_true_iff in Ha; unfold gfp in Ha.
          injection Ha as -> -> -> ->; exact Hg.
      Qed.

      (* The core root's own feature packages are never recognised. *)
      Lemma root_carried : forall n w v f,
          C.inst_root I' = (ReducedN.GranularOrig n w, v) ->
          C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
            (C.inst_real I') ->
          gfpGood g I' n f w = false.
      Proof.
        intros n w v f Er Hq.
        destruct (gfpGood g I' n f w) eqn:Eg; [| reflexivity].
        apply gfpGood_spec in Eg; destruct Eg as (_ & [_ Ho] & _).
        destruct (Ho v Er Hq).
      Qed.

      (* The lift's parts by membership, for the lift definitions. *)
      Lemma keptL_iff : forall q, keptL g I' q = true <->
          famGoodOf g I' (fst q) = false /\ isGoodGFP g I' q = false.
      Proof.
        intros [[nO | n w | n f w | n v m | n v m f | n v f m f'] u];
          unfold keptL, isGoodGFP, famGoodOf; cbn [fst famOf];
          rewrite ?negb_true_iff; intuition.
      Qed.

      Lemma absorbed_kept : forall q h ws,
          absorbed g I' (q, (h, ws)) = false /\ isGoodGFP g I' q = false <->
          keptL g I' q = true /\ famGoodOf g I' h = false.
      Proof.
        intros [hq u] h ws; rewrite keptL_iff; unfold absorbed.
        rewrite !orb_false_iff; cbn [fst].
        destruct hq as [nO | n w | n f w | n v m | n v m f | n v f m f'];
          unfold isGoodGFP;
          [intuition | intuition | | intuition | intuition | intuition].
        cbn [famGoodOf famOf]; split.
        - intros [[[Hh _] _] Hg]; auto.
        - intros [[_ Hg] Hh]; split; [split; [split; [exact Hh | reflexivity] |]
                                      | exact Hg].
          destruct h; try reflexivity; rewrite Hg; reflexivity.
      Qed.

      (* The real packages: a recognised name's granular packages, read as
         originals, and every package the lift does not recognise, carried
         as it is. *)
      Lemma mem_lift_real : forall p,
          Wide.PackageSet.In p (Wide.inst_real (lift g I')) <->
          (exists n v, p = (NW.Orig n, VW.Orig v) /\
             C.PackageSet.In (ReducedN.GranularOrig n (g v), v)
               (C.inst_real I') /\
             nameGood g I' n = true) \/
          (exists h u, p = (NW.Carried h, VW.Carried u) /\
             C.PackageSet.In (h, u) (C.inst_real I') /\
             ((exists n, h = ReducedN.Orig n) \/
              (exists n w, h = ReducedN.GranularOrig n w /\
                 nameGood g I' n = false) \/
              (exists n f w, h = ReducedN.GranularFeaturePackage n f w /\
                 gfpGood g I' n f w = false) \/
              (exists n v m, famOf h = Some (n, v, m) /\
                 famGood g I' n v m = false))).
      Proof.
        intro p; cbn [lift Wide.inst_real]; rewrite mem_liftReal; split.
        - intros (q & Hq & Hk & ->); apply keptL_iff in Hk.
          destruct Hk as [Hf Hg].
          destruct q as [[nO | n w | n f w | n v m | n v m f | n v f m f'] u];
            cbn [fst famGoodOf famOf isGoodGFP] in Hf, Hg.
          + right; exists (ReducedN.Orig nO), u.
            split; [reflexivity | split; [exact Hq |]].
            left; exists nO; reflexivity.
          + destruct (nameGood g I' n) eqn:Eg.
            * destruct (fromL_real_go g I' n w u Eg Hq) as [Hw Ef].
              left; exists n, u; split; [exact Ef |]; subst w.
              split; assumption.
            * right; exists (ReducedN.GranularOrig n w), u.
              split; [cbn [fromL fst]; rewrite Eg; reflexivity |].
              split; [exact Hq |].
              right; left; exists n, w; auto.
          + right; exists (ReducedN.GranularFeaturePackage n f w), u.
            split; [reflexivity | split; [exact Hq |]].
            right; right; left; exists n, f, w; auto.
          + right; exists (ReducedN.Intermediate n v m), u.
            split; [reflexivity | split; [exact Hq |]].
            right; right; right; exists n, v, m; auto.
          + right; exists (ReducedN.IntermediateF n v m f), u.
            split; [reflexivity | split; [exact Hq |]].
            right; right; right; exists n, v, m; auto.
          + right; exists (ReducedN.IntermediateA n v f m f'), u.
            split; [reflexivity | split; [exact Hq |]].
            right; right; right; exists n, v, m; auto.
        - intros [(n & v & -> & Hq & Eg) | (h & u & -> & Hq & Hc)].
          + exists (ReducedN.GranularOrig n (g v), v); split; [exact Hq |].
            split; [reflexivity |].
            cbn [fromL fst]; rewrite Eg, GEqb.eqb_refl; reflexivity.
          + exists (h, u); split; [exact Hq |].
            destruct Hc as [(n & ->) | [(n & w & -> & Eg)
                                      | [(n & f & w & -> & Eg)
                                      | (n & v & m & Ef & Eg)]]].
            * split; reflexivity.
            * split; [reflexivity |].
              cbn [fromL fst]; rewrite Eg; reflexivity.
            * split; [| reflexivity].
              apply keptL_iff; cbn [fst famGoodOf famOf isGoodGFP].
              split; [reflexivity | exact Eg].
            * split; [| destruct h; try discriminate Ef; reflexivity].
              apply keptL_iff; cbn [fst]; unfold famGoodOf; rewrite Ef.
              split; [exact Eg |].
              destruct h; try discriminate Ef; reflexivity.
      Qed.

      (* The parameterised dependencies: an original's dependency read off
         a recognised intermediate, and every edge from a package the lift
         keeps into no recognised intermediate, carried. *)
      Lemma mem_lift_depsF : forall d,
          Wide.Feature.ParameterisedDependencyRel.In d
            (Wide.inst_depsF (lift g I')) <->
          (exists n v m ws fs,
             (C.DependencyRel.In (go g n v, (ReducedN.Intermediate n v m, ws))
                (C.inst_deps I') \/
              exists f, C.DependencyRel.In
                (go g n v, (ReducedN.IntermediateF n v m f, ws))
                (C.inst_deps I')) /\
             famGood g I' n v m = true /\
             (forall f, Wide.Feature.FSet.In f fs <->
                C.DependencyRel.In
                  (go g n v, (ReducedN.IntermediateF n v m f, ws))
                  (C.inst_deps I')) /\
             d = ((NW.Orig n, VW.Orig v), (NW.Orig m, (VSW ws, fs)))) \/
          (exists q h ws, C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
             C.PackageSet.In q (C.inst_real I') /\ keptL g I' q = true /\
             famGoodOf g I' h = false /\ d = (fromL g I' q, tgt g I' h ws)).
      Proof.
        intro d; rewrite depF_lift, (mem_recF g I'), (mem_carF g I').
        split.
        - intros [(n & v & m & ws & Hd & Eg & ->)
                 | (q & h & ws & Hd & Hq & Ha & Hg & ->)].
          + left; exists n, v, m, ws,
              (embedFS (Lifting.gatherF (C.inst_deps I') (go g n v) n v m ws)).
            split; [exact Hd | split; [exact Eg | split; [| reflexivity]]].
            intro f; rewrite mem_embedFS, Lifting.mem_gatherF; reflexivity.
          + right; exists q, h, ws.
            destruct (proj1 (absorbed_kept q h ws) (conj Ha Hg)) as [Hk Hh].
            repeat split; assumption.
        - intros [(n & v & m & ws & fs & Hd & Eg & Hfs & ->)
                 | (q & h & ws & Hd & Hq & Hk & Hh & ->)].
          + left; exists n, v, m, ws; split; [exact Hd | split; [exact Eg |]].
            do 4 f_equal; apply Wide.Feature.FSet.ext; intro f.
            rewrite Hfs, mem_embedFS, Lifting.mem_gatherF; reflexivity.
          + right; exists q, h, ws.
            destruct (proj2 (absorbed_kept q h ws) (conj Hk Hh)) as [Ha Hg].
            repeat split; assumption.
      Qed.

      (* The additional dependencies: a feature's dependency read off a
         recognised intermediate, and a recognised feature package's edge
         into an intermediate it does not recognise, carried. *)
      Lemma mem_lift_depsA : forall d,
          Wide.Feature.AdditionalDependencyRel.In d
            (Wide.inst_depsA (lift g I')) <->
          (exists n v f m ws fs,
             (C.DependencyRel.In
              (gfp g n f v, (ReducedN.Intermediate n v m, ws))
                (C.inst_deps I') \/
              exists f', C.DependencyRel.In
                (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws))
                (C.inst_deps I')) /\
             famGood g I' n v m = true /\
             (forall f', Wide.Feature.FSet.In f' fs <->
                C.DependencyRel.In
                  (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws))
                  (C.inst_deps I')) /\
             d = (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (VSW ws, fs)))) \/
          (exists n f w v h ws,
             C.DependencyRel.In
               ((ReducedN.GranularFeaturePackage n f w, v), (h, ws))
               (C.inst_deps I') /\
             C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v)
               (C.inst_real I') /\
             gfpGood g I' n f w = true /\ isInter h = true /\
             famGoodOf g I' h = false /\
             d = (((NW.Orig n, VW.Orig v), f),
                  (NW.Carried h, (carriedV ws, Wide.Feature.FSet.empty)))).
      Proof.
        intro d; rewrite depA_lift, (mem_recA g I'), (mem_carA g I'); split.
        - intros [(n & v & f & m & ws & Hd & Eg & ->)
                 | (n & f & w & v & h & ws & Hd & Hq & Ha & Hg & ->)].
          + left; exists n, v, f, m, ws,
              (embedFS (Lifting.gatherA (C.inst_deps I') (gfp g n f v)
                          n v f m ws)).
            split; [exact Hd | split; [exact Eg | split; [| reflexivity]]].
            intro f'; rewrite mem_embedFS, Lifting.mem_gatherA; reflexivity.
          + right; pose proof (carA_inter g I' n f w v h ws Hq Hd Ha Hg) as Hi.
            exists n, f, w, v, h, ws.
            split; [exact Hd | split; [exact Hq | split; [exact Hg |]]].
            split; [exact Hi |].
            split; [| rewrite (tgt_inter g I' h ws Hi); reflexivity].
            unfold absorbed in Ha; rewrite !orb_false_iff in Ha.
            exact (proj1 (proj1 Ha)).
        - intros [(n & v & f & m & ws & fs & Hd & Eg & Hfs & ->)
                 | (n & f & w & v & h & ws & Hd & Hq & Hg & Hi & Hh & ->)].
          + left; exists n, v, f, m, ws.
            split; [exact Hd | split; [exact Eg |]].
            do 4 f_equal; apply Wide.Feature.FSet.ext; intro f'.
            rewrite Hfs, mem_embedFS, Lifting.mem_gatherA; reflexivity.
          + right; exists n, f, w, v, h, ws.
            split; [exact Hd | split; [exact Hq |]].
            split; [| split; [exact Hg |]].
            * unfold absorbed; rewrite Hh.
              destruct h; try discriminate Hi; reflexivity.
            * rewrite (tgt_inter g I' h ws Hi); reflexivity.
      Qed.

      Section Complete.
        Variable S' : C.PackageSet.t.
        Hypothesis HS' : C.IsResolution I' S'.

        Lemma S'_real : forall q, C.PackageSet.In q S' ->
            C.PackageSet.In q (C.inst_real I').
        Proof. intros q Hq; destruct HS' as [Hs _ _ _]; exact (Hs _ Hq). Qed.

        Lemma S'_dep : forall q h ws, C.PackageSet.In q S' ->
            C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
            exists u, C.VSet.In u ws /\ C.PackageSet.In (h, u) S'.
        Proof.
          intros q h ws Hq Hd; destruct HS' as [_ _ Hdep _].
          exact (Hdep _ Hq _ _ Hd).
        Qed.

        Lemma S'_single : forall q h u, C.PackageSet.In q S' ->
            C.DependencyRel.In (q, (h, singVS u)) (C.inst_deps I') ->
            C.PackageSet.In (h, u) S'.
        Proof.
          intros q h u Hq Hd; destruct (S'_dep _ _ _ Hq Hd) as [u' [Hu H]].
          apply mem_singVS in Hu; subst u'; exact H.
        Qed.

        Lemma S'_uniq : forall h u u', C.PackageSet.In (h, u) S' ->
            C.PackageSet.In (h, u') S' -> u = u'.
        Proof.
          intros h u u' H1 H2; destruct HS' as [_ _ _ Hu].
          exact (Hu _ _ _ H1 H2).
        Qed.

        Lemma dec_in : forall q, C.PackageSet.In q S' -> keptL g I' q = true ->
            Wide.Feature.FeaturedSet.In (fromL g I' q,
              featsDec (lift g I') q S') (decSet (lift g I') S').
        Proof.
          intros q Hq Hk; apply mem_decSet; exists q; split; [exact Hq |].
          rewrite kept_lift, fromCore_lift by exact (S'_real _ Hq).
          auto.
        Qed.

        Lemma dec_inv : forall p fs,
            Wide.Feature.FeaturedSet.In (p, fs) (decSet (lift g I') S') ->
            exists q, C.PackageSet.In q S' /\ keptL g I' q = true /\
              p = fromL g I' q /\ fs = featsDec (lift g I') q S'.
        Proof.
          intros p fs H; apply mem_decSet in H.
          destruct H as (q & Hq & Hk & -> & ->); exists q.
          rewrite kept_lift, fromCore_lift in * by exact (S'_real _ Hq).
          auto.
        Qed.

        Lemma dec_in' : forall q p, C.PackageSet.In q S' ->
            keptL g I' q = true -> fromL g I' q = p ->
            Wide.Feature.FeaturedSet.In (p, featsDec (lift g I') q S')
              (decSet (lift g I') S').
        Proof. intros q p Hq Hk <-; exact (dec_in _ Hq Hk). Qed.

        Lemma inDec_lift : forall p, inDec (lift g I') S' p = true <->
            exists q, C.PackageSet.In q S' /\ keptL g I' q = true /\
              p = fromL g I' q.
        Proof.
          intro p; unfold inDec; split.
          - destruct (toCore (lift g I') p) as [q |] eqn:Et; [| discriminate].
            intro H; apply andb_true_iff in H; destruct H as [H Hk].
            apply andb_true_iff in H; destruct H as [Hm He].
            apply C.PackageSet.mem_spec in Hm; apply WPEqb.eqb_true_iff in He.
            rewrite kept_lift, fromCore_lift in * by exact (S'_real _ Hm).
            exists q; auto.
          - intros (q & Hq & Hk & ->); rewrite toCore_fromL.
            rewrite kept_lift, fromCore_lift by exact (S'_real _ Hq).
            rewrite (proj2 (C.PackageSet.mem_spec _ _) Hq), WPEqb.eqb_refl, Hk.
            reflexivity.
        Qed.

        Lemma inDec_dec : forall p, inDec (lift g I') S' p = true ->
            exists fs, Wide.Feature.FeaturedSet.In (p, fs)
                         (decSet (lift g I') S').
        Proof.
          intros p H; apply inDec_lift in H; destruct H as (q & Hq & Hk & ->).
          eexists; exact (dec_in _ Hq Hk).
        Qed.

        Lemma featsDec_go : forall n w v f,
            C.PackageSet.In (ReducedN.GranularOrig n w, v) S' ->
            nameGood g I' n = true ->
            Wide.Feature.FSet.In f
              (featsDec (lift g I') (ReducedN.GranularOrig n w, v) S') <->
            C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v) S' /\
            gfpGood g I' n f w = true.
        Proof.
          intros n w v f Hq Hn; unfold featsDec; cbn beta iota; unfold origAt.
          destruct (fromL_real_go g I' n w v Hn (S'_real _ Hq)) as [Hw _].
          replace (atGran (lift g I') v w) with (GEqb.eqb w (g v))
            by reflexivity.
          rewrite (proj2 (recName_lift n)
                     (conj Hn (ex_intro _ w (ex_intro _ v (S'_real _ Hq))))).
          rewrite Hw, GEqb.eqb_refl; cbn [andb].
          rewrite mem_featsW, recGFP_lift; split.
          - intros [H1 [_ H2]]; auto.
          - intros [H1 H2]; split; [exact H1 |]; split;
              [exact (S'_real _ H1) |].
            exact H2.
        Qed.

        (* The version an intermediate of a recognised family picks, with
           its feature intermediates and their targets. *)
        Lemma choiceF : forall n v m h ws,
            famGood g I' n v m = true ->
            C.PackageSet.In (go g n v) S' ->
            C.DependencyRel.In (go g n v, (h, ws)) (C.inst_deps I') ->
            (h = ReducedN.Intermediate n v m \/
             exists f, h = ReducedN.IntermediateF n v m f) ->
            exists u, C.VSet.In u ws /\
              C.PackageSet.In (ReducedN.Intermediate n v m, u) S' /\
              C.PackageSet.In (ReducedN.GranularOrig m (g u), u) S' /\
              forall f, C.DependencyRel.In
                (go g n v, (ReducedN.IntermediateF n v m f, ws))
                  (C.inst_deps I') ->
                C.PackageSet.In (ReducedN.GranularFeaturePackage m f (g u), u)
                  S'
                /\ gfpGood g I' m f (g u) = true.
        Proof.
          intros n v m h ws Hg Hq Hd Hh.
          pose proof Hg as Hg'; apply famGood_spec in Hg'.
          destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
          assert (HF : forall f u, C.PackageSet.In
                      (ReducedN.IntermediateF n v m f, u) S' ->
                    C.PackageSet.In (ReducedN.Intermediate n v m, u) S' /\
                    C.PackageSet.In
                      (ReducedN.GranularFeaturePackage m f (g u), u)
                      S' /\ gfpGood g I' m f (g u) = true).
          { intros f u Hu.
            assert (Hf : famIs (fst (ReducedN.IntermediateF n v m f, u)) n v m
                         = true) by (apply famIs_spec; reflexivity).
            pose proof (Hp _ (S'_real _ Hu) Hf) as Hk; apply pkgOK_IntF in Hk.
            destruct Hk as (H5 & H6 & _ & Hgf & _).
            split; [exact (S'_single _ _ _ Hu H6) |].
            split; [exact (S'_single _ _ _ Hu H5) | exact Hgf]. }
          assert (Hu0 : exists u, C.VSet.In u ws /\
                    C.PackageSet.In (ReducedN.Intermediate n v m, u) S').
          { destruct (S'_dep _ _ _ Hq Hd) as [u [Hu Hh']].
            destruct Hh as [-> | [f ->]]; exists u; split; auto.
            exact (proj1 (HF _ _ Hh')). }
          destruct Hu0 as [u [Hu Hi]]; exists u; split; [exact Hu |].
          split; [exact Hi |]; split.
          - assert (Hf : famIs (fst (ReducedN.Intermediate n v m, u)) n v m =
                    true)
              by (apply famIs_spec; reflexivity).
            pose proof (Hp _ (S'_real _ Hi) Hf) as Hk; apply pkgOK_Int in Hk.
            exact (S'_single _ _ _ Hi (proj1 Hk)).
          - intros f Hdf; destruct (S'_dep _ _ _ Hq Hdf) as [u1 [_ Hu1]].
            destruct (HF _ _ Hu1) as (Hi1 & HG & Hgf).
            rewrite <- (S'_uniq _ _ _ Hi Hi1) in HG, Hgf; auto.
        Qed.

        Lemma choiceA : forall n v f m h ws,
            famGood g I' n v m = true ->
            C.PackageSet.In (gfp g n f v) S' ->
            C.DependencyRel.In (gfp g n f v, (h, ws)) (C.inst_deps I') ->
            (h = ReducedN.Intermediate n v m \/
             exists f', h = ReducedN.IntermediateA n v f m f') ->
            exists u, C.VSet.In u ws /\
              C.PackageSet.In (ReducedN.Intermediate n v m, u) S' /\
              C.PackageSet.In (ReducedN.GranularOrig m (g u), u) S' /\
              forall f', C.DependencyRel.In
                (gfp g n f v, (ReducedN.IntermediateA n v f m f', ws))
                (C.inst_deps I') ->
                C.PackageSet.In (ReducedN.GranularFeaturePackage m f' (g u), u)
                  S'
                /\ gfpGood g I' m f' (g u) = true.
        Proof.
          intros n v f m h ws Hg Hq Hd Hh.
          pose proof Hg as Hg'; apply famGood_spec in Hg'.
          destruct Hg' as (_ & _ & _ & _ & _ & Hp & _).
          assert (HF : forall f' u, C.PackageSet.In
                      (ReducedN.IntermediateA n v f m f', u) S' ->
                    C.PackageSet.In (ReducedN.Intermediate n v m, u) S' /\
                    C.PackageSet.In
                      (ReducedN.GranularFeaturePackage m f' (g u), u)
                      S' /\ gfpGood g I' m f' (g u) = true).
          { intros f' u Hu.
            assert (Hf :
                    famIs (fst (ReducedN.IntermediateA n v f m f', u)) n v m
                         = true) by (apply famIs_spec; reflexivity).
            pose proof (Hp _ (S'_real _ Hu) Hf) as Hk; apply pkgOK_IntA in Hk.
            destruct Hk as (H10 & H11 & _ & Hgf & _).
            split; [exact (S'_single _ _ _ Hu H11) |].
            split; [exact (S'_single _ _ _ Hu H10) | exact Hgf]. }
          assert (Hu0 : exists u, C.VSet.In u ws /\
                    C.PackageSet.In (ReducedN.Intermediate n v m, u) S').
          { destruct (S'_dep _ _ _ Hq Hd) as [u [Hu Hh']].
            destruct Hh as [-> | [f' ->]]; exists u; split; auto.
            exact (proj1 (HF _ _ Hh')). }
          destruct Hu0 as [u [Hu Hi]]; exists u; split; [exact Hu |].
          split; [exact Hi |]; split.
          - assert (Hf : famIs (fst (ReducedN.Intermediate n v m, u)) n v m =
                    true)
              by (apply famIs_spec; reflexivity).
            pose proof (Hp _ (S'_real _ Hi) Hf) as Hk; apply pkgOK_Int in Hk.
            exact (S'_single _ _ _ Hi (proj1 Hk)).
          - intros f' Hdf; destruct (S'_dep _ _ _ Hq Hdf) as [u1 [_ Hu1]].
            destruct (HF _ _ Hu1) as (Hi1 & HG & Hgf).
            rewrite <- (S'_uniq _ _ _ Hi Hi1) in HG, Hgf; auto.
        Qed.

        (* A carried edge's target is chosen in the decoded set. *)
        Lemma tgt_complete : forall h ws u a vs0 fs0,
            C.PackageSet.In (h, u) S' -> C.VSet.In u ws ->
            famGoodOf g I' h = false ->
            tgt g I' h ws = (a, (vs0, fs0)) ->
            exists x, Wide.VSet.In x vs0 /\
              (exists fs', Wide.Feature.FSet.Subset fs0 fs' /\
                 Wide.Feature.FeaturedSet.In ((a, x), fs')
                   (decSet (lift g I') S')) /\
              inDec (lift g I') S' (a, x) = true.
        Proof.
          intros h ws u a vs0 fs0 Hh Hu Hf Et.
          assert (Hc : keptL g I' (h, u) = true ->
                    fromL g I' (h, u) = (NW.Carried h, VW.Carried u) ->
                    tgt g I' h ws =
                      (NW.Carried h, (carriedV ws, Wide.Feature.FSet.empty)) ->
                    exists x, Wide.VSet.In x vs0 /\
                      (exists fs', Wide.Feature.FSet.Subset fs0 fs' /\
                         Wide.Feature.FeaturedSet.In ((a, x), fs')
                           (decSet (lift g I') S')) /\
                      inDec (lift g I') S' (a, x) = true).
          { intros Hk Ef E; rewrite E in Et; injection Et as <- <- <-.
            exists (VW.Carried u);
              split; [apply mem_carriedV; exists u; auto |].
            split; [eexists; split; [apply Wide.Feature.FSet.empty_subset |];
                    exact (dec_in' _ _ Hh Hk Ef) |].
            apply inDec_lift; exists (h, u); split; [exact Hh |].
            split; [exact Hk | symmetry; exact Ef]. }
          destruct h as [nO | m w | m f w | a1 b c | a1 b c d | a1 b c d e];
            try (apply Hc; [unfold keptL; cbn [fst]; rewrite ?Hf; reflexivity
                           | reflexivity | reflexivity]);
            cbn [tgt] in Et.
          - destruct (nameGood g I' m) eqn:Eg; injection Et as <- <- <-.
            + destruct (fromL_real_go g I' m w u Eg (S'_real _ Hh))
                as [Hw Ef].
              exists (VW.Orig u); split;
                [apply mem_VW1; exists u; split; [reflexivity |];
                 split; [symmetry; exact Hw | exact Hu] |].
              split; [eexists; split;
                [apply Wide.Feature.FSet.empty_subset |] |].
              * exact (dec_in' _ _ Hh eq_refl Ef).
              * apply inDec_lift; exists (ReducedN.GranularOrig m w, u).
                split; [exact Hh | split; [reflexivity | symmetry; exact Ef]].
            + assert (Ef : fromL g I' (ReducedN.GranularOrig m w, u) =
                           (NW.Carried (ReducedN.GranularOrig m w),
                            VW.Carried u))
                by (cbn [fromL fst]; rewrite Eg; reflexivity).
              exists (VW.Carried u);
                split; [apply mem_carriedV; exists u; auto |].
              split; [eexists; split;
                [apply Wide.Feature.FSet.empty_subset |] |].
              * exact (dec_in' _ _ Hh eq_refl Ef).
              * apply inDec_lift; exists (ReducedN.GranularOrig m w, u).
                split; [exact Hh | split; [reflexivity | symmetry; exact Ef]].
          - destruct (gfpGood g I' m f w) eqn:Eg; injection Et as <- <- <-.
            + pose proof Eg as Eg'; apply gfpGood_spec in Eg'.
              destruct Eg' as (Hn & _ & Hv).
              destruct (Hv _ (S'_real _ Hh)) as (Hw & H1 & _).
              pose proof (S'_single _ _ _ Hh H1) as Ho.
              assert (Hn' : nameGood g I' m = true)
                by (apply nameGood_spec; exact Hn).
              destruct (fromL_real_go g I' m w u Hn' (S'_real _ Ho))
                as [_ Ef].
              exists (VW.Orig u); split;
                [apply mem_VW1; exists u; split; [reflexivity |];
                 split; [symmetry; exact Hw | exact Hu] |].
              split.
              * eexists; split; [| exact (dec_in' _ _ Ho eq_refl Ef)].
                intros f' Hf'; apply Wide.Feature.FSet.singleton_spec in Hf'.
                subst f'; apply featsDec_go; auto.
              * apply inDec_lift; exists (ReducedN.GranularOrig m w, u).
                split; [exact Ho | split; [reflexivity | symmetry; exact Ef]].
            + exists (VW.Carried u);
                split; [apply mem_carriedV; exists u; auto |].
              assert (Hk : keptL g I' (ReducedN.GranularFeaturePackage m f w, u)
                           = true) by (unfold keptL; cbn [fst isGoodGFP];
                                       rewrite Eg; reflexivity).
              split.
              * eexists; split; [apply Wide.Feature.FSet.empty_subset |].
                exact (dec_in _ Hh Hk).
              * apply inDec_lift;
                exists (ReducedN.GranularFeaturePackage m f w, u).
                auto.
        Qed.

        Lemma carF_orig : forall q h ws, C.PackageSet.In q (C.inst_real I') ->
            C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') ->
            OrigDep (fromL g I' q) (fst (tgt g I' h ws)) = false.
        Proof.
          intros q h ws Hq Hd.
          destruct (fromL g I' q) as [[n | h0] [x0 | x0]] eqn:Ef;
            try reflexivity.
          rewrite (tgt_inter g I' _ ws
            (carF_orig_inter g I' _ _ _ _ _ Hq Hd Ef)).
          reflexivity.
        Qed.

        Lemma absorbed_tgt : forall q h ws,
            absorbed g I' (q, (h, ws)) = false -> famGoodOf g I' h = false.
        Proof.
          intros q h ws Ha; unfold absorbed in Ha; cbn beta iota in Ha.
          apply orb_false_iff in Ha; destruct Ha as [Ha _].
          apply orb_false_iff in Ha; exact (proj1 Ha).
        Qed.

        (* An entry of the decoded parent relation: the reduction's, through
           an intermediate, or a carried edge's. *)
        Lemma entry_view : forall a x p,
            Wide.ParentRel.In ((a, x), p) (decPi (lift g I') S') ->
            (exists n v m u, a = NW.Orig m /\ p = (NW.Orig n, VW.Orig v) /\
               x = VW.Orig u /\ famGood g I' n v m = true /\
               C.PackageSet.In (ReducedN.Intermediate n v m, u) S' /\
               C.PackageSet.In (ReducedN.GranularOrig n (g v), v) S') \/
            (OrigDep p a = false /\
             inDec (lift g I') S' p = true /\
             inDec (lift g I') S' (a, x) = true /\
             forall m, a = NW.Orig m -> exists q h ws w u,
               C.PackageSet.In q (C.inst_real I') /\
               C.DependencyRel.In (q, (h, ws)) (C.inst_deps I') /\
               p = fromL g I' q /\ granOf m h = Some w /\ x = VW.Orig u /\
               g u = w /\ nameGood g I' m = true).
        Proof.
          intros a x p H; apply mem_decPi in H.
          destruct H as [(n & v & w & m & vs & fs & Hd & Eg & Hgo & He)
                       | [(p' & a' & vs & fs & Hd & Ho & Hp & He)
                       | [(n & v & w & f & m & vs & fs & Hd & Eg & Hgfp & He)
                       | (p' & f & a' & vs & fs & Hd & Ho & Hp & He)]]].
          - left; destruct (recDepF _ _ _ _ _ Hd) as (Hg & ws & -> & _).
            change (Some (g v) = Some w) in Eg; injection Eg as Eg; subst w.
            apply mem_chosenInt in He; destruct He as (u & E & Hx & Hi).
            injection E as -> -> ->.
            exists n, v, m, u; auto 7.
          - right; apply mem_chosenAny in He;
              destruct He as (x0 & E & Hx & Hin).
            injection E as -> -> ->; split; [exact Ho |]; split; [exact Hp |].
            split; [exact Hin |]; intros m ->.
            apply depF_lift in Hd; destruct Hd as [Hd | Hd].
            + apply mem_recF in Hd;
                destruct Hd as (n & v & m' & ws & _ & _ & E).
              injection E as -> -> _ _; discriminate Ho.
            + apply mem_carF in Hd.
              destruct Hd as (q & h & ws & Hd & Hq & _ & _ & E).
              injection E as Ep Et; exists q, h, ws.
              destruct h as [nO | m' w | m' f w | a1 b c | a1 b c d
                             | a1 b c d e];
                cbn [tgt] in Et.
              * discriminate Et.
              * destruct (nameGood g I' m') eqn:Eg; [| discriminate Et].
                injection Et as <- -> _; apply mem_VW1 in Hx.
                destruct Hx as (u & -> & Hgu & _); exists w, u.
                cbn [granOf]; rewrite NEqb.eqb_refl; auto 7.
              * destruct (gfpGood g I' m' f w) eqn:Eg; [| discriminate Et].
                injection Et as <- -> _; apply mem_VW1 in Hx.
                destruct Hx as (u & -> & Hgu & _); exists w, u.
                cbn [granOf]; rewrite NEqb.eqb_refl.
                apply gfpGood_spec in Eg; destruct Eg as (Hn & _).
                apply nameGood_spec in Hn; auto 7.
              * discriminate Et.
              * discriminate Et.
              * discriminate Et.
          - left.
            destruct (recDepA _ _ _ _ _ _ Hd) as (Hg & ws & -> & _ & Hk).
            change (Some (g v) = Some w) in Eg; injection Eg as Eg; subst w.
            apply mem_chosenInt in He; destruct He as (u & E & Hx & Hi).
            injection E as -> -> ->.
            exists n, v, m, u; split; [reflexivity |]; split; [reflexivity |].
            split; [reflexivity |]; split; [exact Hg |]; split; [exact Hi |].
            pose proof Hg as Hg'; apply famGood_spec in Hg'.
            destruct Hg' as (_ & _ & _ & Hin & _).
            assert (Hgg : gfpGood g I' n f (g v) = true).
            { destruct Hk as [Hk | [f' Hk]].
              - apply (allowed_gfp_good n v m n f (g v) v
                         (ReducedN.Intermediate n v m));
                  [apply (Hin _ _ ws (S'_real _ Hgfp) Hk) |];
                  apply famIs_spec; reflexivity.
              - apply (allowed_gfp_good n v m n f (g v) v
                         (ReducedN.IntermediateA n v f m f'));
                  [apply (Hin _ _ ws (S'_real _ Hgfp) Hk) |];
                  apply famIs_spec; reflexivity. }
            apply gfpGood_spec in Hgg; destruct Hgg as (_ & _ & Hv).
            destruct (Hv _ (S'_real _ Hgfp)) as (_ & H1 & _).
            exact (S'_single _ _ _ Hgfp H1).
          - right; apply mem_chosenAny in He;
              destruct He as (x0 & E & Hx & Hin).
            injection E as -> -> ->; split; [exact Ho |].
            split; [unfold hasFeat in Hp; apply andb_true_iff in Hp;
                    exact (proj1 Hp) |].
            split; [exact Hin |]; intros m ->.
            apply depA_lift in Hd; destruct Hd as [Hd | Hd].
            + apply mem_recA in Hd.
              destruct Hd as (n & v & f' & m' & ws & _ & _ & E).
              injection E as -> -> _ _ _; discriminate Ho.
            + apply mem_carA in Hd.
              destruct Hd as (n & f' & w & v & h & ws & Hd & Hq & Ha & Hg & E).
              pose proof (carA_inter g I' _ _ _ _ _ _ Hq Hd Ha Hg) as Hi.
              rewrite (tgt_inter g I' _ ws Hi) in E; discriminate E.
        Qed.

        Lemma root_kept : keptL g I' (C.inst_root I') = true.
        Proof.
          destruct (C.inst_root I') as [h u] eqn:Er.
          destruct h as [nO | n w | n f w | a b c | a b c d | a b c d e];
            unfold keptL; cbn [fst]; try reflexivity.
          1: { cbn [isGoodGFP]; destruct (gfpGood g I' n f w) eqn:Eg;
                 [| reflexivity].
               apply gfpGood_spec in Eg; destruct Eg as (_ & [Hnr _] & _).
               destruct (Hnr u Er). }
          all: cbn [famGoodOf famOf].
          all: match goal with
                 | |- negb (famGood g I' ?n ?v ?m) = true =>
                     destruct (famGood g I' n v m) eqn:Eg; [| reflexivity];
                     apply famGood_spec in Eg;
                     destruct Eg as (_ & _ & _ & _ & _ & _ & Hr);
                     rewrite Er in Hr; cbn [fst] in Hr;
                     match type of Hr with
                     | famIs ?h _ _ _ = false =>
                         rewrite (proj2 (famIs_spec h n v m) eq_refl) in Hr
                     end; discriminate Hr
                 end.
        Qed.

        Theorem decode_complete :
            W.IsResolution (lift g I')
              (decodeW (lift g I') S').
        Proof.
          unfold decodeW, W.IsResolution; cbn [fst snd].
          constructor.
          - intros p fs Hp; apply dec_inv in Hp.
            destruct Hp as (q & Hq & Hk & -> & _).
            cbn [lift Wide.inst_real fst]; apply mem_liftReal.
            exists q; split; [exact (S'_real _ Hq) | auto].
          - cbn [lift Wide.inst_root fst].
            assert (Hr : C.PackageSet.In (C.inst_root I') S')
              by (destruct HS' as [_ H _ _]; exact H).
            assert (Hf : featsDec (lift g I') (C.inst_root I') S' =
                         Wide.Feature.FSet.empty).
            { destruct (C.inst_root I') as [h u] eqn:Er.
              destruct h as [nO | n w | n f w | a b c | a b c d | a b c d e];
                try reflexivity.
              unfold featsDec; destruct (origAt (lift g I') n w u);
                [| reflexivity].
              apply Wide.Feature.FSet.ext; intro f; split; intro H;
                [| destruct (Wide.Feature.FSet.empty_spec H)].
              exfalso; apply mem_featsW in H; destruct H as [H Hrg].
              apply recGFP_lift in Hrg; destruct Hrg as [Hq Hgg].
              pose proof (root_carried n w u f Er Hq) as Hb; cbn [fst] in Hb.
              rewrite Hb in Hgg; discriminate Hgg. }
            rewrite <- Hf; exact (dec_in _ Hr root_kept).
          - split.
            + intros p fs_p Hp a vs fs Hd; apply dec_inv in Hp.
              destruct Hp as (q0 & Hq0 & Hk0 & -> & ->).
              apply depF_lift in Hd; destruct Hd as [Hd | Hd].
              * apply mem_recF in Hd.
                destruct Hd as (n & v & m & ws & Hkey & Hg & E).
                injection E as Ep -> -> ->.
                pose proof Hg as Hg'; apply famGood_spec in Hg'.
                destruct Hg' as (Hn & Hm & _).
                apply nameGood_spec in Hn; apply nameGood_spec in Hm.
                rewrite <- (fromL_go n v Hn) in Ep; apply fromL_inj in Ep.
                subst q0; rewrite (fromL_go n v Hn).
                assert (Hc : exists u, C.VSet.In u ws /\
                    C.PackageSet.In (ReducedN.Intermediate n v m, u) S' /\
                    C.PackageSet.In (ReducedN.GranularOrig m (g u), u) S' /\
                    forall f, C.DependencyRel.In
                      (go g n v, (ReducedN.IntermediateF n v m f, ws))
                      (C.inst_deps I') ->
                    C.PackageSet.In
                      (ReducedN.GranularFeaturePackage m f (g u), u)
                      S' /\ gfpGood g I' m f (g u) = true)
                  by (destruct Hkey as [Hk | [f Hk]];
                      [exact (choiceF _ _ _ _ _ Hg Hq0 Hk (or_introl eq_refl))
                      | exact (choiceF _ _ _ _ _ Hg Hq0 Hk
                                 (or_intror (ex_intro _ f eq_refl)))]).
                destruct Hc as (u & Hu & Hi & Ho & Hfeat).
                exists (VW.Orig u); split; [apply mem_VSW; exists u; auto |].
                split.
                -- eexists; split;
                     [| exact (dec_in' _ _ Ho eq_refl (fromL_go m u Hm))].
                   intros f Hf; apply mem_embedFS, Lifting.mem_gatherF in Hf.
                   apply featsDec_go;
                     [exact Ho | exact Hm | exact (Hfeat _ Hf)].
                -- apply mem_decPi; left.
                   exists n, v, (g v), m, (VSW ws),
                     (embedFS (Lifting.gatherF (C.inst_deps I') (go g n v) n v m
                                 ws)).
                   split.
                   { apply depF_lift; left; apply mem_recF.
                     exists n, v, m, ws; auto. }
                   split; [reflexivity |]; split; [exact Hq0 |].
                   apply mem_chosenInt; exists u; split; [reflexivity |].
                   split; [apply mem_VSW; exists u; auto | exact Hi].
              * apply mem_carF in Hd.
                destruct Hd as (q & h & ws & Hd & Hq & Ha & Hng & E).
                injection E as Ep Et; apply fromL_inj in Ep; subst q0.
                destruct (S'_dep _ _ _ Hq0 Hd) as [u [Hu Hhu]].
                destruct (tgt_complete h ws u a vs fs Hhu Hu
                            (absorbed_tgt _ _ _ Ha) (eq_sym Et))
                  as (x & Hx & [fs' [Hs HS]] & Hin).
                exists x; split; [exact Hx |]; split; [exists fs'; auto |].
                apply mem_decPi; right; left.
                exists (fromL g I' q), a, vs, fs; split.
                { apply depF_lift; right; apply mem_carF.
                  exists q, h, ws; repeat split; auto.
                  rewrite <- Et; reflexivity. }
                split; [pose proof (carF_orig _ _ ws Hq Hd) as Ho;
                        rewrite <- Et in Ho; exact Ho |].
                split; [apply inDec_lift; exists q; auto |].
                apply mem_chosenAny; exists x; auto.
            + intros p fs_p Hp f Hf a vs fs Hd; apply dec_inv in Hp.
              destruct Hp as (q0 & Hq0 & Hk0 & Ep & ->).
              destruct q0 as [[nO | n0 w0 | a1 b c | a1 b c | a1 b c d
                               | a1 b c d e]
                              v0]; cbn [featsDec] in Hf;
                try destruct (Wide.Feature.FSet.empty_spec Hf).
              destruct (origAt (lift g I') n0 w0 v0) eqn:Er;
                [| destruct (Wide.Feature.FSet.empty_spec Hf)].
              unfold origAt in Er; apply andb_true_iff in Er.
              destruct Er as [Er Ew]; change (GEqb.eqb w0 (g v0) = true) in Ew.
              apply GEqb.eqb_true_iff in Ew; subst w0.
              pose proof Er as Er'; apply recName_lift in Er'.
              destruct Er' as [Hn0 _].
              assert (Ef0 : fromL g I' (ReducedN.GranularOrig n0 (g v0), v0) =
                            (NW.Orig n0, VW.Orig v0))
                by exact (fromL_go n0 v0 Hn0).
              assert (Ep' : p = (NW.Orig n0, VW.Orig v0))
                by (rewrite Ep; exact Ef0).
              clear Ep; subst p.
              apply mem_featsW in Hf; destruct Hf as [Hgfp Hrg].
              apply recGFP_lift in Hrg; destruct Hrg as [_ Hgg].
              apply depA_lift in Hd; destruct Hd as [Hd | Hd].
              * apply mem_recA in Hd.
                destruct Hd as (n & v & f' & m & ws & Hkey & Hg & E).
                injection E as -> -> <- -> -> ->.
                assert (Hc : exists u, C.VSet.In u ws /\
                    C.PackageSet.In (ReducedN.Intermediate n v m, u) S' /\
                    C.PackageSet.In (ReducedN.GranularOrig m (g u), u) S' /\
                    forall f'', C.DependencyRel.In
                      (gfp g n f v, (ReducedN.IntermediateA n v f m f'', ws))
                      (C.inst_deps I') ->
                    C.PackageSet.In
                      (ReducedN.GranularFeaturePackage m f'' (g u), u)
                      S' /\ gfpGood g I' m f'' (g u) = true)
                  by (destruct Hkey as [Hk | [f'' Hk]];
                      [exact (choiceA _ _ _ _ _ _ Hg Hgfp Hk
                                 (or_introl eq_refl))
                      | exact (choiceA _ _ _ _ _ _ Hg Hgfp Hk
                                 (or_intror (ex_intro _ f'' eq_refl)))]).
                destruct Hc as (u & Hu & Hi & Ho & Hfeat).
                pose proof Hg as Hg'; apply famGood_spec in Hg'.
                destruct Hg' as (_ & Hm & _); apply nameGood_spec in Hm.
                exists (VW.Orig u); split; [apply mem_VSW; exists u; auto |].
                split.
                -- eexists; split;
                     [| exact (dec_in' _ _ Ho eq_refl (fromL_go m u Hm))].
                   intros f'' Hf''.
                   apply mem_embedFS, Lifting.mem_gatherA in Hf''.
                   apply featsDec_go;
                     [exact Ho | exact Hm | exact (Hfeat _ Hf'')].
                -- apply mem_decPi; right; right; left.
                   exists n, v, (g v), f, m, (VSW ws),
                     (embedFS (Lifting.gatherA (C.inst_deps I') (gfp g n f v)
                                 n v f m ws)).
                   split.
                   { apply depA_lift; left; apply mem_recA.
                     exists n, v, f, m, ws; auto. }
                   split; [reflexivity |]; split; [exact Hgfp |].
                   apply mem_chosenInt; exists u; split; [reflexivity |].
                   split; [apply mem_VSW; exists u; auto | exact Hi].
              * apply mem_carA in Hd.
                destruct Hd as
                  (n & f' & w & v & h & ws & Hd & Hq & Ha & Hg & E).
                injection E as <- <- <- Et.
                pose proof Hg as Hgw; apply gfpGood_spec in Hgw.
                destruct Hgw as (_ & _ & Hv); destruct (Hv _ Hq) as [Hw _].
                subst w.
                destruct (S'_dep _ _ _ Hgfp Hd) as [u [Hu Hhu]].
                destruct (tgt_complete h ws u a vs fs Hhu Hu
                            (absorbed_tgt _ _ _ Ha) (eq_sym Et))
                  as (x & Hx & [fs' [Hs HS]] & Hin).
                exists x; split; [exact Hx |]; split; [exists fs'; auto |].
                apply mem_decPi; right; right; right.
                exists (NW.Orig n0, VW.Orig v0), f, a, vs, fs; split.
                { apply depA_lift; right; apply mem_carA.
                  exists n0, f, (g v0), v0, h, ws; repeat split; auto.
                  rewrite <- Et; reflexivity. }
                split.
                { pose proof (carA_inter g I' _ _ _ _ _ _ Hq Hd Ha Hg) as Hi.
                  rewrite (tgt_inter g I' _ ws Hi) in Et.
                  injection Et as -> _ _; reflexivity. }
                split.
                { unfold hasFeat; apply andb_true_iff; split.
                  - apply inDec_lift;
                    exists (ReducedN.GranularOrig n0 (g v0), v0).
                    split; [exact Hq0 |]; split; [exact Hk0 |].
                    symmetry; exact Ef0.
                  - change (C.PackageSet.mem
                              (ReducedN.GranularFeaturePackage n0 f (g v0), v0)
                                S'
                            && recGFP (lift g I') n0 f (g v0) v0 = true).
                    apply andb_true_iff; split;
                      [apply C.PackageSet.mem_spec; exact Hgfp |].
                    apply recGFP_lift; split; [exact Hq | exact Hg]. }
                apply mem_chosenAny; exists x; auto.
          - intros a x x' p H1 H2.
            destruct (entry_view _ _ _ H1)
              as [(n & v & m & u & -> & -> & -> & _ & Hi & _)
                 | (Ho & _ & Hx & Hv)];
            destruct (entry_view _ _ _ H2)
              as [(n' & v' & m' & u' & E1 & E2 & -> & _ & Hi' & _)
                 | (Ho' & _ & Hx' & Hv')].
            + injection E1 as <-; injection E2 as <- <-.
              rewrite (S'_uniq _ _ _ Hi Hi'); reflexivity.
            + discriminate Ho'.
            + subst a p; discriminate Ho.
            + destruct a as [m | h].
              * destruct (Hv m eq_refl)
                  as (q & h & ws & w & u & Hq & Hd & Ep & Eg & -> & Hgu & Hm).
                destruct (Hv' m eq_refl)
                  as (q' & h' & ws' & w' & u' & Hq' & Hd' & Ep' & Eg' & -> &
                      Hgu' & _).
                rewrite Ep in Ep'; apply fromL_inj in Ep'; subst q'.
                apply nameGood_spec in Hm; destruct Hm as [_ Hm].
                pose proof (Hm _ _ _ _ _ Hq Hd Hd') as Es.
                rewrite Eg, Eg' in Es; cbn [sameGran] in Es.
                apply GEqb.eqb_true_iff in Es.
                apply inDec_lift in Hx, Hx'.
                destruct Hx as (q1 & Hq1 & _ & E1).
                destruct Hx' as (q2 & Hq2 & _ & E2).
                destruct (fromL_orig q1 m (VW.Orig u) (eq_sym E1))
                  as (v1 & -> & E1' & _).
                destruct (fromL_orig q2 m (VW.Orig u') (eq_sym E2))
                  as (v2 & -> & E2' & _).
                injection E1' as <-; injection E2' as <-.
                assert (Eg2 : g u' = g u) by congruence.
                rewrite Eg2 in Hq2; rewrite (S'_uniq _ _ _ Hq1 Hq2).
                reflexivity.
              * apply inDec_lift in Hx, Hx'.
                destruct Hx as (q1 & Hq1 & _ & E1).
                destruct Hx' as (q2 & Hq2 & _ & E2).
                destruct (fromL_carried q1 h x (eq_sym E1)) as (u1 & -> & ->).
                destruct (fromL_carried q2 h x' (eq_sym E2)) as (u2 & -> & ->).
                rewrite (S'_uniq _ _ _ Hq1 Hq2); reflexivity.
          - intros a x1 x2 fs1 fs2 H1 H2 Hne Hgr.
            apply dec_inv in H1, H2.
            destruct H1 as (q1 & Hq1 & _ & E1 & _).
            destruct H2 as (q2 & Hq2 & _ & E2 & _).
            apply Hne; destruct a as [n | h].
            + destruct (fromL_orig q1 n x1 (eq_sym E1)) as
                (v1 & -> & -> & _).
              destruct (fromL_orig q2 n x2 (eq_sym E2)) as
                (v2 & -> & -> & _).
              cbn [lift Wide.inst_gran granW] in Hgr; injection Hgr as Hgr.
              rewrite Hgr in Hq1; rewrite (S'_uniq _ _ _ Hq1 Hq2); reflexivity.
            + destruct (fromL_carried q1 h x1 (eq_sym E1)) as (u1 & -> & ->).
              destruct (fromL_carried q2 h x2 (eq_sym E2)) as (u2 & -> & ->).
              rewrite (S'_uniq _ _ _ Hq1 Hq2); reflexivity.
          - intros a x fs1 fs2 H1 H2.
            apply dec_inv in H1, H2.
            destruct H1 as (q1 & Hq1 & _ & E1 & ->).
            destruct H2 as (q2 & Hq2 & _ & E2 & ->).
            rewrite E1 in E2; apply fromL_inj in E2; subst q2; reflexivity.
          - intros p fs f Hp Hf; apply dec_inv in Hp.
            destruct Hp as (q & Hq & _ & -> & ->).
            destruct q as [[nO | n w | a1 b c | a1 b c | a1 b c d
                            | a1 b c d e] v];
              cbn [featsDec] in Hf;
                try destruct (Wide.Feature.FSet.empty_spec Hf).
            destruct (origAt (lift g I') n w v) eqn:Er;
              [| destruct (Wide.Feature.FSet.empty_spec Hf)].
            unfold origAt in Er; apply andb_true_iff in Er.
            destruct Er as [Er Ew]; change (GEqb.eqb w (g v) = true) in Ew.
            apply GEqb.eqb_true_iff in Ew; subst w.
            apply recName_lift in Er; destruct Er as [Hn _].
            apply mem_featsW in Hf; destruct Hf as [_ Hrg].
            unfold recGFP in Hrg; apply andb_true_iff in Hrg.
            destruct Hrg as [Hrg _].
            apply Wide.Feature.SupportRel.mem_spec in Hrg.
            assert (Hp : forall p, p = (NW.Orig n, VW.Orig v) ->
                      Wide.Feature.SupportRel.In (p, f)
                        (Wide.inst_support (lift g I')))
              by (intros p ->; exact Hrg).
            apply Hp; exact (fromL_go n v Hn).
          - intros [a x] p H.
            destruct (entry_view _ _ _ H)
              as [(n & v & m & u & -> & -> & -> & Hg & Hi & Hgo)
                 | (_ & Hp & Hx & _)].
            + pose proof Hg as Hg'; apply famGood_spec in Hg'.
              destruct Hg' as (Hn & Hm & _ & _ & _ & Hpk & _).
              apply nameGood_spec in Hn; apply nameGood_spec in Hm.
              assert (Hf :
                  famIs (fst (ReducedN.Intermediate n v m, u)) n v m = true)
                by (apply famIs_spec; reflexivity).
              pose proof (Hpk _ (S'_real _ Hi) Hf) as Hk; apply pkgOK_Int in Hk.
              pose proof (S'_single _ _ _ Hi (proj1 Hk)) as Ho.
              split; eexists.
              * exact (dec_in' _ _ Ho eq_refl (fromL_go m u Hm)).
              * exact (dec_in' _ _ Hgo eq_refl (fromL_go n v Hn)).
            + split; [exact (inDec_dec _ Hx) | exact (inDec_dec _ Hp)].
        Qed.
      End Complete.

      Theorem lift_complete : K.Complete (lift g I') I'.
      Proof. intros S' HS'; exact (decode_complete S' HS'). Qed.
    End Main.

    Section RoundTrip.
      Variable I : CF.Inst.
      Hypothesis HR : RoundTripHyp I.

      Lemma rt_edge_gran : forall q h ws n w,
          C.DependencyRel.In (q, (h, ws)) (reduceDeps I) ->
          granOf n h = Some w -> w = CF.inst_gran I (snd q).
      Proof.
        intros q h ws n w Hd Hg; apply mem_reduceDeps in Hd.
        inversion Hd; subst; cbn [granOf snd] in *; try discriminate Hg;
          destruct (NEqb.eqb _ _); try discriminate Hg;
          injection Hg as <-; reflexivity.
      Qed.

      Lemma rt_nameGood : forall n,
          nameGood (CF.inst_gran I) (reduce I) n = true.
      Proof.
        intro n; apply nameGood_spec; split.
        - intros w v Hq; unfold reduce in Hq; cbn [C.inst_real] in Hq.
          apply mem_reduceReal in Hq; inversion Hq; subst.
          split; [reflexivity |].
          intros h ws Hd; unfold reduce in Hd; cbn [C.inst_deps] in Hd.
          apply mem_reduceDeps in Hd; inversion Hd; subst; reflexivity.
        - intros q h1 ws1 h2 ws2 _ Hd1 Hd2; unfold sameGran.
          destruct (granOf n h1) as [w1 |] eqn:E1;
            destruct (granOf n h2) as [w2 |] eqn:E2; try reflexivity.
          rewrite (rt_edge_gran _ _ _ _ _ Hd1 E1),
            (rt_edge_gran _ _ _ _ _ Hd2 E2).
          apply GEqb.eqb_refl.
      Qed.

      Lemma rt_gfpGood : forall n f w,
          gfpGood (CF.inst_gran I) (reduce I) n f w = true.
      Proof.
        intros n f w; apply gfpGood_spec; split;
          [apply nameGood_spec, rt_nameGood |]; split; [split |].
        - intros v E; unfold reduce in E; cbn [C.inst_root] in E.
          unfold embedOrigPkg in E; destruct (CF.inst_root I); discriminate E.
        - intros v E Hq; unfold reduce in E, Hq.
          cbn [C.inst_root C.inst_real] in E, Hq; unfold embedOrigPkg in E.
          destruct (CF.inst_root I) as [rn rv] eqn:Er.
          injection E as <- <- <-.
          apply mem_reduceReal in Hq; inversion Hq; subst.
          match goal with
          | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
              apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H;
              destruct H as [Hs _]
          end.
          apply (HR f); try rewrite Er; exact Hs.
        - intros v Hq; unfold reduce in Hq; cbn [C.inst_real] in Hq.
          apply mem_reduceReal in Hq; inversion Hq; subst.
          match goal with
          | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
              apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H;
              destruct H as [Hs Hr]
          end.
          split; [reflexivity |]; split.
          + unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
            exact (EdgeSupport _ _ _ _ Hs Hr).
          + intros h ws Hd; unfold reduce in Hd; cbn [C.inst_deps] in Hd.
            apply mem_reduceDeps in Hd; inversion Hd; subst; try reflexivity.
            unfold gfpEdge; rewrite NEqb.eqb_refl, GEqb.eqb_refl.
            cbn [andb]; apply C.VSet.mem_spec, mem_singVS; reflexivity.
      Qed.

      Lemma rt_famGood : forall n v m,
          (exists vs fs, CF.Feature.ParameterisedDependencyRel.In
             ((n, v), (m, (vs, fs))) (CF.inst_depsF I)) \/
          (exists f vs fs, CF.Feature.AdditionalDependencyRel.In
             (((n, v), f), (m, (vs, fs))) (CF.inst_depsA I)) ->
          famGood (CF.inst_gran I) (reduce I) n v m = true.
      Proof.
        intros n v m Hdep; apply famGood_spec.
        split; [apply nameGood_spec, rt_nameGood |].
        split; [apply nameGood_spec, rt_nameGood |].
        split; [| split; [| split; [| split]]].
        - destruct Hdep as [(vs & fs & Hd) | (f & vs & fs & Hd)].
          + exists (go (CF.inst_gran I) n v, (ReducedN.Intermediate n v m,
                                                embedVS vs)).
            split; [unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps;
                    exact (EdgeFDepToIntermediate _ _ _ _ _ _ Hd) |].
            left; apply keyF_spec; exists (embedVS vs); left; reflexivity.
          + exists (gfp (CF.inst_gran I) n f v, (ReducedN.Intermediate n v m,
                                                   embedVS vs)).
            split; [unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps;
                    exact (EdgeADepToIntermediate _ _ _ _ _ _ _ Hd) |].
            right; apply keyA_spec; exists (embedVS vs), f; left; reflexivity.
        - intros q h ws _ Hd Hf; apply famIs_spec in Hf.
          unfold reduce in Hd; cbn [C.inst_deps] in Hd.
          apply mem_reduceDeps in Hd; inversion Hd; subst;
            cbn [famOf] in Hf; try discriminate Hf; injection Hf as -> -> ->;
            unfold allowedIn, go, gfp.
          + rewrite pkEqb_refl; reflexivity.
          + rewrite pkEqb_refl; reflexivity.
          + apply orb_true_iff; right; cbn beta iota; apply famIs_spec.
            reflexivity.
          + apply orb_true_iff; right; cbn beta iota.
            rewrite pkEqb_refl, rt_gfpGood; reflexivity.
          + rewrite pkEqb_refl, rt_gfpGood; reflexivity.
          + apply orb_true_iff; right; cbn beta iota; apply famIs_spec.
            reflexivity.
        - intros q h ws Hd Hk u Hu; unfold reduce in Hd;
            cbn [C.inst_deps] in Hd.
          unfold reduce; cbn [C.inst_real]; rewrite !mem_reduceReal.
          destruct Hk as [Hk | Hk].
          + apply keyF_spec in Hk; destruct Hk as [ws' [E | [f E]]];
              injection E as -> -> ->; apply mem_reduceDeps in Hd;
              inversion Hd; subst; apply mem_embedVS in Hu.
            * split; eapply RealFIntermediate; eassumption.
            * split; [eapply RealFIntermediate | eapply RealFIntermediateF];
                eassumption.
          + apply keyA_spec in Hk; destruct Hk as [ws' [f [E | [f' E]]]];
              injection E as -> -> ->; apply mem_reduceDeps in Hd;
              inversion Hd; subst; apply mem_embedVS in Hu.
            * split; eapply RealAIntermediate; eassumption.
            * split; [eapply RealAIntermediate | eapply RealAIntermediateA];
                eassumption.
        - intros q Hq Hf; unfold reduce in Hq; cbn [C.inst_real] in Hq.
          apply mem_reduceReal in Hq; inversion Hq; subst;
            cbn [fst] in Hf; apply famIs_spec in Hf; cbn [famOf] in Hf;
            try discriminate Hf; injection Hf as -> -> ->.
          + apply pkgOK_Int; unfold reduce; cbn [C.inst_deps]; split.
            * apply mem_reduceDeps; eapply EdgeFIntermediateToOrig; eassumption.
            * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
                reflexivity.
          + apply pkgOK_IntF; unfold reduce; cbn [C.inst_deps].
            split; [apply mem_reduceDeps; eapply EdgeFIntermediateToFeat;
                    eassumption |].
            split; [apply mem_reduceDeps;
                    eapply EdgeFIntermediateFeatToIntermediate; eassumption |].
            split; [| split; [apply rt_gfpGood |]].
            * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
                [left | right]; reflexivity.
            * apply hasE4_spec; exists (embedVS vs); apply mem_reduceDeps.
              eapply EdgeFDepToIntermediateFeat; eassumption.
          + apply pkgOK_Int; unfold reduce; cbn [C.inst_deps]; split.
            * apply mem_reduceDeps; eapply EdgeAIntermediateToOrig; eassumption.
            * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
                reflexivity.
          + apply pkgOK_IntA; unfold reduce; cbn [C.inst_deps].
            split; [apply mem_reduceDeps; eapply EdgeAIntermediateToFeat;
                    eassumption |].
            split; [apply mem_reduceDeps;
                    eapply EdgeAIntermediateFeatToIntermediate; eassumption |].
            split; [| split; [apply rt_gfpGood |]].
            * intros h ws Hd; apply mem_reduceDeps in Hd; inversion Hd; subst;
                [left | right]; reflexivity.
            * apply hasE9_spec; exists (embedVS vs); apply mem_reduceDeps.
              eapply EdgeADepToIntermediateFeat; eassumption.
        - unfold reduce; cbn [C.inst_root]; unfold embedOrigPkg.
          destruct (CF.inst_root I); reflexivity.
      Qed.

      Lemma rt_absorbed : forall e, C.DependencyRel.In e (reduceDeps I) ->
          absorbed (CF.inst_gran I) (reduce I) e = true.
      Proof.
        intros [q [h ws]] Hd; pose proof Hd as Hd'; apply mem_reduceDeps in Hd.
        unfold absorbed; cbn beta iota.
        inversion Hd; subst.
        all: try (apply orb_true_iff; left; apply orb_true_iff; left;
                  unfold famGoodOf; cbn [famOf]; apply rt_famGood;
                  solve [left; eauto | right; eauto]).
        all: try (apply orb_true_iff; left; apply orb_true_iff; right;
                  unfold famGoodOf; cbn [famOf fst]; apply rt_famGood;
                  solve [left; eauto | right; eauto]).
        apply orb_true_iff; right; rewrite rt_gfpGood, NEqb.eqb_refl,
          GEqb.eqb_refl; reflexivity.
      Qed.

      Lemma rt_VSW : forall vs,
          VSW (embedVS vs) = embedVSW vs.
      Proof.
        intro vs; apply Wide.VSet.ext; intro x; rewrite mem_VSW, mem_embedVSW.
        split; intros [u [-> Hu]]; exists u; split; auto;
          apply mem_embedVS; exact Hu.
      Qed.

      Lemma rt_real : liftReal (CF.inst_gran I) (reduce I) =
          SOp.map embedPkgW (CF.inst_real I).
      Proof.
        apply Wide.PackageSet.ext; intro p; rewrite mem_liftReal, SOp.mem_map.
        unfold reduce; cbn [C.inst_real]; split.
        - intros (q & Hq & Hk & ->); pose proof Hq as Hq'.
          apply mem_reduceReal in Hq; inversion Hq; subst;
            unfold keptL in Hk; cbn [fst isGoodGFP famGoodOf famOf] in Hk.
          + exists (n, v); split.
            * match goal with
              | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
                  apply CF.Feature.Reduction.mem_reduceReal_orig in H; exact H
              end.
            * cbn [fromL fst]; rewrite rt_nameGood, GEqb.eqb_refl.
              reflexivity.
          + rewrite rt_gfpGood in Hk; discriminate Hk.
          + rewrite rt_famGood in Hk; [discriminate Hk | left; eauto].
          + rewrite rt_famGood in Hk; [discriminate Hk | left; eauto].
          + rewrite rt_famGood in Hk; [discriminate Hk | right; eauto].
          + rewrite rt_famGood in Hk; [discriminate Hk | right; eauto].
        - intros [[n v] [Hr ->]].
          exists (ReducedN.GranularOrig n (CF.inst_gran I v), v); split.
          + apply mem_reduceReal, RealOrig.
            apply CF.Feature.Reduction.mem_reduceReal_orig; exact Hr.
          + split; [reflexivity |].
            cbn [fromL fst]; rewrite rt_nameGood, GEqb.eqb_refl; reflexivity.
      Qed.

      Lemma rt_support : liftSupport (CF.inst_gran I) (reduce I) =
          SOs.map (fun '(p, f) => (embedPkgW p, f))
            (Lifting.restrictReal (CF.inst_real I) (CF.inst_support I)).
      Proof.
        apply Wide.Feature.SupportRel.ext; intros [p f].
        rewrite mem_liftSupport, SOs.mem_map; unfold reduce; cbn [C.inst_real].
        split.
        - intros (n & w & v & -> & Hq & _).
          apply mem_reduceReal in Hq; inversion Hq; subst.
          match goal with
          | H : CF.Feature.Reduction.Reduced.PackageSet.In _ _ |- _ =>
              apply CF.Feature.Reduction.mem_reduceReal_featurePackage in H;
              destruct H as [Hs Hr]
          end.
          exists ((n, v), f); split; [| reflexivity].
          apply Lifting.mem_restrictReal; auto.
        - intros [[[n v] f'] [Hs E]]; cbn beta iota in E.
          injection E as -> <-; apply Lifting.mem_restrictReal in Hs.
          destruct Hs as [Hs Hr].
          exists n, (CF.inst_gran I v), v; split; [reflexivity |].
          split; [| apply rt_gfpGood].
          apply mem_reduceReal, RealFeaturePackage.
          apply CF.Feature.Reduction.mem_reduceReal_featurePackage; auto.
      Qed.

      Lemma rt_carF : forall d, ~ Wide.Feature.ParameterisedDependencyRel.In d
          (SOeF.filterMap (carF (CF.inst_gran I) (reduce I))
             (C.inst_deps (reduce I))).
      Proof.
        intros d H; apply mem_carF in H.
        destruct H as (q & h & ws & Hd & _ & Ha & _).
        rewrite (rt_absorbed _ Hd) in Ha; discriminate Ha.
      Qed.

      Lemma rt_carA : forall d, ~ Wide.Feature.AdditionalDependencyRel.In d
          (SOeA.filterMap (carA (CF.inst_gran I) (reduce I))
             (C.inst_deps (reduce I))).
      Proof.
        intros d H; apply mem_carA in H.
        destruct H as (n & f & w & v & h & ws & Hd & _ & Ha & _).
        rewrite (rt_absorbed _ Hd) in Ha; discriminate Ha.
      Qed.

      Lemma rt_depsF : liftDepsF (CF.inst_gran I) (reduce I) =
          SOdF.map (fun '(p, (m, (vs, fs))) =>
              (embedPkgW p, (NW.Orig m, (embedVSW vs, embedFS fs))))
            (Lifting.mergeDepsF (CF.inst_depsF I)).
      Proof.
        apply Wide.Feature.ParameterisedDependencyRel.ext; intro d.
        unfold liftDepsF;
          rewrite Wide.Feature.ParameterisedDependencyRel.union_spec,
          SOdF.mem_map.
        split.
        - intros [H | H]; [| destruct (rt_carF _ H)].
          apply mem_recF in H; destruct H as (n & v & m & ws & Hk & _ & ->).
          unfold reduce in Hk; cbn [C.inst_deps] in Hk.
          destruct Hk as [Hk | [f Hk]]; apply mem_reduceDeps in Hk;
            inversion Hk; subst;
            exists ((n, v), (m, (vs, Lifting.mergedFsF (CF.inst_depsF I)
                                    (n, v) m vs)));
            (split; [eapply Lifting.mergeDepsF_of; eassumption |]);
            cbn beta iota; unfold go, reduce; cbn [C.inst_deps];
            rewrite rt_VSW, Lifting.gatherF_reduceDeps; reflexivity.
        - intros [[[n v] [m [vs fs]]] [Hd ->]]; cbn beta iota; left.
          apply Lifting.mem_mergeDepsF in Hd; destruct Hd as [[fs0 Hd] ->].
          apply mem_recF; exists n, v, m, (embedVS vs); split.
          + left; unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
            exact (EdgeFDepToIntermediate _ _ _ _ _ _ Hd).
          + split; [apply rt_famGood; left; eauto |].
            unfold go, reduce; cbn [C.inst_deps].
            rewrite rt_VSW, Lifting.gatherF_reduceDeps; reflexivity.
      Qed.

      Lemma rt_depsA : liftDepsA (CF.inst_gran I) (reduce I) =
          SOdA.map (fun '((p, f), (m, (vs, fs))) =>
              ((embedPkgW p, f), (NW.Orig m, (embedVSW vs, embedFS fs))))
            (Lifting.mergeDepsA (CF.inst_depsA I)).
      Proof.
        apply Wide.Feature.AdditionalDependencyRel.ext; intro d.
        unfold liftDepsA;
          rewrite Wide.Feature.AdditionalDependencyRel.union_spec,
          SOdA.mem_map.
        split.
        - intros [H | H]; [| destruct (rt_carA _ H)].
          apply mem_recA in H; destruct H as (n & v & f & m & ws & Hk & _ & ->).
          unfold reduce in Hk; cbn [C.inst_deps] in Hk.
          destruct Hk as [Hk | [f' Hk]]; apply mem_reduceDeps in Hk;
            inversion Hk; subst;
            exists (((n, v), f), (m, (vs, Lifting.mergedFsA (CF.inst_depsA I)
                                         ((n, v), f) m vs)));
            (split; [eapply Lifting.mergeDepsA_of; eassumption |]);
            cbn beta iota; unfold gfp, reduce; cbn [C.inst_deps];
            rewrite rt_VSW, Lifting.gatherA_reduceDeps; reflexivity.
        - intros [[[[n v] f] [m [vs fs]]] [Hd ->]]; cbn beta iota; left.
          apply Lifting.mem_mergeDepsA in Hd; destruct Hd as [[fs0 Hd] ->].
          apply mem_recA; exists n, v, f, m, (embedVS vs); split.
          + left; unfold reduce; cbn [C.inst_deps]; apply mem_reduceDeps.
            exact (EdgeADepToIntermediate _ _ _ _ _ _ _ Hd).
          + split; [apply rt_famGood; right; eauto |].
            unfold gfp, reduce; cbn [C.inst_deps].
            rewrite rt_VSW, Lifting.gatherA_reduceDeps; reflexivity.
      Qed.

      Theorem lift_round_trip :
          lift (carryInput I) (CF.AsReduction.reduce I) =
          embedW (normalForm I).
      Proof.
        unfold lift, embedW, carryInput, normalForm,
          Lifting.normalForm, CF.AsReduction.reduce; cbv zeta.
        cbn [CF.inst_real CF.inst_support CF.inst_depsF CF.inst_depsA
             CF.inst_gran CF.inst_root].
        rewrite rt_real, rt_support, rt_depsF, rt_depsA; f_equal.
        change (C.inst_root (reduce I)) with
          (embedOrigPkg (CF.inst_gran I) (CF.inst_root I)).
        destruct (CF.inst_root I) as [n v].
        exact (fromL_go _ _ n v (rt_nameGood n)).
      Qed.

    End RoundTrip.

    Theorem lift_correct : forall g I', C.AsCalculus.FunctionalInName I' ->
        K.Sound (lift g I') I' /\ K.Complete (lift g I') I'.
    Proof. intros g I' _; split; [apply lift_sound | apply lift_complete]. Qed.

    (* A carried edge into an original of m and one into a feature package
       of m are two dependencies on m in W.  Merged, the lift is functional
       in name, and correct with the codec read at the lift or at the merge
       (merge_lift_correct_own), though encode and decode's parents read
       each dependency's version and feature sets, which merging changes. *)
    Theorem merge_lift_functionalInName : forall g I',
        Wide.Feature.Reduction.Lifting.ParameterisedFunctionalInName
          (Wide.inst_depsF (Wide.Merge.merge (lift g I'))) /\
        Wide.Feature.Reduction.Lifting.AdditionalFunctionalInName
          (Wide.inst_depsA (Wide.Merge.merge (lift g I'))).
    Proof. intros g I'; apply Wide.Merge.merge_functionalInName. Qed.

    Theorem merge_lift_correct : forall g I',
        C.AsCalculus.FunctionalInName I' ->
        (forall x, W.IsResolution (Wide.Merge.merge (lift g I')) x ->
           C.IsResolution I' (encodeW (lift g I') x)) /\
        (forall S', C.IsResolution I' S' ->
           W.IsResolution (Wide.Merge.merge (lift g I'))
             (decodeW (lift g I') S')).
    Proof.
      intros g I' Hfn; destruct (lift_correct g I' Hfn) as [Hs Hc]; split.
      - intros [S pi] Hx; apply Hs.
        exact (proj1 (Wide.Merge.merge_resolution_iff (lift g I') S pi) Hx).
      - intros S' HS'; pose proof (Hc S' HS') as H.
        destruct (decodeW (lift g I') S') as [S pi].
        exact (proj2 (Wide.Merge.merge_resolution_iff (lift g I') S pi) H).
    Qed.

    (* The codec read at the merged lift.  Decode recognises the same
       packages, and picks a subset of the parents that still meets every
       merged dependency.  Encode drops only intermediates of an additional
       dependency whose feature is not chosen, which no chosen package
       needs. *)
    Lemma toCore_merge : forall J p,
        toCore (Wide.Merge.merge J) p = toCore J p.
    Proof. reflexivity. Qed.

    Lemma granAt_merge : forall J v,
        granAt (Wide.Merge.merge J) v = granAt J v.
    Proof. reflexivity. Qed.

    Lemma mergeF_inv : forall J p a vs fs,
        Wide.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
          (Wide.inst_depsF (Wide.Merge.merge J)) ->
        (exists vs0 fs0, Wide.Feature.ParameterisedDependencyRel.In
           (p, (a, (vs0, fs0))) (Wide.inst_depsF J)) /\
        (forall vs0 fs0, Wide.Feature.ParameterisedDependencyRel.In
           (p, (a, (vs0, fs0))) (Wide.inst_depsF J) ->
         Wide.VSet.Subset vs vs0 /\ Wide.Feature.FSet.Subset fs0 fs) /\
        (forall f, Wide.Feature.FSet.In f fs -> exists vs0 fs0,
           Wide.Feature.ParameterisedDependencyRel.In
             (p, (a, (vs0, fs0))) (Wide.inst_depsF J) /\
           Wide.Feature.FSet.In f fs0).
    Proof.
      intros J p a vs fs H; cbn [Wide.Merge.merge Wide.inst_depsF] in H.
      apply Wide.Merge.FM.Param.mem_merge in H.
      destruct H as [Hex [-> ->]]; split; [exact Hex |]; split.
      - intros vs0 fs0 Hd; split.
        + intros x Hx; apply Wide.Merge.FM.Param.mem_mergedVS in Hx.
          exact (proj2 Hx _ _ Hd).
        + intros f Hf; apply Wide.Merge.FM.Param.mem_mergedFS.
          exists vs0, fs0; auto.
      - intros f Hf; apply Wide.Merge.FM.Param.mem_mergedFS in Hf; exact Hf.
    Qed.

    Lemma mergeA_inv : forall J k a vs fs,
        Wide.Feature.AdditionalDependencyRel.In (k, (a, (vs, fs)))
          (Wide.inst_depsA (Wide.Merge.merge J)) ->
        (exists vs0 fs0, Wide.Feature.AdditionalDependencyRel.In
           (k, (a, (vs0, fs0))) (Wide.inst_depsA J)) /\
        (forall vs0 fs0, Wide.Feature.AdditionalDependencyRel.In
           (k, (a, (vs0, fs0))) (Wide.inst_depsA J) ->
         Wide.VSet.Subset vs vs0 /\ Wide.Feature.FSet.Subset fs0 fs) /\
        (forall f, Wide.Feature.FSet.In f fs -> exists vs0 fs0,
           Wide.Feature.AdditionalDependencyRel.In
             (k, (a, (vs0, fs0))) (Wide.inst_depsA J) /\
           Wide.Feature.FSet.In f fs0).
    Proof.
      intros J k a vs fs H; cbn [Wide.Merge.merge Wide.inst_depsA] in H.
      apply Wide.Merge.FM.Addl.mem_merge in H.
      destruct H as [Hex [-> ->]]; split; [exact Hex |]; split.
      - intros vs0 fs0 Hd; split.
        + intros x Hx; apply Wide.Merge.FM.Addl.mem_mergedVS in Hx.
          exact (proj2 Hx _ _ Hd).
        + intros f Hf; apply Wide.Merge.FM.Addl.mem_mergedFS.
          exists vs0, fs0; auto.
      - intros f Hf; apply Wide.Merge.FM.Addl.mem_mergedFS in Hf; exact Hf.
    Qed.

    Lemma mergeF_in : forall J p a vs fs,
        Wide.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
          (Wide.inst_depsF J) ->
        exists vs' fs', Wide.Feature.ParameterisedDependencyRel.In
          (p, (a, (vs', fs'))) (Wide.inst_depsF (Wide.Merge.merge J)) /\
        Wide.Feature.FSet.Subset fs fs'.
    Proof.
      intros J p a vs fs Hd.
      exists (Wide.Merge.FM.Param.mergedVS (Wide.inst_depsF J) p a),
        (Wide.Merge.FM.Param.mergedFS (Wide.inst_depsF J) p a); split.
      - cbn [Wide.Merge.merge Wide.inst_depsF].
        apply Wide.Merge.FM.Param.mem_merge.
        split; [exists vs, fs; exact Hd | split; reflexivity].
      - intros f Hf; apply Wide.Merge.FM.Param.mem_mergedFS.
        exists vs, fs; auto.
    Qed.

    Lemma mergeA_in : forall J k a vs fs,
        Wide.Feature.AdditionalDependencyRel.In (k, (a, (vs, fs)))
          (Wide.inst_depsA J) ->
        exists vs' fs', Wide.Feature.AdditionalDependencyRel.In
          (k, (a, (vs', fs'))) (Wide.inst_depsA (Wide.Merge.merge J)) /\
        Wide.Feature.FSet.Subset fs fs'.
    Proof.
      intros J k a vs fs Hd.
      exists (Wide.Merge.FM.Addl.mergedVS (Wide.inst_depsA J) k a),
        (Wide.Merge.FM.Addl.mergedFS (Wide.inst_depsA J) k a); split.
      - cbn [Wide.Merge.merge Wide.inst_depsA].
        apply Wide.Merge.FM.Addl.mem_merge.
        split; [exists vs, fs; exact Hd | split; reflexivity].
      - intros f Hf; apply Wide.Merge.FM.Addl.mem_mergedFS.
        exists vs, fs; auto.
    Qed.

    Lemma activeb_sub : forall S pi p fs fs0 a x,
        Wide.Feature.FSet.Subset fs0 fs ->
        Wide.Reduction.activeb S pi p fs a x = true ->
        Wide.Reduction.activeb S pi p fs0 a x = true.
    Proof.
      intros S pi p fs fs0 a x Hs H.
      apply Wide.Reduction.activeb_iff in H.
      destruct H as (Hp & (fs' & Hs' & HS) & Hpi).
      apply Wide.Reduction.activeb_iff; split; [exact Hp |].
      split; [exists fs'; split; [intros f Hf; exact (Hs' _ (Hs _ Hf))
                                 | exact HS] | exact Hpi].
    Qed.

    (* A dependency of J whose parent edge at x is taken: its merge is
       active at x. *)
    Lemma activeF_merge : forall J S pi p fs_p a vs fs x,
        W.IsResolution (Wide.Merge.merge J) (S, pi) ->
        Wide.Feature.FeaturedSet.In (p, fs_p) S ->
        Wide.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
          (Wide.inst_depsF J) ->
        Wide.ParentRel.In ((a, x), p) pi ->
        exists vs' fs', Wide.Feature.ParameterisedDependencyRel.In
          (p, (a, (vs', fs'))) (Wide.inst_depsF (Wide.Merge.merge J)) /\
        Wide.VSet.In x vs' /\ Wide.Feature.FSet.Subset fs fs' /\
        Wide.Reduction.activeb S pi p fs' a x = true.
    Proof.
      intros J S pi p fs_p a vs fs x HW Hp Hd Hpi.
      destruct HW as [_ _ [Hcf _] Hfun _ _ _ _]; cbn [fst snd] in Hcf, Hfun.
      destruct (mergeF_in _ _ _ _ _ Hd) as (vs' & fs' & Hm & Hs).
      destruct (Hcf _ _ Hp _ _ _ Hm) as (y & Hy & (fs1 & Hs1 & HS1) & Hpi1).
      pose proof (Hfun _ _ _ _ Hpi1 Hpi) as ->.
      exists vs', fs'; split; [exact Hm |]; split; [exact Hy |].
      split; [exact Hs |].
      apply Wide.Reduction.activeb_iff; split; [exists fs_p; exact Hp |].
      split; [exists fs1; auto | exact Hpi].
    Qed.

    Lemma activeA_merge : forall J S pi p fs_p f a vs fs x,
        W.IsResolution (Wide.Merge.merge J) (S, pi) ->
        Wide.Feature.FeaturedSet.In (p, fs_p) S ->
        Wide.Feature.FSet.In f fs_p ->
        Wide.Feature.AdditionalDependencyRel.In ((p, f), (a, (vs, fs)))
          (Wide.inst_depsA J) ->
        Wide.ParentRel.In ((a, x), p) pi ->
        exists vs' fs', Wide.Feature.AdditionalDependencyRel.In
          ((p, f), (a, (vs', fs'))) (Wide.inst_depsA (Wide.Merge.merge J)) /\
        Wide.VSet.In x vs' /\ Wide.Feature.FSet.Subset fs fs' /\
        Wide.Reduction.activeb S pi p fs' a x = true.
    Proof.
      intros J S pi p fs_p f a vs fs x HW Hp Hf Hd Hpi.
      destruct HW as [_ _ [_ Hca] Hfun _ _ _ _]; cbn [fst snd] in Hca, Hfun.
      destruct (mergeA_in _ _ _ _ _ Hd) as (vs' & fs' & Hm & Hs).
      destruct (Hca _ _ Hp _ Hf _ _ _ Hm)
        as (y & Hy & (fs1 & Hs1 & HS1) & Hpi1).
      pose proof (Hfun _ _ _ _ Hpi1 Hpi) as ->.
      exists vs', fs'; split; [exact Hm |]; split; [exact Hy |].
      split; [exact Hs |].
      apply Wide.Reduction.activeb_iff; split; [exists fs_p; exact Hp |].
      split; [exists fs1; auto | exact Hpi].
    Qed.

    Lemma encW_merge_sub : forall J S pi q,
        EncW (Wide.Merge.merge J) S pi q -> EncW J S pi q.
    Proof.
      intros J S pi q H.
      destruct H as [p fs q H E | n v w fs f H Hw Hf
             | n v m vs fs u Hd Hx Ha | n v m vs fs u f Hd Hx Ha Hf
             | n v f m vs fs u Hd Hx Ha | n v f m vs fs u f' Hd Hx Ha Hf].
      - rewrite toCore_merge in E; exact (EncPkg J S pi p fs q H E).
      - rewrite granAt_merge in Hw; exact (EncFeat J S pi n v w fs f H Hw Hf).
      - destruct (mergeF_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] [Hall _]].
        destruct (Hall _ _ Hd0) as [Hv Hs].
        exact (EncFInt J S pi n v m vs0 fs0 u Hd0 (Hv _ Hx)
                 (activeb_sub _ _ _ _ _ _ _ Hs Ha)).
      - destruct (mergeF_inv _ _ _ _ _ Hd) as [_ [Hall Hex]].
        destruct (Hex _ Hf) as (vs0 & fs0 & Hd0 & Hf0).
        destruct (Hall _ _ Hd0) as [Hv Hs].
        exact (EncFIntF J S pi n v m vs0 fs0 u f Hd0 (Hv _ Hx)
                 (activeb_sub _ _ _ _ _ _ _ Hs Ha) Hf0).
      - destruct (mergeA_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] [Hall _]].
        destruct (Hall _ _ Hd0) as [Hv Hs].
        exact (EncAInt J S pi n v f m vs0 fs0 u Hd0 (Hv _ Hx)
                 (activeb_sub _ _ _ _ _ _ _ Hs Ha)).
      - destruct (mergeA_inv _ _ _ _ _ Hd) as [_ [Hall Hex]].
        destruct (Hex _ Hf) as (vs0 & fs0 & Hd0 & Hf0).
        destruct (Hall _ _ Hd0) as [Hv Hs].
        exact (EncAIntA J S pi n v f m vs0 fs0 u f' Hd0 (Hv _ Hx)
                 (activeb_sub _ _ _ _ _ _ _ Hs Ha) Hf0).
    Qed.

    (* What encode at J adds and encode at the merge does not: an
       intermediate of an additional dependency whose feature is not
       chosen. *)
    Lemma encW_merge_up : forall J S pi q,
        W.IsResolution (Wide.Merge.merge J) (S, pi) -> EncW J S pi q ->
        EncW (Wide.Merge.merge J) S pi q \/
        exists n v f m vs fs fs_p,
          Wide.Feature.AdditionalDependencyRel.In
            (((NW.Orig n, VW.Orig v), f), (NW.Orig m, (vs, fs)))
            (Wide.inst_depsA J) /\
          Wide.ParentRel.In ((NW.Orig m, VW.Orig (snd q)),
                             (NW.Orig n, VW.Orig v)) pi /\
          Wide.Feature.FeaturedSet.In ((NW.Orig n, VW.Orig v), fs_p) S /\
          ~ Wide.Feature.FSet.In f fs_p /\
          (fst q = ReducedN.Intermediate n v m \/
           exists f', fst q = ReducedN.IntermediateA n v f m f').
    Proof.
      intros J S pi q HW H.
      destruct H as [p fs q H E | n v w fs f H Hw Hf
             | n v m vs fs u Hd Hx Ha | n v m vs fs u f Hd Hx Ha Hf
             | n v f m vs fs u Hd Hx Ha | n v f m vs fs u f' Hd Hx Ha Hf].
      - left; rewrite <- (toCore_merge J) in E.
        exact (EncPkg _ S pi p fs q H E).
      - left; rewrite <- (granAt_merge J) in Hw.
        exact (EncFeat _ S pi n v w fs f H Hw Hf).
      - left; pose proof Ha as Ha0; apply Wide.Reduction.activeb_iff in Ha0.
        destruct Ha0 as ((fs_p & Hp) & _ & Hpi).
        destruct (activeF_merge _ _ _ _ _ _ _ _ _ HW Hp Hd Hpi)
          as (vs' & fs' & Hm & Hx' & _ & Ha').
        exact (EncFInt _ S pi n v m vs' fs' u Hm Hx' Ha').
      - left; pose proof Ha as Ha0; apply Wide.Reduction.activeb_iff in Ha0.
        destruct Ha0 as ((fs_p & Hp) & _ & Hpi).
        destruct (activeF_merge _ _ _ _ _ _ _ _ _ HW Hp Hd Hpi)
          as (vs' & fs' & Hm & Hx' & Hs & Ha').
        exact (EncFIntF _ S pi n v m vs' fs' u f Hm Hx' Ha' (Hs _ Hf)).
      - pose proof Ha as Ha0; apply Wide.Reduction.activeb_iff in Ha0.
        destruct Ha0 as ((fs_p & Hp) & _ & Hpi).
        destruct (Wide.Feature.FSet.mem f fs_p) eqn:Em.
        + left; apply Wide.Feature.FSet.mem_spec in Em.
          destruct (activeA_merge _ _ _ _ _ _ _ _ _ _ HW Hp Em Hd Hpi)
            as (vs' & fs' & Hm & Hx' & _ & Ha').
          exact (EncAInt _ S pi n v f m vs' fs' u Hm Hx' Ha').
        + right; exists n, v, f, m, vs, fs, fs_p.
          split; [exact Hd |]; split; [exact Hpi |]; split; [exact Hp |].
          split; [intro Hin; apply Wide.Feature.FSet.mem_spec in Hin;
                  congruence |].
          left; reflexivity.
      - pose proof Ha as Ha0; apply Wide.Reduction.activeb_iff in Ha0.
        destruct Ha0 as ((fs_p & Hp) & _ & Hpi).
        destruct (Wide.Feature.FSet.mem f fs_p) eqn:Em.
        + left; apply Wide.Feature.FSet.mem_spec in Em.
          destruct (activeA_merge _ _ _ _ _ _ _ _ _ _ HW Hp Em Hd Hpi)
            as (vs' & fs' & Hm & Hx' & Hs & Ha').
          exact (EncAIntA _ S pi n v f m vs' fs' u f' Hm Hx' Ha' (Hs _ Hf)).
        + right; exists n, v, f, m, vs, fs, fs_p.
          split; [exact Hd |]; split; [exact Hpi |]; split; [exact Hp |].
          split; [intro Hin; apply Wide.Feature.FSet.mem_spec in Hin;
                  congruence |].
          right; exists f'; reflexivity.
    Qed.

    (* An encoded intermediate of the family (n, v, m) is a package of S,
       or comes with the family's parent edge and its intermediate. *)
    Lemma encW_fam : forall J S pi q n v m,
        EncW J S pi q -> famOf (fst q) = Some (n, v, m) ->
        (exists p fs, Wide.Feature.FeaturedSet.In (p, fs) S /\
           toCore J p = Some q) \/
        (Wide.ParentRel.In ((NW.Orig m, VW.Orig (snd q)),
                            (NW.Orig n, VW.Orig v)) pi /\
         EncW J S pi (ReducedN.Intermediate n v m, snd q)).
    Proof.
      intros J S pi q n0 v0 m0 H Ef.
      destruct H as [p fs q H E | n v w fs f H Hw Hf
             | n v m vs fs u Hd Hx Ha | n v m vs fs u f Hd Hx Ha Hf
             | n v f m vs fs u Hd Hx Ha | n v f m vs fs u f' Hd Hx Ha Hf];
        cbn [fst snd famOf] in Ef |- *.
      - left; exists p, fs; auto.
      - discriminate Ef.
      - injection Ef as <- <- <-; right.
        apply Wide.Reduction.activeb_iff in Ha as Ha0.
        split; [exact (proj2 (proj2 Ha0)) |].
        exact (EncFInt _ S pi n v m vs fs u Hd Hx Ha).
      - injection Ef as <- <- <-; right.
        apply Wide.Reduction.activeb_iff in Ha as Ha0.
        split; [exact (proj2 (proj2 Ha0)) |].
        exact (EncFInt _ S pi n v m vs fs u Hd Hx Ha).
      - injection Ef as <- <- <-; right.
        apply Wide.Reduction.activeb_iff in Ha as Ha0.
        split; [exact (proj2 (proj2 Ha0)) |].
        exact (EncAInt _ S pi n v f m vs fs u Hd Hx Ha).
      - injection Ef as <- <- <-; right.
        apply Wide.Reduction.activeb_iff in Ha as Ha0.
        split; [exact (proj2 (proj2 Ha0)) |].
        exact (EncAInt _ S pi n v f m vs fs u Hd Hx Ha).
    Qed.

    Theorem merge_lift_sound : forall g I',
        K.Sound (Wide.Merge.merge (lift g I')) I'.
    Proof.
      intros g I' [Sx pi] HWm.
      pose proof (proj1 (Wide.Merge.merge_resolution_iff (lift g I') Sx pi)
                    HWm) as HW.
      destruct (lift_sound g I' (Sx, pi) HW) as [Csub Croot Cclo Cuniq].
      pose proof HW as [_ Hroot _ Hfun _ Hunif _ _].
      cbn [fst snd] in Hroot, Hfun, Hunif.
      constructor.
      - intros q Hq; apply mem_encodeW in Hq; apply Csub.
        apply mem_encodeW; exact (encW_merge_sub _ _ _ _ Hq).
      - apply mem_encodeW; cbn [fst snd].
        apply (EncPkg _ _ _ _ _ _ Hroot); rewrite toCore_merge.
        exact (toCore_fromL g I' _).
      - intros q Hq h ws Hd; apply mem_encodeW in Hq; cbn [fst snd] in Hq.
        pose proof (encW_merge_sub _ _ _ _ Hq) as Hq0.
        destruct (Cclo q (proj2 (mem_encodeW (lift g I') (Sx, pi) q) Hq0)
                    h ws Hd)
          as [u [Hu Hhu]].
        exists u; split; [exact Hu |].
        apply mem_encodeW in Hhu; cbn [fst snd] in Hhu.
        apply mem_encodeW; cbn [fst snd].
        destruct (encW_merge_up _ _ _ _ HWm Hhu)
          as [He | (n & v & f & m & vs & fs & fs_p & Hd0 & Hpi0 & Hp0
                    & Hnf & Hh)];
          [exact He |].
        cbn [fst snd] in Hpi0, Hh.
        destruct (recDepA g I' _ _ _ _ _ _ Hd0) as (Hg & _).
        pose proof Hg as Hg'; apply famGood_spec in Hg'.
        destruct Hg' as (Hn & _ & _ & Hin & _).
        assert (HqR := enc_real g I' _ _ _ HW Hq0).
        assert (Hfi : famIs h n v m = true)
          by (apply famIs_spec; destruct Hh as [-> | [f' ->]]; reflexivity).
        pose proof (Hin _ _ _ HqR Hd Hfi) as HA.
        destruct (enc_view g I' _ _ _ HW Hq0)
          as [(fs1 & S1 & K1 & _)
             | [(n1 & f1 & w1 & v1 & fs1 & E1 & S1 & F1 & G1 & _)
             | (n1 & v1 & m1 & Ef1 & G1 & P1 & _)]].
        + destruct (allowed_kept g I' _ _ _ _ _ Hg K1 HA Hfi) as [-> Hh2].
          assert (Eh : h = ReducedN.Intermediate n v m).
          { destruct Hh as [E | [f' E]]; [exact E |].
            destruct Hh2 as [E' | [f'' E']]; rewrite E in E';
              discriminate E'. }
          subst h.
          rewrite (fromL_go g I' n v (proj2 (nameGood_spec g I' n) Hn))
            in S1.
          assert (Hdep : Wide.Feature.ParameterisedDependencyRel.In
              ((NW.Orig n, VW.Orig v), (NW.Orig m, (VSW ws,
                 embedFS (Lifting.gatherF (C.inst_deps I') (go g n v) n v m
                            ws))))
              (Wide.inst_depsF (lift g I'))).
          { apply depF_lift; left; apply mem_recF; exists n, v, m, ws.
            split; [left; exact Hd |]; split; [exact Hg | reflexivity]. }
          destruct (activeF_merge _ _ _ _ _ _ _ _ _ HWm S1 Hdep Hpi0)
            as (vs' & fs' & Hm & Hx' & _ & Ha').
          exact (EncFInt _ _ _ n v m vs' fs' u Hm Hx' Ha').
        + subst q.
          destruct (allowed_gfp g I' _ _ _ _ _ _ _ _ HA Hfi) as [Eq Hh2].
          unfold gfp in Eq; injection Eq as -> -> ->.
          destruct Hh2 as [-> | [f' ->]].
          * assert (Hdep : Wide.Feature.AdditionalDependencyRel.In
                (((NW.Orig n, VW.Orig v), f1), (NW.Orig m, (VSW ws,
                   embedFS (Lifting.gatherA (C.inst_deps I') (gfp g n f1 v)
                              n v f1 m ws))))
                (Wide.inst_depsA (lift g I'))).
            { apply depA_lift; left; apply mem_recA.
              exists n, v, f1, m, ws.
              split; [left; exact Hd |]; split; [exact Hg | reflexivity]. }
            destruct (activeA_merge _ _ _ _ _ _ _ _ _ _ HWm S1 F1 Hdep Hpi0)
              as (vs' & fs' & Hm & Hx' & _ & Ha').
            exact (EncAInt _ _ _ n v f1 m vs' fs' u Hm Hx' Ha').
          * exfalso; destruct Hh as [E | [f'' E]]; [discriminate E |].
            injection E as <- _; rewrite (Hunif _ _ _ _ S1 Hp0) in F1.
            exact (Hnf F1).
        + assert (Eh : famIs (fst q) n v m = true /\
                       h = ReducedN.Intermediate n v m).
          { destruct Hh as [Eh | [f' Eh]]; subst h; unfold allowedIn in HA.
            - destruct (pkEqb q (go g n v)) eqn:Ep.
              + apply pkEqb_true_iff in Ep; subst q.
                cbn [go fst famOf] in Ef1; discriminate Ef1.
              + destruct q as [[nO | a b | a b c | a b c | a b c d
                                | a b c d e] uq];
                  cbn [fst famOf orb] in Ef1, HA |- *;
                  try discriminate Ef1; try discriminate HA; auto.
            - exfalso; apply andb_true_iff in HA; destruct HA as [Ep _].
              apply pkEqb_true_iff in Ep; subst q.
              cbn [gfp fst famOf] in Ef1; discriminate Ef1. }
          destruct Eh as [Ef Eh]; subst h; apply famIs_spec in Ef.
          rewrite Ef in Ef1; injection Ef1 as <- <- <-.
          destruct (encW_fam _ _ _ _ _ _ _ Hq Ef)
            as [(p & fs2 & Hp & Ec) | [Hpi1 Hi]].
          * exfalso; destruct HWm as [Hsub _ _ _ _ _ _ _].
            cbn [fst] in Hsub; pose proof (Hsub _ _ Hp) as Hr.
            cbn [Wide.Merge.merge lift Wide.inst_real] in Hr.
            apply mem_liftReal in Hr; destruct Hr as (q1 & _ & Hk & ->).
            rewrite toCore_merge, toCore_fromL in Ec; injection Ec as ->.
            destruct q as [hq uq]; cbn [fst] in Ef.
            rewrite (keptL_inter _ _ _ _ _ _ _ Ef G1) in Hk.
            discriminate Hk.
          * pose proof (Hfun _ _ _ _ Hpi0 Hpi1) as E; injection E as E.
            rewrite E; exact Hi.
      - intros h u1 u2 H1 H2; apply mem_encodeW in H1, H2.
        apply (Cuniq h u1 u2); apply mem_encodeW;
          [exact (encW_merge_sub _ _ _ _ H1)
          | exact (encW_merge_sub _ _ _ _ H2)].
    Qed.

    (* Decode: the merge keeps every set decode reads but the parents'
       version sets. *)
    Lemma recInt_merge : forall J n v m,
        recInt (Wide.Merge.merge J) n v m = recInt J n v m.
    Proof.
      intros J n v m; unfold recInt; f_equal; apply Bool.eq_iff_eq_true.
      - rewrite !Wide.Feature.ParameterisedDependencyRel.exists_spec'.
        split; intros [[p [a [vs fs]]] [Hd Hb]].
        + destruct (mergeF_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] _].
          exists (p, (a, (vs0, fs0))); split; [exact Hd0 | exact Hb].
        + destruct (mergeF_in _ _ _ _ _ Hd) as (vs' & fs' & Hm & _).
          exists (p, (a, (vs', fs'))); split; [exact Hm | exact Hb].
      - rewrite !Wide.Feature.AdditionalDependencyRel.exists_spec'.
        split; intros [[k [a [vs fs]]] [Hd Hb]].
        + destruct (mergeA_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] _].
          exists (k, (a, (vs0, fs0))); split; [exact Hd0 | exact Hb].
        + destruct (mergeA_in _ _ _ _ _ Hd) as (vs' & fs' & Hm & _).
          exists (k, (a, (vs', fs'))); split; [exact Hm | exact Hb].
    Qed.

    Lemma recIntF_merge : forall J n v m f,
        recIntF (Wide.Merge.merge J) n v m f = recIntF J n v m f.
    Proof.
      intros J n v m f; unfold recIntF; apply Bool.eq_iff_eq_true.
      rewrite !Wide.Feature.ParameterisedDependencyRel.exists_spec'.
      split; intros [[p [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb;
        apply andb_true_iff in Hb; destruct Hb as [Hb Hf];
        apply Wide.Feature.FSet.mem_spec in Hf.
      - destruct (mergeF_inv _ _ _ _ _ Hd) as [_ [_ Hex]].
        destruct (Hex _ Hf) as (vs0 & fs0 & Hd0 & Hf0).
        exists (p, (a, (vs0, fs0))); split; [exact Hd0 | cbn beta iota].
        apply andb_true_iff; split; [exact Hb |].
        apply Wide.Feature.FSet.mem_spec; exact Hf0.
      - destruct (mergeF_in _ _ _ _ _ Hd) as (vs' & fs' & Hm & Hs).
        exists (p, (a, (vs', fs'))); split; [exact Hm | cbn beta iota].
        apply andb_true_iff; split; [exact Hb |].
        apply Wide.Feature.FSet.mem_spec; exact (Hs _ Hf).
    Qed.

    Lemma recIntA_merge : forall J n v f m f',
        recIntA (Wide.Merge.merge J) n v f m f' = recIntA J n v f m f'.
    Proof.
      intros J n v f m f'; unfold recIntA; apply Bool.eq_iff_eq_true.
      rewrite !Wide.Feature.AdditionalDependencyRel.exists_spec'.
      split; intros [[[p f0] [a [vs fs]]] [Hd Hb]]; cbn beta iota in Hb;
        apply andb_true_iff in Hb; destruct Hb as [Hb Hf];
        apply Wide.Feature.FSet.mem_spec in Hf.
      - destruct (mergeA_inv _ _ _ _ _ Hd) as [_ [_ Hex]].
        destruct (Hex _ Hf) as (vs0 & fs0 & Hd0 & Hf0).
        exists ((p, f0), (a, (vs0, fs0))); split; [exact Hd0 | cbn beta iota].
        apply andb_true_iff; split; [exact Hb |].
        apply Wide.Feature.FSet.mem_spec; exact Hf0.
      - destruct (mergeA_in _ _ _ _ _ Hd) as (vs' & fs' & Hm & Hs).
        exists ((p, f0), (a, (vs', fs'))); split; [exact Hm | cbn beta iota].
        apply andb_true_iff; split; [exact Hb |].
        apply Wide.Feature.FSet.mem_spec; exact (Hs _ Hf).
    Qed.

    Lemma recognised_merge : forall J q,
        recognised (Wide.Merge.merge J) q = recognised J q.
    Proof.
      intros J [[nO | n w | n f w | n v m | n v m f | n v f m f'] u];
        cbn [recognised].
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - apply recInt_merge.
      - apply recIntF_merge.
      - apply recIntA_merge.
    Qed.

    Lemma kept_merge : forall J q, kept (Wide.Merge.merge J) q = kept J q.
    Proof.
      intros J q; unfold kept; rewrite recognised_merge; reflexivity.
    Qed.

    Lemma decSet_merge : forall J S',
        decSet (Wide.Merge.merge J) S' = decSet J S'.
    Proof.
      intros J S'; apply Wide.Feature.FeaturedSet.ext; intros [p fs].
      rewrite !mem_decSet; split; intros (q & Hq & Hk & E1 & E2);
        exists q; split; try exact Hq.
      - rewrite kept_merge in Hk; split; [exact Hk |].
        split; [exact E1 | exact E2].
      - rewrite kept_merge; split; [exact Hk |].
        split; [exact E1 | exact E2].
    Qed.

    Lemma inDec_merge : forall J S' p,
        inDec (Wide.Merge.merge J) S' p = inDec J S' p.
    Proof.
      intros J S' p; unfold inDec; rewrite toCore_merge.
      destruct (toCore J p) as [q |]; [| reflexivity].
      rewrite kept_merge; reflexivity.
    Qed.

    Lemma hasFeat_merge : forall J S' p f,
        hasFeat (Wide.Merge.merge J) S' p f = hasFeat J S' p f.
    Proof.
      intros J S' p f; unfold hasFeat; rewrite inDec_merge; reflexivity.
    Qed.

    Lemma decSet_inDec : forall J S' p fs,
        Wide.Feature.FeaturedSet.In (p, fs) (decSet J S') ->
        inDec J S' p = true.
    Proof.
      intros J S' p fs H; apply mem_decSet in H.
      destruct H as (q & Hq & Hk & -> & _).
      unfold inDec; rewrite toCore_fromCore.
      apply C.PackageSet.mem_spec in Hq; rewrite Hq, WPEqb.eqb_refl, Hk.
      reflexivity.
    Qed.

    Lemma inDec_orig : forall J S' n v w,
        inDec J S' (NW.Orig n, VW.Orig v) = true -> granAt J v = Some w ->
        C.PackageSet.In (ReducedN.GranularOrig n w, v) S'.
    Proof.
      intros J S' n v w H Eg; unfold inDec, toCore in H; cbn beta iota in H.
      rewrite Eg in H; cbn beta iota in H.
      apply andb_true_iff in H; destruct H as [H _].
      apply andb_true_iff in H; destruct H as [H _].
      apply C.PackageSet.mem_spec; exact H.
    Qed.

    Lemma decSet_feat : forall J S' p fs f,
        Wide.Feature.FeaturedSet.In (p, fs) (decSet J S') ->
        Wide.Feature.FSet.In f fs -> hasFeat J S' p f = true.
    Proof.
      intros J S' p fs f H Hf.
      pose proof (decSet_inDec _ _ _ _ H) as Hin.
      apply mem_decSet in H; destruct H as (q & Hq & Hk & -> & ->).
      destruct q as [[nO | n w | n f0 w | n v m | n v m f0 | n v f0 m f1] u];
        cbn [featsDec] in Hf; try destruct (Wide.Feature.FSet.empty_spec Hf).
      destruct (origAt J n w u) eqn:Eo; cbn beta iota in Hf;
        [| destruct (Wide.Feature.FSet.empty_spec Hf)].
      apply mem_featsW in Hf; destruct Hf as [Hg Hr].
      cbn [fromCore] in Hin |- *; rewrite Eo in Hin |- *.
      cbn beta iota in Hin |- *.
      unfold origAt, atGran in Eo; apply andb_true_iff in Eo.
      destruct Eo as [_ Eo].
      destruct (granAt J u) as [w' |] eqn:Eg; [| discriminate Eo].
      apply GEqb.eqb_true_iff in Eo; subst w'.
      unfold hasFeat; rewrite Hin; cbn beta iota; rewrite Eg; cbn beta iota.
      apply C.PackageSet.mem_spec in Hg; rewrite Hg, Hr; reflexivity.
    Qed.

    Lemma hasFeat_orig : forall J S' n v w f,
        hasFeat J S' (NW.Orig n, VW.Orig v) f = true ->
        granAt J v = Some w ->
        C.PackageSet.In (ReducedN.GranularFeaturePackage n f w, v) S'.
    Proof.
      intros J S' n v w f H Eg; unfold hasFeat in H; cbn beta iota in H.
      rewrite Eg in H; cbn beta iota in H.
      apply andb_true_iff in H; destruct H as [_ H].
      apply andb_true_iff in H; destruct H as [H _].
      apply C.PackageSet.mem_spec; exact H.
    Qed.

    Lemma decPi_merge_sub : forall J S' e,
        Wide.ParentRel.In e (decPi (Wide.Merge.merge J) S') ->
        Wide.ParentRel.In e (decPi J S').
    Proof.
      intros J S' e H; apply mem_decPi in H; apply mem_decPi.
      destruct H as [(n & v & w & m & vs & fs & Hd & Eg & Hs & He)
             | [(p & a & vs & fs & Hd & Ho & Hp & He)
             | [(n & v & w & f & m & vs & fs & Hd & Eg & Hs & He)
             | (p & f & a & vs & fs & Hd & Ho & Hp & He)]]].
      - destruct (mergeF_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] [Hall _]].
        left; exists n, v, w, m, vs0, fs0.
        split; [exact Hd0 |].
        split; [rewrite <- (granAt_merge J); exact Eg |].
        split; [exact Hs |].
        apply mem_chosenInt in He; apply mem_chosenInt.
        destruct He as (u & -> & Hx & Hi); exists u.
        split; [reflexivity |].
        split; [exact (proj1 (Hall _ _ Hd0) _ Hx) | exact Hi].
      - destruct (mergeF_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] [Hall _]].
        right; left; exists p, a, vs0, fs0.
        split; [exact Hd0 |]; split; [exact Ho |].
        split; [rewrite <- (inDec_merge J); exact Hp |].
        apply mem_chosenAny in He; apply mem_chosenAny.
        destruct He as (x & -> & Hx & Hi); exists x.
        split; [reflexivity |].
        split; [exact (proj1 (Hall _ _ Hd0) _ Hx) |].
        rewrite <- (inDec_merge J); exact Hi.
      - destruct (mergeA_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] [Hall _]].
        right; right; left; exists n, v, w, f, m, vs0, fs0.
        split; [exact Hd0 |].
        split; [rewrite <- (granAt_merge J); exact Eg |].
        split; [exact Hs |].
        apply mem_chosenInt in He; apply mem_chosenInt.
        destruct He as (u & -> & Hx & Hi); exists u.
        split; [reflexivity |].
        split; [exact (proj1 (Hall _ _ Hd0) _ Hx) | exact Hi].
      - destruct (mergeA_inv _ _ _ _ _ Hd) as [[vs0 [fs0 Hd0]] [Hall _]].
        right; right; right; exists p, f, a, vs0, fs0.
        split; [exact Hd0 |]; split; [exact Ho |].
        split; [rewrite <- (hasFeat_merge J); exact Hp |].
        apply mem_chosenAny in He; apply mem_chosenAny.
        destruct He as (x & -> & Hx & Hi); exists x.
        split; [reflexivity |].
        split; [exact (proj1 (Hall _ _ Hd0) _ Hx) |].
        rewrite <- (inDec_merge J); exact Hi.
    Qed.

    (* A parent edge decode picks at J for a chosen package's merged
       dependency, decode picks at the merge too. *)
    Lemma decPi_merge_keep : forall J S' p a x,
        inDec J S' p = true ->
        Wide.ParentRel.In ((a, x), p) (decPi J S') ->
        (forall n v w, p = (NW.Orig n, VW.Orig v) -> granAt J v = Some w ->
         forall m u,
         C.PackageSet.In (ReducedN.Intermediate n v m, u) S' ->
         a = NW.Orig m -> x = VW.Orig u ->
         Wide.ParentRel.In ((a, x), p) (decPi (Wide.Merge.merge J) S')) ->
        (OrigDep p a = false -> inDec J S' (a, x) = true ->
         Wide.ParentRel.In ((a, x), p) (decPi (Wide.Merge.merge J) S')) ->
        Wide.ParentRel.In ((a, x), p) (decPi (Wide.Merge.merge J) S').
    Proof.
      intros J S' p a x Hin He HO HC; apply mem_decPi in He.
      destruct He as [(n & v & w & m & vs0 & fs0 & _ & Eg & _ & He)
             | [(p0 & a0 & vs0 & fs0 & _ & Ho & _ & He)
             | [(n & v & w & f & m & vs0 & fs0 & _ & Eg & _ & He)
             | (p0 & f & a0 & vs0 & fs0 & _ & Ho & _ & He)]]].
      - apply mem_chosenInt in He; destruct He as (u & E & _ & Hi).
        injection E as Ea Ex Ep; exact (HO n v w Ep Eg m u Hi Ea Ex).
      - apply mem_chosenAny in He; destruct He as (x0 & E & _ & Hi).
        injection E as <- <- <-; exact (HC Ho Hi).
      - apply mem_chosenInt in He; destruct He as (u & E & _ & Hi).
        injection E as Ea Ex Ep; exact (HO n v w Ep Eg m u Hi Ea Ex).
      - apply mem_chosenAny in He; destruct He as (x0 & E & _ & Hi).
        injection E as <- <- <-; exact (HC Ho Hi).
    Qed.

    Lemma decPi_merge_keepF : forall J S' p fs_p a vs fs x,
        Wide.Feature.FeaturedSet.In (p, fs_p) (decSet J S') ->
        Wide.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
          (Wide.inst_depsF (Wide.Merge.merge J)) ->
        Wide.VSet.In x vs ->
        Wide.ParentRel.In ((a, x), p) (decPi J S') ->
        Wide.ParentRel.In ((a, x), p) (decPi (Wide.Merge.merge J) S').
    Proof.
      intros J S' p fs_p a vs fs x Hp Hd Hx He.
      pose proof (decSet_inDec _ _ _ _ Hp) as Hin.
      apply (decPi_merge_keep _ _ _ _ _ Hin He).
      - intros n v w -> Eg m u Hi -> ->; apply mem_decPi; left.
        exists n, v, w, m, vs, fs; split; [exact Hd |].
        split; [rewrite granAt_merge; exact Eg |].
        split; [exact (inDec_orig _ _ _ _ _ Hin Eg) |].
        apply mem_chosenInt; exists u; auto.
      - intros Ho Hi; apply mem_decPi; right; left.
        exists p, a, vs, fs; split; [exact Hd |]; split; [exact Ho |].
        split; [rewrite inDec_merge; exact Hin |].
        apply mem_chosenAny; exists x; split; [reflexivity |].
        split; [exact Hx | rewrite inDec_merge; exact Hi].
    Qed.

    Lemma decPi_merge_keepA : forall J S' p fs_p f a vs fs x,
        Wide.Feature.FeaturedSet.In (p, fs_p) (decSet J S') ->
        Wide.Feature.FSet.In f fs_p ->
        Wide.Feature.AdditionalDependencyRel.In ((p, f), (a, (vs, fs)))
          (Wide.inst_depsA (Wide.Merge.merge J)) ->
        Wide.VSet.In x vs ->
        Wide.ParentRel.In ((a, x), p) (decPi J S') ->
        Wide.ParentRel.In ((a, x), p) (decPi (Wide.Merge.merge J) S').
    Proof.
      intros J S' p fs_p f a vs fs x Hp Hf Hd Hx He.
      pose proof (decSet_inDec _ _ _ _ Hp) as Hin.
      pose proof (decSet_feat _ _ _ _ _ Hp Hf) as Hh.
      apply (decPi_merge_keep _ _ _ _ _ Hin He).
      - intros n v w -> Eg m u Hi -> ->; apply mem_decPi; right; right; left.
        exists n, v, w, f, m, vs, fs; split; [exact Hd |].
        split; [rewrite granAt_merge; exact Eg |].
        split; [exact (hasFeat_orig _ _ _ _ _ _ Hh Eg) |].
        apply mem_chosenInt; exists u; auto.
      - intros Ho Hi; apply mem_decPi; right; right; right.
        exists p, f, a, vs, fs; split; [exact Hd |]; split; [exact Ho |].
        split; [rewrite hasFeat_merge; exact Hh |].
        apply mem_chosenAny; exists x; split; [reflexivity |].
        split; [exact Hx | rewrite inDec_merge; exact Hi].
    Qed.

    (* Fewer parent edges, keeping a witness for each dependency. *)
    Lemma res_narrow : forall J S pi pi',
        Wide.IsResolution J S pi ->
        (forall e, Wide.ParentRel.In e pi' -> Wide.ParentRel.In e pi) ->
        (forall p fs_p a vs fs x, Wide.Feature.FeaturedSet.In (p, fs_p) S ->
           Wide.Feature.ParameterisedDependencyRel.In (p, (a, (vs, fs)))
             (Wide.inst_depsF J) ->
           Wide.VSet.In x vs -> Wide.ParentRel.In ((a, x), p) pi ->
           Wide.ParentRel.In ((a, x), p) pi') ->
        (forall p fs_p f a vs fs x,
           Wide.Feature.FeaturedSet.In (p, fs_p) S ->
           Wide.Feature.FSet.In f fs_p ->
           Wide.Feature.AdditionalDependencyRel.In ((p, f), (a, (vs, fs)))
             (Wide.inst_depsA J) ->
           Wide.VSet.In x vs -> Wide.ParentRel.In ((a, x), p) pi ->
           Wide.ParentRel.In ((a, x), p) pi') ->
        Wide.IsResolution J S pi'.
    Proof.
      intros J S pi pi' [Hsub Hroot [Hcf Hca] Hfun Hgran Hunif Hsupp Hps]
        Hle HkF HkA.
      constructor; try assumption.
      - split.
        + intros p fs_p Hp a vs fs Hd.
          destruct (Hcf _ _ Hp _ _ _ Hd) as (x & Hx & HS & Hpi).
          exists x; split; [exact Hx |].
          split; [exact HS | exact (HkF _ _ _ _ _ _ Hp Hd Hx Hpi)].
        + intros p fs_p Hp f Hf a vs fs Hd.
          destruct (Hca _ _ Hp _ Hf _ _ _ Hd) as (x & Hx & HS & Hpi).
          exists x; split; [exact Hx |].
          split; [exact HS | exact (HkA _ _ _ _ _ _ _ Hp Hf Hd Hx Hpi)].
      - intros n v v' p H1 H2; exact (Hfun _ _ _ _ (Hle _ H1) (Hle _ H2)).
      - intros q p H; exact (Hps _ _ (Hle _ H)).
    Qed.

    Theorem merge_complete : forall J I', K.Complete J I' ->
        K.Complete (Wide.Merge.merge J) I'.
    Proof.
      intros J I' Hc S' HS'.
      pose proof (proj2 (Wide.Merge.merge_resolution_iff J (decSet J S')
                           (decPi J S')) (Hc S' HS')) as H.
      change (Wide.IsResolution (Wide.Merge.merge J)
                (decSet (Wide.Merge.merge J) S')
                (decPi (Wide.Merge.merge J) S')).
      rewrite decSet_merge; apply (res_narrow _ _ _ _ H).
      - apply decPi_merge_sub.
      - intros p fs_p a vs fs x Hp Hd Hx Hpi.
        exact (decPi_merge_keepF _ _ _ _ _ _ _ _ Hp Hd Hx Hpi).
      - intros p fs_p f a vs fs x Hp Hf Hd Hx Hpi.
        exact (decPi_merge_keepA _ _ _ _ _ _ _ _ _ Hp Hf Hd Hx Hpi).
    Qed.

    (* Merged, the lift is correct with its own codec too. *)
    Theorem merge_lift_correct_own : forall g I',
        C.AsCalculus.FunctionalInName I' ->
        K.Sound (Wide.Merge.merge (lift g I')) I' /\
        K.Complete (Wide.Merge.merge (lift g I')) I'.
    Proof.
      intros g I' Hfn; split; [apply merge_lift_sound |].
      apply merge_complete; exact (proj2 (lift_correct g I' Hfn)).
    Qed.

    Corollary embedW_correct : forall I, RoundTripHyp I ->
        K.Sound (embedW (normalForm I)) (reduce I) /\
        K.Complete (embedW (normalForm I)) (reduce I).
    Proof.
      intros I H; rewrite <- (lift_round_trip I H).
      split; [apply lift_sound | apply lift_complete].
    Qed.
  End Lift.

  Module Merged := K.Merged Lift.
End CarryConcurrentFeature.

Module NatCarry := CarryConcurrentFeature Nat_as_OT Nat_as_OT BoolOT
  Nat_as_OT.

(* Encode at the normal form is not encode at I, even on a resolution of
   I: (1,1) has feature true unchosen, with two additional dependencies on
   2 at 1, wanting true and false.  The normal form merges them, so its
   encode needs (2,1) to have both features before it adds the feature
   intermediate for true; I's needs only true. *)
Module EncodeAtI.
  Import ListNotations.
  Module CF := NatCarry.CF.
  Module Ft := NatCarry.CF.Feature.
  Module C := NatCarry.CF.Reduction.Reduced.

  Definition g0 (_ : nat) : nat := 0.
  Definition I0 : CF.Inst :=
    CF.MkInst (CF.PackageSet.ofList [(1, 1); (2, 1)])
      (Ft.SupportRel.ofList [((2, 1), true)])
      Ft.ParameterisedDependencyRel.empty
      (Ft.AdditionalDependencyRel.ofList
         [(((1, 1), true), (2, (CF.VSet.ofList [1], Ft.FSet.ofList [true])));
          (((1, 1), true), (2, (CF.VSet.ofList [1], Ft.FSet.ofList [false])))])
      g0 (1, 1).
  Definition x0 : CF.AsReduction.Resolution :=
    (Ft.FeaturedSet.ofList [((1, 1), Ft.FSet.empty);
                            ((2, 1), Ft.FSet.ofList [true])],
     CF.ParentRel.ofList [((2, 1), (1, 1))]).
  Definition q0 : C.Package.t :=
    (CF.Reduction.ReducedN.IntermediateA 1 1 true 2 true, 1).

  Example differs :
    C.PackageSet.mem q0 (CF.AsReduction.encode I0 x0) = true /\
    C.PackageSet.mem q0
      (CF.AsReduction.encode (CF.Reduction.Lifting.normalForm I0) x0) = false.
  Proof. split; vm_compute; reflexivity. Qed.

  Theorem x0_resolution : CF.AsReduction.IsResolution I0 x0.
  Proof.
    unfold CF.AsReduction.IsResolution, I0, x0; cbn [fst snd].
    constructor; cbn [CF.inst_real CF.inst_support CF.inst_depsF
                      CF.inst_depsA CF.inst_gran CF.inst_root].
    - intros p fs H; apply Ft.FeaturedSet.mem_ofList in H.
      apply CF.PackageSet.mem_ofList.
      destruct H as [E | [E | []]]; injection E as <- _; cbn; auto.
    - apply Ft.FeaturedSet.mem_ofList; left; reflexivity.
    - split.
      + intros p fs_p _ n vs fs H.
        destruct (Ft.ParameterisedDependencyRel.empty_spec H).
      + intros p fs_p Hp f Hf n vs fs Ha.
        apply Ft.FeaturedSet.mem_ofList in Hp.
        destruct Hp as [E | [E | []]]; injection E as <- <-.
        * destruct (Ft.FSet.empty_spec Hf).
        * apply Ft.FSet.mem_ofList in Hf; destruct Hf as [<- | []].
          apply Ft.AdditionalDependencyRel.mem_ofList in Ha.
          destruct Ha as [E | [E | []]]; discriminate E.
    - intros n v v' p H1 H2; apply CF.ParentRel.mem_ofList in H1, H2.
      destruct H1 as [E1 | []], H2 as [E2 | []]; congruence.
    - intros n v v' fs fs' H1 H2 Hne.
      apply Ft.FeaturedSet.mem_ofList in H1, H2; exfalso.
      destruct H1 as [E1 | [E1 | []]], H2 as [E2 | [E2 | []]];
        apply Hne; congruence.
    - intros n v fs fs' H1 H2; apply Ft.FeaturedSet.mem_ofList in H1, H2.
      destruct H1 as [E1 | [E1 | []]], H2 as [E2 | [E2 | []]]; congruence.
    - intros p fs f Hp Hf; apply Ft.FeaturedSet.mem_ofList in Hp.
      destruct Hp as [E | [E | []]]; injection E as <- <-.
      + destruct (Ft.FSet.empty_spec Hf).
      + apply Ft.FSet.mem_ofList in Hf; destruct Hf as [<- | []].
        apply Ft.SupportRel.mem_ofList; left; reflexivity.
    - intros q p H; apply CF.ParentRel.mem_ofList in H.
      destruct H as [E | []]; injection E as <- <-.
      split; [exists (Ft.FSet.ofList [true]) | exists Ft.FSet.empty];
        apply Ft.FeaturedSet.mem_ofList; cbn; auto.
  Qed.

  Theorem encode_at_I_differs :
      CF.AsReduction.encode (CF.Reduction.Lifting.normalForm I0) x0 <>
      CF.AsReduction.encode I0 x0.
  Proof.
    intro E; destruct differs as [H1 H2]; rewrite E in H2; congruence.
  Qed.
End EncodeAtI.

(* The lift on core instances the reduction never produces.  These and the
   resolutions on both sides are checked in
   test/theories/CarryConcurrentFeatureExamples.v. *)
Module Examples.
  Import ListNotations NatCarry CF.Reduction Codec Lift.

  Definition g0 (_ : nat) : nat := 0.
  Definition o (n v : nat) : C.Package.t := (ReducedN.GranularOrig n 0, v).
  Definition wo (n v : nat) : Wide.Package.t := (NW.Orig n, VW.Orig v).
  Definition wc (q : C.Package.t) : Wide.Package.t :=
    (NW.Carried (fst q), VW.Carried (snd q)).
  Definition peq (p q : Wide.Package.t) : bool :=
    match Wide.Package.compare p q with Eq => true | _ => false end.
  Definition mkCore Rl Dl r : C.Inst :=
    C.MkInst (C.PackageSet.ofList Rl) (C.DependencyRel.ofList Dl) r.

  (* (b') An edge from (1,1) straight to 2, which no intermediate carries.
     Name 1 is carried, and name 2 stays recognised. *)
  Definition cb' := mkCore [o 1 1; o 2 1]
    [(o 1 1, (ReducedN.GranularOrig 2 0, C.VSet.ofList [1]))] (o 1 1).
  Example b'_lift :
    Wide.PackageSet.mem (wc (o 1 1)) (Wide.inst_real (lift g0 cb')) &&
    Wide.PackageSet.mem (wo 2 1) (Wide.inst_real (lift g0 cb')) &&
    peq (Wide.inst_root (lift g0 cb')) (wc (o 1 1)) = true.
  Proof. reflexivity. Qed.

  (* (e) A carried package needs two granules of name 2, at g = identity.
     W would make one parent choose one version of 2, so name 2 is
     carried. *)
  Definition ce := mkCore
    [(ReducedN.GranularOrig 5 7, 1); (ReducedN.GranularOrig 2 1, 1);
     (ReducedN.GranularOrig 2 2, 2)]
    [((ReducedN.GranularOrig 5 7, 1),
      (ReducedN.GranularOrig 2 1, C.VSet.ofList [1]));
     ((ReducedN.GranularOrig 5 7, 1),
      (ReducedN.GranularOrig 2 2, C.VSet.ofList [2]))]
    (ReducedN.GranularOrig 5 7, 1).
  Example e_lift :
    Wide.PackageSet.mem (wc (ReducedN.GranularOrig 2 1, 1))
      (Wide.inst_real (lift (fun v => v) ce)) &&
    Wide.PackageSet.mem (wc (ReducedN.GranularOrig 2 2, 2))
      (Wide.inst_real (lift (fun v => v) ce)) = true.
  Proof. reflexivity. Qed.

  (* (o) A name another ecosystem brings into the core, Orig 7.  The lift
     carries it, and (1,1)'s edge into it, as it carries any name it does
     not recognise; name 1 stays recognised. *)
  Definition co := mkCore [o 1 1; (ReducedN.Orig 7, 3)]
    [(o 1 1, (ReducedN.Orig 7, C.VSet.ofList [3]))] (o 1 1).
  Example o_lift :
    Wide.PackageSet.mem (wo 1 1) (Wide.inst_real (lift g0 co)) &&
    Wide.PackageSet.mem (wc (ReducedN.Orig 7, 3))
      (Wide.inst_real (lift g0 co)) &&
    Wide.Feature.ParameterisedDependencyRel.mem
      (wo 1 1, (NW.Carried (ReducedN.Orig 7),
                (Wide.VSet.ofList [VW.Carried 3], Wide.Feature.FSet.empty)))
      (Wide.inst_depsF (lift g0 co)) = true.
  Proof. reflexivity. Qed.
End Examples.
