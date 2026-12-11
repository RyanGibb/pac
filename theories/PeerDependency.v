From Stdlib Require Import MSets.
From PackageCalculus Require Import Prelude Concurrent.
From PackageCalculus Require Signatures.

Module PeerDependency (N V : UsualOrderedType) (G : UsualOrderedType).
  Module Concurrent := Concurrent N V G.
  Module Source := Concurrent.Source.
  Module Package := Source.Package.
  Module PackageSet := Source.PackageSet.
  Module VSet := Source.VSet.
  Module ParentElt := Concurrent.ParentElt.
  Module ParentRel := Concurrent.ParentRel.

  Module PeerDependencyElt := PairUOT Package Source.Dependee.
  Module PeerDependencyRel := FSetUOT PeerDependencyElt.

  Record Inst : Type := MkInst
    { inst_real : PackageSet.t
    ; inst_deps : Source.DependencyRel.t
    ; inst_peers : PeerDependencyRel.t
    ; inst_gran : V.t -> G.t
    ; inst_root : Package.t }.

  Record IsResolution (I : Inst) (S : PackageSet.t) (pi : ParentRel.t) :
      Prop :=
    { res_concurrent :
        Concurrent.IsResolution
          (Concurrent.MkInst (inst_real I) (inst_deps I) (inst_gran I)
             (inst_root I)) S pi
    ; res_peer_satisfaction :
        forall p, PackageSet.In p S ->
        forall (n : N.t) (vs : VSet.t),
          PeerDependencyRel.In (p, (n, vs)) (inst_peers I) ->
          forall q, ParentRel.In (p, q) pi ->
          forall (us : VSet.t),
            Source.DependencyRel.In (q, (n, us)) (inst_deps I) ->
          forall v, VSet.In v us -> ParentRel.In ((n, v), q) pi ->
            VSet.In v vs }.

  Module Reduction.
    Module PackageEqb := UOTEqb Package.
    Module NEqb := UOTEqb N.
    Definition hasDepOnb (D : Source.DependencyRel.t) (p : Package.t)
        (n : N.t) : bool :=
      Source.DependencyRel.exists_ (fun '(q, (m, _)) =>
          andb (PackageEqb.eqb q p) (NEqb.eqb m n))
        D.

    Lemma hasDepOnb_iff : forall D (p : Package.t) (n : N.t),
        hasDepOnb D p n = true <-> exists vs,
          Source.DependencyRel.In (p, (n, vs)) D.
    Proof.
      intros D p m; unfold hasDepOnb; rewrite Source.DependencyRel.exists_spec'.
      split.
      - intros [[q [m' vs]] [He Hb]]; cbn [fst snd] in Hb.
        rewrite Bool.andb_true_iff, PackageEqb.eqb_true_iff, NEqb.eqb_true_iff
          in Hb.
        destruct Hb as [-> ->]; eauto.
      - intros [vs He]; exists (p, (m, vs)); split; [exact He |].
        cbn [fst snd]; rewrite PackageEqb.eqb_refl, NEqb.eqb_refl; reflexivity.
    Qed.

    Module Reduced := Concurrent.Reduction.Reduced.
    Module ReducedN := Concurrent.Reduction.ReducedN.
    Module ReducedV := Concurrent.Reduction.ReducedV.
    Module SOvtp := Concurrent.Reduction.SOvtp.

    Module SOetp :=
      SetOps PeerDependencyElt Reduced.Package PeerDependencyRel
      Reduced.PackageSet.
    Definition peerReals (D : Source.DependencyRel.t) (Th : PeerDependencyRel.t)
        (n : N.t) (v : V.t) (o : N.t) (u : V.t) : Reduced.PackageSet.t :=
      SOetp.unionMap (fun '(q, (m, ws)) =>
          if Package.eq_dec q (o, u)
          then if hasDepOnb D (n, v) m
               then SOvtp.map (fun w =>
                        (ReducedN.Intermediate n v m, ReducedV.Orig w))
                      ws
               else Reduced.PackageSet.empty
          else Reduced.PackageSet.empty)
        Th.

    Definition peerRealsOfVS (D : Source.DependencyRel.t)
        (Th : PeerDependencyRel.t)
        (n : N.t) (v : V.t) (o : N.t) (us : VSet.t) : Reduced.PackageSet.t :=
      SOvtp.unionMap (peerReals D Th n v o) us.

    Module SOdtp := Concurrent.Reduction.SOdtp.
    Definition reduceRealIntermediate (D : Source.DependencyRel.t) :
        Reduced.PackageSet.t :=
      SOdtp.unionMap (fun '((n, v), (m, vs)) =>
          SOvtp.map (fun u => (ReducedN.Intermediate n v m, ReducedV.Orig u))
            vs)
        D.

    Definition reduceRealPeer (D : Source.DependencyRel.t)
        (Th : PeerDependencyRel.t) : Reduced.PackageSet.t :=
      SOdtp.unionMap (fun '((n, v), (o, us)) => peerRealsOfVS D Th n v o us) D.

    Definition reduceReal (I : Inst) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union
        (Concurrent.Reduction.embedSet (inst_gran I) (inst_real I))
        (Reduced.PackageSet.union (reduceRealIntermediate (inst_deps I))
          (reduceRealPeer (inst_deps I) (inst_peers I))).

    Module SOetd :=
      SetOps PeerDependencyElt Reduced.DependencyElt PeerDependencyRel
      Reduced.DependencyRel.
    Definition peerEdges (D : Source.DependencyRel.t) (Th : PeerDependencyRel.t)
        (n : N.t) (v : V.t) (o : N.t) (u : V.t) : Reduced.DependencyRel.t :=
      SOetd.filterMap (fun '(q, (m, ws)) =>
          if Package.eq_dec q (o, u)
          then if hasDepOnb D (n, v) m
               then Some ((ReducedN.Intermediate n v o, ReducedV.Orig u),
                          (ReducedN.Intermediate n v m,
                           Concurrent.Reduction.embedVS ws))
               else None
          else None)
        Th.

    Module SOvtd := Concurrent.Reduction.SOvtd.
    Definition peerEdgesOfVS (D : Source.DependencyRel.t)
        (Th : PeerDependencyRel.t)
        (n : N.t) (v : V.t) (o : N.t) (us : VSet.t) : Reduced.DependencyRel.t :=
      SOvtd.unionMap (peerEdges D Th n v o) us.

    Module SOdtd := Concurrent.Reduction.SOdtd.
    Definition reduceDepsDepToIntermediate (D : Source.DependencyRel.t)
        (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOdtd.map (fun '((n, v), (m, vs)) =>
          ((ReducedN.Granular n (g v), ReducedV.Orig v),
           (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS vs)))
        D.

    Definition reduceDepsIntermediateToDep (D : Source.DependencyRel.t)
        (g : V.t -> G.t) :
        Reduced.DependencyRel.t :=
      SOdtd.unionMap (fun '((n, v), (m, vs)) =>
          SOvtd.map (fun u =>
              ((ReducedN.Intermediate n v m, ReducedV.Orig u),
               (ReducedN.Granular m (g u),
                 Reduced.VSet.singleton (ReducedV.Orig u))))
            vs)
        D.

    Definition reduceDepsPeer (D : Source.DependencyRel.t)
        (Th : PeerDependencyRel.t) : Reduced.DependencyRel.t :=
      SOdtd.unionMap (fun '((n, v), (o, us)) => peerEdgesOfVS D Th n v o us) D.

    Definition reduceDeps (I : Inst) : Reduced.DependencyRel.t :=
      Reduced.DependencyRel.union
        (reduceDepsDepToIntermediate (inst_deps I) (inst_gran I))
        (Reduced.DependencyRel.union
           (reduceDepsIntermediateToDep (inst_deps I) (inst_gran I))
           (reduceDepsPeer (inst_deps I) (inst_peers I))).

    Module SOdpp := Concurrent.Reduction.SOdpp.
    Module SOvpp := Concurrent.Reduction.SOvpp.
    Definition parents (I : Inst) (S : Reduced.PackageSet.t) : ParentRel.t :=
      SOdpp.unionMap (fun '((n, v), (m, vs)) =>
          SOvpp.filterMap (fun u =>
              if andb (Reduced.PackageSet.mem
                         (ReducedN.Intermediate n v m, ReducedV.Orig u) S)
                   (Reduced.PackageSet.mem
                      (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v) S)
              then Some ((m, u), (n, v))
              else None)
            vs)
        (inst_deps I).

    Lemma mem_parents : forall I S m u n v,
        ParentRel.In ((m, u), (n, v)) (parents I S) <->
        exists vs, Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) /\
          VSet.In u vs /\
          Reduced.PackageSet.In
            (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v) S /\
          Reduced.PackageSet.In (ReducedN.Intermediate n v m, ReducedV.Orig u)
            S.
    Proof.
      intros I S m u n v; unfold parents; rewrite SOdpp.mem_unionMap.
      split.
      - intros [[[n' v'] [m' vs]] [HeD Hh]]; cbn beta iota in Hh.
        apply SOvpp.mem_filterMap_if in Hh; destruct Hh as [u' [Hu [Hb E]]].
        injection E as <- <- <- <-.
        rewrite Bool.andb_true_iff, !Reduced.PackageSet.mem_spec in Hb.
        exists vs; intuition.
      - intros (vs & HD & Hu & HvS & HuS).
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOvpp.mem_filterMap_if; exists u.
        rewrite Bool.andb_true_iff, !Reduced.PackageSet.mem_spec;
          repeat split; auto.
    Qed.

    Lemma mem_reduceRealIntermediate : forall D p,
        Reduced.PackageSet.In p (reduceRealIntermediate D) <->
        exists n v m vs u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\ VSet.In u vs /\
          p = (ReducedN.Intermediate n v m, ReducedV.Orig u).
    Proof.
      intros D p; unfold reduceRealIntermediate; rewrite SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HeD Hh]]; cbn beta iota in Hh.
        apply SOvtp.mem_map in Hh; destruct Hh as [u [Hu ->]].
        exists n, v, m, vs, u; repeat split; assumption.
      - intros [n [v [m [vs [u [HD [Hu ->]]]]]]].
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOvtp.mem_map; exists u; split; [exact Hu | reflexivity].
    Qed.

    Lemma mem_peerReals : forall D Th n v o u p,
        Reduced.PackageSet.In p (peerReals D Th n v o u) <->
        exists m ws w,
          PeerDependencyRel.In ((o, u), (m, ws)) Th /\
            hasDepOnb D (n, v) m = true /\
          VSet.In w ws /\ p = (ReducedN.Intermediate n v m, ReducedV.Orig w).
    Proof.
      intros D Th n v o u p; unfold peerReals; rewrite SOetp.mem_unionMap.
      split.
      - intros [[q [m ws]] [HTh Hh]]; cbn beta iota in Hh.
        destruct (Package.eq_dec q (o, u)) as [-> | NE];
          [| destruct (SOvtp.empty_in _ Hh)].
        destruct (hasDepOnb D (n, v) m) eqn:Hb;
          [| destruct (SOvtp.empty_in _ Hh)].
        apply SOvtp.mem_map in Hh; destruct Hh as [w [Hw ->]].
        exists m, ws, w; repeat split; assumption.
      - intros [m [ws [w [HTh [Hb [Hw ->]]]]]].
        exists ((o, u), (m, ws)); split; [exact HTh | cbn beta iota].
        rewrite dec_refl, Hb; apply SOvtp.mem_map; eauto.
    Qed.

    Lemma mem_peerRealsOfVS : forall D Th n v o us p,
        Reduced.PackageSet.In p (peerRealsOfVS D Th n v o us) <->
        exists u m ws w,
          VSet.In u us /\ PeerDependencyRel.In ((o, u), (m, ws)) Th /\
          hasDepOnb D (n, v) m = true /\ VSet.In w ws /\
          p = (ReducedN.Intermediate n v m, ReducedV.Orig w).
    Proof.
      intros D Th n v o us p; unfold peerRealsOfVS;
        rewrite SOvtp.mem_unionMap.
      split.
      - intros [u [Hu Hh]]; apply mem_peerReals in Hh.
        destruct Hh as [m [ws [w [HTh [Hb [Hw ->]]]]]].
        exists u, m, ws, w; repeat split; assumption.
      - intros [u [m [ws [w [Hu [HTh [Hb [Hw ->]]]]]]]].
        exists u; split; [exact Hu |].
        apply mem_peerReals; exists m, ws, w; repeat split; assumption.
    Qed.

    Lemma mem_reduceRealPeer : forall D Th p,
        Reduced.PackageSet.In p (reduceRealPeer D Th) <->
        exists n v o us u m ws w,
          Source.DependencyRel.In ((n, v), (o, us)) D /\ VSet.In u us /\
          PeerDependencyRel.In ((o, u), (m, ws)) Th /\
            hasDepOnb D (n, v) m = true /\
          VSet.In w ws /\ p = (ReducedN.Intermediate n v m, ReducedV.Orig w).
    Proof.
      intros D Th p; unfold reduceRealPeer; rewrite SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [o us]] [HeD Hh]]; cbn beta iota in Hh.
        apply mem_peerRealsOfVS in Hh.
        destruct Hh as [u [m [ws [w [Hu [HTh [Hb [Hw ->]]]]]]]].
        exists n, v, o, us, u, m, ws, w; repeat split; assumption.
      - intros [n [v [o [us [u [m [ws [w [HD [Hu [HTh [Hb [Hw ->]]]]]]]]]]]]].
        exists ((n, v), (o, us)); split; [exact HD | cbn beta iota].
        apply mem_peerRealsOfVS.
        exists u, m, ws, w; repeat split; assumption.
    Qed.

    Module SOptp := Concurrent.Reduction.SOptp.
    Inductive ReducedPkg (R : PackageSet.t) (D : Source.DependencyRel.t)
        (Th : PeerDependencyRel.t)
        (g : V.t -> G.t) : Reduced.Package.t -> Prop :=
    | PkgEmbed : forall n v, PackageSet.In (n, v) R ->
        ReducedPkg R D Th g (ReducedN.Granular n (g v), ReducedV.Orig v)
    | PkgIntermediate : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> VSet.In u vs ->
        ReducedPkg R D Th g (ReducedN.Intermediate n v m, ReducedV.Orig u)
    | PkgPeer : forall n v m vs o us u ws w,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        Source.DependencyRel.In ((n, v), (o, us)) D -> VSet.In u us ->
        PeerDependencyRel.In ((o, u), (m, ws)) Th -> VSet.In w ws ->
        ReducedPkg R D Th g (ReducedN.Intermediate n v m, ReducedV.Orig w).

    Lemma mem_reduceReal : forall I q,
        Reduced.PackageSet.In q (reduceReal I) <->
        ReducedPkg (inst_real I) (inst_deps I) (inst_peers I) (inst_gran I) q.
    Proof.
      intros I q; unfold reduceReal, Concurrent.Reduction.embedSet.
      rewrite !Reduced.PackageSet.union_spec, SOptp.mem_map,
        mem_reduceRealIntermediate, mem_reduceRealPeer.
      split.
      - intros [[[n v] [Hp ->]] | [H | H]].
        + apply PkgEmbed; exact Hp.
        + destruct H as (n & v & m & vs & u & HD & Hu & ->).
          eapply PkgIntermediate; eassumption.
        + destruct H
            as (n & v & o & us & u & m & ws & w & HD & Hu & HTh & Hb & Hw & ->).
          apply hasDepOnb_iff in Hb; destruct Hb as [vs HDm].
          exact (PkgPeer _ _ _ _ n v m vs o us u ws w HDm HD Hu HTh Hw).
      - destruct 1 as [n v Hp | n v m vs u HD Hu
                      | n v m vs o us u ws w HDm HD Hu HTh Hw];
          [left; exists (n, v) | right; left | right; right]; try eauto 20.
        assert (hasDepOnb (inst_deps I) (n, v) m = true)
          by (apply hasDepOnb_iff; exists vs; exact HDm).
        eauto 20.
    Qed.

    Lemma embedPkg_mem_reduceReal : forall I (p : Package.t),
        Reduced.PackageSet.In (Concurrent.Reduction.embedPkg (inst_gran I) p)
          (reduceReal I) ->
        PackageSet.In p (inst_real I).
    Proof.
      intros I [n v] H; apply mem_reduceReal in H.
      unfold Concurrent.Reduction.embedPkg in H; cbn [fst snd] in H.
      inversion H; subst; assumption.
    Qed.

    Lemma mem_reduceDepsDepToIntermediate : forall D g y,
        Reduced.DependencyRel.In y (reduceDepsDepToIntermediate D g) <->
        exists n v m vs,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\
          y = ((ReducedN.Granular n (g v), ReducedV.Orig v),
               (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS vs)).
    Proof.
      intros D g y; unfold reduceDepsDepToIntermediate; rewrite SOdtd.mem_map.
      split.
      - intros [[[n v] [m vs]] [HeD Hh]]; cbn beta iota in Hh; subst y.
        exists n, v, m, vs; split; [assumption | reflexivity].
      - intros [n [v [m [vs [HD ->]]]]].
        exists ((n, v), (m, vs)); split; [exact HD | reflexivity].
    Qed.

    Lemma mem_reduceDepsIntermediateToDep : forall D g y,
        Reduced.DependencyRel.In y (reduceDepsIntermediateToDep D g) <->
        exists n v m vs u,
          Source.DependencyRel.In ((n, v), (m, vs)) D /\ VSet.In u vs /\
          y = ((ReducedN.Intermediate n v m, ReducedV.Orig u),
               (ReducedN.Granular m (g u),
                Reduced.VSet.singleton (ReducedV.Orig u))).
    Proof.
      intros D g y; unfold reduceDepsIntermediateToDep;
        rewrite SOdtd.mem_unionMap.
      split.
      - intros [[[n v] [m vs]] [HeD Hh]]; cbn beta iota in Hh.
        apply SOvtd.mem_map in Hh; destruct Hh as [u [Hu ->]].
        exists n, v, m, vs, u; repeat split; assumption.
      - intros [n [v [m [vs [u [HD [Hu ->]]]]]]].
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOvtd.mem_map; exists u; split; [exact Hu | reflexivity].
    Qed.

    Lemma mem_peerEdges : forall D Th n v o u y,
        Reduced.DependencyRel.In y (peerEdges D Th n v o u) <->
        exists m ws,
          PeerDependencyRel.In ((o, u), (m, ws)) Th /\
            hasDepOnb D (n, v) m = true /\
          y = ((ReducedN.Intermediate n v o, ReducedV.Orig u),
               (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS ws)).
    Proof.
      intros D Th n v o u y; unfold peerEdges; rewrite SOetd.mem_filterMap.
      split.
      - intros [[q [m ws]] [HTh Hh]]; cbn beta iota in Hh.
        destruct (Package.eq_dec q (o, u)) as [-> | NE]; [| discriminate].
        destruct (hasDepOnb D (n, v) m) eqn:Hb; [| discriminate].
        injection Hh as <-.
        exists m, ws; repeat split; assumption.
      - intros [m [ws [HTh [Hb ->]]]].
        exists ((o, u), (m, ws)); split; [exact HTh | cbn beta iota].
        rewrite dec_refl, Hb; reflexivity.
    Qed.

    Lemma mem_peerEdgesOfVS : forall D Th n v o us y,
        Reduced.DependencyRel.In y (peerEdgesOfVS D Th n v o us) <->
        exists u m ws,
          VSet.In u us /\ PeerDependencyRel.In ((o, u), (m, ws)) Th /\
          hasDepOnb D (n, v) m = true /\
          y = ((ReducedN.Intermediate n v o, ReducedV.Orig u),
               (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS ws)).
    Proof.
      intros D Th n v o us y; unfold peerEdgesOfVS;
        rewrite SOvtd.mem_unionMap.
      split.
      - intros [u [Hu Hh]]; apply mem_peerEdges in Hh.
        destruct Hh as [m [ws [HTh [Hb ->]]]].
        exists u, m, ws; repeat split; assumption.
      - intros [u [m [ws [Hu [HTh [Hb ->]]]]]].
        exists u; split; [exact Hu |].
        apply mem_peerEdges; exists m, ws; repeat split; assumption.
    Qed.

    Lemma mem_reduceDepsPeer : forall D Th y,
        Reduced.DependencyRel.In y (reduceDepsPeer D Th) <->
        exists n v o us u m ws,
          Source.DependencyRel.In ((n, v), (o, us)) D /\ VSet.In u us /\
          PeerDependencyRel.In ((o, u), (m, ws)) Th /\
            hasDepOnb D (n, v) m = true /\
          y = ((ReducedN.Intermediate n v o, ReducedV.Orig u),
               (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS ws)).
    Proof.
      intros D Th y; unfold reduceDepsPeer; rewrite SOdtd.mem_unionMap.
      split.
      - intros [[[n v] [o us]] [HeD Hh]]; cbn beta iota in Hh.
        apply mem_peerEdgesOfVS in Hh.
        destruct Hh as [u [m [ws [Hu [HTh [Hb ->]]]]]].
        exists n, v, o, us, u, m, ws; repeat split; assumption.
      - intros [n [v [o [us [u [m [ws [HD [Hu [HTh [Hb ->]]]]]]]]]]].
        exists ((n, v), (o, us)); split; [exact HD | cbn beta iota].
        apply mem_peerEdgesOfVS.
        exists u, m, ws; repeat split; assumption.
    Qed.

    Inductive ReducedEdge (D : Source.DependencyRel.t)
        (Th : PeerDependencyRel.t) (g : V.t -> G.t) :
        Reduced.DependencyElt.t -> Prop :=
    | EdgeDepToIntermediate : forall n v m vs,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        ReducedEdge D Th g
          ((ReducedN.Granular n (g v), ReducedV.Orig v),
           (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS vs))
    | EdgeIntermediateToDep : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> VSet.In u vs ->
        ReducedEdge D Th g
          ((ReducedN.Intermediate n v m, ReducedV.Orig u),
           (ReducedN.Granular m (g u),
            Reduced.VSet.singleton (ReducedV.Orig u)))
    | EdgePeer : forall n v m vs o us u ws,
        Source.DependencyRel.In ((n, v), (m, vs)) D ->
        Source.DependencyRel.In ((n, v), (o, us)) D -> VSet.In u us ->
        PeerDependencyRel.In ((o, u), (m, ws)) Th ->
        ReducedEdge D Th g
          ((ReducedN.Intermediate n v o, ReducedV.Orig u),
           (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS ws)).

    Lemma mem_reduceDeps : forall I y,
        Reduced.DependencyRel.In y (reduceDeps I) <->
        ReducedEdge (inst_deps I) (inst_peers I) (inst_gran I) y.
    Proof.
      intros I y; unfold reduceDeps.
      rewrite !Reduced.DependencyRel.union_spec,
        mem_reduceDepsDepToIntermediate, mem_reduceDepsIntermediateToDep,
        mem_reduceDepsPeer.
      split.
      - intros [H | [H | H]].
        + destruct H as (n & v & m & vs & HD & ->).
          eapply EdgeDepToIntermediate; eassumption.
        + destruct H as (n & v & m & vs & u & HD & Hu & ->).
          eapply EdgeIntermediateToDep; eassumption.
        + destruct H as (n & v & o & us & u & m & ws & HD & Hu & HTh & Hb & ->).
          apply hasDepOnb_iff in Hb; destruct Hb as [vs HDm].
          exact (EdgePeer _ _ _ n v m vs o us u ws HDm HD Hu HTh).
      - destruct 1 as [n v m vs HD | n v m vs u HD Hu
                      | n v m vs o us u ws HDm HD Hu HTh];
          [left | right; left | right; right]; try eauto 15.
        assert (hasDepOnb (inst_deps I) (n, v) m = true)
          by (apply hasDepOnb_iff; exists vs; exact HDm).
        eauto 15.
    Qed.

    Lemma mem_reduceDeps_dep_to_intermediate : forall I n v m vs,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        Reduced.DependencyRel.In
          ((ReducedN.Granular n (inst_gran I v), ReducedV.Orig v),
           (ReducedN.Intermediate n v m, Concurrent.Reduction.embedVS vs))
          (reduceDeps I).
    Proof. intros; apply mem_reduceDeps, EdgeDepToIntermediate; assumption. Qed.

    Lemma mem_reduceDeps_intermediate_to_dep : forall I n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        VSet.In u vs ->
        Reduced.DependencyRel.In
          ((ReducedN.Intermediate n v m, ReducedV.Orig u),
                     (ReducedN.Granular m (inst_gran I u),
                      Reduced.VSet.singleton (ReducedV.Orig u)))
          (reduceDeps I).
    Proof.
      intros; apply mem_reduceDeps; eapply EdgeIntermediateToDep; eassumption.
    Qed.

    Lemma mem_reduceDeps_peer : forall I n v o us m ws u,
        Source.DependencyRel.In ((n, v), (o, us)) (inst_deps I) ->
        VSet.In u us ->
        PeerDependencyRel.In ((o, u), (m, ws)) (inst_peers I) ->
        (exists vs, Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I)) ->
        Reduced.DependencyRel.In
          ((ReducedN.Intermediate n v o, ReducedV.Orig u),
                     (ReducedN.Intermediate n v m,
                      Concurrent.Reduction.embedVS ws))
          (reduceDeps I).
    Proof.
      intros I n v o us m ws u HD Hou HTh [vs Hpar].
      apply mem_reduceDeps; eapply EdgePeer; eassumption.
    Qed.

    Definition reduce (I : Inst) : Reduced.Inst :=
      Reduced.MkInst (reduceReal I) (reduceDeps I)
        (Concurrent.Reduction.embedPkg (inst_gran I) (inst_root I)).

    Module SOvcv := Concurrent.Reduction.SOvcv.
    Theorem peer_soundness :
      forall I (S : Reduced.PackageSet.t),
        Reduced.IsResolution (reduce I) S ->
        IsResolution I
          (Concurrent.Reduction.concurrentResolution (inst_gran I) S)
          (parents I S).
    Proof.
      intros I S Hres.
      destruct Hres as [Hsub Hroot Hdep Huniq].
      unfold reduce in *;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root] in *.
      constructor.
      - constructor;
          cbn [Concurrent.inst_real Concurrent.inst_deps Concurrent.inst_gran
            Concurrent.inst_root].
        + intros p Hp;
            apply Concurrent.Reduction.mem_concurrentResolution in Hp.
          exact (embedPkg_mem_reduceReal I p (Hsub _ Hp)).
        + apply Concurrent.Reduction.mem_concurrentResolution; exact Hroot.
        + intros [n v] Hp m vs Hdep0.
          apply Concurrent.Reduction.mem_concurrentResolution in Hp;
            unfold Concurrent.Reduction.embedPkg in Hp; simpl in Hp.
          destruct (Hdep _ Hp _ _
              (mem_reduceDeps_dep_to_intermediate I n v m vs Hdep0))
            as [v' [Hv' Hv'S]].
          unfold Concurrent.Reduction.embedVS in Hv';
            apply SOvcv.mem_map in Hv';
            destruct Hv' as [u [Hu ->]].
          destruct (Hdep _ Hv'S _ _
              (mem_reduceDeps_intermediate_to_dep I n v m vs u Hdep0 Hu))
            as [v'' [Hv'' Hv''S]].
          apply SOvcv.singleton_in in Hv''; subst v''.
          exists u; split; [exact Hu | split].
          * apply Concurrent.Reduction.mem_concurrentResolution; exact Hv''S.
          * apply mem_parents.
            exists vs; repeat split; assumption.
        + intros m u u' [n v] H1 H2.
          apply mem_parents in H1, H2.
          destruct H1 as (vs & _ & _ & _ & HiS).
          destruct H2 as (vs' & _ & _ & _ & HiS').
          pose proof (Huniq _ _ _ HiS HiS') as He.
          injection He as He; exact He.
        + intros n v v' Hv Hv' Hne Hg.
          apply Concurrent.Reduction.mem_concurrentResolution in Hv, Hv';
            unfold Concurrent.Reduction.embedPkg in Hv, Hv';
            simpl in Hv, Hv'.
          rewrite Hg in Hv.
          pose proof (Huniq _ _ _ Hv Hv') as He.
          injection He as He; exact (Hne He).
        + intros [m u] [n v] Hcp.
          apply mem_parents in Hcp.
          destruct Hcp as (vs & HD & Hu & HvS & HiS).
          split; [| apply
            Concurrent.Reduction.mem_concurrentResolution; exact HvS].
          destruct (Hdep _ HiS _ _
              (mem_reduceDeps_intermediate_to_dep I n v m vs u HD Hu))
            as [v' [Hv' Hv'S]].
          apply SOvcv.singleton_in in Hv'; subst v'.
          apply Concurrent.Reduction.mem_concurrentResolution; exact Hv'S.
      - intros [n' v'] Hp n vs HTh [m u] Hpq us Hqus v Hv Hnvq.
        apply mem_parents in Hpq.
        destruct Hpq as (vs1 & HD1 & Hou & HqS & HiS).
        apply mem_parents in Hnvq.
        destruct Hnvq as (us' & HD2 & Hv' & _ & HvS).
        destruct (Hdep _ HiS _ _
            (mem_reduceDeps_peer I m u n' vs1 n vs v' HD1 Hou HTh
               (ex_intro _ us Hqus)))
          as [v'' [Hv'' Hv''S]].
        unfold Concurrent.Reduction.embedVS in Hv'';
          apply SOvcv.mem_map in Hv''; destruct Hv'' as [w [Hw ->]].
        pose proof (Huniq _ _ _ HvS Hv''S) as He.
        injection He as <-; exact Hw.
    Qed.

    Definition coreResolution (I : Inst) (S : PackageSet.t)
        (pi : ParentRel.t) : Reduced.PackageSet.t :=
      Reduced.PackageSet.union
        (SOptp.map (Concurrent.Reduction.embedPkg (inst_gran I)) S)
        (SOdtp.unionMap (fun '((n, v), (m, vs)) =>
             if PackageSet.mem (n, v) S
             then SOvtp.filterMap (fun u =>
                      if andb (PackageSet.mem (m, u) S)
                           (ParentRel.mem ((m, u), (n, v)) pi)
                      then Some (ReducedN.Intermediate n v m, ReducedV.Orig u)
                      else None)
                    vs
             else Reduced.PackageSet.empty)
           (inst_deps I)).

    Inductive CorePkg (S : PackageSet.t) (pi : ParentRel.t)
        (D : Source.DependencyRel.t)
        (g : V.t -> G.t) : Reduced.Package.t -> Prop :=
    | CoreGranular : forall n v, PackageSet.In (n, v) S ->
        CorePkg S pi D g (ReducedN.Granular n (g v), ReducedV.Orig v)
    | CoreIntermediate : forall n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) D -> PackageSet.In (n, v) S ->
        PackageSet.In (m, u) S -> VSet.In u vs ->
        ParentRel.In ((m, u), (n, v)) pi ->
        CorePkg S pi D g (ReducedN.Intermediate n v m, ReducedV.Orig u).

    Lemma mem_coreResolution : forall I S pi (q : Reduced.Package.t),
        Reduced.PackageSet.In q (coreResolution I S pi) <->
          CorePkg S pi (inst_deps I) (inst_gran I) q.
    Proof.
      intros I S pi q; unfold coreResolution.
      rewrite Reduced.PackageSet.union_spec, SOptp.mem_map, SOdtp.mem_unionMap.
      split.
      - intros [[[n v] [HpS ->]] | [[[n v] [m vs]] [HD Hh]]];
          [apply CoreGranular; exact HpS |].
        cbn beta iota in Hh; apply SOdtp.in_if_empty in Hh as [Hnv Hm].
        apply SOvtp.mem_filterMap_if in Hm; destruct Hm as [u [Hu [Hb ->]]].
        rewrite PackageSet.mem_spec in Hnv.
        rewrite Bool.andb_true_iff, PackageSet.mem_spec,
          ParentRel.mem_spec in Hb.
        eapply CoreIntermediate; try eassumption; tauto.
      - destruct 1 as [n v HpS | n v m vs u HD Hnv Hmu Hu Hpi];
          [left; exists (n, v); auto | right].
        exists ((n, v), (m, vs)); split; [exact HD | cbn beta iota].
        apply SOdtp.in_if_empty; rewrite SOvtp.mem_filterMap_if.
        rewrite PackageSet.mem_spec; split; [exact Hnv |]; exists u.
        rewrite Bool.andb_true_iff, PackageSet.mem_spec, ParentRel.mem_spec.
        repeat split; auto.
    Qed.

    Lemma mem_coreResolution_granular : forall I S pi n v,
        PackageSet.In (n, v) S ->
        Reduced.PackageSet.In
          (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v)
          (coreResolution I S pi).
    Proof. intros; apply mem_coreResolution, CoreGranular; assumption. Qed.

    Lemma mem_coreResolution_intermediate : forall I S pi n v m vs u,
        Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) ->
        PackageSet.In (n, v) S -> PackageSet.In (m, u) S -> VSet.In u vs ->
        ParentRel.In ((m, u), (n, v)) pi ->
        Reduced.PackageSet.In (ReducedN.Intermediate n v m, ReducedV.Orig u)
          (coreResolution I S pi).
    Proof. intros; apply mem_coreResolution; econstructor; eassumption. Qed.

    Theorem peer_completeness :
      forall I (S : PackageSet.t) (pi : ParentRel.t),
        IsResolution I S pi ->
        Reduced.IsResolution (reduce I) (coreResolution I S pi).
    Proof.
      intros I S pi Hres.
      destruct Hres as [Hconc Hpsat].
      destruct Hconc as [Hsub Hroot Hpc Hpif Hvg Hps].
      cbn [Concurrent.inst_real Concurrent.inst_deps Concurrent.inst_gran
        Concurrent.inst_root] in *.
      unfold reduce; constructor;
        cbn [Reduced.inst_real Reduced.inst_deps Reduced.inst_root].
      - intros q Hq; apply mem_reduceReal; apply mem_coreResolution in Hq.
        destruct Hq as [n v Hnv | n v m vs u HD Hnv Hmu Hu Hpi];
          [apply PkgEmbed, Hsub, Hnv | eapply PkgIntermediate; eassumption].
      - destruct I as [R D Th g [n_r v_r]].
        exact (mem_coreResolution_granular _ S pi n_r v_r Hroot).
      - intros q Hq m'' vs'' Hd.
        apply mem_coreResolution in Hq; apply mem_reduceDeps in Hd.
        destruct Hq as [n v Hnv | n v m vs u HD Hnv Hmu Hu Hpi].
        + inversion Hd as [n' v' m' vs' HD' | |]; subst.
          destruct (Hpc _ Hnv _ _ HD') as [u [Huv [HmuS Hpiu]]].
          exists (ReducedV.Orig u); split.
          { unfold Concurrent.Reduction.embedVS; apply SOvcv.mem_map;
              exists u; split; [exact Huv | reflexivity]. }
          { exact (mem_coreResolution_intermediate I S pi n v m' vs' u
                     HD' Hnv HmuS Huv Hpiu). }
        + inversion Hd as [| n' v' m' vs' u' HD' Hu'
                          | m''' u' m' vs2 o us0 u0 ws' HD2 HD1 Hu0 HTh]; subst.
          * exists (ReducedV.Orig u); split.
            { apply SOvcv.singleton_in; reflexivity. }
            { exact (mem_coreResolution_granular I S pi m u Hmu). }
          * destruct (Hpc _ Hnv _ _ HD2) as [w [Hw [HmwS Hpiw]]].
            exists (ReducedV.Orig w); split.
            { unfold Concurrent.Reduction.embedVS;
                apply SOvcv.mem_map; exists w;
                split; [| reflexivity].
              exact (Hpsat _ Hmu _ _ HTh _ Hpi _ HD2 _ Hw Hpiw). }
            { exact (mem_coreResolution_intermediate I S pi n v m' vs2 w
                       HD2 Hnv HmwS Hw Hpiw). }
      - intros n v v' H1 H2.
        apply mem_coreResolution in H1, H2.
        inversion H1 as [n1 v1 Hm1 | n1 v1 m1 vs1 u1 Hd1 Hnv1 Hmu1 Hu1 Hpi1];
          subst;
          inversion H2 as [n2 v2 Hm2 | n2 v2 m2 vs2 u2 Hd2 Hnv2 Hmu2 Hu2 Hpi2];
          subst.
        + destruct (V.eq_dec v1 v2) as [-> | NE]; [reflexivity | exfalso].
          apply (Hvg n1 v1 v2 Hm1 Hm2 NE); congruence.
        + rewrite (Hpif _ _ _ _ Hpi1 Hpi2); reflexivity.
    Qed.

    Lemma concurrentResolution_coreResolution : forall I S pi,
        Concurrent.Reduction.concurrentResolution (inst_gran I)
          (coreResolution I S pi) = S.
    Proof.
      intros I S pi; apply PackageSet.ext; intros [n v].
      rewrite Concurrent.Reduction.mem_concurrentResolution, mem_coreResolution.
      unfold Concurrent.Reduction.embedPkg; cbn [fst snd].
      split; [intro H; inversion H; assumption | apply CoreGranular].
    Qed.

    Lemma parents_coreResolution_iff : forall I S pi,
        IsResolution I S pi ->
        forall m u n v,
          ParentRel.In ((m, u), (n, v)) (parents I (coreResolution I S pi))
          <-> ParentRel.In ((m, u), (n, v)) pi /\
              exists vs,
                Source.DependencyRel.In ((n, v), (m, vs)) (inst_deps I) /\
                VSet.In u vs.
    Proof.
      intros I S pi [[_ _ _ _ _ Hps] _] m u n v; rewrite mem_parents.
      split.
      - intros (vs & HD & Hu & _ & Hint).
        split; [| exists vs; split; assumption].
        apply mem_coreResolution in Hint; inversion Hint; assumption.
      - intros [Hpi (vs & HD & Hu)].
        destruct (Hps _ _ Hpi) as [HmS HnS].
        exists vs.
        split; [exact HD |].
        split; [exact Hu |].
        split; [exact (mem_coreResolution_granular I S pi n v HnS) |].
        exact (mem_coreResolution_intermediate I S pi n v m vs u
                 HD HnS HmS Hu Hpi).
    Qed.

    Theorem peer_retraction : forall I S pi,
        IsResolution I S pi ->
        Concurrent.ParentDependency
          (Concurrent.MkInst (inst_real I) (inst_deps I) (inst_gran I)
             (inst_root I)) pi ->
        Concurrent.Reduction.concurrentResolution (inst_gran I)
          (coreResolution I S pi) = S /\
        parents I (coreResolution I S pi) = pi.
    Proof.
      intros I S pi Hres Hdep.
      split; [apply concurrentResolution_coreResolution |].
      apply ParentRel.ext; intros [[m u] [n v]].
      rewrite (parents_coreResolution_iff _ _ _ Hres).
      split; [intros [H _]; exact H | intro H; exact (conj H (Hdep _ _ _ _ H))].
    Qed.

    Module Locality.
      Lemma reduceDeps_mono : forall I I' (y : Reduced.DependencyElt.t),
          inst_gran I' = inst_gran I ->
          Source.DependencyRel.Subset (inst_deps I') (inst_deps I) ->
          PeerDependencyRel.Subset (inst_peers I') (inst_peers I) ->
          Reduced.DependencyRel.In y (reduceDeps I') ->
          Reduced.DependencyRel.In y (reduceDeps I).
      Proof.
        intros I I' y Hg HD HTh; revert y.
        unfold reduceDeps, reduceDepsDepToIntermediate,
          reduceDepsIntermediateToDep, reduceDepsPeer; rewrite Hg.
        repeat apply SOdtd.union_subset.
        - apply SOdtd.map_mono; [exact HD | intros x; reflexivity].
        - apply SOdtd.unionMap_mono; [exact HD | intros x z Hz; exact Hz].
        - apply SOdtd.unionMap_mono; [exact HD |].
          intros [[n v] [o us]]; cbn beta iota; unfold peerEdgesOfVS.
          apply SOvtd.unionMap_mono; [intros z Hz; exact Hz |].
          intro u; unfold peerEdges.
          apply SOetd.filterMap_mono; [exact HTh |].
          intros [q [m ws]] z Hz; cbn beta iota in Hz |- *.
          destruct (Package.eq_dec q (o, u)); [| discriminate Hz].
          destruct (hasDepOnb (inst_deps I') (n, v) m) eqn:Hb;
            [| discriminate Hz].
          apply hasDepOnb_iff in Hb; destruct Hb as [ws0 Hb].
          assert (hasDepOnb (inst_deps I) (n, v) m = true) as Hb'
            by (apply hasDepOnb_iff; exists ws0; exact (HD _ Hb)).
          rewrite Hb'; exact Hz.
      Qed.

      Module DependencyRelFibred :=
        FibredRel Package Source.Dependee Source.DependencyElt
        Source.DependencyRel.
      Module PeerDependencyRelFibred :=
        FibredRel Package Source.Dependee PeerDependencyElt PeerDependencyRel.

      Definition dependsOnb (D : Source.DependencyRel.t)
          (p : Package.t) '((m, u) : Package.t) : bool :=
        Source.DependencyRel.exists_ (fun '(p0, (m0, vs)) =>
            andb (PackageEqb.eqb p0 p)
              (andb (NEqb.eqb m0 m) (VSet.mem u vs)))
          D.

      Lemma dependsOnb_iff : forall D (p : Package.t) (m : N.t) (u : V.t),
          dependsOnb D p (m, u) = true <->
          exists vs, Source.DependencyRel.In (p, (m, vs)) D /\ VSet.In u vs.
      Proof.
        intros D p m u; unfold dependsOnb; cbv beta iota;
          rewrite Source.DependencyRel.exists_spec'.
        split.
        - intros [[p0 [m0 vs]] [He Hb]]; cbn [fst snd] in Hb.
          rewrite !Bool.andb_true_iff, PackageEqb.eqb_true_iff,
            NEqb.eqb_true_iff, VSet.mem_spec in Hb.
          destruct Hb as [-> [-> Hu]]; eauto.
        - intros [vs [He Hu]]; exists (p, (m, vs)); split; [exact He |].
          cbn [fst snd]; rewrite PackageEqb.eqb_refl, NEqb.eqb_refl; cbn [andb].
          apply VSet.mem_spec; exact Hu.
      Qed.

      Definition peersOfDeps (D : Source.DependencyRel.t)
          (Th : PeerDependencyRel.t) (p : Package.t)
          (o : N.t) : PeerDependencyRel.t :=
        PeerDependencyRel.filter (fun '(q, (o', _)) =>
            andb (NEqb.eqb o' o) (dependsOnb D p q))
          Th.

      Lemma mem_peersOfDeps :
        forall D Th (p : Package.t) (m : N.t) (u : V.t) (o o' : N.t)
               (ws : VSet.t),
          PeerDependencyRel.In ((m, u), (o', ws)) (peersOfDeps D Th p o) <->
          PeerDependencyRel.In ((m, u), (o', ws)) Th /\ o' = o /\
          (exists vs, Source.DependencyRel.In (p, (m, vs)) D /\ VSet.In u vs).
      Proof.
        intros D Th p m u o o' ws; unfold peersOfDeps.
        rewrite PeerDependencyRel.filter_spec'; cbn beta iota.
        rewrite Bool.andb_true_iff, NEqb.eqb_true_iff, dependsOnb_iff.
        tauto.
      Qed.

      Definition granularSubInst (I : Inst) (n : N.t) (w : G.t) : Inst :=
        {| inst_real :=
             Concurrent.Reduction.Locality.granFibre (inst_gran I)
               (inst_real I) n w
         ; inst_deps := Source.DependencyRel.empty
         ; inst_peers := PeerDependencyRel.empty
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition pkgSubInst (I : Inst) (p : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_peers := PeerDependencyRel.empty
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition intermediateSubInst (I : Inst) (p : Package.t) (o : N.t) :
          Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_peers := peersOfDeps (inst_deps I) (inst_peers I) p o
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Definition intermediatePkgSubInst (I : Inst) (p q : Package.t) : Inst :=
        {| inst_real := PackageSet.empty
         ; inst_deps := DependencyRelFibred.tailFibre (inst_deps I) p
         ; inst_peers := PeerDependencyRelFibred.tailFibre (inst_peers I) q
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Theorem versions_lookupGranular : forall I (n : N.t) (w : G.t),
          Reduced.versions (reduceReal I) (ReducedN.Granular n w) =
          Reduced.versions (reduceReal (granularSubInst I n w))
            (ReducedN.Granular n w).
      Proof.
        intros I n w; apply Reduced.versions_ext; intro v.
        rewrite !mem_reduceReal;
          cbn [granularSubInst inst_real inst_deps inst_peers inst_gran].
        split; intro H; inversion H as [m u HR | |]; subst; apply PkgEmbed.
        - apply Concurrent.Reduction.Locality.mem_granFibre; auto.
        - apply Concurrent.Reduction.Locality.mem_granFibre in HR; tauto.
      Qed.

      Theorem dependees_lookupGranular : forall I n v,
          Reduced.dependees (reduceDeps I)
            (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v) =
          Reduced.dependees (reduceDeps (pkgSubInst I (n, v)))
            (ReducedN.Granular n (inst_gran I v), ReducedV.Orig v).
      Proof.
        intros I n v; apply Reduced.dependees_ext; intros [m vs'].
        split; [| intro H; exact (reduceDeps_mono I (pkgSubInst I (n, v)) _
                    eq_refl (DependencyRelFibred.tailFibre_subset _ _)
                    (PeerDependencyRel.empty_subset _) H)].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        cbn [pkgSubInst inst_deps inst_peers inst_gran].
        inversion H as [n' v' m' vs HD | |]; subst.
        apply EdgeDepToIntermediate, DependencyRelFibred.mem_tailFibre.
        split; [exact HD | reflexivity].
      Qed.

      Theorem versions_lookupIntermediate : forall I n v o,
          Reduced.versions (reduceReal I) (ReducedN.Intermediate n v o) =
          Reduced.versions (reduceReal (intermediateSubInst I (n, v) o))
            (ReducedN.Intermediate n v o).
      Proof.
        intros I n v o; apply Reduced.versions_ext; intro u'.
        rewrite !mem_reduceReal;
          cbn [intermediateSubInst inst_real inst_deps inst_peers inst_gran].
        split; intro H;
          inversion H as [| n' v' m' vs u HD Hu
                          | n' v' m' vs2 o' us u ws w HD2 HD Hu HTh Hw]; subst.
        - apply (PkgIntermediate _ _ _ _ n v o vs u); [| exact Hu].
          apply DependencyRelFibred.mem_tailFibre; split;
            [exact HD | reflexivity].
        - apply (PkgPeer _ _ _ _ n v o vs2 o' us u ws w); try assumption.
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD2 | reflexivity].
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD | reflexivity].
          + apply mem_peersOfDeps; split; [exact HTh |].
            split; [reflexivity | exists us; split; [exact HD | exact Hu]].
        - apply DependencyRelFibred.mem_tailFibre in HD as [HD _].
          apply (PkgIntermediate _ _ _ _ n v o vs u); assumption.
        - apply DependencyRelFibred.mem_tailFibre in HD as [HD _].
          apply DependencyRelFibred.mem_tailFibre in HD2 as [HD2 _].
          apply mem_peersOfDeps in HTh as [HTh _].
          apply (PkgPeer _ _ _ _ n v o vs2 o' us u ws w); assumption.
      Qed.

      Theorem dependees_lookupIntermediate : forall I n v o u,
          Reduced.dependees (reduceDeps I)
            (ReducedN.Intermediate n v o, ReducedV.Orig u) =
          Reduced.dependees
            (reduceDeps (intermediatePkgSubInst I (n, v) (o, u)))
            (ReducedN.Intermediate n v o, ReducedV.Orig u).
      Proof.
        intros I n v o u; apply Reduced.dependees_ext; intros [m vs].
        split; [| intro H;
                  exact (reduceDeps_mono I
                    (intermediatePkgSubInst I (n, v) (o, u)) _ eq_refl
                    (DependencyRelFibred.tailFibre_subset _ _)
                    (PeerDependencyRelFibred.tailFibre_subset _ _) H)].
        intro H; apply mem_reduceDeps in H; apply mem_reduceDeps.
        cbn [intermediatePkgSubInst inst_deps inst_peers inst_gran].
        inversion H as [| n' v' m' vs' u' HD Hu
                        | m'' u' m' vs2 o' us0 u0 ws' HD2 HD1 Hu0 HTh]; subst.
        - apply (EdgeIntermediateToDep _ _ _ n v o vs' u); [| exact Hu].
          apply DependencyRelFibred.mem_tailFibre; split;
            [exact HD | reflexivity].
        - apply (EdgePeer _ _ _ n v m' vs2 o us0 u ws'); [| | exact Hu0 |].
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD2 | reflexivity].
          + apply DependencyRelFibred.mem_tailFibre; split;
              [exact HD1 | reflexivity].
          + apply PeerDependencyRelFibred.mem_tailFibre; split;
              [exact HTh | reflexivity].
      Qed.

      Theorem dependees_lookupIntermediateGran : forall I n v o (w : G.t),
          Reduced.dependees (reduceDeps I)
            (ReducedN.Intermediate n v o, ReducedV.Gran w) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n v o w; apply Reduced.dependees_empty_iff;
          intros [m vs] H.
        apply mem_reduceDeps in H; inversion H.
      Qed.

      Theorem versions_lookupOrig : forall I n,
          Reduced.versions (reduceReal I) (ReducedN.Orig n) =
            Reduced.VSet.empty.
      Proof.
        intros I n; apply Reduced.VSet.ext; intro y.
        rewrite Reduced.mem_versions, mem_reduceReal; split; intro H;
          [inversion H | destruct (Reduced.VSet.empty_spec H)].
      Qed.

      Theorem dependees_lookupOrig : forall I n y,
          Reduced.dependees (reduceDeps I) (ReducedN.Orig n, y) =
          Reduced.DependeeSet.empty.
      Proof.
        intros I n y; apply Reduced.dependees_empty_iff; intros [m vs] H.
        apply mem_reduceDeps in H; inversion H.
      Qed.

      Theorem reduceDeps_not_orig : forall I q n vs,
          ~ Reduced.DependencyRel.In (q, (ReducedN.Orig n, vs)) (reduceDeps I).
      Proof. intros I q n vs H; apply mem_reduceDeps in H; inversion H. Qed.

    End Locality.

    Module Lifting.
      Module CL := Concurrent.Reduction.Lifting.

      (* Without a parent dependency, a peer dependency leaves no edge. *)
      Definition GroundedIn (Th : PeerDependencyRel.t)
          (D : Source.DependencyRel.t) : Prop :=
        forall o u m ws, PeerDependencyRel.In ((o, u), (m, ws)) Th ->
          exists n v us, Source.DependencyRel.In ((n, v), (o, us)) D /\
            VSet.In u us /\
            exists ws', Source.DependencyRel.In ((n, v), (m, ws')) D.

      Definition liftReal (g : V.t -> G.t) (R' : Reduced.PackageSet.t) :
          PackageSet.t :=
        CL.liftReal g R'.

      Definition tryInvDep (e : Reduced.DependencyElt.t) :
          option Source.DependencyElt.t :=
        match e with
        | ((ReducedN.Granular _ _, _), (ReducedN.Intermediate n v m, ws)) =>
            Some ((n, v), (m, CL.decodeVS ws))
        | _ => None
        end.

      Definition tryInvPeer (e : Reduced.DependencyElt.t) :
          option PeerDependencyElt.t :=
        match e with
        | ((ReducedN.Intermediate _ _ o, ReducedV.Orig u),
           (ReducedN.Intermediate _ _ m, ws)) =>
            Some ((o, u), (m, CL.decodeVS ws))
        | _ => None
        end.

      Module SOtdd := CL.SOtdd.
      Definition liftDeps (D' : Reduced.DependencyRel.t) :
          Source.DependencyRel.t :=
        SOtdd.filterMap tryInvDep D'.

      Module SOtde :=
        SetOps Reduced.DependencyElt PeerDependencyElt Reduced.DependencyRel
          PeerDependencyRel.
      Definition liftPeer (D' : Reduced.DependencyRel.t) :
          PeerDependencyRel.t :=
        SOtde.filterMap tryInvPeer D'.

      Definition lift (g : V.t -> G.t) (r : Package.t) (I' : Reduced.Inst) :
          Inst :=
        {| inst_real := liftReal g (Reduced.inst_real I')
         ; inst_deps := liftDeps (Reduced.inst_deps I')
         ; inst_peers := liftPeer (Reduced.inst_deps I')
         ; inst_gran := g
         ; inst_root := r |}.

      Theorem liftReal_reduceReal : forall I,
          liftReal (inst_gran I) (reduceReal I) = inst_real I.
      Proof.
        intro I; apply PackageSet.ext; intros [n v].
        unfold liftReal, CL.liftReal.
        rewrite Concurrent.Reduction.mem_concurrentResolution.
        split; [apply embedPkg_mem_reduceReal |].
        intro H; apply mem_reduceReal; exact (PkgEmbed _ _ _ _ n v H).
      Qed.

      Theorem liftDeps_reduceDeps : forall I,
          liftDeps (reduceDeps I) = inst_deps I.
      Proof.
        intro I; apply Source.DependencyRel.ext; intros [[n v] [m vs]].
        unfold liftDeps; rewrite SOtdd.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He.
          destruct He as [n' v' m' vs' HD | n' v' m' vs' u HD Hu
                         | n' v' m' vs' o us u ws HDm HD Hu HTh];
            unfold tryInvDep in Hf; cbn beta iota in Hf; try discriminate Hf.
          rewrite CL.decodeVS_embedVS in Hf; injection Hf as -> -> -> ->.
          exact HD.
        - intro HD.
          exists ((ReducedN.Granular n (inst_gran I v), ReducedV.Orig v),
                  (ReducedN.Intermediate n v m,
                   Concurrent.Reduction.embedVS vs)).
          split; [apply mem_reduceDeps, EdgeDepToIntermediate; exact HD |].
          unfold tryInvDep; cbn beta iota.
          rewrite CL.decodeVS_embedVS; reflexivity.
      Qed.

      Theorem liftPeer_reduceDeps : forall I,
          GroundedIn (inst_peers I) (inst_deps I) ->
          liftPeer (reduceDeps I) = inst_peers I.
      Proof.
        intros I Hground; apply PeerDependencyRel.ext;
          intros [[o u] [m ws]].
        unfold liftPeer; rewrite SOtde.mem_filterMap; split.
        - intros [e [He Hf]]; apply mem_reduceDeps in He.
          destruct He as [n' v' m' vs' HD | n' v' m' vs' u' HD Hu
                         | n' v' m' vs' o' us u' ws' HDm HD Hu HTh];
            unfold tryInvPeer in Hf; cbn beta iota in Hf; try discriminate Hf.
          rewrite CL.decodeVS_embedVS in Hf; injection Hf as -> -> -> ->.
          exact HTh.
        - intro HTh.
          destruct (Hground o u m ws HTh) as (n & v & us & HD & Hu & ws' & HDm).
          exists ((ReducedN.Intermediate n v o, ReducedV.Orig u),
                  (ReducedN.Intermediate n v m,
                   Concurrent.Reduction.embedVS ws)).
          split; [apply mem_reduceDeps;
                  exact (EdgePeer _ _ _ n v m ws' o us u ws HDm HD Hu HTh) |].
          unfold tryInvPeer; cbn beta iota.
          rewrite CL.decodeVS_embedVS; reflexivity.
      Qed.

      Definition restrictGrounded (D : Source.DependencyRel.t)
          (Th : PeerDependencyRel.t) : PeerDependencyRel.t :=
        PeerDependencyRel.filter (fun '((o, u), (m, _)) =>
            Source.DependencyRel.exists_ (fun '(q, (o', us)) =>
                andb (NEqb.eqb o' o) (andb (VSet.mem u us) (hasDepOnb D q m)))
              D)
          Th.

      Lemma mem_restrictGrounded : forall D Th o u m ws,
          PeerDependencyRel.In ((o, u), (m, ws)) (restrictGrounded D Th) <->
          PeerDependencyRel.In ((o, u), (m, ws)) Th /\
          exists n v us, Source.DependencyRel.In ((n, v), (o, us)) D /\
            VSet.In u us /\
            exists ws', Source.DependencyRel.In ((n, v), (m, ws')) D.
      Proof.
        intros D Th o u m ws; unfold restrictGrounded.
        rewrite PeerDependencyRel.filter_spec'; cbn beta iota.
        rewrite Source.DependencyRel.exists_spec'.
        apply and_iff_compat_l; split.
        - intros [[[n v] [o' us]] [HD Hb]]; cbn beta iota in Hb.
          rewrite !Bool.andb_true_iff, NEqb.eqb_true_iff, VSet.mem_spec,
            hasDepOnb_iff in Hb.
          destruct Hb as [-> [Hu Hm]]; exists n, v, us; auto.
        - intros (n & v & us & HD & Hu & Hm).
          exists ((n, v), (o, us)); split; [exact HD | cbn beta iota].
          rewrite !Bool.andb_true_iff, NEqb.eqb_true_iff, VSet.mem_spec,
            hasDepOnb_iff; auto.
      Qed.

      Lemma restrictGrounded_entry : forall D Th n v m vs o us u ws,
          Source.DependencyRel.In ((n, v), (m, vs)) D ->
          Source.DependencyRel.In ((n, v), (o, us)) D -> VSet.In u us ->
          PeerDependencyRel.In ((o, u), (m, ws)) Th ->
          PeerDependencyRel.In ((o, u), (m, ws)) (restrictGrounded D Th).
      Proof.
        intros D Th n v m vs o us u ws HDm HD Hu HTh.
        apply mem_restrictGrounded; split; [exact HTh |].
        exists n, v, us; split; [exact HD | split; [exact Hu |]].
        exists vs; exact HDm.
      Qed.

      Lemma restrictGrounded_grounded : forall D Th,
          GroundedIn (restrictGrounded D Th) D.
      Proof.
        intros D Th o u m ws HTh.
        apply mem_restrictGrounded in HTh; exact (proj2 HTh).
      Qed.

      Definition normalForm (I : Inst) : Inst :=
        {| inst_real := inst_real I
         ; inst_deps := inst_deps I
         ; inst_peers := restrictGrounded (inst_deps I) (inst_peers I)
         ; inst_gran := inst_gran I
         ; inst_root := inst_root I |}.

      Theorem peer_lift_reduce_id : forall I,
          GroundedIn (inst_peers I) (inst_deps I) -> normalForm I = I.
      Proof.
        intros [R D Th g r] Hground; unfold normalForm;
          cbn [inst_real inst_deps inst_peers inst_gran inst_root] in *.
        f_equal.
        apply PeerDependencyRel.ext; intros [[o u] [m ws]].
        rewrite mem_restrictGrounded; split; [intros [HTh _]; exact HTh |].
        intro HTh; exact (conj HTh (Hground o u m ws HTh)).
      Qed.

      Theorem peer_reduce_lift_reduce : forall I,
          reduceReal (normalForm I) = reduceReal I /\
          reduceDeps (normalForm I) = reduceDeps I.
      Proof.
        intros [R D Th g r]; split.
        - apply Reduced.PackageSet.ext; intro q; rewrite !mem_reduceReal.
          cbn [normalForm inst_real inst_deps inst_peers inst_gran inst_root].
          split; destruct 1 as [n v Hp | n v m vs u HD Hu
                               | n v m vs o us u ws w HDm HD Hu HTh Hw];
            try (apply PkgEmbed; exact Hp);
            try (eapply PkgIntermediate; eassumption).
          + apply mem_restrictGrounded in HTh.
            exact (PkgPeer _ _ _ _ n v m vs o us u ws w HDm HD Hu
                     (proj1 HTh) Hw).
          + exact (PkgPeer _ _ _ _ n v m vs o us u ws w HDm HD Hu
                     (restrictGrounded_entry D Th n v m vs o us u ws
                        HDm HD Hu HTh) Hw).
        - apply Reduced.DependencyRel.ext; intro y; rewrite !mem_reduceDeps.
          cbn [normalForm inst_real inst_deps inst_peers inst_gran inst_root].
          split; destruct 1 as [n v m vs HD | n v m vs u HD Hu
                               | n v m vs o us u ws HDm HD Hu HTh];
            try (eapply EdgeDepToIntermediate; eassumption);
            try (eapply EdgeIntermediateToDep; eassumption).
          + apply mem_restrictGrounded in HTh.
            exact (EdgePeer _ _ _ n v m vs o us u ws HDm HD Hu (proj1 HTh)).
          + exact (EdgePeer _ _ _ n v m vs o us u ws HDm HD Hu
                     (restrictGrounded_entry D Th n v m vs o us u ws
                        HDm HD Hu HTh)).
      Qed.

      Theorem peer_lift_round_trip : forall I,
          lift (inst_gran I) (inst_root I) (reduce I) = normalForm I.
      Proof.
        intro I; pose proof (peer_reduce_lift_reduce I) as [Er Ed].
        unfold lift, reduce.
        cbn [Reduced.inst_real Reduced.inst_deps].
        rewrite <- Er, <- Ed.
        change (inst_gran I) with (inst_gran (normalForm I)).
        rewrite liftReal_reduceReal, liftDeps_reduceDeps,
          (liftPeer_reduceDeps (normalForm I)
             (restrictGrounded_grounded (inst_deps I) (inst_peers I))).
        destruct I; reflexivity.
      Qed.

      Theorem peer_lift_idempotent : forall I,
          normalForm (normalForm I) = normalForm I.
      Proof.
        intro I; apply peer_lift_reduce_id, restrictGrounded_grounded.
      Qed.

      Theorem peer_lift_resolutions : forall I S pi,
          Concurrent.ParentDependency
            (Concurrent.MkInst (inst_real I) (inst_deps I) (inst_gran I)
               (inst_root I)) pi ->
          IsResolution (normalForm I) S pi <-> IsResolution I S pi.
      Proof.
        intros [R D Th g r] S pi Hdep; unfold normalForm;
          cbn [inst_real inst_deps inst_peers inst_gran inst_root] in *.
        split; intros [Hconc Hpsat];
          constructor; try exact Hconc;
          cbn [inst_real inst_deps inst_peers inst_gran inst_root] in *.
        - intros [o u] Hp n vs HTh [n' v'] Hq us HD v Hv Hpi.
          destruct (Hdep _ _ _ _ Hq) as (us' & HDo & Hu).
          refine (Hpsat (o, u) Hp n vs _ (n', v') Hq us HD v Hv Hpi).
          apply mem_restrictGrounded; split; [exact HTh |].
          exists n', v', us'; split; [exact HDo | split; [exact Hu |]].
          exists us; exact HD.
        - intros [o u] Hp n vs HTh q Hq us HD v Hv Hpi.
          apply mem_restrictGrounded in HTh.
          exact (Hpsat (o, u) Hp n vs (proj1 HTh) q Hq us HD v Hv Hpi).
      Qed.
    End Lifting.
  End Reduction.

  (* Merging dependencies and peer dependencies by the core's merge.  A
     depender's parents pick one version of a name, so resolutions are
     kept. *)
  Module Merge.
    Module SOpd := SetOps PeerDependencyElt Source.DependencyElt
      PeerDependencyRel Source.DependencyRel.
    Module SOdp := SetOps Source.DependencyElt PeerDependencyElt
      Source.DependencyRel PeerDependencyRel.

    Definition asDeps (Th : PeerDependencyRel.t) : Source.DependencyRel.t :=
      SOpd.map (fun e => e) Th.

    Definition mergePeers (Th : PeerDependencyRel.t) : PeerDependencyRel.t :=
      SOdp.map (fun e => e) (Source.Merge.merge (asDeps Th)).

    Lemma mem_asDeps : forall Th e,
        Source.DependencyRel.In e (asDeps Th) <-> PeerDependencyRel.In e Th.
    Proof.
      intros Th e; unfold asDeps; rewrite SOpd.mem_map; split;
        [intros [x [Hx ->]]; exact Hx | intro H; exists e; auto].
    Qed.

    Lemma mem_mergePeers : forall Th e,
        PeerDependencyRel.In e (mergePeers Th) <->
        Source.DependencyRel.In e (Source.Merge.merge (asDeps Th)).
    Proof.
      intros Th e; unfold mergePeers; rewrite SOdp.mem_map; split;
        [intros [x [Hx ->]]; exact Hx | intro H; exists e; auto].
    Qed.

    Definition PeersFunctionalInName (Th : PeerDependencyRel.t) : Prop :=
      forall p n vs vs', PeerDependencyRel.In (p, (n, vs)) Th ->
        PeerDependencyRel.In (p, (n, vs')) Th -> vs = vs'.

    Definition FunctionalInName (I : Inst) : Prop :=
      Source.FunctionalInName (inst_deps I) /\
      PeersFunctionalInName (inst_peers I).

    Definition merge (I : Inst) : Inst :=
      MkInst (inst_real I) (Source.Merge.merge (inst_deps I))
        (mergePeers (inst_peers I)) (inst_gran I) (inst_root I).

    Theorem merge_functionalInName : forall I, FunctionalInName (merge I).
    Proof.
      intro I; split; [apply Source.Merge.merge_functionalInName |].
      intros p n vs vs' H H'; cbn [merge inst_peers] in H, H'.
      apply mem_mergePeers in H, H'.
      exact (Source.Merge.merge_functionalInName _ _ _ _ _ H H').
    Qed.

    (* Every version a parent picks for a name meets each of its
       dependencies on it. *)
    Lemma picked_mergedVS : forall R D g r S pi q n v,
        Concurrent.IsResolution (Concurrent.MkInst R D g r) S pi ->
        PackageSet.In q S -> ParentRel.In ((n, v), q) pi ->
        (exists us, Source.DependencyRel.In (q, (n, us)) D) ->
        VSet.In v (Source.Merge.mergedVS D q n).
    Proof.
      intros R D g r S pi q n v [_ _ Hpar Hpf _ _] Hq Hp Hex.
      apply Source.Merge.mem_mergedVS; split; [exact Hex |].
      intros us Hd; destruct (Hpar q Hq n us Hd) as [v' [Hv' [_ Hp']]].
      rewrite (Hpf _ _ _ _ Hp Hp'); exact Hv'.
    Qed.

    Theorem concurrent_merge_resolution_iff : forall R D g r S pi,
        Concurrent.IsResolution
          (Concurrent.MkInst R (Source.Merge.merge D) g r) S pi <->
        Concurrent.IsResolution (Concurrent.MkInst R D g r) S pi.
    Proof.
      intros R D g r S pi; split; intros Hres; pose proof Hres as Hres';
        destruct Hres' as [Hsub Hroot Hpar Hpf Hgr Hps]; constructor;
        cbn [Concurrent.inst_real Concurrent.inst_deps Concurrent.inst_gran
             Concurrent.inst_root] in *; try assumption.
      - intros p Hp n vs Hd.
        destruct (Hpar p Hp n (Source.Merge.mergedVS D p n))
          as [v [Hv HS]];
          [apply Source.Merge.mem_merge; split; [exists vs; exact Hd |];
           reflexivity |].
        exists v; split; [| exact HS].
        exact (proj2 (proj1 (Source.Merge.mem_mergedVS _ _ _ _) Hv) vs Hd).
      - intros p Hp n vs Hd.
        apply Source.Merge.mem_merge in Hd; destruct Hd as [[vs0 H0] ->].
        destruct (Hpar p Hp n vs0 H0) as [v [Hv [HS Hpi]]].
        exists v; split; [| split; [exact HS | exact Hpi]].
        exact (picked_mergedVS R D g r S pi p n v Hres Hp Hpi
                 (ex_intro _ vs0 H0)).
    Qed.

    Theorem merge_resolution_iff : forall I S pi,
        IsResolution (merge I) S pi <-> IsResolution I S pi.
    Proof.
      intros [R D Th g r] S pi; unfold merge;
        cbn [inst_real inst_deps inst_peers inst_gran inst_root].
      split; intros [Hc Hsat];
        cbn [inst_real inst_deps inst_peers inst_gran inst_root] in Hc, Hsat.
      - pose proof (proj1 (concurrent_merge_resolution_iff R D g r S pi) Hc)
          as Hc'.
        constructor; [exact Hc' |]; cbn [inst_deps inst_peers].
        intros p Hp n vs Ht q Hq us Hd v Hv Hpi.
        destruct Hc as [_ _ _ _ _ Hps].
        assert (Hm : VSet.In v
                  (Source.Merge.mergedVS (asDeps Th) p n)).
        { apply (Hsat p Hp n _ (proj2 (mem_mergePeers _ _)
                   (proj2 (Source.Merge.mem_merge _ _ _ _)
                      (conj (ex_intro _ vs (proj2 (mem_asDeps _ _) Ht))
                         eq_refl)))
                 q Hq (Source.Merge.mergedVS D q n)).
          - apply Source.Merge.mem_merge; split; [exists us; exact Hd |].
            reflexivity.
          - exact (picked_mergedVS R D g r S pi q n v Hc' (proj2 (Hps _ _ Hq))
                     Hpi (ex_intro _ us Hd)).
          - exact Hpi. }
        apply Source.Merge.mem_mergedVS in Hm.
        exact (proj2 Hm vs (proj2 (mem_asDeps _ _) Ht)).
      - pose proof (proj2 (concurrent_merge_resolution_iff R D g r S pi) Hc)
          as Hc'.
        constructor; [exact Hc' |]; cbn [inst_deps inst_peers].
        intros p Hp n vs Ht q Hq us Hd v Hv Hpi.
        apply mem_mergePeers, Source.Merge.mem_merge in Ht.
        destruct Ht as [Hex ->].
        apply Source.Merge.mem_merge in Hd; destruct Hd as [[us0 H0] ->].
        apply Source.Merge.mem_mergedVS in Hv.
        apply Source.Merge.mem_mergedVS; split.
        + exact Hex.
        + intros vs1 H1; apply mem_asDeps in H1.
          exact (Hsat p Hp n vs1 H1 q Hq us0 H0 v (proj2 Hv us0 H0) Hpi).
    Qed.
  End Merge.

  Module AsReduction <: Signatures.Reduction Reduction.Reduced.AsCalculus.
    Definition Inst := Inst.
    Definition Resolution := (PackageSet.t * ParentRel.t)%type.
    Definition IsResolution (I : Inst) (Sp : Resolution) :=
      IsResolution I (fst Sp) (snd Sp).
    Definition SoundnessHyp (_ : Inst) := True.
    Definition CompletenessHyp (_ : Inst) := True.
    Definition reduce := Reduction.reduce.
    Definition decode (I : Inst) (S : Reduction.Reduced.PackageSet.t) :
        Resolution :=
      (Concurrent.Reduction.concurrentResolution (inst_gran I) S,
       Reduction.parents I S).
    Definition encode (I : Inst) (Sp : Resolution) :=
      Reduction.coreResolution I (fst Sp) (snd Sp).
    Definition soundness I S (_ : SoundnessHyp I) :=
      Reduction.peer_soundness I S.
    Definition completeness I Sp (_ : CompletenessHyp I) :=
      Reduction.peer_completeness I (fst Sp) (snd Sp).
  End AsReduction.

  Module AsLift
      <: Signatures.IsLift Reduction.Reduced.AsCalculus AsReduction.
    Module L := Reduction.Lifting.
    Definition LiftInput := ((V.t -> G.t) * Package.t)%type.
    Definition liftInput (I : Inst) : LiftInput := (inst_gran I, inst_root I).
    Definition RoundTripHyp (_ : Inst) := True.
    Definition ResolutionsHyp (I : Inst) (Sp : AsReduction.Resolution) :=
      Concurrent.ParentDependency
        (Concurrent.MkInst (inst_real I) (inst_deps I) (inst_gran I)
           (inst_root I)) (snd Sp).
    Definition lift (J : LiftInput) := L.lift (fst J) (snd J).
    Definition normalForm := L.normalForm.
    Definition lift_round_trip I (_ : RoundTripHyp I) :=
      L.peer_lift_round_trip I.
    Definition lift_resolutions I Sp (H : ResolutionsHyp I Sp) :=
      L.peer_lift_resolutions I (fst Sp) (snd Sp) H.
    Definition lift_idempotent := L.peer_lift_idempotent.
  End AsLift.
End PeerDependency.
