From Stdlib Require Import MSets List.
From PackageCalculus Require Import Prelude Core PackageFormula
  ConcurrentFeature Conflict Crossing.
Import ListNotations.

(* The figure: a Package Formula instance I_Psi, a Concurrent Feature
   instance I_CF and a Conflict instance I_Gamma, joined as
   Sum (Sum I_Psi I_CF) I_Gamma, with crossings on the shared names
   d_alpha = 0 and d_beta = 1. *)
Module PF := PackageFormula Nat_as_OT Nat_as_OT.
Module CF := ConcurrentFeature Nat_as_OT Nat_as_OT BoolOT Nat_as_OT.
Module Conf := Conflict Nat_as_OT Nat_as_OT.
Module PC := Sum
  PF.Reduction.ReducedN_OT PF.Reduction.ReducedV_OT PF.Reduction.Reduced
  PF.AsReduction PF.AsRepresentative
  CF.Reduction.ReducedN_OT Nat_as_OT CF.Reduction.Reduced
  CF.AsReduction CF.AsRepresentative.
Module PCC := Sum PC.N PC.V PC.C PC.AsReduction PC.AsRepresentative
  Nat_as_OT Conf.Reduction.ReducedV_OT Conf.Reduction.Reduced
  Conf.AsReduction Conf.AsRepresentative.
Module K := Crossing PCC.N PCC.V PCC.C PCC.AsReduction PCC.AsRepresentative
  Nat_as_OT Nat_as_OT.

Ltac memsimpl :=
  repeat first
    [ rewrite PF.PackageSet.mem_ofList in *
    | rewrite PF.DependencyRel.mem_ofList in *
    | rewrite PF.VSet.mem_ofList in *
    | rewrite CF.PackageSet.mem_ofList in *
    | rewrite CF.Feature.FeaturedSet.mem_ofList in *
    | rewrite CF.Feature.FSet.mem_ofList in *
    | rewrite CF.Feature.SupportRel.mem_ofList in *
    | rewrite CF.Feature.ParameterisedDependencyRel.mem_ofList in *
    | rewrite CF.ParentRel.mem_ofList in *
    | rewrite CF.VSet.mem_ofList in *
    | rewrite Conf.PackageSet.mem_ofList in *
    | rewrite K.VSetK.mem_ofList in * ];
  cbn [List.In] in *.

(* A membership of a listed set, one goal per element. *)
Ltac cases H :=
  repeat match type of H with
         | _ \/ _ => destruct H as [H | H]
         | False => destruct H
         end;
  inversion H; subst.

(* A membership of a listed set, by its position in the list. *)
Ltac done_in :=
  repeat split; cbn [List.In]; repeat (first [left; reflexivity | right]).

Ltac dom_simpl :=
  cbv beta iota delta [PCC.AsRepresentative.dom PC.AsRepresentative.dom
    CF.AsRepresentative.dom Conf.AsRepresentative.dom fst snd].

(* I_Psi: r = 0, a = 1, b = 2. *)
Definition I_Psi : PF.Inst :=
  PF.MkInst (PF.PackageSet.ofList [(0, 1); (1, 1); (2, 1)])
    (PF.DependencyRel.ofList
       [((0, 1), PF.FConj (PF.FAtom 1 (PF.VSet.ofList [1]))
                   (PF.FAtom 2 (PF.VSet.ofList [1])))])
    (0, 1).

(* I_CF: r' = 0, q_a = 1, q_b = 2, D = 3; alpha = false, beta = true;
   g(v) = v. *)
Definition I_CF : CF.Inst :=
  CF.MkInst (CF.PackageSet.ofList [(0, 1); (1, 1); (2, 1); (3, 1); (3, 2)])
    (CF.Feature.SupportRel.ofList [((3, 1), false); ((3, 2), true)])
    (CF.Feature.ParameterisedDependencyRel.ofList
       [((1, 1), (3, (CF.VSet.ofList [1], CF.Feature.FSet.ofList [false])));
        ((2, 1), (3, (CF.VSet.ofList [2], CF.Feature.FSet.ofList [true])))])
    CF.Feature.AdditionalDependencyRel.empty
    (fun v => v)
    (0, 1).

(* I_Gamma: r'' = 0, l = 1. *)
Definition I_Gamma : Conf.Inst :=
  Conf.MkInst (Conf.PackageSet.ofList [(0, 1); (1, 2)])
    Conf.Source.DependencyRel.empty Conf.ConflictRel.empty (0, 1).

Definition I_X : PCC.AsReduction.Inst := ((I_Psi, I_CF), I_Gamma).

Definition crossings :
    list (PCC.AsRepresentative.Package * (nat * K.VSetK.t)) :=
  [(inl (inl (1, 1)), (0, K.VSetK.ofList [1]));
   (inl (inl (2, 1)), (1, K.VSetK.ofList [1]))].

Definition provides : list (PCC.AsRepresentative.Package * (nat * nat)) :=
  [(inl (inr (1, 1)), (0, 1)); (inl (inr (2, 1)), (1, 1));
   (inr (1, 2), (1, 1))].

Definition S_Psi : PF.PackageSet.t :=
  PF.PackageSet.ofList [(0, 1); (1, 1); (2, 1)].

Lemma psi_resolution : PF.IsResolution I_Psi S_Psi.
Proof.
  unfold I_Psi, S_Psi; constructor;
    cbn [PF.inst_real PF.inst_deps PF.inst_root].
  - intros x Hx; exact Hx.
  - memsimpl; done_in.
  - intros p Hp psi Hd; memsimpl; cases Hd.
    cbn [PF.Satisfies]; split; exists 1; memsimpl; done_in.
  - intros n v v' H H'; memsimpl; intuition congruence.
Qed.

Lemma gamma_resolution : forall l,
    (forall n v, List.In (n, v) l -> List.In (n, v) [(0, 1); (1, 2)]) ->
    List.In (0, 1) l ->
    (forall n v v', List.In (n, v) l -> List.In (n, v') l -> v = v') ->
    Conf.IsResolution I_Gamma (Conf.PackageSet.ofList l).
Proof.
  intros l Hsub Hroot Huniq; unfold I_Gamma; constructor;
    [constructor |]; cbn [Conf.inst_real Conf.inst_deps Conf.inst_conf
      Conf.inst_root Conf.Source.inst_real Conf.Source.inst_deps
      Conf.Source.inst_root].
  - intros [n v] Hx; memsimpl; exact (Hsub _ _ Hx).
  - memsimpl; exact Hroot.
  - intros p _ n vs Hd; destruct (Conf.Source.DependencyRel.empty_spec Hd).
  - intros n v v' H H'; memsimpl; exact (Huniq _ _ _ H H').
  - intros p _ n vs Hg; destruct (Conf.ConflictRel.empty_spec Hg).
Qed.

Ltac cf_dep v :=
  exists v; solve
    [ split; [memsimpl; done_in |];
      split; [eexists; split; [intros x Hx; exact Hx | memsimpl; done_in]
             | memsimpl; done_in] ].

(* A Concurrent Feature resolution whose packages are among the figure's,
   each depending only as I_CF says. *)
Ltac cf_resolution :=
  unfold I_CF; constructor;
    cbn [CF.inst_real CF.inst_support CF.inst_depsF CF.inst_depsA
         CF.inst_gran CF.inst_root];
  [ intros p fs H; memsimpl; cases H; memsimpl; done_in
  | memsimpl; done_in
  | split;
    [ intros p fs_p Hp n vs fs Hd; memsimpl; cases Hd; memsimpl;
      cases Hp; first [cf_dep 1 | cf_dep 2]
    | intros p fs_p Hp f Hf n vs fs Hd;
      destruct (CF.Feature.AdditionalDependencyRel.empty_spec Hd) ]
  | intros n v v' p H H'; memsimpl; intuition congruence
  | intros n v v' fs fs' _ _ Hne; exact Hne
  | intros n v fs fs' H H'; memsimpl; intuition congruence
  | intros p fs f H Hf; memsimpl; cases H;
    first [ destruct (CF.Feature.FSet.empty_spec Hf)
          | memsimpl; cases Hf; memsimpl; done_in ]
  | intros q p H; memsimpl; cases H;
    split; eexists; memsimpl; done_in ].

(* (i): q_b provides d_beta. *)
Definition S_CF_i : CF.AsReduction.Resolution :=
  (CF.Feature.FeaturedSet.ofList
     [((0, 1), CF.Feature.FSet.empty); ((1, 1), CF.Feature.FSet.empty);
      ((2, 1), CF.Feature.FSet.empty);
      ((3, 1), CF.Feature.FSet.ofList [false]);
      ((3, 2), CF.Feature.FSet.ofList [true])],
   CF.ParentRel.ofList [((3, 1), (1, 1)); ((3, 2), (2, 1))]).
Definition S_i : PCC.AsReduction.Resolution :=
  ((S_Psi, S_CF_i), Conf.PackageSet.ofList [(0, 1)]).

(* (ii): l provides d_beta, and q_b is not selected. *)
Definition S_CF_ii : CF.AsReduction.Resolution :=
  (CF.Feature.FeaturedSet.ofList
     [((0, 1), CF.Feature.FSet.empty); ((1, 1), CF.Feature.FSet.empty);
      ((3, 1), CF.Feature.FSet.ofList [false])],
   CF.ParentRel.ofList [((3, 1), (1, 1))]).
Definition S_ii : PCC.AsReduction.Resolution :=
  ((S_Psi, S_CF_ii), Conf.PackageSet.ofList [(0, 1); (1, 2)]).

Lemma crossing_i : K.IsResolution I_X crossings provides S_i.
Proof.
  split.
  - split; [split |].
    + exact psi_resolution.
    + cbv beta iota delta [CF.AsReduction.IsResolution I_X S_i S_CF_i
        fst snd].
      cf_resolution.
    + apply gamma_resolution; intros; cbn [List.In] in *;
        intuition congruence.
  - intros p n vs Hk Hp; unfold crossings in Hk; cbn [List.In] in Hk.
    destruct Hk as [E | [E | []]]; injection E as <- <- <-.
    + exists (inl (inr (1, 1))), 1; split; [| unfold provides; memsimpl;
                                             done_in].
      dom_simpl; exists CF.Feature.FSet.empty; unfold S_i, S_CF_i;
      cbn [fst snd]; memsimpl; done_in.
    + exists (inl (inr (2, 1))), 1; split; [| unfold provides; memsimpl;
                                             done_in].
      dom_simpl; exists CF.Feature.FSet.empty; unfold S_i, S_CF_i;
      cbn [fst snd]; memsimpl; done_in.
Qed.

Lemma crossing_ii : K.IsResolution I_X crossings provides S_ii.
Proof.
  split.
  - split; [split |].
    + exact psi_resolution.
    + cbv beta iota delta [CF.AsReduction.IsResolution I_X S_ii S_CF_ii
        fst snd].
      cf_resolution.
    + apply gamma_resolution; intros; cbn [List.In] in *;
        intuition congruence.
  - intros p n vs Hk Hp; unfold crossings in Hk; cbn [List.In] in Hk.
    destruct Hk as [E | [E | []]]; injection E as <- <- <-.
    + exists (inl (inr (1, 1))), 1; split; [| unfold provides; memsimpl;
                                             done_in].
      dom_simpl; exists CF.Feature.FSet.empty; unfold S_ii, S_CF_ii;
      cbn [fst snd]; memsimpl; done_in.
    + exists (inr (1, 2)), 1; split; [| unfold provides; memsimpl;
                                       done_in].
      dom_simpl; unfold S_ii; cbn [fst snd]; memsimpl; done_in.
Qed.

Lemma core_i : K.Reduced.IsResolution (K.reduce I_X crossings provides)
    (K.encode I_X crossings provides S_i).
Proof.
  exact (K.crossing_completeness _ _ _ _ (conj (conj I I) I) crossing_i).
Qed.

Lemma core_ii : K.Reduced.IsResolution (K.reduce I_X crossings provides)
    (K.encode I_X crossings provides S_ii).
Proof.
  exact (K.crossing_completeness _ _ _ _ (conj (conj I I) I) crossing_ii).
Qed.

(* The representatives, as packages of Sum (Sum I_Psi I_CF) I_Gamma. *)
Definition psi (n v : nat) : PCC.C.Package.t :=
  (inl (inl (PF.Reduction.ReducedN.Orig n)),
   inl (inl (PF.Reduction.ReducedV.Orig v))).
Definition cf (n v : nat) : PCC.C.Package.t :=
  (inl (inr (CF.Reduction.ReducedN.GranularOrig n v)), inl (inr v)).
Definition gamma (n v : nat) : PCC.C.Package.t :=
  (inr n, inr (Conf.Reduction.ReducedV.Orig v)).

Definition sel (n : nat) : K.ReducedN.t := K.Selector n (K.VSetK.ofList [1]).
Definition on (p : PCC.C.Package.t) : K.Reduced.Dependee.t :=
  (K.TN.tag (fst p), K.Reduced.VSet.singleton (K.TV.tag (snd p))).

(* The thesis's Delta_K for the figure, the root's edges included. *)
Definition delta_K : list K.Reduced.DependencyElt.t :=
  [(K.S.tagPkg (psi 1 1),
    (sel 0, K.Reduced.VSet.ofList [K.Provider (cf 1 1) 1]));
   ((sel 0, K.Provider (cf 1 1) 1), on (cf 1 1));
   (K.S.tagPkg (psi 2 1),
    (sel 1, K.Reduced.VSet.ofList
              [K.Provider (cf 2 1) 1; K.Provider (gamma 1 2) 1]));
   ((sel 1, K.Provider (cf 2 1) 1), on (cf 2 1));
   ((sel 1, K.Provider (gamma 1 2) 1), on (gamma 1 2));
   (K.S.tagPkg (psi 0 1), on (cf 0 1));
   (K.S.tagPkg (psi 0 1), on (gamma 0 1))].

(* Every other edge is one of an instance's own reduction. *)
Definition pfDeps (I : PF.Inst) : PF.Reduction.Reduced.DependencyRel.t :=
  PF.Reduction.Reduced.inst_deps (PF.AsReduction.reduce I).
Definition cfDeps (I : CF.Inst) : CF.Reduction.Reduced.DependencyRel.t :=
  CF.Reduction.Reduced.inst_deps (CF.AsReduction.reduce I).
Definition confDeps (I : Conf.Inst) :
    Conf.Reduction.Reduced.DependencyRel.t :=
  Conf.Reduction.Reduced.inst_deps (Conf.AsReduction.reduce I).
Definition instanceDeps : K.Reduced.DependencyRel.t :=
  K.S.tagDeps (PCC.C.DependencyRel.union
    (PCC.S1.tagDeps (PC.C.DependencyRel.union
       (PC.S1.tagDeps (pfDeps I_Psi)) (PC.S2.tagDeps (cfDeps I_CF))))
    (PCC.S2.tagDeps (confDeps I_Gamma))).

Example reduced_dependencies :
  K.Reduced.DependencyRel.equal (K.reduceDeps I_X crossings provides)
    (K.Reduced.DependencyRel.union (K.Reduced.DependencyRel.ofList delta_K)
       instanceDeps) = true.
Proof. vm_compute; reflexivity. Qed.

Example reduced_root :
  K.Reduced.inst_root (K.reduce I_X crossings provides) = K.S.tagPkg (psi 0 1).
Proof. vm_compute; reflexivity. Qed.

(* d_beta's selector takes q_b in (i) and l in (ii). *)
Example choose_i :
  K.chooseSelector I_X provides S_i 1 (K.VSetK.ofList [1]) =
  Some (K.Provider (cf 2 1) 1).
Proof. vm_compute; reflexivity. Qed.

Example choose_ii :
  K.chooseSelector I_X provides S_ii 1 (K.VSetK.ofList [1]) =
  Some (K.Provider (gamma 1 2) 1).
Proof. vm_compute; reflexivity. Qed.
