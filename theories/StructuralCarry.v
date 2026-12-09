From Stdlib Require Import Orders List Bool.
From PackageCalculus Require Import Prelude Core ConflictClass.

(* The carrying variant, for Conflict Class.  The lift goes into Conflict
   Class over wider names, N + N and V + N, which name every core package:
   inl for an original name or version, inr for a class name or a Name
   version.  A pattern the lift does not recognise can then stay as it is.
   Decode and encode are the reduction's own on the classes the lift
   recognises, and the identity on everything it carries. *)
Module StructuralCarry (N V : UsualOrderedType).
  Module CC := ConflictClass N V.
  Import CC.Reduction.
  Module C := CC.Reduction.Reduced.
  Module NW := SumUOT N N.
  Module VW := SumUOT V N.
  Module W := ConflictClass NW VW.

  Definition toCore (p : W.Package.t) : C.Package.t :=
    match p with
    | (inl n, inl v) => (Name.Orig n, Version.Orig v)
    | (inl n, inr m) => (Name.Orig n, Version.Name m)
    | (inr k, inl v) => (Name.Class k, Version.Orig v)
    | (inr k, inr m) => (Name.Class k, Version.Name m)
    end.

  Definition fromCore (q : C.Package.t) : W.Package.t :=
    match q with
    | (Name.Orig n, Version.Orig v) => (inl n, inl v)
    | (Name.Orig n, Version.Name m) => (inl n, inr m)
    | (Name.Class k, Version.Orig v) => (inr k, inl v)
    | (Name.Class k, Version.Name m) => (inr k, inr m)
    end.

  (* An instance of Conflict Class, read in the wider names. *)
  Definition embedPkgW (p : CC.Package.t) : W.Package.t :=
    (inl (fst p), inl (snd p)).

  Module SOp := SetOps CC.Package W.Package CC.PackageSet W.PackageSet.
  Module SOv := SetOps V VW CC.VSet W.VSet.
  Module SOd := SetOps CC.Source.DependencyElt W.Source.DependencyElt
    CC.Source.DependencyRel W.Source.DependencyRel.
  Module SOc := SetOps CC.ConflictClassElt W.ConflictClassElt
    CC.ConflictClassRel W.ConflictClassRel.

  Definition embedW (I : CC.Inst) : W.Inst :=
    W.MkInst (SOp.map embedPkgW (CC.inst_real I))
      (SOd.map (fun '(p, (n, vs)) =>
                  (embedPkgW p, (inl n, SOv.map inl vs)))
         (CC.inst_deps I))
      (SOc.map (fun '(p, k) => (embedPkgW p, inl k)) (CC.inst_cls I))
      (embedPkgW (CC.inst_root I)).

  (* A class the lift recognises: one its instance has a member of. *)
  Definition recognised (J : W.Inst) (k : N.t) : bool :=
    existsb (fun '((_, c)) =>
               match c with
               | inl k' => match N.compare k k' with Eq => true | _ => false
                           end
               | inr _ => false
               end)
      (W.ConflictClassRel.elements (W.inst_cls J)).

  Module SOe := SetOps W.Package C.Package W.PackageSet C.PackageSet.
  Module SOk := SetOps W.ConflictClassElt C.Package W.ConflictClassRel
    C.PackageSet.

  (* The reduction's encode on recognised classes: a chosen member (n, v)
     of class inl k brings (Class k, Name n).  Carried packages map to
     themselves. *)
  Definition encodeW (J : W.Inst) (S : W.PackageSet.t) : C.PackageSet.t :=
    C.PackageSet.union (SOe.map toCore S)
      (SOk.filterMap (fun '((p, c)) =>
          match p, c with
          | (inl n, inl _), inl k =>
              if W.PackageSet.mem p S
              then Some (Name.Class k, Version.Name n) else None
          | _, _ => None
          end)
        (W.inst_cls J)).

  Module SOd' := SetOps C.Package W.Package C.PackageSet W.PackageSet.

  (* The reduction's decode drops the class packages of recognised
     classes; every other core package maps to itself. *)
  Definition decodeW (J : W.Inst) (S' : C.PackageSet.t) : W.PackageSet.t :=
    SOd'.filterMap (fun q =>
        match q with
        | (Name.Class k, Version.Name _) =>
            if recognised J k then None else Some (fromCore q)
        | _ => Some (fromCore q)
        end) S'.

  Definition Sound (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S, W.IsResolution J S -> C.IsResolution I' (encodeW J S).
  Definition Complete (J : W.Inst) (I' : C.Inst) : Prop :=
    forall S', C.IsResolution I' S' -> W.IsResolution J (decodeW J S').

  (* The lift takes only what the reduction erases, here nothing: the
     root it reads off the core. *)
  Definition CarryInput := unit.
  Definition carryInput (_ : CC.Inst) : CarryInput := tt.

  Definition Liftable (I' : C.Inst) : Prop :=
    exists J, Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : CarryInput -> C.Inst -> W.Inst.
    Parameter lift_round_trip : forall I, CC.AsLift.RoundTripHyp I ->
        lift (carryInput I) (CC.AsReduction.reduce I) =
        embedW (CC.AsLift.normalForm I).

    Parameter StructuralHyp : CarryInput -> C.Inst -> Prop.
    Parameter structural_hyp_reduce : forall I,
        CC.AsReduction.SoundnessHyp I -> CC.AsReduction.CompletenessHyp I ->
        CC.AsLift.RoundTripHyp I ->
        StructuralHyp (carryInput I) (CC.AsReduction.reduce I).

    Parameter lift_correct : forall c I', Liftable I' ->
        StructuralHyp c I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsCarryingLift.
End StructuralCarry.
