From PackageCalculus Require Signatures.

(* A lift that is also correct on core instances its reduction did not
   produce.  It shares the calculus's existing lift's input, normal form
   and hypotheses, so Round-Trip, Resolutions and Idempotent mean what
   they mean there.  Its decode and encode are the reduction's own, read
   at the lift's instance: with free ones, chosen per core instance,
   soundness and completeness would say only that the core instance and
   its lift are equisatisfiable. *)
Module Type IsStructuralLift (Target : Signatures.Calculus)
    (Source : Signatures.Reduction Target)
    (L : Signatures.IsLift Target Source).

  Parameter lift : L.LiftInput -> Target.Inst -> Source.Inst.
  Parameter lift_round_trip : forall I, L.RoundTripHyp I ->
      lift (L.liftInput I) (Source.reduce I) = L.normalForm I.

  (* Named as for a reduction, with J in reduce's place. *)
  Definition Sound (J : Source.Inst) (I' : Target.Inst) : Prop :=
    forall S, Source.IsResolution J S ->
      Target.IsResolution I' (Source.encode J S).
  Definition Complete (J : Source.Inst) (I' : Target.Inst) : Prop :=
    forall S, Target.IsResolution I' S ->
      Source.IsResolution J (Source.decode J S).

  (* Some instance with this input is correct for I': no lift can be
     correct on a core instance outside this. *)
  Definition Liftable (x : L.LiftInput) (I' : Target.Inst) : Prop :=
    exists J, L.liftInput J = x /\ Sound J I' /\ Complete J I'.

  Parameter StructuralHyp : L.LiftInput -> Target.Inst -> Prop.
  Parameter structural_hyp_reduce : forall I,
      Source.SoundnessHyp I -> Source.CompletenessHyp I -> L.RoundTripHyp I ->
      StructuralHyp (L.liftInput I) (Source.reduce I).

  Parameter lift_correct : forall x I', Liftable x I' -> StructuralHyp x I' ->
      Sound (lift x I') I' /\ Complete (lift x I') I'.
End IsStructuralLift.
