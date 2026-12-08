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

  Parameter StructuralHyp : L.LiftInput -> Target.Inst -> Prop.
  Parameter structural_hyp_reduce : forall I,
      Source.SoundnessHyp I -> Source.CompletenessHyp I -> L.RoundTripHyp I ->
      StructuralHyp (L.liftInput I) (Source.reduce I).
  Parameter structural_hyp_beyond : exists x I',
      StructuralHyp x I' /\ forall I, Source.reduce I <> I'.

  (* Named as for a reduction, with the lift in reduce's place. *)
  Parameter lift_soundness : forall x I' S, StructuralHyp x I' ->
      Source.IsResolution (lift x I') S ->
      Target.IsResolution I' (Source.encode (lift x I') S).
  Parameter lift_completeness : forall x I' S, StructuralHyp x I' ->
      Target.IsResolution I' S ->
      Source.IsResolution (lift x I') (Source.decode (lift x I') S).
End IsStructuralLift.
