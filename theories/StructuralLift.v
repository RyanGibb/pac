From PackageCalculus Require Signatures.

(* A lift that is also correct on core instances its reduction did not
   produce.  Its decode and encode are the reduction's own, read at the
   lift's instance: with free ones, chosen per core instance, soundness
   and completeness would say only that the core instance and its lift
   are equisatisfiable. *)
Module Type IsStructuralLift (Target : Signatures.Calculus)
    (Source : Signatures.Reduction Target).
  Include Signatures.IsLift Target Source.

  Parameter StructuralHyp : LiftInput -> Target.Inst -> Prop.

  Parameter structural_hyp_reduce : forall I,
      Source.SoundnessHyp I -> Source.CompletenessHyp I -> RoundTripHyp I ->
      StructuralHyp (liftInput I) (Source.reduce I).
  Parameter structural_hyp_beyond : exists x I',
      StructuralHyp x I' /\ forall I, Source.reduce I <> I'.

  Parameter lift_soundness : forall x I' S, StructuralHyp x I' ->
      Source.IsResolution (lift x I') S ->
      Target.IsResolution I' (Source.encode (lift x I') S).
  Parameter lift_completeness : forall x I' S, StructuralHyp x I' ->
      Target.IsResolution I' S ->
      Source.IsResolution (lift x I') (Source.decode (lift x I') S).
End IsStructuralLift.
