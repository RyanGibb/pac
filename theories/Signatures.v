Module Type Calculus.
  Parameter Inst : Type.
  Parameter Resolution : Type.
  Parameter IsResolution : Inst -> Resolution -> Prop.
End Calculus.

Module Type Reduction (Target : Calculus).
  Include Calculus.

  Parameter SoundnessHyp : Inst -> Prop.
  Parameter CompletenessHyp : Inst -> Prop.
  Parameter RetractionHyp : Inst -> Resolution -> Prop.
  Parameter ResolutionEq : Resolution -> Resolution -> Prop.

  Parameter reduce : Inst -> Target.Inst.
  Parameter decode : Inst -> Target.Resolution -> Resolution.
  Parameter encode : Inst -> Resolution -> Target.Resolution.

  Parameter soundness : forall I S, SoundnessHyp I ->
      Target.IsResolution (reduce I) S -> IsResolution I (decode I S).
  Parameter completeness : forall I S, CompletenessHyp I ->
      IsResolution I S -> Target.IsResolution (reduce I) (encode I S).
  Parameter retraction : forall I S,
      IsResolution I S -> RetractionHyp I S ->
      ResolutionEq (decode I (encode I S)) S.
End Reduction.

Module Type Lift (Target : Calculus) (Source : Reduction Target).
  Parameter LiftInput : Type.
  Parameter liftInput : Source.Inst -> LiftInput.
  Parameter LiftReduceHyp : Source.Inst -> Prop.
  Parameter ResolutionIffHyp : Source.Inst -> Source.Resolution -> Prop.

  Parameter lift : LiftInput -> Target.Inst -> option Source.Inst.
  Parameter normalForm : Source.Inst -> Source.Inst.

  Parameter lift_reduce : forall I, LiftReduceHyp I ->
      lift (liftInput I) (Source.reduce I) = Some (normalForm I).
  Parameter lift_reduce_resolution_iff : forall I S, ResolutionIffHyp I S ->
      Source.IsResolution (normalForm I) S <-> Source.IsResolution I S.
  Parameter lift_reduce_idem : forall I,
      normalForm (normalForm I) = normalForm I.
End Lift.
