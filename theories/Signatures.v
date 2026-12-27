Module Type Calculus.
  Parameter Inst : Type.
  Parameter Resolution : Type.
  Parameter IsResolution : Inst -> Resolution -> Prop.
End Calculus.

Module Type Reduction (Target : Calculus).
  Include Calculus.

  Parameter SoundnessHyp : Inst -> Prop.
  Parameter CompletenessHyp : Inst -> Prop.

  Parameter reduce : Inst -> Target.Inst.
  Parameter decode : Inst -> Target.Resolution -> Resolution.
  Parameter encode : Inst -> Resolution -> Target.Resolution.

  Parameter soundness : forall I S, SoundnessHyp I ->
      Target.IsResolution (reduce I) S -> IsResolution I (decode I S).
  Parameter completeness : forall I S, CompletenessHyp I ->
      IsResolution I S -> Target.IsResolution (reduce I) (encode I S).
End Reduction.

(* A lift goes into W, the calculus over names wide enough to name every
   core package, so that what it does not recognise it can carry.  It is
   given only what the reduction erases, never the root. *)
Module Type CarryingCodec (Target : Calculus) (Source : Reduction Target).
  Declare Module W : Calculus.
  Parameter CarryInput : Type.
  Parameter carryInput : Source.Inst -> CarryInput.
  Parameter embedW : Source.Inst -> W.Inst.
  Parameter encodeW : W.Inst -> W.Resolution -> Target.Resolution.
  Parameter decodeW : W.Inst -> Target.Resolution -> W.Resolution.
End CarryingCodec.

Module Carrying (Target : Calculus) (Source : Reduction Target)
    (K : CarryingCodec Target Source).
  Definition Sound (J : K.W.Inst) (I' : Target.Inst) : Prop :=
    forall S, K.W.IsResolution J S ->
      Target.IsResolution I' (K.encodeW J S).
  Definition Complete (J : K.W.Inst) (I' : Target.Inst) : Prop :=
    forall S', Target.IsResolution I' S' ->
      K.W.IsResolution J (K.decodeW J S').

  Module Type IsLift.
    Parameter RoundTripHyp : Source.Inst -> Prop.
    Parameter ResolutionsHyp : Source.Inst -> Source.Resolution -> Prop.
    Parameter normalForm : Source.Inst -> Source.Inst.
    Parameter lift : K.CarryInput -> Target.Inst -> K.W.Inst.

    Parameter lift_round_trip : forall I, RoundTripHyp I ->
        lift (K.carryInput I) (Source.reduce I) = K.embedW (normalForm I).
    Parameter lift_resolutions : forall I S, ResolutionsHyp I S ->
        Source.IsResolution (normalForm I) S <-> Source.IsResolution I S.
    Parameter lift_idempotent : forall I,
        normalForm (normalForm I) = normalForm I.
    Parameter lift_correct : forall z I',
        Sound (lift z I') I' /\ Complete (lift z I') I'.
  End IsLift.
End Carrying.
