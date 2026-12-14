Module Type Calculus.
  Parameter Inst : Type.
  Parameter Resolution : Type.
  Parameter IsResolution : Inst -> Resolution -> Prop.
End Calculus.

(* The core, the target of every lift.  A lift is correct on core
   instances functional in name, and merging makes any instance so while
   keeping its resolutions. *)
Module Type CoreCalculus.
  Include Calculus.
  Parameter FunctionalInName : Inst -> Prop.
  Parameter merge : Inst -> Inst.
  Parameter merge_functionalInName : forall I, FunctionalInName (merge I).
  Parameter merge_resolution_iff : forall I S,
      IsResolution (merge I) S <-> IsResolution I S.
End CoreCalculus.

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

Module Carrying (Target : CoreCalculus) (Source : Reduction Target)
    (K : CarryingCodec Target Source).
  Definition Sound (J : K.W.Inst) (I' : Target.Inst) : Prop :=
    forall S, K.W.IsResolution J S ->
      Target.IsResolution I' (K.encodeW J S).
  Definition Complete (J : K.W.Inst) (I' : Target.Inst) : Prop :=
    forall S', Target.IsResolution I' S' ->
      K.W.IsResolution J (K.decodeW J S').

  (* Def. Lift's five conditions: Round-Trip, Resolutions, Idempotent, and
     Soundness and Completeness in lift_correct. *)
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
    Parameter lift_correct : forall c I', Target.FunctionalInName I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsLift.

  Module Merged (Lf : IsLift).
    Theorem merge_lift_correct : forall c I',
        Sound (Lf.lift c (Target.merge I')) I' /\
        Complete (Lf.lift c (Target.merge I')) I'.
    Proof.
      intros c I'.
      destruct (Lf.lift_correct c _ (Target.merge_functionalInName I'))
        as [Hs Hc]; split.
      - intros S HS; apply Target.merge_resolution_iff; exact (Hs S HS).
      - intros S' HS'; apply Hc, Target.merge_resolution_iff; exact HS'.
    Qed.
  End Merged.
End Carrying.
