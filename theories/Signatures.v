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

Module Type IsLift (Target : Calculus) (Source : Reduction Target).
  Parameter LiftInput : Type.
  Parameter liftInput : Source.Inst -> LiftInput.
  Parameter RoundTripHyp : Source.Inst -> Prop.
  Parameter ResolutionsHyp : Source.Inst -> Source.Resolution -> Prop.

  Parameter lift : LiftInput -> Target.Inst -> Source.Inst.
  Parameter normalForm : Source.Inst -> Source.Inst.

  Parameter lift_round_trip : forall I, RoundTripHyp I ->
      lift (liftInput I) (Source.reduce I) = normalForm I.
  Parameter lift_resolutions : forall I S, ResolutionsHyp I S ->
      Source.IsResolution (normalForm I) S <-> Source.IsResolution I S.
  Parameter lift_idempotent : forall I,
      normalForm (normalForm I) = normalForm I.
End IsLift.

(* A carrying lift goes into W, the calculus over names wide enough to name
   every core package, so that what it does not recognise it can carry.  It
   is given only what the reduction erases, never the root. *)
Module Type CarryingCodec (Target : Calculus) (Source : Reduction Target).
  Declare Module W : Calculus.
  Parameter CarryInput : Type.
  Parameter carryInput : Source.Inst -> CarryInput.
  Parameter embedW : Source.Inst -> W.Inst.
  Parameter encodeW : W.Inst -> W.Resolution -> Target.Resolution.
  Parameter decodeW : W.Inst -> Target.Resolution -> W.Resolution.
End CarryingCodec.

Module Carrying (Target : Calculus) (Source : Reduction Target)
    (L : IsLift Target Source) (K : CarryingCodec Target Source).
  Definition Sound (J : K.W.Inst) (I' : Target.Inst) : Prop :=
    forall S, K.W.IsResolution J S ->
      Target.IsResolution I' (K.encodeW J S).
  Definition Complete (J : K.W.Inst) (I' : Target.Inst) : Prop :=
    forall S', Target.IsResolution I' S' ->
      K.W.IsResolution J (K.decodeW J S').

  Definition Liftable (I' : Target.Inst) : Prop :=
    exists J, Sound J I' /\ Complete J I'.

  Module Type IsCarryingLift.
    Parameter lift : K.CarryInput -> Target.Inst -> K.W.Inst.
    Parameter lift_round_trip : forall I, L.RoundTripHyp I ->
        lift (K.carryInput I) (Source.reduce I) = K.embedW (L.normalForm I).
    Parameter lift_correct : forall c I', Liftable I' ->
        Sound (lift c I') I' /\ Complete (lift c I') I'.
  End IsCarryingLift.
End Carrying.

(* The thesis's remark after Def. Lift: on reduce I, the reduction's own
   decode and encode carry resolutions to and from the lift. *)
Module CarryResolutions (Target : Calculus) (Source : Reduction Target)
    (L : IsLift Target Source).

  Theorem decode_carries : forall I S,
      Source.SoundnessHyp I -> L.RoundTripHyp I ->
      L.ResolutionsHyp I (Source.decode I S) ->
      Target.IsResolution (Source.reduce I) S ->
      Source.IsResolution (L.lift (L.liftInput I) (Source.reduce I))
        (Source.decode I S).
  Proof.
    intros I S Hs Hrt Hres H.
    rewrite (L.lift_round_trip I Hrt).
    apply (proj2 (L.lift_resolutions I _ Hres)).
    exact (Source.soundness I S Hs H).
  Qed.

  Theorem encode_carries : forall I S,
      Source.CompletenessHyp I -> L.RoundTripHyp I -> L.ResolutionsHyp I S ->
      Source.IsResolution (L.lift (L.liftInput I) (Source.reduce I)) S ->
      Target.IsResolution (Source.reduce I) (Source.encode I S).
  Proof.
    intros I S Hc Hrt Hres H.
    rewrite (L.lift_round_trip I Hrt) in H.
    exact (Source.completeness I S Hc (proj1 (L.lift_resolutions I S Hres) H)).
  Qed.
End CarryResolutions.
