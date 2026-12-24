module Make
    (N : Pac.UsualOrderedType)
    (V : Pac.UsualOrderedType)
    (PF :
      module type of Pac.PackageFormula (N) (V))
        (P : sig
          type t

          val v : t -> PF.Reduction.ReducedV.t

          val bot : t
          (** the absent version, tagged: [tag] must give it at every name *)

          val compare : t -> t -> int
          val pp : Format.formatter -> t -> unit
        end)
        (_ : sig
          val pp_name : Format.formatter -> PF.Reduction.ReducedN.t -> unit
        end) : sig
  module Name : sig
    type t = PF.Reduction.ReducedN.t

    val compare : t -> t -> int
    val pp : Format.formatter -> t -> unit
  end

  module Resolver : module type of Pubgrub.Make (Name) (P)

  type t

  val create :
    root:N.t * V.t ->
    tag:(PF.Reduction.ReducedN.t -> PF.Reduction.ReducedV.t -> P.t) ->
    oracle:(N.t -> PF.VSet.t) ->
    ?volatile:(N.t -> bool) ->
    unit ->
    t
  (** [oracle] is the versions lookup at an original name, before tagging; the
      encoder reads it at the names a formula negates, so it must be complete
      when asked. Its answer is memoised except at a [volatile] name, whose
      versions may grow as the run loads more of the archive. *)

  val lookups : t -> int

  val process : t -> PF.Package.t -> (unit -> PF.coq_Formula list) -> unit
  (** In [process st q dependees], [dependees ()] is [q]'s formulas, read off
      the sub-instance the driver builds for it: a thunk, so that a package
      processed twice builds it once. *)

  val dependees :
    t -> PF.Reduction.Reduced.Package.t -> PF.Reduction.Reduced.Dependee.t list

  val dependencies :
    t ->
    touch:(PF.Reduction.Reduced.Package.t -> unit) ->
    PF.Reduction.ReducedN.t ->
    P.t ->
    (PF.Reduction.ReducedN.t * Resolver.Ranges.t) list

  val defer_bot :
    ?last:(PF.Reduction.ReducedN.t -> bool) ->
    assigned:(PF.Reduction.ReducedN.t -> Resolver.selection) ->
    (PF.Reduction.ReducedN.t * int) list ->
    PF.Reduction.ReducedN.t

  val core : t -> touch:(PF.Reduction.Reduced.Package.t -> unit) -> unit

  val solve :
    t ->
    check:bool ->
    touch:(PF.Reduction.Reduced.Package.t -> unit) ->
    (Name.t, Resolver.selection, P.t) Pac_common.Order.hooks ->
    (PF.PackageSet.t * int, Pac_common.Report.explanation) result
  (** The core solution goes back through the proved decoder, the one the
      soundness theorem is stated about, rather than an unproved reading of
      the ecosystem's packages off it. [check] first runs the calculus's check
      on the core solution, which raises [Pac_common.Check.Failed] if it
      fails. *)
end
