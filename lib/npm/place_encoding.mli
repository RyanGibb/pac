module type S = sig
  module Ot = Pac_common.Ot

  (** a version with its parse, made once per distinct string, ordered as the
      npm reading orders versions *)
  module IVer : sig
    type t = { s : string; p : Version.Semver.t }

    val make : string -> t
    val compare : t -> t -> int
  end

  module IVerOT : sig
    type t = IVer.t

    val compare : t -> t -> Pac.comparison
    val eq_dec : t -> t -> bool
  end

  (** SemverMatch over the parsed versions *)
  module IPM : sig
    val isPre : IVer.t -> bool
    val sameCore : IVer.t -> IVer.t -> bool
  end

  module NpmPlacement :
      module type of Pac.NpmPlacement (Pac_common.Ot.Str) (IVerOT) (IPM)

  module Placement = NpmPlacement.Placement
  module Reduction = Placement.Reduction
  module Reduced = Reduction.Reduced
  module ReductionLocality = NpmPlacement.Reduction.Locality

  val xrange : Npm_version.range -> NpmPlacement.coq_Range

  val lock_path : string list -> string
  (** a location, stored deepest key first, as a lock's packages key *)

  val occ_compare : NpmPlacement.Occupant.t -> NpmPlacement.Occupant.t -> int

  (** the extracted ReducedN and ReducedV orders restated in OCaml;
      PAC_NPM_CHECKCMP compares every comparison against the extracted one *)
  module PName : sig
    type t = Reduction.ReducedN.t

    val compare : t -> t -> int
    val pp : Format.formatter -> t -> unit
  end

  module PVersion : sig
    type t = Reduction.ReducedV.t

    val compare : t -> t -> int
    val equal : t -> t -> bool
    val pp : Format.formatter -> t -> unit
  end

  module Resolver : module type of Pubgrub.Make (PName) (PVersion)
end

module Make () : S
(** generative, and applied by the placement reading alone, so that no other
    command pays for applying the extracted functor *)
