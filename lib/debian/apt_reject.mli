(** what the replay reads of a solve *)
module type SEARCH = sig
  module Tables : Tables.S

  module PVersion : sig
    type t = {
      pos : int;
      v : Tables.MultiarchDebian.Debian.Reduction.ReducedV.t;
      tgt : (string * Tables.MultiarchDebian.coq_ReducedQualifier) option;
      name : Tables.MultiarchDebian.Debian.Reduction.ReducedN.t;
    }

    val compare : t -> t -> int
  end

  module Resolver : sig
    module Ranges : sig
      type t

      val contains : PVersion.t -> t -> bool
    end

    type selection = Unselected | Entailed of Ranges.t | Decided of PVersion.t
  end

  val tables : Tables.tables

  val tag :
    Tables.MultiarchDebian.Debian.Reduction.ReducedN.t ->
    Tables.MultiarchDebian.Debian.Reduction.ReducedV.t ->
    PVersion.t

  val cands_of :
    Tables.MultiarchDebian.Debian.Reduction.ReducedN.t -> PVersion.t list

  val dependees_of :
    Tables.MultiarchDebian.Debian.Reduction.ReducedN.t ->
    Tables.MultiarchDebian.Debian.Reduction.ReducedV.t ->
    (Tables.MultiarchDebian.Debian.Reduction.ReducedN.t * PVersion.t list) list

  val has_ref : Tables.MultiarchDebian.Debian.Reduction.ReducedN.t -> bool

  val free_of :
    assigned:
      (Tables.MultiarchDebian.Debian.Reduction.ReducedN.t -> Resolver.selection) ->
    Tables.MultiarchDebian.Debian.Reduction.ReducedN.t ->
    PVersion.t list ->
    PVersion.t list

  val greatest : PVersion.t list -> PVersion.t
end

module Make (S : SEARCH) : sig
  open S
  open Tables

  type name = MultiarchDebian.Debian.Reduction.ReducedN.t
  type assigned = name -> Resolver.selection

  type state
  (** apt's Reject propagation (Solver::Propagate, solver.cc), which PubGrub
      learns only on deciding the package. A package is rejected once a hard
      clause of its loses its last solution or a package it conflicts with is
      installed. The rejection cascades one queue entry at a time, as apt
      assigns a rejection at once and propagates it when the queue reaches it.
      An installed package's own Conflicts reject the other's version var first,
      then its package var; a conflict declared against something installed
      rejects the declarer's package var first, then its version var. A solution
      is the var apt made it: the package var for an unversioned atom on a name
      nothing provides (Defer-Version-Selection), else a version var. *)

  type rejection =
    [ `Ver of MultiarchDebian.Package.t | `Pkg of string * string ]
  (** one queue entry of the cascade: a var assigned false, whose propagation
      waits for its turn *)

  val create_state : unit -> state
  val forget_rejections : state -> unit

  val narrowings :
    state ->
    name ->
    (MultiarchDebian.Package.t * MultiarchDebian.Debian.Atom.t) list
  (** [narrowings st name] is the atoms clauses on [name] were narrowed to by
      folding, each with the depender whose clause it was, latest first. *)

  val stanza : MultiarchDebian.Package.t -> nstanza option

  val provides_matching :
    nstanza ->
    string ->
    MultiarchDebian.Debian.VersionFormula.coq_Formula ->
    (string * MultiarchDebian.Debian.coq_DTop) list
  (** [provides_matching stz n f] is the declared Provides of [n] in [stz] that
      meet [f]. *)

  val sibling_provides :
    MultiarchDebian.Package.t ->
    nstanza ->
    MultiarchDebian.Debian.Atom.t ->
    bool
  (** [sibling_provides p stz a] is whether [p], a Multi-Arch: foreign package
      of [a]'s name, meets [a] from another architecture. *)

  val alt_name : MultiarchDebian.Debian.Atom.t -> name
  val orig_versions : name -> (PVersion.t * string) list
  val deferred : state -> MultiarchDebian.Debian.Atom.t -> bool

  val live_at :
    state ->
    pkgvar:bool ->
    string * MultiarchDebian.coq_ReducedQualifier ->
    string ->
    bool

  val solutions :
    state -> assigned option -> MultiarchDebian.Debian.Atom.t -> int

  val installed_at : assigned:assigned -> MultiarchDebian.Package.t -> bool
  val assign : state -> assigned:assigned -> rejection list -> rejection list

  val conflicts :
    state -> assigned:assigned -> MultiarchDebian.Package.t -> rejection list

  val group_conflicts :
    state -> assigned:assigned -> MultiarchDebian.Package.t -> rejection list

  val conflicted_by :
    state -> assigned:assigned -> MultiarchDebian.Package.t -> rejection list

  val propagate :
    state -> assigned:assigned -> rejection -> rejection list * name list

  val register :
    state ->
    MultiarchDebian.Package.t ->
    (name, MultiarchDebian.Debian.Atom.t) Work_heap.clause list
    * (name, MultiarchDebian.Debian.Atom.t) Work_heap.clause list

  val head :
    state ->
    assigned:assigned ->
    MultiarchDebian.Debian.Atom.t list ->
    (name, PVersion.t) Work_heap.unit_head option

  val negation :
    state -> assigned:assigned -> name -> PVersion.t -> rejection list
end
