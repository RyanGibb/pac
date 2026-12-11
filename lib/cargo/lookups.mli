module Make (Encoding : Encoding.S) : sig
  open Encoding

  type state

  val create :
    Archive.t ->
    Cargo_query.root ->
    features:Cargo_query.features ->
    rustv:string option ->
    state

  val granularity : state -> string -> string
  val meta : state -> string -> string -> Cargo_parse.ver option
  val versions_of : state -> string -> string list
  val root : state -> string * string
  val root_features : state -> Cargo_query.features

  val slots_and_fdefs :
    state -> string * string -> Cargo.SlotRel.t * Cargo.FeatureDefinitionRel.t

  val slot_dep : state -> Cargo.DependencyRecord.t -> Cargo_parse.dep option
  (** [slot_dep st d] is the manifest record [d] came from, for choose's walk
      over its candidates: [d] carries the dependency but not the parsed
      requirement the comparator reads. *)

  val dependency_lookups : state -> int
  (** how many (name, version) pairs PubGrub has asked the dependencies of *)

  val msrv_fits : state -> string * string -> bool
  (** [msrv_fits st (n, v)] is whether [(n, v)] fits the toolchain resolver v3
      ranks against; every version does when there is none. *)

  val empty_inst : state -> Cargo.coq_Inst
  val dependees : state -> Reduced.Package.t -> Reduced.Dependee.t list

  val site_data :
    state -> string * string -> Cargo.Site.t -> Cargo.DependencyRecord.t option
  (** [site_data st p k] is the dependency [p]'s fibre holds at site [k]. The
      order replay reads raw manifest records, which slots_of has not merged, so
      the name is taken from the fibre. None for a second site with the same ask
      as one before it, which the slot rule merged into that one's slot. *)

  val tag :
    state ->
    Cargo.Reduction.ReducedN.t ->
    Cargo.Reduction.ReducedV.t ->
    PVersion.t

  val pg_versions : state -> Cargo.Reduction.ReducedN.t -> PVersion.t list

  val pg_dependencies :
    state ->
    Cargo.Reduction.ReducedN.t ->
    PVersion.t ->
    (Cargo.Reduction.ReducedN.t * Resolver.Ranges.t) list
end
