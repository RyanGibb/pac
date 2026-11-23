module StringSet : Set.S with type elt = string

type crate = string * string

val requirements :
  Cargo_parse.ver ->
  all:bool ->
  StringSet.t ->
  bool ->
  StringSet.t * (string, StringSet.t) Hashtbl.t
(** [requirements m ~all feats default] is build_requirements (dep_cache.rs):
    the features the request [feats], plus default when [default], turns on in
    [m], and what it asks of each dependency, by alias. A strong a/f over an
    optional a turning on the feature a is already an entry of the table
    (Cargo_parse.with_implicit_features). *)

val enabled :
  root:bool ->
  Cargo_parse.ver ->
  (string, StringSet.t) Hashtbl.t ->
  (Cargo_parse.dep * StringSet.t) list
(** [enabled ~root m deps] is resolve_features: the dependencies of [m] the
    request [deps] enables, each with the features it asks of its dependee. *)

type 'name step = Decide of 'name | Activated of crate | Skip

module type DRIVER = sig
  type name
  type version
  type selection
  type assigned = name -> selection

  val equal : name -> name -> bool
  val decided : assigned -> name -> version option
  val version_equal : version -> version -> bool
  val root : crate
  val root_features : Cargo_query.features
  val meta : crate -> Cargo_parse.ver option
  val candidates : Cargo_parse.dep -> int
  val root_step : assigned -> name option
  val dep_step : assigned -> crate -> Cargo_parse.dep -> name step
  val choose : assigned:assigned -> name -> version list -> version
end

module Make (D : DRIVER) : sig
  val hooks : (unit, D.name, D.selection, D.version) Pac_common.Order.driver
end
