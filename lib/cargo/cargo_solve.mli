type result = {
  crates : (string * string * string list) list;
      (** (name, version, features turned on) *)
  parents : (string * string * string * string * string) list;
      (** (owner, owner version, alias, dependee name, dependee version), one
          per dependency record resolved. A crate can depend on one name through
          two records, under one alias or two, and get two versions. *)
  nodes : int;
  lookups : int;
}

type run = {
  answer : (result, Pac_common.Report.explanation) Stdlib.result;
  core : unit -> unit;
  n_names : int;
  n_vers : int;
  dropped : int;
  cached : int;
  t_parse : float;
}

module Make () : sig
  val solve :
    ?debug:bool ->
    ?check:bool ->
    ?order:Pac_common.Order.t ->
    ?cache:string ->
    index:string ->
    features:Cargo_query.features ->
    rustv:string option ->
    Cargo_query.root ->
    run
end

val reaches_registry_root : Cargo_query.root -> result -> bool
(** cargo tells packages apart by source as well, so without the self-patch the
    registry's crate at the root's name and version is a second package, which
    one node per (name, version) cannot be *)
