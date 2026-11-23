type t

type stats = {
  names : int;
  versions : int;
  dropped : int;
  cached : int;  (** names read back from the cache *)
  parse : float;
      (** wall time in the parser or the cache read, which the solve interleaves
          with *)
}

val stats : t -> stats

val empty : ?cache:string -> string -> t
(** [empty ?cache index]: [cache] is where the parser's output for each index
    file is kept across runs. *)

val load_name : t -> string -> Cargo_parse.ver list

val listed : t -> string -> bool
(** [listed t name] is whether the index has a file for [name], yanked versions
    and all. *)

val versions_of : t -> string -> string list
val meta : t -> string -> string -> Cargo_parse.ver option

val install_root : t -> Cargo_parse.ver -> unit
(** [install_root t v] puts the root in place of any registry version at its own
    (name, version), the one node the model has there. *)

val link_preimage : t -> string -> (string * string) list
