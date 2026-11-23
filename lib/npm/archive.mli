exception Fetch_failed of string
(** Only a 404 says the registry has no such name; anything else leaves the
    name's versions unknown, and reading them as none would change the answer
    without saying so. *)

exception Reaches_root of string
(** a lookup of the npm reading read the registry's packages of the root's own
    name, which that reading cannot tell from the root *)

type t

type stats = {
  names : int;
  versions : int;
  fetched : int;
  dropped : int;
  parse : float;
      (** wall time fetching and parsing packuments, which the solve interleaves
          with *)
}

val stats : t -> stats
val cache_dir : t -> string
val offline : t -> bool
val reading : t -> Npm_parse.reading

val create :
  ?node:string ->
  ?npm:string ->
  ?reading:Npm_parse.reading ->
  cache:string ->
  offline:bool ->
  unit ->
  t

val reject : t -> unit -> unit
val shared : t -> bool

val ver_rank : t -> Npm_parse.ver -> bool * bool * bool
(** npm-pick-manifest's sort keys above semver order (index.js:167-181), greater
    for the version it prefers *)

val versions_of : t -> string -> string list
(** prerelease versions stay in: the calculus admits one only inside a
    comparator set that names a prerelease at the same release core *)

val dist_tag : t -> string -> string -> string option
(** [dist_tag t name tag] is the version the tag names, which arborist's #add
    reads through npm-pick-manifest (index.js, `wanted && type === 'tag'`): the
    tagged version exactly, whatever its engines or deprecation. *)

val latest : t -> string -> string option

val add_root : named:bool -> t -> Npm_parse.ver -> string * string
(** The query is published nowhere, so root_meta reads it apart from the
    registry's packages. [named] also enters it as the only version of its name,
    for a reading that keys the root's package by name and version like any
    other; a registry package of that name is then out of reach. *)

val root_meta : t -> Npm_parse.ver option
val meta : t -> string * string -> Npm_parse.ver option

val loaded_latest : t -> string -> string option
(** the latest tag of a name already loaded, loading nothing *)

val peers_naming : t -> string -> ((string * string) * Npm_parse.peer) list
(** [peers_naming t dir] is the peer dependencies naming directory [dir], latest
    added first, each with the package declaring it. *)

val engine_ok : t -> string * string -> bool
val deprecated : t -> string * string -> bool
