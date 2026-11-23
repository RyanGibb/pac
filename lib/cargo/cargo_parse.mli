type kind = Normal | Build | Dev

type dep = {
  d_alias : string;  (** the manifest key, which dep:/a/feat entries name *)
  d_name : string;  (** the published crate, differing under a rename *)
  d_req : Cargo_version.req;
  d_feats : string list;
  d_optional : bool;
  d_default : bool;
  d_kind : kind;
  d_cfg : string;  (** the platform cfg predicate, "" when unconditional *)
}

type fentry =
  | FFeat of string
  | FDep of string
  | FDepFeat of string * string
  | FWeakFeat of string * string

type ver = {
  v_name : string;
  v_vers : string;
  v_deps : dep list;
  v_feats : (string * fentry list) list;
  v_links : string option;
  v_default_declared : bool;
      (** whether "default" is the manifest's own feature, not the placeholder
          with_implicit_features adds, which the reported feature set must not
          carry *)
  v_msrv : string option;
      (** as written: the index spells a partial version ("1.71"), which the
          caret comparison reads directly. None is the field absent. *)
}

val crate_path : index:string -> string -> string
val entry_of : string -> fentry

val feature_map_ok : dep list -> (string * fentry list) list -> bool
(** build_feature_map's checks (summary.rs), under which a failing index entry
    is IndexSummary::Invalid and never a candidate. Past ASCII, every character
    is taken for the XID one validate_feature_name wants. *)

val default_feature : string
(** always a key, empty where the manifest defines none: every dependency not
    opting out requests it, and cargo treats the request as a no-op *)

val with_implicit_features :
  dep list -> (string * fentry list) list -> (string * fentry list) list
(** the implicit features, and a strong a/feat over an optional a also enabling
    the feature a where the table has one, as cargo's resolver does
    (dep_cache.rs, require_dep_feature) *)

val parse_crate : reject:(unit -> unit) -> string -> ver list
(** [parse_crate ~reject bytes] parses a crate's index file from its bytes, so
    the cache can key an entry by exactly what was parsed. *)
