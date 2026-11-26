exception Refused of string

val refuse : ('a, unit, string, 'b) format4 -> 'a

type root = {
  ver : Cargo_parse.ver;
  self_patch : bool;
      (** [patch.crates-io] maps the root's own name to it. The model's one node
          per (name, version) already says so; without it cargo keeps the root
          apart from the registry's crate of that name. *)
  msrv_pref : bool;
      (** the manifest selects resolver 3, the one whose MSRV preference reaches
          version selection *)
}

(** [All] is the lock's request: every key of the root's feature table, as
    resolve_with_registry asks with CliFeatures::new_all(true). [Named] is
    --features, plus default unless --no-default-features, as CliFeatures reads
    the flags. It resolves afresh rather than filtering the lock. *)
type features = All | Named of { feats : string list; default : bool }

val of_manifest : string -> root
(** as cargo 1.99's workspace/parser/mod.rs reads a manifest. The root becomes
    one more crate version, so a field with no place in the index form (a path
    or git source, another registry, a [patch] other than the root's own,
    workspace inheritance) would change the question cargo is asked without
    changing ours, and is refused. *)

val crate : root -> string * string

val features_of_flags : root -> string list -> no_default:bool -> features
(** [features_of_flags root flags ~no_default]: cargo splits each --features
    value on spaces and commas, and an empty value names nothing, so [-F ""]
    still asks for default. A name the root's table lacks is cargo's
    MissingFeature; the placeholder default the parser adds is not a key of
    cargo's. *)

val toolchain : root -> installed:string option -> string option
(** the toolchain resolve.rs ranks candidates against: the root's own
    rust-version, else the installed rustc; under resolvers 1 and 2, none *)
