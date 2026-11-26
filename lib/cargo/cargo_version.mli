type t = Version.Semver.t = {
  major : int;
  minor : int;
  patch : int;
  pre : string list;
}

val parse : string -> t
val compare : string -> string -> int

val compare_parsed : string -> string -> int
(** [compare] without its string fast path, for test_cargo_version to check the
    two agree *)

val is_prerelease : string -> bool
val same_core : string -> string -> bool

type op = Ge | Gt | Le | Lt | Eq

type req = (op * string) list
(** a conjunction; [] admits every version *)

val comparator : string -> req
val parse_req : string -> req
val holds : string -> req -> bool

val string_of_req : req -> string
(** for test_cargo_version's failure messages *)

val req_ok : string -> bool
(** VersionReq::from_str of the semver crate cargo 1.99 links. The index is
    cargo-validated, so this runs on the root alone; without it parse_req reads
    a malformed requirement as "*". Stricter than parse_req: no "==", a wildcard
    only in trailing components or as the whole requirement, no leading zeros,
    and a comma between comparators. *)

val version_ok : string -> bool
(** Version::from_str of the semver crate *)

val partial_ok : rust:bool -> string -> bool
(** [partial_ok ~rust s]: PartialVersion::from_str (cargo-util-schemas), a whole
    semver version or one to three numbers read as a caret requirement without
    its '^'. With [rust], a rust-version, which has neither prerelease nor build
    (RustVersion::try_from); the toolchain rustc reports may carry either. *)
