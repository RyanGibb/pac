type op = Ge | Gt | Le | Lt | Eq | Ne

type operand = OVar of string | OLit of string | OTpl of tpl
and tpl = { strict : bool; pieces : piece list }
and piece = PStr of string | PVar of operand list * (string * string) option

type filt =
  | FT
  | FF
  | FOp of operand
  | FCmp of op * operand * operand
  | FDef of filt
  | FAnd of filt * filt
  | FOr of filt * filt
  | FNot of filt

type vc = VTop | VCmp of op * string | VAnd of vc * vc | VOr of vc * vc

(** a dependency's or a conflict's brace, its negations pushed to the leaves as
    opam's parser pushes them *)
type bound = BVer of string | BVal of operand

type brace =
  | BF of filt
  | BC of op * bound
  | BAnd of brace * brace
  | BOr of brace * brace

type off = OAtom of string * brace | OAnd of off * off | OOr of off * off

type pkg_meta = {
  depends : off option;
  conflicts : (string * brace) list;
  classes : string list;
  available : filt;
  depexts : (string * filt) list;
  pindeps : ((string * string) * string) list;
  avoid_version : bool;
      (** opam 2.1's avoid-version, and [deprecated] opam 2.2's: "select this
          version only if nothing else works". Not a constraint, as a flagged
          version stays installable, so they are spent on solver preference and
          never on the declarations. *)
  deprecated : bool;
}

val empty_meta : pkg_meta

val version_ok : string -> bool
(** what opam's OpamPackage.Version.of_string accepts *)

val off_names : string list -> off -> string list
val string_of_op : op -> string
val query_of_args : string list -> ((string * vc) list, string) result

val parse_file :
  reject:(unit -> unit) -> name:string -> version:string -> string -> pkg_meta
