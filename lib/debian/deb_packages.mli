type cmp = Ge | Gt | Le | Lt | Eq
type arch_qual = Unqual | AnyArch | NativeArch | ExplicitArch of string
type atom = { name : string; aqual : arch_qual; constr : (cmp * string) option }
type provide = { pname : string; pversion : string option }

type stanza = {
  package : string;
  version : string;
  architecture : string;
  multi_arch : string option;
  depends_raw : string list;
  recommends_raw : string list;
  provides : provide list;
  conflicts : atom list;  (** and Breaks: to apt's solver both only exclude *)
  essential : bool;
  important : bool;
      (** or Protected: apt folds both into one flag (deblistparser.cc
          UsePackage) *)
  priority : int;
  source : string * string;
      (** apt's SourcePkgName and SourceVerStr: the binary's own name and
          version where the Source field gives none *)
}
(** Depends and Recommends are field text, Pre-Depends then Depends: a lookup
    reads a few dozen of an archive's stanzas, and every stanza's parsed clauses
    cost more than reading the file. Provides are parsed, since their reverse
    table is a preimage no stanza's clauses reach. *)

val priority_lowest : int
val parse_depends : string -> atom list list
val parse_depends_fields : string list -> atom list list
val parse_files : reject:(unit -> unit) -> string list -> stanza list
val parse_strings : reject:(unit -> unit) -> string list -> stanza list
