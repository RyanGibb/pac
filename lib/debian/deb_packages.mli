type cmp = Ge | Gt | Le | Lt | Eq
type arch_qual = Unqual | AnyArch | NativeArch | ExplicitArch of string
type atom = { name : string; aqual : arch_qual; constr : (cmp * string) option }
type provide = { pname : string; pversion : string option }

(* Depends and Recommends are kept as field text, Pre-Depends then Depends.
   A lookup reads a few dozen of an archive's stanzas, and every stanza's
   clauses kept live cost more than reading the file.  parse_depends_fields
   parses them.  Provides are parsed, since their reverse table is a
   preimage no single stanza's clauses reach. *)
type stanza = {
  package : string;
  version : string;
  architecture : string;
  multi_arch : string option;
  depends_raw : string list;
  (* Same syntax as Depends (Policy 7.2).  Kept apart because a Recommends
     clause need not be satisfiable. *)
  recommends_raw : string list;
  provides : provide list;
  (* And Breaks.  To apt's solver both only exclude.  They differ in dpkg's
     unpack order, which is no part of a resolution. *)
  conflicts : atom list;
  essential : bool;
  (* Or Protected: apt folds both into one flag (deblistparser.cc
     UsePackage). *)
  important : bool;
  priority : int;
  (* apt's SourcePkgName and SourceVerStr.  A Source field naming no version
     leaves the binary's own.  A stanza with no Source leaves its own name
     too. *)
  source : string * string;
}

val priority_lowest : int
val parse_depends : string -> atom list list
val parse_depends_fields : string list -> atom list list

(* Of two stanzas of one package and Architecture at one version written two
   ways, the later is refused. *)
val parse_files : reject:(unit -> unit) -> string list -> stanza list
val parse_strings : reject:(unit -> unit) -> string list -> stanza list
