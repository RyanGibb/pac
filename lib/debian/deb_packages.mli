type cmp = Ge | Gt | Le | Lt | Eq
type arch_qual = Unqual | AnyArch | NativeArch | ExplicitArch of string
type atom = { name : string; aqual : arch_qual; constr : (cmp * string) option }
type provide = { pname : string; pversion : string option }

(* Depends and Recommends are held as the unparsed field text -- Pre-Depends
   then Depends, in that order -- since a lookup reduces a few dozen of an
   archive's stanzas, and every stanza's parsed clauses kept live cost more
   than reading the file; whoever needs a stanza's clauses calls
   parse_depends_fields on them.  Provides are parsed here because their
   reverse table is a preimage that no single stanza's clauses can reach. *)
type stanza = {
  package : string;
  version : string;
  architecture : string;
  multi_arch : string option;
  depends_raw : string list;
  (* same syntax as depends (Policy 7.2), and kept apart from it because a
     recommends clause need not be satisfiable for the solve to succeed *)
  recommends_raw : string list;
  provides : provide list;
  (* and Breaks: to apt's solver both only exclude, and they differ in the
     unpack order dpkg keeps, which is no part of a resolution *)
  conflicts : atom list;
  essential : bool;
  (* apt folds Protected into the same flag as Important (deblistparser.cc
     UsePackage), so the two fields are read as one here *)
  important : bool;
  priority : int;
  (* apt's SourcePkgName and SourceVerStr: a Source field naming no version
     leaves the binary's own, and a stanza with none its own name too *)
  source : string * string;
}

val priority_lowest : int
val parse_depends : string -> atom list list
val parse_depends_fields : string list -> atom list list

(* an index's stanzas, read from these files or their bytes: of two of one
   package and Architecture at one version written two ways, the later is
   refused *)
val parse_files : reject:(unit -> unit) -> string list -> stanza list
val parse_strings : reject:(unit -> unit) -> string list -> stanza list
