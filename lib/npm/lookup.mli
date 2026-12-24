val spec_range : Archive.t -> string -> Npm_parse.spec -> Npm_version.range
(** [spec_range ar t spec] is the range [spec] names on package [t]: a
    dist-tag's version exactly, and "*" as npm-pick-manifest reads it, its
    latest prerelease included. *)

module Make (Encoding : Encoding.S) : sig
  open Encoding

  type t

  val create : Archive.t -> string * string -> t
  val archive : t -> Archive.t
  val root : t -> string * string

  val effective : t -> string -> Npm.coq_Range -> Npm.coq_Range
  (** [effective t a rg] is the range the calculus reads for an edge on
      directory [a]: the root's flat override on [a] when there is one, else
      [rg]. *)

  val peer_dependencies : t -> string * string -> Npm.coq_PeerDependency list

  val optional_verdicts : t -> int * int
  (** (what the optional-dependency test read, what it abandoned), both in
      distinct (dependee name, range) pairs *)

  val active_dependencies : t -> string * string -> Npm.coq_Dependency list
  (** [active_dependencies t p] is p's dependencies, dev ones for the root only,
      with the root's override on each one's directory applied. *)

  val desc_name :
    t -> string * string -> string * string -> Npm.ReducedN.name option
  (** [desc_name t p m] is the descriptor p's directory [m] reads, as the
      calculus's slotOf finds its dependency: the first active one of the
      directory. *)

  val versions : t -> Npm.ReducedN.name -> Npm.ReducedV.version list

  val grows : t -> Npm.ReducedN.name -> bool
  (** whether a name's versions may grow after it was first asked *)

  val holder :
    t -> (string * string) * string -> string -> Npm.ReducedN.name option
  (** [holder t (k, v) a] is where the copy [k] at [v] offers its name [a]: its
      sight where it peers on [a] itself, else its own directory; None where it
      offers itself or nothing. *)

  val desc_dirs : t -> Npm.ReducedN.name -> Npm.ReducedN.name list
  (** [desc_dirs t x] is the directories opened so far that read the descriptor
      [x]. *)

  val dependees : t -> Reduced.Package.t -> Reduced.Dependee.t list

  val links_into : t -> Npm.ReducedN.name -> Npm.ReducedN.name list
  (** [links_into t h] is the links opened so far whose holder shows the name in
      directory [h]. *)

  val dirs : t -> (string * string) * string -> Npm.ReducedN.name list
  (** [dirs t (k, v)] is the directories of the copy [k] at [v] the solver has
      opened so far. *)
end
