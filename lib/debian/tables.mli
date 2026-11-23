module DebianVersionOT : sig
  type t = string

  val compare : t -> t -> Pac.comparison
  val eq_dec : t -> t -> bool
end

module type ARCH = sig
  val arches : string list
  val native : string
end

type stats = { names : int; versions : int }

module type S = sig
  module APx : sig
    module Architecture : sig
      type t = string

      val compare : t -> t -> Pac.comparison
      val eq_dec : t -> t -> bool
      val enum : string list
    end

    val native : string
  end

  module MultiarchDebian :
      module type of
        Pac.MultiarchDebian (Pac_common.Ot.Str) (DebianVersionOT) (APx)

  type nstanza = {
    npkg : MultiarchDebian.Package.t;
    ncls : MultiarchDebian.coq_Class;
    raw_deps : string list;
    raw_recs : string list;
    mutable nclauses :
      (MultiarchDebian.Atom.t list list * MultiarchDebian.Atom.t list list)
      option;
    nprovs : (string * MultiarchDebian.Debian.coq_DTop) list;
    nconfs : MultiarchDebian.Atom.t list;
    ness : bool;
    nimp : bool;
    nprio : int;
    nsrc : string * string;
    (* npkg files an arch:all stanza at the native architecture.  apt keeps
       it apart from its native twin (Version::All). *)
    nall : bool;
    (* the stanza's own string, where npkg's version is the canonical form *)
    nver : string;
  }

  type tables

  (* all a cache need keep: the rest is rebuilt from it on demand *)
  type eager

  val eager : tables -> eager
  val of_eager : eager -> tables
  val stats : tables -> stats
  val stanza : tables -> MultiarchDebian.Package.t -> nstanza option

  (* the versions of the package [(name, arch)] *)
  val versions_of : tables -> string * string -> string list

  (* every [(arch, version)] of every member of the group [name] *)
  val group_members : tables -> string -> (string * string) list

  val providers :
    tables ->
    string ->
    (MultiarchDebian.Package.t * MultiarchDebian.Debian.coq_DTop) list

  (* keyed by the bare name as the field writes it *)
  val dependers : tables -> string -> MultiarchDebian.Package.t list
  val conflicters : tables -> string -> MultiarchDebian.Package.t list

  (* max_int for an atom the clause does not list *)
  val atom_pos :
    MultiarchDebian.Debian.Clause.t -> MultiarchDebian.Debian.Atom.t -> int

  val build_tables : recommends:bool -> Deb_packages.stanza list -> tables
  val obsolete : tables -> nstanza -> bool
  val deps_of : nstanza -> MultiarchDebian.Atom.t list list
  val recs_of : nstanza -> MultiarchDebian.Atom.t list list

  val ordered_clauses :
    tables ->
    MultiarchDebian.Package.t ->
    (bool
    * MultiarchDebian.Debian.Reduction.Name.t
    * MultiarchDebian.Debian.Atom.t list)
    list

  val sat : MultiarchDebian.Debian.VersionFormula.coq_Formula -> string -> bool

  val pp_mname :
    Format.formatter -> string * MultiarchDebian.coq_ReducedQualifier -> unit

  val pp_atom : Format.formatter -> MultiarchDebian.Debian.Atom.t -> unit

  module PName : sig
    type t = MultiarchDebian.Debian.Reduction.Name.t

    val compare : t -> t -> int
    val pp : Format.formatter -> t -> unit
    val pp_core : Format.formatter -> t -> unit
  end
end

module Make (_ : ARCH) : S
