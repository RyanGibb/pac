(** The split apt makes between what it unit-propagates (Enqueue) and what it
    queues as a work item, seen through the synthetic names of the encoding. *)
type kind =
  | Package  (** a real package name: apt enqueues the package var *)
  | Hard  (** a clause package whose Clause has eager = true *)
  | Soft  (** an optional (Recommends) clause package *)
  | Alternative  (** a lone alternative standing in for its own clause *)

type ('name, 'atom) clause = {
  optional : bool;
  name : 'name option;
  atoms : 'atom list;
}
(** One clause of a decided package as apt registers it. [name] stands for it:
    its clause package, or the one dependee of a bare Depends, which apt
    enqueues rather than queues as work. None for a clause folded into an
    earlier one. *)

type ('name, 'version) unit_head = {
  solution : 'name;
  version_var : ('name * 'version) option;
}
(** the one live alternative of a clause found unit, apt's Enqueue of that
    solution, with the package and candidate version it stands for where the
    solution is a version var *)

module type DRIVER = sig
  type state
  (** the rejections assigned so far, and what the driver caches over the
      instance *)

  type name
  type version
  type atom

  type assigned
  (** what the partial solution says about a name, as the solver hands it to the
      [next] hook *)

  val kind : name -> kind

  val clause_atoms : name -> atom list option
  (** the alternatives of the clause [name] stands for *)

  val solutions : state -> assigned:assigned -> atom -> int
  (** [solutions st ~assigned a] is apt's solution count for the alternative
      [a]: the dependee packages it can still be discharged by, live under the
      partial solution. [static_solutions] counts over the candidates-only
      instance (apt's static count also takes in the versions Strict-Pinning
      rejected). *)

  val static_solutions : state -> atom -> int

  val obsolete : atom -> bool
  (** some package the alternative can be discharged by is obsolete to apt
      (Obsolete, depsolver.cc:438-473): a binary of its source comes from a
      newer source version *)

  val decided : assigned -> name -> version option

  val satisfied : assigned -> name -> bool
  (** apt's ELIDED: some solution of the clause [name] stands for is already in
      the partial solution, so deciding it installs nothing *)

  type rejection
  (** one entry of apt's propagation queue that is a rejection: a literal
      assigned false the moment it was derived, and propagated to what watches
      it only when the queue reaches it *)

  val conflicts :
    state -> assigned:assigned -> name -> version -> rejection list
  (** [conflicts st ~assigned name version]: a package decision now stands. The
      rejections its own Conflicts assign as its clauses are examined, each to
      be queued for propagation at that point, those not already assigned and
      not of a package the partial solution installs. *)

  val group_conflicts :
    state -> assigned:assigned -> name -> version -> rejection list
  (** likewise for the negatives the cache adds to a package after its
      Recommends: those on its own name at the other architectures *)

  val conflicted_by :
    state -> assigned:assigned -> name -> version -> rejection list
  (** the rejections assigned as the decided version's var propagates: the
      declarers of a conflict it matches, each to be queued at that point *)

  val propagate :
    state -> assigned:assigned -> rejection -> rejection list * name list
  (** runs one entry: the rejections it derives in turn, and the clauses of
      installed packages it leaves unit, whose one solution apt enqueues there
      and then *)

  val reset : state -> unit
  (** forgets every rejection, ahead of the standing decisions being replayed *)

  val assign : state -> assigned:assigned -> rejection list -> rejection list
  (** assigns rejections derived outside the driver's own propagation, as
      [conflicts] assigns its own *)

  val version_equal : version -> version -> bool

  val registered :
    state ->
    name ->
    version ->
    (name, atom) clause list * (name, atom) clause list
  (** the propagation wave a standing decision sets off: the decided package's
      clauses in control-file order, first those apt registers on the package
      var, walked as the package pops, then those it registers on the version
      var, walked one queue entry later as the version pops *)

  val continuation : name -> version -> name list
  (** what apt's Assume of the alternative a clause was decided to enqueues: its
      selector, or its package where the alternative is deferred *)

  val forced_to : state -> name -> version -> name option
  (** the package a decided selector forces, where apt would have enqueued that
      package at the selector's own queue slot rather than reaching it through a
      version's SelectVersion clause at the back *)

  val version_of : state -> name -> version -> (name * version) option
  (** the package and version a decided selector settles on, where that decision
      is apt's version var popping: the clauses registered on the version are
      walked then, and its package var joins the queue *)

  val installs : name -> version -> (name * version) option
  (** the package, and its version, a clause decided to one of its alternatives
      installs, where that alternative names a package and not a selector *)

  val head :
    state -> assigned:assigned -> atom list -> (name, version) unit_head option
  (** the unit head of a clause found unit: its version var is there only for an
      atom neither deferred nor matched by a provider, whose package var apt
      reaches only as the version pops *)

  val same_name : name -> name -> bool

  val negation : state -> assigned:assigned -> name -> version -> rejection list
  (** the literal apt's Pop asserts against a decision it undoes: the solution
      the decision installed, rejected *)
end

module Make (D : DRIVER) : sig
  type t

  val create : D.state -> t

  val request : t -> D.name list -> unit
  (** the install request's packages, which apt enqueues ahead of anything else,
      in its order *)

  val state : t -> D.state
  val kept : t -> D.name -> D.version option
  val next : t -> assigned:D.assigned -> (D.name * int) list -> D.name
  val report : t -> unit
end
