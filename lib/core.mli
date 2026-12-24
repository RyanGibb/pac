type ('name, 'version) t = {
  packages : ('name * 'version) list;
  edges : (('name * 'version) * ('name * 'version list)) list;
}
(** A core instance (R, Δ). Names and versions are compared as OCaml values,
    which is sound because the calculus's sets are sorted lists, so that values
    the calculus calls equal are identical; two walks of one instance are then
    equal values whatever lookups each was answered by. *)

val walk :
  versions:('name -> 'version list) ->
  dependees:('name * 'version -> ('name * 'version list) list) ->
  'name list ->
  ('name, 'version) t
(** [walk ~versions ~dependees roots] is the core instance reachable from
    [roots]. It walks to a fixpoint, since a lazily loaded name can gain
    versions after it was first expanded. It expands every version, not only
    those a solve would try, so it is meant for small instances. A driver hands
    it back unrun, to run after the answer's counts and times are read, which
    what it loads would change. *)

val print :
  pp_name:(Format.formatter -> 'name -> unit) ->
  pp_version:(Format.formatter -> 'version -> unit) ->
  ('name, 'version) t ->
  unit
(** Sorted by printed form, as the drivers' own orders are preferences rather
    than a reading order, so the printers must tell apart what they print. *)
