val compare : string -> string -> int

val canonical : string -> string
(** the one string of v's class under compare: compare a b = 0 exactly when
    canonical a = canonical b, and compare v (canonical v) = 0 *)

val compare_no_epoch : string -> string -> int
(** opam's OpamVersionCompare: opam versions have no epoch, so a ':' is an
    ordinary character *)
