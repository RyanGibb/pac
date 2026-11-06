val compare : string -> string -> int

(* the one string of v's class under compare: compare a b = 0 exactly when
   canonical a = canonical b, and compare v (canonical v) = 0 *)
val canonical : string -> string

(* opam's OpamVersionCompare: opam versions have no epoch, so a ':' is an
   ordinary character *)
val compare_no_epoch : string -> string -> int
