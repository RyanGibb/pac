type 'a t
(** libstdc++'s binary heap (bits/stl_heap.h), reproduced exactly: a comparator
    whose ties nothing else settles leaves the order to the way equal elements
    travel, which a textbook sift-down would change *)

val create : ('a -> 'a -> bool) -> 'a t
val length : 'a t -> int

val grow : 'a array -> int -> 'a -> 'a array
(** [grow arr len x] is [arr] with room for one more element past [len], fresh
    cells filled with [x]. *)

val push : 'a t -> 'a -> unit
val pop : 'a t -> 'a

val filter : 'a t -> ('a -> bool) -> unit
(** std::remove_if, which is stable, then std::make_heap *)
