val entry : string -> format:string -> string -> string
(** [entry dir ~format key] is the entry in cache [dir] for [key], a hex digest,
    as written by the code whose digest is [format] (gen_format.exe's). *)

val mkdir_p : string -> unit

val open_entry : string -> in_channel option
(** the entry, open at its start, if it is there and whole Marshal values *)

val value : in_channel -> 'a option
(** the next value of an open entry, which the caller types *)

val read : string -> 'a option
(** the first value of the entry, if it is there and whole *)

val store : string -> (out_channel -> unit) -> unit
(** [store f write] writes the entry [f] with [write], whole or not at all. *)
