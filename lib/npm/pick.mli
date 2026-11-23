module Make
    (Encoding : Encoding.S)
    (L : module type of Lookup.Make (Encoding)) : sig
  open Encoding

  val pick : Archive.t -> string -> PVersion.t list -> PVersion.t

  val pick_in : L.t -> string -> Npm.coq_Range -> string option
  (** [pick_in st t rg] is npm's pick for [rg] over every published version of
      [t]. *)
end
