val collate : string -> string -> int
(** Intl.Collator("en"), the order arborist's queue and a package's edges follow
*)

module Make
    (Encoding : Encoding.S)
    (L : module type of Lookup.Make (Encoding)) : sig
  open Encoding

  val hooks :
    (L.t, PName.t, Resolver.selection, PVersion.t) Pac_common.Order.driver
  (** [`Tool] replays build-ideal-tree.js over the solver's decisions: next
      names the directory npm resolves next, and choose picks what npm would put
      there. [`Pubgrub] leaves both to PubGrub. *)
end
