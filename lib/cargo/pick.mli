module Make
    (Encoding : Encoding.S)
    (L : module type of Lookups.Make (Encoding)) : sig
  type t
  (** cargo's candidate policy over one solve's lookups, and its memos *)

  val create : L.state -> t

  module Driver (_ : sig
    val pk : t
  end) :
    Order.DRIVER
      with type name = Encoding.Cargo.Reduction.ReducedN.t
       and type version = Encoding.PVersion.t
       and type selection = Encoding.Resolver.selection
end
