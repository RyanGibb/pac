module Make (S : Apt_reject.SEARCH) : sig
  val hooks :
    ( S.Tables.MultiarchDebian.Debian.Reduction.Name.t list,
      S.Tables.MultiarchDebian.Debian.Reduction.Name.t,
      S.Resolver.selection,
      S.PVersion.t )
    Pac_common.Order.driver
  (** [hooks order request]: [request] is the requested packages in the order
      apt enqueues them *)
end
