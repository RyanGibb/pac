type result = {
  layout : (string list * (string * string)) list;
      (** each occupied location, as its key path deepest key first, and the
          registry package there *)
  nodes : int;
  lookups : int;
}

module Make () : sig
  val solve :
    ?debug:bool ->
    ?check:bool ->
    ?order:Pac_common.Order.t ->
    ?omit_dev:bool ->
    ?omit_optional:bool ->
    depth:int ->
    Archive.t ->
    string * string ->
    (result, Pac_common.Report.explanation) Stdlib.result * (unit -> unit)

  val print_layout : result -> string list
  (** a lock's packages key, then the package there *)
end
