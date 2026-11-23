type result = {
  installs : ((string * string) * string) list;
  tree : (((string * string) * string) * ((string * string) * string)) list;
  nodes : int;
  lookups : int;
  optional_read : int;
      (** distinct (dependee name, range) pairs the optional-dependency test
          read; [optional_dropped] is how many of them no published version
          matches *)
  optional_dropped : int;
}

module Make () : sig
  val solve :
    ?debug:bool ->
    ?check:bool ->
    ?order:Pac_common.Order.t ->
    ?omit_dev:bool ->
    ?omit_optional:bool ->
    Archive.t ->
    string * string ->
    (result, Pac_common.Report.explanation) Stdlib.result * (unit -> unit)
end
