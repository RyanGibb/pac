val load :
  cache:string option ->
  reject:(unit -> unit) ->
  index:string ->
  string ->
  Cargo_parse.ver list * bool
(** [load ~cache ~reject ~index name] is [name]'s versions as the parser reads
    its index file, [reject] called once per line dropped, and whether they came
    from [cache] rather than the parser. A name the index has no file for has no
    versions. *)
