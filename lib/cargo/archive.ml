(* The index as read so far: a crate is parsed when a sub-instance first
   reads its name, as cargo's sparse protocol fetches it.  Every other
   sub-instance is complete by construction, as it loads each name it reads
   whole, but a links value's declarers are named by no one crate, so
   links_table holds those among the names loaded so far.  The resolver
   contract allows this: its versions only grow (versions_class_mono), the
   value's package has no dependees, and every range onto it is its
   declarer's singleton, loaded before its edges are asked. *)
type t = {
  index : string;
  cache : string option;
  crates : (string, Cargo_parse.ver list) Hashtbl.t;
  entry : (string * string, Cargo_parse.ver) Hashtbl.t;
  links_table : (string, (string * string) list) Hashtbl.t;
  mutable n_names : int;
  mutable n_vers : int;
  mutable n_dropped : int;
  mutable n_cached : int;
  (* wall time inside the parser or the cache, which the solve interleaves
     with *)
  mutable t_parse : float;
}

type stats = {
  names : int;
  versions : int;
  dropped : int;
  cached : int;
  parse : float;
}

let stats ar =
  {
    names = ar.n_names;
    versions = ar.n_vers;
    dropped = ar.n_dropped;
    cached = ar.n_cached;
    parse = ar.t_parse;
  }

let empty ?cache index =
  {
    index;
    cache;
    crates = Hashtbl.create 4096;
    entry = Hashtbl.create 65536;
    links_table = Hashtbl.create 256;
    n_names = 0;
    n_vers = 0;
    n_dropped = 0;
    n_cached = 0;
    t_parse = 0.;
  }

(* Pre-release versions stay in the index.  The calculus admits one only
   inside a comparator set that names a pre-release at the same release
   core, so no filtering is needed here; yanked versions are dropped by
   the parser instead, which is a repository fact rather than a policy. *)
let load_name ar (n : string) : Cargo_parse.ver list =
  match Hashtbl.find_opt ar.crates n with
  | Some vs -> vs
  | None ->
      let t = Unix.gettimeofday () in
      let vs, hit =
        Index_cache.load ~cache:ar.cache
          ~reject:(fun () -> ar.n_dropped <- ar.n_dropped + 1)
          ~index:ar.index n
      in
      if hit then ar.n_cached <- ar.n_cached + 1;
      ar.t_parse <- ar.t_parse +. (Unix.gettimeofday () -. t);
      Hashtbl.replace ar.crates n vs;
      ar.n_names <- ar.n_names + 1;
      ar.n_vers <- ar.n_vers + List.length vs;
      List.iter
        (fun (v : Cargo_parse.ver) ->
          Hashtbl.replace ar.entry (n, v.Cargo_parse.v_vers) v;
          Option.iter
            (fun l ->
              Pac_common.Tbl.push ar.links_table l (n, v.Cargo_parse.v_vers))
            v.Cargo_parse.v_links)
        vs;
      vs

let listed ar n = Sys.file_exists (Cargo_parse.crate_path ~index:ar.index n)

let versions_of ar n =
  List.map (fun (v : Cargo_parse.ver) -> v.Cargo_parse.v_vers) (load_name ar n)

let meta ar n v : Cargo_parse.ver option =
  ignore (load_name ar n);
  Hashtbl.find_opt ar.entry (n, v)

let install_root ar (v : Cargo_parse.ver) =
  let n = v.Cargo_parse.v_name and u = v.Cargo_parse.v_vers in
  let vs =
    List.filter
      (fun (w : Cargo_parse.ver) -> w.Cargo_parse.v_vers <> u)
      (load_name ar n)
  in
  Hashtbl.replace ar.crates n (vs @ [ v ]);
  Hashtbl.replace ar.entry (n, u) v;
  Hashtbl.filter_map_inplace
    (fun _ ps ->
      match List.filter (( <> ) (n, u)) ps with [] -> None | ps -> Some ps)
    ar.links_table;
  Option.iter
    (fun l -> Pac_common.Tbl.push ar.links_table l (n, u))
    v.Cargo_parse.v_links

let link_preimage ar (l : string) = Pac_common.Tbl.find_list ar.links_table l
