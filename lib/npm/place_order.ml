module Make
    (Place_encoding : Place_encoding.S)
    (L : module type of Place_lookup.Make (Place_encoding)) =
struct
  open Place_encoding

  type assigned = PName.t -> Resolver.selection

  let decided (assigned : assigned) n =
    match assigned n with Resolver.Decided v -> Some v | _ -> None

  (* the location itself and each one above it, deepest first *)
  let rec ups l = l :: (match l with [] -> [] | _ :: t -> ups t)

  (* the occupant the partial layout holds at location l, if decided *)
  let occupant ~assigned (l : string list) =
    match l with
    | [] -> None
    | a :: t -> (
        match decided assigned (Reduction.Name.Location (t, a)) with
        | Some (Reduction.Version.Occupant x) -> Some x
        | _ -> None)

  (* where the walk from l for a lands in the partial layout, reading an
     undecided location as absent: the first decided occupant going up *)
  let visible ~assigned l a =
    List.find_map
      (fun l' ->
        match decided assigned (Reduction.Name.Location (l', a)) with
        | Some (Reduction.Version.Occupant x) -> Some (l', x)
        | _ -> None)
      (ups l)

  let mem v cands = List.exists (PVersion.equal v) cands
  let is_dep (ed : L.edge) = not ed.L.e.NpmPlacement.e_peer
  let is_peer (ed : L.edge) = ed.L.e.NpmPlacement.e_peer
  let key (ed : L.edge) = ed.L.e.NpmPlacement.e_dir

  (* npm-pick-manifest's sort criteria above semver: not deprecated and
     engines-compatible together, then engines, then not deprecated *)
  let rank ar (x : NpmPlacement.Occupant.t) : bool * bool * bool =
    match x with
    | NpmPlacement.Occupant.Proj -> (true, true, true)
    | NpmPlacement.Occupant.Reg (m, v) -> (
        match Archive.meta ar (m, v.IVer.s) with
        | Some mt -> Archive.ver_rank ar mt
        | None -> (true, true, true))

  let best ar (cands : NpmPlacement.Occupant.t list) : NpmPlacement.Occupant.t =
    match cands with
    | [] -> invalid_arg "best"
    | c :: cs ->
        List.fold_left
          (fun a b ->
            let d = compare (rank ar b) (rank ar a) in
            if d > 0 || (d = 0 && occ_compare b a > 0) then b else a)
          c cs

  (* dist-tags.latest first, when it passes those criteria, as
     npm-pick-manifest's fast path takes it *)
  let tagged ar (cands : NpmPlacement.Occupant.t list) :
      NpmPlacement.Occupant.t option =
    List.find_opt
      (function
        | NpmPlacement.Occupant.Proj -> false
        | NpmPlacement.Occupant.Reg (m, v) -> (
            Archive.loaded_latest ar m = Some v.IVer.s
            &&
            match Archive.meta ar (m, v.IVer.s) with
            | Some mt -> Archive.ver_rank ar mt = (true, true, true)
            | None -> false))
      cands

  let pick ar cands =
    match tagged ar cands with Some c -> c | None -> best ar cands

  (* npm resolves a peer together with its peer set: the packages the copy
     at l brings in that peer on a too, and theirs while each does
     (build-ideal-tree.js #loadPeerSet), each at the version already decided
     for it or else npm's pick for its range.  Their accepted sets on a,
     which a pick for the walk from l should meet. *)
  let peer_set st ~assigned l a : NpmPlacement.Occupant.t list list =
    let seen = Hashtbl.create 16 in
    let rec go at (y : NpmPlacement.Occupant.t) =
      if Hashtbl.mem seen y then []
      else begin
        Hashtbl.replace seen y ();
        List.concat_map
          (fun (ed : L.edge) ->
            let x =
              match
                Option.bind at (fun l ->
                    decided assigned (Reduction.Name.Walk (l, key ed)))
              with
              | Some (Reduction.Version.Found (_, x)) -> Some x
              | _ ->
                  if ed.L.accepts = [] then None
                  else Some (pick (L.archive st) ed.L.accepts)
            in
            match x with
            | None -> []
            | Some x -> (
                match
                  List.filter
                    (fun (p : L.edge) ->
                      is_peer p
                      && key p = a
                      && not p.L.e.NpmPlacement.e_optional)
                    (L.edges st x)
                with
                | [] -> []
                | ps ->
                    List.map (fun (p : L.edge) -> p.L.accepts) ps @ go None x))
          (List.filter is_dep (L.edges st y))
      end
    in
    match
      match l with
      | [] -> Some NpmPlacement.Occupant.Proj
      | _ -> occupant ~assigned l
    with
    | Some y -> go (Some l) y
    | None -> []

  (* arborist's PlaceDep (place-dep.js, can-place-dep.js): KEEP the copy the
     walk reaches if the edge takes it; leave an optional edge that reaches
     nothing unplaced; else pick, into the shallowest empty node_modules from
     l up, stopping at a copy, a walk passing through or a level wanting
     another version, and passing over one that peers on a
     (deepest-nesting-target.js).  Preference only: every answer is one of
     [cands], and a placement that breaks a decided walk is a conflict the
     solver backtracks from. *)
  let choose_walk st ~assigned l a cands =
    let keep =
      match visible ~assigned l a with
      | Some (l', x) when mem (Reduction.Version.Found (l', x)) cands ->
          Some (Reduction.Version.Found (l', x))
      | Some _ -> None
      | None ->
          if mem Reduction.Version.Bot cands then Some Reduction.Version.Bot
          else None
    in
    match keep with
    | Some v -> v
    | None -> (
        let offered =
          List.sort_uniq occ_compare
            (List.filter_map
               (function Reduction.Version.Found (_, x) -> Some x | _ -> None)
               cands)
        in
        let offered =
          match
            List.fold_left
              (fun acc s ->
                let h = Hashtbl.create 64 in
                List.iter (fun y -> Hashtbl.replace h y ()) s;
                List.filter (Hashtbl.mem h) acc)
              offered
              (peer_set st ~assigned l a)
          with
          | [] -> offered
          | met -> met
        in
        match offered with
        | [] -> Pac_common.Order.greatest PVersion.compare cands
        | _ -> (
            let u = pick (L.archive st) offered in
            let wants (y : NpmPlacement.Occupant.t) =
              let es = L.edges st y in
              let peers = List.exists (fun ed -> is_peer ed && key ed = a) es in
              let dep = List.find_opt (fun ed -> is_dep ed && key ed = a) es in
              (peers, dep)
            in
            let rec climb best = function
              | [] -> best
              | lv :: rest -> (
                  match decided assigned (Reduction.Name.Location (lv, a)) with
                  | Some _ -> best
                  | None -> (
                      let peers, dep =
                        match occupant ~assigned lv with
                        | Some y -> wants y
                        | None -> (false, None)
                      in
                      if lv <> [] && lv <> l && peers then climb best rest
                      else
                        match dep with
                        | Some ed
                          when lv <> l
                               && not
                                    (List.exists
                                       (fun x -> occ_compare x u = 0)
                                       ed.L.accepts) ->
                            best
                        | _ ->
                            let best =
                              if mem (Reduction.Version.Found (lv, u)) cands
                              then Some lv
                              else best
                            in
                            climb best rest))
            in
            match climb None (ups l) with
            | Some lv -> Reduction.Version.Found (lv, u)
            | None -> Pac_common.Order.greatest PVersion.compare cands))

  let choose st ~assigned (n : PName.t) (cands : PVersion.t list) : PVersion.t =
    match n with
    | Reduction.Name.Walk (l, a) -> choose_walk st ~assigned l a cands
    | _ -> Pac_common.Order.greatest PVersion.compare cands

  (* npm's queue (#buildDepStep): the depender shallowest in node_modules,
     then first by path under the collation, and its edges in name order
     (build-ideal-tree.js:60-85, 997) *)
  let name_rank tbl (n : PName.t) =
    Pac_common.Tbl.memo tbl n (fun () ->
        match n with
        | Reduction.Name.Walk (l, a) | Reduction.Name.Location (l, a) ->
            (List.length l, lock_path l, a)
        | Reduction.Name.Root -> (-1, "", ""))

  let before tbl n m =
    let d, p, a = name_rank tbl n and d', p', a' = name_rank tbl m in
    match compare d d' with
    | 0 -> (
        match Order.collate p p' with 0 -> Order.collate a a' < 0 | c -> c < 0)
    | c -> c < 0

  let least tbl = function
    | [] -> None
    | (n, _) :: rest ->
        Some
          (List.fold_left
             (fun b (m, _) -> if before tbl m b then m else b)
             n rest)

  (* A name the constraints have narrowed to one version, or to none, first:
     deciding it places nothing, and a dead end is found at once.  Then the
     walk npm's queue resolves next: npm pops the copy first in its queue and
     resolves all its edges before popping another, so the copy whose edges
     are being resolved stays current while any is open, however early in
     the queue the copies it places sit. *)
  let next tbl current ~assigned:_ (open_names : (PName.t * int) list) : PName.t
      =
    match List.find_opt (fun (_, c) -> c <= 1) open_names with
    | Some (n, _) -> n
    | None -> (
        let own =
          match !current with
          | Some l ->
              List.filter
                (function
                  | Reduction.Name.Walk (l', _), _ -> l' = l | _ -> false)
                open_names
          | None -> []
        in
        match least tbl own with
        | Some n -> n
        | None -> (
            match least tbl open_names with
            | Some (Reduction.Name.Walk (l, _) as n) ->
                current := Some l;
                n
            | Some n -> n
            | None -> fst (List.hd open_names)))

  let hooks :
      (L.t, PName.t, Resolver.selection, PVersion.t) Pac_common.Order.driver =
   fun order st ->
    match order with
    | `Tool ->
        Pac_common.Order.make
          ~next:(next (Hashtbl.create 4096) (ref None))
          ~choose:(choose st) ()
    | `Pubgrub -> Pac_common.Order.make ()
    | `Random seed -> Pac_common.Order.random seed
end
