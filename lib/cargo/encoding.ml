module type S = sig
  module CargoVersionOT : sig
    type t = string

    val compare : t -> t -> Pac.comparison
    val eq_dec : t -> t -> bool
  end

  module PM : sig
    val isPre : string -> bool
    val sameCore : string -> string -> bool
  end

  module Cargo :
      module type of
        Pac.Cargo (Pac_common.Ot.Str) (CargoVersionOT) (Pac_common.Ot.Str)
          (CargoVersionOT)
          (Pac_common.Ot.Str)
          (Pac_common.Ot.Str)
          (PM)

  module Reduced = Cargo.Reduction.Reduced

  val root_feats : Cargo_parse.ver -> Cargo_query.features -> string list
  val msrv_ok : string -> string option -> bool
  val granularity_of : string -> string
  val fset_of : string list -> Cargo.FSet.t
  val xentry : Cargo_parse.fentry -> Cargo.FeatureEntry.t
  val slots_of : root:bool -> Cargo_parse.ver -> Cargo_parse.dep list
  val slot_data : Cargo_parse.dep -> Cargo.DependencyRecord.t
  val site_key : Cargo_parse.dep -> Cargo.Site.t

  module PName : sig
    type t = Cargo.Reduction.ReducedN.t

    val compare : t -> t -> int
    val pp : Format.formatter -> t -> unit
  end

  module PVersion : sig
    type t = { msrv : bool; v : Cargo.Reduction.ReducedV.t }

    val compare : t -> t -> int
    val pp : Format.formatter -> t -> unit
  end

  module Resolver : module type of Pubgrub.Make (PName) (PVersion)
end

module Make () = struct
  module Ot = Pac_common.Ot

  module CargoVersionOT = Ot.Make (struct
    type t = string

    let compare = Cargo_version.compare
  end)

  module PM = struct
    let isPre = Cargo_version.is_prerelease
    let sameCore = Cargo_version.same_core
  end

  module Cargo =
    Pac.Cargo (Ot.Str) (CargoVersionOT) (Ot.Str) (CargoVersionOT) (Ot.Str)
      (Ot.Str)
      (PM)

  module Reduced = Cargo.Reduction.Reduced

  (* Under All, every key of the root's feature table, as Cargo.lock is
     resolved with every feature (resolve_with_registry,
     CliFeatures::new_all).  Only the root gets every feature
     (members_with_features), so a transitive crate's unactivated optional
     dependencies stay out, as cargo's resolve_features skips them. *)
  let root_feats (m : Cargo_parse.ver) : Cargo_query.features -> string list =
    function
    | Cargo_query.All -> List.map fst m.Cargo_parse.v_feats
    | Cargo_query.Named { feats; default } ->
        if default && m.Cargo_parse.v_default_declared then
          feats @ [ Cargo_parse.default_feature ]
        else feats

  (* cargo's RustVersion::is_compatible_with: the MSRV as a caret
     requirement against the toolchain with any pre-release dropped.  Caret
     expansion is defined on the partial MSRV the index writes ("1.71"), so
     nothing pads it.  No MSRV is compatible with every toolchain
     (msrv_compat_count). *)
  let msrv_ok (rustc : string) (msrv : string option) : bool =
    match msrv with
    | None -> true
    | Some m ->
        let p = Cargo_version.parse rustc in
        let rustc =
          Printf.sprintf "%d.%d.%d" p.Cargo_version.major p.Cargo_version.minor
            p.Cargo_version.patch
        in
        Cargo_version.holds rustc (Cargo_version.comparator ("^" ^ m))

  (* The label is the class's least release version, not a tag like "^1",
     so that it orders as versions do.  PubGrub maximises the label where
     the version would otherwise go, and an order on labels that disagrees
     with the order on versions reverses the preference: "0.9" against
     "0.10" lexically is that disagreement. *)
  let granularity_of (v : string) : string =
    let p = Cargo_version.parse v in
    if p.Cargo_version.major > 0 then
      Printf.sprintf "%d.0.0" p.Cargo_version.major
    else if p.Cargo_version.minor > 0 then
      Printf.sprintf "0.%d.0" p.Cargo_version.minor
    else Printf.sprintf "0.0.%d" p.Cargo_version.patch

  let xop : Cargo_version.op -> Pac.cmpOp = function
    | Cargo_version.Ge -> Pac.OpGe
    | Gt -> Pac.OpGt
    | Le -> Pac.OpLe
    | Lt -> Pac.OpLt
    | Eq -> Pac.OpEq

  (* a cargo requirement is one comparator set, the unit the pre-release
     rule is scoped to.  The empty set is "*", admitting no pre-release. *)
  let xreq (r : Cargo_version.req) : Cargo.coq_Range =
    [ List.map (fun (o, v) -> Cargo.COp (xop o, v)) r ]

  (* Build and normal edges share one feature-unified graph.  Resolver v2
     decouples them, but in FeatureResolver, which runs over a fixed
     resolution and cannot move a version.  So the only half of v3 that
     reaches version selection is the MSRV preference.  A dev edge counts
     from the root alone, which is slotActive's rule. *)
  let xkind : Cargo_parse.kind -> Cargo.Kind.t = function
    | Cargo_parse.Normal -> Cargo.Kind.KNormal
    | Cargo_parse.Build -> Cargo.Kind.KBuild
    | Cargo_parse.Dev -> Cargo.Kind.KDev

  let fset_of = Cargo.FSet.ofList

  let xentry : Cargo_parse.fentry -> Cargo.FeatureEntry.t = function
    | Cargo_parse.FFeat f -> Cargo.FeatureEntry.EFeat f
    | Cargo_parse.FDep a -> Cargo.FeatureEntry.EDep a
    | Cargo_parse.FDepFeat (a, f) -> Cargo.FeatureEntry.EDepFeat (a, f)
    | Cargo_parse.FWeakFeat (a, f) -> Cargo.FeatureEntry.EWeakFeat (a, f)

  (* One slot per site (SiteFunctional).  A manifest's tables are maps, so
     two records collide only if an index entry repeats a site, which no
     manifest can spell.  That unreachable case gets the requirements
     conjoined and the features unioned. *)
  let unify_site (ds : Cargo_parse.dep list) : Cargo_parse.dep =
    let d0 = List.hd ds in
    {
      d0 with
      Cargo_parse.d_req =
        List.concat_map (fun (d : Cargo_parse.dep) -> d.Cargo_parse.d_req) ds;
      d_feats =
        List.sort_uniq String.compare
          (List.concat_map
             (fun (d : Cargo_parse.dep) -> d.Cargo_parse.d_feats)
             ds);
      d_optional =
        List.for_all (fun (d : Cargo_parse.dep) -> d.Cargo_parse.d_optional) ds;
      d_default =
        List.exists (fun (d : Cargo_parse.dep) -> d.Cargo_parse.d_default) ds;
    }

  let site_of (d : Cargo_parse.dep) : string * Cargo_parse.kind * string =
    (d.Cargo_parse.d_alias, d.Cargo_parse.d_kind, d.Cargo_parse.d_cfg)

  let group key merge (ds : Cargo_parse.dep list) : Cargo_parse.dep list =
    let tbl = Hashtbl.create 16 in
    let order = ref [] in
    List.iter
      (fun (d : Cargo_parse.dep) ->
        let k = key d in
        if not (Hashtbl.mem tbl k) then order := k :: !order;
        Pac_common.Tbl.push tbl k d)
      ds;
    List.map (fun k -> merge (List.rev (Hashtbl.find tbl k))) (List.rev !order)

  (* cargo resolves each declaration apart (resolve_features,
     resolver/dep_cache.rs), so two sites of one alias may take two
     versions.  Two active sites asking the same of the same crate see the
     same candidates, and the second finds the first's version active with
     nothing new to enable (activate, resolver/mod.rs).  So they get
     one version, and are one slot here, at the first site.  A
     dev-dependency is active from the root alone. *)
  let same_ask ~root (d : Cargo_parse.dep) =
    if d.Cargo_parse.d_kind = Cargo_parse.Dev && not root then `Site (site_of d)
    else
      `Ask
        ( d.Cargo_parse.d_alias,
          d.Cargo_parse.d_name,
          d.Cargo_parse.d_req,
          List.sort_uniq String.compare d.Cargo_parse.d_feats,
          d.Cargo_parse.d_default,
          d.Cargo_parse.d_optional )

  let slots_of ~root (v : Cargo_parse.ver) : Cargo_parse.dep list =
    group (same_ask ~root) List.hd
      (group site_of unify_site v.Cargo_parse.v_deps)

  let slot_data (d : Cargo_parse.dep) : Cargo.DependencyRecord.t =
    ( d.Cargo_parse.d_alias,
      ( d.Cargo_parse.d_name,
        ( xreq d.Cargo_parse.d_req,
          ( xkind d.Cargo_parse.d_kind,
            ( d.Cargo_parse.d_optional,
              ( d.Cargo_parse.d_default,
                ( fset_of d.Cargo_parse.d_feats,
                  (d.Cargo_parse.d_cfg, "registry") ) ) ) ) ) ) )

  let site_key (d : Cargo_parse.dep) : Cargo.Site.t =
    (d.Cargo_parse.d_alias, (xkind d.Cargo_parse.d_kind, d.Cargo_parse.d_cfg))

  let pp_site fmt ((a, (k, cfg)) : Cargo.Site.t) =
    Format.fprintf fmt "%s%s%s" a
      (match k with
      | Cargo.Kind.KNormal -> ""
      | Cargo.Kind.KBuild -> "[build]"
      | Cargo.Kind.KDev -> "[dev]")
      (if cfg = "" then "" else "[" ^ cfg ^ "]")

  let pp_req fmt (d : Cargo.DependencyRecord.t) =
    let op = function
      | Pac.OpGe -> ">="
      | Pac.OpGt -> ">"
      | Pac.OpLe -> "<="
      | Pac.OpLt -> "<"
      | Pac.OpEq -> "="
      | Pac.OpNe -> "!="
    in
    Format.fprintf fmt "(%s)"
      (String.concat "||"
         (List.map
            (fun cs ->
              String.concat ","
                (List.map
                   (function Cargo.CAny -> "*" | Cargo.COp (o, v) -> op o ^ v)
                   cs))
            (Cargo.sRange d)))

  module PName = struct
    type t = Cargo.Reduction.ReducedN.t

    let compare a b = Ot.r2c (Cargo.Reduction.ReducedN.compare a b)

    let pp fmt (tn : t) =
      match tn with
      | Cargo.Reduction.ReducedN.CRoot -> Format.fprintf fmt "root"
      | Cargo.Reduction.ReducedN.CGranular (n, gr) ->
          Format.fprintf fmt "%s@%s" n gr
      | Cargo.Reduction.ReducedN.CFeaturePackage (n, f, gr) ->
          Format.fprintf fmt "%s/%s@%s" n f gr
      | Cargo.Reduction.ReducedN.CSlot (n, gr, d) ->
          Format.fprintf fmt "%s@%s->%a%a" n gr pp_site (Cargo.sSite d) pp_req d
      | Cargo.Reduction.ReducedN.CDecision (n, gr, f, d, feat) ->
          Format.fprintf fmt "<%s@%s/%s=>%a%a/%s>" n gr f pp_site
            (Cargo.sSite d) pp_req d feat
      | Cargo.Reduction.ReducedN.CClass l -> Format.fprintf fmt "links:%s" l
  end

  module PVersion = struct
    type t = { msrv : bool; v : Cargo.Reduction.ReducedV.t }

    let compare a b =
      match (a.msrv, b.msrv) with
      | false, true -> -1
      | true, false -> 1
      | _ -> Ot.r2c (Cargo.Reduction.ReducedV.compare a.v b.v)

    let pp fmt ({ v; _ } : t) =
      match v with
      | Cargo.Reduction.ReducedV.WUnit -> Format.fprintf fmt "()"
      | Cargo.Reduction.ReducedV.WOrig x -> Format.fprintf fmt "%s" x
      | Cargo.Reduction.ReducedV.WClass gr ->
          Format.fprintf fmt "granularity:%s" gr
      | Cargo.Reduction.ReducedV.WName n -> PName.pp fmt n
  end

  module Resolver = Pubgrub.Make (PName) (PVersion)
end
