module Ot = Pac_common.Ot

(* opam's OpamVersionCompare is Debian's ordering with no epoch *)
let compare_version = Version.Debian.compare_no_epoch

module OpamVersionOT = Ot.Make (struct
  type t = string

  let compare = compare_version
end)

type archive = {
  root : string;
  pkgs : (string, (string * Opam_parse.pkg_meta) list) Hashtbl.t;
  (* a table because repo_and_avail asks for every version's *)
  metas : (string * string, Opam_parse.pkg_meta) Hashtbl.t;
  (* class -> its members among the names loaded so far.  Unlike every
     other table here this one is a preimage and so grows as names load;
     see [class_inst]. *)
  class_table : (string, (string * string) list) Hashtbl.t;
  (* a table because every version handed to PubGrub is tagged with it,
     and all but a hundred or so names answer no *)
  avoid_table : (string, string list) Hashtbl.t;
  mutable n_names : int;
  mutable n_vers : int;
  mutable n_dropped : int;
  mutable t_parse : float;
}

type stats = { names : int; versions : int; dropped : int; parse : float }

let stats ar =
  {
    names = ar.n_names;
    versions = ar.n_vers;
    dropped = ar.n_dropped;
    parse = ar.t_parse;
  }

let repository ar = ar.root

let empty_archive root =
  {
    root;
    pkgs = Hashtbl.create 4096;
    metas = Hashtbl.create 16384;
    class_table = Hashtbl.create 64;
    avoid_table = Hashtbl.create 64;
    n_names = 0;
    n_vers = 0;
    n_dropped = 0;
    t_parse = 0.;
  }

let class_members ar k = Pac_common.Tbl.find_list ar.class_table k

(* opam keys its packages by name and version order, so two directories
   whose versions compare equal (5.5.0+introcaml and 5.5.0+introcaml0) are
   one package to it, name and opam file both the directory its loader
   reads last (OpamRepositoryState.load_opams_from_dir, whose Map.add
   replaces the key too).  opam sorts the listing since 2.6 (2.5 took it
   in filesystem order), so the later name in byte order wins, and of each
   class this keeps that one. *)
let one_per_version (vs : (string * Opam_parse.pkg_meta) list) =
  let rec last_of_each = function
    | (v, _) :: ((w, _) :: _ as rest) when compare_version v w = 0 ->
        last_of_each rest
    | x :: rest -> x :: last_of_each rest
    | [] -> []
  in
  last_of_each
    (List.sort
       (fun (v, _) (w, _) ->
         match compare_version v w with 0 -> String.compare v w | c -> c)
       vs)

(* The request's package.  opam's name grammar refuses its name
   (Opam_parse.name_ok), so no request names it, and [load_name] drops a
   version whose declarations do, so no loaded package names it either. *)
let root = ("(root)", "0")

let names_root (m : Opam_parse.pkg_meta) =
  let r = fst root in
  Option.fold ~none:false
    ~some:(fun f -> List.mem r (Opam_parse.off_names [] f))
    m.depends
  || List.exists (fun (c, _) -> c = r) m.conflicts
  || List.exists (fun ((n, _), _) -> n = r) m.pindeps

(* A name's versions are one directory listing (packages/<n>/<n>.<v>/opam),
   so a name is parsed whole the first time a sub-instance reads it, and a
   run touches only the names the solver asks about.  There is no cone
   pass, so each lookup's sub-instance must be complete when it answers.
   That holds by construction for every lookup but class_inst: versions
   reads names load_name takes whole, pkg_inst and root_inst one package's
   own declarations, and depexts_of the selected packages' own. *)
let load_name ar (name : string) : (string * Opam_parse.pkg_meta) list =
  match Hashtbl.find_opt ar.pkgs name with
  | Some vs -> vs
  | None ->
      let t = Unix.gettimeofday () in
      let ndir = Filename.concat (Filename.concat ar.root "packages") name in
      let acc = ref [] in
      let reject () = ar.n_dropped <- ar.n_dropped + 1 in
      let listed = Sys.file_exists ndir && Sys.is_directory ndir in
      if listed then
        Array.iter
          (fun nv ->
            match String.index_opt nv '.' with
            | Some i when String.sub nv 0 i = name -> (
                let version =
                  String.sub nv (i + 1) (String.length nv - i - 1)
                in
                let opam = Filename.concat (Filename.concat ndir nv) "opam" in
                if Sys.file_exists opam then
                  try
                    let m = Opam_parse.parse_file ~reject ~name ~version opam in
                    if names_root m then reject ()
                    else acc := (version, m) :: !acc
                  with Parsing.Parse_error | OpamLexer.Error _ | Failure _ ->
                    reject ())
            | _ -> ())
          (Sys.readdir ndir);
      let vs = one_per_version !acc in
      Hashtbl.replace ar.pkgs name vs;
      if listed then ar.n_names <- ar.n_names + 1;
      ar.n_vers <- ar.n_vers + List.length vs;
      List.iter
        (fun (version, (m : Opam_parse.pkg_meta)) ->
          Hashtbl.replace ar.metas (name, version) m;
          List.iter
            (fun k -> Pac_common.Tbl.push ar.class_table k (name, version))
            m.classes;
          if m.avoid_version || m.deprecated then
            Pac_common.Tbl.push ar.avoid_table name version)
        vs;
      ar.t_parse <- ar.t_parse +. (Unix.gettimeofday () -. t);
      vs

let versions_of ar n = List.map fst (load_name ar n)

let meta_of ar n v =
  ignore (load_name ar n);
  Option.value (Hashtbl.find_opt ar.metas (n, v)) ~default:Opam_parse.empty_meta

(* loads, because the answer decides the class a version sorts into and
   the same version must sort the same way whether it is met in a name's
   candidate list or in a depender's range *)
let avoided ar n v =
  ignore (load_name ar n);
  match Hashtbl.find_opt ar.avoid_table n with
  | None -> false
  | Some vs -> List.exists (fun w -> compare_version w v = 0) vs

let default_opam_version = "2.6.1"

(* opamFilter.ml's value_bool on a string, which reads only these two,
   and value_string on a Boolean *)
module ValueBool = struct
  let valueBool = function
    | "true" -> Some true
    | "false" -> Some false
    | _ -> None

  let boolString = string_of_bool
end

(* opamFilter.ml's expand_string with resolve_ident's reading: an
   undefined variable is "" unless strict, the converter's else-branch
   when it has one, and a+b:var the conjunction of the packages' *)
module Expand = struct
  type template = Opam_parse.tpl

  let expand (sigma : string -> (bool, string) Pac.sum option) (t : template)
      =
    let value = function
      | Opam_parse.OVar x -> sigma x
      | OLit y -> Some (Pac.Inr y)
      | OTpl _ -> None
    in
    let bool_of = function
      | Pac.Inl b -> Some b
      | Pac.Inr y -> ValueBool.valueBool y
    in
    let var ops conv =
      let v =
        match ops with
        | [ a ] -> value a
        | ops ->
            Option.map
              (fun b -> Pac.Inl b)
              (List.fold_left
                 (fun acc a ->
                   if acc = Some false then acc
                   else
                     match value a with
                     | Some (Pac.Inl true) -> acc
                     | v -> Option.bind v bool_of)
                 (Some true) ops)
      in
      match conv with
      | Some (yes, no) -> (
          match Option.bind v bool_of with
          | Some true -> Some yes
          | _ -> Some no)
      | None ->
          Option.map
            (function Pac.Inl b -> string_of_bool b | Pac.Inr y -> y)
            v
    in
    List.fold_left
      (fun acc p ->
        match (acc, p) with
        | None, _ -> None
        | Some s, Opam_parse.PStr x -> Some (s ^ x)
        | Some s, PVar (ops, conv) -> (
            match var ops conv with
            | Some x -> Some (s ^ x)
            | None -> if t.strict then None else Some s))
      (Some "") t.pieces
end

module ValueVersion = struct
  let valueVersion y = if Opam_parse.version_ok y then Some y else None
end

module Opam =
  Pac.Opam (Ot.Str) (OpamVersionOT) (Ot.Str) (OpamVersionOT) (Ot.Str)
    (ValueBool)
    (Expand)
    (ValueVersion)

module Reduction = Opam.Reduction
module PackageFormula = Reduction.PackageFormula
module PackageFormulaReduction = PackageFormula.Reduction
module Reduced = PackageFormulaReduction.Reduced

(* Debian 12 on x86_64, which the recorded baselines were taken on *)
let default_platform =
  [
    ("os", "linux");
    ("os-family", "debian");
    ("os-distribution", "debian");
    ("os-version", "12");
    ("arch", "x86_64");
  ]

type request = {
  names : string list;
  with_test : bool;
  with_doc : bool;
  with_dev_setup : bool;
  opam_version : string;
  platform : (string * string) list;
}

(* The package-local flags are Booleans, the platform, opam-version and
   name strings, as opam binds them.  [build] and [post] hold, as opam
   builds what it installs; [dev] does not, as nothing is pinned; [pinned]
   is undefined, as opam binds it in none of these fields
   (opamPackageVar.ml:52-55, 86-89).  with-test, with-doc and
   with-dev-setup hold for every version of exactly the names the query
   lists (OpamSwitchState.universe and package_env_t,
   opamSwitchState.ml:948-961, 1011-1014), so each package's is its own. *)
let rho (rq : request) : string -> (bool, string) Pac.sum option =
  let globals = ("opam-version", rq.opam_version) :: rq.platform in
  fun x ->
    match List.assoc_opt x globals with
    | Some v -> Some (Pac.Inr v)
    | None -> (
        match String.index_opt x ':' with
        | None -> None
        | Some i -> (
            let local = String.sub x (i + 1) (String.length x - i - 1) in
            let owner = String.sub x 0 i in
            let requested b =
              Some (Pac.Inl (b && List.exists (String.equal owner) rq.names))
            in
            match local with
            | "build" | "post" -> Some (Pac.Inl true)
            | "with-test" -> requested rq.with_test
            | "with-doc" -> requested rq.with_doc
            | "with-dev-setup" -> requested rq.with_dev_setup
            | "dev" -> Some (Pac.Inl false)
            | "name" -> Some (Pac.Inr owner)
            | _ -> None))

let xop : Opam_parse.op -> Pac.cmpOp = function
  | Opam_parse.Ge -> Pac.OpGe
  | Gt -> Pac.OpGt
  | Le -> Pac.OpLe
  | Lt -> Pac.OpLt
  | Eq -> Pac.OpEq
  | Ne -> Pac.OpNe

let xoperand : Opam_parse.operand -> Opam.coq_Operand = function
  | OVar x -> Opam.OpVar x
  | OLit y -> Opam.OpLit y
  | OTpl t -> Opam.OpTpl t

let rec xfilt : Opam_parse.filt -> Opam.coq_Filter = function
  | FT -> Opam.FlTrue
  | FF -> Opam.FlFalse
  | FOp a -> Opam.FlOp (xoperand a)
  | FCmp (o, a, b) -> Opam.FlCmp (xop o, xoperand a, xoperand b)
  | FDef f -> Opam.FlDef (xfilt f)
  | FAnd (a, b) -> Opam.FlAnd (xfilt a, xfilt b)
  | FOr (a, b) -> Opam.FlOr (xfilt a, xfilt b)
  | FNot a -> Opam.FlNot (xfilt a)

let rec xvc : Opam_parse.vc -> Opam.coq_VFormula = function
  | VTop -> Opam.VFTop
  | VCmp (o, s) -> Opam.VFCmp (xop o, s)
  | VAnd (a, b) -> Opam.VFAnd (xvc a, xvc b)
  | VOr (a, b) -> Opam.VFOr (xvc a, xvc b)

let xbound : Opam_parse.bound -> Opam.coq_Bound = function
  | BVer c -> Opam.BVer c
  | BVal a -> Opam.BVal (xoperand a)

let rec xbrace : Opam_parse.brace -> Opam.coq_Brace = function
  | BF f -> Opam.BrFilter (xfilt f)
  | BC (o, k) -> Opam.BrCons (xop o, xbound k)
  | BAnd (a, b) -> Opam.BrAnd (xbrace a, xbrace b)
  | BOr (a, b) -> Opam.BrOr (xbrace a, xbrace b)

let rec xoff : Opam_parse.off -> Opam.coq_OFormula = function
  | OAtom (n, b) -> Opam.OFAtom (n, xbrace b)
  | OAnd (a, b) -> Opam.OFAnd (xoff a, xoff b)
  | OOr (a, b) -> Opam.OFOr (xoff a, xoff b)

let pkgset_of = Opam.PackageSet.ofList
let clsrel_of = Opam.ConflictClassRel.ofList

let repo_and_avail ar (ns : string list) =
  let repo = ref [] and avl = ref [] in
  List.iter
    (fun m ->
      if m = fst root then repo := root :: !repo
      else
        List.iter
          (fun v ->
            repo := (m, v) :: !repo;
            let meta = meta_of ar m v in
            if meta.Opam_parse.available <> Opam_parse.FT then
              avl := ((m, v), xfilt meta.Opam_parse.available) :: !avl)
          (versions_of ar m))
    (List.sort_uniq String.compare ns);
  (pkgset_of !repo, !avl)

let empty_inst =
  {
    Opam.inst_real = Opam.PackageSet.empty;
    inst_dep = [];
    inst_cfl = [];
    inst_cls = Opam.ConflictClassRel.empty;
    inst_av = [];
    inst_depexts = [];
    inst_pins = Opam.PackageSet.empty;
    inst_pind = [];
    inst_root = root;
  }

(* Locality.declSubInst: (n, v)'s own declarations *)
let pkg_inst ar (p : string * string) : Opam.coq_Inst =
  let n, v = p in
  let m = meta_of ar n v in
  let dep_fibre =
    match m.Opam_parse.depends with None -> [] | Some f -> [ (p, xoff f) ]
  in
  let cfl_fibre =
    List.map (fun (cn, b) -> (p, (cn, xbrace b))) m.Opam_parse.conflicts
  in
  (* only this package's own declarations: the class package carries the
     partners, so no partner's declarations are read here *)
  let cls_fibre = List.map (fun k -> ((n, v), k)) m.Opam_parse.classes in
  let dxt_fibre =
    List.map (fun (e, g) -> (p, (e, xfilt g))) m.Opam_parse.depexts
  in
  let pind_fibre =
    List.map (fun (nv, u) -> (p, (nv, u))) m.Opam_parse.pindeps
  in
  {
    empty_inst with
    Opam.inst_dep = dep_fibre;
    inst_cfl = cfl_fibre;
    inst_cls = clsrel_of cls_fibre;
    inst_depexts = dxt_fibre;
    inst_pind = pind_fibre;
  }

(* Locality.declSubInst at the root: one dependency per requested name,
   admitting the versions its constraint admits.  The switch invariant adds
   none: nothing is installed and nothing is pinned. *)
let root_inst (query : (string * Opam_parse.vc) list) : Opam.coq_Inst =
  let rec brace : Opam_parse.vc -> Opam.coq_Brace = function
    | VTop -> Opam.BrFilter Opam.FlTrue
    | VCmp (o, c) -> Opam.BrCons (xop o, Opam.BVer c)
    | VAnd (a, b) -> Opam.BrAnd (brace a, brace b)
    | VOr (a, b) -> Opam.BrOr (brace a, brace b)
  in
  let dep (n, c) = (root, Opam.OFAtom (n, brace c)) in
  { empty_inst with Opam.inst_dep = List.map dep query }

(* Locality.classSubInst: a class package's versions are every declarer of
   the class, which no one package's declarations name, so this is built
   from class_table at every ask and never memoized.  The resolver
   contract allows this: its versions only grow (versions_class_mono), a
   class package has no dependees, and every range onto it is the
   claimant's own singleton, loaded since the claim is its edge. *)
let class_inst ar (k : string) : Opam.coq_Inst =
  {
    empty_inst with
    Opam.inst_cls = clsrel_of (List.map (fun q -> (q, k)) (class_members ar k));
  }

(* Locality.nameSubInst *)
let name_inst ar (n : string) : Opam.coq_Inst =
  let repo, avl = repo_and_avail ar [ n ] in
  { empty_inst with Opam.inst_real = repo; inst_av = avl }

(* Depexts never reach the solver, so this runs once the resolution is
   fixed, on an instance carrying exactly the selected packages' depext
   entries.  Opam.depexts decides which filters fire. *)
let depexts_of rho ar (reals : (string * string) list) : string list =
  let dxt_entries =
    List.concat_map
      (fun p ->
        let n, v = p in
        List.map
          (fun (e, g) -> (p, (e, xfilt g)))
          (meta_of ar n v).Opam_parse.depexts)
      reals
  in
  Opam.ESet.elements
    (Opam.depexts rho
       { empty_inst with Opam.inst_depexts = dxt_entries }
       (pkgset_of reals))

let pp_name fmt (n : PackageFormulaReduction.ReducedN.t) =
  match n with
  | PackageFormulaReduction.ReducedN.Orig (Reduction.ReducedN.Real n) ->
      Format.fprintf fmt "%s" n
  | PackageFormulaReduction.ReducedN.Orig (Reduction.ReducedN.Class k) ->
      Format.fprintf fmt "conflict-class:%s" k
  | PackageFormulaReduction.ReducedN.Disjunct _ -> Format.fprintf fmt "<disj>"

(* PubGrub decides the greatest candidate, so preference lives here.  A
   version flagged avoid-version or deprecated ranks below every unflagged
   one of its name, then opam's order, as builtin-0install sorts
   (opam_0install_cudf.ml:15-23; opam flags deprecated versions
   avoid-version, opamSwitchState.ml:926-935).  [avoid] rides on the
   version, as a comparator sees no name.  [tag] sets it from the (name,
   version) pair for the versions lookup and every range alike, so the
   order stays total.  [bot] is greatest, so a name only a conflict reaches
   is left out. *)
module PVersion = struct
  type t = { avoid : bool; v : PackageFormulaReduction.ReducedV.t }

  let v (x : t) = x.v
  let bot = { avoid = false; v = PackageFormulaReduction.ReducedV.Bot }

  let compare a b =
    match (a.avoid, b.avoid) with
    | true, false -> -1
    | false, true -> 1
    | _ ->
        if a.v == b.v then 0
        else Ot.r2c (PackageFormulaReduction.ReducedV_OT.compare a.v b.v)

  let pp fmt (x : t) =
    match x.v with
    | PackageFormulaReduction.ReducedV.Orig (Reduction.ReducedV.RV v) ->
        Format.fprintf fmt "%s" v
    | PackageFormulaReduction.ReducedV.Orig (Reduction.ReducedV.NV n) ->
        Format.fprintf fmt "%s" n
    | PackageFormulaReduction.ReducedV.Idx i ->
        Format.fprintf fmt "z%d" (Ot.nat_int i)
    | PackageFormulaReduction.ReducedV.Bot -> Format.fprintf fmt "⊥"
end

module FormulaLookups =
  Package_formula.Make (Reduction.ReducedN_OT) (Reduction.ReducedV_OT)
    (PackageFormula)
    (PVersion)
    (struct
      let pp_name = pp_name
    end)

module Resolver = FormulaLookups.Resolver

let tag ar (tn : PackageFormulaReduction.ReducedN.t)
    (tv : PackageFormulaReduction.ReducedV.t) : PVersion.t =
  match (tn, tv) with
  | ( PackageFormulaReduction.ReducedN.Orig (Reduction.ReducedN.Real n),
      PackageFormulaReduction.ReducedV.Orig (Reduction.ReducedV.RV v) )
    when (n, v) <> root ->
      { PVersion.avoid = avoided ar n v; v = tv }
  | _ -> { PVersion.avoid = false; v = tv }

(* the encoder reads this at the names a formula negates, all of which
   the depender's dependees have loaded; a class package's versions are
   its declarers among the names loaded so far, and so are never held *)
let oracle rho ar (tn : Reduction.ReducedN.t) : PackageFormula.VSet.t =
  match tn with
  | Reduction.ReducedN.Real m -> Reduction.versions rho (name_inst ar m) tn
  | Reduction.ReducedN.Class k -> Reduction.versions rho (class_inst ar k) tn

let lookups rho ar : FormulaLookups.t =
  FormulaLookups.create
    ~root:(Reduction.ReducedN.Real (fst root), Reduction.ReducedV.RV (snd root))
    ~tag:(tag ar) ~oracle:(oracle rho ar)
    ~volatile:(function Reduction.ReducedN.Class _ -> true | _ -> false)
    ()

(* Locality.dependeesBy_lookupOrig: a package's dependees read each name
   its declarations mention through that name's versions, which are held
   for the run *)
let touch rho ar query st =
  let memo = Hashtbl.create 1024 in
  let src_versions m =
    Pac_common.Tbl.memo memo m (fun () ->
        Reduction.srcVersions rho (name_inst ar m) m)
  in
  fun ((tn, tv) : Reduced.Package.t) ->
    match (tn, tv) with
    | ( PackageFormulaReduction.ReducedN.Orig (Reduction.ReducedN.Real n),
        PackageFormulaReduction.ReducedV.Orig (Reduction.ReducedV.RV v) ) ->
        let q = (Reduction.ReducedN.Real n, Reduction.ReducedV.RV v) in
        let inst =
          if (n, v) = root then root_inst query else pkg_inst ar (n, v)
        in
        FormulaLookups.process st q (fun () ->
            Reduction.PackageFormulaSet.elements
              (Reduction.dependeesBy rho src_versions inst q))
    | _ -> ()
