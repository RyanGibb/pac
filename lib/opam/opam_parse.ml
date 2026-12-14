open OpamParserTypes.FullPos

type op = Ge | Gt | Le | Lt | Eq | Ne

type filt =
  | FT
  | FF
  | FCmp of op * string * string
  | FDef of string
  | FVar of string
  | FAnd of filt * filt
  | FOr of filt * filt
  | FNot of filt

type vc = VTop | VCmp of op * string | VAnd of vc * vc | VOr of vc * vc
type off = OAtom of string * filt * vc | OAnd of off * off | OOr of off * off

type pkg_meta = {
  depends : off option;
  conflicts : (string * (filt * vc)) list;
  classes : string list;
  available : filt;
  depexts : (string * filt) list;
  pindeps : ((string * string) * string) list;
  avoid_version : bool;
  deprecated : bool;
}

let empty_meta =
  {
    depends = None;
    conflicts = [];
    classes = [];
    available = FT;
    depexts = [];
    pindeps = [];
    avoid_version = false;
    deprecated = false;
  }

let rec off_names acc : off -> string list = function
  | OAtom (m, _, _) -> m :: acc
  | OAnd (a, b) | OOr (a, b) -> off_names (off_names acc a) b

(* opam's package-local variables; everything else is global. *)
let local_vars =
  [
    "build";
    "post";
    "with-test";
    "with-doc";
    "with-dev-setup";
    "dev";
    "pinned";
    "installed";
    "name";
    "version";
  ]

(* opam reads a conflict's filter and a depext's in the switch's
   environment (get_conflicts and depexts, through
   OpamPackageVar.resolve_switch), where only name and version are the
   package's own.  Any other variable is a switch or global one, and none
   is called with-test or build, so there they are undefined, even under
   --with-test, as the manual has it: with-test is limited to depends,
   depopts and the commands, build and post to depends and depopts. *)
let switch_local_vars = [ "name"; "version" ]
let qualify ~locals ~owner x = if List.mem x locals then owner ^ ":" ^ x else x

(* what opam's OpamPackage.Name.of_string and OpamPackage.Version.of_string
   accept; a failure of either is an error opam's command line stops on *)
let name_ok s =
  String.exists (function 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false) s
  && String.for_all
       (function
         | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '-' | '_' | '+' -> true
         | _ -> false)
       s

let version_ok s =
  s <> ""
  && String.for_all
       (function
         | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '-' | '_' | '+' | '.' | '~' ->
             true
         | _ -> false)
       s

(* The operators as opam's command line spells them, the one its printer
   uses (relop_kind) first.  An atom also spells "=" as ".".  Longest
   first, because a shorter one is what atom_of_string's regexp backtracks
   to when the version would otherwise be empty. *)
let spellings =
  [
    ("<=", Le);
    (">=", Ge);
    ("!=", Ne);
    ("<", Lt);
    (">", Gt);
    ("=", Eq);
    (".", Eq);
  ]

let string_of_op o = fst (List.find (fun (_, p) -> p = o) spellings)

(* [OpamFormula.atom_of_string] (opamFormula.ml) matches a name (the run
   before the first character an operator can begin with), then an
   operator, then a non-empty version, and falls back to reading the whole
   string as a bare name.  opam install reads an argument with a '/' or a
   leading '.' as a local directory or file to pin, which is no query
   about the repository. *)
let atom_of_string (s : string) : (string * vc, string) result =
  let n = String.length s in
  let rec cut i =
    if i >= n then None
    else if String.contains ">=<.!" s.[i] then Some i
    else cut (i + 1)
  in
  let bare () =
    if name_ok s then Ok (s, VTop)
    else Error (Printf.sprintf "%S: not a package name or atom" s)
  in
  if String.contains s '/' || String.starts_with ~prefix:"." s then
    Error (Printf.sprintf "%S: a local package, which is not a query" s)
  else
    match cut 0 with
    | Some i when i > 0 -> (
        let fits (sp, _) =
          let l = String.length sp in
          i + l < n && String.sub s i l = sp
        in
        match List.find_opt fits spellings with
        | Some (sp, o) ->
            let l = String.length sp in
            let name = String.sub s 0 i
            and version = String.sub s (i + l) (n - i - l) in
            if not (name_ok name) then
              Error (Printf.sprintf "%S: %S is not a package name" s name)
            else if not (version_ok version) then
              Error (Printf.sprintf "%S: %S is not a version" s version)
            else Ok (name, VCmp (o, version))
        | None -> bare ())
    | _ -> bare ()

let rec query_of_args = function
  | [] -> Ok []
  | s :: rest ->
      Result.bind (atom_of_string s) (fun a ->
          Result.map (List.cons a) (query_of_args rest))

let rel_of = function
  | `Eq -> Eq
  | `Neq -> Ne
  | `Geq -> Ge
  | `Gt -> Gt
  | `Leq -> Le
  | `Lt -> Lt

let rel_flip = function
  | Eq -> Eq
  | Ne -> Ne
  | Ge -> Le
  | Le -> Ge
  | Gt -> Lt
  | Lt -> Gt

(* a construct the frontend does not read, which drops the atom it is in *)
exception Unread

(* whether opam expands s where it evaluates a filter or a version
   constraint: a %% or a closed %{...}%, as string_interp_regex in
   opamFilter.ml matches them *)
let interpolated s =
  let n = String.length s in
  let rec at i =
    if i + 1 >= n || s.[i] <> '%' then i + 1 < n && at (i + 1)
    else if s.[i + 1] = '%' then true
    else if s.[i + 1] = '{' then var (i + 2)
    else at (i + 1)
  and var k =
    if k >= n then false
    else if s.[k] = '\n' then at k
    else if s.[k] <> '}' then var (k + 1)
    else if k + 1 = n then false
    else match s.[k + 1] with '%' -> true | '\n' -> at k | _ -> var (k + 2)
  in
  at 0

let literal s = if interpolated s then raise Unread else s

type brace =
  | BF of filt
  | BC of op * string
  | BAnd of brace * brace
  | BOr of brace * brace
  | BNot of brace

let rec brace_of ?(locals = local_vars) ~owner ~selfv (v : value) : brace =
  let brace_of = brace_of ~locals ~owner ~selfv in
  let qualify = qualify ~locals in
  (* the package's own version, which every filter environment of opam's
     defines, and which is known here while the file is read *)
  let selfv_var x =
    x = "version" || x = "_:version" || x = owner ^ ":version"
  in
  let static r a b =
    let c = Version.Debian.compare_no_epoch (literal a) (literal b) in
    let holds =
      match rel_of r with
      | Eq -> c = 0
      | Ne -> c <> 0
      | Ge -> c >= 0
      | Gt -> c > 0
      | Le -> c <= 0
      | Lt -> c < 0
    in
    BF (if holds then FT else FF)
  in
  (* opam's filter parser reads an integer as the string of its digits
     (OpamFormat.V.filter), which a comparison then orders as a version
     like any other string *)
  let digits (e : value) =
    match e.pelem with
    | Int i -> { e with pelem = String (string_of_int i) }
    | _ -> e
  in
  match v.pelem with
  | Relop (r, ({ pelem = Int _; _ } as a), b)
  | Relop (r, a, ({ pelem = Int _; _ } as b)) ->
      brace_of { v with pelem = Relop (r, digits a, digits b) }
  | Bool true -> BF FT
  | Bool false -> BF FF
  | Ident x -> BF (FVar (qualify ~owner x))
  | Prefix_relop (r, { pelem = String s; _ }) -> BC (rel_of r.pelem, literal s)
  | Prefix_relop (r, { pelem = Ident x; _ }) when selfv_var x ->
      (* {= version}: the owner's own version, known while parsing, so a
         genuine version constraint on the dependency, not a filter *)
      BC (rel_of r.pelem, selfv)
  | Prefix_relop (_, { pelem = Ident _; _ }) ->
      (* a constraint by any other variable, which we do not read: its only
         occurrence, oui.0.1.0's = opam-version, is a global variable *)
      raise Unread
  | Relop (r, { pelem = Ident x; _ }, { pelem = String s; _ }) when selfv_var x
    ->
      static r.pelem selfv s
  | Relop (r, { pelem = String s; _ }, { pelem = Ident x; _ }) when selfv_var x
    ->
      static r.pelem s selfv
  | Relop (r, { pelem = Ident x; _ }, { pelem = String s; _ }) ->
      BF (FCmp (rel_of r.pelem, qualify ~owner x, literal s))
  | Relop (r, { pelem = String s; _ }, { pelem = Ident x; _ }) ->
      BF (FCmp (rel_flip (rel_of r.pelem), qualify ~owner x, literal s))
  | Relop (r, { pelem = String a; _ }, { pelem = String b; _ }) ->
      static r.pelem a b
  | Pfxop ({ pelem = `Defined; _ }, { pelem = Ident x; _ }) when selfv_var x ->
      BF FT
  | Logop ({ pelem = `And; _ }, a, b) -> BAnd (brace_of a, brace_of b)
  | Logop ({ pelem = `Or; _ }, a, b) -> BOr (brace_of a, brace_of b)
  | Pfxop ({ pelem = `Not; _ }, a) -> BNot (brace_of a)
  | Pfxop ({ pelem = `Defined; _ }, { pelem = Ident x; _ }) ->
      BF (FDef (qualify ~owner x))
  (* a group's or list's elements are conjoined, as opam does in a
     dependency brace (opamFormat.ml:411,420); available: is read by opam's
     filter parser, which refuses more than one, and [single_filter] checks
     it first *)
  | Group { pelem = a :: rest; _ } | List { pelem = a :: rest; _ } ->
      List.fold_left (fun acc v -> BAnd (acc, brace_of v)) (brace_of a) rest
  | _ -> raise Unread

let rec dnf (neg : bool) (b : brace) : (filt list * vc list) list =
  match (b, neg) with
  | BF f, false -> [ ([ f ], []) ]
  | BF f, true -> [ ([ FNot f ], []) ]
  | BC (o, s), false -> [ ([], [ VCmp (o, s) ]) ]
  | BC (o, s), true -> [ ([], [ VCmp (rel_complement o, s) ]) ]
  | BAnd (a, b), false | BOr (a, b), true ->
      List.concat_map
        (fun (fa, ca) ->
          List.map (fun (fb, cb) -> (fa @ fb, ca @ cb)) (dnf neg b))
        (dnf neg a)
  | BOr (a, b), false | BAnd (a, b), true -> dnf neg a @ dnf neg b
  | BNot a, _ -> dnf (not neg) a

and rel_complement = function
  | Ge -> Lt
  | Gt -> Le
  | Le -> Gt
  | Lt -> Ge
  | Eq -> Ne
  | Ne -> Eq

let conj_f = function
  | [] -> FT
  | f :: fs -> List.fold_left (fun a b -> FAnd (a, b)) f fs

let conj_c = function
  | [] -> VTop
  | c :: cs -> List.fold_left (fun a b -> VAnd (a, b)) c cs

(* no empty disjunction: VTop is the empty conjunction's, and nothing here
   stands for the empty set of versions *)
let disj_c c cs = List.fold_left (fun a b -> VOr (a, b)) c cs

(* An atom with a brace formula distributes over the DNF branches only as
   far as their filters differ: opam evaluates a brace's filters and keeps
   one version formula for the atom, so the branches sharing a filter are
   one atom at the union of their versions.  Distributing those too would
   make {(>= "4.12" & < "5.0") | >= "5.3"} alternatives, the range written
   first preferred over the newest version. *)
let atom_of ~reject ~owner ~selfv (n : string) (braces : value list) : off =
  match
    List.fold_left
      (fun acc v -> BAnd (acc, brace_of ~owner ~selfv v))
      (BF FT) braces
  with
  | exception Unread ->
      reject ();
      OAtom (n, FF, VTop)
  | b -> (
      let by_filter =
        List.fold_left
          (fun acc (fs, cs) ->
            if List.mem_assoc fs acc then
              List.map
                (fun (g, (c, css)) ->
                  if g = fs then (g, (c, css @ [ cs ])) else (g, (c, css)))
                acc
            else acc @ [ (fs, (cs, [])) ])
          [] (dnf false b)
      in
      let atoms =
        List.map
          (fun (fs, (c, css)) ->
            OAtom (n, conj_f fs, disj_c (conj_c c) (List.map conj_c css)))
          by_filter
      in
      match atoms with
      | [] -> OAtom (n, FF, VTop)
      | a :: rest -> List.fold_left (fun x y -> OOr (x, y)) a rest)

let rec formula_of ~reject ~owner ~selfv (v : value) : off option =
  match v.pelem with
  | String n -> Some (OAtom (n, FT, VTop))
  | Option ({ pelem = String n; _ }, braces) ->
      Some (atom_of ~reject ~owner ~selfv n braces.pelem)
  | Logop ({ pelem = `And; _ }, a, b) ->
      merge ~reject ~owner ~selfv (fun x y -> OAnd (x, y)) a b
  | Logop ({ pelem = `Or; _ }, a, b) ->
      merge ~reject ~owner ~selfv (fun x y -> OOr (x, y)) a b
  | Group { pelem = [ a ]; _ } -> formula_of ~reject ~owner ~selfv a
  | Group { pelem = l; _ } | List { pelem = l; _ } ->
      List.fold_left
        (fun acc v ->
          match (acc, formula_of ~reject ~owner ~selfv v) with
          | None, x -> x
          | x, None -> x
          | Some x, Some y -> Some (OAnd (x, y)))
        None l
  | _ ->
      reject ();
      None

and merge ~reject ~owner ~selfv mk a b =
  match
    (formula_of ~reject ~owner ~selfv a, formula_of ~reject ~owner ~selfv b)
  with
  | Some x, Some y -> Some (mk x y)
  | Some x, None | None, Some x -> Some x
  | None, None -> None

let rec conflict_atoms ~reject ~owner ~selfv (v : value) :
    (string * (filt * vc)) list =
  match v.pelem with
  | String n -> [ (n, (FT, VTop)) ]
  | Option ({ pelem = String n; _ }, braces) -> (
      match
        List.fold_left
          (fun acc v ->
            BAnd (acc, brace_of ~locals:switch_local_vars ~owner ~selfv v))
          (BF FT) braces.pelem
      with
      | exception Unread ->
          reject ();
          []
      | b ->
          List.map (fun (fs, cs) -> (n, (conj_f fs, conj_c cs))) (dnf false b))
  | Logop (_, a, b) ->
      conflict_atoms ~reject ~owner ~selfv a
      @ conflict_atoms ~reject ~owner ~selfv b
  | Group { pelem = l; _ } | List { pelem = l; _ } ->
      List.concat_map (conflict_atoms ~reject ~owner ~selfv) l
  | _ ->
      reject ();
      []

let depext_entries ~reject ~owner ~selfv (v : value) : (string * filt) list =
  let entry (v : value) =
    match v.pelem with
    | Option ({ pelem = Group { pelem = pkgs; _ }; _ }, braces)
    | Option ({ pelem = List { pelem = pkgs; _ }; _ }, braces) ->
        let gf =
          match
            List.fold_left
              (fun acc v ->
                BAnd (acc, brace_of ~locals:switch_local_vars ~owner ~selfv v))
              (BF FT) braces.pelem
          with
          | exception Unread ->
              reject ();
              FF
          | g -> (
              match dnf false g with
              | [ (fs, []) ] -> conj_f fs
              | _ ->
                  reject ();
                  FF)
        in
        List.filter_map
          (fun (p : value) ->
            match p.pelem with
            | String e -> Some (e, gf)
            | _ ->
                reject ();
                None)
          pkgs
    | Group { pelem = pkgs; _ } | List { pelem = pkgs; _ } ->
        List.filter_map
          (fun (p : value) ->
            match p.pelem with
            | String e -> Some (e, FT)
            | _ ->
                reject ();
                None)
          pkgs
    | String e -> [ (e, FT) ]
    | _ ->
        reject ();
        []
  in
  match v.pelem with
  | List { pelem = l; _ } -> List.concat_map entry l
  | _ -> entry v

let class_names ~reject (v : value) : string list =
  match v.pelem with
  | String c -> [ c ]
  | List { pelem = l; _ } ->
      List.filter_map
        (fun (x : value) ->
          match x.pelem with
          | String c -> Some c
          | _ ->
              reject ();
              None)
        l
  | _ ->
      reject ();
      []

(* opam takes only the ident form, and ignores whole a field it cannot
   read (OpamFormat.I.show_errors) *)
let flag_names ~reject (v : value) : string list =
  let l = match v.pelem with List { pelem = l; _ } -> l | _ -> [ v ] in
  let idents =
    List.filter_map
      (fun x -> match x.pelem with Ident f -> Some f | _ -> None)
      l
  in
  if List.length idents = List.length l then idents
  else (
    reject ();
    [])

(* a tags: entry flags:<f> is flag <f> too (opamFile.ml flag_of_tag) *)
let tag_flags (v : value) : string list =
  let l = match v.pelem with List { pelem = l; _ } -> l | _ -> [ v ] in
  List.filter_map
    (fun x ->
      match x.pelem with
      | String t when String.starts_with ~prefix:"flags:" t ->
          Some (String.sub t 6 (String.length t - 6))
      | _ -> None)
    l

(* what OpamFormat.V.filter parses: one expression, with no group of other
   than one element anywhere in it.  A field it refuses is ignored, which
   for available: leaves the package available *)
let single_filter (v : value) : bool =
  let rec ok (v : value) =
    match v.pelem with
    | Bool _ | String _ | Int _ | Ident _ -> true
    | Group { pelem = [ f ]; _ } -> ok f
    | Relop (_, e, f) | Logop (_, e, f) -> ok e && ok f
    | Pfxop (_, e) -> ok e
    | _ -> false
  in
  match v.pelem with
  | List { pelem = []; _ } -> true
  | List { pelem = [ f ]; _ } -> ok f
  | List _ -> false
  | _ -> ok v

let pindep_entries ~reject (v : value) : ((string * string) * string) list =
  let entry (v : value) =
    match v.pelem with
    | List { pelem = [ { pelem = String nv; _ }; { pelem = String u; _ } ]; _ }
      -> (
        match String.index_opt nv '.' with
        | Some i ->
            [
              ( ( String.sub nv 0 i,
                  String.sub nv (i + 1) (String.length nv - i - 1) ),
                u );
            ]
        | None ->
            reject ();
            [])
    | _ ->
        reject ();
        []
  in
  match v.pelem with
  | List { pelem = l; _ } -> List.concat_map entry l
  | _ -> entry v

(* An unhandled construct is counted and its enclosing atom dropped, which
   can admit a selection opam rejects; an unhandled available: makes the
   package unavailable instead. *)
let parse_file ~reject ~name ~version path : pkg_meta =
  let file = OpamParser.FullPos.file path in
  let owner = name in
  let selfv = version in
  let flags = ref [] in
  let meta = ref empty_meta in
  List.iter
    (fun (it : opamfile_item) ->
      match it.pelem with
      | Variable ({ pelem = "depends"; _ }, v) ->
          meta := { !meta with depends = formula_of ~reject ~owner ~selfv v }
      | Variable ({ pelem = "conflicts"; _ }, v) ->
          meta :=
            { !meta with conflicts = conflict_atoms ~reject ~owner ~selfv v }
      | Variable ({ pelem = "conflict-class"; _ }, v) ->
          meta := { !meta with classes = class_names ~reject v }
      | Variable ({ pelem = "available"; _ }, v) when not (single_filter v) ->
          reject ()
      | Variable ({ pelem = "available"; _ }, v) ->
          meta :=
            {
              !meta with
              available =
                (match dnf false (brace_of ~owner ~selfv v) with
                | exception Unread ->
                    reject ();
                    FF
                | [ (fs, []) ] -> conj_f fs
                | branches -> (
                    match List.filter (fun (_, cs) -> cs = []) branches with
                    | [] ->
                        reject ();
                        FF
                    | l ->
                        List.fold_left
                          (fun a (fs, _) -> FOr (a, conj_f fs))
                          FF l));
            }
      | Variable ({ pelem = "depexts"; _ }, v) ->
          meta :=
            { !meta with depexts = depext_entries ~reject ~owner ~selfv v }
      | Variable ({ pelem = "pin-depends"; _ }, v) ->
          meta := { !meta with pindeps = pindep_entries ~reject v }
      | Variable ({ pelem = "flags"; _ }, v) ->
          flags := flag_names ~reject v @ !flags
      | Variable ({ pelem = "tags"; _ }, v) -> flags := tag_flags v @ !flags
      | _ -> ())
    file.file_contents;
  {
    !meta with
    avoid_version = List.mem "avoid-version" !flags;
    deprecated = List.mem "deprecated" !flags;
  }
