module E = Pac
module S = Pac_common.Ot.Str
module Core = Pac_common.Core

let r2c = Pac_common.Ot.r2c

module type EXAMPLE = sig
  type name
  type version

  val compare_name : name -> name -> E.comparison
  val compare_version : version -> version -> E.comparison
  val pp_name : Format.formatter -> name -> unit
  val pp_version : Format.formatter -> version -> unit
  val root : name * version
  val versions : name -> version list
  val dependees : name * version -> (name * version list) list

  (* the global reduction, as the definition gives it *)
  val real : (name * version) list
  val deps : ((name * version) * (name * version list)) list
  val decode : (name * version) list -> unit
end

(* The locality theorems hold only of packages versions answered. *)
let unasked () = invalid_arg "dependees of a version no lookup answers"
let str = Format.pp_print_string
let set l = "{" ^ String.concat ", " l ^ "}"
let edges vels dels ds = List.map (fun (m, vs) -> (m, vels vs)) (dels ds)
let rel vels dels d = List.map (fun (p, (m, vs)) -> (p, (m, vels vs))) (dels d)

let packages title l =
  Printf.printf "%s (%d):\n" title (List.length l);
  List.iter (fun s -> Printf.printf "  %s\n" s) (List.sort compare l)

let pkgs l = packages "packages" (List.map (fun (n, v) -> n ^ " " ^ v) l)

let parents l =
  packages "parents"
    (List.map
       (fun ((n, v), (m, u)) -> Printf.sprintf "%s %s <- %s %s" n v m u)
       l)

module Run (X : EXAMPLE) = struct
  module PG =
    Pubgrub.Make
      (struct
        type t = X.name

        let compare a b = r2c (X.compare_name a b)
        let pp = X.pp_name
      end)
      (struct
        type t = X.version

        let compare a b = r2c (X.compare_version a b)
        let pp = X.pp_version
      end)

  let pkg (n, v) = Format.asprintf "%a %a" X.pp_name n X.pp_version v

  let edge (p, (m, vs)) =
    Format.asprintf "%s -> %a %s" (pkg p) X.pp_name m
      (set (List.map (Format.asprintf "%a" X.pp_version) vs))

  let only title (a : _ Core.t) (b : _ Core.t) =
    let show f l l' =
      List.iter
        (fun x ->
          if not (List.mem x l') then Printf.printf "%s only: %s\n" title (f x))
        l
    in
    show pkg a.packages b.packages;
    show edge a.edges b.edges

  (* [walked] prints the core the lookups reach from the root, and of the
     global reduction only its size, where the whole would bury the check
     and the answer *)
  let run ~walked =
    let whole = { Core.packages = X.real; edges = X.deps } in
    let at k l =
      List.filter_map (fun (j, x) -> if j = k then Some x else None) l
    in
    let reach =
      Core.walk
        ~versions:(fun n -> at n whole.packages)
        ~dependees:(fun p -> at p whole.edges)
        [ fst X.root ]
    in
    let lookups =
      Core.walk ~versions:X.versions ~dependees:X.dependees [ fst X.root ]
    in
    if walked then begin
      Printf.printf "global: %d packages, %d edges\n"
        (List.length (List.sort_uniq compare (List.map pkg X.real)))
        (List.length (List.sort_uniq compare (List.map edge X.deps)));
      Core.print ~pp_name:X.pp_name ~pp_version:X.pp_version lookups
    end
    else Core.print ~pp_name:X.pp_name ~pp_version:X.pp_version whole;
    if lookups = reach then
      print_endline "lookups agree with the global reduction from the root"
    else begin
      only "lookups" lookups reach;
      only "global" reach lookups;
      exit 1
    end;
    match
      PG.solve ~vers:X.versions
        ~deps:(fun n v ->
          List.map
            (fun (m, vs) -> (m, PG.Ranges.of_list vs))
            (X.dependees (n, v)))
        [ (fst X.root, PG.Ranges.of_list [ snd X.root ]) ]
    with
    | Ok sol -> X.decode sol
    | Error inc -> Format.printf "%a@." PG.explain_incompatibility inc
end

module Conflict_class = struct
  module M = E.ConflictClass (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = R.ReducedN_OT.compare
  let compare_version = R.ReducedV_OT.compare

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.Class k -> Format.fprintf f "<%s>" k

  let pp_version f = function
    | R.ReducedV.Orig v -> str f v
    | R.ReducedV.OfName n -> str f n

  let vs l = M.VSet.ofList l

  let r =
    M.PackageSet.ofList
      [ ("A", "1"); ("B", "1"); ("B", "2"); ("C", "1"); ("D", "1") ]

  let d =
    M.Source.DependencyRel.ofList
      [ (("A", "1"), ("B", vs [ "1"; "2" ])); (("A", "1"), ("C", vs [ "1" ])) ]

  let om =
    M.ConflictClassRel.ofList
      [ (("B", "1"), "k"); (("C", "1"), "k"); (("D", "1"), "k") ]

  let i =
    { M.inst_real = r; inst_deps = d; inst_cls = om; inst_root = ("A", "1") }

  let root = R.embedPkg i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig m ->
          R.Reduced.versions (R.reduceReal (L.nameSubInst i m)) n
      | R.ReducedN.Class k ->
          R.Reduced.versions (R.reduceReal (L.classSubInst i k)) n)

  let dependees = function
    | (R.ReducedN.Orig n, R.ReducedV.Orig v) as p ->
        edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
          (R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (n, v))) p)
    | R.ReducedN.Class _, _ -> []
    | R.ReducedN.Orig _, R.ReducedV.OfName _ -> unasked ()

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    pkgs
      (M.PackageSet.elements
         (R.conflictClassResolution (R.Reduced.PackageSet.ofList s)))
end

module Conflict = struct
  module M = E.Conflict (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = string
  type version = R.ReducedV.t

  let compare_name = S.compare
  let compare_version = R.ReducedV_OT.compare
  let pp_name = str

  let pp_version f = function
    | R.ReducedV.Orig v -> str f v
    | R.ReducedV.Bot -> str f "⊥"

  let r = M.PackageSet.ofList [ ("A", "1"); ("B", "1"); ("B", "2") ]
  let d = M.Source.DependencyRel.empty
  let g = M.ConflictRel.ofList [ (("A", "1"), ("B", M.VSet.ofList [ "2" ])) ]

  let i =
    { M.inst_real = r; inst_deps = d; inst_conf = g; inst_root = ("A", "1") }

  let root = R.embedPkg i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (R.Reduced.VSet.add R.ReducedV.Bot
         (R.embedVS (M.Source.versions (L.PackageSetFibred.tailFibre r n) n)))

  let dependees = function
    | (n, R.ReducedV.Orig v) as p ->
        edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
          (R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (n, v))) p)
    | _, R.ReducedV.Bot -> []

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    pkgs
      (M.PackageSet.elements
         (R.conflictResolution (R.Reduced.PackageSet.ofList s)))
end

module Concurrent = struct
  module M = E.Concurrent (S) (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = R.ReducedN_OT.compare
  let compare_version = R.ReducedV_OT.compare

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.Granular (n, w) -> Format.fprintf f "<%s,%s>" n w
    | R.ReducedN.Intermediate (n, v, m) -> Format.fprintf f "<%s,%s,%s>" n v m

  let pp_version f = function R.ReducedV.Orig v | R.ReducedV.Gran v -> str f v
  let g v = List.hd (String.split_on_char '.' v)
  let vs l = M.VSet.ofList l

  let r =
    M.PackageSet.ofList
      [
        ("A", "1.0.0");
        ("B", "1.0.0");
        ("C", "1.0.0");
        ("D", "1.0.0");
        ("D", "2.0.0");
        ("D", "2.0.1");
        ("D", "3.0.0");
      ]

  let d =
    M.Source.DependencyRel.ofList
      [
        (("A", "1.0.0"), ("B", vs [ "1.0.0" ]));
        (("A", "1.0.0"), ("C", vs [ "1.0.0" ]));
        (("B", "1.0.0"), ("D", vs [ "1.0.0"; "2.0.0"; "2.0.1" ]));
        (("C", "1.0.0"), ("D", vs [ "2.0.0"; "2.0.1"; "3.0.0" ]));
      ]

  (* reduce reduces the merged instance. *)
  let i =
    M.Merge.merge
      {
        M.inst_real = r;
        inst_deps = d;
        inst_gran = g;
        inst_root = ("A", "1.0.0");
      }

  let root = R.embedPkg g i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.VSet.empty
      | R.ReducedN.Granular (m, w) ->
          R.Reduced.versions (R.reduceReal (L.granularSubInst i m w)) n
      | R.ReducedN.Intermediate (m, v, o) ->
          R.Reduced.versions (R.reduceReal (L.intermediateSubInst i m v o)) n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.ReducedN.Orig _, _ -> R.Reduced.DependeeSet.empty
      | R.ReducedN.Granular (n, _), R.ReducedV.Orig v ->
          R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (n, v))) p
      | R.ReducedN.Intermediate (n, v, m), R.ReducedV.Gran _ ->
          R.Reduced.dependees (R.reduceDeps (L.intermediateSubInst i n v m)) p
      | R.ReducedN.Granular _, R.ReducedV.Gran _
      | R.ReducedN.Intermediate _, R.ReducedV.Orig _ ->
          R.Reduced.DependeeSet.empty)

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.concurrentResolution g s));
    parents (M.ParentRel.elements (R.parents i s))
end

module Peer = struct
  module M = E.PeerDependency (S) (S) (S)
  module R = M.Reduction
  module L = R.Locality
  module CR = M.Concurrent.Reduction

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = CR.ReducedN_OT.compare
  let compare_version = CR.ReducedV_OT.compare
  let pp_name = Concurrent.pp_name
  let pp_version = Concurrent.pp_version
  let g v = v
  let vs l = M.VSet.ofList l

  let r =
    M.PackageSet.ofList
      [ ("A", "1"); ("B", "1"); ("C", "1"); ("C", "2"); ("C", "3") ]

  let d =
    M.Source.DependencyRel.ofList
      [ (("A", "1"), ("B", vs [ "1" ])); (("A", "1"), ("C", vs [ "2"; "3" ])) ]

  let th = M.PeerDependencyRel.ofList [ (("B", "1"), ("C", vs [ "1"; "2" ])) ]

  let i =
    {
      M.inst_real = r;
      inst_deps = d;
      inst_peers = th;
      inst_gran = g;
      inst_root = ("A", "1");
    }

  let root = CR.embedPkg g i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.VSet.empty
      | R.ReducedN.Granular (m, w) ->
          R.Reduced.versions (R.reduceReal (L.granularSubInst i m w)) n
      | R.ReducedN.Intermediate (m, v, o) ->
          R.Reduced.versions
            (R.reduceReal (L.intermediateSubInst i (m, v) o))
            n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.ReducedN.Orig _, _ -> R.Reduced.DependeeSet.empty
      | R.ReducedN.Granular (n, _), R.ReducedV.Orig v ->
          R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (n, v))) p
      | R.ReducedN.Intermediate (n, v, o), R.ReducedV.Orig u ->
          R.Reduced.dependees
            (R.reduceDeps (L.intermediatePkgSubInst i (n, v) (o, u)))
            p
      | R.ReducedN.Intermediate _, R.ReducedV.Gran _ ->
          R.Reduced.DependeeSet.empty
      | R.ReducedN.Granular _, R.ReducedV.Gran _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (CR.concurrentResolution g s));
    parents (M.ParentRel.elements (R.parents i s))
end

module Visibility = struct
  module M = E.Visibility (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = string

  let compare_name = R.ReducedN_OT.compare
  let compare_version = S.compare

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.Occurrence (n, (m, u)) -> Format.fprintf f "<%s,(%s,%s)>" n m u
    | R.ReducedN.Intermediate (n, v, m, (o, u)) ->
        Format.fprintf f "<%s,%s,%s,(%s,%s)>" n v m o u
    | R.ReducedN.Agreement (n, v, m) -> Format.fprintf f "<%s,%s,%s>" n v m

  let pp_version = str
  let vs l = M.VSet.ofList l

  let r =
    M.PackageSet.ofList
      [ ("A", "1"); ("B", "1"); ("C", "1"); ("C", "2"); ("D", "1"); ("E", "1") ]

  let d =
    M.Source.DependencyRel.ofList
      [
        (("A", "1"), ("B", vs [ "1" ]));
        (("A", "1"), ("C", vs [ "1"; "2" ]));
        (("A", "1"), ("D", vs [ "1" ]));
        (("B", "1"), ("C", vs [ "1" ]));
        (("D", "1"), ("C", vs [ "2" ]));
        (("D", "1"), ("E", vs [ "1" ]));
      ]

  let pub =
    M.PublicDependencyRel.ofList
      [
        (("A", "1"), "B");
        (("A", "1"), "C");
        (("A", "1"), "D");
        (("B", "1"), "C");
        (("D", "1"), "E");
      ]

  let i =
    { M.inst_real = r; inst_deps = d; inst_pub = pub; inst_root = ("A", "1") }

  let root = R.embedRoot i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.VSet.empty
      | R.ReducedN.Occurrence (m, _) -> R.embedVS (M.Source.versions r m)
      | R.ReducedN.Intermediate (m, v, o, _) ->
          R.embedVS (L.depRange d (m, v) o)
      | R.ReducedN.Agreement (m, v, o) ->
          R.Reduced.versions (R.reduceReal (L.agreementSubInst i m v o)) n)

  let dependees ((n, v) as p) =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.DependeeSet.empty
      | R.ReducedN.Occurrence (m, q) ->
          R.Reduced.dependees
            (R.reduceDeps (L.occurrencePkgSubInst i (m, v) q))
            p
      | R.ReducedN.Intermediate (m, u, _, q) ->
          R.Reduced.dependees
            (R.reduceDeps (L.intermediatePkgSubInst i (m, u) q))
            p
      | R.ReducedN.Agreement _ -> R.Reduced.DependeeSet.empty)

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.visibilityResolution i s));
    parents (M.ParentRel.elements (R.parents i s))
end

module Features = struct
  module M = E.Feature (S) (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = string

  let compare_name = R.ReducedN_OT.compare
  let compare_version = S.compare

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.FeaturePackage (n, x) -> Format.fprintf f "<%s,%s>" n x

  let pp_version = str
  let dep n v fs = (n, (M.VSet.ofList v, M.FSet.ofList fs))

  let r =
    M.PackageSet.ofList
      [ ("A", "1"); ("B", "1"); ("C", "1"); ("D", "1"); ("E", "1"); ("F", "1") ]

  let sup = M.SupportRel.ofList [ (("D", "1"), "α"); (("D", "1"), "β") ]

  let df =
    M.ParameterisedDependencyRel.ofList
      [
        (("A", "1"), dep "B" [ "1" ] []);
        (("A", "1"), dep "C" [ "1" ] []);
        (("B", "1"), dep "D" [ "1" ] [ "α"; "β" ]);
        (("C", "1"), dep "D" [ "1" ] [ "β" ]);
      ]

  let da =
    M.AdditionalDependencyRel.ofList
      [
        ((("D", "1"), "α"), dep "E" [ "1" ] []);
        ((("D", "1"), "β"), dep "F" [ "1" ] []);
      ]

  (* reduce reduces the merged instance. *)
  let i =
    M.Merge.merge
      {
        M.inst_real = r;
        inst_support = sup;
        inst_depsF = df;
        inst_depsA = da;
        inst_root = ("A", "1");
      }

  let root = R.embedPkg i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig m ->
          R.Reduced.versions (R.reduceReal (L.nameSubInst i m)) n
      | R.ReducedN.FeaturePackage (m, x) ->
          R.Reduced.versions (R.reduceReal (L.featureNameSubInst i m x)) n)

  let dependees ((n, v) as p) =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match n with
      | R.ReducedN.Orig m ->
          R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (m, v))) p
      | R.ReducedN.FeaturePackage (m, x) ->
          R.Reduced.dependees (R.reduceDeps (L.featurePkgSubInst i (m, v) x)) p)

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    packages "packages"
      (List.map
         (fun ((n, v), fs) ->
           Printf.sprintf "%s %s %s" n v (set (M.FSet.elements fs)))
         (M.FeaturedSet.elements
            (R.featureResolution (R.Reduced.PackageSet.ofList s))))
end

let spine form fs = "<" ^ String.concat " ∨ " (List.map form fs) ^ ">"

module Package_formula = struct
  module M = E.PackageFormula (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = R.ReducedN_OT.compare
  let compare_version = R.ReducedV_OT.compare

  let rec form = function
    | M.FAtom (n, vs) -> Printf.sprintf "(%s,%s)" n (set (M.VSet.elements vs))
    | M.FConj (a, b) -> Printf.sprintf "(%s ∧ %s)" (form a) (form b)
    | M.FDisj (a, b) -> Printf.sprintf "(%s ∨ %s)" (form a) (form b)
    | M.FNeg a -> "¬" ^ form a

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.Disjunct fs -> str f (spine form fs)

  let pp_version f = function
    | R.ReducedV.Orig v -> str f v
    | R.ReducedV.Idx i -> Format.pp_print_int f (Pac_common.Ot.nat_int i)
    | R.ReducedV.Bot -> str f "⊥"

  let dep n vs = M.FAtom (n, M.VSet.ofList vs)
  let r = M.PackageSet.ofList [ ("A", "1"); ("B", "1"); ("B", "2"); ("C", "1") ]

  let d =
    M.DependencyRel.ofList
      [
        ( ("A", "1"),
          M.FDisj
            ( M.FConj (dep "B" [ "2" ], dep "C" [ "1" ]),
              M.FConj (dep "B" [ "1" ], M.FNeg (dep "C" [ "1" ])) ) );
      ]

  let i = { M.inst_real = r; inst_deps = d; inst_root = ("A", "1") }
  let root = R.embedPkg i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig m ->
          R.Reduced.VSet.add R.ReducedV.Bot
            (R.embedVS (M.Source.versions (L.PackageSetFibred.tailFibre r m) m))
      | R.ReducedN.Disjunct fs ->
          R.idxSet (Pac_common.Ot.int_nat (List.length fs)))

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.ReducedN.Orig m, R.ReducedV.Orig v ->
          R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (m, v))) p
      | R.ReducedN.Orig _, R.ReducedV.Bot -> R.Reduced.DependeeSet.empty
      | R.ReducedN.Disjunct fs, i -> (
          match L.disjAlt fs i with
          | Some g -> R.Reduced.dependees (R.encode (M.Source.versions r) p g) p
          | None -> R.Reduced.DependeeSet.empty)
      | R.ReducedN.Orig _, R.ReducedV.Idx _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    pkgs
      (M.PackageSet.elements
         (R.packageFormulaResolution (R.Reduced.PackageSet.ofList s)))
end

module Variable_formula = struct
  module X = struct
    include S

    let enum = [ "os" ]
  end

  module Y = struct
    include S

    let y0 = "linux"
  end

  module M = E.VariableFormula (S) (S) (X) (Y)
  module PF = M.FormulaCalculus
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = PF.Reduction.ReducedN_OT.compare
  let compare_version = PF.Reduction.ReducedV_OT.compare
  let nx = function E.Inl n -> n | E.Inr x -> "<" ^ x ^ ">"
  let vy = function E.Inl s | E.Inr s -> s

  let rec form = function
    | PF.FAtom (n, vs) ->
        Printf.sprintf "(%s,%s)" (nx n)
          (set (List.map vy (PF.VSet.elements vs)))
    | PF.FConj (a, b) -> Printf.sprintf "(%s ∧ %s)" (form a) (form b)
    | PF.FDisj (a, b) -> Printf.sprintf "(%s ∨ %s)" (form a) (form b)
    | PF.FNeg a -> "¬" ^ form a

  let pp_name f = function
    | R.ReducedN.Orig n -> str f (nx n)
    | R.ReducedN.Disjunct fs -> str f (spine form fs)

  let pp_version f = function
    | R.ReducedV.Orig v -> str f (vy v)
    | R.ReducedV.Idx i -> Format.pp_print_int f (Pac_common.Ot.nat_int i)
    | R.ReducedV.Bot -> str f "⊥"

  let yx x = M.YSet.ofList (if x = "os" then [ "linux"; "macos" ] else [])
  let r = M.PackageSet.ofList [ ("A", "1"); ("B", "1") ]

  let d =
    M.DependencyRel.ofList
      [
        ( ("A", "1"),
          M.FDisj
            ( M.FNeg (M.FVarCmp ("os", E.OpEq, "linux")),
              M.FAtom ("B", M.VSet.ofList [ "1" ]) ) );
      ]

  let i =
    { M.inst_real = r; inst_deps = d; inst_dom = yx; inst_root = ("A", "1") }

  let root = R.embedPkg i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig (E.Inl m) ->
          R.Reduced.VSet.add R.ReducedV.Bot
            (R.embedVS (M.Source.versions (L.PackageSetFibred.tailFibre r m) m))
      | R.ReducedN.Orig (E.Inr x) ->
          R.Reduced.versions (R.reduceReal (L.varSubInst i x)) n
      | R.ReducedN.Disjunct fs ->
          PF.Reduction.idxSet (Pac_common.Ot.int_nat (List.length fs)))

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.ReducedN.Orig (E.Inl m), R.ReducedV.Orig (E.Inl v) ->
          R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (m, v))) p
      | R.ReducedN.Orig (E.Inl _), R.ReducedV.Bot | R.ReducedN.Orig (E.Inr _), _
        ->
          R.Reduced.DependeeSet.empty
      | R.ReducedN.Disjunct fs, i -> (
          match PF.Reduction.Locality.disjAlt fs i with
          | Some g ->
              R.Reduced.dependees
                (PF.Reduction.encode
                   (R.liftOracle yx (M.Source.versions r))
                   p g)
                p
          | None -> R.Reduced.DependeeSet.empty)
      | R.ReducedN.Orig (E.Inl _), _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.variableFormulaResolution s));
    Printf.printf "assignment: os = %s\n" (R.assignment yx s "os")
end

module Virtual = struct
  module M = E.Virtual (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = R.ReducedN_OT.compare
  let compare_version = R.ReducedV_OT.compare

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.Selector (n, vs) ->
        Format.fprintf f "<%s,{%s}>" n
          (String.concat ", " (M.VSet.elements vs))

  let pp_version f = function
    | R.ReducedV.Orig v -> str f v
    | R.ReducedV.Provider (m, w, M.VTVal v) ->
        Format.fprintf f "<%s,%s,%s>" m w v
    | R.ReducedV.Provider (m, w, M.VTTop) -> Format.fprintf f "<%s,%s,⊤>" m w

  let vs l = M.VSet.ofList l

  let r =
    M.PackageSet.ofList
      [ ("A", "1"); ("B", "1"); ("C", "1"); ("E", "1"); ("F", "1") ]

  let d =
    M.Source.DependencyRel.ofList
      [ (("A", "1"), ("D", vs [ "1" ])); (("A", "1"), ("E", vs [ "1" ])) ]

  let pi =
    M.ProvidesRel.ofList
      [
        (("B", "1"), ("D", M.VTVal "1"));
        (("C", "1"), ("D", M.VTVal "1"));
        (("F", "1"), ("E", M.VTVal "1"));
      ]

  let i =
    { M.inst_real = r; inst_deps = d; inst_prov = pi; inst_root = ("A", "1") }

  let root = R.embedPkg i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig m ->
          R.Reduced.versions (R.reduceReal (L.nameSubInst i m)) n
      | R.ReducedN.Selector (m, ms) ->
          R.Reduced.versions (R.reduceReal (L.selectorSubInst i m ms)) n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.ReducedN.Orig n, R.ReducedV.Orig v ->
          R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (n, v))) p
      | R.ReducedN.Selector (m, ms), _ ->
          R.Reduced.dependees (R.reduceDeps (L.selectorSubInst i m ms)) p
      | R.ReducedN.Orig _, R.ReducedV.Provider _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.virtualResolution s))
end

module Concurrent_features = struct
  module M = E.ConcurrentFeature (S) (S) (S) (S)
  module F = M.Feature
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = string

  let compare_name = R.ReducedN_OT.compare
  let compare_version = S.compare

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.GranularOrig (n, w) -> Format.fprintf f "<%s,%s>" n w
    | R.ReducedN.GranularFeaturePackage (n, x, w) ->
        Format.fprintf f "<<%s,%s>,%s>" n x w
    | R.ReducedN.Intermediate (n, v, m) -> Format.fprintf f "<%s,%s,%s>" n v m
    | R.ReducedN.IntermediateF (n, v, m, x) ->
        Format.fprintf f "<%s,%s,%s,%s>" n v m x
    | R.ReducedN.IntermediateA (n, v, x, m, y) ->
        Format.fprintf f "<%s,%s,%s,%s,%s>" n v x m y

  let pp_version = str
  let g v = v
  let dep n v fs = (n, (M.VSet.ofList v, F.FSet.ofList fs))

  let r =
    M.PackageSet.ofList
      [
        ("A", "1");
        ("B", "1");
        ("C", "1");
        ("D", "1");
        ("D", "2");
        ("D", "3");
        ("F", "1");
      ]

  let sup =
    F.SupportRel.ofList
      [
        (("D", "1"), "α");
        (("D", "2"), "α");
        (("D", "1"), "β");
        (("D", "2"), "β");
        (("D", "3"), "β");
        (("F", "1"), "γ");
        (("F", "1"), "δ");
      ]

  let df =
    F.ParameterisedDependencyRel.ofList
      [
        (("A", "1"), dep "B" [ "1" ] []);
        (("A", "1"), dep "C" [ "1" ] []);
        (("B", "1"), dep "D" [ "1"; "2" ] [ "α" ]);
        (("C", "1"), dep "D" [ "2"; "3" ] [ "β" ]);
      ]

  let da =
    F.AdditionalDependencyRel.ofList
      [
        ((("D", "1"), "α"), dep "F" [ "1" ] [ "γ" ]);
        ((("D", "1"), "β"), dep "F" [ "1" ] [ "δ" ]);
      ]

  let i =
    {
      M.inst_real = r;
      inst_support = sup;
      inst_depsF = df;
      inst_depsA = da;
      inst_gran = g;
      inst_root = ("A", "1");
    }

  let root = R.embedOrigPkg g i.M.inst_root

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.VSet.empty
      | R.ReducedN.GranularOrig (m, w) ->
          R.Reduced.versions (R.reduceReal (L.nameSubInst i m w)) n
      | R.ReducedN.GranularFeaturePackage (m, x, w) ->
          R.Reduced.versions (R.reduceReal (L.featureNameSubInst i m x w)) n
      | R.ReducedN.Intermediate (m, u, o) ->
          R.Reduced.versions (R.reduceReal (L.intermediateSubInst i (m, u) o)) n
      | R.ReducedN.IntermediateF (m, u, o, _) ->
          R.Reduced.versions
            (R.reduceReal (L.intermediateFSubInst i (m, u) o))
            n
      | R.ReducedN.IntermediateA (m, u, x, o, _) ->
          R.Reduced.versions
            (R.reduceReal (L.intermediateASubInst i (m, u) x o))
            n)

  let dependees ((n, v) as p) =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.DependeeSet.empty
      | R.ReducedN.GranularOrig (m, _) ->
          R.Reduced.dependees (R.reduceDeps (L.pkgSubInst i (m, v))) p
      | R.ReducedN.GranularFeaturePackage (m, x, _) ->
          R.Reduced.dependees (R.reduceDeps (L.featurePkgSubInst i (m, v) x)) p
      | R.ReducedN.Intermediate (m, u, o) ->
          R.Reduced.dependees
            (R.reduceDeps (L.intermediateSubInst i (m, u) o))
            p
      | R.ReducedN.IntermediateF (m, u, o, _) ->
          R.Reduced.dependees
            (R.reduceDeps (L.intermediateFSubInst i (m, u) o))
            p
      | R.ReducedN.IntermediateA (m, u, x, o, _) ->
          R.Reduced.dependees
            (R.reduceDeps (L.intermediateASubInst i (m, u) x o))
            p)

  let real = R.Reduced.PackageSet.elements (R.reduceReal i)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    packages "packages"
      (List.map
         (fun ((n, v), fs) ->
           Printf.sprintf "%s %s %s" n v (set (F.FSet.elements fs)))
         (F.FeaturedSet.elements (R.concurrentFeatureResolution i s)));
    parents (M.ParentRel.elements (R.parents i s))
end

module Placement = struct
  module M = E.Placement (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = R.ReducedN_OT.compare
  let compare_version = R.ReducedV_OT.compare

  (* a path is stored deepest name first *)
  let path = function [] -> "ε" | l -> String.concat "/" (List.rev l)

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.Root _ -> str f "<ε>"
    | R.ReducedN.Location (l, a) -> Format.fprintf f "<%s,%s>" (path l) a
    | R.ReducedN.Walk (l, a) -> Format.fprintf f "<%s⇑%s>" (path l) a

  let pp_version f = function
    | R.ReducedV.Occupant v -> str f v
    | R.ReducedV.Found (l, v) -> Format.fprintf f "(%s,%s)" (path l) v
    | R.ReducedV.Bot -> str f "⊥"

  let vs l = M.VSet.ofList l
  let d = Pac_common.Ot.int_nat 2

  let i =
    {
      M.inst_real =
        M.PackageSet.ofList [ ("A", "1"); ("B", "1"); ("C", "1"); ("C", "2") ];
      inst_deps =
        M.Source.DependencyRel.ofList
          [
            (("R", "1"), ("A", vs [ "1" ]));
            (("R", "1"), ("B", vs [ "1" ]));
            (("A", "1"), ("C", vs [ "1" ]));
            (("B", "1"), ("A", vs [ "1" ]));
            (("B", "1"), ("C", vs [ "2" ]));
          ];
      inst_peers =
        M.Source.DependencyRel.ofList [ (("C", "2"), ("A", vs [ "1" ])) ];
      inst_optDeps = M.Source.DependencyRel.empty;
      inst_optPeers = M.Source.DependencyRel.empty;
      inst_root = ("R", "1");
    }

  let root = R.rootPkg i

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.VSet.empty
      | R.ReducedN.Root _ ->
          R.Reduced.VSet.singleton (R.ReducedV.Occupant (snd i.M.inst_root))
      | R.ReducedN.Location (_, a) | R.ReducedN.Walk (_, a) ->
          R.versions (L.nameSubInst i a) d n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.ReducedN.Orig _, _ -> R.Reduced.DependeeSet.empty
      | R.ReducedN.Root _, _ ->
          R.dependees (L.occupantSubInst i i.M.inst_root) p
      | R.ReducedN.Location (_, a), R.ReducedV.Occupant v ->
          R.dependees (L.occupantSubInst i (a, v)) p
      | R.ReducedN.Location _, _ -> R.Reduced.DependeeSet.empty
      | R.ReducedN.Walk (l, a), w -> R.walkDeps l a w)

  let real = R.Reduced.PackageSet.elements (R.reduceReal i d)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps i d)

  let decode s =
    packages "layout"
      (List.map
         (fun (l, (a, v)) -> path (a :: l) ^ " " ^ v)
         (M.LayoutRel.elements
            (M.reachable i
               (R.placementResolution (R.Reduced.PackageSet.ofList s)))))
end

module Npm_placement = struct
  module M =
    E.NpmPlacement (S) (S)
      (struct
        let isPre _ = false
        let sameCore = String.equal
      end)

  module R = M.Placement.Reduction
  module L = M.Reduction.Locality

  type name = R.ReducedN.t
  type version = R.ReducedV.t

  let compare_name = R.ReducedN_OT.compare
  let compare_version = R.ReducedV_OT.compare
  let path = function [] -> "ε" | l -> String.concat "/" (List.rev l)

  let pp_name f = function
    | R.ReducedN.Orig n -> str f n
    | R.ReducedN.Root _ -> str f "<ε>"
    | R.ReducedN.Location (l, a) -> Format.fprintf f "<%s,%s>" (path l) a
    | R.ReducedN.Walk (l, a) -> Format.fprintf f "<%s⇑%s>" (path l) a

  let occ = function
    | M.Occupant.Proj -> "R"
    | M.Occupant.Reg (m, v) -> m ^ "@" ^ v

  let pp_version f = function
    | R.ReducedV.Occupant x -> str f (occ x)
    | R.ReducedV.Found (l, x) -> Format.fprintf f "(%s,%s)" (path l) (occ x)
    | R.ReducedV.Bot -> str f "⊥"

  let d = Pac_common.Ot.int_nat 1
  let eq v = [ [ M.COp (E.OpEq, v) ] ]

  let dep dir name v =
    {
      M.d_dir = dir;
      d_name = name;
      d_range = eq v;
      d_dev = false;
      d_optional = false;
    }

  let repo = [ ("a", "1"); ("b", "1"); ("b", "2") ]

  let i =
    {
      M.inst_real = M.RealPackageSet.ofList repo;
      inst_deps = [ (("a", "1"), dep "b" "b" "2") ];
      inst_peers = [];
      inst_ovr = [];
      inst_root = "R";
      inst_rootDeps = [ dep "x" "b" "1"; dep "a" "a" "1" ];
      inst_rootPeers = [];
    }

  let root = R.rootPkg (M.Reduction.tr i)

  (* the lookups read sub-instances, as the npm driver builds them: an
     occupant's edges off its manifest alone, an edge's accepted set off
     the repository at the package it names, and a key's versions off the
     packages the edges alias to it *)
  let only ns =
    M.RealPackageSet.ofList (List.filter (fun (m, _) -> List.mem m ns) repo)

  let bare =
    {
      i with
      M.inst_real = M.RealPackageSet.empty;
      inst_deps = [];
      inst_rootDeps = [];
    }

  let occ_inst = function
    | M.Occupant.Proj -> { bare with M.inst_rootDeps = i.M.inst_rootDeps }
    | M.Occupant.Reg (m, v) ->
        {
          bare with
          M.inst_deps = List.filter (fun (p, _) -> p = (m, v)) i.M.inst_deps;
        }

  let edges_of x = M.edgesOf (occ_inst x) x

  let key_names a =
    List.sort_uniq compare
      (List.filter_map
         (fun (e : M.coq_Edge) ->
           if e.M.e_dir = a then Some e.M.e_name else None)
         (List.concat_map edges_of
            (M.Occupant.Proj
            :: List.map (fun (m, v) -> M.Occupant.Reg (m, v)) repo)))

  let key_inst a =
    {
      bare with
      M.inst_real = only (key_names a);
      inst_rootDeps = List.map (fun m -> dep a m "0") (key_names a);
    }

  let atoms lam x =
    List.map
      (fun (e : M.coq_Edge) ->
        L.edgeAtom { bare with M.inst_real = only [ e.M.e_name ] } lam e)
      (edges_of x)

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.ReducedN.Orig _ -> R.Reduced.VSet.empty
      | R.ReducedN.Root _ ->
          R.Reduced.VSet.singleton (R.ReducedV.Occupant M.Occupant.Proj)
      | R.ReducedN.Location (_, a) | R.ReducedN.Walk (_, a) ->
          R.versions (L.nameInst (key_inst a)) d n)

  let dependees p =
    edges R.Reduced.VSet.elements Fun.id
      (match p with
      | R.ReducedN.Root _, R.ReducedV.Occupant x -> atoms [] x
      | R.ReducedN.Location (l, a), R.ReducedV.Occupant x -> atoms (a :: l) x
      | R.ReducedN.Location _, _ -> []
      | R.ReducedN.Walk (l, a), w ->
          R.Reduced.DependeeSet.elements (R.walkDeps l a w)
      | R.ReducedN.Orig _, _ -> []
      | R.ReducedN.Root _, _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (M.Reduction.reduceReal i d)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (M.Reduction.reduceDeps i d)

  let decode s =
    packages "layout"
      (List.map
         (fun (l, (a, x)) -> path (a :: l) ^ " " ^ occ x)
         (M.Placement.LayoutRel.elements
            (M.Placement.reachable (M.Reduction.tr i)
               (R.placementResolution (R.Reduced.PackageSet.ofList s)))))
end

let examples : (string * (module EXAMPLE)) list =
  [
    ("conflict-class", (module Conflict_class));
    ("conflict", (module Conflict));
    ("concurrent", (module Concurrent));
    ("peer", (module Peer));
    ("visibility", (module Visibility));
    ("features", (module Features));
    ("package-formula", (module Package_formula));
    ("variable-formula", (module Variable_formula));
    ("virtual", (module Virtual));
    ("concurrent-features", (module Concurrent_features));
    ("placement", (module Placement));
    ("npm-placement", (module Npm_placement));
  ]

let () =
  match
    List.assoc_opt
      (if Array.length Sys.argv > 1 then Sys.argv.(1) else "")
      examples
  with
  | Some x ->
      let module X = (val x) in
      let module R = Run (X) in
      R.run
        ~walked:
          (List.mem Sys.argv.(1) [ "visibility"; "placement"; "npm-placement" ])
  | None ->
      prerr_endline
        ("usage: extensions <" ^ String.concat "|" (List.map fst examples) ^ ">");
      exit 2
