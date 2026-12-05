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

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = R.NameOT.compare
  let compare_version = R.VersionOT.compare

  let pp_name f = function
    | R.Name.Orig n -> str f n
    | R.Name.Class k -> Format.fprintf f "<%s>" k

  let pp_version f = function
    | R.Version.Orig v -> str f v
    | R.Version.Name n -> str f n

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

  let root = R.embedPkg ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Orig m ->
          R.Reduced.versions
            (R.reduceReal
               (L.PackageSetFibred.tailFibre r m)
               M.ConflictClassRel.empty)
            n
      | R.Name.Class k ->
          R.Reduced.versions
            (R.reduceReal (L.inClass r om k) (L.classRelAt om k))
            n)

  let dependees = function
    | (R.Name.Orig n, R.Version.Orig v) as p ->
        edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
          (R.Reduced.dependees
             (R.reduceDeps
                (L.DependencyRelFibred.tailFibre d (n, v))
                (L.ConflictClassRelFibred.tailFibre om (n, v)))
             p)
    | R.Name.Class _, _ -> []
    | R.Name.Orig _, R.Version.Name _ -> unasked ()

  let real = R.Reduced.PackageSet.elements (R.reduceReal r om)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps d om)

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
  type version = R.Version.t

  let compare_name = S.compare
  let compare_version = R.VersionOT.compare
  let pp_name = str

  let pp_version f = function
    | R.Version.Orig v -> str f v
    | R.Version.Bot -> str f "⊥"

  let r = M.PackageSet.ofList [ ("A", "1"); ("B", "1"); ("B", "2") ]
  let d = M.Source.DependencyRel.empty
  let g = M.ConflictRel.ofList [ (("A", "1"), ("B", M.VSet.ofList [ "2" ])) ]
  let root = R.embedPkg ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (R.Reduced.VSet.add R.Version.Bot
         (R.embedVS (M.Source.versions (L.PackageSetFibred.tailFibre r n) n)))

  let dependees = function
    | (n, R.Version.Orig v) as p ->
        let gp = L.ConflictRelFibred.tailFibre g (n, v) in
        edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
          (R.Reduced.dependees
             (R.reduceDeps
                (M.Source.namePreimage r (L.conflictNames gp))
                (L.DependencyRelFibred.tailFibre d (n, v))
                gp)
             p)
    | _, R.Version.Bot -> []

  let real = R.Reduced.PackageSet.elements (R.reduceReal r d g)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps r d g)

  let decode s =
    pkgs
      (M.PackageSet.elements
         (R.conflictResolution (R.Reduced.PackageSet.ofList s)))
end

module Concurrent = struct
  module M = E.Concurrent (S) (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = R.NameOT.compare
  let compare_version = R.VersionOT.compare

  let pp_name f = function
    | R.Name.Granular (n, w) -> Format.fprintf f "<%s,%s>" n w
    | R.Name.Intermediate (n, v, m) -> Format.fprintf f "<%s,%s,%s>" n v m

  let pp_version f = function R.Version.Orig v | R.Version.Gran v -> str f v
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

  let root = R.embedPkg g ("A", "1.0.0")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Granular (m, w) ->
          R.Reduced.versions
            (R.reduceReal (L.granFibre g r m w) M.Source.DependencyRel.empty g)
            n
      | R.Name.Intermediate (m, v, o) ->
          R.Reduced.versions
            (R.reduceReal M.PackageSet.empty
               (L.DependencyRelFibred.endsFibre d (m, v) o)
               g)
            n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.Name.Granular (n, _), R.Version.Orig v ->
          R.Reduced.dependees
            (R.reduceDeps (L.DependencyRelFibred.tailFibre d (n, v)) g)
            p
      | R.Name.Intermediate (n, v, m), R.Version.Gran _ ->
          R.Reduced.dependees
            (R.reduceDeps (L.DependencyRelFibred.endsFibre d (n, v) m) g)
            p
      | R.Name.Granular _, R.Version.Gran _
      | R.Name.Intermediate _, R.Version.Orig _ ->
          R.Reduced.DependeeSet.empty)

  let real = R.Reduced.PackageSet.elements (R.reduceReal r d g)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps d g)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.concurrentResolution g s));
    parents (M.ParentRel.elements (R.parents d g s))
end

module Peer = struct
  module M = E.PeerDependency (S) (S) (S)
  module R = M.Reduction
  module L = R.Locality
  module CR = M.Concurrent.Reduction

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = CR.NameOT.compare
  let compare_version = CR.VersionOT.compare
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
  let root = CR.embedPkg g ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Granular (m, w) ->
          R.Reduced.versions
            (R.reduceReal
               (CR.Locality.granFibre g r m w)
               M.Source.DependencyRel.empty M.PeerDependencyRel.empty g)
            n
      | R.Name.Intermediate (m, v, o) ->
          R.Reduced.versions
            (R.reduceReal M.PackageSet.empty
               (L.DependencyRelFibred.tailFibre d (m, v))
               (L.peersOfDeps d th (m, v) o)
               g)
            n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.Name.Granular (n, _), R.Version.Orig v ->
          R.Reduced.dependees
            (R.reduceDeps
               (L.DependencyRelFibred.tailFibre d (n, v))
               M.PeerDependencyRel.empty g)
            p
      | R.Name.Intermediate (n, v, o), R.Version.Orig u ->
          R.Reduced.dependees
            (R.reduceDeps
               (L.DependencyRelFibred.tailFibre d (n, v))
               (L.PeerDependencyRelFibred.tailFibre th (o, u))
               g)
            p
      | R.Name.Intermediate _, R.Version.Gran _ -> R.Reduced.DependeeSet.empty
      | R.Name.Granular _, R.Version.Gran _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal r d th g)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps d th g)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (CR.concurrentResolution g s));
    parents (M.ParentRel.elements (R.parents d g s))
end

module Visibility = struct
  module M = E.Visibility (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.Name.t
  type version = string

  let compare_name = R.NameOT.compare
  let compare_version = S.compare

  let pp_name f = function
    | R.Name.Occurrence (n, (m, u)) -> Format.fprintf f "<%s,(%s,%s)>" n m u
    | R.Name.Intermediate (n, v, m, (o, u)) ->
        Format.fprintf f "<%s,%s,%s,(%s,%s)>" n v m o u
    | R.Name.Agreement (n, v, m) -> Format.fprintf f "<%s,%s,%s>" n v m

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

  let rc = ("A", "1")
  let root = R.embedRoot rc

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Occurrence (m, _) -> R.embedVS (M.Source.versions r m)
      | R.Name.Intermediate (m, v, o, _) -> R.embedVS (L.depRange d (m, v) o)
      | R.Name.Agreement (m, v, o) ->
          R.Reduced.versions
            (R.reduceReal M.PackageSet.empty
               (L.DependencyRelFibred.endsFibre d (m, v) o)
               M.PublicDependencyRel.empty rc)
            n)

  let dependees ((n, v) as p) =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match n with
      | R.Name.Occurrence (m, q) ->
          R.Reduced.dependees
            (R.reduceDeps
               (M.PackageSet.singleton (m, v))
               (L.DependencyRelFibred.tailFibre d (m, v))
               (L.PublicDependencyRelFibred.tailFibre pub (m, v))
               q)
            p
      | R.Name.Intermediate (m, u, _, q) ->
          R.Reduced.dependees
            (R.reduceDeps M.PackageSet.empty
               (L.DependencyRelFibred.tailFibre d (m, u))
               (L.PublicDependencyRelFibred.tailFibre pub (m, u))
               q)
            p
      | R.Name.Agreement _ -> R.Reduced.DependeeSet.empty)

  let real = R.Reduced.PackageSet.elements (R.reduceReal r d pub rc)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps r d pub rc)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.visibilityResolution r d pub rc s));
    parents (M.ParentRel.elements (R.parents r d pub rc s))
end

module Features = struct
  module M = E.Feature (S) (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.Name.t
  type version = string

  let compare_name = R.NameOT.compare
  let compare_version = S.compare

  let pp_name f = function
    | R.Name.Orig n -> str f n
    | R.Name.FeaturePackage (n, x) -> Format.fprintf f "<%s,%s>" n x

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

  let root = R.embedPkg ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Orig m ->
          R.Reduced.versions
            (R.reduceReal (L.PackageSetFibred.tailFibre r m) M.SupportRel.empty)
            n
      | R.Name.FeaturePackage (m, x) ->
          R.Reduced.versions
            (R.reduceReal
               (L.PackageSetFibred.tailFibre r m)
               (L.supportFibre sup m x))
            n)

  let dependees ((n, v) as p) =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match n with
      | R.Name.Orig m ->
          R.Reduced.dependees
            (R.reduceDeps M.PackageSet.empty M.SupportRel.empty
               (L.ParameterisedDependencyRelFibred.tailFibre df (m, v))
               M.AdditionalDependencyRel.empty)
            p
      | R.Name.FeaturePackage (m, x) ->
          R.Reduced.dependees
            (R.reduceDeps
               (M.PackageSet.singleton (m, v))
               (M.SupportRel.singleton ((m, v), x))
               M.ParameterisedDependencyRel.empty
               (L.AdditionalDependencyRelFibred.tailFibre da ((m, v), x)))
            p)

  let real = R.Reduced.PackageSet.elements (R.reduceReal r sup)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps r sup df da)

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

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = R.NameOT.compare
  let compare_version = R.VersionOT.compare

  let rec form = function
    | M.FAtom (n, vs) -> Printf.sprintf "(%s,%s)" n (set (M.VSet.elements vs))
    | M.FConj (a, b) -> Printf.sprintf "(%s ∧ %s)" (form a) (form b)
    | M.FDisj (a, b) -> Printf.sprintf "(%s ∨ %s)" (form a) (form b)
    | M.FNeg a -> "¬" ^ form a

  let pp_name f = function
    | R.Name.Orig n -> str f n
    | R.Name.Disjunct fs -> str f (spine form fs)

  let pp_version f = function
    | R.Version.Orig v -> str f v
    | R.Version.Idx i -> Format.pp_print_int f (Pac_common.Ot.nat_int i)
    | R.Version.Bot -> str f "⊥"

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

  let root = R.embedPkg ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Orig m ->
          R.Reduced.VSet.add R.Version.Bot
            (R.embedVS (M.Source.versions (L.PackageSetFibred.tailFibre r m) m))
      | R.Name.Disjunct fs -> R.idxSet (Pac_common.Ot.int_nat (List.length fs)))

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.Name.Orig m, R.Version.Orig v ->
          let dp = L.DependencyRelFibred.tailFibre d (m, v) in
          R.Reduced.dependees
            (R.reduceDeps (M.Source.namePreimage r (L.ownNegDepNames dp)) dp)
            p
      | R.Name.Orig _, R.Version.Bot -> R.Reduced.DependeeSet.empty
      | R.Name.Disjunct fs, i -> (
          match L.disjAlt fs i with
          | Some g -> R.Reduced.dependees (R.encode (M.Source.versions r) p g) p
          | None -> R.Reduced.DependeeSet.empty)
      | R.Name.Orig _, R.Version.Idx _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal r d)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps r d)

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

  module M = E.VariableFormula (S) (S) (X) (S)
  module PF = M.FormulaCalculus
  module R = M.Reduction
  module L = R.Locality

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = PF.Reduction.NameOT.compare
  let compare_version = PF.Reduction.VersionOT.compare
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
    | R.Name.Orig n -> str f (nx n)
    | R.Name.Disjunct fs -> str f (spine form fs)

  let pp_version f = function
    | R.Version.Orig v -> str f (vy v)
    | R.Version.Idx i -> Format.pp_print_int f (Pac_common.Ot.nat_int i)
    | R.Version.Bot -> str f "⊥"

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

  let root = R.embedPkg ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Orig (E.Inl m) ->
          R.Reduced.VSet.add R.Version.Bot
            (R.embedVS (M.Source.versions (L.PackageSetFibred.tailFibre r m) m))
      | R.Name.Orig (E.Inr x) ->
          R.Reduced.versions
            (R.reduceReal (L.valuesAt yx x) M.PackageSet.empty
               M.DependencyRel.empty)
            n
      | R.Name.Disjunct fs ->
          PF.Reduction.idxSet (Pac_common.Ot.int_nat (List.length fs)))

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.Name.Orig (E.Inl m), R.Version.Orig (E.Inl v) ->
          let dp = L.DependencyRelFibred.tailFibre d (m, v) in
          R.Reduced.dependees
            (R.reduceDeps yx (M.Source.namePreimage r (L.ownNegDepNames dp)) dp)
            p
      | R.Name.Orig (E.Inl _), R.Version.Bot | R.Name.Orig (E.Inr _), _ ->
          R.Reduced.DependeeSet.empty
      | R.Name.Disjunct fs, i -> (
          match PF.Reduction.Locality.disjAlt fs i with
          | Some g ->
              R.Reduced.dependees
                (PF.Reduction.encode
                   (R.liftOracle yx (M.Source.versions r))
                   p g)
                p
          | None -> R.Reduced.DependeeSet.empty)
      | R.Name.Orig (E.Inl _), _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal yx r d)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps yx r d)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.variableFormulaResolution s));
    Printf.printf "assignment: os = %s\n" (R.assignment "linux" yx s "os")
end

module Virtual = struct
  module M = E.Virtual (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = R.NameOT.compare
  let compare_version = R.VersionOT.compare

  let pp_name f = function
    | R.Name.Orig n -> str f n
    | R.Name.Selector ((n, v), m) -> Format.fprintf f "<(%s,%s),%s>" n v m

  let pp_version f = function
    | R.Version.Orig v -> str f v
    | R.Version.Provider (m, w, M.VTVal v) ->
        Format.fprintf f "<%s,%s,%s>" m w v
    | R.Version.Provider (m, w, M.VTTop) -> Format.fprintf f "<%s,%s,⊤>" m w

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

  let root = R.embedPkg ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.Orig m ->
          R.Reduced.versions
            (R.reduceReal
               (L.PackageSetFibred.tailFibre r m)
               M.Source.DependencyRel.empty M.ProvidesRel.empty)
            n
      | R.Name.Selector (q, m) ->
          R.Reduced.versions
            (R.reduceReal
               (L.PackageSetFibred.tailFibre r m)
               (L.DependencyRelFibred.endsFibre d q m)
               (L.ProvidesRelFibred.nodeFibre pi m))
            n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.Name.Orig n, R.Version.Orig v ->
          let dp = L.DependencyRelFibred.tailFibre d (n, v) in
          R.Reduced.dependees
            (R.reduceDeps (L.realPreimage r dp) dp (L.provPreimage pi dp))
            p
      | R.Name.Selector (q, m), _ ->
          R.Reduced.dependees
            (R.reduceDeps
               (L.PackageSetFibred.tailFibre r m)
               (L.DependencyRelFibred.tailFibre d q)
               (L.ProvidesRelFibred.nodeFibre pi m))
            p
      | R.Name.Orig _, R.Version.Provider _ -> unasked ())

  let real = R.Reduced.PackageSet.elements (R.reduceReal r d pi)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps r d pi)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    pkgs (M.PackageSet.elements (R.virtualResolution s));
    packages "providers"
      (List.map
         (fun ((m, u), (n, (p, v))) ->
           Printf.sprintf "%s %s for %s <- %s %s" m u n p v)
         (M.ProviderRel.elements (R.providers d pi s)))
end

module Concurrent_features = struct
  module M = E.ConcurrentFeature (S) (S) (S) (S)
  module F = M.Feature
  module R = M.Reduction
  module L = R.Locality

  type name = R.Name.t
  type version = string

  let compare_name = R.NameOT.compare
  let compare_version = S.compare

  let pp_name f = function
    | R.Name.GranularOrig (n, w) -> Format.fprintf f "<%s,%s>" n w
    | R.Name.GranularFeaturePackage (n, x, w) ->
        Format.fprintf f "<<%s,%s>,%s>" n x w
    | R.Name.Intermediate (n, v, m) -> Format.fprintf f "<%s,%s,%s>" n v m
    | R.Name.IntermediateF (n, v, m, x) ->
        Format.fprintf f "<%s,%s,%s,%s>" n v m x
    | R.Name.IntermediateA (n, v, x, m, y) ->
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

  let root = R.embedOrigPkg g ("A", "1")

  let versions n =
    R.Reduced.VSet.elements
      (match n with
      | R.Name.GranularOrig (m, w) ->
          R.Reduced.versions
            (R.reduceReal (L.granFibre g r m w) F.SupportRel.empty
               F.ParameterisedDependencyRel.empty
               F.AdditionalDependencyRel.empty g)
            n
      | R.Name.GranularFeaturePackage (m, x, w) ->
          R.Reduced.versions
            (R.reduceReal (L.granFibre g r m w)
               (F.Reduction.Locality.supportFibre sup m x)
               F.ParameterisedDependencyRel.empty
               F.AdditionalDependencyRel.empty g)
            n
      | R.Name.Intermediate (m, u, o) ->
          R.Reduced.versions
            (R.reduceReal M.PackageSet.empty F.SupportRel.empty
               (L.ParameterisedDependencyRelFibred.endsFibre df (m, u) o)
               (L.pkgNodeFibre da (m, u) o)
               g)
            n
      | R.Name.IntermediateF (m, u, o, _) ->
          R.Reduced.versions
            (R.reduceReal M.PackageSet.empty F.SupportRel.empty
               (L.ParameterisedDependencyRelFibred.endsFibre df (m, u) o)
               F.AdditionalDependencyRel.empty g)
            n
      | R.Name.IntermediateA (m, u, x, o, _) ->
          R.Reduced.versions
            (R.reduceReal M.PackageSet.empty F.SupportRel.empty
               F.ParameterisedDependencyRel.empty
               (L.AdditionalDependencyRelFibred.endsFibre da ((m, u), x) o)
               g)
            n)

  let dependees ((n, v) as p) =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match n with
      | R.Name.GranularOrig (m, _) ->
          R.Reduced.dependees
            (R.reduceDeps M.PackageSet.empty F.SupportRel.empty
               (L.ParameterisedDependencyRelFibred.tailFibre df (m, v))
               F.AdditionalDependencyRel.empty g)
            p
      | R.Name.GranularFeaturePackage (m, x, _) ->
          R.Reduced.dependees
            (R.reduceDeps
               (M.PackageSet.singleton (m, v))
               (F.SupportRel.singleton ((m, v), x))
               F.ParameterisedDependencyRel.empty
               (L.AdditionalDependencyRelFibred.tailFibre da ((m, v), x))
               g)
            p
      | R.Name.Intermediate (m, u, o) ->
          R.Reduced.dependees
            (R.reduceDeps M.PackageSet.empty F.SupportRel.empty
               (L.ParameterisedDependencyRelFibred.endsFibre df (m, u) o)
               (L.pkgNodeFibre da (m, u) o)
               g)
            p
      | R.Name.IntermediateF (m, u, o, _) ->
          R.Reduced.dependees
            (R.reduceDeps M.PackageSet.empty F.SupportRel.empty
               (L.ParameterisedDependencyRelFibred.endsFibre df (m, u) o)
               F.AdditionalDependencyRel.empty g)
            p
      | R.Name.IntermediateA (m, u, x, o, _) ->
          R.Reduced.dependees
            (R.reduceDeps M.PackageSet.empty F.SupportRel.empty
               F.ParameterisedDependencyRel.empty
               (L.AdditionalDependencyRelFibred.endsFibre da ((m, u), x) o)
               g)
            p)

  let real = R.Reduced.PackageSet.elements (R.reduceReal r sup df da g)

  let deps =
    rel R.Reduced.VSet.elements R.Reduced.DependencyRel.elements
      (R.reduceDeps r sup df da g)

  let decode s =
    let s = R.Reduced.PackageSet.ofList s in
    packages "packages"
      (List.map
         (fun ((n, v), fs) ->
           Printf.sprintf "%s %s %s" n v (set (F.FSet.elements fs)))
         (F.FeaturedSet.elements (R.concurrentFeatureResolution g s)));
    parents (M.ParentRel.elements (R.parents df da g s))
end

module Placement = struct
  module M = E.Placement (S) (S)
  module R = M.Reduction
  module L = R.Locality

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = R.NameOT.compare
  let compare_version = R.VersionOT.compare

  (* a path is stored deepest name first *)
  let path = function [] -> "ε" | l -> String.concat "/" (List.rev l)

  let pp_name f = function
    | R.Name.Root -> str f "<ε>"
    | R.Name.Location (l, a) -> Format.fprintf f "<%s,%s>" (path l) a
    | R.Name.Walk (l, a) -> Format.fprintf f "<%s⇑%s>" (path l) a

  let pp_version f = function
    | R.Version.Occupant v -> str f v
    | R.Version.Found (l, v) -> Format.fprintf f "(%s,%s)" (path l) v
    | R.Version.Bot -> str f "⊥"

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
      | R.Name.Root ->
          R.Reduced.VSet.singleton (R.Version.Occupant (snd i.M.inst_root))
      | R.Name.Location (_, a) | R.Name.Walk (_, a) ->
          R.versions (L.nameSubInst i a) d n)

  let dependees p =
    edges R.Reduced.VSet.elements R.Reduced.DependeeSet.elements
      (match p with
      | R.Name.Root, _ -> R.dependees (L.occupantSubInst i i.M.inst_root) p
      | R.Name.Location (_, a), R.Version.Occupant v ->
          R.dependees (L.occupantSubInst i (a, v)) p
      | R.Name.Location _, _ -> R.Reduced.DependeeSet.empty
      | R.Name.Walk (l, a), w -> R.walkDeps l a w)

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

  type name = R.Name.t
  type version = R.Version.t

  let compare_name = R.NameOT.compare
  let compare_version = R.VersionOT.compare
  let path = function [] -> "ε" | l -> String.concat "/" (List.rev l)

  let pp_name f = function
    | R.Name.Root -> str f "<ε>"
    | R.Name.Location (l, a) -> Format.fprintf f "<%s,%s>" (path l) a
    | R.Name.Walk (l, a) -> Format.fprintf f "<%s⇑%s>" (path l) a

  let occ = function
    | M.Occupant.Proj -> "R"
    | M.Occupant.Reg (m, v) -> m ^ "@" ^ v

  let pp_version f = function
    | R.Version.Occupant x -> str f (occ x)
    | R.Version.Found (l, x) -> Format.fprintf f "(%s,%s)" (path l) (occ x)
    | R.Version.Bot -> str f "⊥"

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
      | R.Name.Root ->
          R.Reduced.VSet.singleton (R.Version.Occupant M.Occupant.Proj)
      | R.Name.Location (_, a) | R.Name.Walk (_, a) ->
          R.versions (L.nameInst (key_inst a)) d n)

  let dependees p =
    edges R.Reduced.VSet.elements Fun.id
      (match p with
      | R.Name.Root, R.Version.Occupant x -> atoms [] x
      | R.Name.Location (l, a), R.Version.Occupant x -> atoms (a :: l) x
      | R.Name.Location _, _ -> []
      | R.Name.Walk (l, a), w ->
          R.Reduced.DependeeSet.elements (R.walkDeps l a w)
      | R.Name.Root, _ -> unasked ())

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
