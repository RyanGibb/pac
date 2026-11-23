type cmp = Ge | Gt | Le | Lt | Eq
type arch_qual = Unqual | AnyArch | NativeArch | ExplicitArch of string
type atom = { name : string; aqual : arch_qual; constr : (cmp * string) option }
type provide = { pname : string; pversion : string option }

type stanza = {
  package : string;
  version : string;
  architecture : string;
  multi_arch : string option;
  depends_raw : string list;
  recommends_raw : string list;
  provides : provide list;
  conflicts : atom list;
  essential : bool;
  important : bool;
  priority : int;
  source : string * string;
}

(* apt's pkgCache::State::VerPriority, required(1) .. extra(5), with the
   smaller rank preferred.  A missing Priority reads as extra.  apt leaves
   zero there, which would sort above required, but no stanza of a Debian
   index omits the field. *)
let priority_rank = function
  | "required" -> 1
  | "important" -> 2
  | "standard" -> 3
  | "optional" -> 4
  | _ -> 5

let priority_lowest = 5

(* What apt's StringToBool (pkgTagSection::FindFlag) reads as yes, given
   lower-cased: one of these words, or a string strtol reads as 1 in base
   0. *)
let flag_yes = function
  | "yes" | "true" | "with" | "on" | "enable" -> true
  | s ->
      let s =
        if String.starts_with ~prefix:"+" s then
          String.sub s 1 (String.length s - 1)
        else s
      in
      let s =
        if String.starts_with ~prefix:"0x" s then
          String.sub s 2 (String.length s - 2)
        else s
      in
      String.ends_with ~suffix:"1" s
      && String.for_all (( = ) '0') (String.sub s 0 (String.length s - 1))

(* String.trim also drops the "\n" parse_lines joins a folded field's
   continuation lines with (Policy 5.1). *)
let split_on c s = String.split_on_char c s |> List.map String.trim

(* Two-character operators first, so ">" is not read off ">=".  The
   deprecated ">" and "<" mean ">=" and "<=" (Policy 7.1). *)
let operators =
  [
    (">=", Ge);
    (">>", Gt);
    ("<=", Le);
    ("<<", Lt);
    ("=", Eq);
    (">", Ge);
    ("<", Le);
  ]

let parse_atom s =
  let s = String.trim s in
  let cut mark s =
    match String.index_opt s mark with Some i -> String.sub s 0 i | None -> s
  in
  (* :all names nothing: see [all_qualified]. *)
  let split_qual n =
    match String.index_opt n ':' with
    | None -> (n, Unqual)
    | Some i -> (
        let underlying = String.sub n 0 i in
        match String.sub n (i + 1) (String.length n - i - 1) with
        | "any" -> (underlying, AnyArch)
        | "native" -> (underlying, NativeArch)
        | "all" -> ("", Unqual)
        | a -> (underlying, ExplicitArch a))
  in
  (* '(op ver)' precedes '[archs]' and '<profiles>' (Policy 7.1), so '[' and
     '<' are cut only when there is no '('.  A cut at '<' inside the parens
     would eat the '<<' operator. *)
  match String.index_opt s '(' with
  | None ->
      let name, aqual = split_qual (String.trim (cut '[' (cut '<' s))) in
      if name = "" then None else Some { name; aqual; constr = None }
  | Some i ->
      let name, aqual = split_qual (String.trim (String.sub s 0 i)) in
      let rest = String.sub s (i + 1) (String.length s - i - 1) in
      let rest =
        match String.index_opt rest ')' with
        | Some j -> String.sub rest 0 j
        | None -> rest
      in
      let rest = String.trim rest in
      let op, v =
        match
          List.find_opt
            (fun (p, _) -> String.starts_with ~prefix:p rest)
            operators
        with
        | Some (p, op) ->
            let n = String.length p in
            (op, String.sub rest n (String.length rest - n))
        | None -> (Eq, rest)
      in
      if name = "" then None
      else Some { name; aqual; constr = Some (op, String.trim v) }

(* Counts the alternatives parse_atom finds no name in: an empty one, one
   opening on a qualifier, or, with no version to cut the name at, one
   opening on a restriction.  apt reads each as an error in the index.
   Counted as the stanza is read, since the parse waits for a lookup.  An
   empty clause is not counted, as parse_depends skips it. *)
let nameless_alternatives field =
  let n = String.length field and count = ref 0 in
  let ws c = c = ' ' || c = '\t' || c = '\n' || c = '\r' in
  let skip_ws i e =
    let i = ref i in
    while !i < e && ws field.[!i] do
      incr i
    done;
    !i
  in
  let upto c i e =
    let i = ref i in
    while !i < e && field.[!i] <> c do
      incr i
    done;
    !i
  in
  let rec clauses i =
    if i <= n then (
      let e = upto ',' i n in
      if skip_ws i e < e then alternatives i e;
      clauses (e + 1))
  and alternatives a e =
    if a <= e then (
      let b = upto '|' a e in
      let s = skip_ws a b in
      (if s = b then incr count
       else
         match (upto '(' s b < b, field.[s]) with
         | true, ('(' | ':') | false, ('[' | '<' | ':') -> incr count
         | _ -> ());
      alternatives (b + 1) e)
  in
  clauses 0;
  !count

let parse_depends field =
  split_on ',' field
  |> List.filter_map (fun clause ->
      if String.trim clause = "" then None
      else
        let alts = split_on '|' clause |> List.filter_map parse_atom in
        match alts with [] -> None | _ -> Some alts)

let parse_depends_fields fields = List.concat_map parse_depends fields

(* Policy defines no :all qualifier, and deb-control(5) allows only an
   architecture name or any.  dpkg reads foo:all as foo at the native
   architecture (lib/dpkg/depcon.c:73-75).  apt keeps it as a dependency on
   the architecture all (deblistparser.cc:853), where it files no package
   (pkgcachegen.cc:674).  A stanza with one in a relationship field is
   refused as out of scope.  Dropping the atom alone would lose a Conflicts
   entry or a one-alternative clause.  Checked as the stanza is read, since
   the parse waits for a lookup.  A field is split only where ":all"
   occurs. *)
let all_qualified field =
  let n = String.length field in
  let rec mentions i =
    match String.index_from_opt field i ':' with
    | Some j ->
        j + 3 < n
        && field.[j + 1] = 'a'
        && field.[j + 2] = 'l'
        && field.[j + 3] = 'l'
        || mentions (j + 1)
    | None -> false
  in
  mentions 0
  && List.exists
       (fun clause ->
         List.exists
           (fun alt ->
             let name =
               String.trim
                 (List.fold_left
                    (fun n c ->
                      match String.index_opt n c with
                      | Some i -> String.sub n 0 i
                      | None -> n)
                    alt [ '('; '['; '<' ])
             in
             match String.index_opt name ':' with
             | Some i ->
                 String.sub name (i + 1) (String.length name - i - 1) = "all"
             | None -> false)
           (String.split_on_char '|' clause))
       (String.split_on_char ',' field)

(* Policy 7.1 allows alternatives only in the Depends family, and dpkg
   refuses one elsewhere (lib/dpkg/fields.c:681-686).  An entry with one is
   dropped. *)
let parse_conflicts ~reject field =
  split_on ',' field
  |> List.filter_map (fun s ->
      match if String.contains s '|' then None else parse_atom s with
      | None ->
          reject ();
          None
      | a -> a)

(* Policy 7.5 gives a Provides no architecture qualifier.  dpkg parses one
   anyway (lib/dpkg/fields.c:534).  apt lands m:b at b whatever the
   provider's class (ParseProvides, deblistparser.cc:902-910).  dpkg keeps
   the provider's class (deparchsatisfied, lib/dpkg/depcon.c:55-81).  So a
   qualified entry is dropped as out of scope.  Only "=" provides exist
   (Policy 7.5).  apt drops any other entry with a warning and keeps the
   rest of the stanza.  Reading it as unversioned would be more permissive
   than apt. *)
let parse_provides ~reject field =
  split_on ',' field
  |> List.filter_map (fun s ->
      match if String.contains s '|' then None else parse_atom s with
      | Some { name; aqual = Unqual; constr = Some (Eq, v) } ->
          Some { pname = name; pversion = Some v }
      | Some { name; aqual = Unqual; constr = None } ->
          Some { pname = name; pversion = None }
      | Some _ | None ->
          reject ();
          None)

(* apt warns on any other value and reads it as no. *)
let multi_arch_known = function
  | "no" | "same" | "foreign" | "allowed" -> true
  | _ -> false

(* Of two stanzas of one package and Architecture whose versions compare
   equal, apt keeps both when their hashes differ (pkgcachegen.cc:415-445).
   Here a package has one version, the first read.  A later stanza at the
   same string stays in the index, for the candidate cut and the tables to
   pass over.  One at another string of the same canonical form is refused
   here. *)
let first_of_class ~read package architecture version =
  let key = (package, architecture, Version.Debian.canonical version) in
  match Hashtbl.find_opt read key with
  | Some v -> String.equal v version
  | None ->
      Hashtbl.add read key version;
      true

(* One pass over the fields, not an assoc lookup per field: an archive is
   ~69k stanzas.  As in dpkg, field names are case-insensitive (Policy 5.1,
   lib/dpkg/parse.c:122) and a field given twice refuses the stanza
   (parse.c:128).  So does a missing Architecture (Policy 5.6.8). *)
let stanza_of_fields ~reject ~read (fs : (string * string) list) : stanza option
    =
  let package = ref None
  and version = ref None
  and architecture = ref None
  and multi_arch = ref None
  and predepends = ref None
  and depends = ref None
  and recommends = ref None
  and provides = ref None
  and conflicts = ref None
  and breaks = ref None
  and essential = ref None
  and important = ref None
  and protected_ = ref None
  and priority = ref None
  and source = ref None in
  let set r v = r := Some v in
  let names = ref [] and twice = ref false in
  List.iter
    (fun (k, v) ->
      let k = String.lowercase_ascii k in
      if List.exists (String.equal k) !names then twice := true
      else names := k :: !names;
      match k with
      | "package" -> set package v
      | "version" -> set version v
      | "architecture" -> set architecture v
      | "multi-arch" -> set multi_arch v
      | "pre-depends" -> set predepends v
      | "depends" -> set depends v
      | "recommends" -> set recommends v
      | "provides" -> set provides v
      | "conflicts" -> set conflicts v
      | "breaks" -> set breaks v
      | "essential" -> set essential v
      | "important" -> set important v
      | "protected" -> set protected_ v
      | "priority" -> set priority v
      | "source" -> set source v
      | _ -> ())
    fs;
  let relations =
    List.filter_map Fun.id
      [ !predepends; !depends; !recommends; !conflicts; !breaks ]
  in
  match (!package, !version, !architecture) with
  | Some package, Some version, Some architecture
    when (not !twice)
         && (not (List.exists all_qualified relations))
         && first_of_class ~read package architecture version ->
      let opt f = function Some d -> f d | None -> [] in
      let yes = function
        | Some s -> flag_yes (String.lowercase_ascii s)
        | None -> false
      in
      let raw = List.filter_map Fun.id in
      let depends_raw = raw [ !predepends; !depends ]
      and recommends_raw = raw [ !recommends ] in
      List.iter
        (fun f ->
          for _ = 1 to nameless_alternatives f do
            reject ()
          done)
        (depends_raw @ recommends_raw);
      Some
        {
          package;
          version;
          architecture;
          multi_arch =
            (match !multi_arch with
            | Some m when not (multi_arch_known m) ->
                reject ();
                None
            | m -> m);
          depends_raw;
          recommends_raw;
          provides = opt (parse_provides ~reject) !provides;
          conflicts =
            opt (parse_conflicts ~reject) !conflicts
            @ opt (parse_conflicts ~reject) !breaks;
          essential = yes !essential;
          important = yes !important || yes !protected_;
          priority =
            (match !priority with
            | Some p -> priority_rank (String.lowercase_ascii p)
            | None -> priority_lowest);
          source =
            (match !source with
            | None -> (package, version)
            | Some s -> (
                match String.index_opt s '(' with
                | None -> (String.trim s, version)
                | Some i ->
                    let v = String.sub s (i + 1) (String.length s - i - 1) in
                    let v =
                      match String.index_opt v ')' with
                      | Some j -> String.sub v 0 j
                      | None -> v
                    in
                    (String.trim (String.sub s 0 i), String.trim v)));
        }
  | _ ->
      reject ();
      None

(* Stanzas are built as the file is read.  Holding every line first is 1.27M
   live strings on a Debian archive, and nothing needs a line once its
   stanza is closed. *)
let parse_lines ~reject ~read input =
  let acc = ref [] and fields = ref [] in
  let flush () =
    (match !fields with
    | [] -> ()
    | fs -> (
        match stanza_of_fields ~reject ~read (List.rev fs) with
        | Some st -> acc := st :: !acc
        | None -> ()));
    fields := []
  in
  (try
     while true do
       let line = input () in
       if line = "" then flush ()
       else if line.[0] = ' ' || line.[0] = '\t' then
         match !fields with
         | (k, v) :: tl -> fields := (k, v ^ "\n" ^ String.trim line) :: tl
         | [] -> reject ()
       else
         match String.index_opt line ':' with
         | Some i ->
             let k = String.sub line 0 i in
             let v =
               String.trim
                 (String.sub line (i + 1) (String.length line - i - 1))
             in
             fields := (k, v) :: !fields
         | None -> reject ()
     done
   with End_of_file -> ());
  flush ();
  List.rev !acc

(* One [read] table across the files, so first_of_class sees the whole
   index. *)
let parse_all ~reject parse_one sources =
  let read = Hashtbl.create 65536 in
  List.concat_map (parse_one (parse_lines ~reject ~read)) sources

let parse_files ~reject paths =
  parse_all ~reject
    (fun parse path ->
      let ic = open_in path in
      Fun.protect ~finally:(fun () -> close_in_noerr ic) @@ fun () ->
      parse (fun () -> input_line ic))
    paths

(* Splits as input_line would read a file of these bytes. *)
let parse_strings ~reject ss =
  parse_all ~reject
    (fun parse s ->
      let n = String.length s and pos = ref 0 in
      parse (fun () ->
          if !pos >= n then raise End_of_file;
          let e = Option.value (String.index_from_opt s !pos '\n') ~default:n in
          let line = String.sub s !pos (e - !pos) in
          pos := e + 1;
          line))
    ss
