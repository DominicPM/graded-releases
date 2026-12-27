(** Scopes are values: local opens cannot leak between parses or theories. *)
module Names = Shared_map.Make (String)
module Paths = Set.Make (Ident)

(* The order of the components of a nested declaration's path. *)
let compare_path = List.compare String.compare

[@@@warning "+4"]

type t = {
  current : string list;
  outer : string list list;
  (** Where {!members} was entered: the enclosing namespaces searched there,
      innermost first, consulted after [current] and before its parents. *)
  inherited : string list list;
  (** Declarations whose members are seen as the current declaration's own,
      after them: a locale's unlabelled parents. *)
  nested : string list list Names.t;
  (** For a declaration's canonical name, the declarations whose members it
      also has as its own: the copies of an unlabelled parent's own
      unlabelled parents. The record is by canonical name, so it outlives
      every lexical scope. *)
  opened : Ident.t list;
  pervasive : Ident.t list;
  (** The prelude's namespaces, opened beneath every explicit open. *)
  aliases : (string * Ident.t) list;
  hidden : string list;
  exports : Ident.t list Names.t;
  (** Each theory's public imports, by canonical theory name. *)
}

let empty = { current = []; outer = []; inherited = []; nested = Names.empty; opened = []; pervasive = []; aliases = []; hidden = []; exports = Names.empty }

let within_lookup_limits ?(poll = Work_budget.step) ~max_items ~max_bytes scope =
  if max_items < 1 || max_bytes < 0 then invalid_arg "lookup limits must be positive, with nonnegative bytes";
  let items = ref max_items and bytes = ref max_bytes in
  let exception Limited in
  let item () = poll (); if !items = 0 then raise Limited; decr items in
  let word word = item (); let size = String.length word in
    if size > !bytes then raise Limited; bytes := !bytes - size in
  let path path = item (); List.iter word path in
  poll ();
  if not (Names.is_empty scope.nested) then false
  else try
    path scope.current; List.iter path scope.outer; List.iter path scope.inherited;
    List.iter (fun name -> path (Ident.components name)) scope.opened;
    List.iter (fun name -> path (Ident.components name)) scope.pervasive;
    List.iter (fun (name, target) -> word name; path (Ident.components target)) scope.aliases;
    List.iter word scope.hidden;
    true
  with Limited -> false

let hide name scope = { scope with hidden = List.sort_uniq String.compare (Ident.to_string name :: scope.hidden) }

let hidden scope = scope.hidden

let enter path scope =
  { scope with current = scope.current @ Ident.components (Ident.block_namespace path) }

let expand scope id =
  match Ident.components id with
  | first :: rest ->
      (match List.assoc_opt first scope.aliases with
       | Some path -> Ident.make (Ident.components path @ rest)
       | None -> id)
  | [] -> assert false

(* Opening a theory opens what it re-exports publicly, transitively. Imports
   are acyclic, but the visited set makes the walk total regardless. *)
let reexported scope path =
  let rec walk visited = function
    | [] -> Paths.elements visited
    | path :: pending when Paths.mem path visited -> walk visited pending
    | path :: pending ->
        let targets = Option.value ~default:[] (Names.find_opt (Ident.to_string path) scope.exports) in
        walk (Paths.add path visited) (List.rev_append targets pending) in
  walk Paths.empty [path]

let open_path path scope =
  { scope with opened = List.sort_uniq Ident.compare (reexported scope path @ scope.opened) }

let open_namespace path scope = open_path (Ident.namespace (expand scope path)) scope

let alias name path scope =
  let id = Ident.namespace (Ident.make [name]) in
  let target = Ident.namespace (expand scope path) in
  { scope with aliases = (Ident.basename id, target) :: List.remove_assoc name scope.aliases }

let qualify scope id =
  match Ident.components id with
  | [_] -> Ident.make (scope.current @ Ident.components id)
  | _ -> expand scope id

let ancestry path =
  let rec strip = function [] -> [] | prefix -> prefix :: strip (List.rev (List.tl (List.rev prefix))) in
  match strip path with [] -> [[]] | chain -> chain @ [[]]

(* The enclosing namespaces, innermost first: the current namespace, those
   searched where [members] was entered that do not also enclose it, then
   its parents up to the root. *)
let enclosing scope =
  let own = ancestry scope.current in
  scope.current :: List.filter (fun prefix -> not (List.mem prefix own)) scope.outer @ List.tl own

let path_key path = String.concat "." path

(* The declarations whose members the given ones also have as their own, level
   by level, each at its nearest level only. *)
let nested_levels scope roots =
  let rec walk seen level =
    let next = List.concat_map (fun path -> Option.value ~default:[] (Names.find_opt (path_key path) scope.nested)) level
               |> List.sort_uniq compare |> List.filter (fun path -> not (List.mem path seen)) in
    if next = [] then [] else next :: walk (next @ seen) next in
  walk roots roots

type resolution =
  | Absent
  | Resolved of Ident.t
  | Refused of string

(* The first item with an answer. *)
let rec first_answer answer = function
  | [] -> Absent
  | item :: rest ->
      match answer item with
      | Absent -> first_answer answer rest
      | Resolved _ | Refused _ as found -> found

(* What the items say together of the name [id]: nothing, or a single name,
   unless one of them refuses. *)
let unanimous id answer items =
  let rec collect found = function
    | [] ->
        (match List.sort_uniq Ident.compare found with
         | [] -> Absent
         | [one] -> Resolved one
         | many ->
             Refused ("ambiguous identifier " ^ Ident.to_string id ^ ": "
                      ^ String.concat ", " (List.map Ident.to_string many)))
    | item :: rest ->
        (match answer item with
         | Absent -> collect found rest
         | Resolved name -> collect (name :: found) rest
         | Refused _ as refused -> refused) in
  collect [] items

let lookup scope ~exists id =
  let components = Ident.components id in
  let qualified = List.compare_length_with components 1 > 0 in
  let present id = if exists (Ident.to_string id) then Resolved id else Absent in
  (* A qualified name may omit, after any of its qualifiers, a nested
     declaration whose members the qualifier has as its own, however far down:
     [P.x] is [P.Q.x] when the members of [P.Q] are also those of [P]. The
     nearest level of such declarations that has the member answers. *)
  let rec through_nested ~beyond candidate =
    let rec split prefix = function
      | [] | [_] -> Absent
      | name :: rest ->
          let prefix = prefix @ [name] in
          let spelt path =
            let candidate = Ident.make (path @ rest) in
            match present candidate with
            | Resolved _ | Refused _ as found -> found
            | Absent -> through_nested ~beyond:(List.length prefix) candidate in
          let nearest =
            if List.length prefix <= beyond then Absent
            else first_answer (unanimous id spelt) (nested_levels scope [prefix]) in
          match nearest with
          | Resolved _ | Refused _ as found -> found
          | Absent -> split prefix rest in
    if Names.is_empty scope.nested then Absent else split [] (Ident.components candidate) in
  let present_qualified candidate =
    match present candidate with
    | Resolved _ | Refused _ as found -> found
    | Absent -> if qualified then through_nested ~beyond:0 candidate else Absent in
  let among paths =
    unanimous id (fun path ->
        match Ident.qualified path id with
        | Ok candidate -> present_qualified candidate
        | Error reason -> Refused reason) paths in
  let relative () =
    let within prefix = present_qualified (Ident.make (prefix @ components)) in
    match within scope.current with
    | Resolved _ | Refused _ as found -> found
    | Absent ->
        (* What a parent has is the locale's own, and so is what only a
           grandparent has, unless a nearer parent has it too. *)
        let parents = scope.inherited :: nested_levels scope scope.inherited in
        match first_answer (fun level -> among (List.map Ident.make level)) parents with
        | Resolved _ | Refused _ as found -> found
        | Absent ->
            match first_answer within (List.tl (enclosing scope)) with
            | Resolved _ | Refused _ as found -> found
            | Absent ->
                match among scope.opened with
                | Resolved _ | Refused _ as found -> found
                | Absent -> among scope.pervasive in
  match components with
  | [_] -> relative ()
  | first :: _ when List.mem_assoc first scope.aliases ->
      (* A canonical name names itself: an alias is a local abbreviation and
         never captures the absolute name of an existing declaration, such as
         one of the current theory whose first component the alias repeats. *)
      if exists (Ident.to_string id) then Resolved id else present_qualified (expand scope id)
  | _ ->
      match present_qualified id with
      | Resolved _ | Refused _ as found -> found
      | Absent -> relative ()

let resolve scope ~exists id =
  match lookup scope ~exists id with
  | Absent -> None
  | Resolved name -> Some name
  | Refused reason -> Refusal.refuse reason

let resolves_to scope ~exists spelling name =
  match lookup scope ~exists spelling with
  | Resolved found -> Ident.equal found name
  | Absent | Refused _ -> false

let resolve_namespace scope ~exists id =
  let expanded = expand scope id in
  if Ident.equal expanded id then resolve scope ~exists id
  else match Ident.components id with
    | _ :: _ :: _ when exists (Ident.to_string id) -> Some id
    | _ -> if exists (Ident.to_string expanded) then Some expanded else None

let aliases scope = scope.aliases

let shorten ?(avoid = []) scope ~exists id =
  let short = Ident.make [Ident.basename id] in
  if resolves_to scope ~exists short id && not (List.mem (Ident.to_string short) avoid) then short
  else
    let recovers candidate =
      not (List.mem (Ident.to_string candidate) avoid) && resolves_to scope ~exists candidate id in
    (* The shortest spelling that recovers the name: through an import
       alias, which may also shadow its first component, or relative to
       an enclosing namespace, as [lazy_list.view] is within the theory
       declaring it; the canonical name only when none does. *)
    let components = Ident.components id in
    let rec suffixes = function
      | [] -> []
      | _ :: rest -> (if rest = [] then [] else [Ident.make rest]) @ suffixes rest in
    let rec remove_prefix prefix path = match prefix, path with
      | [], rest -> Some rest
      | a :: prefix, b :: path when a = b -> remove_prefix prefix path
      | _ -> None in
    let aliases = List.filter_map (fun (alias, path) ->
        match remove_prefix (Ident.components path) components with
        | Some (_ :: _ as rest) -> Some (Ident.make (alias :: rest))
        | Some [] | None -> None) scope.aliases in
    let compare_name a b = compare
        (List.length (Ident.components a), String.length (Ident.to_string a), Ident.to_string a)
        (List.length (Ident.components b), String.length (Ident.to_string b), Ident.to_string b) in
    List.sort_uniq compare_name (aliases @ suffixes components)
    |> List.find_opt recovers |> Option.value ~default:id

let display ?avoid scope ~exists name =
  match Ident.of_string_opt name with
  | Some id -> Ident.to_string (shorten ?avoid scope ~exists id)
  | None -> name

(** A namespace contributes syntax only when it is lexically enclosing or
    explicitly opened. Aliasing by itself does not open a namespace. *)
let visible scope path =
  List.mem (Ident.components path) (enclosing scope)
  || List.exists (fun opened -> Ident.components opened = Ident.components path) (scope.opened @ scope.pervasive)

let visible_within root scope =
  let rec inside = function
    | [], _ :: _ -> true
    | outer :: root, component :: path -> String.equal outer component && inside (root, path)
    | _ :: _, [] | [], [] -> false in
  let root = Ident.components root in
  List.filter (fun path -> inside (root, path))
    (enclosing scope @ List.map Ident.components (scope.opened @ scope.pervasive))
  |> List.sort_uniq compare |> List.map Ident.make

(* [lookup] finds a spelling only as a name beneath a path it searches, the
   root among them, or as such a name that omits nested declarations: where
   the members of [P.Q] are also those of [P], the name [P.Q.x] is [P.x] as
   well. So each name is read with every omission, and what each reading
   leaves beneath a searched path is recorded; a spelling that begins with an
   alias is sought only where the alias leads. Which of several paths or
   declarations answers is left to [lookup], and so is every spelling where
   a path is no namespace, as [lookup] refuses it. *)
let may_resolve scope ~exists names =
  let searched = Hashtbl.create 64 and omitted = Hashtbl.create 64 in
  let paths = scope.inherited @ List.concat (nested_levels scope scope.inherited)
              @ List.map Ident.components (scope.opened @ scope.pervasive) in
  List.iter (fun path -> Hashtbl.replace searched (path_key path) ()) (enclosing scope @ paths);
  Names.iter (fun path inner -> List.iter (fun inner -> Hashtbl.add omitted (path_key inner) path) inner) scope.nested;
  let readings = Hashtbl.create 1024 and spellings = Hashtbl.create 1024 in
  let rec read name =
    let rec each from = match String.index_from_opt name from '.' with
      | None -> ()
      | Some dot ->
          let path = String.sub name 0 dot in
          let rest () = String.sub name (dot + 1) (String.length name - dot - 1) in
          if Hashtbl.mem searched path then Hashtbl.replace spellings (rest ()) ();
          List.iter (fun outer ->
              let reading = outer ^ "." ^ rest () in
              if not (Hashtbl.mem readings reading) then begin
                Hashtbl.add readings reading (); read reading
              end) (Hashtbl.find_all omitted path);
          each (dot + 1) in
    each 0 in
  names read;
  let refused = List.exists (fun path -> match Ident.qualified (Ident.make path) (Ident.make path) with
      | Ok _ -> false
      | Error _ -> true) paths in
  let found spelling = exists spelling || Hashtbl.mem readings spelling in
  fun id ->
    let spelling = Ident.to_string id in
    match Ident.components id with
    | first :: _ :: _ when List.mem_assoc first scope.aliases -> exists spelling || found (Ident.to_string (expand scope id))
    | _ -> refused || Hashtbl.mem spellings spelling || found spelling

let prelude = Theory_name.of_string "Prelude.Prelude"

let in_prelude name = match Theory_name.components name with "Prelude" :: _ -> true | [] | _ :: _ -> false

(** Whether some theory of this scope's exports re-exports the prelude, so
    that the prelude's namespaces are there to open. *)
let knows_prelude scope = Names.mem (Theory_name.to_string prelude) scope.exports

let pervade name scope =
  if in_prelude name || not (knows_prelude scope) then scope
  else { scope with pervasive = reexported scope (Theory_name.to_ident prelude) }

let needs_prelude name scope = not (in_prelude name) && not (knows_prelude scope)

let explicit scope = { scope with pervasive = [] }

let members path scope = {scope with current = Ident.components path; outer = enclosing scope; inherited = []}

let inherit_members path scope =
  let path = Ident.components path in
  if List.mem path scope.inherited then scope else {scope with inherited = scope.inherited @ [path]}

let nest_members path inner scope =
  let key = path_key (Ident.components path) and inner = Ident.components inner in
  { scope with nested = Names.update key (function
        | None -> Some [inner]
        | Some previous -> Some (List.sort_uniq compare_path (inner :: previous))) scope.nested }

(* Both lists are in increasing order without repetition, as every list of
   a scope's [nested] and [exports] is, so their union in that order is
   merged in one pass, and is either one alone when it holds the other:
   that one is kept, physically, so that a join of tables one of which
   holds the other is that table, sharing its structure. *)
let union_sorted compare _ left right =
  if left == right then Some left else
  (* Whether each side has an entry the other lacks. *)
  let rec merge merged left_adds right_adds left right = match left, right with
    | [], [] -> merged, left_adds, right_adds
    | [], _ :: _ -> List.rev_append right merged, left_adds, true
    | _ :: _, [] -> List.rev_append left merged, true, right_adds
    | first :: rest, other :: others ->
        let order = compare first other in
        if order = 0 then merge (first :: merged) left_adds right_adds rest others
        else if order < 0 then merge (first :: merged) true right_adds rest right
        else merge (other :: merged) left_adds true left others in
  let merged, left_adds, right_adds = merge [] false false left right in
  Some (if not right_adds then left else if not left_adds then right else List.rev merged)

let keep_nested ~from scope =
  if scope.nested == from.nested then scope
  else { scope with nested = Names.union (union_sorted compare_path) scope.nested from.nested }

let add_export theory target exports =
  Names.update (Ident.to_string theory) (function
      | None -> Some [target]
      | Some previous -> Some (List.sort_uniq Ident.compare (target :: previous))) exports

let exports scope =
  List.map (fun (theory, targets) -> Theory_name.of_string theory, List.map Theory_name.of_ident targets) (Names.bindings scope.exports)

let inherit_exports sources scope =
  let exports = List.fold_left (fun exports source ->
      if exports == source.exports then exports else Names.union (union_sorted Ident.compare) exports source.exports)
      scope.exports sources in
  List.fold_left (fun scope source -> keep_nested ~from:source scope) {scope with exports} sources

let import ~opened ~public ?alias path scope =
  let path = Ident.namespace path in
  let scope = if public then {scope with exports = add_export (Ident.make scope.current) path scope.exports} else scope in
  let scope = if opened then open_path path scope else scope in
  match alias with
  | None -> scope
  | Some name ->
      ignore (Ident.namespace (Ident.make [name]));
      {scope with aliases = (name, path) :: List.remove_assoc name scope.aliases}

(* {1 Theory images} *)

module C = Image_codec

let path writer = C.list C.string writer
let paths writer = C.list path writer
let names item writer map = C.list (C.pair C.string item) writer (Names.bindings map)
let read_path reader = C.read_list C.read_string reader
let read_paths reader = C.read_list read_path reader
let read_names item reader =
  List.fold_left (fun map (key, value) -> Names.add key value map) Names.empty
    (C.read_list (C.read_pair C.read_string item) reader)

(* A list of [nested] or [exports] as recorded, which must be in increasing
   order without repetition, as {!union_sorted} merges them. *)
let read_increasing compare item reader =
  let entries = C.read_list item reader in
  let rec increasing = function
    | first :: (second :: _ as rest) -> compare first second < 0 && increasing rest
    | [] | [_] -> true in
  if increasing entries then entries else C.malformed "scope list out of order"

let read_nested = read_names (read_increasing compare_path read_path)
let read_exports = read_names (read_increasing Ident.compare C.read_ident)

let write writer scope =
  path writer scope.current; paths writer scope.outer; paths writer scope.inherited;
  names paths writer scope.nested;
  C.list C.ident writer scope.opened; C.list C.ident writer scope.pervasive;
  C.list (C.pair C.string C.ident) writer scope.aliases; path writer scope.hidden;
  names (C.list C.ident) writer scope.exports

let read reader =
  let current = read_path reader in
  let outer = read_paths reader in
  let inherited = read_paths reader in
  let nested = read_nested reader in
  let opened = C.read_list C.read_ident reader in
  let pervasive = C.read_list C.read_ident reader in
  let aliases = C.read_list (C.read_pair C.read_string C.read_ident) reader in
  let hidden = read_path reader in
  let exports = read_exports reader in
  {current; outer; inherited; nested; opened; pervasive; aliases; hidden; exports}

(* Each field is recorded again only where it is not physically the
   previous scope's, as consecutive commands' scopes mostly share them. *)
let write_since ~previous writer scope =
  let field get write = match previous with
    | Some previous when get previous == get scope -> C.int writer 0
    | _ -> C.int writer 1; write writer (get scope) in
  field (fun scope -> scope.current) path; field (fun scope -> scope.outer) paths;
  field (fun scope -> scope.inherited) paths; field (fun scope -> scope.nested) (names paths);
  field (fun scope -> scope.opened) (C.list C.ident); field (fun scope -> scope.pervasive) (C.list C.ident);
  field (fun scope -> scope.aliases) (C.list (C.pair C.string C.ident)); field (fun scope -> scope.hidden) path;
  field (fun scope -> scope.exports) (names (C.list C.ident))

let read_since ~previous reader =
  let field get read = match C.read_int reader with
    | 0 -> (match previous with Some previous -> get previous | None -> C.malformed "scope with no previous scope")
    | 1 -> read reader
    | _ -> C.malformed "scope field" in
  let current = field (fun scope -> scope.current) read_path in
  let outer = field (fun scope -> scope.outer) read_paths in
  let inherited = field (fun scope -> scope.inherited) read_paths in
  let nested = field (fun scope -> scope.nested) read_nested in
  let opened = field (fun scope -> scope.opened) (C.read_list C.read_ident) in
  let pervasive = field (fun scope -> scope.pervasive) (C.read_list C.read_ident) in
  let aliases = field (fun scope -> scope.aliases) (C.read_list (C.read_pair C.read_string C.read_ident)) in
  let hidden = field (fun scope -> scope.hidden) read_path in
  let exports = field (fun scope -> scope.exports) read_exports in
  {current; outer; inherited; nested; opened; pervasive; aliases; hidden; exports}
