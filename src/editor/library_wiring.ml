(** Structural library coverage, using the same outer parser as checking.
    No theorem is replayed: this gate can run before any proof is checked. *)
open Graded

[@@@warning "+4"]

module Names = Set.Make (String)

type report = { theories : int; directories : int; reachable : int; errors : string list }

type tree = {
  theories : string -> string list;
  directories : string -> string list;
  exists : string -> bool;
  header : string -> (Theory_syntax.t, string) result;
}

let parent name =
  Option.fold ~none:"" ~some:(fun dot -> String.sub name 0 dot) (String.rindex_opt name '.')

let last name =
  Option.fold ~none:name ~some:(fun dot -> String.sub name (dot + 1) (String.length name - dot - 1))
    (String.rindex_opt name '.')

let in_prelude name = Namespace.in_prelude (Theory_name.of_string name)

(* The theories directly in the root outside the prelude: the library's
   owner alone, in a library whose root is complete. *)
let root_theories tree = List.filter (fun name -> not (in_prelude name)) (tree.theories "")

(* A directory's owner: the theory named after it, and for the root, which
   has no name, the one theory it holds outside the prelude. *)
let owner tree directory =
  if directory <> "" then Some (directory ^ "." ^ last directory)
  else match root_theories tree with
    | [name] -> Some name
    | [] | _ :: _ :: _ -> None

let is_owner tree name = owner tree (parent name) = Some name

let imports (document : Theory_syntax.t) =
  List.map (fun (import : Theory_syntax.import) -> Theory_name.to_string import.path) document.imports

(* A theory's own defects: its header names it by its path, only owners
   import publicly, and what it imports exists, outside the prelude only
   when it is outside the prelude itself. *)
let theory_errors tree name (document : Theory_syntax.t) =
  let actual = Theory_name.to_string document.name in
  (if actual <> name then [name ^ ": declares theory " ^ actual] else [])
  @ (if is_owner tree name then [] else
       List.filter_map (fun (import : Theory_syntax.import) ->
           if import.public then Some (name ^ ": public import outside a directory owner: "
                                       ^ Theory_name.to_string import.path) else None) document.imports)
  @ List.concat_map (fun target ->
      (if tree.exists target then [] else [name ^ ": unknown import " ^ target])
      @ (if in_prelude name && not (in_prelude target) then [name ^ ": prelude imports outside itself: " ^ target] else []))
    (imports document)

(* What a directory's owner must export: the directory's other theories that
   are not themselves directories, the owners of its subdirectories other
   than the implicit prelude's, and a standalone theory the directory grew
   from, which keeps its name. *)
let children tree directory own =
  let subdirectories = tree.directories directory in
  let leaves = List.filter (fun name -> name <> own && not (List.mem name subdirectories)) (tree.theories directory) in
  let descendants = List.filter_map (fun child -> if child = "Prelude" then None else owner tree child) subdirectories in
  let original = if directory <> "" && tree.exists directory then [directory] else [] in
  List.sort_uniq String.compare (leaves @ descendants @ original)

let owner_errors tree directory =
  match owner tree directory with
  | None ->
      let held = root_theories tree in
      [Printf.sprintf "library root: holds %s outside the prelude; it holds one theory, the library's owner"
         (if held = [] then "no theory" else String.concat ", " held)]
  | Some name when not (tree.exists name) -> [directory ^ ": missing directory owner " ^ name]
  | Some name ->
      match tree.header name with
      | Error message -> [name ^ ": " ^ message]
      | Ok document ->
          let actual = imports document and expected = children tree directory name in
          List.filter_map (fun target ->
              if List.mem target actual then None else Some (name ^ ": missing public import " ^ target)) expected
          @ List.filter_map (fun target ->
              if List.mem target expected then None else Some (name ^ ": unexpected import " ^ target)) actual
          @ (if actual <> List.sort_uniq String.compare actual then [name ^ ": imports must be unique and alphabetised"] else [])
          @ List.filter_map (fun (import : Theory_syntax.import) ->
              if import.public then None else Some (name ^ ": private import " ^ Theory_name.to_string import.path)) document.imports
          @ (if List.for_all (fun (command : Theory_syntax.command) ->
                match[@warning "-4"] command.node with Theory_syntax.Import _ -> true | _ -> false) document.commands
             then [] else [name ^ ": directory owner declares more than imports"])

let rec ancestors directory = if directory = "" then [""] else directory :: ancestors (parent directory)

let analyse documents =
  let errors = ref [] in
  let error message = errors := message :: !errors in
  let names = List.map fst documents in
  let known = Names.of_list names in
  if not (Names.mem (Theory_name.to_string Namespace.prelude) known) then
    error ("missing implicit prelude " ^ Theory_name.to_string Namespace.prelude);
  let declared = Hashtbl.create (List.length names) in
  List.iter (fun (name, (document : Theory_syntax.t)) ->
      let actual = Theory_name.to_string document.name in
      match Hashtbl.find_opt declared actual with
      | None -> Hashtbl.add declared actual name
      | Some previous -> error ("duplicate theory " ^ actual ^ ": " ^ previous ^ " and " ^ name)) documents;
  let directories = List.fold_left (fun all name ->
      List.fold_left (fun all directory -> if directory = "" then all else Names.add directory all)
        all (ancestors (parent name))) Names.empty names in
  let within directory candidates = List.filter (fun name -> parent name = directory) candidates in
  let tree = {
    theories = (fun directory -> within directory names);
    directories = (fun directory -> within directory (Names.elements directories));
    exists = (fun name -> Names.mem name known);
    header = (fun name -> match List.assoc_opt name documents with
      | Some document -> Ok document | None -> Error "no such theory");
  } in
  List.iter (fun (name, document) -> List.iter error (theory_errors tree name document)) documents;
  List.iter (fun directory -> List.iter error (owner_errors tree directory)) ("" :: Names.elements directories);
  let table = Hashtbl.create (List.length names) in
  List.iter (fun (name, document) ->
      Hashtbl.replace table name
        (if in_prelude name then imports document else Theory_name.to_string Namespace.prelude :: imports document))
    documents;
  let done_ = Hashtbl.create (List.length names) in
  let rec visit active name =
    if List.mem name active then error ("import cycle: " ^ String.concat " -> " (List.rev (name :: active)))
    else if not (Hashtbl.mem done_ name) then begin
      Hashtbl.add done_ name ();
      List.iter (visit (name :: active)) (Option.value ~default:[] (Hashtbl.find_opt table name))
    end in
  List.iter (visit []) names;
  let reached = ref Names.empty in
  let rec reach name =
    if not (Names.mem name !reached) then begin
      reached := Names.add name !reached;
      List.iter reach (Option.value ~default:[] (Hashtbl.find_opt table name))
    end in
  (* Without an owner the root's defect is reported; reachability from no
     theory would only repeat it for every theory. *)
  Option.iter (fun root ->
      reach root;
      List.iter (fun name ->
          if not (Names.mem name !reached) then error (name ^ ": unreachable from the library's owner " ^ root)) names)
    (owner tree "");
  { theories = List.length names; directories = Names.cardinal directories;
    reachable = Names.cardinal (Names.inter known !reached); errors = List.sort_uniq String.compare !errors }

let parse path =
  let text = In_channel.with_open_text path In_channel.input_all in
  match Theory_syntax.parse (Source.make ~uri:(Workspace.uri_of_path path) ~version:0 text) with
  | Ok document -> Ok document
  | Error failure -> Error (Diagnostic.to_string (Theory_syntax.summary failure))

let audit root =
  let errors = ref [] in
  let documents = Library_validation.source_files root |> List.filter_map (fun path ->
      let relative = String.sub path (String.length root + 1) (String.length path - String.length root - 1) in
      let name = Filename.chop_suffix relative ".grd" |> String.split_on_char '/' |> String.concat "." in
      match parse path with
      | Ok document -> Some (name, document)
      | Error message -> errors := message :: !errors; None) in
  let report = analyse documents in
  {report with errors = List.sort_uniq String.compare (!errors @ report.errors)}

let path_of root name = Filename.concat root (String.concat "/" (String.split_on_char '.' name))

let join directory entry = if directory = "" then entry else directory ^ "." ^ entry

(* The physical entries of a directory: theories by name, and directories,
   leaving out dot entries, links and special files. *)
let entries root directory =
  let path = if directory = "" then root else path_of root directory in
  match Sys.readdir path with
  | exception Sys_error _ -> [], []
  | found ->
      Array.fold_left (fun (theories, directories) entry ->
          if String.starts_with ~prefix:"." entry then theories, directories else
          match (Unix.lstat (Filename.concat path entry)).Unix.st_kind with
          | Unix.S_REG when Filename.check_suffix entry ".grd" ->
              join directory (Filename.chop_suffix entry ".grd") :: theories, directories
          | Unix.S_DIR -> theories, join directory entry :: directories
          | Unix.S_REG | Unix.S_CHR | Unix.S_BLK | Unix.S_LNK | Unix.S_FIFO | Unix.S_SOCK -> theories, directories
          | exception Unix.Unix_error _ -> theories, directories) ([], []) found

let disk ?(changes = []) root =
  let removed name = match List.assoc_opt name changes with Some None -> true | Some (Some _) | None -> false in
  let added = List.filter_map (fun (name, header) -> Option.map (fun _ -> name) header) changes in
  let rec holds_theory directory =
    List.exists (fun name -> String.starts_with ~prefix:(directory ^ ".") name) added
    || (let theories, directories = entries root directory in
        List.exists (fun name -> not (removed name)) theories || List.exists holds_theory directories) in
  let theories directory =
    List.sort_uniq String.compare
      (List.filter (fun name -> not (removed name)) (fst (entries root directory))
       @ List.filter (fun name -> parent name = directory) added) in
  let directories directory =
    (* An added theory brings each directory on its path. *)
    let brought = List.filter_map (fun name ->
        List.find_opt (fun ancestor -> ancestor <> directory && parent ancestor = directory) (ancestors (parent name))) added in
    List.sort_uniq String.compare (List.filter holds_theory (snd (entries root directory)) @ brought) in
  let exists name = match List.assoc_opt name changes with
    | Some header -> Option.is_some header
    | None -> (try (Unix.lstat (path_of root name ^ ".grd")).Unix.st_kind = Unix.S_REG with Unix.Unix_error _ -> false) in
  let header name = match List.assoc_opt name changes with
    | Some (Some document) -> Ok document
    | Some None -> Error "removed"
    | None -> try parse (path_of root name ^ ".grd") with Sys_error message -> Error message in
  {theories; directories; exists; header}

let is_library root = Sys.file_exists (Filename.concat root (Workspace.file Namespace.prelude))

let holds tree directory = directory = "" || tree.theories directory <> [] || tree.directories directory <> []

(* A theory's file name as words, each beginning at a capital that follows
   a lower-case letter or digit, or that begins a capitalised word after an
   acronym: [InjectionFormula] is [Injection] then [Formula], and [AESKey] is
   [AES] then [Key]. *)
let words leaf =
  let upper c = Char.uppercase_ascii c = c && Char.lowercase_ascii c <> c
  and lower c = Char.lowercase_ascii c = c && Char.uppercase_ascii c <> c in
  let length = String.length leaf in
  let parts = ref [] and current = Buffer.create 16 in
  String.iteri (fun index c ->
      let begins = index > 0 && upper c
                   && (not (upper leaf.[index - 1]) || (index + 1 < length && lower leaf.[index + 1])) in
      if begins then begin parts := Buffer.contents current :: !parts; Buffer.clear current end;
      Buffer.add_char current c) leaf;
  List.rev (Buffer.contents current :: !parts)

(* The subject a theory's file name begins with: its first word. *)
let subject name = match words (last name) with first :: _ -> first | [] -> last name

(* The theories of a directory other than its owner that begin with the
   same subject as the theory named, when there are several. *)
let family tree name =
  let directory = parent name in
  let members = List.filter (fun other -> owner tree directory <> Some other && subject other = subject name)
      (tree.theories directory) in
  if List.length members > 1 then members else []

(* The names a theory's commands declare: lemmas, fact bindings, and the
   first name each declaration writes after its keywords and any
   parenthesised annotation, as [def name] and [fun (at grade C) name].
   A command exempted from documentation is generated material, whose names
   are those of its external source, and is left out. *)
let declared (document : Theory_syntax.t) =
  let first_name (range : Source.range) =
    let rec skip_keywords = function
      | (token : Lexer.token) :: rest when List.mem (Lexer.spelling token) Keywords.commands -> skip_keywords rest
      | tokens -> tokens in
    let rec close depth = function
      | (token : Lexer.token) :: rest ->
          let spelling = Lexer.spelling token in
          if spelling = "(" then close (depth + 1) rest
          else if spelling = ")" then (if depth = 1 then rest else close (depth - 1) rest)
          else close depth rest
      | [] -> [] in
    match skip_keywords (try Array.to_list (Lexer.scan range) with Lexer.Error _ -> []) with
    | (token : Lexer.token) :: rest when Lexer.spelling token = "(" ->
        (match close 1 rest with first :: _ -> Lexer.name_text first.kind | [] -> None)
    | first :: _ -> Lexer.name_text first.kind
    | [] -> None in
  List.filter_map (fun (command : Theory_syntax.command) ->
      if Option.is_some (Pragma.allows Missing_documentation command.pragmas) then None
      else match command.node with
      | Lemma lemma -> Some (Ident.to_string lemma.name)
      | Lemmas binding -> Some (Ident.to_string binding.name)
      | Declaration (_, range)
      | Specification {declaration = range; _} | Corecursive_function {declaration = range; _}
      | Recursive_function {declaration = range; _} | Quotient {declaration = range; _} -> first_name range
      | Scope _ | Import _ | Notepad _ | Locale _ | Context _ | Bundle _ | Interpretation _ | Instance _
      | Proved_deriving _ | ML _ | Method _ | Macro _ | Heading _ -> None) document.commands

(* The library's naming and placement conventions, as they stand at the
   named theories and their directories: a subject prefix shared by several
   theories of one directory, a directory holding one theory, an ordinary
   theory importing a directory's owner, and a declaration name abbreviating
   an operation word or spelling a word the American way. Each is keyed by
   what it concerns, with the members of a family, so that a change can be
   told from what it inherits. A directory holding one theory is reported
   but never refused: a new subject directory begins with its first theory. *)
type finding = { key : string; members : string list; refused : bool; message : string }

let convention_findings tree names =
  let present = List.filter tree.exists names in
  let families = List.filter_map (fun name ->
      match family tree name with
      | [] -> None
      | members ->
          let directory = parent name in
          let message = Printf.sprintf "%s: %s share the subject prefix %s; put them in a subject directory %s"
              (if directory = "" then "library root" else directory) (String.concat ", " members) (subject name)
              (join directory (subject name)) in
          Some {key = "family " ^ directory ^ " " ^ subject name; members; refused = true; message}) present in
  let single = List.filter_map (fun name ->
      let directory = parent name in
      if directory = "" then None
      else match owner tree directory with
        | Some own -> (match children tree directory own with
            | [only] when tree.directories directory = [] ->
                let message = Printf.sprintf "%s: the directory holds the one theory %s; a standalone theory needs no directory" directory only in
                Some {key = "single " ^ directory; members = []; refused = false; message}
            | _ -> None)
        | None -> None) present in
  let per_theory = List.concat_map (fun name ->
      match tree.header name with
      | Error _ -> []
      | Ok document ->
          let umbrellas = if is_owner tree name then [] else
              List.filter_map (fun target ->
                  if not (in_prelude target) && tree.exists target && is_owner tree target then
                    Some {key = "import " ^ target; members = []; refused = true;
                          message = Printf.sprintf "%s: imports the directory owner %s rather than the theories that own what it uses" name target}
                  else None) (imports document) in
          let named = List.concat_map (fun declaration ->
              let parts = String.split_on_char '_' (last declaration) in
              let finding part message = {key = "name " ^ declaration ^ " " ^ part; members = []; refused = true; message} in
              List.filter_map (fun part -> Option.map (fun word ->
                  finding part (Printf.sprintf "%s: %s abbreviates %s as %s" name declaration word part))
                  (Word_conventions.abbreviation part)) parts
              @ List.filter_map (fun part -> Option.map (fun british ->
                  finding part (Printf.sprintf "%s: %s spells %s the American way" name declaration british))
                  (Word_conventions.british part)) parts)
              (declared document) in
          umbrellas @ named) present in
  families @ single @ per_theory

let conventions tree names =
  List.sort_uniq String.compare (List.map (fun finding -> finding.message) (convention_findings tree names))

let audit_change ~before ~after names =
  let own = List.concat_map (fun name ->
      if not (after.exists name) then [] else
      match after.header name with
      | Ok document -> theory_errors after name document
      | Error message -> [name ^ ": " ^ message]) names in
  (* The directory of each changed theory, and each further ancestor while
     the one below it appears or disappears. *)
  let rec affected directory =
    directory :: (if directory <> "" && holds before directory <> holds after directory then affected (parent directory) else []) in
  let directories = List.sort_uniq String.compare (List.concat_map (fun name -> affected (parent name)) names)
    (* A directory that holds no theory now has no owner to check. *)
    |> List.filter (holds after) in
  (* A convention is broken by the change where it is broken after it and
     was not before it, wherever a moved theory's findings now lie: a
     family is broken anew when it gains a member. *)
  let kept = convention_findings before names in
  let broken = List.filter_map (fun finding ->
      if not finding.refused || List.exists (fun kept -> kept.key = finding.key
          && List.for_all (fun member -> List.mem member kept.members) finding.members) kept
      then None else Some finding.message) (convention_findings after names) in
  List.sort_uniq String.compare (own @ List.concat_map (owner_errors after) directories @ broken)
