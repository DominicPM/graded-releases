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
  governs : string -> bool;
  belongs : string -> bool;
  owned : string -> bool;
}

(* One root's theories and directories as its files give them, before the
   libraries' namespaces say whose each is. *)
type listing = {
  listed : string -> string list;
  subdirectories : string -> string list;  (** Those holding a theory at any depth. *)
  present : string -> bool;
  parsed : string -> (Theory_syntax.t, string) result;
}

(* The library a structure is audited in: its name and namespaces, every
   library resolved with it and its root, the library owning a name and,
   when known, whether one theory may import another. A root without a
   manifest is a library owning every name. *)
type scope = {
  library : string;
  namespaces : string list;
  roots : (string * string) list;
  owner : string -> string option;
  admits : (importer:string -> string -> (unit, string) result) option;
}

let lone root = {library = ""; namespaces = []; roots = ["", root]; owner = (fun _ -> Some ""); admits = None}

let of_library libraries =
  let current = Library.current libraries in
  let owner name = Option.bind (Theory_name.of_string_opt name) (fun name ->
      Option.map (fun (manifest : Library.manifest) -> manifest.name) (Library.owner libraries name)) in
  let admits ~importer imported =
    Library.admits libraries ~importer:(Theory_name.of_string importer) (Theory_name.of_string imported) in
  {library = current.name; namespaces = List.map Theory_name.to_string current.namespaces;
   roots = List.map (fun (manifest : Library.manifest) -> manifest.name, Library.root libraries manifest.name)
       (Library.libraries libraries);
   owner; admits = Some admits}

(* A workspace's library, whose imports its checking admits. *)
let of_workspace workspace = match Workspace.library workspace with
  | None -> lone (Workspace.root workspace)
  | Some library ->
      {library; namespaces = []; roots = Workspace.library_roots workspace;
       owner = (fun name -> Option.bind (Theory_name.of_string_opt name) (Workspace.library_owner workspace));
       admits = None}

let parent name =
  Option.fold ~none:"" ~some:(fun dot -> String.sub name 0 dot) (String.rindex_opt name '.')

let last name =
  Option.fold ~none:name ~some:(fun dot -> String.sub name (dot + 1) (String.length name - dot - 1))
    (String.rindex_opt name '.')

let in_prelude name = Namespace.in_prelude (Theory_name.of_string name)

let prelude = Theory_name.to_string Namespace.prelude

let rec ancestors directory = if directory = "" then [""] else directory :: ancestors (parent directory)

(* The library's view of the roots: each root contributes the theories its
   library owns and the directories holding one, so that a directory's owner
   sees the subtrees that the libraries it requires own beneath it. A
   library governs the directories it owns and, when it supplies the
   prelude, the root. *)
let tree_of scope listings =
  let mine library name = scope.owner name = Some library in
  (* Whether a library holds a directory is asked of every ancestor of every
     theory a check names, so each answer is kept for the tree's life. *)
  let held = Hashtbl.create 256 in
  let rec holds library (listing : listing) directory =
    match Hashtbl.find_opt held (library, directory) with
    | Some answer -> answer
    | None ->
        let answer = mine library directory || List.exists (mine library) (listing.listed directory)
                     || List.exists (holds library listing) (listing.subdirectories directory) in
        Hashtbl.replace held (library, directory) answer;
        answer in
  let across select =
    List.sort_uniq String.compare (List.concat_map (fun (library, listing) -> select library listing) listings) in
  let at name read fallback = match scope.owner name with
    | Some library -> Option.fold ~none:fallback ~some:read (List.assoc_opt library listings)
    | None -> fallback in
  {theories = (fun directory -> across (fun library listing -> List.filter (mine library) (listing.listed directory)));
   directories = (fun directory ->
       across (fun library listing -> List.filter (holds library listing) (listing.subdirectories directory)));
   exists = (fun name -> at name (fun listing -> listing.present name) false);
   header = (fun name -> at name (fun listing -> listing.parsed name) (Error "no library owns it"));
   governs = (fun directory -> mine scope.library (if directory = "" then prelude else directory));
   belongs = mine scope.library;
   owned = (fun name -> Option.is_some (scope.owner name))}

(* The theories directly in the root outside the prelude: the library's
   owner alone, in a library whose root is complete. *)
let root_theories tree = List.filter (fun name -> not (in_prelude name) && tree.belongs name) (tree.theories "")

(* A directory's owner: the theory named after it, and for the root, which
   has no name, the one theory it holds outside the prelude when the
   library governs it. *)
let owner tree directory =
  if directory <> "" then Some (directory ^ "." ^ last directory)
  else if not (tree.governs "") then None
  else match root_theories tree with
    | [name] -> Some name
    | [] | _ :: _ :: _ -> None

let is_owner tree name = owner tree (parent name) = Some name

(* The theories every theory of a library is reached from: its owner when
   it governs its root, and otherwise its namespaces' owners, each the
   namespace's own theory or the theory named after its directory, among
   the theories [known]. *)
let starting_points tree namespaces known =
  if tree.governs "" then Option.to_list (owner tree "")
  else List.concat_map (fun namespace -> List.filter known [namespace; namespace ^ "." ^ last namespace]) namespaces

let imports (document : Theory_syntax.t) =
  List.map (fun (import : Theory_syntax.import) -> Theory_name.to_string import.path) document.imports

(* A theory's own defects: its header names it by its path, only owners
   import publicly, and what it imports exists, may be imported from its
   library when that is known, and lies outside the prelude only when the
   theory is outside it itself. An import that no library resolved here
   owns, when admission is not known, is left to checking, which refuses it
   at the import and names the requirement to add. *)
let theory_errors ?admits tree name (document : Theory_syntax.t) =
  let actual = Theory_name.to_string document.name in
  (if actual <> name then [name ^ ": declares theory " ^ actual] else [])
  @ (if is_owner tree name then [] else
       List.filter_map (fun (import : Theory_syntax.import) ->
           if import.public then Some (name ^ ": public import outside a directory owner: "
                                       ^ Theory_name.to_string import.path) else None) document.imports)
  @ List.concat_map (fun target ->
      match Option.map (fun admits -> admits ~importer:name target) admits with
      | Some (Error message) -> [name ^ ": " ^ message]
      | Some (Ok ()) | None ->
          (if tree.exists target || (Option.is_none admits && not (tree.owned target)) then []
           else [name ^ ": unknown import " ^ target])
          @ (if in_prelude name && not (in_prelude target) then [name ^ ": prelude imports outside itself: " ^ target] else []))
    (imports document)

(* What a directory's owner must export: the directory's other theories that
   are not themselves directories, the owners of its subdirectories other
   than the implicit prelude's, and a standalone theory the directory grew
   from, which keeps its name. *)
let children tree directory own =
  let subdirectories = List.filter tree.owned (tree.directories directory) in
  let leaves = List.filter (fun name -> name <> own && not (List.mem name subdirectories)) (tree.theories directory) in
  let descendants = List.filter_map (fun child -> if child = "Prelude" then None else owner tree child) subdirectories in
  let original = if directory <> "" && tree.exists directory then [directory] else [] in
  List.sort_uniq String.compare (leaves @ descendants @ original)

let owner_errors tree directory =
  if not (tree.governs directory) then [] else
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

(* A root's listing from its parsed theories. *)
let documents_listing documents =
  let names = List.map fst documents in
  let known = Names.of_list names in
  let directories = List.fold_left (fun all name ->
      List.fold_left (fun all directory -> if directory = "" then all else Names.add directory all)
        all (ancestors (parent name))) Names.empty names in
  let group members =
    let table = Hashtbl.create 256 in
    List.iter (fun name -> Hashtbl.add table (parent name) name) members;
    fun directory -> List.sort String.compare (Hashtbl.find_all table directory) in
  let headers = Hashtbl.create (List.length documents) in
  List.iter (fun (name, document) -> if not (Hashtbl.mem headers name) then Hashtbl.add headers name document) documents;
  {listed = group names; subdirectories = group (Names.elements directories);
   present = (fun name -> Names.mem name known);
   parsed = (fun name -> match Hashtbl.find_opt headers name with
     | Some document -> Ok document | None -> Error "no such theory")}

(* The defects of a library's own theories, given by name with their
   headers, in the view [tree] gives of it and its requirements. *)
let analyse_in scope tree documents =
  let errors = ref [] in
  let error message = errors := message :: !errors in
  let names = List.map fst documents in
  let known = Names.of_list names in
  (match scope.owner prelude with
   | Some library when library = scope.library ->
       if not (Names.mem prelude known) then error ("missing implicit prelude " ^ prelude)
   | Some _ ->
       (* Every theory outside the prelude imports it implicitly. *)
       Option.iter (fun admits ->
           match List.find_opt (fun name -> not (in_prelude name)) names with
           | None -> ()
           | Some importer -> match admits ~importer prelude with
             | Ok () -> ()
             | Error message -> error ("library root: the implicit prelude cannot be imported: " ^ message)) scope.admits
   | None -> error ("missing implicit prelude " ^ prelude ^ ": no library owns it"));
  let declared = Hashtbl.create (List.length names) in
  List.iter (fun (name, (document : Theory_syntax.t)) ->
      let actual = Theory_name.to_string document.name in
      match Hashtbl.find_opt declared actual with
      | None -> Hashtbl.add declared actual name
      | Some previous -> error ("duplicate theory " ^ actual ^ ": " ^ previous ^ " and " ^ name)) documents;
  (* The directories the library governs: those holding its theories, and
     those beneath them that only the libraries it requires fill. *)
  let governed = List.fold_left (fun all name ->
      List.fold_left (fun all directory -> if directory <> "" && tree.governs directory then Names.add directory all else all)
        all (ancestors (parent name))) Names.empty names in
  let rec expand found directory =
    List.fold_left (fun found below ->
        if tree.governs below && not (Names.mem below found) then expand (Names.add below found) below else found)
      found (tree.directories directory) in
  let governed = Names.fold (fun directory found -> expand found directory) governed governed in
  List.iter (fun (name, document) -> List.iter error (theory_errors ?admits:scope.admits tree name document)) documents;
  List.iter (fun directory -> List.iter error (owner_errors tree directory)) ("" :: Names.elements governed);
  let table = Hashtbl.create (List.length names) in
  List.iter (fun (name, document) ->
      Hashtbl.replace table name (if in_prelude name then imports document else prelude :: imports document))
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
  (* Everything is reached from the library's owner when it governs its
     root, and otherwise from its namespaces' owners. Without them their
     defects are reported; reachability from no theory would only repeat
     them for every theory. *)
  let starts = starting_points tree scope.namespaces (fun name -> Names.mem name known) in
  let from = if tree.governs "" then "the library's owner " ^ String.concat "" starts
    else "the owners of the library's namespaces, " ^ String.concat ", " starts in
  if starts <> [] then begin
    List.iter reach starts;
    List.iter (fun name -> if not (Names.mem name !reached) then error (name ^ ": unreachable from " ^ from)) names
  end;
  { theories = List.length names; directories = Names.cardinal governed;
    reachable = Names.cardinal (Names.inter known !reached); errors = List.sort_uniq String.compare !errors }

let analyse documents =
  let scope = lone "" in
  analyse_in scope (tree_of scope ["", documents_listing documents]) documents

let parse path =
  let text = In_channel.with_open_text path In_channel.input_all in
  match Theory_syntax.parse (Source.make ~uri:(Workspace.uri_of_path path) ~version:0 text) with
  | Ok document -> Ok document
  | Error failure -> Error (Diagnostic.to_string (Theory_syntax.summary failure))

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

(* A root's listing from its files, as it will be once [changes] apply. *)
let disk_listing ?(changes = []) root =
  let changed = Hashtbl.create (List.length changes) in
  List.iter (fun (name, header) -> if not (Hashtbl.mem changed name) then Hashtbl.add changed name header) changes;
  let change name = Hashtbl.find_opt changed name in
  let removed name = match change name with Some None -> true | Some (Some _) | None -> false in
  let added = List.filter_map (fun (name, header) -> Option.map (fun _ -> name) header) changes in
  (* A listing is read for one check, during which the files it lists stay
     as they were read: each directory is read once. *)
  let read = Hashtbl.create 256 in
  let entries root directory = match Hashtbl.find_opt read directory with
    | Some found -> found
    | None -> let found = entries root directory in Hashtbl.replace read directory found; found in
  let holding = Hashtbl.create 256 in
  let rec holds_theory directory =
    match Hashtbl.find_opt holding directory with
    | Some answer -> answer
    | None ->
        let answer = List.exists (fun name -> String.starts_with ~prefix:(directory ^ ".") name) added
                     || (let theories, directories = entries root directory in
                         List.exists (fun name -> not (removed name)) theories || List.exists holds_theory directories) in
        Hashtbl.replace holding directory answer;
        answer in
  let listed directory =
    List.sort_uniq String.compare
      (List.filter (fun name -> not (removed name)) (fst (entries root directory))
       @ List.filter (fun name -> parent name = directory) added) in
  let subdirectories directory =
    (* An added theory brings each directory on its path. *)
    let brought = List.filter_map (fun name ->
        List.find_opt (fun ancestor -> ancestor <> directory && parent ancestor = directory) (ancestors (parent name))) added in
    List.sort_uniq String.compare (List.filter holds_theory (snd (entries root directory)) @ brought) in
  let present name = match change name with
    | Some header -> Option.is_some header
    | None -> (try (Unix.lstat (path_of root name ^ ".grd")).Unix.st_kind = Unix.S_REG with Unix.Unix_error _ -> false) in
  let parsed name = match change name with
    | Some (Some document) -> Ok document
    | Some None -> Error "removed"
    | None -> try parse (path_of root name ^ ".grd") with Sys_error message -> Error message in
  {listed; subdirectories; present; parsed}

(* The changes among these to the theories a library owns, which its root's
   listing takes. *)
let owned_changes scope library changes = List.filter (fun (name, _) -> scope.owner name = Some library) changes

(* The defects of a library's own theories among [documents], each named by
   its path beneath the root, with [errors] found reading them: a theory
   that another library or none owns is a defect, as is a namespace owning
   no theory. The other roots are listed by [listing]. *)
let audit_in scope ~listing documents errors =
  let errors = ref errors in
  (* A library's root holds exactly the theories its namespaces own. *)
  let own, foreign = List.partition (fun (name, _) -> scope.owner name = Some scope.library) documents in
  List.iter (fun (name, _) ->
      errors := (match scope.owner name with
        | None -> Printf.sprintf "%s: no namespace of %s owns it" name Library.manifest_file
        | Some library -> Printf.sprintf "%s: the library %s owns it, beneath its own root" name library)
                :: !errors) foreign;
  let under namespace name = name = namespace || String.starts_with ~prefix:(namespace ^ ".") name in
  List.iter (fun namespace ->
      if not (List.exists (fun (name, _) -> under namespace name) own) then
        errors := Printf.sprintf "%s: the namespace %s owns no theory" Library.manifest_file namespace :: !errors)
    scope.namespaces;
  let listings = List.map (fun (library, location) ->
      library, if library = scope.library then documents_listing own else listing library location) scope.roots in
  let report = analyse_in scope (tree_of scope listings) own in
  {report with errors = List.sort_uniq String.compare (!errors @ report.errors)}

(* Every physical source beneath a root, by the name its path gives, parsed,
   with the failures to parse, leaving out those [skip] names; a root that
   does not exist holds none. *)
let sources ?(skip = fun _ -> false) root =
  if not (Sys.file_exists root) then [], [] else
  let documents, errors = List.fold_left (fun (documents, errors) path ->
      let relative = String.sub path (String.length root + 1) (String.length path - String.length root - 1) in
      let name = Filename.chop_suffix relative ".grd" |> String.split_on_char '/' |> String.concat "." in
      if skip name then documents, errors
      else match parse path with
        | Ok document -> (name, document) :: documents, errors
        | Error message -> documents, message :: errors) ([], []) (Library_validation.source_files root) in
  List.rev documents, errors

let audit ?search root =
  let documents, errors = sources root in
  let scope =
    if not (Sys.file_exists (Filename.concat root Library.manifest_file)) then Ok (lone root)
    else Result.map of_library
        (Library.resolve ~search:(Option.value search ~default:[Filename.dirname root]) root) in
  match scope with
  | Error message ->
      {theories = List.length documents; directories = 0; reachable = 0;
       errors = List.sort_uniq String.compare (message :: errors)}
  | Ok scope -> audit_in scope ~listing:(fun _ location -> disk_listing location) documents errors

(* The scope of a set of libraries as the [library] named, by default the
   current one, governs it: it sees the roots of that library and of those
   it requires, as resolving it from its root would, while every library of
   the set owns its theories, so that a file left beneath a root whose
   library no longer owns it is in no listing. *)
let scope_as ?library libraries =
  let scope = of_library libraries in
  match library with
  | None -> scope
  | Some name ->
      let manifests = Library.libraries libraries in
      let find name = List.find_opt (fun (manifest : Library.manifest) -> String.equal manifest.name name) manifests in
      let rec close seen name =
        if List.mem name seen then seen
        else match find name with
          | Some manifest -> List.fold_left close (name :: seen) manifest.requires
          | None -> seen in
      let seen = close [] name in
      let namespaces = Option.fold ~none:[] ~some:(fun (manifest : Library.manifest) ->
          List.map Theory_name.to_string manifest.namespaces) (find name) in
      {scope with library = name; namespaces; roots = List.filter (fun (library, _) -> List.mem library seen) scope.roots}

let audit_library ?library ?(changes = []) libraries =
  let scope = scope_as ?library libraries in
  let root = Library.root libraries scope.library in
  (* A changed theory's file is read from its change, wherever the change
     puts it: one moved to another library's root is no longer beneath this. *)
  let changed = Hashtbl.create (List.length changes) in
  List.iter (fun (name, _) -> Hashtbl.replace changed name ()) changes;
  let own = owned_changes scope scope.library changes in
  let documents, errors = sources ~skip:(Hashtbl.mem changed) root in
  let added = List.filter_map (fun (name, header) -> Option.map (fun header -> name, header) header) own in
  audit_in scope ~listing:(fun library location -> disk_listing ~changes:(owned_changes scope library changes) location)
    (documents @ added) errors

let disk ?(changes = []) workspace =
  let scope = of_workspace workspace in
  (* A root without libraries takes every change. *)
  let changes_of library = if Option.is_none (Workspace.library workspace) then changes
    else owned_changes scope library changes in
  tree_of scope (List.map (fun (library, location) -> library, disk_listing ~changes:(changes_of library) location) scope.roots)

let view ?library ?(changes = []) libraries =
  let scope = scope_as ?library libraries in
  tree_of scope (List.map (fun (library, location) ->
      library, disk_listing ~changes:(owned_changes scope library changes) location) scope.roots)

let owners library =
  let tree = disk (Library.workspace library) in
  starting_points tree (List.map Theory_name.to_string (Library.current library).namespaces)
    (fun name -> tree.belongs name && tree.exists name)

let is_library workspace =
  Option.is_some (Workspace.library workspace)
  || Sys.file_exists (Filename.concat (Workspace.root workspace) (Workspace.file Namespace.prelude))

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
