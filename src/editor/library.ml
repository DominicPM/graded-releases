[@@@warning "+4"]

open Graded

type manifest = {
  name : string;
  requires : string list;
  namespaces : Theory_name.t list;
  prover : string option;
  documentation : string option;
}

let manifest_file = "library.json"

(* A lower-case identifier, its words joined by single hyphens. *)
let valid_name name =
  let words = String.split_on_char '-' name in
  name <> "" && List.for_all (fun word ->
      word <> "" && (match word.[0] with 'a'..'z' -> true | _ -> false)
      && String.for_all (function 'a'..'z' | '0'..'9' -> true | _ -> false) word) words

(* A release identifier: a date, YYYY-MM-DD, with a suffix -N for a later
   release of the same day. A development version, which ends in -dev, is
   none. *)
let valid_release release =
  let digits text = text <> "" && String.for_all (function '0'..'9' -> true | _ -> false) text in
  match String.split_on_char '-' release with
  | [year; month; day] | [year; month; day; _] as parts ->
      String.length year = 4 && String.length month = 2 && String.length day = 2 && List.for_all digits parts
  | _ -> false

(* The release this prover is, or is being prepared as. *)
let example_release = Option.value (Release.development Release.version) ~default:Release.version

let duplicate equal values =
  let rec find = function
    | [] -> None
    | value :: rest -> if List.exists (equal value) rest then Some value else find rest in
  find values

let parse_manifest ~path text =
  let refuse reason = Error (Printf.sprintf "the library manifest %s %s" path reason) in
  let open Graded_wire.Json in
  match
    let json = parse ~max_bytes:65536 text in
    let strings field = Option.fold ~none:[] ~some:(elements as_string) (member_opt field json) in
    (field "name" as_string json, strings "requires", strings "namespaces",
     Option.map as_string (member_opt "prover" json), Option.map as_string (member_opt "documentation" json))
  with
  | exception (Failure message | Invalid_argument message) -> refuse ("is malformed: " ^ message)
  | _, _, _, _, Some "" -> refuse "gives an empty documentation address"
  | name, requires, namespaces, prover, documentation ->
      if not (valid_name name) then
        refuse (Printf.sprintf "names the library %S, which is not lower-case words joined by hyphens" name)
      else match List.find_opt (fun required -> not (valid_name required)) requires with
        | Some required -> refuse (Printf.sprintf "requires %S, which is not a library name" required)
        | None ->
            match duplicate String.equal requires, List.mem name requires with
            | Some required, _ -> refuse (Printf.sprintf "requires %s twice" required)
            | None, true -> refuse (Printf.sprintf "makes %s require itself" name)
            | None, false ->
                match List.find_opt (fun namespace -> Option.is_none (Theory_name.of_string_opt namespace)) namespaces with
                | Some namespace -> refuse (Printf.sprintf "lists the namespace %S, which is not a theory name" namespace)
                | None ->
                    match duplicate String.equal namespaces with
                    | Some namespace -> refuse (Printf.sprintf "lists the namespace %s twice" namespace)
                    | None ->
                        (* A development version names every build between
                           two releases and is satisfied by none. *)
                        let pin = match prover with
                          | None -> Ok ()
                          | Some version ->
                              match Release.development version with
                              | Some release when valid_release release ->
                                  Error (Printf.sprintf "pins the prover to %S, a development version, which no \
                                                         prover satisfies: pin a release, such as %s" version release)
                              | Some _ | None when not (valid_release version) ->
                                  Error (Printf.sprintf "pins the prover to %S, which is not a release identifier such \
                                                         as %s" version example_release)
                              | Some _ | None -> Ok () in
                        match pin with
                        | Error reason -> refuse reason
                        | Ok () ->
                            Ok {name; requires; namespaces = List.map Theory_name.of_string namespaces; prover; documentation}

let read_manifest root =
  let path = Filename.concat root manifest_file in
  match In_channel.with_open_bin path In_channel.input_all with
  | exception Sys_error _ -> Error (Printf.sprintf "the library manifest %s cannot be read" path)
  | text -> parse_manifest ~path text

type library = { manifest : manifest; workspace : Workspace.t }

type t = {
  current : string;
  search : string list;
  span : bool;  (** Every library on [search], not only the current one's requirements. *)
  writable : string list;  (** The libraries written besides the current one, which may not exist yet. *)
  ordered : library list Atomic.t;  (** Requirements before the libraries requiring them. *)
  scoped : Workspace.t;  (** The current library's root, reading the others' too. *)
}

let is_library directory = Sys.file_exists (Filename.concat directory manifest_file)

(* The libraries an entry of the search path offers: itself, if it is a
   library root, or else its immediate subdirectories that are. *)
let offered entry =
  if is_library entry then [entry]
  else match Sys.readdir entry with
    | exception Sys_error _ -> []
    | names ->
        Array.to_list names |> List.filter (fun name -> name.[0] <> '.') |> List.sort String.compare
        |> List.map (Filename.concat entry)
        |> List.filter (fun directory -> Sys.is_directory directory && is_library directory)

let ( let* ) = Result.bind

let find ~search name =
  let rec try_entries = function
    | [] -> Error (Printf.sprintf "the library %s is not found on the library path (%s)" name (String.concat ", " search))
    | entry :: rest ->
        let* candidates = List.fold_left (fun found root ->
            let* found = found in
            let* manifest = read_manifest root in
            Ok (if String.equal manifest.name name then (root, manifest) :: found else found)) (Ok []) (offered entry) in
        match candidates with
        | [] -> try_entries rest
        | [root, manifest] -> Ok (root, manifest)
        | (first, _) :: (second, _) :: _ ->
            Error (Printf.sprintf "the library %s is ambiguous: both %s and %s provide it" name second first) in
  try_entries search

let open_workspace root = match Workspace.create root with
  | workspace -> Ok workspace
  | exception Invalid_argument message -> Error message

let prefix ~of_ name =
  let rec go = function
    | [], _ -> true
    | x :: xs, y :: ys -> String.equal x y && go (xs, ys)
    | _ :: _, [] -> false in
  go (Theory_name.components of_, Theory_name.components name)

let owning ordered theory =
  List.fold_left (fun best library ->
      List.fold_left (fun best namespace ->
          if not (prefix ~of_:namespace theory) then best
          else
            let depth = List.length (Theory_name.components namespace) in
            match best with
            | Some (_, best_depth) when best_depth >= depth -> best
            | Some _ | None -> Some (library, depth)) best library.manifest.namespaces) None ordered
  |> Option.map fst

(* The namespace claimed by two of these libraries, if one is. *)
let shared_namespace ordered =
  let claims = List.concat_map (fun library -> List.map (fun namespace -> namespace, library.manifest.name) library.manifest.namespaces) ordered in
  match duplicate (fun (a, _) (b, _) -> Theory_name.equal a b) claims with
  | None -> Ok ()
  | Some (namespace, _) ->
      let owners = List.filter_map (fun (claimed, owner) -> if Theory_name.equal claimed namespace then Some owner else None) claims in
      Error (Printf.sprintf "the namespace %s is owned by more than one library: %s" (Theory_name.to_string namespace)
               (String.concat " and " owners))

let named name (library : library) = String.equal library.manifest.name name

let check_pin ~prover (manifest : manifest) =
  match manifest.prover with
  | Some release when not (String.equal release prover) ->
      let this = match Release.development prover with
        | Some _ -> Printf.sprintf "the development build %s, which satisfies no pin" prover
        | None -> "release " ^ prover in
      Error (Printf.sprintf "the library %s requires Graded release %s, but this prover is %s: use release %s, \
                             or change the \"prover\" field of its %s" manifest.name release this release manifest_file)
  | Some _ | None -> Ok ()

(* The first library of these that pins another release than this prover's. *)
let check_pins ordered =
  List.fold_left (fun outcome library -> let* () = outcome in check_pin ~prover:Release.version library.manifest)
    (Ok ()) ordered

(* The libraries [start] and every library they require, directly or not,
   requirements first, each requirement found by [find]; refusing a cycle,
   a requirement [find] does not find, and a namespace owned twice. *)
let close ~find start =
  (* Depth-first, refusing a requirement met again on the current path. *)
  let rec visit path resolved (library : library) =
    let name = library.manifest.name in
    if List.exists (named name) resolved then Ok resolved
    else
      let* resolved = List.fold_left (fun resolved required ->
          let* resolved = resolved in
          if List.mem required (name :: path) then
            Error (Printf.sprintf "the libraries' requirements form a cycle: %s"
                     (String.concat " requires " (List.rev (required :: name :: path))))
          else if List.exists (named required) resolved then Ok resolved
          else
            let* library = find required in
            visit (name :: path) resolved library) (Ok resolved) library.manifest.requires in
      Ok (resolved @ [library]) in
  let* ordered = List.fold_left (fun resolved library -> let* resolved = resolved in visit [] resolved library) (Ok []) start in
  let* () = shared_namespace ordered in
  let* () = check_pins ordered in
  Ok ordered

let on_disk ~search name =
  let* root, manifest = find ~search name in
  let* workspace = open_workspace root in
  Ok {manifest; workspace}

let owner_of ordered theory = Option.map (fun library -> library.manifest.name) (owning ordered theory)

let roots_of ordered = List.map (fun library -> library.manifest.name, library.workspace) ordered

(* The libraries of a root as resolved from disk: its requirements, or with
   [span] every library the search path offers as well. *)
let gather_from_disk ~search ~span root =
  let* manifest = read_manifest root in
  let* workspace = open_workspace root in
  let own = {manifest; workspace} in
  let* others =
    if not span then Ok []
    else
      let* manifests = List.fold_left (fun manifests root ->
          let* manifests = manifests in
          let* manifest = read_manifest root in
          Ok (manifest :: manifests)) (Ok []) (List.concat_map offered search) in
      let names = List.sort_uniq String.compare (List.map (fun manifest -> manifest.name) manifests)
                  |> List.filter (fun name -> not (String.equal name manifest.name)) in
      List.fold_left (fun found name ->
          let* found = found in
          let* library = on_disk ~search name in
          Ok (found @ [library])) (Ok []) names in
  (* The root's own library is found first, whatever the path offers. *)
  let find name = if String.equal name manifest.name then Ok own else on_disk ~search name in
  close ~find (own :: others)

let make ~search ~span ~writable ordered current =
  let library = List.find (named current) ordered in
  let writable = List.filter (fun name -> not (String.equal name current)) writable in
  {current; search; span; writable; ordered = Atomic.make ordered;
   scoped = Workspace.with_libraries ~writable library.workspace ~current ~roots:(roots_of ordered) ~owner:(owner_of ordered)}

let resolve ~search root =
  let* ordered = gather_from_disk ~search ~span:false root in
  let* manifest = read_manifest root in
  Ok (make ~search ~span:false ~writable:[] ordered manifest.name)

let span ~search ~writable root =
  match List.find_opt (fun name -> not (valid_name name)) writable with
  | Some name -> Error (Printf.sprintf "%S is not a library name: lower-case words joined by hyphens" name)
  | None ->
      let* ordered = gather_from_disk ~search ~span:true root in
      let* manifest = read_manifest root in
      Ok (make ~search ~span:true ~writable ordered manifest.name)

let ordered t = Atomic.get t.ordered

let find_library t name = List.find (named name) (ordered t)

let current t = (find_library t t.current).manifest

let libraries t = List.map (fun library -> library.manifest) (ordered t)

let writable t = t.current :: t.writable

let workspace t = t.scoped

let root t name = Workspace.root (find_library t name).workspace

let owner t theory = Option.map (fun library -> library.manifest) (owning (ordered t) theory)

let read t theory = Workspace.read t.scoped theory

let install t ordered =
  Atomic.set t.ordered ordered;
  Workspace.set_libraries ~writable:t.writable t.scoped ~roots:(roots_of ordered) ~owner:(owner_of ordered)

let refresh t =
  let* ordered = gather_from_disk ~search:t.search ~span:t.span (Workspace.root t.scoped) in
  install t ordered;
  Ok ()

let adopt t proposed =
  if not (String.equal t.current proposed.current) then invalid_arg "Library.adopt: another current library";
  install t (ordered proposed)

(* Whether two paths name one directory, made absolute alike; a path that
   cannot be resolved names none. *)
let same_directory left right =
  match Workspace.planned left, Workspace.planned right with
  | left, right -> String.equal (Workspace.root left) (Workspace.root right)
  | exception Invalid_argument _ -> false

let propose t manifests =
  let ordered = ordered t in
  let writable = writable t in
  let* replaced = List.fold_left (fun replaced (root, text) ->
      let* replaced = replaced in
      let path = Filename.concat root manifest_file in
      let* manifest = parse_manifest ~path text in
      let refuse reason = Error (Printf.sprintf "the library manifest %s %s" path reason) in
      if List.exists (fun (_, (other : library)) -> String.equal other.manifest.name manifest.name) replaced then
        refuse (Printf.sprintf "names the library %s, which another manifest of the edit names too" manifest.name)
      else
        match List.find_opt (fun library -> same_directory (Workspace.root library.workspace) root) ordered with
        | Some existing when not (String.equal existing.manifest.name manifest.name) ->
            refuse (Printf.sprintf "renames the library %s to %s; a library keeps its name" existing.manifest.name manifest.name)
        | Some existing when not (List.mem existing.manifest.name writable) ->
            refuse (Printf.sprintf "belongs to the library %s, which is read but not changed here" existing.manifest.name)
        | Some existing -> Ok ((Some existing.manifest.name, {existing with manifest}) :: replaced)
        | None ->
            if not (List.mem manifest.name writable) then
              refuse (Printf.sprintf "creates the library %s, which is not among the libraries written here (%s)"
                        manifest.name (String.concat ", " writable))
            else if List.exists (named manifest.name) ordered then
              refuse (Printf.sprintf "creates the library %s, which exists already at %s" manifest.name
                        (Workspace.root (List.find (named manifest.name) ordered).workspace))
            else if not (List.exists (fun entry -> same_directory entry (Filename.dirname root)) t.search) then
              refuse (Printf.sprintf "lies in %s, which is not a directory of the library path (%s): a new library's root \
                                      is a directory of one" (Filename.dirname root) (String.concat ", " t.search))
            else
              let* workspace = match Workspace.planned root with
                | workspace -> Ok workspace
                | exception Invalid_argument message -> Error message in
              Ok ((None, {manifest; workspace}) :: replaced)) (Ok []) manifests in
  let replaced = List.rev replaced in
  let set = List.map (fun library ->
      match List.find_opt (fun (name, _) -> name = Some library.manifest.name) replaced with
      | Some (_, replacement) -> replacement
      | None -> library) ordered
    @ List.filter_map (fun (name, library) -> if Option.is_none name then Some library else None) replaced in
  let find name = match List.find_opt (named name) set with
    | Some library -> Ok library
    | None -> if t.span then Error (Printf.sprintf "the library %s is not found on the library path (%s)" name
                                       (String.concat ", " t.search))
      else on_disk ~search:t.search name in
  let* ordered = close ~find (if t.span then set else [List.find (named t.current) set]) in
  Ok (make ~search:t.search ~span:t.span ~writable:t.writable ordered t.current)

(* Whether a theory may import another, given the library owning each. *)
let admission ~owner ~importer imported =
  match owner importer, owner imported with
  | None, _ -> Error (Printf.sprintf "no library owns the theory %s" (Theory_name.to_string importer))
  | _, None -> Error (Printf.sprintf "no library owns the theory %s" (Theory_name.to_string imported))
  | Some from, Some target ->
      if String.equal from.name target.name || List.mem target.name from.requires then Ok ()
      else if List.mem from.name target.requires then
        Error (Printf.sprintf "the theory %s of the library %s cannot import %s of the library %s, which is built on %s"
                 (Theory_name.to_string importer) from.name (Theory_name.to_string imported) target.name from.name)
      else
        Error (Printf.sprintf "the theory %s of the library %s cannot import %s of the library %s, which %s does not require; add %S to the requirements in its %s"
                 (Theory_name.to_string importer) from.name (Theory_name.to_string imported) target.name from.name target.name manifest_file)

let admits t ~importer imported = admission ~owner:(owner t) ~importer imported

module Collection = struct
  type nonrec t = library list

  let gather ~search =
    (* Each library offered, the first of its name, resolved as [resolve]
       resolves it, so that each is found as its dependants would find it. *)
    let* manifests = List.fold_left (fun manifests root ->
        let* manifests = manifests in
        let* manifest = read_manifest root in
        Ok (manifest :: manifests)) (Ok []) (List.concat_map offered search) in
    let names = List.sort_uniq String.compare (List.map (fun manifest -> manifest.name) manifests) in
    let* gathered = List.fold_left (fun gathered name ->
        let* gathered = gathered in
        let* root, _ = find ~search name in
        let* resolved = resolve ~search root in
        Ok (List.fold_left (fun gathered library ->
            if List.exists (fun (known : library) -> String.equal known.manifest.name library.manifest.name) gathered
            then gathered else gathered @ [library]) gathered (ordered resolved))) (Ok []) names in
    let* () = shared_namespace gathered in
    Ok gathered

  let libraries collection = List.map (fun library -> library.manifest) collection

  let library_root collection name =
    List.find_map (fun library ->
        if String.equal library.manifest.name name then Some (Workspace.root library.workspace) else None) collection

  let root collection theory = Option.map (fun library -> Workspace.root library.workspace) (owning collection theory)

  let admits collection =
    admission ~owner:(fun theory -> Option.map (fun library -> library.manifest) (owning collection theory))

  let read collection theory =
    match owning collection theory with
    | Some library -> Workspace.read library.workspace theory
    | None ->
        Error (Printf.sprintf "no library owns the theory %s: the libraries gathered are %s" (Theory_name.to_string theory)
                 (String.concat ", " (List.map (fun library -> library.manifest.name) collection)))
end
