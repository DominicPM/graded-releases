[@@@warning "+4"]

(** Validation of checked snapshots; see the interface. *)

let source_files root =
  let rec walk directory =
    Sys.readdir directory |> Array.to_list |> List.sort String.compare
    |> List.concat_map (fun entry ->
        if String.starts_with ~prefix:"." entry then [] else
        let path = Filename.concat directory entry in
        (* A link or special file is not a theory source. *)
        ((match (Unix.lstat path).Unix.st_kind with
        | Unix.S_DIR -> walk path
        | Unix.S_REG when Filename.check_suffix entry ".grd" -> [path]
        | _ -> []) [@warning "-4"])) in
  walk root

module Files = Map.Make (String)

(* What identifies a file's present contents without reading them: an
   edit changes its change time, which no tool sets, and a replacement its
   inode. *)
type identity = { device : int; inode : int; size : int; modified : float; changed : float }

let same_identity one other =
  one.device = other.device && one.inode = other.inode && one.size = other.size
  && Float.equal one.modified other.modified && Float.equal one.changed other.changed

type source = { identity : identity; digest : string }

type source_snapshot = { roots : string list; files : source Files.t }

let source_digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)

let identity (stat : Unix.LargeFile.stats) =
  {device = stat.st_dev; inode = stat.st_ino; size = Int64.to_int stat.st_size;
   modified = stat.st_mtime; changed = stat.st_ctime}

(* Each source's digest, read a block at a time so that no source is held
   whole, unless [previous] already has it for a file of the same identity.
   The identity is taken before the file is read: an edit during the read
   changes it, so a later capture reads the file again. A path beneath
   several roots is the first root's. *)
let fingerprint_sources ?(previous = Files.empty) roots =
  List.fold_left (fun files root ->
      List.fold_left (fun files path ->
          let relative = String.sub path (String.length root + 1) (String.length path - String.length root - 1) in
          if Files.mem relative files then files else
          let identity = identity (Unix.LargeFile.lstat path) in
          let digest = match Files.find_opt relative previous with
            | Some known when same_identity known.identity identity -> known.digest
            | Some _ | None -> Digest.BLAKE256.to_hex (Digest.BLAKE256.file path) in
          Files.add relative {identity; digest} files) files (source_files root)) Files.empty roots

let snapshot_sources roots =
  let roots = List.map Unix.realpath roots in
  {roots; files = fingerprint_sources roots}

let refresh snapshot = {snapshot with files = fingerprint_sources ~previous:snapshot.files snapshot.roots}

let fingerprint snapshot =
  let buffer = Buffer.create 4096 in
  let field text =
    Printf.bprintf buffer "%d:" (String.length text);
    Buffer.add_string buffer text in
  field "graded-library-source-inventory-v1";
  List.iter field snapshot.roots;
  field (string_of_int (Files.cardinal snapshot.files));
  Files.iter (fun path source -> field path; field source.digest) snapshot.files;
  Digest.BLAKE256.to_hex (Digest.BLAKE256.string (Buffer.contents buffer))

let expected_sources snapshot =
  Files.bindings snapshot.files |> List.map (fun (path, _) ->
      Filename.chop_extension path |> String.split_on_char '/' |> String.concat "." |> Theory_name.of_string)

type consumed = { theory : Theory_name.t; digest : string }

let consumed theory (checked : Theory_document.checked) =
  {theory; digest = source_digest (Source.text checked.document.source)}

let source_changes snapshot consumed =
  try
  let current = fingerprint_sources ~previous:snapshot.files snapshot.roots in
  let disk = Files.merge (fun path before after ->
      match before, after with
      | None, Some _ -> Some (path ^ ": source was added during publication")
      | Some _, None -> Some (path ^ ": source was removed during publication")
      | Some (before : source), Some (after : source) when before.digest <> after.digest -> Some (path ^ ": source changed during publication")
      | _ -> None) snapshot.files current |> Files.bindings |> List.map snd in
  (* The filesystem can return to its original bytes after a transient edit.
     Compare the actual immutable source each kernel check consumed as well. *)
  let consumed = List.filter_map (fun {theory; digest} ->
      let path = String.concat "/" (Theory_name.components theory) ^ ".grd" in
      match Files.find_opt path snapshot.files with
      | Some (original : source) when original.digest = digest -> None
      | Some _ -> Some (path ^ ": checked text differs from the source at publication start")
      | None -> Some (path ^ ": checked source was absent at publication start")) consumed in
  List.sort_uniq String.compare (disk @ consumed)
  with
  | Sys_error message -> ["could not verify the publication source inventory: " ^ message]
  | Unix.Unix_error (error, operation, path) ->
      [Printf.sprintf "could not verify the publication source inventory: %s %s: %s"
         operation path (Unix.error_message error)]

type report = { theories : int; theorems : int; warnings : string list; failures : string list }

(* A notation declaration is identified by where it is written: a copy an
   interpretation makes of a bundle's notation has a name of its own but
   keeps the origin of the declaration it copies. *)
type origin = { uri : string; start : int; stop : int }

let origin_of (range : Source.range) = {uri = Source.uri range.source; start = range.start; stop = range.stop}

let within origin (range : Source.range) =
  Source.uri range.source = origin.uri && origin.start <= range.start && range.stop <= origin.stop

(* What a source writes with notation is read through a term, type or
   translated declaration; a [syntax] production or pattern is read only
   through the notation that uses its category, and an output declaration is
   never read at all, only printed. *)
let read_from_source (notation : Mixfix.t) =
  notation.mode <> Mixfix.Output && match notation.expansion with
  | Term _ | Type _ | Equations _ -> true
  | Production _ | Cases _ | Pattern _ -> false

(* What is kept of the library's notation: each declaration a theory's own
   source writes, with the theory, its position and the warning that
   reports it unused; the declarations read; the declaration each name
   read so far denotes, a canonical name denoting one declaration
   throughout a library; and the theories observed. *)
type notation_usage = {
  lock : Mutex.t;
  notations : (origin, string * int * string) Hashtbl.t;
  used : (origin, unit) Hashtbl.t;
  origins : (string, origin) Hashtbl.t;
  observed : (string, unit) Hashtbl.t;
}

let notation_usage () =
  {lock = Mutex.create (); notations = Hashtbl.create 1024; used = Hashtbl.create 1024;
   origins = Hashtbl.create 1024; observed = Hashtbl.create 1024}

(* A walk of the theory's notation is linear in what it can see, and is
   made before the usage is locked, keeping only what the theory's own
   source writes; a name is resolved against it once in the whole library,
   or once in the theory when it denotes no declaration with an origin, as
   a pattern alias does. A warning is written out as soon as its
   declaration is found: kept as its range instead, it would keep the
   theory's whole source text. *)
let observe_notation usage name (checked : Theory_document.checked) =
  let written = Theory_name.to_string name in
  let own = Source.uri checked.document.source in
  let bundled = lazy (Theory.bundle_notations checked.theory) in
  let declared = List.filter_map (fun (notation : Mixfix.t) -> match notation.origin with
      | Some range when Source.uri range.source = own && read_from_source notation ->
          Some (origin_of range, Ident.to_string notation.name, range)
      | Some _ | None -> None) in
  let declared = declared (Notation.mixfixes (Theory.syntax checked.theory).notation) @ declared (Lazy.force bundled) in
  Mutex.protect usage.lock @@ fun () ->
  Hashtbl.replace usage.observed written ();
  List.iter (fun (origin, notation_name, (range : Source.range)) ->
      Hashtbl.replace usage.origins notation_name origin;
      if not (Hashtbl.mem usage.notations origin) then
        let warning = Diagnostic.warning ~code:Diagnostic.Notation_unused ~phase:Diagnostic.Declaration range
            (Printf.sprintf "notation %s declared in theory %s is used by no theory" notation_name written) in
        Hashtbl.replace usage.notations origin (written, range.start, written ^ ": " ^ Diagnostic.to_string warning))
    declared;
  let unresolved = Hashtbl.create 8 in
  let resolve theory notation_name = match Hashtbl.find_opt usage.origins notation_name with
    | Some origin -> Some origin
    | None when Hashtbl.mem unresolved notation_name -> None
    | None ->
        let named (notation : Mixfix.t) = Ident.to_string notation.name = notation_name in
        let found = match Notation.find (Theory.syntax theory).notation notation_name with
          | Some notation -> Some notation
          | None -> List.find_opt named (Lazy.force bundled) in
        match Option.bind found (fun (notation : Mixfix.t) -> notation.origin) with
        | Some range ->
            let origin = origin_of range in
            Hashtbl.replace usage.origins notation_name origin; Some origin
        | None -> Hashtbl.replace unresolved notation_name (); None in
  List.iter (fun (result : Theory_document.result) ->
      List.iter (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
          | Notation notation_name ->
              (match resolve result.theory notation_name with
               | Some origin when not (within origin occurrence.range) -> Hashtbl.replace usage.used origin ()
               | Some _ | None -> ())
          | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Fact _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> ())
        result.occurrences) checked.results

let unused_notation usage ~expected =
  Mutex.protect usage.lock @@ fun () ->
  if not (List.for_all (fun name -> Hashtbl.mem usage.observed (Theory_name.to_string name)) expected) then [] else
  Hashtbl.fold (fun origin declared found ->
      if Hashtbl.mem usage.used origin then found else declared :: found) usage.notations []
  |> List.sort (fun (theory, start, _) (theory', start', _) -> compare (theory, start) (theory', start'))
  |> List.map (fun (_, _, warning) -> warning)

(* What one theory's validation found, each list in the order found. *)
type findings = { theorems : int; warned : string list; rejected : string list }

type validation = {
  lock : Mutex.t;
  validated : (string, findings) Hashtbl.t;
  (** Each theory validated, by the name it was validated under. *)
  loaded : (string, unit) Hashtbl.t;
  usage : notation_usage;
}

let start () =
  {lock = Mutex.create (); validated = Hashtbl.create 1024; loaded = Hashtbl.create 1024; usage = notation_usage ()}

let validate validation name (checked : Theory_document.checked) =
  let warned = ref [] and rejected = ref [] in
  let warn message = warned := message :: !warned in
  let reject message = rejected := message :: !rejected in
  let written = Theory_name.to_string name in
  let same other = Theory_name.components name = Theory_name.components other in
  let document = checked.document.name and theory = Theory.name checked.theory in
  if not (same document) then reject (written ^ ": checked document is " ^ Theory_name.to_string document);
  if not (same theory) then reject (written ^ ": checked theory is " ^ Theory_name.to_string theory);
  let diagnostics = checked.warnings
    @ List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results in
  List.iter (fun (diagnostic : Diagnostic.t) ->
      let message = written ^ ": " ^ Diagnostic.to_string diagnostic in
      match diagnostic.severity with
      | Diagnostic.Error -> reject message
      | Diagnostic.Warning -> warn message
      | Diagnostic.Information -> ())
    (diagnostics @ Theory_document.undocumented checked);
  observe_notation validation.usage name checked;
  let statements = Statement_round_trip.check checked in
  List.iter (fun failure -> reject (written ^ ": " ^ failure)) statements.failures;
  let findings = {theorems = statements.theorems; warned = List.rev !warned; rejected = List.rev !rejected} in
  Mutex.protect validation.lock (fun () ->
      Hashtbl.replace validation.validated written findings;
      if same document && same theory then Hashtbl.replace validation.loaded written ())

let finish validation ~expected =
  Mutex.protect validation.lock @@ fun () ->
  let missing = List.filter_map (fun name ->
      let written = Theory_name.to_string name in
      if Hashtbl.mem validation.loaded written then None else Some (written ^ ": source was not checked")) expected in
  (* Whether a notation is used is a question about the whole library. *)
  let unused = if missing = [] then unused_notation validation.usage ~expected else [] in
  let validated = Hashtbl.fold (fun name findings found -> (name, findings) :: found) validation.validated []
    |> List.sort (fun (left, _) (right, _) -> String.compare left right) |> List.map snd in
  {theories = List.length validated; theorems = List.fold_left (fun total findings -> total + findings.theorems) 0 validated;
   warnings = List.concat_map (fun findings -> findings.warned) validated @ unused;
   failures = missing @ List.concat_map (fun findings -> findings.rejected) validated}

let check ?on_progress ~expected checked =
  let validation = start () in
  List.iteri (fun index (name, theory) ->
      Option.iter (fun report -> report (index + 1) name) on_progress;
      validate validation name theory) checked;
  finish validation ~expected
