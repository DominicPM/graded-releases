(** Neither source resolution nor worker SDK lookup depends on logical opens. *)
type t = {
  root : string;
  library_path : string list;
  jobs : int;
  sdk : string;
  compiler : Graded_host.Ml_compile.config;
  ml_timeout : float option;
  research_grace : float option;
  artefacts : [ `Off | `Cache | `Verify ];
  artefact_cache : string;
  cold : bool;
  verify_images : bool;
  trusted_builders : string list;
  shared_images : string list;
  remote_cache : Graded.Remote_cache.t option;
  signed_images : bool;
  writable : string list;
  given : string list;
  passed : (string * string option) list;
}

exception Usage of string

type setup = {
  workspace : Graded_editor.Workspace.t;
  libraries : Graded_editor.Library.t option;
  admit : (importer:Graded.Theory_name.t -> Graded.Theory_name.t -> (unit, string) result) option;
  base : Graded.Theory.t;
  read : Graded.Theory_name.t -> (Graded.Source.t, string) result;
  display : string -> string;
  backend : unit -> Graded.Theory_document.backend;
  theory_images : Graded.Theory_image.t option;
}

(* The theory root a command names is part of its command line: one that
   cannot be opened is a usage error, found before any work starts. *)
let workspace root =
  try Graded_editor.Workspace.create root with Invalid_argument reason -> raise (Usage reason)

(* Where a library's requirements are looked for: the directories given with
   [--library-path], then the libraries fetched for the root
   ({!Graded_editor.Library_store.fetched}), then those of
   [GRADED_LIBRARY_PATH], then the directory holding the root, whose other
   libraries are its siblings. *)
let library_search options =
  let environment = match Sys.getenv_opt "GRADED_LIBRARY_PATH" with
    | Some path -> List.filter (fun entry -> entry <> "") (String.split_on_char ':' path)
    | None -> [] in
  let root = Graded_editor.Workspace.root (workspace options.root) in
  options.library_path @ [Graded_editor.Library_store.fetched root] @ environment @ [Filename.dirname root]

(* The root's library, when it holds a manifest; one that does not resolve
   is a usage error, found before any work starts. *)
let libraries options =
  let root = Graded_editor.Workspace.root (workspace options.root) in
  if not (Sys.file_exists (Filename.concat root Graded_editor.Library.manifest_file)) then (
    if options.writable <> [] then
      raise (Usage (Printf.sprintf "--writable-library needs a root holding %s, but %s holds none"
                      Graded_editor.Library.manifest_file root));
    None)
  else
    let resolved = if options.writable = [] then Graded_editor.Library.resolve ~search:(library_search options) root
      else Graded_editor.Library.span ~search:(library_search options) ~writable:options.writable root in
    match resolved with
    | Ok libraries -> Some libraries
    | Error reason -> raise (Usage reason)

type site_libraries = {
  collection : Graded_editor.Library.Collection.t;
  roots : string list;
  owners : Graded.Theory_name.t list;
}

let site_libraries options =
  let module Library = Graded_editor.Library in
  let root = Graded_editor.Workspace.root (workspace options.root) in
  if not (Sys.file_exists (Filename.concat root Library.manifest_file)) then None
  else
    let search = root :: library_search options in
    let usage = function Ok value -> value | Error reason -> raise (Usage reason) in
    let collection = usage (Library.Collection.gather ~search) in
    let roots = List.filter_map (fun (manifest : Library.manifest) -> Library.Collection.library_root collection manifest.name)
        (Library.Collection.libraries collection) in
    (* The root's library, then those the command line offers, each as the
       collection found it. *)
    let own = (usage (Library.read_manifest root)).name in
    let offered = own :: (List.concat_map Library.offered options.library_path
                          |> List.map (fun entry -> (usage (Library.read_manifest entry)).name)
                          |> List.sort_uniq String.compare |> List.filter (fun name -> name <> own)) in
    let owners = List.concat_map (fun name ->
        match Library.Collection.library_root collection name with
        | None -> []
        | Some library_root ->
            List.map Graded.Theory_name.of_string
              (Graded_editor.Library_wiring.owners (usage (Library.resolve ~search library_root)))) offered in
    Some {collection; roots = root :: List.filter (fun other -> other <> root) roots; owners}

(* The builders whose signed images a store admits and the shared stores it
   copies them from: those the configuration directory lists
   ({!Graded.Builder_signature.configuration}) and those the command line
   gives. A configured list that cannot be read is reported and trusts no
   builder, and a configured shared store that cannot be opened is reported
   and passed over, so that neither stops an engine from starting; what the
   command line names must be usable. *)
let signed_images options =
  let warn reason = Printf.eprintf "graded: %s; it is not used\n%!" reason in
  let trust =
    try Graded.Builder_signature.load ~files:options.trusted_builders ()
    with Graded.Refusal.Refused {reason; _} ->
      if options.trusted_builders <> [] then raise (Usage reason);
      warn reason; Graded.Builder_signature.none in
  let configured = match Graded.Builder_signature.configuration "shared-images" with
    | Some path when Sys.file_exists path ->
        (match In_channel.with_open_bin path In_channel.input_all with
         | text -> List.filter (fun line -> line <> "" && line.[0] <> '#') (List.map String.trim (String.split_on_char '\n' text))
         | exception Sys_error reason -> warn reason; [])
    | Some _ | None -> [] in
  let usable ~explicit directory =
    match Graded.Theory_image.shared_store directory with
    | () -> true
    | exception Graded.Refusal.Refused {reason; _} -> if explicit then raise (Usage reason) else (warn reason; false) in
  trust,
  List.filter (usable ~explicit:true) options.shared_images @ List.filter (usable ~explicit:false) configured

let resolve_libraries = libraries

(* Each library a resolution holds, with every library it requires,
   directly or not, by name and the digest of its sources, digesting each
   library's sources once. *)
let requirement_digests libraries =
  let module Library = Graded_editor.Library in
  let manifests = Library.libraries libraries in
  let digests = Hashtbl.create 8 in
  let digest name = match Hashtbl.find_opt digests name with
    | Some digest -> digest
    | None ->
        let digest = Graded_editor.Library_lock.digest (Library.root libraries name) in
        Hashtbl.replace digests name digest;
        digest in
  let requires name = match List.find_opt (fun (manifest : Library.manifest) -> String.equal manifest.name name) manifests with
    | Some manifest -> manifest.requires
    | None -> [] in
  let rec closure seen = function
    | [] -> seen
    | name :: rest -> if List.mem name seen then closure seen rest else closure (name :: seen) (requires name @ rest) in
  digest, fun name -> List.map (fun required -> required, digest required) (List.sort String.compare (closure [] (requires name)))

let remote_key setup library =
  match setup.theory_images, setup.libraries with
  | Some images, Some libraries ->
      let digest, requirements = requirement_digests libraries in
      Some (Graded.Theory_image.remote_key images ~build:Graded_build.Build_identity.digest ~library ~library_digest:(digest library)
              ~requirements:(requirements library))
  | _ -> None

(* Fetch from the remote cache the packs of the libraries the root's library
   requires, requirements first, into the store, when the store reads images
   or compares them with fresh checks. Each outcome but a pack already held
   is said on stderr; once the cache is unreachable, it is not asked again. *)
let fetch_remote options setup =
  match options.remote_cache, setup.theory_images, setup.libraries with
  | Some cache, Some images, Some libraries when options.artefacts = `Cache || options.verify_images ->
      let module Library = Graded_editor.Library in
      let current = (Library.current libraries).name in
      let digest, requirements = requirement_digests libraries in
      let named = Graded.Remote_cache.to_string cache in
      let say text = Graded.Stderr_line.print ("graded: " ^ text) in
      ignore (List.fold_left (fun reachable (manifest : Library.manifest) ->
          if not reachable || String.equal manifest.name current then reachable
          else
            let library = manifest.name in
            let library_digest = digest library in
            let key = Graded.Theory_image.remote_key images ~build:Graded_build.Build_identity.digest ~library ~library_digest
                ~requirements:(requirements library) in
            match Graded.Theory_image.fetch_remote images cache ~key ~library ~library_digest with
            | Fetched {identity; builder; bytes; _} ->
                say (Printf.sprintf "remote cache %s: fetched the pack of library %s (%s), signed by builder %s, %d bytes"
                       named library identity builder bytes);
                true
            | Held _ -> true
            | Absent ->
                say (Printf.sprintf "remote cache %s: no pack of library %s for these sources and this build" named library);
                true
            | Unreachable reason ->
                say (Printf.sprintf "remote cache %s is unreachable (%s); the libraries it would supply are checked here" named reason);
                false
            | Refused reason ->
                say (Printf.sprintf "remote cache %s: refused for library %s: %s; it is checked here" named library reason);
                true) true (Library.libraries libraries))
  | _ -> ()

let setup options =
  let libraries = libraries options in
  let workspace = Option.fold ~none:(workspace options.root) ~some:Graded_editor.Library.workspace libraries in
  let base = Graded.Foundation.create (Graded.Bootstrap.create ()) in
  (* A file that cannot be read is named by its path beneath its root: the
     root, or the root of the library owning it. *)
  let read name =
    let file = Graded_editor.Workspace.file name in
    match Graded_editor.Workspace.path workspace name, Graded_editor.Workspace.read workspace name with
    | Ok path, Error message when String.starts_with ~prefix:path message ->
        Error (file ^ String.sub message (String.length path) (String.length message - String.length path))
    | _, outcome -> outcome in
  let directory = options.artefact_cache in
  let implicit = not (List.mem "--artefacts" options.given) in
  let unavailable reason =
    (* The implicit default must never stop an engine from starting. *)
    Printf.eprintf "graded: the default theory image store %s is unavailable (%s); theory images are off\n%!" directory reason;
    None in
  (* Only cache mode admits stored theorems; verification checks every proof
     from source and writes the images it earns. *)
  if options.artefacts <> `Cache then Graded.Kernel.Image.disable ();
  (* What the command line names is checked even when no store reads it.
     Without signed images, nothing the configuration directory lists is
     read, and a store that trusts no builder reads none of its own copies. *)
  let trust, shared =
    if not options.signed_images
    || options.artefacts = `Off && options.trusted_builders = [] && options.shared_images = [] then Graded.Builder_signature.none, []
    else signed_images options in
  let theory_images = match options.artefacts with
    | `Off -> None
    | (`Cache | `Verify) as mode ->
        (match Graded.Theory_image.create ~secret:(Graded.Theory_image.user_secret ()) ~read:(mode = `Cache)
                 ~trust ~shared ~compare:options.verify_images ~directory:(Filename.concat directory "images") () with
         | images ->
             (* An exiting process still writes the images it has queued. *)
             at_exit (fun () -> Graded.Theory_image.close images);
             Some images
         | exception (Graded.Refusal.Refused {reason; _} | Sys_error reason) when implicit ->
             Graded.Kernel.Image.disable (); unavailable reason
         | exception Unix.Unix_error (error, _, _) when implicit ->
             Graded.Kernel.Image.disable (); unavailable (Unix.error_message error)) in
  let setup = {workspace; libraries; admit = Option.map Graded_editor.Library.admits libraries; base; read; theory_images;
               display = Graded_editor.Workspace.relative workspace;
               backend = (fun () -> Graded_host.Ml_document.backend ?timeout:options.ml_timeout options.compiler)} in
  fetch_remote options setup;
  setup

let prover = {Graded_editor.Library_lock.release = Graded.Release.version; kernel = Graded.Trusted_identity.digest;
              build = Graded_build.Build_identity.digest}

let rec lock ~locked setup =
  match setup.libraries with
  | None ->
      if locked then
        raise (Usage (Printf.sprintf "--locked needs a root holding %s, but %s holds none" Graded_editor.Library.manifest_file
                        (Graded_editor.Workspace.root setup.workspace)))
  | Some libraries -> lock_libraries ~locked libraries

and lock_libraries ~locked libraries =
  let module Lock = Graded_editor.Library_lock in
  let path = Lock.path libraries in
  let lock = Lock.of_libraries ~prover libraries in
  let existing = match In_channel.with_open_bin path In_channel.input_all with
    | text -> Some text
    | exception Sys_error _ -> None in
  if locked then
    match existing with
    | None -> raise (Usage (Printf.sprintf "--locked needs the lock file %s, which cannot be read; build once without \
                                            --locked to write it" path))
    | Some text ->
        match Lock.parse ~path text with
        | Error reason -> raise (Usage reason)
        | Ok recorded ->
            match Lock.difference ~locked:recorded lock with
            | None -> ()
            | Some difference ->
                raise (Usage (Printf.sprintf "this build differs from the lock file %s: %s; build without --locked to \
                                              update the lock" path difference))
  else
    let text = Lock.render lock in
    (* A library read from a root the user cannot write, such as an
       installed one, is still checked; its lock is not recorded. *)
    if existing <> Some text then
      let unwritten reason = Graded.Stderr_line.print ("graded: the lock file " ^ path ^ " is not written: " ^ reason) in
      try Atomic_file.write path text with
      | Sys_error reason -> unwritten reason
      | Unix.Unix_error (error, _, _) -> unwritten (String.uncapitalize_ascii (Unix.error_message error))

let verifier ?whole ?results ?exactness setup = Option.map (Graded.Theory_image.verifier ?whole ?results ?exactness) setup.theory_images

let recorded setup = Option.map Graded.Theory_image.recorded_seconds setup.theory_images

let vouched setup = Option.map Graded.Theory_image.vouches setup.theory_images

let artefact_status setup = match setup.theory_images with
  | Some images -> Graded.Theory_image.json images
  | None -> Graded.Theory_image.off_json ()

let image_defects setup = match setup.theory_images with
  | Some images -> List.length (snd (Graded.Theory_image.comparisons images))
  | None -> 0

let report_artefacts setup =
  Option.iter (fun images ->
      Graded.Theory_image.drain images;
      let usage = Graded.Theory_image.usage images in
      Printf.eprintf "graded: theory images%s: %d theories installed whole (%d failed), %d with proofs from images, %d partly, %d from source; %d hits, %d misses, %d unusable, %d declined; %d obligations from images, %d refused, %d missing; %d images written (%d bytes), %d write failures\n%!"
        (if Graded.Theory_image.reads images then "" else " (verify: none read)")
        usage.installed usage.install_failures usage.from_image usage.partial usage.from_source usage.hits usage.misses
        usage.unusable usage.declined usage.accepted usage.refused usage.missing usage.writes usage.bytes_written
        usage.write_failures;
      List.iter (fun (reason, theories) ->
          Printf.eprintf "graded: theory images: %d theor%s not recorded whole: %s\n%!" theories
            (if theories = 1 then "y" else "ies") reason)
        (List.sort (fun (_, left) (_, right) -> compare right left) usage.fallbacks);
      List.iter (fun (theory, reason) -> Printf.eprintf "graded: theory images: refused %s: %s\n%!" theory reason)
        (List.rev (Graded.Theory_image.refusals images));
      if usage.copied > 0 then
        Printf.eprintf "graded: theory images: %d signed image%s copied from shared stores\n%!" usage.copied
          (if usage.copied = 1 then "" else "s");
      List.iter (fun (use : Graded.Theory_image.pack_use) ->
          Printf.eprintf "graded: theory images: %d image%s read from the pack of library %s (%s)%s\n%!" use.members_read
            (if use.members_read = 1 then "" else "s") use.library use.identity
            ((match use.signed_by with Some builder -> ", signed by builder " ^ builder | None -> "")
             ^ match use.interface with
               | Some {view; digest} -> Printf.sprintf ", interface %s over its %s" (Digest.BLAKE256.to_hex digest) view
               | None -> ""))
        (Graded.Theory_image.packs_used images);
      (* Every use of a builder's signature is said, with the key it trusted. *)
      List.iter (fun (use : Graded.Theory_image.builder_use) ->
          Printf.eprintf "graded: theory images: %d theor%s trusted from builder %s (%s, %s)\n%!" use.theories
            (if use.theories = 1 then "y" else "ies") use.builder use.fingerprint use.public_key)
        (Graded.Theory_image.trusted images);
      if Graded.Theory_image.compares images then begin
        let compared, differences = Graded.Theory_image.comparisons images in
        Printf.eprintf "graded: theory images: %d signed image%s compared with fresh checks, %d differ%s\n%!" compared
          (if compared = 1 then "" else "s") (List.length differences) (if List.length differences = 1 then "s" else "");
        List.iter (fun (difference : Graded.Theory_image.difference) ->
            Printf.eprintf "graded: theory images: defect: the image of %s signed by %s (%s) differs from a fresh check: %s\n%!"
              difference.differing difference.signer difference.signer_fingerprint difference.reason) differences
      end) setup.theory_images

let reexported read names =
  let rec visit seen name =
    let key = Graded.Theory_name.to_string name in
    if List.mem key seen then seen else
    let seen = key :: seen in
    match Result.map (fun source -> Graded.Theory_syntax.parse source) (read name) with
    | Ok (Ok document) ->
        List.fold_left (fun seen (import : Graded.Theory_syntax.import) ->
            if import.public then visit seen import.path else seen) seen document.imports
    | Ok (Error _) | Error _ -> seen in
  List.rev (List.fold_left visit [] names)

let roots ?(wrap_single = false) ?admit read names = match names with
  | [name] when not wrap_single -> name, read, admit
  | names ->
      let rec available index =
        let name = if index = 0 then "CommandLineRoots" else "CommandLineRoots" ^ string_of_int index in
        let theory = Graded.Theory_name.of_string name in
        if List.mem theory names || Result.is_ok (read theory) then available (index + 1)
        else name, theory in
      let name, root = available 0 in
      let source = Graded.Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0
          ("theory " ^ name ^ " where\n"
           ^ String.concat "" (List.map (fun name -> "import " ^ Graded.Theory_name.to_string name ^ "\n") names)) in
      (* No library owns the synthetic theory, which imports what the command
         line names; each of those is admitted where it is checked. *)
      let admit = Option.map (fun admit ~importer imported ->
          if Graded.Theory_name.equal importer root then Ok () else admit ~importer imported) admit in
      root, (fun theory -> if theory = root then Ok source else read theory), admit

let signed_images_variable = "GRADED_SIGNED_IMAGES"

(* An option giving a positive, finite number of seconds. *)
let seconds name value cell =
  if not (Float.is_finite value) || value <= 0. then raise (Usage (name ^ " must be positive and finite"));
  cell := Some value

let parse ?common ?(research = false) ?(extra = []) ?(argv = Sys.argv) ~usage () =
  let root = ref "." and library_path = ref [] and arguments = ref [] in
  let sdk = ref (Filename.concat (Filename.dirname Sys.executable_name) "../src") in
  let compiler = ref None in
  let jobs = ref (Graded.Theory_scheduler.default_jobs ()) in
  let ml_timeout = ref None and research_grace = ref None and writable = ref [] in
  let artefacts = ref (if research then `Cache else `Off) and artefact_cache = ref None and cold = ref false in
  let verify_images = ref false and trusted_builders = ref [] and shared_images = ref [] and remote_cache = ref None in
  let given = ref [] and passed = ref [] in
  (* Every option records that it was given, as written, before it takes effect. *)
  let noting (key, spec, doc) =
    let note value = given := key :: !given; passed := (key, value) :: !passed in
    let spec = match spec with
      | Arg.Unit action -> Arg.Unit (fun () -> note None; action ())
      | Arg.Set cell -> Arg.Unit (fun () -> note None; cell := true)
      | Arg.String action -> Arg.String (fun value -> note (Some value); action value)
      | Arg.Set_string cell -> Arg.String (fun value -> note (Some value); cell := value)
      | Arg.Int action -> Arg.Int (fun value -> note (Some (string_of_int value)); action value)
      | Arg.Float action -> Arg.Float (fun value -> note (Some (Printf.sprintf "%h" value)); action value)
      | spec -> spec in
    key, spec, doc in
  let specification = Arg.align (List.map noting ((List.filter (fun (key, _, _) ->
      Option.fold ~none:true ~some:(List.mem key) common) [
      "--memory-limit", Arg.Int (fun mebibytes ->
          if mebibytes < 0 then raise (Usage "--memory-limit must be a nonnegative number of MiB");
          Graded.Runtime_memory.configure ~mebibytes),
      "MIB Stop work once live major-heap data, as a full collection confirms it, reaches this budget (default GRADED_MEMORY_LIMIT_MB, \
       otherwise none); check, audit, html, the language server and a research authority under a budget also stop at a \
       footprint of twice it or 80% of physical memory; 0 sets none";
      "--jobs", Arg.Int (fun value -> if value < 1 then raise (Usage "--jobs must be positive"); jobs := value), "N Maximum concurrent theory checks, with half as many domains freezing html pages beside them, and definitions an export recovers at once";
      "--root", Arg.Set_string root, "DIRECTORY Source root (default: the current directory)";
      "--library-path", Arg.String (fun directory -> library_path := !library_path @ [directory]),
      "DIRECTORY Where to look for the libraries the root's library requires, before GRADED_LIBRARY_PATH and the root's own directory: a library root, or a directory of them; may be repeated";
      "--ml-sdk", Arg.Set_string sdk, "DIRECTORY Graded SDK in a Dune src build directory";
      "--ocamlc", Arg.String (fun program -> compiler := Some program),
      "PROGRAM OCaml compiler for embedded OCaml (default: the compiler that built the worker SDK, else ocamlc on PATH)";
      "--ml-timeout", Arg.Float (fun value -> seconds "--ml-timeout" value ml_timeout),
      "SECONDS Time limit for compiling embedded OCaml and for each call into it (default 30)";
      "--artefacts", Arg.String (function
        | "off" -> artefacts := `Off | "cache" -> artefacts := `Cache | "verify" -> artefacts := `Verify
        | _ -> raise (Usage "--artefacts takes off, cache or verify")),
      (if research then "MODE Theory images: cache (default) loads imported theories from trusted images and writes images of the rest; verify checks every proof from source and writes images; off neither reads nor writes them"
       else "MODE Theory images: off (default) neither reads nor writes them; cache loads imported theories from trusted images and writes images of the rest; verify checks every proof from source and writes images");
      "--trusted-builder", Arg.String (fun file -> trusted_builders := !trusted_builders @ [file]),
      "FILE Trust the builder keys in FILE, an OpenSSH public key or allowed-signers file, besides those of the configuration \
       directory's graded/trusted-builders; may be repeated";
      "--shared-images", Arg.String (fun directory -> shared_images := !shared_images @ [directory]),
      "DIRECTORY Copy theory images that trusted builders signed from this shared store, besides those of the configuration \
       directory's graded/shared-images; may be repeated";
      "--remote-cache", Arg.String (fun value -> remote_cache := Some value),
      "URL Fetch the packs of the libraries the root's library requires, signed by trusted builders, from this remote cache: an \
       http or https URL, or a directory (default GRADED_REMOTE_CACHE)";
      "--artefact-cache", Arg.String (fun value -> artefact_cache := Some value),
      "DIRECTORY Private artefact store, with theory images in its images directory (default: _build/cache/graded/proofs in the dune project containing --root, else the user cache)";
    ] @ (if research then [
      "--research-grace", Arg.Float (fun value -> seconds "--research-grace" value research_grace),
      "SECONDS Time a research operation may take to stop after its limit or cancellation before it is abandoned (default 2)";
      "--writable-library", Arg.String (fun name -> writable := !writable @ [name]),
      "NAME Let edits change the library NAME besides the root's own, which an edit may create beneath a --library-path \
       directory; the session then reads every library on the library path; may be repeated";
    ] else if Option.fold ~none:true ~some:(List.mem "--cold") common then
      ["--cold", Arg.Set cold, " Read and write no theory images, nor html's cached pages, in this fresh command, regardless of option order";
       "--verify-images", Arg.Set verify_images,
       " Check every proof from source, as --artefacts verify does, and compare each signed image of a trusted builder with the image \
        the fresh check writes, reporting any difference as a defect"]
    else [])) @ extra @ [
      "--version", Arg.Unit (fun () ->
          Printf.printf "%s %s, build %s\n" (Filename.remove_extension (Filename.basename argv.(0))) Graded.Release.version
            Graded_build.Build_identity.digest;
          exit 0), " Print the release and build of this executable and exit"])) in
  let usage = "usage: " ^ usage in
  (match Arg.parse_argv ~current:(ref 0) argv specification (fun argument -> arguments := argument :: !arguments) usage with
   | () -> ()
   | exception Arg.Help text -> print_string text; exit 0
   | exception Arg.Bad text ->
       (* [Arg] prefixes its first line with the program name and follows it
          with the option summary; the reason is what remains. *)
       let first = List.hd (String.split_on_char '\n' text) in
       let reason = match String.index_opt first ':' with
         | Some index -> String.trim (String.sub first (index + 1) (String.length first - index - 1))
         | None -> first in
       raise (Usage reason));
  let root = !root in
  if List.mem "--root" !given then ignore (workspace root);
  if !verify_images && !cold then raise (Usage "--verify-images reads signed images, which --cold forbids");
  let signed_images = match Sys.getenv_opt signed_images_variable with
    | None | Some "" -> true
    | Some "off" -> false
    | Some value -> raise (Usage (Printf.sprintf "%s is %S, but it takes only off, or is left unset" signed_images_variable value)) in
  if not signed_images then
    List.iter (fun option ->
        if List.mem option !given then
          raise (Usage (Printf.sprintf "%s reads signed images, which %s=off forbids" option signed_images_variable)))
      ["--shared-images"; "--trusted-builder"; "--verify-images"; "--remote-cache"];
  if !verify_images && List.mem "--artefacts" !given then
    raise (Usage "--verify-images checks every proof from source itself, and takes no --artefacts");
  let artefacts = if !cold then `Off else if !verify_images then `Verify else !artefacts in
  (* The command line's cache, else the environment's; none without signed
     images, whose copies would all be refused. *)
  let remote_cache = match !remote_cache with
    | Some text -> Some ("--remote-cache", text)
    | None -> if signed_images then Option.bind (Sys.getenv_opt Graded.Remote_cache.variable)
                  (fun text -> if String.trim text = "" then None else Some (Graded.Remote_cache.variable, text)) else None in
  let remote_cache = Option.map (fun (given, text) ->
      match Graded.Remote_cache.parse text with
      | Ok cache -> cache
      | Error reason -> raise (Usage (given ^ ": " ^ reason))) remote_cache in
  let artefact_cache = match !artefact_cache with
    | Some directory -> if Filename.is_relative directory then Filename.concat (Sys.getcwd ()) directory else directory
    | None -> Graded.Theory_image.default_cache root in
  let directory = if Filename.is_relative !sdk then Filename.concat (Sys.getcwd ()) !sdk else !sdk in
  {root; library_path = !library_path; jobs = !jobs; sdk = directory; compiler = Graded_host.Ml_compile.development ?compiler:!compiler ~directory (); ml_timeout = !ml_timeout;
   research_grace = !research_grace; artefacts; artefact_cache;
   cold = !cold; verify_images = !verify_images; trusted_builders = !trusted_builders; shared_images = !shared_images;
   remote_cache; signed_images;
   writable = !writable; given = List.sort_uniq String.compare !given; passed = List.rev !passed},
  List.rev !arguments

(* Messages from the standard library and the tools' own layers arrive in
   either style; state each as a fragment. A capital followed by another
   capital, as in "OCaml", is part of a name and stays. *)
let protect_host () = Graded.Runtime_memory.protect_host ()

let fragment message =
  let message = String.trim message in
  let message = if String.ends_with ~suffix:"." message then String.sub message 0 (String.length message - 1) else message in
  if String.length message >= 2 && message.[1] >= 'a' && message.[1] <= 'z' then String.uncapitalize_ascii message
  else message

(* Checking allocates on every domain, and a minor collection stops them
   all, so with the runtime's default minor heap of 256k words the domains
   spend more time meeting at collections than checking: on four domains a
   check runs more slowly than on one. A minor heap of 8M words, 64 MiB,
   lets the main domain run between collections; the subset that took 88 s
   on four domains takes 37 s. A domain spawned later starts at the
   runtime's default, not at the main domain's, so the domains the process
   spawns are given a minor heap too, and since a server spawns many of
   them, the smallest that keeps its time: loading the 177 theories below
   the AArch64 immediate-arithmetic rules on four workers, under a load
   average of 6 to 45, took a median of 61 s at 256k words, 62 s at 1M, 41 s
   at 2M, 51 s at 4M and 43 s at 8M over six runs each, with 64k, 16k, 8k,
   4.4k and 2.5k minor collections and a peak of about 1.2 GB at 8M against
   0.95 GB at 2M; at 1M the time varied most with the load. 2M words is
   16 MiB a domain. An [s] in OCAMLRUNPARAM is the caller's own choice and
   stands, and reaches every domain itself. *)
let minor_heap_words = 8 * 1024 * 1024

let spawned_minor_heap_words = 2 * 1024 * 1024

(* A server keeps what it checks: about a megabyte and a half a theory, and
   a library has thousands. With the runtime's default space overhead of 120
   the major heap grows to over twice what is live. Loading the 127 theories
   below [Algebra.Group.PrimeTI.Hypothesis] on four domains, whose requested
   theory alone keeps its proof observations, left 101 MiB live and peaked at
   a heap of 307 MiB at the default, 252 MiB at an overhead of 80, 230 MiB at
   60 and 194 MiB at 40, in 31 s, 31 s, 30 s and 33 s: 60 gives up no time that
   a loaded machine does not hide. An [o] in OCAMLRUNPARAM is the caller's
   own choice and stands. *)
let space_overhead_percent = 60

(* The collector's settings as the runtime started, before any [Gc.set]:
   its defaults, or what OCAMLRUNPARAM gives. A generated solver runs on
   the main domain, and the SMT benchmarks run it at these. The checker's
   settings slow it down: [graded_cli smtlib] took
   4.55 s on the QF_LRA script TM-0226 and 0.30 s on the QF_ABV script 0273
   at them, against 3.38 s and 0.24 s at these, for the same work-hook
   ticks, with a peak resident set of 244 MB against 134 MB. In the
   benchmark on TM-0226, the 8M-word nursery alone took 34% more cycles
   though it ran 13% fewer instructions, and an overhead of 60 alone took
   15% more. *)
let started = Gc.get ()

type workload = Checking | Routing | Solving

let collect_for workload =
  let configured key = match Sys.getenv_opt "OCAMLRUNPARAM" with
    | Some parameters -> List.exists (fun part -> String.length part > 1 && part.[0] = key && part.[1] = '=')
                           (String.split_on_char ',' parameters)
    | None -> false in
  (* An MCP bridge is a separate process; its routing loop does not need
     the large main-domain nursery used by checking frontends. *)
  let overhead, main_heap, spawned_heap = match workload with
    | Checking -> space_overhead_percent, minor_heap_words, spawned_minor_heap_words
    | Routing -> space_overhead_percent, spawned_minor_heap_words, spawned_minor_heap_words
    | Solving -> started.space_overhead, started.minor_heap_size, started.minor_heap_size in
  if not (configured 'o') then Gc.set {(Gc.get ()) with space_overhead = overhead};
  if not (configured 's') then (
    Gc.set {(Gc.get ()) with minor_heap_size = main_heap};
    Graded.Domain_budget.set_minor_heap spawned_heap)

let tune_runtime ~workload () =
  (try Graded.Domain_budget.check_environment () with Graded.Refusal.Refused {reason; _} -> raise (Usage reason));
  Graded_host.Process_memory.install ();
  (match Sys.getenv_opt "GRADED_MEMORY_LIMIT_MB" with
   | None -> ()
   | Some value -> (match int_of_string_opt value with
       | Some mebibytes when mebibytes >= 0 -> Graded.Runtime_memory.configure ~mebibytes
       | Some _ | None -> raise (Usage "GRADED_MEMORY_LIMIT_MB must be a nonnegative integer")));
  collect_for workload

let rec failure = function
  | Usage reason -> 2, fragment reason
  | Graded_presentation.Publication_error.Failed message | Graded.Refusal.Refused {reason = message; _} | Sys_error message ->
      1, fragment message
  | Unix.Unix_error (error, operation, path) ->
      1, fragment ((if path = "" then operation else path) ^ ": " ^ fragment (Unix.error_message error))
  | Sys.Break | Graded.Control_exception.Cancelled -> 130, "interrupted"
  (* An interruption or exhaustion that arrives while cleaning up after
     another failure is still that interruption or exhaustion. *)
  | Fun.Finally_raised inner when Graded.Control_exception.is_control inner -> failure inner
  | exn ->
      match Graded.Control_exception.exhaustion exn with
      | Some exhausted -> 4, fragment exhausted.message
      | None ->
          (* Anything else is a defect of the program, not of its input. *)
          3, fragment ("internal error: " ^ Graded.Internal_error.describe exn)

(* Standard error may be a pipe whose reader has gone; what cannot be said
   there is not said, and the exit status still tells the outcome. *)
let say line = try prerr_endline line with Sys_error _ -> Graded.Stderr_line.lost ()

let report ~program ~usage exn =
  let status, message = failure exn in
  say (program ^ ": " ^ message);
  if status = 2 then say ("usage: " ^ usage);
  status

let main ~program ~workload ~usage run =
  (* Ctrl-C raises [Sys.Break] where the program is, so that it unwinds to the
     exit below and the exit handlers run, such as the one that writes the
     theory images already queued. Without this the signal ends the process
     where it stands. *)
  Sys.catch_break true;
  (* [SIGUSR1] asks a long run for a report; outside a watch that answers it
     ({!Heartbeat.watch}), it is not to end the process as it would by default. *)
  Sys.set_signal Sys.sigusr1 (Sys.Signal_handle ignore);
  match (tune_runtime ~workload (); run ()) with
  | code -> exit code
  | exception exn -> exit (report ~program ~usage exn)
