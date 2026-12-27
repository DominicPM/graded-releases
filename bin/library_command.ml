(** Fetching and publishing libraries; see the interface. *)
open Graded
module Library = Graded_editor.Library
module Lock = Graded_editor.Library_lock
module Store = Graded_editor.Library_store

let fetch_synopsis =
  "graded_cli fetch [--root DIRECTORY] [--store STORE] [--update] [--cold] [--trusted-builder FILE] [--remote-cache URL] \
   [--artefact-cache DIRECTORY]"

let synopsis = "graded_cli library publish --to DIRECTORY [--root DIRECTORY] | library changes [--store STORE] BEFORE AFTER"

let usage_of = function Ok value -> value | Error reason -> raise (Runtime_options.Usage reason)

let short digest = String.sub digest 0 (min 12 (String.length digest))

let root_of (options : Runtime_options.t) =
  match Graded_editor.Workspace.create options.root with
  | workspace -> Graded_editor.Workspace.root workspace
  | exception Invalid_argument reason -> raise (Runtime_options.Usage reason)

(* The stores named on the command line, then those the configuration
   directory's [graded/library-stores] lists, one a line: each a directory
   or an http(s) URL. *)
let stores given =
  let configured = match Builder_signature.configuration "library-stores" with
    | Some path when Sys.file_exists path ->
        In_channel.with_open_bin path In_channel.input_all |> String.split_on_char '\n' |> List.map String.trim
        |> List.filter (fun line -> line <> "" && line.[0] <> '#')
    | Some _ | None -> [] in
  List.map (fun store -> usage_of (Store.open_store store)) given
  @ List.filter_map (fun store -> match Store.open_store store with
      | Ok store -> Some store
      | Error reason -> Printf.eprintf "graded: %s; it is not used\n%!" reason; None) configured

(* The digests the existing lock pins, unless an update ignores it. *)
let locked_digests ~update ~root (manifest : Library.manifest) =
  let path = Filename.concat root Lock.file in
  match In_channel.with_open_bin path In_channel.input_all with
  | exception Sys_error _ -> fun _ -> None
  | _ when update -> fun _ -> None
  | text ->
      let lock = usage_of (Lock.parse ~path text) in
      if not (String.equal lock.current manifest.name) then
        raise (Runtime_options.Usage (Printf.sprintf "the lock file %s is of the library %s, not %s; fetch with --update to \
                                                      replace it" path lock.current manifest.name));
      if not (String.equal lock.prover.release Release.version) then
        raise (Runtime_options.Usage (Printf.sprintf "the lock file %s records Graded release %s, but this prover is %s: use \
                                                      release %s, or fetch with --update to move to this release's libraries"
                                        path lock.prover.release Release.version lock.prover.release));
      fun name -> List.find_map (fun (library : Lock.library) ->
          if String.equal library.name name then Some library.digest else None) lock.libraries

(* Each library an entry requires, directly or not, by name and the digest
   of its sources, as its pack's key binds them. *)
let requirements entries (entry : Store.entry) =
  let find name = List.find_opt (fun (other : Store.entry) -> String.equal other.name name) entries in
  let rec closure found = function
    | [] -> found
    | name :: rest when List.mem_assoc name found -> closure found rest
    | name :: rest -> (match find name with
        | Some (required : Store.entry) -> closure ((name, required.digest) :: found) (required.manifest.requires @ rest)
        | None -> closure found rest) in
  closure [] entry.manifest.requires

(* A library's pack, as fetch found it. *)
type pack = {
  identity : string;
  signer : (string * string) option;  (** The builder and its key's fingerprint, unless the store held the pack already. *)
  outcome : [ `Copied | `Fetched of string | `Held ];
}

let fetch () =
  let given = ref [] and update = ref false in
  let extra = [
    "--store", Arg.String (fun store -> given := !given @ [store]),
    "STORE Fetch from the library store STORE, a directory or an http or https URL, before those of the configuration \
     directory's graded/library-stores; may be repeated";
    "--update", Arg.Set update,
    " Fetch the libraries this prover's release names, ignoring the digests library.lock pins, and record them in it"] in
  let options, arguments =
    Runtime_options.parse ~common:["--root"; "--artefact-cache"; "--trusted-builder"; "--remote-cache"; "--cold"] ~extra
      ~usage:fetch_synopsis () in
  if arguments <> ["fetch"] then raise (Runtime_options.Usage "fetch takes no arguments: it fetches what the library at --root requires");
  let root = root_of options in
  let manifest = usage_of (Library.read_manifest root) in
  usage_of (Library.check_pin ~prover:Release.version manifest);
  let version = Option.value ~default:Release.version manifest.prover in
  let locked = locked_digests ~update:!update ~root manifest in
  let stores = stores !given in
  let entries = match Store.resolve ~stores ~version ~locked manifest with
    | Ok entries -> entries
    | Error reason -> Refusal.refuse reason in
  (* Every requirement's pack is verified before any source is written: a
     dependency no trusted builder vouches for stops the fetch. *)
  let packs =
    if options.cold || entries = [] then []
    else begin
      if not options.signed_images then
        raise (Runtime_options.Usage "GRADED_SIGNED_IMAGES=off forbids the signed packs fetch verifies; fetch with --cold \
                                      to check the libraries from source instead");
      let trust = try Builder_signature.load ~files:options.trusted_builders ()
        with Refusal.Refused {reason; _} -> raise (Runtime_options.Usage reason) in
      if Builder_signature.keys trust = [] then
        Refusal.refuse "no builder is trusted, so no pack can be verified: trust the builder that signed the libraries' \
                        packs with --trusted-builder FILE or in graded/trusted-builders, or fetch with --cold to check them \
                        from source instead";
      let images = Theory_image.create ~secret:(Theory_image.user_secret ()) ~trust
          ~directory:(Filename.concat options.artefact_cache "images") () in
      (* A library's pack is sought in its own store, then the others, then
         the remote cache: in a store's directory of published packs, or,
         from a served store or the remote cache, under its key. A source
         found unreachable is not asked again. *)
      let unreachable = Hashtbl.create 2 in
      let sources = List.map (fun store -> `Store store) stores
                    @ Option.to_list (Option.map (fun cache -> `Cache cache) options.remote_cache) in
      let keyed cache (entry : Store.entry) =
        let named = Remote_cache.to_string cache in
        if Hashtbl.mem unreachable named then Error (Printf.sprintf "the remote cache %s is unreachable" named)
        else
          let key = Theory_image.remote_key images ~build:Graded_build.Build_identity.digest ~library:entry.name
              ~library_digest:entry.digest ~requirements:(requirements entries entry) in
          match Theory_image.fetch_remote images cache ~key ~library:entry.name ~library_digest:entry.digest with
          | Fetched {identity; builder; fingerprint; _} ->
              Ok {identity; signer = Some (builder, fingerprint); outcome = `Fetched named}
          | Held identity -> Ok {identity; signer = None; outcome = `Held}
          | Absent ->
              Error (Printf.sprintf "%s holds no pack of the library %s for these sources and this build" named entry.name)
          | Unreachable reason ->
              Hashtbl.replace unreachable named ();
              Error (Printf.sprintf "the remote cache %s is unreachable (%s)" named reason)
          | Refused reason -> Error (Printf.sprintf "%s: %s" named reason) in
      let seek (entry : Store.entry) = function
        | `Cache cache -> keyed cache entry
        | `Store store ->
            match Store.packs store with
            | None -> keyed (Store.cache store) entry
            | Some published ->
                match Theory_image.install_pack images ~published ~library:entry.name ~library_digest:entry.digest with
                | Ok installed ->
                    Ok {identity = installed.installed_identity; signer = Some (installed.builder, installed.fingerprint);
                        outcome = if installed.already then `Held else `Copied}
                | Error reason -> Error reason in
      let installed = List.map (fun (entry : Store.entry) ->
          let ordered =
            `Store entry.store :: List.filter (function `Store store -> store != entry.store | `Cache _ -> true) sources in
          let rec first refusals = function
            | [] -> Error (List.rev refusals)
            | source :: rest ->
                match seek entry source with
                | Ok pack -> Ok pack
                | Error reason -> first (reason :: refusals) rest in
          entry.name, first [] ordered) entries in
      Theory_image.close images;
      (match List.filter_map (function name, Error reasons -> Some (name, reasons) | _, Ok _ -> None) installed with
       | [] -> ()
       | refused ->
           Refusal.refuse (String.concat "; " (List.map (fun (name, reasons) ->
               Printf.sprintf "the library %s is untrusted: %s" name (String.concat "; " reasons)) refused)
                           ^ "; trust its builder with --trusted-builder FILE, or fetch with --cold to check it from source"));
      List.filter_map (function name, Ok pack -> Some (name, pack) | _, Error _ -> None) installed
    end in
  let fetched = Store.fetched root in
  List.iter (fun (entry : Store.entry) ->
      let destination = Filename.concat fetched entry.name in
      let placement = match Store.place entry ~destination with
        | Ok placement -> placement
        | Error reason -> Refusal.refuse reason in
      let pack = match List.assoc_opt entry.name packs with
        | Some pack ->
            Printf.sprintf "; its pack %s%s %s" (short pack.identity)
              (match pack.signer with
               | Some (builder, fingerprint) -> Printf.sprintf ", signed by builder %s (%s)," builder fingerprint
               | None -> "")
              (match pack.outcome with
               | `Copied -> "is copied into the store"
               | `Fetched cache -> "is fetched from the remote cache " ^ cache
               | `Held -> "was already in the store")
        | None -> if options.cold then "; no pack is read, so its theories are checked from source" else "" in
      Printf.printf "%s %s (sources %s) %s %s%s.\n" (match placement with Placed -> "Fetched" | Present -> "Kept")
        entry.name (short entry.digest) (match placement with Placed -> "into" | Present -> "in")
        (Filename.concat (Filename.concat ".graded" "libraries") entry.name) pack) entries;
  (* A library fetched before that is no longer required is removed, so
     that the library path offers only what the lock records. *)
  (match Sys.readdir fetched with
   | exception Sys_error _ -> ()
   | names -> Array.iter (fun name ->
       if name.[0] <> '.' && not (List.exists (fun (entry : Store.entry) -> String.equal entry.name name) entries) then begin
         Graded_core.File.remove_tree (Filename.concat fetched name);
         Printf.printf "Removed %s, which the library no longer requires.\n" name
       end) names);
  (match Runtime_options.resolve_libraries options with
   | Some libraries -> Runtime_options.lock_libraries ~locked:false libraries
   | None -> ());
  if entries = [] then Printf.printf "The library %s requires no library.\n" manifest.name;
  0

let publish () =
  let destination = ref None in
  let extra = ["--to", Arg.String (fun directory -> destination := Some directory),
               "DIRECTORY The library store to publish into, created if absent"] in
  let options, arguments = Runtime_options.parse ~common:["--root"] ~extra ~usage:synopsis () in
  if arguments <> ["library"; "publish"] then raise (Runtime_options.Usage "library publish takes no arguments");
  let destination = match !destination with
    | Some destination -> destination
    | None -> raise (Runtime_options.Usage "library publish requires --to DIRECTORY") in
  let root = root_of options in
  let manifest = usage_of (Library.read_manifest root) in
  usage_of (Library.check_pin ~prover:Release.version manifest);
  let version = Option.value ~default:Release.version manifest.prover in
  match Store.publish ~root ~version destination with
  | Error reason -> Refusal.refuse reason
  | Ok publication ->
      let files count = if count = 1 then "1 file" else Printf.sprintf "%d files" count in
      Printf.printf "Published release %s of the library %s (sources %s) into %s: %s written, %s already there%s.\n"
        publication.version publication.name (short publication.digest) destination (files publication.written)
        (files publication.present)
        (match publication.release with
         | New -> ""
         | Unchanged -> "; the release already named these sources"
         | Replaced earlier -> Printf.sprintf "; the development release named the sources %s before" (short earlier));
      0

(* The sources of a version a [library changes] argument names: a library's
   root, or NAME@RELEASE or NAME@DIGEST in a store. *)
let version stores argument =
  let module Changes = Graded_editor.Library_changes in
  if Sys.file_exists argument && Sys.is_directory argument then
    let manifest = usage_of (Library.read_manifest argument) in
    let sources = Lock.sources argument in
    let digest = Lock.digest_of_listing (Lock.listing sources) in
    manifest.name, Printf.sprintf "`%s` (sources %s)" argument (short digest),
    List.map (fun (path, digest) ->
        {Changes.path; digest; text = (fun () -> In_channel.with_open_bin (Filename.concat argument path) In_channel.input_all)})
      sources
  else
    match String.index_opt argument '@' with
    | None -> raise (Runtime_options.Usage (Printf.sprintf "%s is neither a library's root nor NAME@RELEASE or NAME@DIGEST" argument))
    | Some at ->
        let name = String.sub argument 0 at and wanted = String.sub argument (at + 1) (String.length argument - at - 1) in
        let found = List.find_map (fun store ->
            let digest = match Store.release store ~name ~version:wanted with
              | Ok (Some digest) -> Some digest
              | Ok None | Error _ -> Some wanted in
            match Option.map (fun digest -> Store.entry store ~name ~digest) digest with
            | Some (Ok (Some entry)) -> Some entry
            | Some (Ok None | Error _) | None -> None) stores in
        match found with
        | None -> Refusal.refuse (Printf.sprintf "no library store holds release or sources %s of the library %s (searched %s)"
                                    wanted name (String.concat ", " (List.map Store.location stores)))
        | Some entry ->
            name, Printf.sprintf "%s (sources %s)" argument (short entry.digest),
            List.map (fun (path, digest) ->
                {Changes.path; digest; text = (fun () -> match Store.contents entry ~digest with
                     | Ok text -> text
                     | Error reason -> raise (Sys_error reason))}) entry.sources

let changes () =
  let given = ref [] in
  let extra = ["--store", Arg.String (fun directory -> given := !given @ [directory]),
               "STORE Find NAME@RELEASE and NAME@DIGEST in the library store STORE, a directory or an http or https URL; \
                may be repeated"] in
  let _options, arguments = Runtime_options.parse ~common:[] ~extra ~usage:synopsis () in
  match arguments with
  | ["library"; "changes"; before; after] ->
      let stores = stores !given in
      let name, before_label, before = version stores before in
      let later, after_label, after = version stores after in
      if not (String.equal name later) then
        raise (Runtime_options.Usage (Printf.sprintf "the versions compared are of two libraries, %s and %s" name later));
      print_string (Graded_editor.Library_changes.markdown ~name ~before:before_label ~after:after_label
                      (Graded_editor.Library_changes.compare ~before ~after));
      0
  | _ -> raise (Runtime_options.Usage "library changes takes the two versions to compare: BEFORE AFTER")

let run () =
  match Array.to_list Sys.argv with
  | _ :: "fetch" :: _ -> fetch ()
  | _ :: "library" :: "publish" :: _ -> publish ()
  | _ :: "library" :: "changes" :: _ -> changes ()
  | _ :: "library" :: ("--help" | "-help") :: _ -> print_endline ("usage: " ^ synopsis); 0
  | _ :: "library" :: [] -> raise (Runtime_options.Usage "library takes a subcommand: publish or changes")
  | _ :: "library" :: other :: _ -> raise (Runtime_options.Usage (Printf.sprintf "unknown library subcommand %S; they are publish and changes" other))
  | _ -> raise (Runtime_options.Usage "expected fetch or library")
