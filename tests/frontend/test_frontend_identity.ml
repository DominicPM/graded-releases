(** A stored theory image is installed only by the front end that wrote it,
    as the digest of the directories listed in [src/dune] identifies it.  A
    source outside those directories would change what a theory means without
    changing the digest, so every OCaml source under [src] is either in a
    listed directory or classified here as not deciding what a theory means.
    A new directory fails this test until it is classified, and so does a
    new module of the runtime libraries the front end links, until the
    identity names it. *)
open Check

let source_root = "../src"

(** Directories deciding nothing about a theory's meaning or record: they
    consume a checked theory, render it, judge its text's style, carry
    messages, or run generated solvers on their own inputs. *)
let not_identity =
  [ "codegen"; "editor"; "host"; "presentation"; "research"; "sdk"; "service"; "smtlib"; "style"; "wire";
    "worker" ]

(** The trusted kernel has a digest of its own, [trusted_identity]. *)
let separately_identified = [ "trusted" ]

(** Files directly under [src]: re-exports of modules whose sources the
    digests already cover, the umbrella of the public library, the digests
    themselves, and the release version, which decides no theory's meaning. *)
let root_files =
  [ "frontend_identity.ml"; "frontend_identity.mli"; "kernel.ml"; "kernel.mli"; "prelude.ml"; "prelude.mli";
    "release.ml"; "release.mli"; "release_identifier.ml"; "release_identifier.mli"; "text.ml"; "text.mli";
    "trusted_identity.ml"; "trusted_identity.mli"; "world.ml"; "world.mli" ]

let read path = In_channel.with_open_bin path In_channel.input_all

let is_source name = Filename.check_suffix name ".ml" || Filename.check_suffix name ".mli"

let rec sources directory =
  Array.to_list (Sys.readdir directory)
  |> List.concat_map (fun name ->
         let path = Filename.concat directory name in
         (* The theory workspace holds local research drafts and generated files. *)
         if path = Filename.concat source_root "mathematics/.graded" then []
         else if Sys.is_directory path then sources path else if is_source name then [ path ] else [])

(** The first position at or after [start] where [word] occurs in [text]. *)
let rec find text word start =
  if start + String.length word > String.length text then None
  else if String.equal (String.sub text start (String.length word)) word then Some start
  else find text word (start + 1)

(** The directories named by the [glob_files_rec] dependencies of the rule
    producing [frontend_identity.ml]. *)
let identity_directories dune =
  let target = "(target frontend_identity.ml)" and opening = "(glob_files_rec " in
  let start =
    match find dune target 0 with
    | Some position -> position
    | None -> failwith "src/dune has no rule producing frontend_identity.ml"
  in
  let stop =
    match find dune "(action" start with
    | Some position -> position
    | None -> failwith "the rule producing frontend_identity.ml has no action"
  in
  let rec directories from =
    match find dune opening from with
    | Some position when position < stop ->
        let first = position + String.length opening in
        let slash = String.index_from dune first '/' in
        String.sub dune first (slash - first) :: directories slash
    | Some _ | None -> []
  in
  directories start

(** The runtime libraries outside [src] that the front end links. *)
let runtime_root = "../runtimes/ocaml"

(** The modules of [runtime_root] the rule producing [frontend_identity.ml]
    names, as [(glob_files ../runtimes/ocaml/{a,b}.{ml,mli})] writes them. *)
let identity_runtime_modules dune =
  let opening = "(glob_files " ^ runtime_root ^ "/{" in
  match find dune opening 0 with
  | None -> []
  | Some position ->
      let first = position + String.length opening in
      let close = String.index_from dune first '}' in
      String.split_on_char ',' (String.sub dune first (close - first))

let () =
  let dune = read (Filename.concat source_root "dune") in
  let modules = identity_runtime_modules dune in
  let runtime_sources =
    List.filter (fun name -> is_source name && not (String.starts_with ~prefix:"test_" name))
      (Array.to_list (Sys.readdir runtime_root)) in
  run "every module of the linked runtime libraries is in the front-end identity" (fun () ->
      List.iter (fun name ->
          check (Filename.concat runtime_root name ^ " is in the front-end identity")
            (List.mem (Filename.remove_extension name) modules)) runtime_sources;
      List.iter (fun name ->
          check (name ^ " names a runtime module")
            (List.exists (fun source -> Filename.remove_extension source = name) runtime_sources)) modules)

let () =
  let directories = identity_directories (read (Filename.concat source_root "dune")) in
  let all = sources source_root in
  let top path =
    match String.split_on_char '/' path with
    | ".." :: "src" :: directory :: _ :: _ -> Some directory
    | _ -> None
  in
  run "every OCaml source is identified or classified" (fun () ->
      List.iter
        (fun path ->
          match top path with
          | Some directory ->
              check (path ^ " is in a directory of the front-end identity or classified in this test")
                (List.mem directory directories || List.mem directory not_identity
                || List.mem directory separately_identified)
          | None ->
              check (path ^ " is classified in this test") (List.mem (Filename.basename path) root_files))
        all);
  run "every identity directory holds sources and is classified once" (fun () ->
      List.iter
        (fun directory ->
          check (directory ^ " holds OCaml sources") (List.exists (fun path -> top path = Some directory) all);
          check (directory ^ " is not also excluded")
            (not (List.mem directory not_identity || List.mem directory separately_identified)))
        directories);
  finish ()
