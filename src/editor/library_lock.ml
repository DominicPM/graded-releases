[@@@warning "+4"]

open Graded

type prover = { release : string; kernel : string; build : string }

type library = { name : string; root : string; digest : string; commit : string option }

type t = { current : string; prover : prover; libraries : library list }

let file = "library.lock"

let path libraries = Filename.concat (Library.root libraries (Library.current libraries).name) file

let hidden name = String.length name > 0 && name.[0] = '.'

(* The theory files at or beneath a relative directory of [root], with their
   paths relative to it. *)
let rec theories root relative =
  match Sys.readdir (Filename.concat root relative) with
  | exception Sys_error _ -> []
  | names ->
      Array.to_list names |> List.concat_map (fun name ->
          let entry = relative ^ "/" ^ name in
          if hidden name then []
          else if Sys.is_directory (Filename.concat root entry) then theories root entry
          else if Filename.check_suffix name ".grd" then [entry]
          else [])

(* The theory files of the library at [root], relative to it. *)
let theory_files root =
  let manifest = match Library.read_manifest root with
    | Ok manifest -> manifest
    | Error message -> raise (Sys_error message) in
  List.concat_map (fun namespace ->
      let directory = String.concat "/" (Theory_name.components namespace) in
      let theory = Workspace.file namespace in
      (if Sys.file_exists (Filename.concat root theory) then [theory] else []) @ theories root directory)
    manifest.namespaces

let theories root =
  List.sort_uniq String.compare (theory_files root)
  |> List.filter_map (fun relative ->
      match Theory_name.of_string (String.concat "." (String.split_on_char '/' (Filename.chop_suffix relative ".grd"))) with
      | name -> Some name
      | exception Refusal.Refused _ -> None)

let sources root =
  List.map (fun relative -> relative, Digest.BLAKE256.to_hex (Digest.BLAKE256.file (Filename.concat root relative)))
    (List.sort_uniq String.compare (Library.manifest_file :: theory_files root))

let listing sources =
  let listing = Buffer.create 4096 in
  List.iter (fun (relative, digest) ->
      Buffer.add_string listing relative;
      Buffer.add_char listing '\000';
      Buffer.add_string listing digest;
      Buffer.add_char listing '\n') sources;
  Buffer.contents listing

let digest_of_listing listing = Digest.BLAKE256.to_hex (Digest.BLAKE256.string listing)

let digest root = digest_of_listing (listing (sources root))

(* What [git -C root] prints with these arguments, when it succeeds; none
   when Git is absent or refuses. *)
let git root arguments =
  match Unix.open_process_args_full "git" (Array.of_list ("git" :: "-C" :: root :: arguments)) (Unix.environment ()) with
  | exception Unix.Unix_error _ -> None
  | (output, input, errors) as process ->
      close_out input;
      let printed = In_channel.input_all output in
      ignore (In_channel.input_all errors);
      match Unix.close_process_full process with
      | Unix.WEXITED 0 -> Some (String.trim printed)
      | Unix.WEXITED _ | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> None
      | exception Unix.Unix_error _ -> None

(* The commit checked out where [root] lies, when Git tracks the root's
   manifest and nothing beneath the root differs from that commit. *)
let commit root =
  match git root ["ls-files"; "--"; Library.manifest_file] with
  | None | Some "" -> None
  | Some _ ->
      match git root ["status"; "--porcelain"; "--"; "."] with
      | Some "" -> git root ["rev-parse"; "--verify"; "--quiet"; "HEAD"]
      | Some _ | None -> None

(* [target] relative to [base], both absolute and normalised, when they
   share a directory below the file system's root; otherwise [target]. *)
let relative ~base target =
  let components path = List.filter (fun component -> component <> "") (String.split_on_char '/' path) in
  let rec strip base target = match base, target with
    | b :: base, t :: target when String.equal b t -> strip base target
    | base, target -> List.map (fun _ -> "..") base @ target in
  match components base, components target with
  | b :: _, t :: _ when String.equal b t ->
      (match strip (components base) (components target) with
       | [] -> "."
       | parts -> String.concat "/" parts)
  | _ -> target

let of_libraries ~prover libraries =
  let current = (Library.current libraries).name in
  let base = Library.root libraries current in
  let required = List.filter (fun (manifest : Library.manifest) -> not (String.equal manifest.name current))
      (Library.libraries libraries) in
  {current; prover;
   libraries = List.map (fun (manifest : Library.manifest) ->
       let root = Library.root libraries manifest.name in
       {name = manifest.name; root = relative ~base root; digest = digest root; commit = commit root}) required}

let quoted text = Graded_wire.Json.encode (Graded_wire.Json.String text)

let render lock =
  let member indent key value = Printf.sprintf "%s%s: %s" (String.make indent ' ') (quoted key) value in
  let block indent members = "{\n" ^ String.concat ",\n" members ^ "\n" ^ String.make indent ' ' ^ "}" in
  let library entry =
    String.make 4 ' ' ^ block 4 ([member 6 "name" (quoted entry.name); member 6 "root" (quoted entry.root);
                                  member 6 "digest" (quoted entry.digest)]
                                 @ Option.fold ~none:[] ~some:(fun commit -> [member 6 "commit" (quoted commit)]) entry.commit) in
  block 0 [
    member 2 "library" (quoted lock.current);
    member 2 "prover" (block 2 [member 4 "release" (quoted lock.prover.release); member 4 "kernel" (quoted lock.prover.kernel);
                                member 4 "build" (quoted lock.prover.build)]);
    member 2 "libraries" (match lock.libraries with
      | [] -> "[]"
      | entries -> "[\n" ^ String.concat ",\n" (List.map library entries) ^ "\n  ]")] ^ "\n"

let parse ~path text =
  let open Graded_wire.Json in
  match
    let json = parse ~max_bytes:(16 * 1024 * 1024) text in
    let prover = member "prover" json in
    {current = field "library" as_string json;
     prover = {release = field "release" as_string prover; kernel = field "kernel" as_string prover;
               build = field "build" as_string prover};
     libraries = field "libraries" (elements (fun entry ->
         {name = field "name" as_string entry; root = field "root" as_string entry; digest = field "digest" as_string entry;
          commit = Option.map as_string (member_opt "commit" entry)})) json}
  with
  | lock -> Ok lock
  | exception (Error {offset; message}) -> Error (Printf.sprintf "the lock file %s is malformed at byte %d: %s" path offset message)
  | exception (Schema {path = at; message}) ->
      Error (Printf.sprintf "the lock file %s is malformed at %s: %s" path (String.concat "." at) message)
  | exception (Failure message | Invalid_argument message) -> Error (Printf.sprintf "the lock file %s is malformed: %s" path message)

let difference ~locked lock =
  let differs what was is =
    if String.equal was is then None else Some (Printf.sprintf "%s is %s, but the lock records %s" what is was) in
  let first = List.find_map Fun.id in
  first [
    differs "the library built" locked.current lock.current;
    differs "the prover's release" locked.prover.release lock.prover.release;
    differs "the prover's kernel" locked.prover.kernel lock.prover.kernel;
    differs "the prover's build" locked.prover.build lock.prover.build;
    List.find_map (fun (entry : library) ->
        match List.find_opt (fun (other : library) -> String.equal other.name entry.name) locked.libraries with
        | None -> Some (Printf.sprintf "the library %s, found at %s, is required but the lock records no such library"
                          entry.name entry.root)
        | Some was -> differs (Printf.sprintf "the digest of the library %s, found at %s," entry.name entry.root) was.digest entry.digest)
      lock.libraries;
    List.find_map (fun (was : library) ->
        if List.exists (fun (entry : library) -> String.equal entry.name was.name) lock.libraries then None
        else Some (Printf.sprintf "the lock records the library %s, which is no longer required" was.name)) locked.libraries]
