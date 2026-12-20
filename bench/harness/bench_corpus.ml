(** Corpus manifests and the fetched archives they name. *)
module Json = Graded_wire.Json

type instance = { path : string; name : string; family : string; expected : string option }

let cache () = match Sys.getenv_opt "GRADED_BENCH_CACHE" with
  | Some directory -> directory
  | None -> Filename.concat (Sys.getenv "HOME") ".cache/graded-bench"

let rec files ~extension path =
  if Sys.is_directory path then
    Sys.readdir path |> Array.to_list |> List.sort String.compare
    |> List.concat_map (fun name -> files ~extension (Filename.concat path name))
  else if Filename.check_suffix path extension then [path]
  else []

let take limit list = match limit with
  | None -> list
  | Some limit -> List.filteri (fun index _ -> index < limit) list

let instances ~extension ?families ?limit manifest =
  let text = In_channel.with_open_bin manifest In_channel.input_all in
  let json = Json.parse ~max_bytes:(1 lsl 24) text in
  let corpus = Json.as_string (Json.member "corpus" json) in
  let wanted name family = match families with
    | None -> true
    | Some names -> List.mem name names || List.mem family names in
  Json.as_array (Json.member "archives" json) |> List.concat_map (fun archive ->
      let name = Json.as_string (Json.member "name" archive) in
      let group = match Json.member_opt "family" archive with
        | Some (Json.String family) -> family
        | _ -> name in
      if not (wanted name group) then [] else
        let sha256 = match Json.member_opt "sha256" archive with
          | Some (Json.String sha256) -> sha256
          | _ -> failwith (Printf.sprintf "%s: archive %s has no recorded SHA-256" manifest name) in
        let directory = Filename.concat (Filename.concat (cache ()) corpus)
            (name ^ "-" ^ String.sub sha256 0 16) in
        if not (Sys.file_exists (Filename.concat directory "complete")) then
          failwith (Printf.sprintf "%s is not fetched; run python3 -I bench/fetch.py %s %s"
                      name manifest name);
        let expected = match Json.member_opt "status" archive with
          | Some (Json.String status) -> Some status
          | _ -> None in
        let root = Filename.concat directory "files" in
        let skip = String.length root + 1 in
        files ~extension root |> take limit
        |> List.map (fun path ->
            {path; name = String.sub path skip (String.length path - skip); family = group; expected}))

(* The components of a path made absolute, with "." and ".." resolved. *)
let components path =
  let path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  List.fold_left (fun reversed part -> match part, reversed with
      | ("" | "."), _ -> reversed
      | "..", _ :: rest -> rest
      | "..", [] -> []
      | part, _ -> part :: reversed) [] (String.split_on_char '/' path) |> List.rev

let rec common left right = match left, right with
  | x :: left, y :: right when x = y -> x :: common left right
  | _ -> []

let rec drop prefix list = match prefix, list with
  | _ :: prefix, _ :: list -> drop prefix list
  | _, list -> list

let of_paths ~extension paths =
  let given = List.map (fun path -> path, files ~extension path) paths in
  let roots = List.map (fun (path, _) ->
      components (if Sys.is_directory path then path else Filename.dirname path)) given in
  let root = match roots with [] -> [] | first :: rest -> List.fold_left common first rest in
  List.concat_map (fun (_, found) -> List.map (fun path ->
      {path; name = String.concat "/" (drop root (components path)); family = "files"; expected = None})
      found) given
