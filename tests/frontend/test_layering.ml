(** The directories of the main library form a strict order, each depending
    only on those below it. [source_dependencies.txt] is [ocamldep]'s record
    of the module names every OCaml source under [src] mentions; a mention of
    a module in a higher layer is a defect, which this test names. *)
open Check

(** The library's layers, lowest first. *)
let layers =
  [ "control"; "derived"; "backwards"; "document"; "language"; "automation"; "environment"; "packages"; "theory";
    "proof"; "frontend"; "service"; "style" ]

(** Directories with no place in the order: separate libraries, whose own
    dune files fix what they depend on. *)
let outside =
  [ "codegen"; "core"; "editor"; "host"; "presentation"; "research"; "sdk"; "smtlib"; "trusted";
    "wire"; "worker" ]

let rank directory =
  let rec position index = function
    | [] -> None
    | layer :: _ when String.equal layer directory -> Some index
    | _ :: rest -> position (index + 1) rest
  in
  position 0 layers

let module_of path =
  String.capitalize_ascii (Filename.remove_extension (Filename.basename path))

let top path =
  match String.split_on_char '/' path with
  | ".." :: "src" :: directory :: _ :: _ -> Some directory
  | _ -> None

(** Each source with the module names it mentions. *)
let dependencies =
  In_channel.with_open_bin "source_dependencies.txt" In_channel.input_all
  |> String.split_on_char '\n'
  |> List.filter_map (fun line ->
         match String.index_opt line ':' with
         | None -> None
         | Some colon ->
             let names = String.sub line (colon + 1) (String.length line - colon - 1) in
             Some (String.sub line 0 colon, String.split_on_char ' ' names |> List.filter (fun name -> name <> "")))

let () =
  let owners = Hashtbl.create 512 in
  List.iter
    (fun (path, _) ->
      match Option.bind (top path) (fun directory -> Option.map (fun _ -> directory) (rank directory)) with
      | Some directory -> Hashtbl.replace owners (module_of path) directory
      | None -> ())
    dependencies;
  run "every directory of src has a place in the order or is named as outside it" (fun () ->
      List.iter
        (fun (path, _) ->
          match top path with
          | Some name ->
              check (name ^ " is a layer or named as outside the layers")
                (Option.is_some (rank name) || List.mem name outside)
          | None -> ())
        dependencies);
  run "no layer depends on a higher one" (fun () ->
      check "the record names modules of the layers" (Hashtbl.length owners > 0);
      let upward =
        List.concat_map
          (fun (path, names) ->
            match Option.bind (top path) rank with
            | None -> []
            | Some own ->
                List.filter_map
                  (fun name ->
                    match Option.bind (Hashtbl.find_opt owners name) rank with
                    | Some target when target > own -> Some (path ^ " depends on " ^ name ^ ", in a higher layer")
                    | Some _ | None -> None)
                  names)
          dependencies
      in
      check_eq "no source depends on a module of a higher layer" ~show:(String.concat "\n") [] upward);
  finish ()
