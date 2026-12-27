[@@@warning "+4"]

open Graded
module Names = Map.Make (String)
module J = Graded_wire.Json
type snapshot = {uri : string; version : int; bytes : int; digest : string}
type entry = {theory : Theory.t; snapshot : snapshot option; imports : string list}
type t = entry Names.t

let of_loader ?control loader =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  List.fold_left (fun entries (name, (entry : Theory_loader.entry)) ->
      Search_control.step control;
      let snapshot = Option.map (fun (checked : Theory_document.checked) ->
          let source = checked.document.source in
          let text = Source.text source in
          {uri = Source.uri source; version = Source.version source; bytes = String.length text;
           digest = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)}) (Theory_loader.checked entry) in
      Names.add (Theory_name.to_string name) {theory = entry.theory; snapshot;
        imports = List.map (fun (name, _) -> Theory_name.to_string name) entry.dependencies |> List.sort_uniq String.compare} entries)
    Names.empty (Theory_loader.entries loader)

let contains entries theory =
  match Names.find_opt (Theory_name.to_string (Theory.name theory)) entries with
  | Some entry -> entry.theory == theory
  | None -> false

let digest entries =
  let lines = List.map (fun (name, entry) ->
      name ^ " " ^ Option.fold ~none:"built-in" ~some:(fun snapshot -> snapshot.digest) entry.snapshot ^ "\n") (Names.bindings entries) in
  Digest.BLAKE256.to_hex (Digest.BLAKE256.string (String.concat "" lines))

let json entries =
  J.Object ["basis", J.String "checked-loader-snapshots";
    "digestAlgorithm", J.String "BLAKE2b-256";
    "sources", J.Array (List.map (fun (name, entry) ->
        let source = match entry.snapshot with
          | None -> ["kind", J.String "built-in"; "snapshot", J.Null]
          | Some snapshot -> ["kind", J.String "source"; "snapshot", J.Object [
              "uri", J.String snapshot.uri; "version", J.integer snapshot.version;
              "bytes", J.integer snapshot.bytes; "digest", J.String snapshot.digest]] in
        J.Object (["theory", J.String name;
          "imports", J.Array (List.map (fun name -> J.String name) entry.imports)] @ source))
      (Names.bindings entries))]
