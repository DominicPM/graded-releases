[@@@warning "+4"]

(** Import chains are recomputed from the sources the check actually read, so
    the anchor agrees with what the loader saw rather than with the disk now. *)
open Graded

let imports source =
  let recovered = ref [] in
  let imports = match Theory_syntax.parse ~on_failure:(fun document -> recovered := document.Theory_syntax.imports) source with
    | Ok document -> document.imports
    | Error _ -> !recovered in
  List.map (fun (import : Theory_syntax.import) -> import.path, import.site) imports

let canonical imports =
  List.sort (fun (a, _) (b, _) -> String.compare (Theory_name.to_string a) (Theory_name.to_string b)) imports

(* The names from [name] to the theory whose source has [target] as its URI. *)
let chain sources target =
  let visited = Hashtbl.create 16 in
  let rec reach name =
    let key = Theory_name.to_string name in
    if Hashtbl.mem visited key then None
    else (
      Hashtbl.add visited key ();
      match List.find_opt (fun (candidate, _) -> Theory_name.to_string candidate = key) sources with
      | None -> None
      | Some (_, source) when Source.uri source = target -> Some [name]
      | Some (_, source) ->
          List.find_map (fun (imported, _) -> Option.map (fun path -> name :: path) (reach imported))
            (canonical (imports source))) in
  reach

let anchor ~root ~sources (diagnostic : Diagnostic.t) =
  if diagnostic.primary.source == root then diagnostic
  else
    let target = Source.uri diagnostic.primary.source in
    let reach = chain sources target in
    let found = List.find_map (fun (name, range) -> Option.map (fun path -> range, path) (reach name))
        (canonical (imports root)) in
    let where = Lsp_json.cite diagnostic.primary in
    let range, message, failing = match found with
      | Some (range, [name]) ->
          range, Printf.sprintf "Imported theory %s does not check (%s): %s" (Theory_name.to_string name) where diagnostic.message,
          Theory_name.to_string name
      | Some (range, (first :: rest as path)) ->
          let failing = List.nth path (List.length path - 1) in
          let through = List.filteri (fun index _ -> index < List.length rest - 1) rest in
          let through = if through = [] then "" else
              " (through " ^ String.concat ", " (List.map Theory_name.to_string through) ^ ")" in
          range, Printf.sprintf "Imported theory %s depends on %s%s, which does not check (%s): %s"
            (Theory_name.to_string first) (Theory_name.to_string failing) through where diagnostic.message,
          Theory_name.to_string failing
      | Some (_, []) | None ->
          Source.range root 0 0, Printf.sprintf "An imported theory does not check (%s): %s" where diagnostic.message,
          "the imported theory" in
    {diagnostic with primary = range; message;
     related = {range = diagnostic.primary; message = "The failure in " ^ failing ^ "."} :: diagnostic.related}
