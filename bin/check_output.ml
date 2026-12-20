(** What checking prints; see the interface. *)
open Graded

let use_color () =
  let present name = Option.is_some (Sys.getenv_opt name) in
  if present "NO_COLOR" then false
  else if Sys.getenv_opt "CLICOLOR_FORCE" = Some "1" then true
  else Sys.getenv_opt "TERM" <> Some "dumb" && Unix.isatty Unix.stderr

let style color code text = if color then "\027[" ^ code ^ "m" ^ text ^ "\027[0m" else text

let print ~display ~color diagnostic = Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color) diagnostic

type warned = { warnings : int; undocumented : int }

let collect ~require_documentation (checked : Theory_document.checked) =
  let warnings = checked.warnings @ List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
  and undocumented = if require_documentation then Theory_document.undocumented checked else [] in
  let warned = List.filter (fun (diagnostic : Diagnostic.t) -> diagnostic.severity <> Diagnostic.Information) warnings in
  warnings @ undocumented, {warnings = List.length warned; undocumented = List.length undocumented}

let report ~display ~color collected =
  List.fold_left (fun counts (diagnostics, warned) ->
      List.iter (print ~display ~color) diagnostics;
      {warnings = counts.warnings + warned.warnings; undocumented = counts.undocumented + warned.undocumented})
    {warnings = 0; undocumented = 0} collected

let warnings ~display ~color ~require_documentation checked =
  report ~display ~color (List.map (fun (_, checked) -> collect ~require_documentation checked) checked)

let failures ~display ~color closure =
  let failed = List.filter_map (function theory, Theory_loader.Failed diagnostic -> Some (theory, diagnostic) | _ -> None) closure
  and blocked = List.filter_map (function theory, Theory_loader.Blocked by -> Some (theory, by) | _ -> None) closure in
  List.iter (fun (_, diagnostic) -> print ~display ~color diagnostic) failed;
  List.iter (fun (theory, by) ->
      Printf.eprintf "%s %s, since it imports %s, which failed\n%!" (style color "33" "not checked")
        (Graded_editor.Workspace.file theory) (Graded_editor.Workspace.file by)) blocked;
  failed, blocked

let crashed (diagnostic : Diagnostic.t) = diagnostic.code = Diagnostic.Internal_exception
