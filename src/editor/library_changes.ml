[@@@warning "+4"]

open Graded

type file = { path : string; digest : string; text : unit -> string }

type declaration =
  | Removed of { name : string; before : string }
  | Restated of { name : string; before : string; after : string }

type theory = { theory : string; declarations : declaration list; re_exports : string list; unreadable : string option }

type t = { removed : string list; changed : theory list; added : int; edited : int }

(* The theory a file holds, by its path below the root. *)
let theory_of path =
  if Filename.check_suffix path ".grd" then Some (String.concat "." (String.split_on_char '/' (Filename.chop_suffix path ".grd")))
  else None

let normalise text =
  String.split_on_char '\n' text |> List.concat_map (String.split_on_char ' ') |> List.concat_map (String.split_on_char '\t')
  |> List.filter (fun word -> word <> "") |> String.concat " "

(* A command's text up to its first proof, what it states, as written. *)
let statement text (command : Theory_syntax.command) =
  let start = command.range.start in
  let stop = List.fold_left (fun stop (proof : Proof_text.t) ->
      if proof.range.start >= start && proof.range.start < stop then proof.range.start else stop)
      command.range.stop (Theory_syntax.proofs command) in
  String.trim (String.sub text start (stop - start))

(* Imports, headings and scopes shape how a theory is written, not what it
   exports; every other command is compared. *)
let[@warning "-4"] exported (command : Theory_syntax.command) = match command.node with
  | Import _ | Heading _ | Scope _ | Context _ | Notepad _ -> false
  | _ -> true

(* Each exporting command, with its statement and the names it declares. *)
let commands (document : Theory_syntax.t) =
  let text = Source.text document.source in
  List.filter_map (fun command ->
      if exported command then Some (statement text command, Theory_document.declared_names command) else None)
    document.commands

let parse file =
  match Theory_syntax.parse (Source.make ~uri:file.path ~version:0 (file.text ())) with
  | Ok document -> Ok document
  | Error (diagnostic, _) -> Error (Printf.sprintf "%s does not parse: %s" file.path diagnostic.Diagnostic.message)
  | exception Sys_error reason -> Error reason

let public (document : Theory_syntax.t) =
  List.filter_map (fun (import : Theory_syntax.import) ->
      if import.public then Some (Theory_name.to_string import.path) else None) document.imports

let theory_changes name ~before ~after =
  match parse before, parse after with
  | Error reason, _ | _, Error reason -> Some {theory = name; declarations = []; re_exports = []; unreadable = Some reason}
  | Ok earlier, Ok later ->
      (* Statements are compared with their runs of white space collapsed,
         and shown as written. *)
      let stated = Hashtbl.create 64 and named = Hashtbl.create 64 in
      List.iter (fun (statement, names) ->
          Hashtbl.replace stated (normalise statement) ();
          List.iter (fun name -> if not (Hashtbl.mem named name) then Hashtbl.add named name statement) names) (commands later);
      let declarations = List.filter_map (fun (statement, names) ->
          if Hashtbl.mem stated (normalise statement) then None
          else
            let name = String.concat ", " names in
            match List.find_map (Hashtbl.find_opt named) names with
            | Some after -> Some (Restated {name; before = statement; after})
            | None -> Some (Removed {name; before = statement})) (commands earlier) in
      let kept = public later in
      let re_exports = List.filter (fun path -> not (List.mem path kept)) (public earlier) in
      if declarations = [] && re_exports = [] then None
      else Some {theory = name; declarations; re_exports; unreadable = None}

let compare ~before ~after =
  let theories files = List.filter_map (fun file -> Option.map (fun name -> name, file) (theory_of file.path)) files in
  let earlier = theories before and later = theories after in
  let removed = List.filter_map (fun (name, _) -> if List.mem_assoc name later then None else Some name) earlier in
  let added = List.length (List.filter (fun (name, _) -> not (List.mem_assoc name earlier)) later) in
  let edited = ref 0 in
  let changed = List.filter_map (fun (name, before) ->
      match List.assoc_opt name later with
      | Some after when not (String.equal before.digest after.digest) ->
          let changes = theory_changes name ~before ~after in
          if Option.is_none changes then incr edited;
          changes
      | Some _ | None -> None) earlier in
  {removed = List.sort String.compare removed; changed = List.sort (fun a b -> String.compare a.theory b.theory) changed;
   added; edited = !edited}

let markdown ~name ~before ~after changes =
  let buffer = Buffer.create 4096 in
  let line text = Buffer.add_string buffer text; Buffer.add_char buffer '\n' in
  let code text = line "```graded"; line text; line "```" in
  line (Printf.sprintf "## Library %s" name);
  line "";
  line (Printf.sprintf "From %s to %s." before after);
  if changes.removed = [] && changes.changed = [] then (line ""; line "No exported theory or declaration was removed or restated.");
  if changes.removed <> [] then begin
    line "";
    line "Removed theories:";
    line "";
    List.iter (fun theory -> line ("- `" ^ theory ^ "`")) changes.removed
  end;
  List.iter (fun (theory : theory) ->
      line "";
      line (Printf.sprintf "### %s" theory.theory);
      Option.iter (fun reason -> line ""; line ("Not compared: " ^ reason ^ ".")) theory.unreadable;
      List.iter (fun path -> line ""; line (Printf.sprintf "No longer re-exports `%s`." path)) theory.re_exports;
      List.iter (function
          | Removed {name = ""; before} -> line ""; line "Removed or restated:"; line ""; code before
          | Removed {name; before} -> line ""; line (Printf.sprintf "Removed `%s`:" name); line ""; code before
          | Restated {name; before; after} ->
              line ""; line (Printf.sprintf "Restated `%s`, from:" name); line ""; code before; line ""; line "to:"; line ""; code after)
        theory.declarations) changes.changed;
  let plural count = if count = 1 then "theory" else "theories" in
  line "";
  line (Printf.sprintf "%d %s added; %d %s edited without changing a statement." changes.added (plural changes.added)
          changes.edited (plural changes.edited));
  Buffer.contents buffer
