(** Mutation audit: each statement rechecked with one change at a time; see
    the interface. *)
open Graded

type mode = Premises | Context | Imports | Tags

(* A mutant that still checks has to do so within the original's effort: one
   that does not is a proof that needed what was removed, found slowly. The
   effort is counted in search steps, so a verdict does not depend on the
   machine or its load. The wall clock is only a watchdog against a recheck
   that hangs between steps, and a recheck it stops has no verdict. *)
let steps = 100_000
let watchdog_seconds = 20.

type verdict = Checks | Fails | Inconclusive

let recheck theory command =
  let deadline = Deadline.after watchdog_seconds in
  let control = Search_control.start
      {Search_control.default with max_steps = steps; cancelled = (fun () -> Deadline.expired deadline)} in
  match Theory_document.execute ~control theory command with
  | Ok _ -> Checks
  | Error _ -> Fails
  | exception Search_control.Resource_limit _ -> Fails
  | exception Search_control.Cancelled -> Inconclusive

(* The lemma a changed text states, read as a one-command document. A change
   that does not read as a lemma was made wrongly, and is a defect. *)
let reparse text =
  let source = Source.make ~uri:"file:///Audit.grd" ~version:0 ("theory Audit where\n\n" ^ text ^ "\n") in
  match Theory_syntax.parse source with
  | Error failure -> failwith ("a change does not parse: " ^ Diagnostic.to_string (Theory_syntax.summary failure))
  | Ok document ->
      match List.find_opt (fun (command : Theory_syntax.command) ->
          match command.node with Theory_syntax.Lemma _ -> true | _ -> false) document.commands with
      | Some command -> command
      | None -> failwith "a change does not state a lemma"

let is_identifier text =
  text <> "" && String.for_all (fun c -> c = '_' || c = '\'' || c = '.' || Char.code c >= 0x80
                                         || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) text

let splice text first last replacement =
  String.sub text 0 first ^ replacement ^ String.sub text last (String.length text - last)

(* Every premise in turn becomes [⊤], keeping its label. The text changed and
   what was changed. *)
let premise_mutants pre (command : Theory_syntax.command) (lemma : Theory_syntax.lemma) =
  let text = Source.slice command.range and base = command.range.start in
  let fixed = match Theory.target pre with None -> [] | Some (_, locale) -> Locale.parameters locale in
  let ranges = ref [] in
  (* The statement checked in this same state, so it reads again. *)
  (match Parser.parse_lemma_range (Theory.syntax pre) ~scope:(Theory.scope pre) ~fixed
           ~on_assumptions:(fun found -> ranges := found) lemma.statement with
   | Ok _ -> ()
   | Error diagnostic -> failwith ("the statement does not read again: " ^ Diagnostic.to_string diagnostic));
  List.concat (List.mapi (fun index (range : Source.range) ->
      let first = range.start - base and last = range.stop - base in
      let entry = String.sub text first (last - first) in
      let name = match String.index_opt entry ':' with
        | Some i when is_identifier (String.sub entry 0 i) -> Some (String.sub entry 0 i)
        | _ -> None in
      let body = match name with
        | Some name -> String.sub entry (String.length name + 1) (String.length entry - String.length name - 1)
        | None -> entry in
      if String.trim body = "⊤" then []
      else
        let label = match name with Some name -> name ^ ": " | None -> "" in
        [splice text first last (label ^ "⊤"),
         Printf.sprintf "assumption %s is not needed"
           (match name with Some name -> name | None -> string_of_int (index + 1))]) !ranges)

(* How a class is written at this position: its shortest spelling in scope,
   and the theory to import when the scope does not reach it at all. *)
let spelling pre canonical =
  let identity = Ident.of_string canonical in
  let short = Ident.of_string (Ident.basename identity) in
  (* The scope reaches the class when its basename alone names it. *)
  let reached = try
      List.exists (fun (entity : Documentation.entity) -> Ident.components entity.name = Ident.components identity)
        (Theory.resolve_entities pre (Some Documentation.Class) short)
    with Graded.Refusal.Refused _ -> false in
  if reached then Ident.to_string short, None
  else
    let components = Ident.components identity in
    canonical, Some (String.concat "." (List.filteri (fun i _ -> i < List.length components - 1) components))

(* The canonical names of the classes a written class extends directly; none
   when the braces name no class, as a set written [{x}] does. A name that
   resolves to several classes, or to one whose declaration cannot be read,
   is a defect, raised. *)
let superclasses pre written =
  match Theory.resolve_entities pre (Some Documentation.Class) (Ident.of_string written) with
  | [] | exception Graded.Refusal.Refused _ -> []
  | [entity] ->
      List.map (fun (operation : Type_class.operation) -> fst (Syntax.destruct_type operation.ty))
        (Theory.type_class pre entity.Documentation.name).superclasses
  | entities ->
      failwith (Printf.sprintf "the class %s resolves to %d classes" written (List.length entities))

(* The brace groups of the statement's fixes clause, as the span inside the
   braces and the classes it names. *)
let constraint_groups text =
  let length = String.length text in
  let stops = ["assumes"; "shows"; "obtains"] in
  let starts_with_keyword line =
    let line = String.trim line in
    List.exists (fun word -> String.starts_with ~prefix:(word ^ " ") line || line = word) stops in
  let rec region_end offset = function
    | [] -> length
    | line :: rest ->
        if offset > 0 && starts_with_keyword line then offset
        else region_end (offset + String.length line + 1) rest in
  let limit = region_end 0 (String.split_on_char '\n' text) in
  let rec groups position found =
    match String.index_from_opt text position '{' with
    | Some opening when opening < limit ->
        (match String.index_from_opt text opening '}' with
         | Some closing when closing < limit ->
             let before = String.trim (String.sub text 0 opening) in
             let names = List.map String.trim (String.split_on_char ',' (String.sub text (opening + 1) (closing - opening - 1))) in
             let found = if String.ends_with ~suffix:":" before && List.for_all is_identifier names
               then (opening + 1, closing, names) :: found else found in
             groups (closing + 1) found
         | _ -> List.rev found)
    | _ -> List.rev found
    | exception Invalid_argument _ -> List.rev found in
  groups 0 []

(* Each class of a constraint replaced by what it extends, singly and
   together, or dropped where others remain. *)
let context_mutants pre (command : Theory_syntax.command) (lemma : Theory_syntax.lemma) =
  let text = Source.slice command.range in
  let offset = lemma.statement.start - command.range.start in
  let statement = Source.slice lemma.statement in
  List.concat_map (fun (first, last, names) ->
      List.concat (List.mapi (fun position written ->
          let others = List.filteri (fun other _ -> other <> position) names in
          let mutant replacement =
            let before = List.filteri (fun other _ -> other < position) names
            and after = List.filteri (fun other _ -> other > position) names in
            splice text (offset + first) (offset + last) (String.concat ", " (before @ replacement @ after)) in
          let supers = List.map (fun super -> spelling pre super) (superclasses pre written) in
          let describe group =
            let imports = List.sort_uniq String.compare (List.filter_map snd group) in
            String.concat ", " (List.map fst group)
            ^ (if imports = [] then "" else " (import " ^ String.concat ", " imports ^ ")") in
          let singles = List.map (fun super -> mutant [fst super],
                                               Printf.sprintf "constraint %s could be %s" written (describe [super])) supers in
          let together = if List.length supers > 1
            then [mutant (List.map fst supers), Printf.sprintf "constraint %s could be %s" written (describe supers)] else [] in
          let dropped = if others <> [] then [mutant [], Printf.sprintf "constraint %s could be dropped" written] else [] in
          singles @ together @ dropped) names))
    (constraint_groups statement)

(* What an audit of a theory found: the findings it printed, and the
   statements it left unaudited because their changes could not be made. *)
type tally = { found : int; unaudited : int }

let file = Graded_editor.Workspace.file

(* A finding is printed on standard output; one the watchdog left unjudged
   is a note, and is no finding. *)
let print_finding ~found theory line severity message =
  if severity = Check_output.Warning then incr found;
  print_endline (Check_output.finding ~file:(file theory) ~line severity message);
  flush stdout

(* The statements left unaudited are each reported on standard error: a
   statement with nothing to change has no changes, and anything else is a
   defect of the audit, never a statement that is as strong as it can be. *)
let audit_theory mode name (checked : Theory_document.checked) =
  let found = ref 0 in
  let commands = Array.of_list checked.document.commands and results = Array.of_list checked.results in
  if Array.length commands <> Array.length results then begin
    prerr_endline (Check_output.finding ~file:(file name) Error
                     (Printf.sprintf "its %d commands have %d results, so it was not audited"
                        (Array.length commands) (Array.length results)));
    {found = 0; unaudited = Array.fold_left (fun count (command : Theory_syntax.command) ->
        match command.node with Theory_syntax.Lemma _ -> count + 1 | _ -> count) 0 commands}
  end else begin
    let unaudited = ref 0 in
    Array.iteri (fun index (command : Theory_syntax.command) ->
        match command.node with
        | Theory_syntax.Lemma lemma ->
            let pre = if index = 0 then checked.initial else results.(index - 1).Theory_document.theory in
            let line = (Source.position command.range.source command.range.start).line + 1 in
            let mutants = match List.map (fun (text, finding) -> reparse text, finding) (match mode with
                | Premises -> premise_mutants pre command lemma
                | Context -> context_mutants pre command lemma
                | Imports | Tags -> []) with
              | mutants -> mutants
              | exception exn when not (Control_exception.is_control exn) ->
                  incr unaudited;
                  prerr_endline (Check_output.finding ~file:(file name) ~line Error
                                   (Printf.sprintf "%s: its changes could not be made: %s" (Ident.to_string lemma.name)
                                      (match exn with Graded.Refusal.Refused {reason = message; _} -> message | exn -> Printexc.to_string exn)));
                  [] in
            let report severity finding =
              print_finding ~found name line severity (Ident.to_string lemma.name ^ ": " ^ finding) in
            List.iter (fun (changed, finding) ->
                match recheck pre changed with
                | Checks -> report Warning finding
                | Inconclusive ->
                    report Note (Printf.sprintf "inconclusive, since the recheck ran past the %g s watchdog: %s"
                                   watchdog_seconds finding)
                | Fails -> ()) mutants
        | _ -> ()) commands;
    {found = !found; unaudited = !unaudited}
  end

(* An import is not needed when its theory still checks without it. Only the
   theory is reloaded: its imports are the warm entries of the first load, so
   each question costs one theory. Imports that are re-exported are the
   contents of a directory theory and are not questioned; every other one is,
   a prelude theory's as much as any, since the prelude needs naming only for
   an alias. The reload spends the theory's own search allowance, as any
   check of it does, and the watchdog stops it once one command has run
   longer than a statement's recheck may, leaving that import unjudged. *)
let audit_imports (options : Runtime_options.t) backend loader read wanted =
  let found = ref 0 in
  let memo = Hashtbl.create 512 in
  let read name =
    let key = Theory_name.to_string name in
    match Hashtbl.find_opt memo key with
    | Some found -> found
    | None -> let found = read name in Hashtbl.add memo key found; found in
  List.iter (fun (theory, (entry : Theory_loader.entry)) ->
      if List.mem (Theory_name.to_string theory) wanted then
      Option.iter (fun (checked : Theory_document.checked) ->
          let source = checked.document.source in
          let text = Source.text source in
          List.iter (fun (import : Theory_syntax.import) ->
              if not import.public then begin
                let first = try String.rindex_from text (max 0 (import.site.start - 1)) '\n' + 1 with Not_found -> 0 in
                let last = match String.index_from_opt text import.site.stop '\n' with
                  | Some newline -> newline + 1 | None -> String.length text in
                let mutated = Source.make ~uri:(Source.uri source) ~version:(Source.version source + 1)
                    (splice text first last "") in
                let read' name = if Theory_name.components name = Theory_name.components theory then Ok mutated else read name in
                let quiet_until = Atomic.make (Deadline.after watchdog_seconds) in
                let control = Search_control.start
                    {Search_control.default with cancelled = (fun () -> Deadline.expired (Atomic.get quiet_until))} in
                Search_control.quiet control;
                let report severity finding =
                  print_finding ~found theory ((Source.position source import.site.start).line + 1) severity finding in
                let finding = Printf.sprintf "import %s is not needed" (Theory_name.to_string import.path) in
                match Theory_loader.load ~jobs:options.Runtime_options.jobs ~control ~backend loader ~read:read' theory
                        ~on_activity:(fun _ -> Atomic.set quiet_until (Deadline.after watchdog_seconds)) with
                | Ok _ -> report Warning finding
                | Error _ -> ()
                | exception Search_control.Cancelled ->
                    report Note (Printf.sprintf "inconclusive, since a command of the reload ran past the %g s watchdog: %s"
                                   watchdog_seconds finding)
              end) checked.document.imports) (Theory_loader.checked entry)) (Theory_loader.entries loader);
  !found

let run ?against (options : Runtime_options.t) mode names =
  let documentation_inputs = if mode = Tags then Some (Graded_presentation.Library_documentation.capture options.root) else None in
  (* The list is read before any theory is loaded, so that a list that
     cannot be read is found at once. *)
  let against = Option.map Tag_audit.read_list against in
  let setup = Runtime_options.setup options in
  let {Runtime_options.base; read; display; backend; _} = setup in
  (* Several theories are loaded together, through a theory of their own. *)
  let name, read, admit = Runtime_options.roots ?admit:setup.admit read names in
  let control = Search_control.start Search_control.default in
  Search_control.quiet control;
  let backend = backend () in
  (* The theories audited command by command: the requested ones and what
     they re-export.  Every other import is installed whole from its image. *)
  let wanted = Runtime_options.reexported setup.read names in
  let whole theory = not (List.mem (Theory_name.to_string theory) wanted) in
  let loaded = Theory_loader.load ~jobs:options.jobs ~control ~backend
      (Theory_loader.create ?verifier:(Runtime_options.verifier ~whole setup) ?recorded:(Runtime_options.recorded setup) ?admit base) ~read name in
  Runtime_options.report_artefacts setup;
  match loaded with
  | Error diagnostic ->
      Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color:false) diagnostic; 1
  | Ok (loader, _) ->
      let entries = Theory_loader.entries loader in
      let audited = List.filter_map (fun (theory, (entry : Theory_loader.entry)) ->
          if List.mem (Theory_name.to_string theory) wanted then Option.map (fun checked -> theory, checked) (Theory_loader.checked entry) else None) entries in
      (match mode with
       | Tags -> Tag_audit.run (Option.get documentation_inputs) ~against audited
       | Imports -> if audit_imports options backend loader read wanted = 0 then 0 else 1
       | Premises | Context ->
           let tally = List.fold_left (fun tally (theory, checked) ->
               Printf.eprintf "auditing %s\n%!" (Theory_name.to_string theory);
               let theory = audit_theory mode theory checked in
               {found = tally.found + theory.found; unaudited = tally.unaudited + theory.unaudited})
               {found = 0; unaudited = 0} audited in
           if tally.unaudited > 0 then
             Printf.eprintf "graded_cli: %d statement%s could not be audited\n%!" tally.unaudited
               (if tally.unaudited = 1 then "" else "s");
           if tally.found = 0 && tally.unaudited = 0 then 0 else 1)
