[@@@warning "+4"]

(** Suggestions are computed on request from the checked view, so they always
    describe names visible in the snapshot the diagnostic belongs to. *)
open Graded

let name_character = function 'A'..'Z' | 'a'..'z' | '0'..'9' | '_' | '\'' | '.' -> true | _ -> false

(* The written name inside the diagnostic's range, as a whole word: one not
   continued by a subscript digit or a combining mark on either side. *)
let locate (primary : Source.range) name =
  let text = Source.text primary.source and length = String.length name in
  let ends_in_mark index = List.exists (fun width -> index >= width && Ident.mark text (index - width) = width) [2; 3] in
  let rec find index =
    if length = 0 || index + length > primary.stop then None
    else if String.sub text index length = name
         && (index = 0 || not (name_character text.[index - 1] || (index >= 3 && Ident.subscript text (index - 3))
                               || ends_in_mark index))
         && (index + length = String.length text
             || not (name_character text.[index + length] || Ident.subscript text (index + length)
                     || Ident.mark text (index + length) > 0))
    then Some (Source.range primary.source index (index + length))
    else find (index + 1) in
  find primary.start

(* The name an unknown-name diagnostic reports: the last word of its first
   line, which each such message ends with. *)
let written message =
  let first = List.hd (String.split_on_char '\n' message) in
  match List.rev (String.split_on_char ' ' (String.trim first)) with
  | name :: _ :: _ when name <> "" -> Some name
  | _ -> None

let replacements range written names = List.map (fun name ->
    {Diagnostic.title = Printf.sprintf "Replace %s with %s" written name;
     edits = [{range; replacement = name}]}) (Text.nearest written names)

(* How a canonical name is written at this position: its basename when that
   resolves back to it, otherwise the name itself. *)
let spelling ~resolves canonical =
  let basename = Ident.basename canonical in
  if (try resolves (Ident.make [basename]) = Some canonical with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> false)
  then basename else Ident.to_string canonical

let fact_names ?control theory view cursor =
  let known = Hashtbl.create 1024 in
  List.iter (fun (name, _) -> Hashtbl.replace known (Ident.to_string name) ()) (Theory.fact_index theory);
  let resolves name = try Namespace.resolve (Theory.scope theory) ~exists:(Hashtbl.mem known) name with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None in
  let _, local = Queries.local_context (Queries.snapshot ?control view cursor) in
  List.map fst local @ List.map (fun (name, _) -> spelling ~resolves name) (Theory.fact_index theory)

let method_names theory =
  let known = Hashtbl.create 16 in
  List.iter (fun name -> Hashtbl.replace known (Ident.to_string name) ()) (Theory.macro_names theory);
  let resolves name = try Namespace.resolve (Theory.scope theory) ~exists:(Hashtbl.mem known) name with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None in
  List.map fst Proof_method.documentation @ List.map (spelling ~resolves) (Theory.macro_names theory)

let locale_names theory =
  let resolves name = try Some (fst (Theory.locale theory name)) with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None in
  List.map (spelling ~resolves) (Theory.locale_names theory)

let constant_names theory =
  let signature = Theory.signature theory in
  let constants = List.map fst (Kernel.constants signature)
                  @ List.map fst (Term_alias.bindings (Theory.syntax theory).aliases) in
  let known = Hashtbl.create 256 in
  List.iter (fun name -> Hashtbl.replace known name ()) constants;
  let resolves name = try Namespace.resolve (Theory.scope theory) ~exists:(Hashtbl.mem known) name with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None in
  List.filter_map (fun name -> try Some (spelling ~resolves (Ident.of_string name)) with Refusal.Refused _ -> None) constants

(* Where the parser expected a closing keyword, insert it on its own line. *)
let insertion (primary : Source.range) keyword =
  let text = Source.text primary.source in
  let at_line_start = primary.start = 0 || text.[primary.start - 1] = '\n' in
  {Diagnostic.title = "Insert " ^ keyword;
   edits = [{range = Source.range primary.source primary.start primary.start;
             replacement = if at_line_start then keyword ^ "\n" else "\n" ^ keyword}]}

let suggestions ?control view (diagnostic : Diagnostic.t) =
  let primary = diagnostic.primary in
  (* Only a missing qed has a parser fix. *)
  let[@warning "-4"] parser_fixes = match diagnostic.code with
    | Diagnostic.Proof_missing_qed when primary.start = primary.stop -> [insertion primary "qed"]
    | Diagnostic.Theory_missing_end when primary.start = primary.stop -> [insertion primary "end"]
    | _ -> [] in
  let scoped = match view with
    | Some view when (match Queries.checked_source view with Some source -> source == primary.source | None -> false) ->
        let cursor = Queries.at_offset (Document_text.make primary.source) primary.start in
        let theory = Queries.context ?control view cursor in
        let unknown names = match written diagnostic.message with
          | Some name -> (match locate primary name with
              | Some range -> replacements range name (names ())
              | None -> [])
          | None -> [] in
        (* Only these codes suggest similar names. *)
        let[@warning "-4"] named = match diagnostic.code with
          | Diagnostic.Fact_unknown -> unknown (fun () -> fact_names ?control theory view cursor)
          | Diagnostic.Proof_unknown_method -> unknown (fun () -> method_names theory)
          | Diagnostic.Locale_unknown -> unknown (fun () -> locale_names theory)
          | _ -> [] in
        (* A failed command's variables may be misspelt constants. *)
        let constants = lazy (constant_names theory) in
        let misspelt = Queries.failed_variables view |> List.concat_map (fun (range : Source.range) ->
            let written = Source.slice range in
            if String.length written < 3 || List.mem written (Lazy.force constants) then []
            else replacements range written (Lazy.force constants)) in
        named @ List.filteri (fun index _ -> index < 5) misspelt
    | _ -> [] in
  diagnostic.suggestions @ parser_fixes @ scoped
