[@@@warning "+4"]

(** Statements displayed and read back; see the interface. *)

type report = { theorems : int; failures : string list }

let explicit_syntax = ["@c("; "@v("; "@tv("; "@ty("; "@abs("]

(* The fact a command proved, or what else it declared. *)
let fact_name (result : Theory_document.result) =
  let facts = List.filter (fun (entity : Documentation.entity) -> entity.kind = Documentation.Fact) result.declared in
  match facts @ result.declared with
  | entity :: _ -> Ident.to_string entity.name
  | [] -> "an unnamed declaration"

let check (checked : Theory_document.checked) =
  let syntax = Theory.syntax checked.theory in
  let checking = {syntax with notation = Notation.readable syntax.notation} in
  let examine (result : Theory_document.result) theorem =
    (* Read with the printer's own contract: fixed parameters, readable
       output notation, and the checked coherence of implicit dictionary
       routes. Independent dictionaries and ordinary terms remain distinct. *)
    let fixed = Kernel.context theorem in
    let options = {(Printer.options syntax) with fixed} in
    let scope = Theory.scope result.theory in
    let conclusion = Kernel.conclusion theorem in
    let shown = Printer.Round_trip.string_of_term_in options scope conclusion in
    let fact = fact_name result in
    if List.exists (fun prefix -> Text.find shown prefix <> None) explicit_syntax then
      Some (Printf.sprintf "%s: the statement cannot yet be displayed in readable mathematical notation" fact)
    else match Parser.parse_prop checking ~scope ~fixed shown with
      | back when Dictionary.equal_up_to_coherence checking back conclusion -> None
      | _ ->
          Some (Printf.sprintf "%s: the displayed statement reads back as a different proposition: %s"
                  fact (Text.truncate ~bytes:600 shown))
      | exception exn when not (Control_exception.is_control exn) ->
          Some (Printf.sprintf "%s: the displayed statement cannot be read back: %s"
                  fact (Text.truncate ~bytes:600 shown)) in
  let theorems, failures = List.fold_left (fun (theorems, failures) (result : Theory_document.result) ->
      match result.theorem with
      | None -> theorems, failures
      | Some theorem ->
          theorems + 1, Option.fold ~none:failures ~some:(fun failure -> failure :: failures) (examine result theorem))
      (0, []) checked.results in
  {theorems; failures = List.rev failures}
