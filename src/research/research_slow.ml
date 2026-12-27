[@@@warning "+4"]

(** Slow-checking summaries; see the interface. *)
open Graded
module J = Graded_wire.Json

let seconds elapsed = J.Number (Printf.sprintf "%.3f" elapsed)
let share fraction = J.Number (Printf.sprintf "%.3f" fraction)

let severity_name = function
  | Slow_proof.Slow -> "slow"
  | Very_slow -> "verySlow"

let call_fields = function
  | Slow_proof.Closing_call {call; _} | Spread {slowest = call; _} ->
      let line = (Source.position call.range.source call.range.start).line + 1 in
      ["method", J.String call.name; "methodLine", J.integer line; "methodSeconds", seconds call.seconds;
       "steps", J.integer call.steps; "stepBudget", J.integer call.budget]
  | Outside_methods {methods} -> ["method", J.Null; "methodSeconds", seconds methods]

let entries ~theory ~uri (limits : Slow_proof.limits) (report : Slow_proof.report) =
  let common = ["theory", J.String (Theory_name.to_string theory); "uri", J.String uri] in
  let declarations = List.map (fun (declaration : Slow_proof.declaration) ->
      J.Object (common @ ["kind", J.String "declaration"; "line", J.integer declaration.line;
                          "declaration", J.String declaration.heading; "seconds", seconds declaration.seconds;
                          "share", share declaration.share; "severity", J.String (severity_name declaration.severity);
                          "advice", J.String (Slow_proof.advice_code declaration.advice);
                          "methods", J.Array (List.map (fun name -> J.String name) declaration.methods)]
                @ call_fields declaration.advice)) report.declarations in
  let theory_entry = match report.theory with
    | None -> []
    | Some (slow : Slow_proof.theory) ->
        [J.Object (common @ ["kind", J.String "theory"; "line", J.integer 1; "declaration", J.Null;
                             "seconds", seconds report.total; "share", share 1.;
                             "severity", J.String (if report.total >= limits.theory then "verySlow" else "slow");
                             "advice", J.String "split_theory"; "slowDeclarations", J.integer slow.slow;
                             "sections", J.Array (List.map (fun (section : Slow_proof.section) ->
                                 J.Object ["title", J.String section.title; "firstLine", J.integer section.first_line;
                                           "lastLine", J.integer section.last_line; "seconds", seconds section.seconds])
                                 slow.sections)])] in
  declarations @ theory_entry

let of_receipts receipts =
  List.concat_map (fun receipt -> match[@warning "-4"] J.member_opt "slow" receipt with
      | Some (J.Array entries) -> entries
      | _ -> []) receipts
