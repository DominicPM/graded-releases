[@@@warning "+4"]

(** Located local claims before elaboration; see the interface. *)
type t = {
  conclusions : (string * Source.range) list;
  assumptions : (string * Source.range) list;
  parameters : (string * Source.range option) list;
}

exception Rejected of Diagnostic.t

let parse ?(name = "") ?(cancelled = fun () -> false) range =
  Callback_guard.protect cancelled @@ fun cancelled ->
  try
    let tokens = Lexer.scan ~cancelled range in
    let steps = ref 0 in
    let tick () =
      incr steps;
      if !steps mod 256 = 0 then (
        if cancelled () then raise Control_exception.Cancelled;
        Work_budget.step ()) in
    let count = Array.length tokens and cursor = ref 0 in
    let here () = if !cursor = count then Source.range range.source range.stop range.stop else tokens.(!cursor).range in
    let reject message = raise (Rejected (Diagnostic.error ~code:Diagnostic.Proof_statement ~phase:Diagnostic.Parsing (here ()) message)) in
    let word i = if i = count then "" else Lexer.spelling tokens.(i) in
    let spelling () = word !cursor in
    let token i = if i < count then Some tokens.(i) else None in
    let local_name () = tick (); match Keywords.local_name (token !cursor) with
      | Ok name -> incr cursor; name
      | Error message -> reject message in
    let fact_name () = tick (); match Keywords.fact_name (token !cursor) with
      | Ok name -> incr cursor; name
      | Error message -> reject message in
    let fragment stops =
      let first = !cursor in
      (* A keyword directly after [?] or a qualifying [.] is part of a name,
         but not after the calculation ellipsis [...]. *)
      let qualified () = !cursor > first && match word (!cursor - 1) with
        | "?" -> true
        | "." -> !cursor = first + 1 || word (!cursor - 2) <> "."
        | _ -> false in
      let spelled i = if i < count then Some (word i) else None in
      let stop ~arms:_ i = cursor := i; List.mem (word i) stops && not (qualified ()) in
      (match Fragment.scan ~cancelled ~spelling:spelled ~stop first with
       | Stopped e -> cursor := e
       | Unclosed {opener; closing; _} ->
           cursor := opener;
           reject (Syntax_error.unclosed ~opening:(word opener) ~expected:(Syntax_error.quoted closing) ~found:None)
       | Unexpected e -> cursor := e; reject (Syntax_error.unexpected (word e)));
      if !cursor = first then reject (Syntax_error.expected ~expected:"a proposition or parameter type" ~found:(token !cursor));
      Source.range range.source tokens.(first).range.start tokens.(!cursor - 1).range.stop in
    let propositions first_name stops =
      let rec loop supplied result =
        let label = if !cursor + 1 < count && word (!cursor + 1) = ":" then (
            let label = fact_name () in incr cursor; label) else supplied in
        let proposition = fragment ("and" :: stops) in
        let result = (label, proposition) :: result in
        if spelling () = "and" then (incr cursor; loop "" result) else List.rev result in
      loop first_name [] in
    let conclusions = propositions name ["if"; "for"] in
    let assumptions = if spelling () = "if" then (incr cursor; propositions "" ["for"]) else [] in
    let parameters = if spelling () <> "for" then [] else (
      incr cursor;
      let rec groups result =
        let names = ref [local_name ()] in
        while !cursor < count && not (List.mem (spelling ()) [":"; "and"]) do
          names := local_name () :: !names
        done;
        let annotation = if spelling () = ":" then (incr cursor; Some (fragment ["and"])) else None in
        let result = List.rev_append (List.map (fun name -> tick (); name, annotation) (List.rev !names)) result in
        if spelling () = "and" then (incr cursor; groups result) else List.rev result in
      groups []) in
    if !cursor <> count then reject "unexpected content in local statement";
    Ok {conclusions; assumptions; parameters}
  with Lexer.Error diagnostic | Rejected diagnostic -> Error diagnostic
