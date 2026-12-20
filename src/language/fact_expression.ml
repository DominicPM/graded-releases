(** Located theorem references and their transformations, as parsed; see the
    interface. *)
type t = {
  name : Ident.t;
  literal : Source.range option;
  index : int option;
  site : Source.range;
  transformations : transformation list;
  locations : Source.range list;
  range : Source.range;
}
and transformation =
  | With of t list
  | Of of Source.range list
  | Where of (string * Source.range) list
  | Case_names of string list
  | Symmetric
  | Simplified of t list

[@@@warning "+4"]

exception Rejected of Diagnostic.t

let selection_message = "fact selection requires a positive decimal index written with digits only"

let decimal_index text =
  if text = "" || not (String.for_all (fun c -> c >= '0' && c <= '9') text) then None
  else match int_of_string_opt text with Some n when n > 0 -> Some n | _ -> None

let documentation = [
  "case_names", "case_names names: name every continuation or induction branch, preserving induction premise roles.";
  "OF", "OF facts: discharge leading premises with checked facts, in order; consecutive facts meet the conjuncts of a conjunctive premise.";
  "of", "of terms: instantiate leading universal parameters.";
  "where", "where parameter = term: instantiate a universal parameter by name.";
  "symmetric", "symmetric: reverse a relation using a checked symmetry rule.";
  "simplified", "simplified facts: simplify a theorem using checked rewrites.";
]

let transformations = List.map fst documentation

let parse ?(cancelled = fun () -> false) range =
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
    let word () = if !cursor = count then "" else Lexer.spelling tokens.(!cursor) in
    let reject message = raise (Rejected (Diagnostic.error ~code:Diagnostic.Proof_fact_syntax ~phase:Diagnostic.Parsing (here ()) message)) in
    let token () = if !cursor = count then None else Some tokens.(!cursor) in
    let expect spelling = if word () <> spelling then reject (Syntax_error.expected ~expected:(Syntax_error.quoted spelling) ~found:(token ())) else incr cursor in
    let spelled i = if i < count then Some (Lexer.spelling tokens.(i)) else None in
    let span first = Source.range range.source tokens.(first).range.start tokens.(!cursor - 1).range.stop in
    let identifier () = match if !cursor = count then None else Lexer.name_text tokens.(!cursor).kind with
      | Some name -> incr cursor; name
      | None -> reject (Syntax_error.expected ~expected:"a fact name" ~found:(token ())) in
    (* An [of] term is a run of atoms with no whitespace between them, so
       that notation spelt without spaces, such as [⌜φ⌝] or [-1], is one
       term, as it reads; a term with whitespace in it is parenthesised. *)
    let rec term () =
      let first = !cursor in
      atom ();
      while !cursor < count && tokens.(!cursor - 1).range.stop = tokens.(!cursor).range.start
            && not (List.mem (word ()) [","; "]"]) do
        tick (); atom ()
      done;
      span first
    and atom () =
      if word () = "(" then (
        (* The parenthesised term pairs its brackets as any term does. *)
        let opening = !cursor in
        match Fragment.scan ~cancelled ~constructs:false ~spelling:spelled ~stop:(fun ~arms:_ i -> i > opening) opening with
        | Stopped e -> cursor := e
        | Unclosed {opener; closing; _} ->
            cursor := opener;
            reject (Syntax_error.unclosed ~opening:(word ()) ~expected:(Syntax_error.quoted closing) ~found:None)
        | Unexpected e -> cursor := e; reject (Syntax_error.unexpected (word ())))
      else if List.mem (word ()) [""; ","; "]"; "and"] then reject "expected an instantiation term"
      else if word () = "?" then (
        (* A term abbreviation, [?x], is one term. *)
        incr cursor; ignore (identifier ()))
      else (
        incr cursor;
        while word () = "." do tick (); incr cursor; ignore (identifier ()) done) in
    (* A [where] binding's value is the only term in its binding, so it may
       run unparenthesised up to the [and], [,] or [\]] that ends it. Square
       brackets within it pair, as a list's do; a value with notation's
       unpaired ones, such as [\]a, b\[], is parenthesised. *)
    let binding_term () =
      let first = !cursor in
      let stop ~arms:_ i = List.mem (Lexer.spelling tokens.(i)) [","; "]"; "and"] in
      if word () = "" || stop ~arms:false !cursor then reject (Syntax_error.expected ~expected:"an instantiation term" ~found:(token ()));
      (match Fragment.scan ~cancelled ~squares:true ~constructs:false ~spelling:spelled ~stop !cursor with
       | Stopped e -> cursor := e
       | Unclosed {opener; closing; _} ->
           cursor := opener;
           reject (Syntax_error.unclosed ~opening:(word ()) ~expected:(Syntax_error.quoted closing) ~found:None)
       | Unexpected e -> cursor := e; reject (Syntax_error.unexpected (word ())));
      span first in
    let rec expressions depth stops =
      let rec loop acc =
        tick ();
        if List.mem (word ()) ("" :: stops) then List.rev acc
        else let value = expression depth in loop (value :: acc) in
      loop []
    and expression depth =
      if depth > 128 then reject "fact expressions exceed 128 nested transformations";
      let first = !cursor in
      (* As in Isar, ‹p› cites the fact in scope that states p. *)
      let literal = if word () <> "‹" then None else (
          incr cursor;
          let opening = !cursor and depth = ref 1 in
          while !cursor < count && (word () <> "›" || !depth > 1) do
            tick ();
            if word () = "‹" then incr depth else if word () = "›" then decr depth;
            incr cursor
          done;
          if !cursor = count then reject "unclosed fact proposition";
          if !cursor = opening then reject "expected a proposition";
          let statement = Source.range range.source tokens.(opening).range.start tokens.(!cursor - 1).range.stop in
          incr cursor; Some statement) in
      let name = ref [if literal = None then identifier () else "this"] in
      while literal = None && word () = "." do
        tick ();
        incr cursor;
        name := identifier () :: !name
      done;
      let site = span first in
      let index = if literal <> None || word () <> "(" then None else (
          incr cursor;
          let index = match if !cursor = count then None else Lexer.numeral_text tokens.(!cursor).kind with
            | Some text when Source.slice tokens.(!cursor).range = text ->
                (match decimal_index text with
                 | Some n -> incr cursor; if word () = ")" then n else reject selection_message
                 | None -> reject selection_message)
            | Some _ | None -> reject selection_message in
          expect ")"; Some index) in
      let applied = ref [] and locations = ref [] in
      while word () = "[" do
        tick ();
        incr cursor;
        let rec more () =
          tick ();
          let start = !cursor in
          let operation = identifier () in
          if not (List.mem operation transformations) then reject ("unknown fact transformation " ^ operation);
          let transformation = match operation with
            | "OF" -> let values = expressions (depth + 1) [","; "]"] in
                if values = [] then reject "OF requires a premise"; With values
            | "case_names" ->
                let rec names acc =
                  tick ();
                  if List.mem (word ()) [""; ","; "]"] then List.rev acc
                  else let name = identifier () in names (name :: acc) in
                let names = names [] in
                if names = [] then reject "case_names requires at least one name";
                Case_names names
            | "symmetric" -> Symmetric
            | "simplified" -> Simplified (expressions (depth + 1) [","; "]"])
            | "of" ->
                let rec terms acc = tick (); if List.mem (word ()) [""; ","; "]"] then List.rev acc
                  else let value = term () in terms (value :: acc) in
                let values = terms [] in
                if values = [] then reject "of requires an instantiation term"; Of values
            | "where" ->
                (* A type variable of the fact is bound by name as a term
                   parameter is, to a type. *)
                let rec bindings acc =
                  tick ();
                  let name = match Option.bind (token ()) (fun (token : Lexer.token) -> Lexer.type_variable_text token.kind) with
                    | Some name -> incr cursor; name
                    | None -> identifier () in
                  expect "=";
                  let value = binding_term () in
                  let acc = (name, value) :: acc in
                  if word () = "and" then (incr cursor; bindings acc) else List.rev acc in
                Where (bindings [])
            | _ -> reject ("unknown fact transformation " ^ operation) in
          applied := transformation :: !applied;
          locations := span start :: !locations;
          if word () = "," then (incr cursor; more ()) else expect "]" in
        more ()
      done;
      {name = Ident.of_string (String.concat "." (List.rev !name)); literal; index; site; transformations = List.rev !applied;
       locations = List.rev !locations; range = span first} in
    let result = expressions 0 [] in
    if result = [] then reject "expected at least one fact";
    Ok result
  with Lexer.Error diagnostic | Rejected diagnostic -> Error diagnostic
