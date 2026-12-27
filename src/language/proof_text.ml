(** Reserved proof commands delimit fragments only outside balanced
    parentheses and braces.
    A claim's statement ([have], [show], [hence], [thus], [obtain],
    [consider]) extends to the [using], [by] or [proof] that must follow it,
    so a proof-step word inside it, such as a datatype's [case] constant, is
    mathematics; [qed] or an unmatched [}] still ends it. Other forward steps
    end at the next step: at a proof-step word first on its line, or later on
    a line where a step reads from it, so [assume x = apply p a] is one
    proposition while [from h apply simp] is two steps. A reserved word is
    never a bound variable's local name: in a [fix], [obtain], [let] or
    case-parameter position it is rejected as reserved. Fact labels also
    accept the contextual declaration word [structure].
    Nested blocks are parsed structurally, with an explicit nesting limit. *)
type 'a located = { node : 'a; range : Source.range }

[@@@warning "+4"]

type t = node located

and node = Method of Proof_script.t | Block of step list | Incomplete of step list * Diagnostic.t
  | Using of Source.range * t

and alternative = { name : string; parameters : (string * Source.range option) list; proposition : Source.range }

and step = command located

and command =
  | Fix of (string * Source.range option) list
  | Assume of string * Source.range
  | Presume of string * Source.range
  | Have of string * Source.range * t
  | Show of Source.range * t
  | Apply of Proof_script.t
  | Default
  | Declare of Source.range
  | Bundle of { name : Ident.t; declarations : Source.range list }
  | Note of string * Source.range
  | From of Source.range
  | Then_facts
  | With of Source.range
  | Obtain of (string * Source.range option) list * string * Source.range * t
  | Consider of Source.range * t
  | Define of string * Source.range
  | Let of string * Source.range
  | Scope of step list
  | Next
  | Case of string * string list
  | Also of bool * Source.range option
  | Moreover of bool
  | Chained of command

exception Rejected of Diagnostic.t

let poller cancelled =
  let work = ref 0 in
  fun () ->
    incr work;
    if !work mod 256 = 0 then (
      if cancelled () then raise Control_exception.Cancelled;
      Work_budget.step ())

let parse ?(cancelled = fun () -> false) ?on_failure input =
  Callback_guard.protect cancelled @@ fun cancelled ->
  let completed = ref [] in
  let using_prefix = ref [] in
  let reject_incomplete diagnostic =
    let partial = {node = Incomplete (List.rev !completed, diagnostic); range = input} in
    (* The completed commands still run under the facts supplied to the outer
       proof. Dropping these wrappers changes an induction's generalised
       premises while replaying an otherwise valid prefix. *)
    let partial = List.fold_left (fun body (facts, range) ->
        {node = Using (facts, body); range}) partial !using_prefix in
    Option.iter (fun report -> report partial) on_failure;
    Error diagnostic in
  try
    let tokens = Lexer.scan ~cancelled input in
    let tick = poller cancelled in
    let count = Array.length tokens in
    let cursor = ref 0 in
    let eof = Source.range input.Source.source input.stop input.stop in
    let here () = if !cursor = count then eof else tokens.(!cursor).range in
    let reject ?(code = Diagnostic.Proof_syntax) range message = raise (Rejected (Diagnostic.error ~code ~phase:Diagnostic.Parsing range message)) in
    let word () = if !cursor = count then "" else Lexer.spelling tokens.(!cursor) in
    let token i = if i < count then Some tokens.(i) else None in
    let expect text = if word () <> text then reject (here ()) (Syntax_error.expected ~expected:(Syntax_error.quoted text) ~found:(token !cursor)) else incr cursor in
    let span first =
      if first = !cursor then reject (here ()) "expected proof content";
      Source.range input.source tokens.(first).range.start tokens.(!cursor - 1).range.stop in
    let name () = tick (); match Keywords.local_name (token !cursor) with
      | Ok name -> incr cursor; name
      | Error message -> reject (here ()) message in
    let fact_name () = tick (); match Keywords.fact_name (token !cursor) with
      | Ok name -> incr cursor; name
      | Error message -> reject (here ()) message in
    (* Whether the token at [index] is the first on its line. *)
    let line_initial index =
      index = 0 ||
      let text = Source.text input.source in
      let rec scan i = i < tokens.(index).range.start && (tick (); text.[i] = '\n' || text.[i] = '\r' || scan (i + 1)) in
      scan tokens.(index - 1).range.stop in
    (* [fragment ~steps:true stops] reads the mathematics or facts of a
       forward step, which end at the step after them: at [qed], at a brace
       of a scope, at one of [stops], or at a proof-step word that begins a
       step (see [boundary]). Otherwise every word in [stops] ends it. *)
    let rec fragment ?(steps = false) stops =
      let first = !cursor in
      (* A brace opens a scope only when a step begins inside it: when the
         first word after it, and after any braces opening further scopes,
         as in [{ { fix x … } }], is a proof-step word. Any other brace is
         mathematics, such as the empty set [{}] or a set literal whose
         first element is a set literal, [{{x} ×ˢ B}]. *)
      let mathematical_brace () = word () = "{" &&
        let rec content i = if i < count && Lexer.spelling tokens.(i) = "{" then (tick (); content (i + 1)) else i in
        let inner = content (!cursor + 1) in
        inner < count &&
        let spelling = Lexer.spelling tokens.(inner) in
        spelling = "}" || not (Keywords.is_proof_step spelling) in
      let mathematical_name () = !cursor > first &&
        match Lexer.spelling tokens.(!cursor - 1) with
        | "?" -> true
        | "." -> !cursor = first + 1 || Lexer.spelling tokens.(!cursor - 2) <> "."
        | _ -> false in
      let spelled i = if i < count then Some (Lexer.spelling tokens.(i)) else None in
      (* Isabelle's [unfolding] begins a line between a claim and its proof.
         Graded has no such step, and read as mathematics the line continues
         the claim, a [?thesis] before it an existential over its words. A
         claim is therefore cut before the line, where the proof reports it. *)
      let unfolding () = List.mem "by" stops && word () = "unfolding" && !cursor > first && line_initial !cursor in
      let stop () =
        let w = word () in
        List.mem w stops || unfolding ()
        || (steps && (List.mem w ["qed"; "{"; "}"] || (Keywords.is_proof_step w && boundary first))) in
      (match Fragment.scan ~cancelled ~spelling:spelled ~stop:(fun ~arms:_ i ->
          cursor := i; not (mathematical_brace ()) && stop () && not (mathematical_name ())) first with
       | Stopped e -> cursor := e
       | Unclosed {opener; closing; _} ->
           reject tokens.(opener).range
             (Syntax_error.unclosed ~opening:(Lexer.spelling tokens.(opener)) ~expected:(Syntax_error.quoted closing) ~found:None)
       | Unexpected e -> cursor := e; reject (here ()) (Syntax_error.unexpected (word ())));
      span first
    (* Whether the proof-step word at the cursor, inside a forward step's
       fragment that began at [first], begins the next step. It never does
       first in the fragment, since no fragment is empty, and always does
       first on its line. Elsewhere on a line it does when a step reads from
       it: [apply] needs a method script after a complete term, as in
       [from h apply simp], and the steps taking no argument need the step
       they precede, as in [moreover have]; so in [x = apply p a] and
       [next p = next q] the words are ordinary names, here for library
       constants. A term is complete, for this purpose, after a name, a
       literal, a closing bracket or a bar; any other symbol, such as [=] or
       [∧], awaits an operand. [from] and [with] need the step their facts
       are for later on their line, outside brackets, as in [with h have],
       so a notation may spell either in a term, as in [match e with …]. *)
    and boundary first =
      if !cursor = first then false
      else if line_initial !cursor then true
      else
        let following = if !cursor + 1 < count then Lexer.spelling tokens.(!cursor + 1) else "qed" in
        match word () with
        | "apply" ->
            let complete = match Lexer.symbol_text tokens.(!cursor - 1).kind with
              | Some spelling -> List.mem spelling [")"; "]"; "}"; "›"; "|"]
              | None -> true in
            complete &&
            let saved = !cursor in
            incr cursor;
            let reads = try ignore (script ()); true with Rejected _ | Lexer.Error _ -> false in
            cursor := saved;
            reads
        | "then" | "next" | "moreover" | "ultimately" -> Keywords.is_proof_step following
        | "also" | "finally" -> following = "(" || Keywords.is_proof_step following
        | "from" | "with" ->
            (* The step its facts are for follows on the same line, as in
               [… with h have]; otherwise the word is the term's, as the
               [with] of a notation's [match e with …] is. *)
            let rec step i depth =
              i < count && not (line_initial i) &&
              let spelling = Lexer.spelling tokens.(i) in
              match Keywords.bracket [] spelling with
              | Opens _ -> step (i + 1) (depth + 1)
              | Closes -> depth > 0 && step (i + 1) (depth - 1)
              | Plain -> (depth = 0 && Keywords.is_proof_step spelling) || step (i + 1) depth in
            step (!cursor + 1) 0
        | _ -> true
    and script ?(finishing = false) () =
      let range = fragment Keywords.proof_steps in
      let parse range = match Proof_script.parse ~cancelled range with
        | Ok script -> script | Error diagnostic -> raise (Rejected diagnostic) in
      (* [by (initial) finishing] makes the two phases explicit. The initial
         method is delimited so its arguments cannot absorb the finishing
         method. Both phases retain their own source locations. *)
      let local = Lexer.scan ~cancelled range in
      if finishing && Array.length local > 0 && Lexer.spelling local.(0) = "(" then (
        let depth = ref 1 and next = ref 1 in
        while !next < Array.length local && !depth > 0 do
          (match Lexer.spelling local.(!next) with
           | "(" -> incr depth | ")" -> decr depth | _ -> ());
          incr next
        done;
        if !depth = 0 && !next < Array.length local
           && not (List.mem (Lexer.spelling local.(!next)) [";"; "|"]) then
          let initial = Source.range range.source range.start local.(!next - 1).range.stop in
          let terminal = Source.range range.source local.(!next).range.start range.stop in
          {Proof_script.node = Then (parse initial, parse terminal); range}
        else parse range)
      else parse range in
    (* A claim's statement runs to the proof that must follow it, so a word
       that also begins a proof step, such as a datatype's [case] constant,
       is read inside it as mathematics. [qed] and an unmatched brace still
       end it, so a claim missing its proof is reported where it stops. *)
    let claim_stops = ["using"; "by"; "proof"; "qed"; "}"] in
    let labelled () =
      if !cursor + 1 < count && Lexer.spelling tokens.(!cursor + 1) = ":" then
        let label = fact_name () in expect ":"; label
      else "" in
    let parameters stops =
      let rec groups result =
        let variables = ref [name ()] in
        while word () <> ":" && not (List.mem (word ()) stops) && word () <> "and" && !cursor < count do
          variables := name () :: !variables
        done;
        let annotation = if word () = ":" then (incr cursor; Some (fragment ("and" :: stops))) else None in
        let result = List.rev_append (List.map (fun name -> tick (); name, annotation) (List.rev !variables)) result in
        if word () = "and" then (incr cursor; groups result) else List.rev result in
      groups [] in
    let rec proof depth =
      if depth > 128 then reject (here ()) "proof nesting exceeds 128 blocks";
      let first = !cursor in
      let node = match word () with
        | "using" ->
            incr cursor;
            let facts = fragment ["by"; "proof"] in
            if depth = 0 then using_prefix :=
                (facts, Source.range input.source tokens.(first).range.start input.stop) :: !using_prefix;
            Using (facts, proof depth)
        | "by" -> incr cursor; Method (script ~finishing:true ())
        | "proof" ->
            let keyword = here () in
            incr cursor;
            let steps = ref [] in
            if word () = "-" then incr cursor
            else if word () = "qed" || List.mem (word ()) Keywords.proof_steps then
              steps := [{node = Default; range = keyword}]
            else (
              let initial = script () in
              steps := [{node = Apply initial; range = initial.range}]);
            while !cursor < count && word () <> "qed" do
              tick ();
              let command = step depth in
              steps := command :: !steps;
              if depth = 0 then completed := !steps
            done;
            if word () <> "qed" then reject ~code:Diagnostic.Proof_missing_qed (here ()) "expected qed";
            incr cursor;
            if !cursor < count && not (List.mem (word ()) Keywords.proof_steps) then (
              let terminal = script () in
              steps := {node = Apply terminal; range = terminal.range} :: !steps);
            Block (List.rev !steps)
        | "unfolding" ->
            reject (here ()) "unfolding is not a proof command; rewrite with a method, as in by (simp only: f.def; rule …)"
        | _ -> reject (here ()) "expected by or proof" in
      {node; range = span first}
    and step depth =
      if depth > 128 then reject (here ()) "proof nesting exceeds 128 blocks";
      let first = !cursor in
      let command = match word () with
        | "fix" ->
            incr cursor;
            Fix (parameters Keywords.proof_steps)
        | "assume" | "presume" as keyword ->
            incr cursor;
            let label = labelled () in
            let statement = fragment ~steps:true [] in
            if keyword = "assume" then Assume (label, statement) else Presume (label, statement)
        | "have" ->
            incr cursor;
            let label = labelled () in
            let statement = fragment claim_stops in
            Have (label, statement, proof (depth + 1))
        | "show" ->
            incr cursor;
            let statement = fragment claim_stops in
            Show (statement, proof (depth + 1))
        | "apply" -> incr cursor; Apply (script ())
        | "declare" | "notation" | "syntax" | "include" ->
            incr cursor; ignore (fragment ~steps:true []); Declare (span first)
        | "bundle" ->
            incr cursor; let bundle_name = Ident.of_string (name ()) in expect "where";
            let declarations = ref [] in
            while !cursor < count && word () <> "end" do
              tick ();
              let start = !cursor in
              if not (List.mem (word ()) ["declare"; "notation"; "syntax"; "include"]) then
                reject (here ()) "a bundle may contain declare, notation, syntax, or include commands";
              incr cursor;
              ignore (fragment ~steps:true ["where"; "end"]);
              declarations := span start :: !declarations
            done;
            expect "end";
            if !declarations = [] then reject (span first) "a bundle must contain at least one declaration";
            Bundle {name = bundle_name; declarations = List.rev !declarations}
        | "note" ->
            incr cursor;
            (* [note a = facts] names the facts; [note facts] only makes
               them the current facts, as in Isabelle. *)
            let label = if !cursor + 1 < count && Lexer.spelling tokens.(!cursor + 1) = "="
              then (let label = fact_name () in expect "="; label) else "" in
            Note (label, fragment ~steps:true [])
        | "from" -> incr cursor; From (fragment ~steps:true [])
        | "then" -> incr cursor; Then_facts
        | "hence" | "thus" as shorthand ->
            incr cursor;
            let label = if shorthand = "hence" then labelled () else "" in
            let statement = fragment claim_stops in
            let body = proof (depth + 1) in
            Chained (if shorthand = "hence" then Have (label, statement, body) else Show (statement, body))
        | "with" -> incr cursor; With (fragment ~steps:true [])
        | "also" | "finally" as keyword ->
            incr cursor;
            let rule = if word () = "(" then (
                incr cursor; let range = fragment [")"] in expect ")"; Some range) else None in
            Also (keyword = "finally", rule)
        | "moreover" -> incr cursor; Moreover false
        | "ultimately" -> incr cursor; Moreover true
        | "next" -> incr cursor; Next
        | "case" ->
            incr cursor;
            if word () = "(" then (
              incr cursor; let label = fact_name () in
              let variables = ref [] in
              while !cursor < count && word () <> ")" do variables := name () :: !variables done;
              expect ")"; Case (label, List.rev !variables))
            else Case (fact_name (), [])
        | "let" ->
            incr cursor; expect "?"; let variable = name () in expect "=";
            Let (variable, fragment ~steps:true [])
        | "define" ->
            incr cursor; let variable = name () in expect "where";
            expect variable; expect "=";
            Define (variable, fragment ~steps:true [])
        | "obtain" ->
            incr cursor; let variables = parameters ["where"] in
            expect "where"; let label = labelled () in
            let statement = fragment claim_stops in
            Obtain (variables, label, statement, proof (depth + 1))
        | "consider" ->
            (* Which bars separate the alternatives depends on the notation
               in scope, so they are told apart where it is known; see
               [alternatives]. *)
            incr cursor;
            let alternatives = fragment claim_stops in
            Consider (alternatives, proof (depth + 1))
        | "{" ->
            incr cursor; let commands = ref [] in
            while !cursor < count && word () <> "}" do tick (); commands := step (depth + 1) :: !commands done;
            expect "}"; Scope (List.rev !commands)
        | _ -> reject (here ()) "expected a proof command or qed" in
      (* Chained facts are consumed only by a claim; before anything else
         they would silently be dropped. *)
      ((match command with
       | From _ | With _ | Then_facts
         when not (List.mem (word ()) ["have"; "show"; "hence"; "thus"; "obtain"; "consider"; "presume"; "apply"]) ->
           reject (here ()) (Lexer.spelling tokens.(first)
             ^ " must be followed by a claim: have, show, hence, thus, obtain, consider, presume or apply")
       | _ -> ())
       (* Only these commands chain facts; any other, new or old, does not. *)
       [@warning "-4"]);
      {node = command; range = span first} in
    let result = proof 0 in
    if !cursor <> count then reject (here ()) "unexpected content after the proof";
    Ok result
  with Lexer.Error diagnostic | Rejected diagnostic -> reject_incomplete diagnostic

(* Every range a proof locates, outermost and earliest first: each proof,
   step, fragment and script, and each script's arguments. *)
let rec proof_ranges ranges (proof : t) =
  let ranges = proof.range :: ranges in
  match proof.node with
  | Method script -> script_ranges ranges script
  | Block steps | Incomplete (steps, _) -> List.fold_left step_ranges ranges steps
  | Using (facts, body) -> proof_ranges (facts :: ranges) body

and step_ranges ranges (step : step) = command_ranges (step.range :: ranges) step.node

and command_ranges ranges = function
  | Fix parameters -> parameter_ranges ranges parameters
  | Assume (_, range) | Presume (_, range) | Declare range | Note (_, range) | From range | With range
  | Define (_, range) | Let (_, range) -> range :: ranges
  | Have (_, range, proof) | Show (range, proof) | Consider (range, proof) -> proof_ranges (range :: ranges) proof
  | Obtain (parameters, _, range, proof) -> proof_ranges (range :: parameter_ranges ranges parameters) proof
  | Apply script -> script_ranges ranges script
  | Bundle {declarations; _} -> List.rev_append declarations ranges
  | Scope steps -> List.fold_left step_ranges ranges steps
  | Also (_, rule) -> Option.fold ~none:ranges ~some:(fun rule -> rule :: ranges) rule
  | Chained command -> command_ranges ranges command
  | Default | Then_facts | Next | Case _ | Moreover _ -> ranges

and parameter_ranges ranges parameters =
  List.fold_left (fun ranges (_, annotation) -> Option.fold ~none:ranges ~some:(fun range -> range :: ranges) annotation)
    ranges parameters

and script_ranges ranges (script : Proof_script.t) =
  let ranges = script.range :: ranges in
  match script.node with
  | Call (_, arguments) -> List.fold_left argument_ranges ranges arguments
  | Then (left, right) | Or_else (left, right) -> script_ranges (script_ranges ranges left) right
  | Try body | Repeat body -> script_ranges ranges body

and argument_ranges ranges = function
  | Proof_script.Name (_, range) | Term range | Bare_term range -> range :: ranges
  | Fact fact -> fact.range :: ranges
  | Modifier modifier -> modifier.range :: ranges

let innermost proof (inner : Source.range) =
  List.fold_left (fun (found : Source.range) (range : Source.range) ->
      if range.start <= inner.start && inner.start <= range.stop && range.stop - range.start < found.stop - found.start
      then range else found) proof.range (proof_ranges [] proof)

let rec failure (proof : t) = match proof.node with
  | Incomplete (_, diagnostic) -> Some diagnostic
  | Using (_, body) -> failure body
  | Method _ | Block _ -> None

let same_steps ?cancelled (proof : t) ~blanked =
  let input = proof.range in
  let base = input.start in
  let within = List.filter (fun (range : Source.range) ->
      Source.identity range.source = Source.identity input.source && range.start < input.stop && input.start < range.stop) blanked in
  within = [] ||
  let text = Bytes.of_string (Source.slice input) in
  List.iter (fun (range : Source.range) ->
      for offset = max range.start input.start to min range.stop input.stop - 1 do
        Bytes.set text (offset - base) ' '
      done) within;
  let text = Bytes.to_string text in
  let rewritten = Source.whole (Source.make ~uri:(Source.uri input.source) ~version:(Source.version input.source) text) in
  match parse ?cancelled rewritten with
  | Error _ -> false
  | Ok read ->
      let blank start stop =
        let rec scan offset = offset >= stop || (String.contains " \t\r\n" text.[offset] && scan (offset + 1)) in
        scan start in
      (* A range read again is where it was when it differs only by blanks
         at its edges, as a fragment that ended at a blanked parenthesis
         now ends at the token before it. *)
      let alike (original : Source.range) (range : Source.range) =
        let start = original.start - base and stop = original.stop - base in
        start <= range.start && range.stop <= stop && blank start range.start && blank range.stop stop in
      let originals = proof_ranges [] proof and ranges = proof_ranges [] read in
      List.compare_lengths originals ranges = 0 && List.for_all2 alike originals ranges

(* [(a)] is a label only when it is a single simple name in parentheses
   followed by what a label precedes: parameters or a proposition.
   Otherwise, as in [(p) | (¬p)] or [(p ∧ q)], the parentheses belong to the
   proposition itself. *)
let alternatives ?symbols ?complete ?elaborates ?(cancelled = fun () -> false) input =
  Callback_guard.protect cancelled @@ fun cancelled ->
  Callback_guard.protect_option complete @@ fun complete ->
  Callback_guard.protect_option elaborates @@ fun elaborates ->
  try
    let tokens = Lexer.scan ?symbols ~cancelled input in
    let tick = poller cancelled in
    let count = Array.length tokens in
    let spelling i = if i < count then Some (Lexer.spelling tokens.(i)) else None in
    let is word i = spelling i = Some word in
    let reject range message = raise (Rejected (Diagnostic.error ~code:Diagnostic.Proof_syntax ~phase:Diagnostic.Parsing range message)) in
    let eof = Source.range input.Source.source input.stop input.stop in
    let here i = if i < count then tokens.(i).range else eof in
    let span first last =
      if first >= last then reject (here first) "expected proof content";
      Source.range input.source tokens.(first).range.start tokens.(last - 1).range.stop in
    let simple i = i < count && match Lexer.name_text tokens.(i).kind with
      | Some name -> not (String.contains name '.')
      | None -> false in
    let shaped i = is "(" i && is ")" (i + 2) && simple (i + 1) && i + 3 < count && not (is "where" (i + 3)) in
    let parameters_end i =
      let e = Alternatives.stop ~cancelled ~spelling ~stops:["where"; "|"] i in
      if is "where" e then Some e else None in
    let proposition i = match parameters_end i with Some e -> e + 1 | None -> i in
    let ends = Alternatives.ends ~cancelled ~spelling ~stops:[] in
    let complete = Option.map (fun complete -> Alternatives.memo (fun i e -> e > i && complete (span i e))) complete in
    (* Whether the alternatives from an index read: set once [piece] is. *)
    let rest = ref (fun _ -> false) in
    let reads i = match complete with
      | None -> false
      | Some complete -> Alternatives.term ~ends ~complete i (fun e -> e = count || (is "|" e && !rest (e + 1))) in
    (* A label precedes parameters or a proposition. A bar after [(p)]
       separates, as in [(p) | (¬p)], unless a proposition beginning with
       that bar reads, as in [(a) |x| = 0]. *)
    let is_label i = shaped i && (not (is "|" (i + 3)) || reads (proposition (i + 3))) in
    let start i = if is_label i then i + 3 else i in
    (* Where each alternative's proposition ends. Without a completeness
       test, every bar outside brackets separates. *)
    let cut = match complete with
      | None -> (fun i -> List.hd (ends i))
      | Some complete ->
          let piece i k = Alternatives.term ~ends ~complete (proposition (start i)) k in
          rest := Alternatives.alternatives ~bar:(is "|") ~stop:count piece;
          let accept = match elaborates with
            | None -> complete
            | Some elaborates -> fun i e -> complete i e && elaborates (span i e) in
          fun i -> match Alternatives.extent ~ends ~complete:accept ~bar:(is "|") ~rest:!rest i with
            | Some e -> e
            | None -> List.hd (ends i) in
    let name i = tick (); match Keywords.local_name (if i < count then Some tokens.(i) else None) with
      | Ok name -> name
      | Error message -> reject (here i) message in
    let fact_name i = tick (); match Keywords.fact_name (if i < count then Some tokens.(i) else None) with
      | Ok name -> name
      | Error message -> reject (here i) message in
    (* [x y : ty and z where]: groups of names, each with an optional type. *)
    let parameters first last =
      let cursor = ref first in
      let rec groups result =
        if !cursor >= last then reject (here !cursor) (Syntax_error.expected ~expected:"a simple local name" ~found:None);
        let variables = ref [name !cursor] in
        incr cursor;
        while !cursor < last && not (is ":" !cursor) && not (is "and" !cursor) do
          variables := name !cursor :: !variables; incr cursor
        done;
        let annotation = if is ":" !cursor then (
            let first = !cursor + 1 in
            cursor := min last (Alternatives.stop ~cancelled ~spelling ~stops:["and"; "where"; "|"] first);
            Some (span first !cursor)) else None in
        let result = List.rev_append (List.map (fun name -> tick (); name, annotation) (List.rev !variables)) result in
        if !cursor < last && is "and" !cursor then (incr cursor; groups result) else List.rev result in
      groups [] in
    let rec read index i result =
      tick ();
      let label, i = if is_label i then fact_name (i + 1), i + 3 else "case" ^ string_of_int index, i in
      let variables, i = match parameters_end i with
        | Some e -> parameters i e, e + 1
        | None -> [], i in
      let e = cut i in
      let result = {name = label; parameters = variables; proposition = span i e} :: result in
      if is "|" e then read (index + 1) (e + 1) result
      else if e < count then reject (here e) (Syntax_error.unexpected (Lexer.spelling tokens.(e)))
      else List.rev result in
    Ok (read 1 0 [])
  with Lexer.Error diagnostic | Rejected diagnostic -> Error diagnostic
