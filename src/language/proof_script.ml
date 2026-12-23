(** The tactic grammar uses the same extensible parsing engine as mathematics. *)
type polarity = Add | Delete | Only | Flip

[@@@warning "+4"]

type argument =
  | Name of Ident.t * Source.range
  | Fact of Fact_expression.t
  | Term of Source.range
  | Bare_term of Source.range
  | Modifier of modifier

and modifier = {
  selector : Attribute.t option;
  polarity : polarity;
  safe : bool;
  facts : Fact_expression.t * Fact_expression.t list;
  range : Source.range;
}

type t = { node : node; range : Source.range }

and node =
  | Call of Ident.t * argument list
  | Then of t * t
  | Or_else of t * t
  | Try of t
  | Repeat of t

(* The buckets a rule section names, spelled as [Attribute] spells them, and
   what a section does to its bucket. *)
let selectors = ["simp"; "cong"; "split"; "intro"; "elim"; "dest"; "spec"; "wp"; "sep"]

let polarities = ["add", Add; "del", Delete; "only", Only; "flip", Flip]

let section_words = selectors @ List.map fst polarities

let unnameable = List.sort_uniq String.compare (Attribute.builtin @ section_words @ Fact_expression.transformations)

let grammar =
  let open Earley in
  let n name = Nonterminal name in
  let s literal = Terminal (Literal literal) in
  let rule name category symbols = {name; label = (); category; symbols} in
  grammar ([
    rule "then" "script" [n "script"; s ";"; n "choice"];
    rule "script" "script" [n "choice"];
    rule "or_else" "choice" [n "choice"; s "|"; n "prefix"];
    rule "choice" "choice" [n "prefix"];
    rule "try" "prefix" [s "try"; n "prefix"];
    rule "repeat" "prefix" [s "repeat"; n "prefix"];
    rule "group" "prefix" [s "("; n "script"; s ")"];
    rule "call" "prefix" [Terminal (Name_except (words ["try"; "repeat"])); n "arguments"];
    (* A call takes positional arguments or modifier sections, never both.
       Were they allowed to mix, [auto simp add: f] would parse both as the
       [simp] bucket taking [f] and as the fact [simp] beside a bare [add:],
       and the forest would be reported as ambiguous rather than read. *)
    rule "no_arguments" "arguments" [];
    rule "positional_arguments" "arguments" [n "argument"; n "positionals"];
    rule "modifier_arguments" "arguments" [n "modifier"; n "modifiers"];
    (* Parenthesised options may still precede the sections, because none can
       be mistaken for a fact name: it is how a call says [(no_asm)] or
       [(limit 12) (opaque f)] without giving up its sections. *)
    rule "controlled_arguments" "arguments" [n "controls"; n "modifier"; n "modifiers"];
    rule "one_control" "controls" [n "control"];
    rule "more_controls" "controls" [n "control"; n "controls"];
    rule "no_positionals" "positionals" [];
    rule "more_positionals" "positionals" [n "argument"; n "positionals"];
    rule "no_modifiers" "modifiers" [];
    rule "more_modifiers" "modifiers" [n "modifier"; n "modifiers"];
    rule "name_argument" "argument" [n "name"];
    rule "arbitrary_argument" "argument" [s "arbitrary"; s ":"];
    rule "rule_argument" "argument" [s "rule"; s ":"];
    rule "transformed_argument" "argument" [n "transformed_fact"];
    (* As in Isar, ‹p› cites the fact that states p. *)
    rule "literal_argument" "argument" [n "literal"];
    rule "literal" "literal" [s "‹"; n "literal_tokens"; s "›"];
    rule "literal_token" "literal_tokens" [Terminal (Any_except (words ["‹"; "›"]))];
    rule "literal_tokens" "literal_tokens" [n "literal_tokens"; Terminal (Any_except (words ["‹"; "›"]))];
    rule "transformed_fact" "transformed_fact" [n "name"; n "transformations"];
    rule "selected_transformed_fact" "transformed_fact" [n "name"; n "selection"; n "transformations"];
    (* Untransformed positional selections are recognised after parsing, since
       [fact (term)] can also be two method arguments. A following bracketed
       transformation removes that ambiguity. Share these suffixes with rule
       sections, then let Fact_expression validate their contents. *)
    rule "selection" "selection" [s "("; n "selection_tokens"; s ")"];
    rule "selection_token" "selection_tokens" [Terminal (Any_except (words ["("; ")"; "["; "]"]))];
    rule "selection_tokens" "selection_tokens" [n "selection_tokens"; Terminal (Any_except (words ["("; ")"; "["; "]"]))];
    rule "transformation" "transformations" [s "["; n "bracketed_tokens"; s "]"];
    rule "transformations" "transformations" [n "transformations"; s "["; n "bracketed_tokens"; s "]"];
    rule "term_argument" "control" [s "("; n "term_tokens"; s ")"];
    rule "control_argument" "argument" [n "control"];
    (* Within parentheses and braces, square brackets are the term's own and
       need not pair, as in the interval ]a, b[; within a transformation's
       square brackets, outside those, they pair, as a nested
       transformation's or a list's do (see Keywords.bracket). *)
    rule "no_term_tokens" "term_tokens" [];
    rule "term_tokens" "term_tokens" [n "term_token"; n "term_tokens"];
    rule "term_token" "term_token" [Terminal (Any_except (words ["("; ")"; "{"; "}"]))];
    rule "term_parentheses" "term_token" [s "("; n "term_tokens"; s ")"];
    rule "term_braces" "term_token" [s "{"; n "term_tokens"; s "}"];
    rule "no_bracketed_tokens" "bracketed_tokens" [];
    rule "bracketed_tokens" "bracketed_tokens" [n "bracketed_token"; n "bracketed_tokens"];
    rule "bracketed_token" "bracketed_token" [Terminal (Any_except (words ["("; ")"; "["; "]"; "{"; "}"]))];
    rule "bracketed_parentheses" "bracketed_token" [s "("; n "term_tokens"; s ")"];
    rule "bracketed_brackets" "bracketed_token" [s "["; n "bracketed_tokens"; s "]"];
    rule "bracketed_braces" "bracketed_token" [s "{"; n "term_tokens"; s "}"];
    rule "name" "name" [Terminal (Class Name)];
    rule "member" "name" [n "name"; s "."; Terminal (Class Name)];
    (* The bucket names are the theorem attributes, spelled as [Attribute]
       spells them, so a section and a declaration say the same word. They are
       matched by spelling rather than reserved, so [simp] and [intro] remain
       ordinary fact names wherever they open no section (see {!sections}). *)
  ] @ List.map (fun word -> rule ("selector_" ^ word) "selector" [s word]) selectors
    @ List.map (fun (word, _) -> rule ("polarity_" ^ word) "polarity" [s word]) polarities @ [
    rule "bare_modifier" "modifier" [n "polarity"; s ":"; n "modifier_names"];
    rule "selected_modifier" "modifier" [n "selector"; s ":"; n "modifier_names"];
    rule "qualified_modifier" "modifier" [n "selector"; n "polarity"; s ":"; n "modifier_names"];
    rule "safe_modifier" "modifier" [n "selector"; s "!"; s ":"; n "modifier_names"];
    rule "simple_modifier_fact" "modifier_fact" [n "name"];
    rule "literal_modifier_fact" "modifier_fact" [n "literal"];
    rule "transformed_modifier_fact" "modifier_fact" [n "transformed_fact"];
    rule "selected_modifier_fact" "modifier_fact" [n "name"; n "selection"];
    rule "one_modifier_name" "modifier_names" [n "modifier_fact"];
    rule "more_modifier_names" "modifier_names" [n "modifier_fact"; n "modifier_names"];
  ])

(* A term argument's range spans its parentheses, and the parentheses are
   always single-character tokens. *)
let contents (range : Source.range) = Source.range range.source (range.start + 1) (range.stop - 1)

let option_words argument =
  Source.slice (contents argument)
  |> String.map (function '\t' | '\n' | '\r' -> ' ' | c -> c)
  |> String.split_on_char ' ' |> List.filter (fun word -> word <> "")

type budget = {conflicts : int option; work : int option}

let budget ~method_name ~admits_conflicts ~range arguments =
  let ( let* ) = Result.bind in
  let reject range message = Error (range, message) in
  let usage =
    if admits_conflicts then
      Printf.sprintf "expected %s, %s (conflicts n), %s (work n), or both options"
        method_name method_name method_name
    else Printf.sprintf "expected %s or %s (work n)" method_name method_name in
  let count argument word =
    match int_of_string_opt word with
    | Some value when value >= 0 -> Ok value
    | _ -> reject argument (word ^ " is not a bound") in
  let once argument name = function
    | Some _ -> reject argument (Printf.sprintf "%s has more than one %s option" method_name name)
    | None -> Ok () in
  let read budget = function
    | Term argument ->
        (match option_words argument with
         | ["conflicts"; word] when admits_conflicts ->
             let* () = once argument "conflicts" budget.conflicts in
             let* conflicts = count argument word in
             Ok {budget with conflicts = Some conflicts}
         | ["work"; word] ->
             let* () = once argument "work" budget.work in
             let* work = count argument word in
             if work = 0 then reject argument "work must be positive"
             else Ok {budget with work = Some work}
         | _ -> reject argument usage)
    | Name _ | Fact _ | Bare_term _ | Modifier _ -> reject range usage in
  List.fold_left (fun state argument -> Result.bind state (fun budget -> read budget argument))
    (Ok {conflicts = None; work = None}) arguments

let malformed () = Internal_error.violated "the proof grammar produced an invalid syntax tree"

let identifier = function
  | Earley.Leaf token -> (match Lexer.name_text token.kind with Some name -> Ident.of_string name | None -> malformed ())
  | Earley.Branch _ -> malformed ()

let rec name = function
  | Earley.Branch {production = {name = "name"; _}; range; children = [token]} -> identifier token, range
  | Earley.Branch {production = {name = "member"; _}; range; children = [parent; _; token]} ->
      let parent, _ = name parent in
      Ident.make (Ident.components parent @ Ident.components (identifier token)), range
  | Earley.Leaf _ | Earley.Branch _ -> malformed ()

(* A bucket or polarity word is a single token under its own production, so
   both are read by spelling rather than by which of the nine names the
   grammar gave the branch. *)
let keyword = function
  | Earley.Branch {children = [Earley.Leaf token]; _} -> Lexer.spelling token
  | Earley.Leaf _ | Earley.Branch _ -> malformed ()

let selector tree = Attribute.of_string (keyword tree)

let polarity tree =
  match List.assoc_opt (keyword tree) polarities with
  | Some polarity -> polarity
  | None -> malformed ()

let references ~cancelled tree =
  let range = match tree with Earley.Branch {range; _} -> range | Earley.Leaf token -> token.range in
  match Fact_expression.parse ~cancelled range with
  | Ok (first :: rest) -> first, rest
  | Ok [] -> malformed ()
  | Error diagnostic -> raise (Diagnostic.Rejected diagnostic)

let rec arguments ~cancelled = function
  | Earley.Branch {production = {name = ("no_arguments" | "no_positionals" | "no_modifiers"); _}; children = []; _} -> []
  | Earley.Branch {production = {name = ("positional_arguments" | "more_positionals"); _}; children = [first; rest]; _} ->
      arguments ~cancelled first @ arguments ~cancelled rest
  | Earley.Branch {production = {name = ("modifier_arguments" | "more_modifiers"); _}; children = [first; rest]; _} ->
      Modifier (modifier ~cancelled first) :: arguments ~cancelled rest
  | Earley.Branch {production = {name = "controlled_arguments"; _}; children = [controls; first; rest]; _} ->
      arguments ~cancelled controls @ (Modifier (modifier ~cancelled first) :: arguments ~cancelled rest)
  | Earley.Branch {production = {name = "one_control"; _}; children = [control]; _} -> arguments ~cancelled control
  | Earley.Branch {production = {name = "more_controls"; _}; children = [control; rest]; _} ->
      arguments ~cancelled control @ arguments ~cancelled rest
  | Earley.Branch {production = {name = "control_argument"; _}; children = [tree]; _} -> arguments ~cancelled tree
  | Earley.Branch {production = {name = "name_argument"; _}; children = [tree]; _} ->
      let id, range = name tree in [Name (id, range)]
  | Earley.Branch {production = {name = ("arbitrary_argument" | "rule_argument"); _}; range; children = [Leaf word; _]} ->
      [Name (Ident.of_string (Lexer.spelling word), range)]
  | Earley.Branch {production = {name = ("transformed_argument" | "literal_argument"); _}; children = [tree]; _} ->
      let first, rest = references ~cancelled tree in
      if rest <> [] then malformed (); [Fact first]
  | Earley.Branch {production = {name = "term_argument"; _}; children = [Leaf opening; _; Leaf closing]; _} ->
      let range = Source.range opening.range.source opening.range.start closing.range.stop in
      (* The parentheses {!propositions} supplies around the term of
         [cases] are empty: the range is then the term alone. *)
      if opening.range.start = opening.range.stop then [Bare_term range] else [Term range]
  | Earley.Leaf _ | Earley.Branch _ -> malformed ()

and modifier ~cancelled = function
  | Earley.Branch {production = {name = "bare_modifier"; _}; range; children = [pol; _; facts]} ->
      {selector = None; polarity = polarity pol; safe = false; facts = references ~cancelled facts; range}
  | Earley.Branch {production = {name = "selected_modifier"; _}; range; children = [sel; _; facts]} ->
      {selector = Some (selector sel); polarity = Add; safe = false; facts = references ~cancelled facts; range}
  | Earley.Branch {production = {name = "qualified_modifier"; _}; range; children = [sel; pol; _; facts]} ->
      {selector = Some (selector sel); polarity = polarity pol; safe = false; facts = references ~cancelled facts; range}
  | Earley.Branch {production = {name = "safe_modifier"; _}; range; children = [sel; _; _; facts]} ->
      {selector = Some (selector sel); polarity = Add; safe = true; facts = references ~cancelled facts; range}
  | Earley.Leaf _ | Earley.Branch _ -> malformed ()

let rec script ~cancelled = function
  | Earley.Branch {production = {name = ("script" | "choice"); _}; children = [tree]; _} -> script ~cancelled tree
  | Earley.Branch {production = {name = "group"; _}; range; children = [_; tree; _]} -> { (script ~cancelled tree) with range }
  | Earley.Branch {production = {name = "then"; _}; range; children = [left; _; right]} ->
      {node = Then (script ~cancelled left, script ~cancelled right); range}
  | Earley.Branch {production = {name = "or_else"; _}; range; children = [left; _; right]} ->
      {node = Or_else (script ~cancelled left, script ~cancelled right); range}
  | Earley.Branch {production = {name = "try"; _}; range; children = [_; body]} -> {node = Try (script ~cancelled body); range}
  | Earley.Branch {production = {name = "repeat"; _}; range; children = [_; body]} -> {node = Repeat (script ~cancelled body); range}
  | Earley.Branch {production = {name = "call"; _}; range; children = [token; args]} ->
      (* A parenthesised argument directly after a name selects a member when
         it reads as a number at all; it must then be a decimal index. *)
      (* Any other argument passes through unchanged, whatever its kind. *)
      let[@warning "-4"] rec selections = function
        | Name (name, location) :: Term group :: rest when location.stop = group.start ->
            let index = contents group in
            let tokens = Lexer.scan ~cancelled index in
            if Array.length tokens > 0
               && (Option.is_some (Lexer.numeral_text tokens.(0).kind) || Lexer.symbol_text tokens.(0).kind = Some "+") then (
                 let n = match tokens with
                   | [|{kind; range}|] ->
                       (match Lexer.numeral_text kind with
                        | Some digits when Source.slice range = digits -> Fact_expression.decimal_index digits
                        | Some _ | None -> None)
                   | _ -> None in
                 let n = match n with
                   | Some n -> n
                   | None -> raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Proof_fact_syntax ~phase:Diagnostic.Parsing index
                                                           Fact_expression.selection_message)) in
                 let reference = Fact_expression.{name; literal = None; index = Some n; site = location; transformations = []; locations = [];
                   range = Source.range location.source location.start (index.stop + 1)} in
                 Fact reference :: selections rest)
            else Name (name, location) :: selections (Term group :: rest)
        | arg :: rest -> arg :: selections rest
        | [] -> [] in
      {node = Call (identifier token, selections (arguments ~cancelled args)); range}
  | Earley.Leaf _ | Earley.Branch _ -> malformed ()

(* As in Isabelle's [cases "P"], [cases] takes one term, which may be a
   proposition: an argument run that is more than one name or group, as
   [lift b] is, or holds an operator at its own level, as [r ≤ h] or [¬p]
   does, is parenthesised before parsing, with zero-width parentheses so
   that the term argument's range is exactly the term. *)
let propositions (tokens : Lexer.token array) =
  let count = Array.length tokens in
  let spelling i = Lexer.spelling tokens.(i) in
  let structural = ["("; ")"; "["; "]"; "{"; "}"; ":"; "."; "!"; "‹"; "›"; ";"; "|"] in
  let out = ref [] and i = ref 0 in
  while !i < count do
    let token = tokens.(!i) in
    out := token :: !out;
    incr i;
    (* Only a call of [cases]: a method name follows nothing, or [(], [;],
       [|], [try] or [repeat]; elsewhere, as in [elim: list.cases], it is a
       name. *)
    let called = !i = 1 || List.mem (spelling (!i - 2)) ["("; ";"; "|"; "try"; "repeat"] in
    if token.kind = Lexer.Name "cases" && called then (
      let first = !i and brackets = ref [] and operator = ref false and items = ref 0 and ended = ref false in
      (* The term ends at a separator outside its brackets, or at the
         parenthesis closing the group that holds the call. A square
         bracket that closes nothing is the term's own, as in ]a, b[. *)
      while !i < count && not !ended do
        let bracket = Keywords.bracket ~squares:true !brackets (spelling !i) in
        let closed = Keywords.close !brackets (spelling !i) in
        if (!brackets = [] && List.mem (spelling !i) [";"; "|"])
           || (bracket = Closes && closed = None && spelling !i <> "]") then ended := true
        else (
          if !brackets = [] && spelling !i <> "." && (!i = first || spelling (!i - 1) <> ".") then incr items;
          (match bracket with
           | Opens closing -> brackets := closing :: !brackets
           | Closes -> Option.iter (fun rest -> brackets := rest) closed
           | Plain ->
               if Option.is_some (Lexer.symbol_text tokens.(!i).kind) && !brackets = [] && not (List.mem (spelling !i) structural)
               then operator := true);
          incr i)
      done;
      if !operator || !items > 1 then (
        let start = tokens.(first).range and stop = tokens.(!i - 1).range in
        let paren text at = {Lexer.kind = Lexer.Symbol text; range = Source.range start.source at at} in
        out := paren "(" start.start :: !out;
        for k = first to !i - 1 do out := tokens.(k) :: !out done;
        out := paren ")" stop.stop :: !out)
      else i := first)
  done;
  Array.of_list (List.rev !out)

(* A word opens a rule section where the [:] of one follows it, perhaps
   after a polarity or [!], and is a name anywhere else, so a fact may be
   called [split] or [only]. A selector that opens a section becomes a
   symbol, which no name is, so that [g simp add: f] reads one way. A
   section has at least one fact, so the word after a [:] opens none;
   neither does the last part of a qualified name, nor a method's own name,
   as in [simp add: f]. A polarity needs no mark, since no name precedes
   a [:]. *)
let sections (tokens : Lexer.token array) =
  let spelled i words = i < Array.length tokens && List.mem (Lexer.spelling tokens.(i)) words in
  let opens i =
    spelled i selectors
    && (spelled (i + 1) [":"] || (spelled (i + 1) ("!" :: List.map fst polarities) && spelled (i + 2) [":"])) in
  let called = ref true in
  Array.mapi (fun i (token : Lexer.token) ->
      let method_name = !called in
      called := spelled i ["("; ";"; "|"] || (method_name && spelled i ["try"; "repeat"]);
      if opens i && not method_name && not (spelled (i - 1) [":"; "."]) then
        {token with kind = Lexer.Symbol (Lexer.spelling token)}
      else token) tokens

let parse ?(cancelled = fun () -> false) input =
  Callback_guard.protect cancelled @@ fun cancelled ->
  try
    let tokens = sections (propositions (Lexer.scan ~cancelled input)) in
    match Result.map_error (fun (failure : Earley.failure) -> failure.diagnostic)
            (Earley.parse ~cancelled grammar ~start:"script" input tokens) with
    | Error diagnostic -> Error diagnostic
    | Ok forest ->
        match Earley.trees ~max_trees:2 forest with
        | Error diagnostic -> Error diagnostic
        | Ok [tree] -> Ok (script ~cancelled tree)
        | Ok trees ->
            let range, message = match trees with
              | first :: second :: _ ->
                  (match Earley.divergence first second with
                   | Some (range, one, other) ->
                       range, Printf.sprintf "ambiguous tactic script: this reads both through %s and through %s; add parentheses"
                         (Syntax_error.quoted one) (Syntax_error.quoted other)
                   | None -> input, "ambiguous tactic script")
              | _ -> input, "ambiguous tactic script" in
            Error (Diagnostic.error ~code:Diagnostic.Proof_ambiguous ~phase:Diagnostic.Parsing range message)
  with Lexer.Error diagnostic | Diagnostic.Rejected diagnostic -> Error diagnostic
