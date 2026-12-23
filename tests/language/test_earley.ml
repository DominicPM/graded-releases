(** Grammar ambiguity is retained; cyclic and oversized forests fail explicitly. *)
open Graded
open Earley
open Check

let nt name = Nonterminal name

let lit text = Terminal (Literal text)

let production name category symbols = {name; label = (); category; symbols}

let parse ?allowance grammar text =
  let source = Source.make ~uri:"file:///Grammar.grd" ~version:0 text in
  let input = Source.whole source in
  Result.map_error (fun (failure : Earley.failure) -> failure.diagnostic)
    (Earley.parse ?allowance grammar ~start:"term" input (Lexer.scan input))

let () =
  run "left-recursive ambiguous grammar shares its forest" (fun () ->
      let grammar = grammar [
          production "apply" "term" [nt "term"; nt "term"];
          production "name" "term" [Terminal (Class Name)];
        ] in
      let forest = success (parse grammar "a b c d") in
      check "all five binary associations retained" (List.length (success (trees forest)) = 5);
      let larger = success (parse grammar "a b c d e f g h i j") in
      check "packed forest stays small" ((statistics larger).nodes < 1000);
      rejected "ambiguity limit reported" ~code:"parse.ambiguity" ~message:"more than 100 parse alternatives; add parentheses" (trees ~max_trees:100 larger));

  run "trees and packed derivations carry each production's own label" (fun () ->
      let apply = {name = "apply"; label = `Apply; category = "term"; symbols = [nt "term"; nt "atom"]}
      and atom = {name = "atom"; label = `Atom; category = "term"; symbols = [nt "atom"]}
      and word = {name = "word"; label = `Word; category = "atom"; symbols = [Terminal (Class Name)]} in
      let forest = success (parse (grammar [apply; atom; word]) "a b") in
      let rec labels = function
        | Leaf _ -> []
        | Branch {production; children; _} -> production.label :: List.concat_map labels children in
      check "a tree's branches" (List.map labels (success (trees forest)) = [[`Apply; `Atom; `Word; `Word]]);
      check "the root's derivation is the grammar's own production" (match derivations forest with
          | Ok (Packed {derivations = [{production; _}]; _}) -> production == apply
          | Ok _ | Error _ -> false));
  run "two readings part where their productions first differ" (fun () ->
      let grammar = grammar [
          production "apply" "term" [nt "term"; nt "term"];
          production "name" "term" [Terminal (Class Name)];
        ] in
      match success (trees (success (parse grammar "a b c"))) with
      | [first; second] ->
          check "the groupings part at the first operand" (match divergence first second with
              | Some (_, one, other) -> List.sort compare [one; other] = ["apply"; "name"]
              | None -> false);
          check "a reading does not part from itself" (divergence first first = None)
      | _ -> check "two groupings" false);

  run "an attached literal touches an operand and a detached one does not" (fun () ->
      (* Image-like brackets glued to an operand, and lists opening with
         the same bracket only where they touch none. The bar opens and
         closes a magnitude, and the reversed brackets of [\]x\[] make each
         bracket both open and close a construct. *)
      let grammar = grammar [
          production "apply" "term" [nt "term"; nt "atom"];
          production "atom" "term" [nt "atom"];
          production "name" "atom" [Terminal (Class Name)];
          production "group" "atom" [lit "("; nt "term"; lit ")"];
          production "bars" "atom" [lit "|"; nt "term"; lit "|"];
          production "reversed" "atom" [lit "]"; nt "term"; lit "["];
          production "image" "atom" [nt "atom"; Terminal (Attached (Literal "[")); nt "term"; lit "]"];
          production "list" "atom" [Terminal (Detached (Literal "[")); nt "term"; lit "]"];
        ] in
      let productions text = match success (trees (success (parse grammar text))) with
        | [tree] ->
            let rec names = function
              | Leaf _ -> []
              | Branch {production; children; _} -> production.name :: List.concat_map names children in
            List.filter (fun name -> List.mem name ["image"; "list"; "bars"; "reversed"]) (names tree)
        | readings -> failwith (Printf.sprintf "%d readings of %s" (List.length readings) text) in
      let reads name expected text = check_eq name ~show:(String.concat ",") expected (productions text) in
      reads "a bracket against a name is an image" ["image"] "f[x]";
      reads "a spaced bracket opens a list" ["list"] "f [x]";
      reads "a bracket against a closing parenthesis is an image" ["image"] "(f g)[x]";
      reads "a bracket against an opening one opens a list" ["list"; "list"] "f [[x]]";
      reads "a bracket after an opening parenthesis opens a list" ["list"] "f ([x])";
      reads "a bracket against an opening bar opens a list" ["bars"; "list"] "|[x]|";
      reads "a bracket against a closing bar is an image" ["image"; "bars"] "|f|[x]";
      reads "an image within bars" ["bars"; "image"] "|f[x]|";
      reads "a function applies to bars" ["bars"] "f |x|";
      reads "an image of bars beside bars" ["image"; "bars"; "bars"] "|f|[|x|]";
      reads "a list within an image, where a bracket also closes" ["image"; "list"] "f[[x]]";
      reads "a bracket against a closing bracket is an image" ["image"; "reversed"] "]x[[y]";
      let images = Earley.grammar [
          production "name" "term" [Terminal (Class Name)];
          production "bars" "term" [lit "|"; nt "term"; lit "|"];
          production "image" "term" [nt "term"; Terminal (Attached (Literal "[")); nt "term"; lit "]"];
        ] in
      check "a bracket against an opening bar is no image"
        (match parse images "|[x]|" with Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "parse.expected" | Ok _ -> false);
      check "a bracket against a closing bar is one" (Result.is_ok (parse images "|f|[x]")));

  run "nullable completion revisits new waiters" (fun () ->
      let grammar = grammar [
          production "pair" "term" [nt "empty"; nt "empty"; lit "x"];
          production "epsilon" "empty" [];
        ] in
      check "two nullable symbols" (List.length (success (trees (success (parse grammar "x")))) = 1));

  run "cyclic nullable derivations are explicit" (fun () ->
      let grammar = grammar [
          production "loop" "term" [nt "term"];
          production "empty" "term" [];
        ] in
      rejected "cycle detected" ~code:"parse.cyclic" ~message:"grammar admits a cyclic derivation" (trees (success (parse grammar ""))));

  run "failure positions and budgets" (fun () ->
      let grammar = grammar [production "pair" "term" [lit "("; Terminal (Class Name); lit ")"]] in
      check "a missing closing token is located at the opening it leaves unclosed" (match parse grammar "(x" with
          | Error diagnostic -> diagnostic.primary.start = 0 && (Diagnostic.code_name diagnostic.code) = "parse.expected"
                                && List.map (fun (related : Diagnostic.related) -> related.range.start) diagnostic.related = [2]
          | Ok _ -> false);
      check "state budget" (match parse ~allowance:(Parse_allowance.of_items 1) grammar "(x)" with
          | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "parse.resource"
          | Ok _ -> false);
      check "a budget spent part way spans the input read so far"
        (match parse ~allowance:(Parse_allowance.of_items 6) grammar "(x)" with
         | Error diagnostic -> diagnostic.primary.start = 0 && diagnostic.primary.stop = 2
         | Ok _ -> false);
      (* The chart keeps the symbols of one position at a time: a reading
         of the input's start, where the parse stops, does not read it all. *)
      let names = Earley.grammar [production "name" "term" [Terminal (Class Name)]] in
      check "a reading of a prefix does not read the input" (match parse names "x y" with
          | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "parse.expected" && diagnostic.primary.start = 2
          | Ok _ -> false));

  run "expectations quote literals, name the token found and summarise" (fun () ->
      let message ?unlisted grammar text =
        let source = Source.make ~uri:"file:///Grammar.grd" ~version:0 text in
        let input = Source.whole source in
        match Earley.parse ?unlisted grammar ~start:"term" input (Lexer.scan ~symbols:(Lexer.symbols ["@v"]) input) with
        | Error {diagnostic; _} -> diagnostic
        | Ok _ -> failwith "unexpectedly parsed" in
      let pair = grammar [
          production "pair" "term" [lit "("; Terminal (Class Name); lit ","; Terminal (Class Name); lit ")"];
          production "escape" "term" [lit "@v"; Terminal (Class String_literal)]] in
      let diagnostic = message ~unlisted:["@v"] pair "(x )" in
      check_eq "a literal is quoted and the found token named" ~show:Fun.id
        "expected \u{201C},\u{201D}, found \u{201C})\u{201D}" diagnostic.message;
      check "no candidates stand for expected tokens" (diagnostic.details = []);
      check_eq "an unlisted literal is never named" ~show:Fun.id
        "expected \u{201C}(\u{201D}, found the end of the input" (message ~unlisted:["@v"] pair "").message;
      check_eq "the end of the input is found, inside an unclosed construct" ~show:Fun.id
        "unclosed \u{201C}(\u{201D}: expected \u{201C})\u{201D}, found the end of the input" (message pair "(x, y").message;
      check_eq "an end that is not inside one is found as it was" ~show:Fun.id
        "expected \u{201C},\u{201D}, found the end of the input" (message pair "(x").message;
      let many = grammar (List.init 10 (fun index ->
          production ("prefix" ^ string_of_int index) "term" [lit (String.make 1 (Char.chr (Char.code 'a' + index)) ^ "!"); Terminal (Class Name)])) in
      let symbols = List.init 10 (fun index -> String.make 1 (Char.chr (Char.code 'a' + index)) ^ "!") in
      let source = Source.make ~uri:"file:///Grammar.grd" ~version:0 "?" in
      let input = Source.whole source in
      (match Earley.parse many ~start:"term" input (Lexer.scan ~symbols:(Lexer.symbols symbols) input) with
       | Error {diagnostic; _} ->
           check_eq "a large set of literals is summarised" ~show:Fun.id
             "expected \u{201C}a!\u{201D}, \u{201C}b!\u{201D}, \u{201C}c!\u{201D}, \u{201C}d!\u{201D}, \u{201C}e!\u{201D} \
              or one of 5 other symbols, found \u{201C}?\u{201D}" diagnostic.message;
           check "and explained in full" (match diagnostic.details with
               | [Diagnostic.Explanation text] -> String.length text > 0 && String.ends_with ~suffix:"\u{201C}j!\u{201D}." text
               | _ -> false)
       | Ok _ -> check "rejected" false));
  run "irrelevant literal prefixes do not consume the state allowance" (fun () ->
      let unused = List.init 500 (fun index ->
          production ("unused" ^ string_of_int index) "sequence"
            [lit ("unused" ^ string_of_int index); lit "stop"]) in
      let grammar = grammar (
          production "sequence" "term" [nt "sequence"] ::
          production "more" "sequence" [lit "keep"; nt "sequence"] ::
          production "end" "sequence" [lit "end"] :: unused) in
      let input = String.concat " " (List.init 450 (fun _ -> "keep") @ ["end"]) in
      let forest = success (parse grammar input) in
      check "only viable prefixes allocate states" ((statistics forest).states < 5_000);
      check "the complete derivation remains" (List.length (success (trees forest)) = 1));

  run "prediction retains empty starts and every nullable reading" (fun () ->
      let grammar = grammar [
          production "first" "term" [nt "empty"];
          production "second" "term" [];
          production "irrelevant" "term" [lit "("];
          production "empty" "empty" [];
        ] in
      let readings = success (trees (success (parse grammar ""))) in
      check "both empty readings remain at EOF" (List.length readings = 2));

  run "prediction uses every prepared terminal matcher" (fun () ->
      List.iter (fun (terminal, accepted, refused) ->
          let grammar = grammar [production "selected" "term" [Terminal terminal]] in
          check ("the matching token " ^ accepted ^ " is retained") (Result.is_ok (parse grammar accepted));
          check ("the nonmatching token " ^ refused ^ " is refused") (Result.is_error (parse grammar refused))) [
        Literals ["+"; "add"], "add", "-";
        Class Name, "object", "42";
        Class Type_variable, "α", "object";
        Class String_literal, "\"text\"", "object";
        Class Numeral, "42", "1";
        Name_except (words ["reserved"]), "object", "reserved";
        Any_except (words ["!"]), "42", "!";
      ]);

  run "skipped predictions retain requested-category expectations" (fun () ->
      let grammar = grammar [
          production "start" "term" [nt "choice"];
          production "empty" "choice" [];
          production "literal" "choice" [lit "("];
          production "name" "choice" [Terminal (Name_except (words ["reserved"]))];
          production "unrequested" "other" [lit "unrequested"];
        ] in
      match parse grammar "!" with
      | Ok _ -> check "unexpected token is rejected" false
      | Error diagnostic ->
          check_eq "only requested alternatives and the completed start are named" ~show:Fun.id
            "expected an identifier, the end of the input or \u{201C}(\u{201D}, found \u{201C}!\u{201D}"
            diagnostic.message;
          check "the failure stays at the unmatched token" (diagnostic.primary.start = 0));
  run "prediction traversal remains cancellable" (fun () ->
      let grammar = grammar (List.init 500 (fun index ->
          production ("unused" ^ string_of_int index) "term"
            [lit ("unused" ^ string_of_int index)])) in
      let source = Source.make ~uri:"file:///Grammar.grd" ~version:0 "!" in
      let input = Source.whole source in
      let polls = ref 0 in
      let cancelled () = incr polls; !polls >= 100 in
      check "dead alternatives still poll the cancellation callback"
        (try ignore (Earley.parse ~cancelled grammar ~start:"term" input (Lexer.scan input)); false
         with Control_exception.Cancelled -> true));
  run "dead advanced terminals do not consume the state allowance" (fun () ->
      let unused = List.init 300 (fun index ->
          production ("unused" ^ string_of_int index) "sequence"
            [nt "atom"; lit ("unused" ^ string_of_int index)]) in
      let grammar = grammar (
          production "sequence" "term" [nt "sequence"] ::
          production "more" "sequence" [nt "atom"; nt "sequence"] ::
          production "atom" "atom" [lit "keep"] ::
          production "end" "sequence" [lit "end"] :: unused) in
      let input = String.concat " " (List.init 400 (fun _ -> "keep") @ ["end"]) in
      let forest = success (parse grammar input) in
      check "dead advanced prefixes allocate no states" ((statistics forest).states < 150_000);
      check "the surviving reading remains complete" (List.length (success (trees forest)) = 1));

  run "discarded advanced states retain the furthest error frontier" (fun () ->
      let grammar = grammar [
          production "far" "term" [lit "a"; lit "b"; lit "x"];
          production "near" "term" [lit "a"; lit "y"];
        ] in
      match parse grammar "a b !" with
      | Ok _ -> check "unexpected token is rejected" false
      | Error diagnostic ->
          check "the consumed prefix still sets the error position" (diagnostic.primary.start = 4);
          check_eq "earlier discarded alternatives are absent" ~show:Fun.id
            "expected \u{201C}x\u{201D}, found \u{201C}!\u{201D}" diagnostic.message);

  run "discarded closing terminals preserve innermost unclosed diagnostics" (fun () ->
      let grammar = grammar [
          production "round" "term" [lit "("; nt "term"; lit ")"];
          production "square" "term" [lit "["; nt "term"; lit "]"];
          production "alternative" "term" [lit "["; nt "term"; lit "}"];
          production "name" "term" [Terminal (Class Name)];
        ] in
      match parse grammar "([x" with
      | Ok _ -> check "unclosed input is rejected" false
      | Error diagnostic ->
          check "the innermost opening remains primary" (diagnostic.primary.start = 1);
          check "the end of input remains related"
            (List.map (fun (related : Diagnostic.related) -> related.range.start) diagnostic.related = [3]);
          check_eq "all innermost closings remain" ~show:Fun.id
            "unclosed \u{201C}[\u{201D}: expected \u{201C}]\u{201D} or \u{201C}}\u{201D}, found the end of the input"
            diagnostic.message);

  run "terminal lookahead preserves packed binary ambiguity" (fun () ->
      let grammar = grammar [
          production "binary" "term" [nt "term"; lit "+"; nt "term"];
          production "name" "term" [Terminal (Class Name)];
        ] in
      let readings = success (trees (success (parse grammar "a + b + c"))) in
      check "both origin-dependent associations remain" (List.length readings = 2));
  run "discarding a large completed-parent batch remains cancellable" (fun () ->
      let parents = 1000 in
      let alternatives = List.init parents (fun index ->
          production ("unused" ^ string_of_int index) "choice"
            [nt "atom"; Terminal (Attached (Literal "b"))]) in
      let grammar = grammar (
          production "start" "term" [nt "choice"; lit "b"] ::
          production "accepted" "choice" [nt "atom"] ::
          production "atom" "atom" [lit "a"] :: alternatives) in
      let source = Source.make ~uri:"file:///Grammar.grd" ~version:0 "a b" in
      let input = Source.whole source in
      let polls = ref 0 in
      (* Every parent can read the token and then fails only its binding
         requirement, after prediction and the agenda have spent a few polls
         on the corner they share. Cancellation requires the discard batch
         to poll; successful parsing never gathers error expectations. *)
      let cancelled () = incr polls; !polls >= parents / 2 in
      check "the completed atom's discarded parents poll cancellation"
        (try ignore (Earley.parse ~cancelled grammar ~start:"term" input (Lexer.scan input)); false
         with Control_exception.Cancelled -> true));
  run "operators of many precedence levels cost states only where an operand completes" (fun () ->
      (* Twenty precedence levels of three operators each, as notation
         declares them: each operator's production begins with the level
         above, so it is predicted at every operand by its left corner. *)
      let levels = 20 in
      let level k = "level" ^ string_of_int k in
      let operators = List.concat (List.init levels (fun k ->
          production ("pass" ^ string_of_int k) (level k) [nt (level (k + 1))]
          :: List.init 3 (fun j ->
              let operator = Printf.sprintf "op%d_%d" k j in
              production operator (level k) [nt (level (k + 1)); lit operator; nt (level k)]))) in
      let grammar = grammar (
          production "start" "term" [nt (level 0)]
          :: production "conditional" (level 0) [lit "if"; nt (level 0); lit "then"; nt (level 0); lit "else"; nt (level 0)]
          :: production "name" (level levels) [Terminal (Name_except (words ["if"; "then"; "else"]))]
          :: operators) in
      let branches = 2000 in
      let input = String.concat "" (List.init branches (fun _ -> "if x then y else ")) ^ "z" in
      let tokens = 6 * branches + 1 in
      let forest = success (parse ~allowance:(Parse_allowance.of_items (440 * tokens)) grammar input) in
      check (Printf.sprintf "a few states a token (%d states for %d tokens)" (statistics forest).states tokens)
        ((statistics forest).states <= 12 * tokens);
      check "the chain has its one reading"
        (match derivations ~max_work:(40 * tokens) forest with Ok _ -> true | Error _ -> false));

  run "a chain of right-open notation packs however deep it nests" (fun () ->
      let grammar = grammar [
          production "start" "term" [nt "body"];
          production "binding" "body" [lit "let"; Terminal (Name_except (words ["let"; "in"])); lit "in"; nt "body"];
          production "name" "body" [Terminal (Name_except (words ["let"; "in"]))];
        ] in
      let binds = 5000 in
      let input = String.concat "" (List.init binds (fun index -> Printf.sprintf "let a%d in " index)) ^ "z" in
      let forest = success (parse ~allowance:(Parse_allowance.of_items (300 * binds))
                              grammar input) in
      (* How deeply the innermost name nests. *)
      let rec depth level = function
        | Lexeme _ -> level
        | Packed {derivations = [{children; _}]; _} ->
            (match List.rev children with last :: _ -> depth (level + 1) last | [] -> level)
        | Packed _ -> -1 in
      match derivations ~max_work:(10 * binds) forest with
      | Ok root -> check_eq "every bind nests the rest" ~show:string_of_int (binds + 2) (depth 0 root)
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false);

  run "a right-recursive chain completes each operand once" (fun () ->
      (* A conjunction of names: at each name the chain's every suffix is
         complete, but only the longest is ever read, so the parser builds
         the rest of the chain only for the reading it returns. *)
      let grammar = grammar [
          production "start" "term" [nt "conjunction"];
          production "and" "conjunction" [nt "atom"; lit "&"; nt "conjunction"];
          production "one" "conjunction" [nt "atom"];
          production "name" "atom" [Terminal (Class Name)];
        ] in
      let chain atoms = String.concat " & " (List.init atoms (Printf.sprintf "p%d")) in
      let tokens atoms = 2 * atoms - 1 in
      let forest = success (parse grammar (chain 250)) in
      let {states; nodes; edges} = statistics forest in
      check (Printf.sprintf "a few states, nodes and edges a token (%d, %d and %d for %d tokens)" states nodes edges
               (tokens 250))
        (states <= 8 * tokens 250 && nodes <= 12 * tokens 250 && edges <= 12 * tokens 250);
      let rec depth level = function
        | Lexeme _ -> level
        | Packed {derivations = [{children; _}]; _} ->
            (match List.rev children with last :: _ -> depth (level + 1) last | [] -> level)
        | Packed _ -> -1 in
      (match derivations (success (parse grammar (chain 1000))) with
       | Ok root -> check_eq "a chain of a thousand within the default limits nests every conjunct" ~show:string_of_int
                      (1000 + 2) (depth 0 root)
       | Error diagnostic -> check (Diagnostic.to_string diagnostic) false));

  run "a right-recursive chain is linear beside a left-recursive operator of its level" (fun () ->
      (* A left-recursive operator of the same category could extend each
         suffix of the chain, but not before the chain's own operator. *)
      let grammar = grammar [
          production "start" "term" [nt "chain"];
          production "cons" "chain" [nt "atom"; lit "#"; nt "chain"];
          production "or" "chain" [nt "chain"; lit "|"; nt "atom"];
          production "one" "chain" [nt "atom"];
          production "name" "atom" [Terminal (Class Name)];
        ] in
      let tokens = 2 * 250 - 1 in
      let forest = success (parse grammar (String.concat " # " (List.init 250 (Printf.sprintf "a%d")))) in
      let {states; nodes; edges} = statistics forest in
      check (Printf.sprintf "a few states, nodes and edges a token (%d, %d and %d for %d tokens)" states nodes edges tokens)
        (states <= 8 * tokens && nodes <= 12 * tokens && edges <= 12 * tokens);
      check_eq "the left-recursive operator reads inside and around the chain" ~show:string_of_int 2
        (List.length (success (trees (success (parse grammar "a # b | c")))));
      check_eq "and after a longer chain" ~show:string_of_int 4
        (List.length (success (trees (success (parse grammar "a # b # c # d | e"))))));

  run "a right-recursive chain keeps every reading of an ambiguous operand" (fun () ->
      (* A sum of terms, where a term is one name or two added: each
         grouping of the names into terms is a reading. *)
      let grammar = grammar [
          production "start" "term" [nt "sum"];
          production "plus" "sum" [nt "summand"; lit "+"; nt "sum"];
          production "one" "sum" [nt "summand"];
          production "pair" "summand" [Terminal (Class Name); lit "+"; Terminal (Class Name)];
          production "name" "summand" [Terminal (Class Name)];
        ] in
      let readings names = List.length (success (trees (success (parse grammar
                             (String.concat " + " (List.init names (Printf.sprintf "a%d"))))))) in
      (* The compositions of n into ones and twos: Fibonacci numbers. *)
      check_eq "every grouping of four names" ~show:string_of_int 5 (readings 4);
      check_eq "every grouping of ten names" ~show:string_of_int 89 (readings 10));
  let operators_of operators =
    (* An expression grammar of the given operators, each at a level, whose
       names exclude the operators written as words. *)
    let level k = "level" ^ string_of_int k in
    let excluded = words (List.map fst operators) in
    production "start" "term" [nt (level 0)]
    :: List.concat (List.init 4 (fun k -> [production ("pass" ^ string_of_int k) (level k) [nt (level (k + 1))]]))
    @ List.map (fun (spelling, k) -> production ("operator " ^ spelling) (level k) [nt (level (k + 1)); lit spelling; nt (level k)]) operators
    @ [production "name" (level 4) [Terminal (Name_except excluded)];
       production "group" (level 4) [lit "("; nt "term"; lit ")"];
       production "nothing" (level 4) [lit "("; lit ")"]] in
  run "a grammar that extends another reads as one built afresh does" (fun () ->
      let operators = ["+", 1; "*", 2; "and", 0; "or", 0; "=", 1; "-", 1; "of", 3; "in", 2] in
      (* Revision [n] has the operators the bits of [n] choose, some of them
         at another level: each differs from the last by additions, removals
         and changes, and categories come and go with them. *)
      let revision n = operators_of (List.filteri (fun index _ -> (n * 37) land (1 lsl index) <> 0) operators
                                     |> List.map (fun (spelling, k) -> spelling, if n mod 5 = 0 then 3 - k else k)) in
      let inputs = ["a + b * c"; "a and b or c = d"; "of in"; "(a - b) - c of d"; "()"; "(a"; "a b"; "a +"; "a * * b"; ""] in
      let rec names = function
        | Leaf token -> [Lexer.spelling token]
        | Branch {production; children; _} -> ("<" ^ production.name) :: List.concat_map names children @ [">"] in
      let reading grammar input = match parse grammar input with
        | Error diagnostic -> Diagnostic.to_string diagnostic
        | Ok forest -> String.concat " | " (List.map (fun tree -> String.concat " " (names tree)) (success (trees forest))) in
      let agrees what extended fresh = List.iter (fun input ->
          check_eq (what ^ " on \u{201C}" ^ input ^ "\u{201D}") ~show:Fun.id (reading fresh input) (reading extended input)) inputs in
      let last = List.fold_left (fun earlier n ->
          let extended = extend ~same_label:( = ) earlier (revision n) in
          agrees (Printf.sprintf "revision %d" n) extended (grammar (revision n));
          extended) (grammar (revision 0)) (List.init 256 succ) in
      (* A category only an earlier grammar had is none of this one's. *)
      let reduced = extend ~same_label:( = ) last [production "name" "term" [Terminal (Class Name)]] in
      check "a dropped category cannot be asked for"
        (match Earley.parse reduced ~start:"level0" (Source.whole (Source.make ~uri:"file:///Grammar.grd" ~version:0 "a")) [||] with
         | exception Invalid_argument _ -> true
         | Ok _ | Error _ -> false);
      check "nor referred to" (match extend ~same_label:( = ) last [production "start" "term" [nt "level0"]] with
          | exception Invalid_argument _ -> true
          | _ -> false));

  run "a grammar shares what it has in common with the one it extends" (fun () ->
      let operators = List.init 400 (fun index -> Printf.sprintf "operator%d" index, index mod 4) in
      let ancestor = grammar (operators_of operators) in
      let words value = Obj.reachable_words (Obj.repr value) in
      let descendant name = extend ~same_label:( = ) ancestor (operators_of ((name, 2) :: operators)) in
      let first = descendant "first" and second = descendant "second" in
      let alone = words ancestor and beside = words (ancestor, first, second) - words ancestor in
      check (Printf.sprintf "two descendants of 400 operators take little beside their ancestor (%d words beside %d)" beside alone)
        (4 * beside < alone));
  run "an input ambiguous everywhere is refused alike on every run, and read with a larger allowance" (fun () ->
      let grammar = grammar [
          production "apply" "term" [nt "term"; nt "term"];
          production "name" "term" [Terminal (Class Name)];
        ] in
      let input names = String.concat " " (List.init names (Printf.sprintf "a%d")) in
      (* Forty names split in every way: the chart grows with the cube. *)
      let refusal () = match parse ~allowance:(Parse_allowance.of_items 5_000) grammar (input 40) with
        | Ok _ -> "read"
        | Error diagnostic ->
            Printf.sprintf "%s %b %d-%d %s" (Diagnostic.code_name diagnostic.code) diagnostic.exhausted
              diagnostic.primary.start diagnostic.primary.stop diagnostic.message in
      let first = refusal () in
      check ("the refusal names the limit and how to raise it: " ^ first)
        (String.starts_with ~prefix:"parse.resource true 0-" first && Text.contains first "more than 5000 chart items"
         && Text.contains first Parse_allowance.variable);
      let ballast = Array.init 200 (fun index -> Bytes.create (1000 * index)) in
      check_eq "again, with other memory in use" ~show:Fun.id first (refusal ());
      ignore (Sys.opaque_identity ballast);
      check_eq "in another domain" ~show:Fun.id first (Domain.join (Domain.spawn refusal));
      let {states; nodes; edges} = statistics (success (parse grammar (input 40))) in
      let items = states + nodes + edges in
      check "exactly the items it needs suffice" (Result.is_ok (parse ~allowance:(Parse_allowance.of_items items) grammar (input 40)));
      check "one fewer does not" (Result.is_error (parse ~allowance:(Parse_allowance.of_items (items - 1)) grammar (input 40)));
      check "the allowance of every input bounds it too" (match parse grammar (input 2_000) with
          | Error diagnostic -> diagnostic.exhausted
          | Ok _ -> false));
  finish ()
