(** Proof scripts as parsed: arguments, fact expressions, rule sections and
    nesting limits. *)
open Graded
open Check

let () =
  run "compound arguments preserve their mathematical source" (fun () ->
      let parsed = script "cases (f (g x) /* ) is a comment */ [x]); refl" in
      check "balanced argument keeps its parentheses, and its contents exclude them" (match parsed.node with
          | Then ({node = Call (_, [Term range]); _}, {node = Call (method_name, []); _}) ->
              Source.slice range = "(f (g x) /* ) is a comment */ [x])"
              && Source.slice (Proof_script.contents range) = "f (g x) /* ) is a comment */ [x]"
              && Ident.to_string method_name = "refl"
          | _ -> false);
      (* Within parentheses a square bracket is the term's own, as in the
         interval ]a, b[, so here the parentheses pair and the last is extra. *)
      let input = Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1 "cases (f [x))") in
      rejected_ending "an unmatched parenthesis is rejected" ~code:"parse.expected" ~ending:"found “)”" (Proof_script.parse input);
      (match Proof_script.parse input with
       | Error diagnostic -> check_eq "at the parenthesis left over" ~show:string_of_int 12 diagnostic.primary.start
       | Ok _ -> ());
      check "a term argument may hold unpaired square brackets"
        (Result.is_ok (Proof_script.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1 "cases (x ∈ ]a, b[)"))));
      rejected "a transformation pairs its square brackets outside parentheses" ~code:"parse.expected"
        ~message:"unclosed “[”: expected “]”, found the end of the input"
        (Proof_script.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1 "rule f[of [x]"))));
  run "method facts combine selection and ordered nested transformations" (fun () ->
      let spelling = "rules(2)[OF premises(1)[of (f x)]][where y = (g x), symmetric]" in
      let inspect reference =
        check "the selected member is retained" (reference.Fact_expression.index = Some 2);
        check "the full expression keeps its source range" (Source.slice reference.range = spelling);
        check "nested transformations retain their order and term ranges"
          (match reference.transformations with
           | [With [{index = Some 1; transformations = [Of [argument]]; _}]; Where ["y", replacement]; Symmetric] ->
               Source.slice argument = "(f x)" && Source.slice replacement = "(g x)"
           | _ -> false) in
      (match (script ("exact " ^ spelling)).node with
       | Call (_, [Fact reference]) -> inspect reference
       | _ -> failwith "expected one transformed positional fact");
      (match (script ("simp (no_asm) only: " ^ spelling ^ " del: old(1)[symmetric][symmetric]; refl")).node with
       | Then ({node = Call (_, [Term _; Modifier {facts = (reference, []); _}; Modifier {polarity = Delete; _}]); _}, _) -> inspect reference
       | _ -> failwith "expected distinct controlled method sections");
      check "several options precede the sections, in order"
        (match (script "compute (limit 5) (opaque (f : ℕ → ℕ)) add: rule").node with
         | Call (_, [Term limit; Term opaque; Modifier {facts = (reference, []); _}]) ->
             Source.slice limit = "(limit 5)" && Source.slice opaque = "(opaque (f : ℕ → ℕ))"
             && Source.slice reference.range = "rule"
         | _ -> false);
      check "a separated parenthesised argument remains a term"
        (match (script "custom rules (2)").node with Call (_, [Name _; Term _]) -> true | _ -> false);
      List.iter (fun (text, message) ->
          rejected ("malformed selected transformations fail at the shared fact grammar: " ^ text) ~code:"proof.fact_syntax" ~message
            (Proof_script.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1 text))))
        ["exact rules(0)[symmetric]", "fact selection requires a positive decimal index written with digits only";
         "exact rules(2)[unknown]", "unknown fact transformation unknown";
         "simp add: rules(2)[OF]", "OF requires a premise";
         "simp only: rules(2)[symmetric][]", "expected a fact name, found “]”"]);
  run "large invalid fact indices are checked without repeated conversion" (fun () ->
      let input = Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1
          ("exact rules(0x" ^ String.make 2000 'F' ^ ")")) in
      let polls = ref 0 in
      let result = Proof_script.parse ~cancelled:(fun () -> incr polls; false) input in
      check "the index conversion stays within its work bound" (!polls < 6000);
      check "the nondecimal index retains its diagnostic"
        (match result with Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "proof.fact_syntax" | Ok _ -> false));

  run "long qualified fact names use bounded allocation" (fun () ->
      let components = List.init 4000 (fun index -> "N" ^ string_of_int index) @ ["fact"] in
      let input = Source.whole (Source.make ~uri:"file:///Fact.grd" ~version:1 (String.concat " . " components)) in
      let before = Gc.allocated_bytes () in
      let parsed = Fact_expression.parse input in
      let allocated = Gc.allocated_bytes () -. before in
      check "qualified fact names do not allocate quadratically" (allocated < 20000000.);
      check "every component stays in order and retains its source"
        (match parsed with Ok [fact] -> Ident.components fact.Fact_expression.name = components
                                      && Source.slice fact.site = Source.slice input | _ -> false);
      let polls = ref 0 in
      ignore (Lexer.scan ~cancelled:(fun () -> incr polls; false) input);
      let lex_polls = !polls in
      polls := 0;
      let interrupted = try
          ignore (Fact_expression.parse ~cancelled:(fun () -> incr polls; !polls > lex_polls) input); false
        with Control_exception.Cancelled -> true in
      check "name assembly observes cancellation after lexing" interrupted;
      let mixed = Source.whole (Source.make ~uri:"file:///Mixed.grd" ~version:1 "Outer.Inner . Leaf.fact") in
      check "joined and spaced fact-name components stay ordered"
        (match Fact_expression.parse mixed with
         | Ok [fact] -> Ident.components fact.name = ["Outer"; "Inner"; "Leaf"; "fact"]
         | _ -> false));

  run "cancellation reaches parenthesised fact instantiations" (fun () ->
      let body = String.concat " " (List.init 5000 (fun _ -> "x")) in
      let input = Source.whole (Source.make ~uri:"file:///Fact.grd" ~version:1 ("f[of (" ^ body ^ ")]")) in
      check "the parenthesised instantiation parses" (Result.is_ok (Fact_expression.parse input));
      let polls = ref 0 in
      ignore (Lexer.scan ~cancelled:(fun () -> incr polls; false) input);
      let lex_polls = !polls in
      polls := 0;
      let interrupted = try
          ignore (Fact_expression.parse ~cancelled:(fun () -> incr polls; !polls > lex_polls + 2) input); false
        with Control_exception.Cancelled -> true in
      check "the bracket scan polls after lexing" interrupted;
      let claim = Source.whole (Source.make ~uri:"file:///Claim.grd" ~version:1 ("(" ^ body ^ ")")) in
      polls := 0;
      ignore (Lexer.scan ~cancelled:(fun () -> incr polls; false) claim);
      let lex_polls = !polls in
      polls := 0;
      let interrupted = try
          ignore (Proof_statement.parse ~cancelled:(fun () -> incr polls; !polls > lex_polls + 2) claim); false
        with Control_exception.Cancelled -> true in
      check "local-claim bracket scanning also polls after lexing" interrupted);

  run "long local parameter groups observe cancellation after lexing" (fun () ->
      let names = List.init 5000 (fun index -> "v" ^ string_of_int index) in
      let input = Source.whole (Source.make ~uri:"file:///Claim.grd" ~version:1 ("⊤ for " ^ String.concat " " names)) in
      check "parameters remain in source order"
        (match Proof_statement.parse input with
         | Ok claim -> List.map fst claim.parameters = names
         | Error _ -> false);
      let polls = ref 0 in
      ignore (Lexer.scan ~cancelled:(fun () -> incr polls; false) input);
      let lex_polls = !polls in
      polls := 0;
      let interrupted = try
          ignore (Proof_statement.parse ~cancelled:(fun () -> incr polls; !polls > lex_polls + 2) input); false
        with Control_exception.Cancelled -> true in
      check "parameter scanning polls after lexing" interrupted);

  run "long structured proof fix groups observe cancellation after lexing" (fun () ->
      let names = List.init 5000 (fun index -> "v" ^ string_of_int index) in
      let input = Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1
          ("proof -\n  fix " ^ String.concat " " names ^ "\nqed")) in
      check "all fixed names stay in source order"
        (match Proof_text.parse input with
         | Ok {node = Block [{node = Fix variables; _}]; _} -> List.map fst variables = names
         | _ -> false);
      let polls = ref 0 in
      ignore (Lexer.scan ~cancelled:(fun () -> incr polls; false) input);
      let lex_polls = !polls in
      polls := 0;
      let interrupted = try
          ignore (Proof_text.parse ~cancelled:(fun () -> incr polls; !polls > lex_polls + 2) input); false
        with Control_exception.Cancelled -> true in
      check "fix-group scanning polls after lexing" interrupted);

  run "an unfolding line between a claim and its proof is no part of the claim" (fun () ->
      (* Isabelle's [unfolding] is no Graded step. Read as mathematics it
         continues the claim, and after [?thesis] it made an existential over
         [thesis unfolding double] with the body [def]; the proof reports it. *)
      let parse text = Proof_text.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1 text)) in
      let message = "unfolding is not a proof command; rewrite with a method, as in by (simp only: f.def; rule …)" in
      rejected "the claim stops at the line and the proof refuses it" ~code:"proof.syntax" ~message
        (parse "proof -\n  show ?thesis\n    unfolding double.def\n    by (rule refl)\nqed");
      rejected "after using the facts stop at the line" ~code:"proof.syntax" ~message
        (parse "proof -\n  have x = y\n    using h\n    unfolding double.def\n    by simp\n  then show ?thesis by simp\nqed");
      check "the word within a claim's own line is mathematics"
        (Result.is_ok (parse "proof -\n  show unfolding double = x\n    by simp\nqed"));
      check "a claim continued on a following line keeps its continuation"
        (Result.is_ok (parse "proof -\n  show f x =\n    g y\n    by simp\nqed")));

  run "long alternative parameter groups poll after boundary discovery" (fun () ->
      let names = List.init 5000 (fun index -> "v" ^ string_of_int index) in
      let input = Source.whole (Source.make ~uri:"file:///Alternative.grd" ~version:1
          (String.concat " " names ^ " where ⊤")) in
      check "the parameters retain their order"
        (match Proof_text.alternatives input with
         | Ok [alternative] -> List.map fst alternative.parameters = names
         | _ -> false);
      let polls = ref 0 in
      let observe () = incr polls; false in
      let tokens = Lexer.scan ~cancelled:observe input in
      let spelling index = if index < Array.length tokens then Some (Lexer.spelling tokens.(index)) else None in
      ignore (Alternatives.stop ~cancelled:observe ~spelling ~stops:["where"; "|"] 0);
      ignore (Alternatives.ends ~cancelled:observe ~spelling ~stops:[] (Array.length tokens - 1));
      let boundary_polls = !polls in
      polls := 0;
      let interrupted = try
          ignore (Proof_text.alternatives ~cancelled:(fun () -> incr polls; !polls > boundary_polls) input); false
        with Control_exception.Cancelled -> true in
      check "parameter materialisation polls beyond the boundary scans" interrupted);

  run "a term's extent tries only the ends its rest admits" (fun () ->
      let words = [|"|"; "a"; "|"; "+"; "|"; "b"; "|"|] in
      let spelling index = if index < Array.length words then Some words.(index) else None in
      let bar index = spelling index = Some "|" in
      let ends start = Alternatives.ends ~spelling ~stops:[] start in
      let tried = ref [] in
      let complete start stop = tried := (start, stop) :: !tried; true in
      check_eq "with no alternatives after it, the term ends at the end" ~show:(Option.fold ~none:"none" ~some:string_of_int)
        (Some (Array.length words)) (Alternatives.extent ~ends ~complete ~bar ~rest:(fun _ -> false) 0);
      check_eq "and no prefix ending at a bar is tried" ~show:string_of_int 1 (List.length !tried);
      tried := [];
      check_eq "a rest that reads after the first bar ends the term there" ~show:(Option.fold ~none:"none" ~some:string_of_int)
        (Some 0) (Alternatives.extent ~ends ~complete ~bar ~rest:(fun index -> index = 1) 0);
      check_eq "which is the only end tried" ~show:string_of_int 1 (List.length !tried));

  run "cancellation reaches nested construct scanning" (fun () ->
      let words = Array.of_list ("if" :: List.init 5000 (fun _ -> "x") @ ["then"; "y"; "else"]) in
      let spelling index = if index < Array.length words then Some words.(index) else None in
      let polls = ref 0 in
      let stopped = try
          ignore (Fragment.scan ~cancelled:(fun () -> incr polls; !polls >= 2)
                    ~spelling ~stop:(fun ~arms:_ _ -> false) 0); false
        with Control_exception.Cancelled -> true in
      check "a long if construct is interruptible while its boundary is found" stopped;
      polls := 0;
      let stopped = try
          ignore (Alternatives.ends ~cancelled:(fun () -> incr polls; !polls >= 2) ~spelling ~stops:[] 0); false
        with Control_exception.Cancelled -> true in
      check "alternative boundary discovery passes cancellation to the scanner" stopped;
      let reads = ref 0 in
      let spelling index = incr reads; spelling index in
      let bounded = try
          ignore (Work_budget.with_limit ~steps:2 ~poll:ignore (fun () ->
              Fragment.scan ~spelling ~stop:(fun ~arms:_ _ -> false) 0)); false
        with Work_budget.Exhausted -> true in
      check "construct scanning charges the work budget before reading it all" (bounded && !reads < 1000));

  run "qualified fact names coexist with method sections" (fun () ->
      let sections text = match (script text).node with
        | Call (_, arguments) -> List.map (function
            | Proof_script.Modifier m ->
                (Option.map Attribute.to_string m.selector, m.polarity, m.safe,
                 List.map (fun (fact : Fact_expression.t) -> Ident.to_string fact.name) (fst m.facts :: snd m.facts))
            | _ -> (Some "?", Proof_script.Add, false, [])) arguments
        | _ -> [] in
      check "a qualified wp fact can precede a wp section"
        (sections "sep simp: wp.def wp: evaluate"
         = [(Some "simp", Proof_script.Add, false, ["wp.def"]); (Some "wp", Proof_script.Add, false, ["evaluate"])]);
      check "flip is still a fact name where no colon follows"
        (sections "simp add: flip.def f flip: g"
         = [(None, Proof_script.Add, false, ["flip.def"; "f"]); (None, Proof_script.Flip, false, ["g"])]));

  run "a fact may be named by any word of a section or a script" (fun () ->
      let read text = match (script text).node with
        | Call (name, arguments) ->
            Ident.to_string name :: List.map (function
                | Proof_script.Modifier m ->
                    String.concat " " (Option.fold ~none:"" ~some:Attribute.to_string m.selector
                                       :: List.map (fun (fact : Fact_expression.t) -> Source.slice fact.range) (fst m.facts :: snd m.facts))
                | _ -> "?") arguments
        | _ -> [] in
      let reads text expected = check_eq text ~show:(String.concat " / ") expected (read text) in
      List.iter (fun word ->
          reads ("simp add: " ^ word) ["simp"; " " ^ word];
          reads ("auto dest: " ^ word ^ " entry") ["auto"; "dest " ^ word ^ " entry"];
          reads ("simp add: f " ^ word ^ "(1)[symmetric]") ["simp"; " f " ^ word ^ "(1)[symmetric]"];
          (* Where the word could also open the next section, the [:] after
             it decides. *)
          reads ("auto dest: " ^ word ^ " simp add: f") ["auto"; "dest " ^ word; "simp f"];
          reads ("auto dest: f " ^ word ^ " simp: g") ["auto"; "dest f " ^ word; "simp g"];
          reads ("auto dest: f list." ^ word ^ " add: g") ["auto"; "dest f list." ^ word; " g"])
        (["simp"; "cong"; "split"; "intro"; "elim"; "dest"; "spec"; "wp"; "sep"; "add"; "del"; "only"; "flip"; "rule"; "arbitrary"; "try"; "repeat"; "of"; "symmetric"]);
      reads "auto dest: f simp add: g" ["auto"; "dest f"; "simp g"];
      reads "auto dest: f intro!: g" ["auto"; "dest f"; "intro g"]);

  run "rule sections stay unambiguous and do not reserve their words" (fun () ->
      let parse text = Proof_script.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1 text)) in
      rejected "a section needs at least one fact" ~code:"parse.expected" ~message:"expected an identifier or “‹”, found the end of the input" (parse "simp add:");
      rejected_ending "positional facts cannot precede a section" ~code:"parse.expected" ~ending:"found “:”" (parse "simp f add: g");
      check_ok "a section ends at a script operator" (parse "simp add: f g h | truth");
      rejected_ending "a bare colon is not a section" ~code:"parse.expected" ~ending:"found “:”" (parse "simp : f");
      check "a bucket word with no colon is an ordinary fact"
        (match (script "rule simp").node with
         | Call (_, [Name (id, _)]) -> Ident.to_string id = "simp"
         | _ -> false);
      check "a polarity word with no colon is an ordinary fact"
        (match (script "exact only").node with
         | Call (_, [Name (id, _)]) -> Ident.to_string id = "only"
         | _ -> false);
      rejected_ending "a bracketed fact list is no longer syntax" ~code:"parse.expected" ~ending:"found “[”" (parse "simp [a, b]");
      check "a section carries the facts a list used to"
        (match (script "simp add: a b").node with
         | Call (_, [Modifier {facts = (x, [y]); _}]) ->
             Ident.to_string x.Fact_expression.name = "a" && Ident.to_string y.Fact_expression.name = "b"
         | _ -> false));

  run "the tree depth limit measures nesting, not rule length" (fun () ->
      let rec steps (script : Proof_script.t) = match script.node with
        | Then (left, right) -> steps left + steps right
        | _ -> 1 in
      check_eq "a long sequence of steps reads" ~show:string_of_int 400
        (steps (script (String.concat "; " (List.init 400 (fun _ -> "truth")))));
      rejected "nesting beyond the limit is a resource diagnostic" ~code:"parse.resource" ~message:"the parse tree nests more than 512 deep, the most the parser reads" (Proof_script.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1
                   (String.concat "" (List.init 600 (fun _ -> "try ")) ^ "truth")))));
  finish ()
