(** The graph of a function given by recursive equations that need not
    terminate: its definition, closure, unfolding and determinism, all
    reconstructed from the one definition at grade I. *)
open Graded
open Check
open Kernel

module Fixture = Fixture.Make (struct let theories = [ "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Data.Boolean.Basic"; "Data.Nat.Equality"; "Foundations.DecidableEquality" ] end)
let theory = Theory.import ~name:(Theory_name.of_string "PartialTest") Fixture.theory []
let theory = fst (Theory.apply theory (Command.Open (Ident.of_string "Arithmetic.Natural.Basic")))
let fact name = List.hd (Theory.fact theory (Ident.of_string name)).theorems

let graph source =
  let presentation = Parser.parse_definition (Theory.syntax theory) ~scope:(Theory.scope theory) source in
  let name = Ident.of_string (Ident.to_string presentation.name ^ ".graph") in
  snd (Theory.run theory (fun environment ->
      let analysis = Well_founded_definition.analyse environment ~tuple:(Theory.tuple theory) presentation in
      let graph = Partial_definition.define_graph environment ~tuple:(Theory.tuple theory) ~fact ~name analysis in
      graph, Environment.syntax environment))

let defined ?(rich = false) source =
  let analyse environment ~tuple =
    if rich then
      let presentation = Parser.parse_function (Theory.syntax theory) ~scope:(Theory.scope theory) source in
      (Match_spec.metadata presentation).name, Well_founded_definition.analyse_match environment ~tuple presentation
    else
      let presentation = Parser.parse_definition (Theory.syntax theory) ~scope:(Theory.scope theory) source in
      presentation.name, Well_founded_definition.analyse environment ~tuple presentation in
  snd (Theory.run theory (fun environment ->
      let tuple = Theory.tuple theory in
      let name, analysis = analyse environment ~tuple in
      let graph = Partial_definition.define_graph environment ~tuple ~fact
          ~name:(Ident.of_string (Ident.to_string name ^ ".graph")) analysis in
      let result = Partial_definition.define_result environment ~tuple ~fact ~name graph analysis in
      result, Environment.syntax environment))

let show syntax theorem = Printer.string_of_term_in (Printer.options syntax) (Theory.scope theory) (conclusion theorem)

let constructive name theorem =
  check (name ^ " is closed and constructive")
    (hypotheses theorem = [] && context theorem = [] && grade theorem = World.intuitionistic)

let laws (graph : Partial_definition.t) =
  [ "intro", graph.intro; "cases", graph.cases; "deterministic", graph.deterministic; "induct", graph.relation_induct ]

let () =
  run "a recursion that never ends has a graph that relates nothing it need not" (fun () ->
      let graph, syntax = graph "def forever : nat → nat where forever n = forever (Suc n)" in
      List.iter (fun (name, theorem) -> constructive name theorem) (laws graph);
      check_eq "its closure reads the call through the graph" ~show:Fun.id
        "∀n r. forever.graph (Suc n) r ⇒ forever.graph n r" (show syntax graph.intro);
      check_eq "it is deterministic" ~show:Fun.id
        "∀n r r'. forever.graph n r ⇒ forever.graph n r' ⇒ r = r'" (show syntax graph.deterministic));
  run "a case analysis of a call's result and constructor patterns" (fun () ->
      let graph, syntax = graph
          "fun twice : nat → nat where twice Zero = Zero | \
           twice (Suc n) = (case twice n of Zero ⇒ Suc Zero | Suc m ⇒ Suc (Suc m))" in
      List.iter (fun (name, theorem) -> constructive name theorem) (laws graph);
      check_eq "the unfolding is an equivalence with the step" ~show:Fun.id
        "∀n r.\n  twice.graph n r ⇔\n    (case n of Zero ⇒ r = Zero\n       | Suc n' ⇒ ∃result.\n                    \
         twice.graph n' result ∧\n                      (case result of Zero ⇒ r = Suc Zero\n                         \
         | Suc m ⇒ r = Suc (Suc m)))"
        (show syntax graph.cases));
  run "a call under a binder is refused" (fun () ->
      refused_with "a call inside an abstraction"
        "partial recursion: a recursive call under a binder has no graph; call the function outside the abstraction"
        (fun () -> ignore (graph "def spread : nat → nat → nat where spread n = (λm. spread m n)")));
  run "a result whose laws cannot be proved declares nothing" (fun () ->
      let presentation = Parser.parse_definition (Theory.syntax theory) ~scope:(Theory.scope theory)
          "def loop : nat → nat where loop n = loop (Suc n)" in
      let name = presentation.name in
      let declared = snd (Theory.run theory (fun environment ->
          let tuple = Theory.tuple theory in
          let analysis = Well_founded_definition.analyse environment ~tuple presentation in
          let graph = Partial_definition.define_graph environment ~tuple ~fact
              ~name:(Ident.of_string (Ident.to_string name ^ ".graph")) analysis in
          (* The prelude's unique choice is withheld, so the result fails
             after its domain is declared. *)
          fails_with "the result is not defined without unique choice" "withheld: Prelude.UniqueChoice.unique_function"
            (fun () -> Partial_definition.define_result environment ~tuple
                ~fact:(fun name -> failwith ("withheld: " ^ name)) ~name graph analysis);
          Syntax.declares_constant (Environment.signature environment) (Ident.to_string name ^ ".terminates"))) in
      check "the domain is rolled back with the result" (not declared));
  let laws (result : Partial_definition.result) =
    ("terminates", result.terminates_definition) :: ("result_graph", result.result_graph)
    :: ("domain_induct", result.domain_induct) :: List.mapi (fun i theorem -> "equation " ^ string_of_int (i + 1), theorem) result.equations in
  let equations source expected =
    let result, syntax = defined source in
    List.iter (fun (name, theorem) -> constructive name theorem) (laws result);
    check_eq "the equations" ~show:(String.concat "\n") expected (List.map (show syntax) result.equations);
    result, syntax in
  run "a recursion that never ends has a result only where it terminates" (fun () ->
      let result, syntax = equations "def forever : nat → nat where forever n = forever (Suc n)"
          [ "∀n t u.\n  forever.argument t = n ⇒\n    forever.argument u = Suc n ⇒ forever.result t = forever.result u" ] in
      check_eq "the domain is where the graph has a result" ~show:Fun.id
        "forever.terminates = (λn. ∃r. forever.graph n r)" (show syntax result.terminates_definition);
      check_eq "the result is the graph's" ~show:Fun.id
        "∀n t r. forever.argument t = n ⇒ (forever.result t = r ⇔ forever.graph n r)" (show syntax result.result_graph));
  run "one equation for each pattern, a call's result analysed by cases" (fun () ->
      ignore (equations
                "fun twice : nat → nat where twice Zero = Zero | \
                 twice (Suc n) = (case twice n of Zero ⇒ Suc Zero | Suc m ⇒ Suc (Suc m))"
                [ "∀t. twice.argument t = Zero ⇒ twice.result t = Zero";
                  "∀n t u.\n  twice.argument t = Suc n ⇒\n    twice.argument u = n ⇒\n      twice.result t =\n        \
                   (case twice.result u of Zero ⇒ Suc Zero | Suc m ⇒ Suc (Suc m))" ]));
  run "a call within a case analysis of a call's result" (fun () ->
      ignore (equations
                "fun walk : nat → nat where walk Zero = Zero | walk (Suc n) = (case walk n of Zero ⇒ Zero | Suc m ⇒ walk m)"
                [ "∀t. walk.argument t = Zero ⇒ walk.result t = Zero";
                  "∀n t u.\n  walk.argument t = Suc n ⇒\n    walk.argument u = n ⇒\n      \
                   (case walk.result u of Zero ⇒ walk.result t = Zero\n         \
                   | Suc m ⇒ ∀u'. walk.argument u' = m ⇒ walk.result t = walk.result u')" ]));
  run "a call on a call's result, under a case analysis of an argument" (fun () ->
      ignore (equations "def nest : nat → nat where nest n = (case n of Zero ⇒ Zero | Suc k ⇒ Suc (nest (nest k)))"
                [ "∀n t.\n  nest.argument t = n ⇒\n    (case n of Zero ⇒ nest.result t = Zero\n       | Suc k ⇒ ∀u.\n                   \
                   nest.argument u = k ⇒\n                     (∀u'.\n                        nest.argument u' = nest.result u ⇒\n                          \
                   nest.result t = Suc (nest.result u')))" ]));
  run "several arguments are a tuple of the comprehension" (fun () ->
      let result, syntax = equations "def search : nat → nat → nat where search a b = (case a of Zero ⇒ b | Suc k ⇒ search k (Suc b))"
          [ "∀a b t.\n  search.argument t = (a, b) ⇒\n    (case a of Zero ⇒ search.result t = b\n       | Suc k ⇒ ∀u.\n                   \
             search.argument u = (k, Suc b) ⇒\n                     search.result t = search.result u)" ] in
      check_eq "the result's graph" ~show:Fun.id
        "∀a b t r.\n  search.argument t = (a, b) ⇒ (search.result t = r ⇔ search.graph a b r)" (show syntax result.result_graph));
  run "a literal pattern's equations are under the guards of its tests" (fun () ->
      let result, syntax = defined ~rich:true "fun hop : nat → nat where hop 3 = Zero | hop n = hop (Suc n)" in
      List.iter (fun (name, theorem) -> constructive name theorem) (laws result);
      check_eq "the literal's equation" ~show:Fun.id
        "∀n t.\n  Foundations.DecidableEquality.equal n 3 = Data.Boolean.Basic.True ⇒\n    hop.argument t = n ⇒ hop.result t = Zero"
        (show syntax (List.hd result.equations)));
  run "induction over the domain reaches the arguments of the calls" (fun () ->
      let forever, syntax = defined "def forever : nat → nat where forever n = forever (Suc n)" in
      check_eq "a call's argument" ~show:Fun.id
        "∀P.\n  (∀n r. P (Suc n) ∧ forever.graph (Suc n) r ⇒ P n) ⇒\n    (∀n. forever.terminates n ⇒ P n)"
        (show syntax forever.domain_induct);
      let search, syntax = defined "def search : nat → nat → nat where search a b = (case a of Zero ⇒ b | Suc k ⇒ search k (Suc b))" in
      check_eq "over several arguments, under a case analysis" ~show:Fun.id
        "∀P.\n  (∀a b r.\n     (case a of Zero ⇒ r = b | Suc k ⇒ P k (Suc b) ∧ search.graph k (Suc b) r) ⇒\n       \
         P a b) ⇒ (∀a b. search.terminates a b ⇒ P a b)"
        (show syntax search.domain_induct));
  run "a partial fun by literal patterns states its equations by its literals" (fun () ->
      let command = Parser.parse_command (Theory.syntax theory) ~scope:(Theory.scope theory)
          "partial fun hop : nat → nat where hop 3 = Zero | hop n = hop (Suc n)" in
      let declared = fst (Theory.apply theory command) in
      let shown theorem = Printer.string_of_term_in (Printer.options (Theory.syntax declared)) (Theory.scope declared)
          (conclusion theorem) in
      check_eq "the literal's equation and the default's" ~show:(String.concat "\n")
        [ "∀t. hop.argument t = 3 ⇒ hop.result t = Zero";
          "∀n t u.\n  n ≠ 3 ⇒\n    hop.argument t = n ⇒ hop.argument u = Suc n ⇒ hop.result t = hop.result u" ]
        (List.map shown (Theory.fact declared (Ident.of_string "PartialTest.hop.equations")).theorems));
  run "a result type with a type variable of no argument has no domain constant" (fun () ->
      refused_with "a result polymorphic beyond the arguments"
        "partial recursion: the result type of spin has a type variable that the type of no argument has, so its domain spin.terminates cannot be a constant"
        (fun () -> ignore (defined "def spin : α → β where spin x = spin x")));
  finish ()
