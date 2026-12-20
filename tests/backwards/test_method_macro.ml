(* Method macros: a proof method declared as a script of other methods.  What
   the library relies on, that a macro runs, is shown by the library; here are
   the protocol, the scoping and the refusals. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic";
     "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Division"] end)

let base = Fixture.theory

let header = {|open Arithmetic.Natural.Basic
open Arithmetic.Natural.Algebra
open Arithmetic.Natural.Comparison
|}

(* The theory [name] over the fixture and the given imports, its body after
   [header]. *)
let check_in ?imports name body = check_document ?imports base ("theory " ^ name ^ " where\n" ^ header ^ body ^ "\n")

let theory_of name ?imports body =
  match check_in ?imports name body with
  | Ok (checked : Theory_document.checked) -> checked.theory
  | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)

let proves name ?imports source = check_ok name (check_in ?imports "Examples" source)

let refuses name ?imports ~code ~message source =
  match check_in ?imports "Examples" source with
  | Error (diagnostic : Diagnostic.t) ->
      check_eq name ~show:Fun.id (code ^ ": " ^ message) ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false

let () =
  run "a bare qualified name is an OCaml method, and any other body a script" (fun () ->
      let node source =
        match parse_theory (Source.make ~uri:"memory:///Forms.grd" ~version:0 ("theory Forms where\n" ^ source)) with
        | Ok document -> (match document.commands with [command] -> Ok command.node | _ -> Error "not one command")
        | Error (diagnostic : Diagnostic.t) -> Error diagnostic.message in
      let form source = match node source with
        | Ok (Theory_syntax.Method _) -> "ocaml"
        | Ok (Macro _) -> "macro"
        | Ok _ -> "other"
        | Error message -> message in
      check_eq "Module.value" ~show:Fun.id "ocaml" (form "method a = Tools.value");
      check_eq "a nested module" ~show:Fun.id "ocaml" (form "method a = Outer.Tools.value");
      check_eq "a method" ~show:Fun.id "macro" (form "method a = ring");
      check_eq "a qualified method in parentheses" ~show:Fun.id "macro" (form "method a = (Tools.value)");
      check_eq "a choice" ~show:Fun.id "macro" (form "method a = Tools.value | ring");
      check_eq "a sequence with sections" ~show:Fun.id "macro" (form "method a = intro; simp add: add_comm");
      check_eq "no body" ~show:Fun.id "expected an OCaml module and exported value, or a script of methods, found the end of the input" (form "method a =");
      check "an unfinished script is a syntax error" (match node "method a = ring |" with Error _ -> true | Ok _ -> false));
  run "the facts chained into a macro reach its first call, and the premises its calls read" (fun () ->
      proves "chained" {|method chained = arith
lemma weaker:
  fixes x y : ℕ
  assumes x < y
    shows x ≤ y
using assms by chained|};
      proves "introduced premises" {|method chained = arith
lemma introduced:
  fixes x y : ℕ
  shows x < y ⇒ x ≤ y
by (intro; chained)|});
  run "a macro is declared in its namespace, and exported like a declaration" (fun () ->
      let library = theory_of "Library" {|method smart = arith | omega|} in
      proves "used where its theory is opened" ~imports:[library] {|open Library
lemma first:
  fixes x : ℕ
  shows x < x + 1
by smart|};
      proves "and by its canonical name" ~imports:[library] {|lemma first:
  fixes x : ℕ
  shows x < x + 1
by Library.smart|};
      refuses "not without it" ~code:"proof.unknown_method" ~message:"unknown proof method smart" {|lemma first:
  fixes x : ℕ
  shows x < x + 1
by smart|};
      let reexport = theory_of "Reexport" ~imports:[library] {|open Library|} in
      check "the theory that imports a macro's theory has it"
        (List.exists (fun name -> Ident.to_string name = "Library.smart") (Theory.macro_names reexport));
      check "and the macro is that theory's" (Option.is_some (Theory.find_macro reexport (Ident.of_string "Library.smart")));
      check "a theory without it has none" (Theory.macro_names base = []));
  run "the names in a macro are those of the theory that declares it" (fun () ->
      (* [zero_fact] is the library's; a premise of the calling proof with the
         same label is not what the macro cites. *)
      let library = theory_of "Library" {|lemma zero_fact:
  shows (0 : ℕ) + 0 = 0
by simp
method closes = exact zero_fact|} in
      proves "a label of the calling proof does not capture a fact of the macro" ~imports:[library] {|open Library
lemma captured:
  fixes p : prop
  assumes zero_fact: p
    shows (0 : ℕ) + 0 = 0
by closes|});
  run "a simplification procedure a macro cites is its own theory's" (fun () ->
      (* [colour.distinct] is a procedure the enumeration registers in
         [Colours]. The caller imports only [Library], whose macro cites it,
         so the caller's own simpset does not have it: the macro brings it in
         from the theory that declares the macro. *)
      let colours = theory_of "Colours" {|data colour = Red | Green
def red : colour → prop where
  red c = (c = Red)
def leaf : colour where
  leaf = Green|} in
      let library = theory_of "Library" ~imports:[colours] {|open Colours
method decide = simp add: red.def leaf.def colour.distinct|} in
      proves "the procedure is cited where the macro is declared" ~imports:[library] {|open Library
lemma leaf_not_red:
  shows ¬ Colours.red Colours.leaf
by decide|});
  run "a macro that computes uses the equations of the constants it meets" (fun () ->
      (* The caller imports [Library] and the colours of its goal, not
         [Swaps], whose [swap] the computation meets inside
         [twice_swapped]: its equations belong to it wherever it is met. *)
      let colours = theory_of "Colours" {|data colour = Red | Green|} in
      let swaps = theory_of "Swaps" ~imports:[colours] {|open Colours
fun swap : colour → colour where
  swap Red = Green |
  swap Green = Red|} in
      let library = theory_of "Library" ~imports:[colours; swaps] {|open Colours
open Swaps
def twice_swapped : colour → colour where
  twice_swapped c = swap (swap c)
method decide = compute|} in
      proves "the macro computes from the caller" ~imports:[colours; library] {|open Colours
open Library
lemma back:
  shows twice_swapped Red = Red
by decide|});
  run "a macro's script is read before it is declared" (fun () ->
      refuses "an unknown method" ~code:"proof.unknown_method" ~message:"unknown proof method nothing_here" {|method broken = arith | nothing_here|};
      refuses "a macro cannot call itself" ~code:"proof.unknown_method"
        ~message:"the method loop is not declared until its script ends, so it cannot call itself" {|method loop = loop | arith|};
      refuses "an unknown fact in a section" ~code:"fact.unknown" ~message:"unknown fact no_such_fact" {|method broken = simp only: no_such_fact|};
      refuses "an unknown rule" ~code:"fact.unknown" ~message:"unknown fact no_such_rule" {|method broken = rule no_such_rule|};
      refuses "a built-in method is not replaced" ~code:"declaration.failed" ~message:"simp is a built-in proof method" {|method simp = arith|};
      refuses "nor is a macro declared twice" ~code:"declaration.failed" ~message:"proof method Examples.smart is already declared"
        {|method smart = arith
method smart = omega|};
      refuses "a macro that is not yet declared" ~code:"proof.unknown_method" ~message:"unknown proof method later"
        {|method early = later
method later = arith|});
  run "a macro takes no arguments, only options for its calls" (fun () ->
      let refusal = "a method macro takes no arguments, only options such as (work n), which it passes to the calls of its script" in
      refuses "one is refused where it is called" ~code:"proof.argument" ~message:refusal {|method smart = arith
lemma first:
  fixes x : ℕ
  shows x < x + 1
by (smart (extra))|};
      refuses "so is a fact" ~code:"proof.argument" ~message:refusal {|method smart = arith
lemma first:
  fixes x : ℕ
  shows x < x + 1
by (smart add_comm)|};
      proves "an option reaches the script's call" {|method simplest = simp
lemma first:
  fixes x : ℕ
  shows x + 0 = x
by (simplest (work 100000))|};
      refuses "and is read as that call reads it" ~code:"proof.argument" ~message:"work must be positive" {|method simplest = simp
lemma first:
  fixes x : ℕ
  shows x + 0 = x
by (simplest (work 0))|});
  run "nested fact transformations obey the macro's declaration scope" (fun () ->
      let facts = {|lemma identity: shows ∀p : prop. p ⇒ p by (intro; assumption)
lemma known: shows ⊤ by truth
|} in
      List.iter (fun expression ->
          refuses expression ~code:"proof.macro_literal"
            ~message:"a method macro cannot cite a fact by its statement: ‹…› names a fact of the calling proof, which the macro cannot see"
            (facts ^ "method captures = exact " ^ expression))
        ["identity[OF ‹(p:prop)›]";
         "identity[OF identity[OF ‹(p:prop)›]]";
         "known[simplified ‹⊤›]";
         "identity[OF known[simplified ‹⊤›]]"];
      List.iter (fun expression ->
          refuses expression ~code:"fact.unknown" ~message:"unknown fact missing"
            (facts ^ "method captures = exact " ^ expression))
        ["identity[OF missing]"; "known[simplified missing]";
         "identity[OF known[simplified missing]]"];
      proves "nested theory facts still instantiate and simplify" (facts ^ {|
method closes = exact identity[OF identity[OF known[simplified known]]]
lemma result: shows ⊤ by closes|}));
  run "a hygienic macro cannot look up a caller's fact literal during execution" (fun () ->
      (* The low-level declaration API deliberately leaves script validation
         to its caller; execution still must not recover the caller's facts. *)
      let theory = theory_of "Library" {|lemma identity: shows ∀p : prop. p ⇒ p by (intro; assumption)|} in
      let theory = Theory.define_macro theory (Ident.of_string "Library.captures")
          (script "exact identity[OF ‹⊤›]") in
      let goal = {(Tactics.mk_goal ~bound:World.choice Syntax.truth_term) with asl = ["held", Conversion.assumption Syntax.truth_term]} in
      rejected "literal lookup is unavailable" ~code:"fact.unknown"
        ~message:"no fact in scope states this proposition"
        (Proof_method.prove theory goal (script "captures")));
  run "macro calls share one invocation's method step allowance" (fun () ->
      let theory = theory_of "Budget" {|method leaf = try refl
method closes = truth
method nested = closes|} in
      let prove limit text = Proof_method.prove ~max_steps:limit theory
          (Tactics.mk_goal ~bound:World.choice Syntax.truth_term) (script text) in
      List.iter (fun (limit, text) ->
          rejected text ~code:"proof.resource" ~message:"proof method step limit exceeded"
            (prove limit text))
        [1, "nested"; 4, "leaf; leaf; truth";
         2, "nested | truth"; 2, "try nested; truth"; 2, "repeat leaf; truth"];
      List.iter (fun (limit, text) ->
          let theorem = prove limit text |> success in
          check text (closed_constructive theorem))
        [3, "nested"; 5, "leaf; leaf; truth"; 3, "repeat leaf; truth"];
      match prove 1 "nested" with
      | Error diagnostic ->
          check_eq "exhaustion is located at the caller" ~show:Fun.id "nested" (Source.slice diagnostic.primary);
          check "the macro's definition remains related provenance"
            (List.exists (fun (related : Diagnostic.related) -> Source.slice related.range = "closes") diagnostic.related)
      | Ok _ -> check "a nested macro exceeds one step" false);
  run "a failed macro reports each of its alternatives" (fun () ->
      match check_in "Examples" {|method hopeful = arith | omega | (simp; arith)
lemma wrong:
  fixes x y : ℕ
  shows x + y = y
by hopeful|} with
      | Ok _ -> check "a wrong claim (accepted)" false
      | Error (diagnostic : Diagnostic.t) ->
          check_eq "the method's failure" ~show:Fun.id "proof.failed: no alternative of the method hopeful applies"
            ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
          check_eq "one cause for each alternative" ~show:string_of_int 3 (List.length diagnostic.causes);
          List.iter2 (fun prefix (cause : Diagnostic.t) ->
              check (prefix ^ " is the reason of its alternative: " ^ cause.message) (String.starts_with ~prefix cause.message))
            ["arith"; "omega"] (List.filteri (fun index _ -> index < 2) diagnostic.causes));
  run "a macro is documented and listed like a declaration" (fun () ->
      let library = theory_of "Library" {|/// Proves the linear goals that arith or omega proves.
method smart = arith | omega|} in
      let entity = Documentation.{kind = Method; name = Ident.of_string "Library.smart"} in
      check "its documentation is kept" (Option.is_some (Theory.documentation library entity));
      check "and it resolves as a method"
        (Theory.resolve_entities library (Some Method) (Ident.of_string "Library.smart") = [entity]));
  finish ()
