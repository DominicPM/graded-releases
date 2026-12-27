(* Parsing, type inference, and printing round trips. *)

open Graded
open Kernel
open Syntax
open Parser
open Check

module Fixture = Fixture.Make (struct let theories = ["Prelude.Prelude"] end)
open Fixture

(* Products and their notation are the prelude's, opened in every theory. *)
let product_scope = Theory.scope theory

let roundtrip source =
  let context = Environment.syntax environment in
  let term = Parser.parse_term context source in
  List.iter (fun unicode ->
      let options = {(Printer.options context) with unicode; print_types = true} in
      let printed = Printer.Round_trip.string_of_term options term in
      let back = Parser.parse_term context printed in
      check ("round trip: " ^ source ^ " ~> " ^ printed) (alpha_equal term back)) [true; false]

let () =
  run "a deeply nested term is read or refused for its size, never overflowing" (fun () ->
      let context = Environment.syntax environment in
      let read text = Parser.parse_term_range context (Source.whole (Source.make ~uri:"memory:///deep" ~version:0 text)) in
      (* The number of applications along the arguments, or of abstractions
         along the bodies, above the variable named [name] that ends the
         spine; [None] if something else ends it. *)
      let rec spine next count term = match next term with
        | Some inner -> spine next (count + 1) inner
        | None -> (match term with Kernel.Variable var -> Some (count, var.var_name) | _ -> None) in
      let argument = function Kernel.Application (_, argument, _) -> Some argument | _ -> None
      and body = function Kernel.Abstraction (_, body, _) -> Some body | _ -> None
      and none _ = None in
      List.iter (fun depth ->
          let groups = String.make depth '(' ^ "x" ^ String.make depth ')' in
          let applications = String.concat "" (List.init depth (fun _ -> "f (")) ^ "x" ^ String.make depth ')' in
          let abstractions = String.concat "" (List.init depth (fun index -> Printf.sprintf "λx%d. " index)) ^ "x0" in
          List.iter (fun (what, text, next, expected) ->
              let what = Printf.sprintf "%s, %d deep" what depth in
              match read text with
              | Ok term ->
                  check_eq (what ^ ": read as written") ~show:(function
                      | Some (count, name) -> Printf.sprintf "%d above %s" count name | None -> "another shape")
                    (Some expected) (spine next 0 term)
              | Error diagnostic ->
                  check_eq (what ^ ": refused for its size") ~show:Fun.id "parse.resource"
                    (Diagnostic.code_name diagnostic.code)
              | exception Stack_overflow -> check (what ^ ": overflowed") false)
            ["parentheses", groups, none, (0, "x"); "applications", applications, argument, (depth, "x");
             "abstractions", abstractions, body, (depth, "x0")])
        [100; 2_000; 20_000]);
  run "a long right-associated chain reads within the base allowance" (fun () ->
      (* Every suffix of a conjunction is complete at each conjunct, but
         only the whole is read, so the chart grows with the chain's length,
         not its square. *)
      let atoms = List.init 1000 (fun index -> make_variable (Printf.sprintf "p%d" index, prop_type)) in
      let text = String.concat " ∧ " (List.init 1000 (Printf.sprintf "p%d")) in
      let expected = List.fold_right (fun left right -> make_conjunction (left, right))
          (List.filteri (fun index _ -> index < 999) atoms) (List.nth atoms 999) in
      check "a thousand conjuncts nest to the right"
        (alpha_equal expected (parse_term (Environment.syntax environment) text)));
  run "a chain longer than the old ceiling reads in allowances that grow with it" (fun () ->
      let count = 20_000 in
      let atoms = List.init count (fun index -> make_variable (Printf.sprintf "p%d" index, prop_type)) in
      let text = String.concat " ∧ " (List.init count (Printf.sprintf "p%d")) in
      let expected = List.fold_right (fun left right -> make_conjunction (left, right))
          (List.filteri (fun index _ -> index < count - 1) atoms) (List.nth atoms (count - 1)) in
      check "forty thousand tokens nest to the right"
        (alpha_equal expected (parse_term (Environment.syntax environment) text)));
  run "types" (fun () ->
      check "function types" (equal_type (parse_type (Environment.syntax environment) "α -> prop -> β") (make_function_type (alpha_type, make_function_type (prop_type, beta_type))));
      check "bare type variables" (equal_type (parse_type (Environment.syntax environment) "α -> α") (make_function_type (alpha_type, alpha_type)));
      check "nat" (equal_type (parse_type (Environment.syntax environment) "nat") nat_type);
      check "constructors come before their arguments"
        (equal_type (parse_type (Environment.syntax environment) ~scope:product_scope "Prelude.Product.product α β") Product_representation.prod_ty
         && equal_type (parse_type (Environment.syntax environment) ~scope:product_scope "α × β") Product_representation.prod_ty);
      check "products are infix"
        ((Printer.string_of_type_in (Printer.options (Environment.syntax environment))) product_scope (parse_type (Environment.syntax environment) ~scope:product_scope "(α → β) × γ") = "(α → β) × γ");
      check "application binds tighter than the arrow"
        ((Printer.string_of_type_in (Printer.options (Environment.syntax environment))) product_scope (parse_type (Environment.syntax environment) ~scope:product_scope "Prelude.Product.product α β → γ") = "α × β → γ");
      refused_at "too few arguments" ~at:"1:1" "type constructor Prelude.Product.product expects 2 arguments, got 1 [elaboration.type]" (fun () -> parse_type (Environment.syntax environment) "Prelude.Product.product α"));
  run "terms" (fun () ->
      let p = make_variable ("p", prop_type) and q = make_variable ("q", prop_type) in
      check "precedence" (alpha_equal (parse_term (Environment.syntax environment) "p /\\ q ==> p \\/ q") (make_implication (make_conjunction (p, q), make_disjunction (p, q))));
      check "negation binds tightly" (alpha_equal (parse_term (Environment.syntax environment) "~p /\\ q") (make_conjunction (make_negation p, q)));
      check "iff is equality at prop" (alpha_equal (parse_term (Environment.syntax environment) "p <=> q") (make_equation (p, q)));
      check "right associativity" (alpha_equal (parse_term (Environment.syntax environment) "p ==> q ==> p") (make_implication (p, make_implication (q, p))));
      let x = make_variable ("x", alpha_type) and pa = make_variable ("P", make_function_type (alpha_type, prop_type)) in
      check "typed binder"
        (alpha_equal (parse_term (Environment.syntax environment) "!x:α. P x ==> P x") (make_forall (x, make_implication (make_application (pa, x), make_application (pa, x)))));
      check "binder on the right of an infix"
        (alpha_equal (parse_term (Environment.syntax environment) "q /\\ !x:α. P x") (make_conjunction (q, make_forall (x, make_application (pa, x)))));
      check "constants" (alpha_equal (parse_term (Environment.syntax environment) "Suc Zero = Suc Zero") (make_equation (make_successor zero_term, make_successor zero_term)));
      check "operator constants" (alpha_equal (parse_term (Environment.syntax environment) "(/\\) p q") (make_conjunction (p, q)));
      refused_at "equivalence as an operator still requires propositions" ~at:"1:7" "cannot unify prop with nat [elaboration.application]" (fun () ->
          parse_term (Environment.syntax environment) "(<=>) Zero Zero");
      let fx = parse_term (Environment.syntax environment) "f x = x" in
      check "free variables share a type" (equal_type (type_of (operand fx)) (type_of (operand (left_side fx))));
      refused_at "ill-typed" ~at:"1:6" "cannot unify prop with nat [elaboration.application]" (fun () -> parse_term (Environment.syntax environment) "p /\\ Zero");
      refused_at "not a proposition" ~at:"1:1" "cannot unify nat with prop [elaboration.failed]" (fun () -> parse_prop (Environment.syntax environment) "Zero"));
  run "theorems print their sequent without stray separators" (fun () ->
      let show = Printer.Round_trip.string_of_thm (Printer.options Logical_syntax.initial) in
      let p = make_variable ("p", prop_type) in
      check_eq "no hypotheses" ~show:Fun.id "; ⊢ ⊤ ⇔ ⊤ @ I" (show (Conversion.reflexive truth_term));
      check_eq "one hypothesis" ~show:Fun.id "p:prop; p ⊢ p @ I" (show (Conversion.assumption p));
      (* Two variables named x, one in each hypothesis: printed apart, each
         hypothesis would read x = x, and the sequent would not say which. *)
      let natural = make_variable ("x", nat_type) and proposition = make_variable ("x", prop_type) in
      let context = [natural; proposition] in
      let sequent = deduction_antisymmetry (assume ~context:(Context.of_terms context) (make_equation (natural, natural)))
          (assume ~context:(Context.of_terms context) (make_equation (proposition, proposition))) in
      check_eq "same-named variables are told apart across the sequent" ~show:Fun.id
        "x:nat,\n  x:prop;\n  @v(\"x\", nat) = @v(\"x\", nat),\n  @v(\"x\", prop) ⇔ @v(\"x\", prop)\n  ⊢ @v(\"x\", nat) = @v(\"x\", nat) ⇔ @v(\"x\", prop) ⇔ @v(\"x\", prop)\n  @ I"
        (show sequent));
  run "round trips" (fun () ->
      List.iter roundtrip
        [ "!p q. p /\\ q ==> q /\\ p";
          "\\x:α. \\y:β. x = x";
          "?!n. n = Zero";
          "~~p \\/ ~p";
          "(!x:α. P x) ==> (?x. P x) ==> true";
          "(\\x:prop. x) true <=> true";
          "f (g x) (\\y:α. y) = f (g x) (\\z:α. z)";
          "~(x = Suc Zero) /\\ ~~(p <=> q)" ]);
  run "subscripted names print exactly and are renamed apart with primes" (fun () ->
      let syntax = Environment.syntax environment in
      let options = Printer.options syntax in
      List.iter (fun text ->
          let term = Parser.parse_term syntax text in
          check_eq ("prints as written: " ^ text) ~show:Fun.id text (Printer.string_of_term options term);
          roundtrip text)
        ["∀N₁. N₁ = N₁"; "λ(x₀ : nat). f x₀ y₁₂"; "∃a₁'. a₁' = b₉"];
      let bound = make_variable ("N₁", nat_type) and free = make_variable ("N₁", prop_type) in
      let capturing = make_abstraction (bound, make_conjunction (make_equation (bound, bound), free)) in
      let printed = Printer.string_of_term options capturing in
      check_eq "the binder is renamed with a prime" ~show:Fun.id "λ(N₁' : nat). N₁' = N₁' ∧ N₁" printed;
      check "and reads back" (alpha_equal capturing (Parser.parse_term syntax printed)));
  run "random terms print and read back" (fun () ->
      let state = random_state [| 2026; 9; 24; 1 |] in
      let terms = List.init 300 (fun _ ->
          let ty = Random_terms.pick state [ prop_type; Random_terms.fun_ty Random_terms.alpha prop_type; Random_terms.alpha ] in
          Random_terms.term state (1 + Random.State.int state 4) ty) in
      let failures = ref [] in
      List.iter (fun (label, context) ->
          List.iter (fun (mode, options) ->
              List.iter (fun tm ->
                  let printed = Printer.Round_trip.string_of_term options tm in
                  let back = match
                      if type_equal (type_of tm) prop_type then parse_prop context printed
                      else parse_term context ~expected:(type_of tm) printed with
                    | back -> Some back
                    | exception Failure _ -> None in
                  if not (Option.fold ~none:false ~some:(alpha_equal tm) back) then
                    failures := Printf.sprintf "%s, %s: %s printed as %s" label mode (Random_terms.show tm) printed :: !failures)
                terms)
            [ "unicode", Printer.options context; "ascii", { (Printer.options context) with unicode = false };
              "explicit", { (Printer.options context) with print_types = true } ])
        [ "initial", Logical_syntax.initial; "library", Environment.syntax environment ];
      check_eq "every display reads back to an alpha-equivalent term" ~show:(String.concat "\n    ") [] (List.rev !failures));
  run "printing" (fun () ->
      let tm = parse_term (Environment.syntax environment) "!x y. P x y ==> Q y" in
      check "unicode by default" ((Printer.string_of_term (Printer.options (Environment.syntax environment))) tm = "\u{2200}x y. P x y \u{21D2} Q y");
      check "ascii on request" (Printer.string_of_term { (Printer.options (Environment.syntax environment)) with unicode = false } tm = "!x y. P x y ==> Q y");
      check "inequality" ((Printer.string_of_term (Printer.options (Environment.syntax environment))) (parse_term (Environment.syntax environment) "~(Zero = Suc Zero)") = "Zero \u{2260} Suc Zero");
      check "negated equivalence stays a negation" ((Printer.string_of_term (Printer.options (Environment.syntax environment))) (parse_term (Environment.syntax environment) "~(p <=> q)") = "\u{00AC}(p \u{21D4} q)");
      let long = parse_term (Environment.syntax environment)
          (String.concat " /\\ " (List.init 24 (fun index -> "p" ^ string_of_int index))) in
      let ordinary = Printer.string_of_term (Printer.options (Environment.syntax environment)) long in
      let responsive = Printer.string_of_term {(Printer.options (Environment.syntax environment)) with margin = 1_000_000} long in
      check "the standard margin wraps long displays" (String.contains ordinary '\n');
      check "a client may defer wrapping to its own width" (not (String.contains responsive '\n')));
  run "dictionary resolution reports a registry the signature contradicts" (fun () ->
      let syntax = Environment.syntax environment in
      let preorder = Ident.of_string "Prelude.Order.preorder" in
      let target = Kernel.make_type syntax.signature ("Prelude.Order.preorder", [prop_type]) in
      let ghost = {Class_registry.name = Ident.of_string "Ghost.preorder_prop"; type_class = preorder;
                   head = Some "prop"; ty = target; unfoldings = []} in
      let syntax = {syntax with classes = Class_registry.register_instance syntax.classes ghost} in
      check "a missing instance constant is an Error, not an exception"
        (match Dictionary.resolve syntax ~scope:[] target with
         | Error message -> String.starts_with ~prefix:"cannot resolve a dictionary for Prelude.Order.preorder prop" message
         | Ok _ -> false);
      let signature = Check.empty_type syntax.signature ("not an identifier", 1) in
      let odd = Kernel.make_type signature ("not an identifier", [prop_type]) in
      check "a kernel name outside the surface language is no class"
        (Dictionary.class_of {syntax with signature} odd = None));
  run "constructor arity resolves syntactic binder ambiguity" (fun () ->
      let source = Source.make ~uri:"file:///Types.grd" ~version:9 "prefix !x : nat y. x = y" in
      let range = Source.range source 7 (String.length (Source.text source)) in
      let trees = match Math_syntax.parse (Environment.syntax environment).notation Math_syntax.Term range with
        | Ok trees -> trees | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      check "grammar retains the alternative type-application reading" (List.length trees > 1);
      check "syntax retains the supplied document and offset" (List.for_all (function
          | Math_syntax.Term_tree tree -> tree.range.source == source && tree.range.start = 7
          | _ -> false) trees);
      let x = make_variable ("x", nat_type) and y = make_variable ("y", nat_type) in
      check "elaboration selects the arity-correct binder reading"
        (alpha_equal (parse_prop (Environment.syntax environment) (Source.slice range))
          (make_forall (x, make_forall (y, make_equation (x, y))))));
  run "the logical symbols cannot be rebound by a namespace" (fun () ->
      let within declaration =
        let t = fst (Theory.execute (Theory.import ~name:(Theory_name.of_string "V.Reads") Fixture.theory []) "namespace Foo where") in
        fst (Theory.execute t declaration) in

      let local = within "def T : prop where T = ⊥" in
      let local = fst (Theory.execute local "def F : prop where F = ⊤") in
      let parse = Theory.parse_term local in
      check "T is an ordinary definition name" (alpha_equal (parse "T") (parse "V.Reads.Foo.T"));
      check "F is an ordinary definition name" (alpha_equal (parse "F") (parse "V.Reads.Foo.F"));
      check "neither single-letter definition is a truth value"
        (not (alpha_equal (parse "T") truth_term) && not (alpha_equal (parse "F") falsity_term));
      check "⊤ is the kernel's truth inside Foo" (alpha_equal (parse "⊤") truth_term);
      check "true is the ASCII truth notation" (alpha_equal (parse "true") truth_term);
      check "false is the ASCII falsity notation" (alpha_equal (parse "false") falsity_term);
      List.iter (fun name ->
          let variable = make_variable (name, nat_type) in
          check ("single-letter binder is available: " ^ name)
            (alpha_equal (parse ("λ" ^ name ^ ":nat. " ^ name)) (make_abstraction (variable, variable)))) ["T"; "F"];
      check "a binder cannot capture the symbol" (alpha_equal (parse "λx:nat. ⊤") (make_abstraction (make_variable ("x", nat_type), truth_term)));
      check "¬⊥ negates the kernel's falsity" (alpha_equal (parse "¬⊥") (make_negation falsity_term));
      check "the other logical symbols keep their meaning"
        (alpha_equal (parse "∀p. ∃q. ∃!r. (λs. ¬s) p ⇒ q ∧ r ∨ p ⇔ q")
           (Parser.parse_term (Environment.syntax environment) "!p. ?q. ?!r. (\\s. ~s) p ==> q /\\ r \\/ p <=> q"));
      let scope = Theory.scope local and syntax = Theory.syntax local in
      List.iter (fun unicode ->
          let options = {(Printer.options syntax) with unicode} in
          List.iter (fun term ->
              let printed = Printer.Round_trip.string_of_term_in options scope term in
              check ("printed within Foo reads back: " ^ printed) (alpha_equal term (parse printed)))
            [truth_term; falsity_term; make_conjunction (truth_term, make_negation falsity_term)])
        [true; false];
      check_eq "the kernel truth prints as its symbol" ~show:Fun.id "p ⇔ ⊤"
        (Printer.Round_trip.string_of_term_in (Printer.options syntax) scope (make_equation (pv, truth_term)));
      check_eq "and as its ASCII name" ~show:Fun.id "p <=> true"
        (Printer.Round_trip.string_of_term_in {(Printer.options syntax) with unicode = false} scope (make_equation (pv, truth_term))));
  run "every printed term reads back" (fun () ->
      let t = fst (Theory.execute Fixture.theory "def f : nat → nat where f n = n") in
      let t = fst (Theory.execute t "def x : nat where x = Zero") in
      let syntax = Theory.syntax t and scope = Theory.scope t in
      let reads_back ?(fixed = []) options term =
        let printed = Printer.Round_trip.string_of_term_in {options with Printer.fixed} scope term in
        check ("reads back: " ^ printed) (alpha_equal term (Parser.parse_term syntax ~scope ~fixed printed));
        printed in
      let f = make_variable ("f", make_function_type (nat_type, nat_type)) in
      let quantified = Parser.parse_prop syntax ~scope "∀f:nat→nat. f Zero = f Zero" in
      let specialised = conclusion (Logic.specialise_all (Conversion.assumption quantified)) in
      List.iter (fun notation ->
          List.iter (fun unicode ->
              let options = {(Printer.options {syntax with notation}) with unicode} in
              let printed = reads_back options specialised in
              check ("a free variable named after a constant is explicit: " ^ printed) (contains printed "@v(\"f\"");
              check_eq ("a fixed one is written by name, unicode " ^ string_of_bool unicode) ~show:Fun.id "f Zero = f Zero"
                (reads_back ~fixed:[f] options specialised)) [true; false])
        [Logical_syntax.initial.notation; syntax.notation];
      let options = Printer.options syntax in
      let constant_x = Parser.parse_term syntax ~scope "x" in
      let bound_x = make_variable ("x", nat_type) in
      let capturing = make_abstraction (bound_x, make_equation (bound_x, constant_x)) in
      check "a constant a binder shares a name with is qualified"
        (not (contains (reads_back options capturing) "@"));
      let truth_binder = make_variable ("true", prop_type) in
      check "a binder named like the ASCII truth value is renamed"
        (contains (reads_back {options with unicode = false} (make_abstraction (truth_binder, make_conjunction (truth_binder, make_conjunction (truth_binder, truth_term))))) "x'");
      (* A notation's binder sharing its name with a fixed variable of another
         type is renamed clear of every name in sight, as any binder is. *)
      let fixed_v = make_variable ("V", nat_type) and fixed_v' = make_variable ("V'", nat_type) and bound_v = make_variable ("V", prop_type) in
      let shadowing = make_exists (bound_v, make_conjunction (bound_v, make_equation (fixed_v, zero_term))) in
      List.iter (fun (fixed, binder) ->
          let printed = reads_back ~fixed options shadowing in
          check ("a notation binder clashing with a free variable of another type is renamed: " ^ printed)
            (not (contains printed "@v(") && contains printed (Printf.sprintf "∃%s. %s ∧ V = " binder binder)))
        [[fixed_v; fixed_v'], "V''"; [], "V'"];
      let other = make_variable ("y", prop_type) and y = make_variable ("y", nat_type) in
      ignore (reads_back options (make_abstraction (y, make_equation (y, y) |> fun body -> make_conjunction (body, make_equation (other, other)))));
      List.iter (fun name -> ignore (reads_back options (make_variable (name, prop_type)))) ["where"; "α"; "T"; "F"; "true"; "false"; "x"; "two words"];
      ignore (reads_back options (make_conjunction (make_variable ("p", prop_type), make_variable ("p", make_function_type (nat_type, prop_type)) |> fun q -> make_application (q, zero_term))));
      invalid_with "pp_var rejects a term that is not a variable" "Printer.pp_var: not a variable"
        (fun () -> Printer.to_string (Printer.Round_trip.pp_var options) zero_term);
      (* A suppressed dictionary is resolved by the reader over the binders and
         the free variables it can see, and the printer asks the same. *)
      let order = Namespace.open_namespace (Ident.of_string "Prelude.Order") Namespace.empty in
      let d = make_variable ("d", Kernel.make_type syntax.signature ("Prelude.Order.preorder", [alpha_type])) in
      let method_ = Parser.parse_term syntax ~scope:order ~fixed:[d] "le (a:α) b" in
      let printed fixed = Printer.Round_trip.string_of_term_in {options with fixed} order method_ in
      check_eq "a fixed dictionary is suppressed" ~show:Fun.id "a ≤ b" (printed [d]);
      check "a free one the reader cannot see is written"
        (alpha_equal method_ (Parser.parse_term syntax ~scope:order (printed [])));
      let bound = make_abstraction (d, method_) in
      let printed = Printer.Round_trip.string_of_term_in options order bound in
      check ("a bound one is suppressed under its binder: " ^ printed)
        (not (contains printed "@") && alpha_equal bound (Parser.parse_term syntax ~scope:order printed)));
  run "explicit named constants expose dictionary arguments without quoted syntax" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = Namespace.empty |> Namespace.open_namespace (Ident.of_string "Prelude.Order")
          |> Namespace.alias "Order" (Ident.of_string "Prelude.Order") in
      let read = Parser.parse_term ~scope syntax in
      let raw = read "(@Order.le : preorder α → α → α → prop)" in
      check "the raw name denotes the whole method constant" (match raw with Constant (symbol, _) -> symbol.name = "Prelude.Order.le" | _ -> false);
      check "explicit and inferred dictionary applications agree"
        (alpha_equal (read "λ(d : preorder α). @le d (x : α) x") (read "λ(d : preorder α). le (x : α) x"));
      let shown = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope raw in
      check ("an unapplied method has a readable named display: " ^ shown)
        (contains shown "@" && not (contains shown "@c(") && alpha_equal raw (read shown));
      let human = Printer.string_of_term_in (Printer.options syntax) scope raw in
      check ("an unapplied method has a faithful human display: " ^ human)
        (not (contains human "[display preview:") && contains human "@"
         && not (contains human "@c(") && alpha_equal raw (read human));
      let routes = read "∀(d : order α) (e : order α). @Order.order.super_preorder d = @Order.order.super_preorder e" in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope routes in
      check ("independent superclass dictionaries remain explicit: " ^ shown)
        (not (contains shown "[display preview:") && contains shown "@"
         && not (contains shown "@c(") && alpha_equal routes (read shown));
      let annotated, occurrences = Printer.annotated_term_in (Printer.options syntax) scope routes in
      check "explicit human dictionary projections retain faithful declaration links"
        (alpha_equal routes (read annotated)
         && List.exists (fun (occurrence : Parser.occurrence) ->
              match occurrence.kind with
              | Parser.Constant "Prelude.Order.order.super_preorder" -> true
              | _ -> false) occurrences);
      refused_at "a missing raw constant is rejected rather than introduced as a variable" ~at:"1:1" "no constant named does_not_exist [elaboration.failed]"
        (fun () -> read "@does_not_exist"));
  run "when every reading fails, the most specific failure is reported" (fun () ->
      (* One reading is an abstraction that is not a proposition, which only
         the whole fragment can say; the other annotates x with nat applied
         to y, which its type names precisely. *)
      let source = Source.make ~uri:"file:///Readings.grd" ~version:1 "\\x : nat y. x" in
      match Parser.parse_prop_range (Environment.syntax environment) (Source.whole source) with
      | Ok _ -> check "both readings are rejected" false
      | Error diagnostic ->
          check_eq "the specific type error is chosen" ~show:Fun.id
            "type constructor nat expects 0 arguments, got 1" diagnostic.message;
          check_eq "at the type it concerns" ~show:Fun.id "nat y" (Source.slice diagnostic.primary);
          check "the generic failure survives as a cause"
            (List.exists (fun (cause : Diagnostic.t) -> cause.code = Diagnostic.Elaboration_failed) diagnostic.causes));
  run "type errors write types as the printer does" (fun () ->
      let source = Source.make ~uri:"file:///Mismatch.grd" ~version:1 "(f : (α → β) × γ → prop) (x : nat → prop)" in
      match Parser.parse_term_range (Environment.syntax environment) ~scope:product_scope (Source.whole source) with
      | Ok _ -> check "the application is rejected" false
      | Error diagnostic ->
          check_eq "in the message" ~show:Fun.id
            "cannot unify (α → β) × γ with ℕ → prop" diagnostic.message;
          check "in the expected and actual types" (List.exists (function
              | Diagnostic.Expected_actual {expected; actual} -> expected = "(α → β) × γ" && actual = "ℕ → prop"
              | _ -> false) diagnostic.details));
  run "a refused application names a function constant standing where a value was meant" (fun () ->
      (* A name no variable binds is the library constant it spells, so a
         free variable called [remainder] is a function. *)
      let source = Source.make ~uri:"file:///Constant.grd" ~version:1 "remainder = (x : nat)" in
      match Parser.parse_prop_range (Environment.syntax environment) ~scope:product_scope (Source.whole source) with
      | Ok _ -> check "the equation is rejected" false
      | Error (diagnostic : Diagnostic.t) ->
          check "the diagnostic says the name is a function constant, not a variable"
            (List.exists (function
                | Diagnostic.Explanation text -> contains text "“remainder” here is the function constant" && contains text "not a variable"
                | _ -> false) diagnostic.details));
  run "an annotation covers the whole group of names it ends" (fun () ->
      let parse = parse_term (Environment.syntax environment) in
      check "each name of a group has the annotated type"
        (alpha_equal (parse "∀a b : nat. a = b") (parse "∀(a : nat) (b : nat). a = b"));
      check "a parenthesised binder and an earlier bare name are outside the group"
        (alpha_equal (parse "∀a (b : α) c d : prop. a = Zero ∧ b = b ∧ c = c ∧ d = d")
           (parse "∀(a : nat) (b : α) (c : prop) (d : prop). a = Zero ∧ b = b ∧ c = c ∧ d = d"));
      check "a λ list groups the same way"
        (alpha_equal (parse "λa b : nat. a = a ∧ b = b") (parse "λ(a : nat) (b : nat). a = a ∧ b = b"));
      let source = Source.make ~uri:"file:///Group.grd" ~version:1 "∀a b : nat. (P : prop → prop) a ∧ b = b" in
      match Parser.parse_prop_range (Environment.syntax environment) (Source.whole source) with
      | Ok _ -> check "an earlier name is held to the annotation" false
      | Error (diagnostic : Diagnostic.t) ->
          check_eq "the name is refused where it is used" ~show:Fun.id "a" (Source.slice diagnostic.primary));
  run "a Greek letter where a term variable is named is told to be a type variable" (fun () ->
      let rejected what parse source =
        match parse (Environment.syntax environment) (Source.whole (Source.make ~uri:"file:///Greek.grd" ~version:1 source)) with
        | Ok _ -> check (what ^ " is rejected") false
        | Error (diagnostic : Diagnostic.t) ->
            check_eq what ~show:Fun.id "parse.greek_term_variable" (Diagnostic.code_name diagnostic.code);
            check_eq (what ^ ": the message") ~show:Fun.id
              "Greek letters are type variables; a term variable needs a Latin name" diagnostic.message;
            check_eq (what ^ ": at the letter") ~show:Fun.id "χ" (Source.slice diagnostic.primary) in
      rejected "a binder" (fun syntax range -> Parser.parse_prop_range syntax range) "λχ. χ = χ";
      rejected "an argument" (fun syntax range -> Parser.parse_term_range syntax range) "(f : nat → nat) χ";
      rejected "a fixed variable" (fun syntax range -> Parser.parse_lemma_range syntax range) "fixes χ : nat → nat shows χ 0 = χ 0");
  run "a fixes line may leave its variables' types to inference" (fun () ->
      let context = Environment.syntax environment in
      let source text = Source.whole (Source.make ~uri:"file:///Fixes.grd" ~version:1 text) in
      let fixed parse text = match parse context ~scope:product_scope (source text) with
        | Error (diagnostic : Diagnostic.t) -> [Diagnostic.code_name diagnostic.code ^ ": " ^ diagnostic.message]
        | Ok (presentation : Lemma_presentation.t) -> List.map (fun v ->
            let name, ty = destruct_variable v in
            name ^ " : " ^ Printer.string_of_type (Printer.options context) ty) presentation.fixed in
      let lemma text = fixed (fun context ~scope range -> Parser.parse_lemma_range context ~scope range) text in
      let show = String.concat ", " in
      List.iter (fun (text, expected) -> check_eq text ~show expected (lemma text))
        ["fixes n shows n = Zero", ["n : nat"];
         "fixes n shows n = n", ["n : α"];
         "fixes f x shows f x = x", ["f : α → α"; "x : α"];
         "fixes x y assumes x = y shows y = x", ["x : α"; "y : α"];
         "fixes p and m n : nat shows m = n ∧ p", ["p : prop"; "m : nat"; "n : nat"];
         "fixes m n : nat and p shows m = n ∧ p", ["m : nat"; "n : nat"; "p : prop"];
         "fixes x obtains y where y = Zero ∧ x = y", ["x : nat"; "thesis : prop"]];
      (* Inference leaves a class's carrier as open as it does without the
         fixes line, and says so in the same way. *)
      let undetermined = ["elaboration.dictionary: the type at which plus is needed is undetermined; annotate it"] in
      check_eq "an undetermined carrier is reported as without fixes" ~show undetermined (lemma "fixes x shows x + x = x + x");
      check_eq "the same report without fixes" ~show undetermined (lemma "shows x + x = x + x");
      let locale text = fixed (fun context ~scope range -> Parser.parse_context_range context ~scope range) text in
      List.iter (fun (text, expected) -> check_eq ("a locale's " ^ text) ~show expected (locale text))
        ["fixes f and a : nat assumes f a = a", ["f : nat → nat"; "a : nat"];
         "fixes x", ["x : α"]]);
  run "a fixes group without a type ends at the next clause" (fun () ->
      let context = Environment.syntax environment in
      let refusal text = match Parser.parse_lemma_range context ~scope:product_scope
                                 (Source.whole (Source.make ~uri:"file:///Fixes.grd" ~version:1 text)) with
        | Ok _ -> None
        | Error (diagnostic : Diagnostic.t) ->
            Some (Diagnostic.code_name diagnostic.code, Source.slice diagnostic.primary, diagnostic.message) in
      let show = function None -> "accepted" | Some (code, slice, message) -> code ^ " at “" ^ slice ^ "”: " ^ message in
      List.iter (fun (text, expected) -> check_eq text ~show expected (refusal text))
        ["fixes n shows n = n", None;
         "fixes shows x = x", Some ("parse.expected", "shows", "“shows” is a reserved word and cannot name a fixed variable");
         "fixes x y → nat shows x = x",
         Some ("parse.expected", "→", "write the type of x y after “:”, or end the fixed variables with “and”, “assumes”, \
                                       “shows” or “obtains”; found “→”");
         "fixes x α shows x = x",
         Some ("parse.expected", "α", "write the type of x after “:”, or end the fixed variables with “and”, “assumes”, \
                                       “shows” or “obtains”; found “α”")]);
  run "term abbreviations are hygienic and retain rigid types" (fun () ->
      let syntax = Environment.syntax environment in
      let x = make_variable ("x", nat_type) in
      let body = parse_term syntax ~abbreviations:["a", x] "\\x:nat. ?a" in
      let variable, value = destruct_abstraction body in
      check "a source binder cannot capture the abbreviation's free variable"
        (equal_term value x && not (equal_term variable x) && List.equal equal_term (free_variables body) [x]);
      let body = parse_term syntax ~abbreviations:["a", x]
          {|\__proof_abbreviation_0:nat. ?a|} in
      check "source names cannot capture an elaborator placeholder" (equal_term (snd (destruct_abstraction body)) x);
      check "explicit variable syntax cannot name an elaborator placeholder"
        (alpha_equal (parse_term syntax ~abbreviations:["a", x] {|?a = @v("__proof_abbreviation_0", nat)|})
          (make_equation (x, make_variable ("__proof_abbreviation_0", nat_type))));
      refused_at "an abbreviation is not implicitly polymorphic" ~at:"1:6" "cannot unify nat with prop [elaboration.application]"
        (fun () -> parse_prop syntax ~abbreviations:["a", x] "?a = true");
      refused_at "undefined abbreviations do not become free variables" ~at:"1:1" "no term abbreviation ?missing in this context [elaboration.unknown]"
        (fun () -> parse_term syntax "?missing"));
  run "named term aliases are polymorphic, rigid in captures and hygienic" (fun () ->
      let syntax = Environment.syntax environment in
      let x = make_variable ("x", alpha_type) in
      let aliases = Term_alias.empty
          |> Term_alias.add syntax.signature (Ident.of_string "View.identity") (make_abstraction (x, x))
          |> Term_alias.add syntax.signature (Ident.of_string "View.captured") x in
      let syntax = {syntax with aliases} in
      let scope = Namespace.open_namespace (Ident.of_string "View") Namespace.empty in
      let term = parse_prop syntax ~scope "identity true = true ∧ identity Zero = Zero" in
      check "different occurrences instantiate independently"
        (alpha_equal (snd (destruct_equation (conclusion (Conversion.beta_normalise_conversion term)))) (make_conjunction (make_equation (truth_term, truth_term), make_equation (zero_term, zero_term))));
      let bound, body = parse_term syntax ~scope "λx:α. captured" |> destruct_abstraction in
      check "a use-site binder cannot capture the stored variable" (not (equal_term bound x) && equal_term body x);
      List.iter (fun term ->
          let printed = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope term in
          check ("printing aliases preserves captured and bound variable identities: " ^ printed)
            (alpha_equal term (parse_term syntax ~scope printed)))
        [x; make_abstraction (x, x); make_abstraction (make_variable ("y", alpha_type), x)];
      refused_at "captured type variables remain rigid" ~at:"1:12" "cannot unify α with prop [elaboration.application]"
        (fun () -> parse_prop syntax ~scope "captured = true");
      check "a local variable takes precedence over an alias"
        (let id = make_variable ("identity", prop_type) in equal_term (parse_term syntax ~scope ~fixed:[id] "identity") id);
      check "explicit names cannot collide with generated placeholders"
        (equal_term (parse_term syntax ~scope {|captured = @v("__named_abbreviation_0", α)|})
           (make_equation (x, make_variable ("__named_abbreviation_0", alpha_type))));
      check "conflicting imports cannot choose an alias by order"
        (let other = Term_alias.add syntax.signature (Ident.of_string "View.captured") truth_term Term_alias.empty in
         let rejected a b = try ignore (Term_alias.merge [ a; b ]); false with Context_merge.Conflict _ -> true in
         rejected aliases other && rejected other aliases));
  run "Boolean guards select the nominal type of their test" (fun () ->
      let add t text = fst (Theory.execute t text) in
      let t = List.fold_left add Fixture.theory [
          "data A.flag = A.True | A.False";
          "data Z.flag = Z.True | Z.False";
        ] in
      let syntax = Theory.syntax t and scope = Theory.scope t in
      List.iter (fun prefix ->
          let spec = Parser.parse_function syntax ~scope
              (Printf.sprintf "fun guarded : %s.flag → %s.flag where guarded x when x = x | guarded _ = %s.False"
                 prefix prefix prefix) in
          let guard = Option.get (List.hd spec.Match_spec.clauses).guard in
          check ("the guard keeps its own datatype " ^ prefix ^ ".flag")
            (type_equal (type_of guard) (Parser.parse_type syntax ~scope (prefix ^ ".flag")));
          ignore (Parser.parse_term syntax ~scope
            (Printf.sprintf "case (x : %s.flag) of y when y ⇒ y | _ ⇒ %s.False" prefix prefix))) ["A"; "Z"];
      refused_reporting "an undetermined guard cannot choose between unrelated Boolean types"
        "the Boolean type of this guard is ambiguous"
        (fun () -> Parser.parse_function syntax ~scope
          "fun guarded : nat → nat where guarded x when test = x | guarded _ = Zero"));
  run "a statement's assumptions and conclusion are typed together" (fun () ->
      (* [point = n] alone leaves the type of n open, and the one pointed
         dictionary in scope would settle it at α; the conclusion's [H n]
         settles it at nat, and what the statement determines wins over what
         the scope merely offers. Where nothing else settles it, the scope
         still does. *)
      check_ok "the conclusion types a variable an assumption leaves open"
        (check_theory (Theory.import ~name:(Theory_name.of_string "JointStatement") Fixture.foundation []) "JointStatement" {|class pointed α where point : α
instance pointed nat where
  def point : nat where
    point = Zero
by truth
lemma joint:
    fixes α : {pointed}
      and H : nat → α
  assumes point = n
    shows H n = H n
by simp
lemma defaulted:
    fixes α : {pointed}
  assumes point = m
    shows (m : α) = m
by simp
|}));
  run "a comma separates class laws only before the next law's name" (fun () ->
      (* A tuple's commas lie inside brackets, and [same x, y] spells a comma
         of its own at the top of a law: neither is followed by a name and a
         colon, so each stays inside its law. *)
      let checked = success (check_document Fixture.theory {|theory CommaLaws where
def same : α → α → prop where
  same x y = (x = y)
notation same_pair : "same" x:1001 "," y:1001 at 50 = same x y
class pointed α where
  point : α,
  other : α
  satisfying
    paired: (point, other) = (point, other),
    notated: same point, other,
    tripled: (point, other, point) = (point, other, point)
|}) in
      let laws = List.filter (fun law ->
          Option.is_some (Theory.find_fact checked.theory (Ident.of_string ("CommaLaws.pointed." ^ law))))
          ["paired"; "notated"; "tripled"] in
      check_eq "every law is its own" ~show:(String.concat ", ") ["paired"; "notated"; "tripled"] laws);
  run "only a refusal of the input is a parse diagnostic" (fun () ->
      let context = Environment.syntax environment in
      let input = Source.whole (Source.make ~uri:"file:///Input.grd" ~version:1 "p ∧ q") in
      let p = make_variable ("p", prop_type) in
      (match Parser.parse_term_range context ~fixed:[p; p] input with
       | _ -> check "a caller's broken precondition is no parse diagnostic" false
       | exception Invalid_argument message ->
           check_eq "a caller's broken precondition propagates" ~show:Fun.id "duplicate fixed parameter p" message);
      check "a broken invariant propagates"
        (match Parser.parse_term_range context ~cancelled:(fun () -> Internal_error.violated "an injected fault") input with
         | _ -> false | exception Internal_error.Violated "an injected fault" -> true);
      check "a failing cancellation callback propagates"
        (match Parser.parse_term_range context ~cancelled:(fun () -> failwith "callback defect") input with
         | _ -> false | exception Failure message -> message = "callback defect");
      let injected = Diagnostic.error ~code:(Diagnostic.code_of_name "injected") ~phase:Diagnostic.Parsing input "callback diagnostic" in
      check "a callback's diagnostic exception is not an input diagnostic"
        (match Parser.parse_term_range context ~cancelled:(fun () -> raise (Diagnostic.Rejected injected)) input with
         | _ -> false | exception Diagnostic.Rejected diagnostic -> diagnostic == injected);
      check "a local statement preserves a callback's lexical exception"
        (match Parser.parse_local_range context ~cancelled:(fun () -> raise (Lexer.Error injected)) input with
         | _ -> false | exception Lexer.Error diagnostic -> diagnostic == injected);
      check "notation parsing preserves a callback's lexical exception"
        (match Notation_syntax.parse ~cancelled:(fun () -> raise (Lexer.Error injected)) context ~scope:product_scope input with
         | _ -> false | exception Lexer.Error diagnostic -> diagnostic == injected);
      let declaration text = Source.whole (Source.make ~uri:"file:///Input.grd" ~version:1 text) in
      check "a failing member callback propagates"
        (match Parser.parse_command_range context ~on_members:(fun _ -> failwith "member defect")
                 (declaration "data marker = Marker") with
         | _ -> false | exception Failure message -> message = "member defect");
      check "a failing registration callback propagates"
        (match Parser.parse_command_range context ~registered:(fun _ -> failwith "registration defect")
                 (declaration "declare refl [simp]") with
         | _ -> false | exception Failure message -> message = "registration defect");
      let refused text = match Parser.parse_command_range context ~scope:product_scope (declaration text) with
        | Ok _ -> None
        | Error diagnostic -> Some (Diagnostic.code_name diagnostic.code, Source.slice diagnostic.primary) in
      check "a command of no known form is refused at its first word"
        (refused "frobnicate the widget" = Some ("parse.expected", "frobnicate"));
      check "an import is refused where it goes wrong"
        (refused "open import M as A extra" = Some ("parse.expected", "extra")
         && refused "import M as" = Some ("parse.expected", ""));
      let show = function None -> "accepted" | Some (code, slice) -> code ^ " at “" ^ slice ^ "”" in
      List.iter (fun (text, code, slice) ->
          check_eq ("a definition's refusal names what is at fault: " ^ text) ~show (Some (code, slice)) (refused text))
        ["fun f : α → α and f : α → α where f x = x", "declaration.failed", "f";
         "def f : α → α and g : α → α where f x = x", "declaration.failed", "and";
         "fun f : α → α where g x = x", "declaration.failed", "g x";
         "fun f [simp] : α → α where f x = x", "parse.expected", "]"];
      List.iter (fun (text, code, slice) ->
          check_eq ("a datatype's refusal names what is at fault: " ^ text) ~show (Some (code, slice)) (refused text))
        ["alias pair α α = α", "parse.expected", "alias pair α α =";
         "data bad = Bad (bad → bad)", "declaration.failed", "(bad → bad)";
         "data even α = Zero | Next (odd α) and odd = Next (even α)", "declaration.failed", "and odd =";
         "data box α = Box (contents : α)", "declaration.failed", "data box α ="];
      check "a repeated attribute is refused where it is repeated"
        (refused "declare refl [simp, simp]" = Some ("declaration.failed", "simp"));
      let statement text = match Parser.parse_lemma_range context ~scope:product_scope (declaration text) with
        | Ok _ -> None
        | Error diagnostic -> Some (Diagnostic.code_name diagnostic.code, Source.slice diagnostic.primary) in
      List.iter (fun (text, code, slice) ->
          check_eq ("a statement's refusal names what is at fault: " ^ text) ~show (Some (code, slice)) (statement text))
        ["fixes x : α and x : α shows x = x", "declaration.failed", "x : α";
         "fixes p : prop assumes h: p and h: p shows p", "declaration.failed", "h: p";
         "fixes A.x : α shows A.x = A.x", "parse.expected", "A.x"];
      check "cancellation propagates"
        (match Parser.parse_term_range context ~cancelled:(fun () -> raise Control_exception.Cancelled) input with
         | _ -> false | exception Control_exception.Cancelled -> true));
  finish ()
