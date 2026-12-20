(** Literal patterns: the equality test they are matched with, and its
    closed decisions. *)
open Graded
open Check
open Kernel

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Integer.Basic"; "Arithmetic.Integer.Equality"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.WellFounded"; "Data.Boolean.Basic"; "Data.Char.Basic"; "Data.Char.Equality"; "Data.List.Basic"; "Data.List.Equality"; "Data.Nat.Equality"; "Data.String.Basic";
     "Foundations.DecidableEquality"] end)
let theory = Theory.import ~name:(Theory_name.of_string "Literals") Fixture.theory []
let theory = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) theory
    ["Data.Char.Basic"; "Data.List.Basic"; "Data.String.Basic"]

let syntax = Theory.syntax theory
let parse_type text = Parser.parse_type syntax ~scope:(Theory.scope theory) text
let show term = Printer.string_of_term (Printer.options syntax) term
                |> String.split_on_char '\n' |> List.map String.trim |> String.concat " "

(* The theory's simpset with the comparison of literals, as the proof
   methods have it, and the laws of the whole ancestry for the premises of
   a literal's injectivity, as a package proving its own side conditions
   has them. *)
let computation =
  let control = Search_control.resolve None in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control)
    (Theory.algebra ~support:true theory ~control ~show)

let term text = Parser.parse_term syntax ~scope:(Theory.scope theory) text

let () =
  run "the test is the registered decidable equality at the type's instance" (fun () ->
      List.iter (fun (text, test) ->
          match Literal_equality.find syntax (parse_type text) with
          | Error message -> check (text ^ ": " ^ message) false
          | Ok found ->
              let head, arguments = Syntax.strip_applications found.test in
              check_eq (text ^ ": the test is the method at the type's dictionary") ~show:Fun.id test
                (String.concat " " (fst (Syntax.destruct_constant head) :: List.map show arguments));
              let x = make_variable ("x", parse_type text) and y = make_variable ("y", parse_type text) in
              let expected = Syntax.make_iterated_forall ([ x; y ], Syntax.make_equation (
                  make_application (found.reflection, Syntax.make_applications (found.test, [ x; y ])),
                  Syntax.make_equation (x, y))) in
              check (text ^ ": the law states that the test reflects equality") (Kernel.alpha_equal expected (conclusion found.law));
              check (text ^ ": the law is closed and constructive")
                (grade found.law = World.intuitionistic && hypotheses found.law = [] && context found.law = []);
              check_eq (text ^ ": truth reflects ⊤") ~show:Fun.id "Data.Boolean.Basic.lift Data.Boolean.Basic.True ⇔ ⊤"
                (show (conclusion found.truth_reflects));
              check_eq (text ^ ": falsity reflects ⊥") ~show:Fun.id "Data.Boolean.Basic.lift Data.Boolean.Basic.False ⇔ ⊥"
                (show (conclusion found.falsity_reflects)))
        ["ℕ", "Foundations.DecidableEquality.equal Data.Nat.Equality.eq_nat";
         "string", "Foundations.DecidableEquality.equal Data.List.Equality.eq_list Data.Char.Equality.eq_char"]);
  run "a type without an instance is named" (fun () ->
      match Literal_equality.find syntax (parse_type "ℕ → ℕ") with
      | Ok _ -> check "a function type has no equality test" false
      | Error message -> check_eq "the reason" ~show:Fun.id "literal patterns at nat → nat need an `eq` instance" message);
  let decides ty cases =
      let test = match Literal_equality.find syntax (parse_type ty) with
        | Ok test -> test
        | Error message -> failwith message in
      let cache = Literal_test.cache syntax (Theory.scope theory) computation ~hidden:(Theory.hidden_constants_note theory) test in
      List.iter (fun (left, right, equal) ->
          let left = term ("(" ^ left ^ " : " ^ ty ^ ")") and right = term ("(" ^ right ^ " : " ^ ty ^ ")") in
          let decided = Literal_test.decide cache left right in
          let shown = show left ^ " == " ^ show right in
          let expected = Syntax.make_equation (Syntax.make_applications (test.test, [ left; right ]),
                                               if equal then test.truth else test.falsity) in
          check (shown ^ " is decided") (Kernel.alpha_equal (conclusion decided) expected);
          check (shown ^ " is closed and constructive")
            (grade decided = World.intuitionistic && hypotheses decided = [] && context decided = []))
        cases;
      cache in
  run "closed literals are compared by their structure and leaves" (fun () ->
      let cache = decides "list ℕ"
          [ "[2; 3]", "[2; 3]", true; "[2; 3]", "[2; 4]", false; "[2]", "[2; 3]", false; "[]", "[7]", false;
            "[1000; 2]", "[1000; 2]", true ] in
      let pair = (term "([2; 3] : list ℕ)", term "([2; 4] : list ℕ)") in
      check "a decision is made once"
        (Literal_test.decide cache (fst pair) (snd pair) == Literal_test.decide cache (fst pair) (snd pair)));
  run "characters are compared by the injectivity of their codes" (fun () ->
      ignore (decides "char" [ "'a'", "'b'", false; "'a'", "'a'", true; "'\\u{1F600}'", "'\\u{1F601}'", false;
                               "'\\u{E000}'", "'a'", false ]);
      ignore (decides "string" [ "\"a\"", "\"b\"", false; "\"register\"", "\"register\"", true;
                                 "\"x0\"", "\"x1\"", false; "\"sp\"", "\"spsr\"", false ]));
  (* A case analysis by literals is the chain of tests it replaces, term
     for term, so that a theory moving to literal patterns changes no proof. *)
  let preamble = "open Data.Boolean.Basic\nopen Data.Char.Basic\nopen Data.List.Basic\nopen Data.String.Basic\n\
                  open Foundations.DecidableEquality\nopen Arithmetic.Natural.Basic\nopen Arithmetic.Integer.Basic\n" in
  let checked source = match check_theory theory "Literals" (preamble ^ source) with
    | Ok checked -> checked.theory
    | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
  let body checked name =
    match (Theory.fact checked (Ident.of_string name)).theorems with
    | [ definition ] -> Syntax.right_side (snd (Syntax.strip_forall (conclusion definition)))
    | _ -> failwith (name ^ ": expected one theorem") in
  let same name source =
    run name (fun () ->
        let checked = checked source in
        let literal = body checked "by_literals.def" and chain = body checked "by_tests.def" in
        check_eq (name ^ ": the case analysis is the chain of tests") ~show:Fun.id (show chain) (show literal);
        check (name ^ ": the terms are alpha-equal") (Kernel.alpha_equal literal chain)) in
  same "string literals compile to the chain of tests" {|
def by_literals : string → ℕ where
  by_literals x = case x of "x0" ⇒ 0 | "sp" ⇒ 31 | _ ⇒ 32
def by_tests : string → ℕ where
  by_tests x = if x == "x0" then 0 else if x == "sp" then 31 else 32
|};
  same "numeral and character literals compile to the chain of tests" {|
def by_literals : ℕ → char → ℕ where
  by_literals n c = case n of 0 ⇒ 5 | 1 ⇒ 6 | 42 ⇒ (case c of 'a' ⇒ 7 | _ ⇒ 8) | _ ⇒ 9
def by_tests : ℕ → char → ℕ where
  by_tests n c = if n == 0 then 5 else if n == 1 then 6 else if n == 42 then (if c == 'a' then 7 else 8) else 9
|};
  same "a negated numeral is a literal" {|
def by_literals : ℤ → ℕ where
  by_literals z = case z of -1 ⇒ 0 | 0 ⇒ 1 | _ ⇒ 2
def by_tests : ℤ → ℕ where
  by_tests z = if z == -1 then 0 else if z == 0 then 1 else 2
|};
  (* The translator merges arms with one body into alternatives of literals. *)
  same "alternatives of literals are tests in turn" {|
def by_literals : string → ℕ where
  by_literals x = case x of ("x0" | "x1") ⇒ 16 | "sp" ⇒ 32 | _ ⇒ 64
def by_tests : string → ℕ where
  by_tests x = if x == "x0" then 16 else if x == "x1" then 16 else if x == "sp" then 32 else 64
|};
  (* A string literal is one token whose meaning grows with its length, so
     a long case by long literals is bounded by their length, as the chain
     of tests over the same literals is; and its compilation, which finds
     whether each test was decided before it by the test's structure, costs
     work linear in the literals, within a small factor of the chain's,
     where comparing each test with those before it would cost some sixty
     times the chain's at eighty literals sharing a long prefix. *)
  let names = List.init 80 (fun index -> Printf.sprintf "the processing element supports the optional architectural feature %02d" index) in
  let by_literals = Printf.sprintf "def by_literals : string → ℕ where\n  by_literals x = case x of %s | _ ⇒ 80\n"
      (String.concat " | " (List.mapi (fun index name -> Printf.sprintf "%S ⇒ %d" name index) names)) in
  let by_tests = Printf.sprintf "def by_tests : string → ℕ where\n  by_tests x = %s else 80\n"
      (String.concat " else " (List.mapi (fun index name -> Printf.sprintf "if x == %S then %d" name index) names)) in
  same "an eighty-way case by long string literals is the chain of tests" (by_literals ^ by_tests);
  run "an eighty-way case by long string literals costs work linear in its literals" (fun () ->
      let _, case_work = work (fun () -> checked by_literals) and _, chain_work = work (fun () -> checked by_tests) in
      check (Printf.sprintf "the case costs %d units of work against the chain's %d" case_work chain_work)
        (case_work <= 4 * chain_work));
  (* A function by literal patterns states its equations by the literals,
     a default one under the disequalities before it, which the simplifier
     decides at a literal argument. *)
  run "equations by literals are stated by the literals" (fun () ->
      let checked = checked {|
fun register_number : string → ℕ where
  register_number "x0" = 0 |
  register_number "sp" = 31 |
  register_number _ = 32

lemma default_register :
  shows register_number "x5" = 32
  by simp

lemma stack_register :
  shows register_number "sp" = 31
  by simp
|} in
      let equations = List.concat_map Logic.conjuncts (Theory.fact checked (Ident.of_string "register_number.simps")).theorems in
      let statements = List.map (fun equation ->
          Printer.string_of_term_in (Printer.options (Theory.syntax checked)) (Theory.scope checked) (conclusion equation))
          equations in
      check_eq "the equations" ~show:(String.concat "; ") statements
        [ "register_number \"x0\" = 0"; "register_number \"sp\" = 31";
          "∀l. l ≠ \"x0\" ⇒ l ≠ \"sp\" ⇒ register_number l = 32" ];
      List.iter (fun equation ->
          check "an equation is closed and constructive"
            (grade equation = World.intuitionistic && hypotheses equation = [] && context equation = []))
        equations);
  (* So are the equations of a function by literal patterns defined by
     well-founded recursion, along its arguments' subterms or along the
     order of a termination clause. *)
  let stated name function_ source expected =
    run name (fun () ->
        let checked = checked source in
        let equations = List.concat_map Logic.conjuncts (Theory.fact checked (Ident.of_string (function_ ^ ".simps"))).theorems in
        check_eq (name ^ ": the equations") ~show:(String.concat "; ") expected
          (List.map (fun equation ->
               Printer.string_of_term_in (Printer.options (Theory.syntax checked)) (Theory.scope checked) (conclusion equation))
              equations);
        List.iter (fun equation ->
            check (name ^ ": an equation is closed and constructive")
              (grade equation = World.intuitionistic && hypotheses equation = [] && context equation = []))
          equations) in
  stated "equations by literals of a function along its arguments' subterms are stated by the literals" "settle" {|
fun settle : string → ℕ → ℕ → ℕ where
  settle "stop" m n = 0 |
  settle s Zero n = n |
  settle s (Suc m) Zero = settle s m 5 |
  settle s (Suc m) (Suc n) = settle s (Suc m) n

lemma settle_stop :
  shows settle "stop" 3 4 = 0
  by simp

lemma settle_go :
  shows settle "go" 0 4 = 4
  by simp
|} [ "∀m n. settle \"stop\" m n = 0"; "∀s n. s ≠ \"stop\" ⇒ settle s Zero n = n";
     "∀s m. s ≠ \"stop\" ⇒ settle s (Suc m) Zero = settle s m 5";
     "∀s m n. s ≠ \"stop\" ⇒ settle s (Suc m) (Suc n) = settle s (Suc m) n" ];
  stated "equations by literals of a function along a termination order are stated by the literals" "countdown" {|
fun countdown : string → ℕ → ℕ where
  countdown "stop" n = 0 |
  countdown s Zero = 1 |
  countdown s (Suc n) = countdown s n
termination relation (Arithmetic.Natural.WellFounded.measure snd) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded)

lemma countdown_stop :
  shows countdown "stop" 3 = 0
  by simp
|} [ "∀n. countdown \"stop\" n = 0"; "∀s. s ≠ \"stop\" ⇒ countdown s Zero = 1";
     "∀s n. s ≠ \"stop\" ⇒ countdown s (Suc n) = countdown s n" ];
  (* The compiled match names each test of a literal pattern, with the
     value it tests and the literal, as code generation reads it. *)
  run "a compiled match records its literal tests" (fun () ->
      let spec = match Parser.parse_command syntax ~scope:(Theory.scope theory) {|fun register_number : string → ℕ where
  register_number "x0" = 0 |
  register_number "sp" = 31 |
  register_number _ = 32|} with
        | Command.Match_function { spec; _ } -> spec
        | _ -> failwith "expected a definition by rich patterns" in
      let compiled = Match_tree.compile_match syntax ~prefix:0 spec in
      let column = List.hd compiled.columns in
      check_eq "the literals, in order" ~show:(String.concat "; ") [ "\"x0\""; "\"sp\"" ]
        (List.map (fun (test : Match_tree.literal) ->
             Printer.string_of_term_in (Printer.options syntax) (Theory.scope theory) test.literal) compiled.literals);
      check "each tests the argument"
        (List.for_all (fun (test : Match_tree.literal) -> Kernel.alpha_equal test.value column) compiled.literals);
      let rec tests = function
        | Match_tree.Leaf _ -> []
        | Split split -> List.concat_map (fun (branch : Match_tree.branch) -> tests branch.subtree) split.branches
        | Test split ->
            split.scrutinee :: List.concat_map (fun (branch : Match_tree.branch) -> tests branch.subtree) split.branches in
      let found = tests compiled.tree in
      check "the tree has a test for each literal" (List.length found = 2);
      check "each test of the tree is a literal's"
        (List.for_all (fun condition -> Option.is_some (Match_tree.literal_test compiled condition)) found));
  (* A chain of tests against literals is printed as the case analysis it
     is, and the display reads back to the same statement. *)
  run "a chain of literal tests prints as a case by literals" (fun () ->
      let document = match check_theory theory "Literals" (preamble ^ {|
def register_index : string → ℕ where
  register_index x = if x == "x0" then 0 else if x == "sp" then 31 else 32

lemma register_index_chain :
  fixes x : string
  shows register_index x = (case x of "x0" ⇒ 0 | "sp" ⇒ 31 | _ ⇒ 32)
  by (simp add: register_index.def)

lemma numeral_chain :
  fixes n a b d e : ℕ
    and c         : char
  shows (if n == 0 then a else if n == 1 then b else if c == 'a' then d else e)
        = (case n of 0 ⇒ a | 1 ⇒ b | _ ⇒ (if c == 'a' then d else e))
  by simp

lemma negated_chain :
  fixes z     : ℤ
    and a b d : ℕ
  shows (if z == -1 then a else if z == 0 then b else d) = (case z of -1 ⇒ a | 0 ⇒ b | _ ⇒ d)
  by simp

lemma single_test :
  fixes x   : string
    and a b : ℕ
  shows (if x == "a" then a else b) = (case x of "a" ⇒ a | _ ⇒ b)
  by simp
|}) with
        | Ok checked -> checked
        | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      let report = Statement_round_trip.check document in
      check_eq "every statement reads back" ~show:(String.concat "; ") [] report.failures;
      let checked = document.theory in
      let display name =
        match (Theory.fact checked (Ident.of_string name)).theorems with
        | [ theorem ] ->
            Printer.string_of_term_in (Printer.options (Theory.syntax checked)) (Theory.scope checked) (conclusion theorem)
            |> String.split_on_char '\n' |> List.map String.trim |> String.concat " "
        | _ -> failwith (name ^ ": expected one theorem") in
      check_eq "a definition by a chain of string tests" ~show:Fun.id
        "∀x. register_index x = (case x of \"x0\" ⇒ 0 | \"sp\" ⇒ 31 | _ ⇒ 32)" (display "register_index.def");
      check_eq "a chain ends where its tests leave the scrutinee" ~show:Fun.id
        "∀(n : ℕ) (a : ℕ) (b : ℕ) (d : ℕ) (e : ℕ) (c : char). (case n of 0 ⇒ a | 1 ⇒ b | _ ⇒ if c == 'a' then d else e) = (case n of 0 ⇒ a | 1 ⇒ b | _ ⇒ if c == 'a' then d else e)"
        (display "numeral_chain");
      check_eq "a negated numeral is printed as a literal" ~show:Fun.id
        "∀(z : ℤ) (a : ℕ) (b : ℕ) (d : ℕ). (case z of -1 ⇒ a | 0 ⇒ b | _ ⇒ d) = (case z of -1 ⇒ a | 0 ⇒ b | _ ⇒ d)" (display "negated_chain");
      check_eq "one test stays a conditional" ~show:Fun.id
        "∀(x : string) (a : ℕ) (b : ℕ). (if x == \"a\" then a else b) = (if x == \"a\" then a else b)" (display "single_test"));
  let contains text part =
    let n = String.length part in
    let rec loop i = i + n <= String.length text && (String.sub text i n = part || loop (i + 1)) in
    loop 0 in
  let refused name fragment source =
    run name (fun () ->
        match check_theory theory "Literals" (preamble ^ source) with
        | Ok _ -> check (name ^ " was accepted") false
        | Error diagnostic ->
            let message = Diagnostic.to_string diagnostic in
            check (name ^ ": " ^ message) (contains message fragment)) in
  refused "a numeral is not a constructor" "a literal at nat is not a constructor" {|
def mixed : ℕ → ℕ where
  mixed n = case n of 0 ⇒ 1 | Suc m ⇒ m
|};
  refused "a numeral is not a constructor within a constructor" "argument 1 mixes literals with constructor patterns at field 1 of Suc" {|
def nested_mixed : ℕ → ℕ where
  nested_mixed n = case n of Suc 0 ⇒ 1 | Suc (Suc m) ⇒ m | _ ⇒ 0
|};
  refused "a numeral is not a constructor within a pair" "argument 1 mixes literals with constructor patterns at field 1 of" {|
fun pair_mixed : ℕ × ℕ → ℕ where
  pair_mixed (0, n) = n |
  pair_mixed (Suc m, n) = m
|};
  refused "a literal pattern needs a catch-all" "does not cover" {|
def partial_cover : string → ℕ where
  partial_cover x = case x of "a" ⇒ 1 | "b" ⇒ 2
|};
  (* The characters' law needs the order of the naturals for its premise.
     The premise is the concern of the theory that proved the law, so a
     theory that does not import the naturals' order still decides the
     characters, with the instances and rules of its ancestry. *)
  run "a literal whose law needs an unimported theory is decided from the ancestry" (fun () ->
      let without_order = Theory.import ~name:(Theory_name.of_string "Literals") Fixture.foundation
          (Library_fixture.load_all Fixture.foundation
             ["Arithmetic.Natural.Addition"; "Data.Boolean.Basic"; "Data.Char.Basic"; "Data.Char.Equality"; "Data.List.Basic";
              "Data.List.Equality"; "Data.Maybe.Basic"; "Data.String.Basic"; "Foundations.DecidableEquality"]) in
      let source = "open Data.Char.Basic\n\
                    fun complement : char → char where\n\
                    \  complement 'A' = 'T' |\n\
                    \  complement 'C' = 'G' |\n\
                    \  complement other = other\n\
                    lemma distinct:\n\
                    \  shows 'A' ≠ 'C'\n\
                    by simp\n" in
      check_ok "the definition and the comparison" (check_theory without_order "Literals" source));
  finish ()
