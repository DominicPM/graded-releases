(** The laws specifying abs, max and min bring their applications to the
    engine route. A fold of fractions of numerals replays where the field
    registers no inverse law, and a model that leaves an arithmetic term
    uninterpreted is reported as no countermodel. Quotation reads a
    subtraction only where replay's normaliser does, so a carrier whose
    group laws are not visible gives a refusal naming the theory that
    registers them, not a Farkas lemma that fails to replay. A rewrite that
    decides an equation between numerals replays when earlier steps folded
    its sides to numerals. A test of divisibility by a positive numeral is
    read as the engine's divisibility test where a law [d ∣ n ⇔ n mod d =
    0] is registered, found by its shape, and as an atom otherwise. A
    Skolem witness of a fact whose matrix those laws decide replays at
    [I]. A field's integer cast and floor are read by its floor law, found
    by its shape, from which the integer part's clauses replay, and its
    integer test by its law against the floor, the integer part that the
    test's axioms cite being one that the certificate adds where the goal
    mentions no floor. A lemma over integers and
    their casts replays in the field, an integer branch tree with the
    splits and strict facts of the integers its casts read. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Basic"; "Algebra.Field.Ordered"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Absolute"; "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Discrete"; "Arithmetic.Integer.Division";
     "Arithmetic.Integer.Order"; "Algebra.Divisibility"; "Algebra.Field.Floor"; "Arithmetic.Integer.Cast";
     "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision";
     "Arithmetic.Rational.Basic"; "Arithmetic.Rational.CharacteristicZero";
     "Arithmetic.Rational.Order"; "Order.Linear"] end)
let theory = List.fold_left (fun theory name ->
    fst (Theory.apply theory (Command.Open (Ident.of_string name)))) Fixture.theory
    ["Algebra.Ring.Absolute"; "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"; "Order.Linear"]
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
(* A theory whose one example is [statement], proved by the smt method. *)
let smt_example statement =
  "theory SpecifiedOperations where\nopen Algebra.Ring.Absolute\nopen Arithmetic.Natural.Basic\n" ^
  "open Arithmetic.Rational.Basic\nopen Arithmetic.Rational.Order\nopen Order.Linear\n\n" ^
  "example specified:\n    shows " ^ statement ^ "\nby smt\n"
(* A theory whose one example is [statement] at an ordered field [α] with
   elements [x], [d] and [p], proved by the smt method. *)
let field_example statement =
  "theory FieldOperations where\nopen Algebra.Field.Ordered\n\nexample fractions:\n    fixes α : {linear_ordered_field}\n" ^
  "      and x d p : α\n    shows " ^ statement ^ "\nby smt\n"
(* The result of checking [text], with the smt method's trace messages. *)
let smt_messages text =
  let messages = ref [] in
  let control = Search_control.start {Search_control.default with trace = Some (fun event ->
      if event.Search_control.engine = "smt engine" then messages := event.message :: !messages)} in
  let checked = check_document ~control theory text in
  checked, List.rev !messages
let () =
  run "the laws specifying abs, max and min are instantiated at each ground application" (fun () ->
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra theory ~control ~show:(fun _ -> "<term>") in
      let statement = parse "|(x : ℚ) - y| ≤ max (a : ℚ) b + min a b ∧ (∀z : ℚ. |z| ≤ |z| + 1)" in
      let context = Syntax.variable_set (Kernel.free_variables statement) in
      let instances = Linear_arithmetic.specification_instances algebra ~context ~bound:World.intuitionistic
          [statement] in
      let rec occurs term within = Kernel.alpha_equal term within || match within with
        | Kernel.Application (f, x, _) -> occurs term f || occurs term x
        | Abstraction (_, body, _) -> occurs term body
        | Variable _ | Constant _ -> false in
      check "one instance for each application outside the binder"
        (List.length instances = 3 && List.for_all (fun application ->
             List.exists (fun instance -> occurs (parse application) (Kernel.conclusion instance)) instances)
             ["|(x : ℚ) - y|"; "max (a : ℚ) b"; "min (a : ℚ) b"]);
      check "each instance is a closed constructive theorem"
        (List.for_all (fun instance -> Kernel.hypotheses instance = [] && is_constructive instance) instances));
  run "abs, max and min are read through their specifications by the engine route alone" (fun () ->
      List.iter (fun statement ->
          let accepted = ref false in
          let control = Search_control.start {Search_control.default with trace = Some (fun event ->
              if event.Search_control.engine = "smt engine"
                 && event.message = "kernel replay accepted the engine's refutation" then accepted := true)} in
          check_ok (statement ^ " is proved") (check_document ~control theory (smt_example statement));
          check (statement ^ ": the engine's refutation replayed") !accepted)
        ["|(x₁ : ℚ) - x₃| + |(y₁ : ℚ) - y₃| ≤ (|x₁ - x₂| + |y₁ - y₂|) + (|x₂ - x₃| + |y₂ - y₃|)";
         "|(a : ℚ) + b| ≤ |a| + |b|";
         "max (a : ℚ) b + min a b = a + b";
         "min (a : ℕ) b ≤ max a b"]);
  run "a false comparison of absolute values is a model of the engine" (fun () ->
      let refused = ref false in
      let control = Search_control.start {Search_control.default with trace = Some (fun event ->
          if event.Search_control.engine = "smt engine"
             && event.message = "refused: the engine found a model of the assertions" then refused := true)} in
      (match check_document ~control theory (smt_example "|(x₁ : ℚ) - x₃| ≤ |x₁ - x₂|") with
       | Ok _ -> check "a false comparison was proved" false
       | Error _ -> ());
      check "the instances of the specification lead the engine to a model, not a refutation" !refused);
  (* The engine folds 2 / 3 ⋅ (2 / 3) to 4 / 9, and replay scales out the
     denominators by evaluating 3 ⋅ 3⁻¹ = 1, as no inverse law is
     registered here. *)
  run "a fold of a product of fractions replays without the field's inverse law" (fun () ->
      let checked, messages = smt_messages (field_example
          "0 < 4 ⋅ (2 / 3 ⋅ (2 / 3)) ⋅ x ⋅ d - p ⋅ p ⇒ p ⋅ p < 4 ⋅ (2 / 3 ⋅ (2 / 3)) ⋅ x ⋅ d") in
      check_ok "the comparison is proved" checked;
      check "the engine's refutation replayed"
        (List.mem "kernel replay accepted the engine's refutation" messages));
  (* A product with a negated factor is an uninterpreted term of the
     engine, unrelated to the product without the negation, so that a
     bound on [x / d ⋅ p] said nothing of [-(x / d) ⋅ p] and the search
     spent its whole allowance. The front end states the relation. *)
  run "a product with a negated factor is the negation of the product" (fun () ->
      List.iter (fun statement ->
          let checked, messages = smt_messages (field_example statement) in
          check_ok ("the comparison is proved: " ^ statement) checked;
          check ("the engine's refutation replayed: " ^ statement)
            (List.mem "kernel replay accepted the engine's refutation" messages))
        ["x / d ⋅ p ≤ x ⇒ -x ≤ -(x / d) ⋅ p";
         "x / d ⋅ p ≤ x ⇒ -x ≤ x / d ⋅ -p";
         "x ⋅ p ≤ d ⇒ -x ⋅ -p ≤ d"]);
  run "a model that leaves a power uninterpreted is no countermodel" (fun () ->
      let checked, messages = smt_messages (smt_example "(0 : ℚ) ≤ x ^ 2") in
      check "the comparison is not proved" (Result.is_error checked);
      check "the refusal names the uninterpreted power"
        (List.exists (String.starts_with
                        ~prefix:"refused: the engine found a model only of the assertions with x ^ 2 uninterpreted, \
                                 which is no countermodel") messages));
  (* Without the additive group's laws, replay reads [2 ⋅ p - x] as an
     atom, so quotation must too: a linear reading would propose a Farkas
     combination that replay cannot sum to a contradiction. *)
  run "a subtraction is read only where the additive group's laws are visible" (fun () ->
      let ungrouped = List.filter (fun imported ->
          Theory_name.to_string (Theory.name imported) <> "Algebra.Group.Basic") Fixture.imports in
      let statement = "x ≤ p ⇒ p < 2 ⋅ p - x + 1" in
      let checked, messages = smt_messages (field_example statement) in
      check_ok "with the group's laws, the comparison is proved" checked;
      check "with the group's laws, the engine's refutation replayed"
        (List.mem "kernel replay accepted the engine's refutation" messages);
      let messages = ref [] in
      let control = Search_control.start {Search_control.default with trace = Some (fun event ->
          if event.Search_control.engine = "smt engine" then messages := event.message :: !messages)} in
      match check_document ~control ~imports:ungrouped Fixture.foundation (field_example statement) with
      | Ok _ -> check "without the group's laws, the comparison was proved" false
      | Error diagnostic ->
          check "without the group's laws, the failure is a refusal, not a defect"
            (Diagnostic.code_name diagnostic.code = "proof.failed");
          check "the refusal names the uninterpreted subtraction and who registers the missing law"
            (List.exists (fun message ->
                 String.starts_with ~prefix:"refused: the engine found a model only of the assertions with \
                                             2 ⋅ p - x uninterpreted" message
                 && contains message "Algebra.Group.Basic registers a law that gives it") !messages));
  (* The engine folds [1 + 1 + 1] to [3] and then decides [3 = 0]: the
     decision is a step from the equation whose sides the earlier steps
     rewrote to numerals. *)
  run "an equation folded to numerals is decided by its carrier's laws" (fun () ->
      let checked, messages = smt_messages (field_example "0 < 1 + x ⋅ x ⇒ ¬(1 + 1 + 1 = 0 ∨ 1 + x ⋅ x = 0)") in
      check_ok "the disjunction is refuted" checked;
      check "the engine's refutation replayed"
        (List.mem "kernel replay accepted the engine's refutation" messages));
  (* The integers' law [b ∣ a ⇔ a mod b = 0], registered here, reads [6 ∣ x]
     and [3 ∣ x] as tests of [x mod 6] and [x mod 3]. *)
  run "a divisibility test by a numeral is read by its registered law" (fun () ->
      let divisibility owner =
        "theory Divisibility where\nopen Algebra.Divisibility\nopen Arithmetic.Integer.Basic\n" ^
        owner ^ "open Arithmetic.Integer.Order\n\n" ^
        "example tested:\n    fixes x : ℤ\n    shows 6 ∣ x ⇒ 3 ∣ x\nby smt\n" in
      let checked, messages = smt_messages (divisibility "open Arithmetic.Integer.Division\n") in
      check_ok "with the law's owner imported, the implication is proved" checked;
      check "with the law's owner imported, the engine's refutation replayed"
        (List.mem "kernel replay accepted the engine's refutation" messages);
      let undivided = List.filter (fun imported ->
          Theory_name.to_string (Theory.name imported) <> "Arithmetic.Integer.Division") Fixture.imports in
      let checked = check_document ~imports:undivided Fixture.foundation (divisibility "") in
      check "without it, the tests are atoms and the implication is not proved" (Result.is_error checked));
  (* The universal antecedent is a fact that the refutation needs false, so
     the engine chooses its Skolem witness; the matrix, a disjunction of
     integer equations, is decided by the integers' order laws, so the
     choice is discharged at [I]. *)
  run "a Skolem witness of a decided matrix replays at I" (fun () ->
      let checked, messages = smt_messages
          ("theory Chosen where\nopen Arithmetic.Integer.Basic\nopen Arithmetic.Integer.Order\n\n" ^
           "example chosen:\n    fixes f : ℤ → ℤ\n      and p : prop\n" ^
           "    shows ((∀x. f x = 0 ∨ f x = 1) ⇒ p) ⇒ ¬p ⇒ (∀y. f y = 0) ⇒ ⊥\nby smt\n") in
      check_ok "the refutation is proved" checked;
      check "the engine's refutation replayed"
        (List.mem "kernel replay accepted the engine's refutation" messages));
  (* The floor law [c (f x) ≤ x ∧ x < c (f x + 1)], registered with the
     cast's laws where the floor is defined, reads the integer cast and the
     floor by its shape: a goal wholly in the field is refuted with
     the integer part's clauses, replayed from the law and the cast's laws,
     and a false bound of the floor is a model of the engine. *)
  (* A closed natural written with its constructor, and the integer cast of
     a natural numeral, are read as the numerals they compute to, so that
     [(6 : ℕ) = Zero] is false, [of_nat 3] is the integer [3], and the cast
     of one is the integers' own one. *)
  run "closed naturals by their constructors and casts of numerals are read as numerals" (fun () ->
      let naturals statement =
        "theory ClosedNaturals where\nopen Arithmetic.Integer.Basic\nopen Arithmetic.Integer.Order\n" ^
        "open Arithmetic.Natural.Basic\n\n" ^
        "example closed:\n    fixes x y : ℤ\n    shows " ^ statement ^ "\nby smt\n" in
      List.iter (fun statement ->
          let checked, messages = smt_messages (naturals statement) in
          check_ok (statement ^ " is proved") checked;
          check (statement ^ ": the engine's refutation replayed")
            (List.mem "kernel replay accepted the engine's refutation" messages))
        ["(6 : ℕ) = Zero ∨ x + 5 ≤ y ⇒ x + 5 ≤ y"; "x + of_nat 3 ≤ y ⇒ x + 3 ≤ y";
         "x + of_nat 1 ≤ y ⇒ x < y"; "x + of_nat (Suc Zero) ≤ y ⇒ x < y"]);
  run "the integer cast and the floor are read by the registered floor law" (fun () ->
      let floors statement =
        "theory Floors where\nopen Algebra.Field.Floor\nopen Algebra.Field.Ordered\nopen Arithmetic.Integer.Basic\n" ^
        "open Arithmetic.Integer.Cast\n\n" ^
        "example floored:\n    fixes α : {archimedean_field}\n      and x y : α\n    shows " ^ statement ^ "\nby smt\n" in
      List.iter (fun statement ->
          let checked, messages = smt_messages (floors statement) in
          check_ok (statement ^ " is proved") checked;
          check (statement ^ ": the engine's refutation replayed")
            (List.mem "kernel replay accepted the engine's refutation" messages))
        ["x < 3 ⇒ of_int (floor x) < 3"; "x - 1 < of_int (floor x)";
         "x ≤ y ⇒ of_int (floor x) < y + 1"];
      let checked, messages = smt_messages (floors "of_int (floor x) < x") in
      check "a false bound of the floor is not proved" (Result.is_error checked);
      check "the engine finds a model of its denial"
        (List.mem "refused: the engine found a model of the assertions" messages));
  (* The engine reads the cast [c t] of an integer as [t], so a Farkas
     lemma may combine comparisons of the integers with those of the field:
     replay reads each comparison [a ≤ b] of the integers as [c a ≤ c b]
     and distributes the casts. An integer branch tree over comparisons of
     the field replays there too, its splits and strict facts those of the
     integers its casts read. *)
  run "a Farkas lemma over integers and their casts replays in the field" (fun () ->
      let mixed statement =
        "theory Mixed where\nopen Algebra.Field.Floor\nopen Algebra.Field.Ordered\nopen Arithmetic.Integer.Basic\n" ^
        "open Arithmetic.Integer.Cast\nopen Arithmetic.Integer.Order\n\n" ^
        "example mixed:\n    fixes α : {archimedean_field}\n      and x : α\n      and k : ℤ\n    shows " ^ statement ^
        "\nby smt\n" in
      List.iter (fun statement ->
          let checked, messages = smt_messages (mixed statement) in
          check_ok (statement ^ " is proved") checked;
          check (statement ^ ": the engine's refutation replayed")
            (List.mem "kernel replay accepted the engine's refutation" messages))
        ["k ≤ 2 ⇒ of_int k ≤ (2 : α)"; "floor x ≤ k ⇒ x < of_int k + 1"; "2 ⋅ k ≤ 4 ⇒ of_int k ≤ (2 : α)";
         "k - 1 ≤ -k - 1 ⇒ of_int (-k) ≥ (0 : α)"; "0 < of_int k ⇒ (1 : α) ≤ of_int k";
         "k < floor x ⇒ of_int k + 1 ≤ x"];
      let refused statement expected =
        let checked, messages = smt_messages (mixed statement) in
        check (statement ^ " is not proved") (Result.is_error checked);
        check (statement ^ ": the refusal names " ^ expected)
          (List.exists (fun message -> contains message expected) messages) in
      refused "k ≤ 2 ⇒ of_int k < (2 : α)" "the engine found a model";
      refused "0 < of_int k ⇒ (2 : α) ≤ of_int k" "the engine found a model");
  (* The engine reads the integer test [P x] of the field's law
     [P x ⇔ c (f x) = x] as its own integer test, whose clauses replay by
     that law and the floor law, and a refutation that needs the
     integrality of [x] by an integer branch tree in the field. *)
  run "the integer test is read by its registered law" (fun () ->
      let tested statement =
        "theory Tested where\nopen Algebra.Field.Floor\nopen Algebra.Field.Ordered\nopen Arithmetic.Integer.Basic\n" ^
        "open Arithmetic.Integer.Cast\n\n" ^
        "example tested:\n    fixes α : {archimedean_field}\n      and x : α\n    shows " ^ statement ^
        "\nby smt\n" in
      List.iter (fun statement ->
          let checked, messages = smt_messages (tested statement) in
          check_ok (statement ^ " is proved") checked;
          check (statement ^ ": the engine's refutation replayed")
            (List.mem "kernel replay accepted the engine's refutation" messages))
        ["is_integer x ⇒ of_int (floor x) = x"; "¬is_integer x ⇒ of_int (floor x) ≠ x";
         "¬is_integer x ⇒ of_int (floor x) < x"; "is_integer x ∧ x < 1 ⇒ x ≤ 0";
         "is_integer x ∧ 0 < x ⇒ 1 ≤ x"];
      let refused statement expected =
        let checked, messages = smt_messages (tested statement) in
        check (statement ^ " is not proved") (Result.is_error checked);
        check (statement ^ ": the refusal names " ^ expected)
          (List.exists (fun message -> contains message expected) messages) in
      refused "is_integer x ⇒ x = 0" "the engine found a model";
      refused "is_integer x ∧ x < 1 ⇒ x ≤ -1" "the engine found a model");
  finish ()
