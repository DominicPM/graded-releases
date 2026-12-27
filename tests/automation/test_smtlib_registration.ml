(** The [register smtlib_vocabulary] declaration: the laws that a proof of
    an SMT-LIB script's statement cites are placed in their roles by the
    shape of their statements, and a term or fact that does not fit its role
    is refused, naming it. The smt method relates a condition decided by
    the vocabulary's drop to the condition by its law, where the goal's
    grade admits the law's. *)
open Graded
open Check

let foundation = Foundation.create (Bootstrap.create ())

let base =
  Theory.import ~name:(Theory_name.of_string "Vocabulary") foundation
    (Library_fixture.load_all foundation
       ["Arithmetic.Integer.Basic"; "Arithmetic.Integer.Equality"; "Arithmetic.Integer.Order"; "Data.Boolean.Basic";
        "Foundations.ClassicalBoolean"; "Foundations.DecidableEquality"; "Order.Linear"])

let header = "theory Example where\nopen Arithmetic.Integer.Basic\nopen Arithmetic.Integer.Equality\n\
              open Arithmetic.Integer.Order\nopen Data.Boolean.Basic\nopen Foundations.ClassicalBoolean\n\
              open Foundations.DecidableEquality\nopen Order.Linear\n\n"

(* The decisions are bound at the integers, where a statement decides;
   [after] follows the declaration. *)
let checked ?(less = "(compare_less : ℤ → ℤ → bool)") ?(after = "") laws =
  check_document base (header ^ "register smtlib_vocabulary where\n  less = " ^ less ^ ",\n  \
                                 less_equal = (compare : ℤ → ℤ → bool),\n  \
                                 equal = (equal : ℤ → ℤ → bool),\n  lift = lift,\n  drop = drop\n\
                                 using " ^ laws ^ "\n" ^ after)

let laws = "compare_less_true compare_true equal_true lift.simps lift_drop"

(* A lemma at a grade proved by smt after the vocabulary's declaration: a
   choice between [a] and [b] by a condition [p] decided by drop. *)
let chosen grade =
  checked laws ~after:("\nlemma " ^ grade ^ "chosen:\n  fixes p : prop\n    and a b : α\n  assumes p\n  \
                        shows (if drop p then a else b) = a\nusing assms\nby smt\n")

let () =
  run "each law is placed in its role" (fun () ->
      let theory = (success (checked laws)).Theory_document.theory in
      let registry = Environment.derivations (Environment.create (Theory.environment theory)) in
      let registration = Option.get (Derivation_registry.find registry (Ident.of_string "Example.smtlib_vocabulary")) in
      let law name = List.hd (Option.get (Theory.resolve_fact theory (Ident.of_string name))).theorems in
      let lift = List.concat_map Logic.conjuncts
          (Option.get (Theory.resolve_fact theory (Ident.of_string "lift.simps"))).theorems in
      List.iter (fun (role, expected) ->
          check ("the law " ^ role) (same_theorem (Derivation_registry.fact registration role) expected))
        ["less", law "compare_less_true"; "less_equal", law "compare_true"; "equal", law "equal_true";
         "lift_true", List.nth lift 0; "lift_false", List.nth lift 1; "drop", law "lift_drop"];
      check "the roles are the laws a statement names"
        (List.map fst registration.facts = Smtlib_registration.laws));
  run "a law of the wrong shape for its role is refused" (fun () ->
      fails_reporting "the role and its shape are named"
        "the law of less must state (less x y = t) ⇔ x < y, not"
        (fun () -> success (checked "compare_less_false compare_true equal_true lift.simps lift_drop")));
  run "a missing law is refused by role" (fun () ->
      fails_reporting "the law is named" "no fact given is the law drop, lift (drop p) ⇔ p"
        (fun () -> success (checked "compare_less_true compare_true equal_true lift.simps")));
  run "a law given twice is refused" (fun () ->
      fails_reporting "the law is named" "two facts are given for the law equal"
        (fun () -> success (checked (laws ^ " equal_true"))));
  run "a fact of none of the shapes is refused" (fun () ->
      fails_reporting "the fact is named" "is none of its laws"
        (fun () -> success (checked (laws ^ " lift_injective"))));
  run "a law of another decision is refused" (fun () ->
      fails_reporting "the decision is named" "which is none of the decisions less, less_equal, equal"
        (fun () -> success (checked (laws ^ " unequal_true"))));
  run "a term of the wrong type is refused by role" (fun () ->
      fails_reporting "the role is named" "less = lift must have type α → α → bool"
        (fun () -> success (checked ~less:"lift" laws)));
  run "smt links a condition decided by drop to the condition by the vocabulary's law" (fun () ->
      let theory = (success (chosen "(at grade C) ")).Theory_document.theory in
      let theorem = List.hd (Option.get (Theory.resolve_fact theory (Ident.of_string "chosen"))).theorems in
      check "the choice is proved at the grade its lemma states, within C"
        (World.leq (Kernel.grade theorem) World.classical && Kernel.hypotheses theorem = []));
  run "the law of drop is not asserted where the goal's grade does not admit it" (fun () ->
      fails_reporting "the engine finds a model" "smt: the engine found a model of the assertions"
        (fun () -> success (chosen "")));
  finish ()
