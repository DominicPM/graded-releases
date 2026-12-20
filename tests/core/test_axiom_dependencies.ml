(** Dependency observation remains honest about erased support, and its cost
    is bounded by the axioms made rather than by a theorem's other support. *)
open Graded
open Check
module K = Graded_trusted.Kernel

let () =
  run "primitive, combined and hidden foundational dependencies retain canonical names" (fun () ->
      let plain = K.reflexivity Syntax.truth_term in
      check "constructive primitive evidence has no axiom dependency" (K.axiom_dependencies plain = []);
      check "raising a grade does not invent an axiom name" (K.axiom_dependencies (K.lift World.classical plain) = []);
      List.iter (fun (name, theorem) ->
          let names = K.axiom_dependencies theorem in
          check (name ^ " names its own axiom, in canonical order")
            (List.mem name names && names = List.sort_uniq String.compare names))
        (K.axioms K.Signature.initial);
      let classical = Option.get (K.axiom K.Signature.initial "excluded_middle") in
      let choice = Option.get (K.axiom K.Signature.initial "unique_choice") in
      check "the actual classical schema retains its name" (K.axiom_dependencies classical = ["excluded_middle"]);
      let combined = K.deduction_antisymmetry choice classical in
      check "combined foundational support is canonical" (K.axiom_dependencies combined = ["excluded_middle"; "unique_choice"]);
      let equation = K.deduction_antisymmetry classical plain in
      let hidden = K.equality_modus_ponens equation classical in
      check "a dependency erased from the visible conclusion is still reported"
        ((K.alpha_compare (K.conclusion hidden) (K.conclusion plain) = 0)
         && K.axiom_dependencies hidden = ["excluded_middle"]));

  run "observing dependencies costs nothing for nonaxiom support" (fun () ->
      (* Many harmless declarations, with no axioms, still constitute real
         nominal support. Build it before opening the observer's allowance. *)
      let signature = ref K.Signature.initial and theorem = ref (K.reflexivity Syntax.truth_term) in
      for index = 0 to 511 do
        let name = "observer_marker_" ^ string_of_int index in
        let next, definition = K.new_basic_definition !signature
            (Syntax.make_equation (K.make_variable (name, K.prop_type), Syntax.truth_term)) in
        signature := next;
        theorem := K.deduction_antisymmetry !theorem definition
      done;
      check "the large support remains admitted and contains no foundational axiom"
        (K.Signature.admits !signature !theorem && K.axiom_dependencies !theorem = []);
      check "a getter does not traverse nonaxiom support: a small allowance suffices"
        (Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> K.axiom_dependencies !theorem) = []);
      let classical = K.deduction_antisymmetry !theorem (Option.get (K.axiom K.Signature.initial "excluded_middle")) in
      check "the axiom among large support is found within the same allowance"
        (Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> K.axiom_dependencies classical) = ["excluded_middle"]));
  finish ()
