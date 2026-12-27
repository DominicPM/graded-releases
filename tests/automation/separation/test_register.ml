(** The [register] declaration: a handler is reached only by its name, and
    the word stays an ordinary name outside the declaration's form. *)
open Graded
open Check

let base = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Sets.Set.Basic"

let checked text = check_document base ("theory Example where\nopen Sets.Set.Basic\n\n" ^ text)

let () =
  run "an unknown handler is refused by name" (fun () ->
      fails_reporting "the handler is named" "register: there is no handler unheard_of"
        (fun () -> success (checked "register unheard_of where\n  star = subset\n")));
  run "register is an ordinary name outside its declaration" (fun () ->
      let theory = (success (checked "def register : set α → set α where\n  register A = A\n\n\
                                      lemma register_identity:\n  shows register A = A\nby (simp add: register.def)\n")).theory in
      check "a definition named register is declared and used as any other name"
        (Option.is_some (Theory.find_fact theory (Ident.of_string "Example.register.def"))
         && List.exists closed_constructive
              (Option.fold ~none:[] ~some:(fun (fact : Theory.fact) -> fact.theorems)
                 (Theory.find_fact theory (Ident.of_string "Example.register_identity")))));
  run "a locale with assumptions and no parameters registers facts over its condition" (fun () ->
      let absurd = Kernel.assume ~context:(Kernel.Context.of_terms []) Syntax.falsity_term in
      let ({terms; facts} : Derivation_registry.bindings) =
        Registration.instantiable ~parameters:[] ~assumptions:[Syntax.falsity_term] {terms = []; facts = ["law", absurd]} in
      let law = List.assoc "law" facts in
      check "the fact rests on no hypothesis" (Kernel.hypotheses law = []);
      check "the fact is stated under the condition"
        (Kernel.alpha_equal (Kernel.conclusion law) (Syntax.make_implication (Syntax.falsity_term, Syntax.falsity_term)));
      check "the instance is the condition"
        (Kernel.alpha_equal (List.assoc Derivation_registry.instance_role terms) Syntax.falsity_term);
      ignore (Derivation_registry.registration (Theory.signature base) ~name:(Ident.of_string "Example.assumed")
                ~type_class:None ~handler:"separation_entailment" ~terms ~facts));
  finish ()
