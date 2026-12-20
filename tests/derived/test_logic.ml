(* The derived natural-deduction rules: the bookkeeping of witnesses and
   contexts, and the arguments they refuse. *)

open Graded
open Kernel
open Syntax
open Conversion
open Logic
open Check

let contracted_quantifier make x predicate =
  make_application (operator (make (x,make_application (predicate,x))),predicate)

let () =
  run "unused cuts preserve their target theorem without context or grade contamination" (fun () ->
      let witness = make_variable ("unused_witness", alpha_type) in
      let p = make_variable ("unrelated", prop_type) in
      let axiom = Option.get (Kernel.axiom Kernel.Signature.initial "excluded_middle") in
      let classical = weaken [witness] axiom in
      List.iter (fun target ->
          List.iter (fun unused ->
              let result = cut_hypothesis unused target in
              check "an absent cut returns the original physical theorem" (result == target);
              check "unused evidence does not change actual grade or axiom dependencies"
                (World.equal (grade result) (grade target)
                 && Kernel.axiom_dependencies result = Kernel.axiom_dependencies target);
              check "unused evidence does not add a witness or hypothesis"
                (List.equal term_equal (context result) (context target)
                 && List.equal alpha_equal (hypotheses result) (hypotheses target)))
            [reflexive witness; classical]) [truth; assumption p; axiom]);
  run "a present alpha-equivalent cut retains every real dependency" (fun () ->
      let witness = make_variable ("used_witness", alpha_type) in
      let premise = make_variable ("premise", prop_type)
      and retained = make_variable ("retained", prop_type) in
      let axiom = Option.get (Kernel.axiom Kernel.Signature.initial "excluded_middle") in
      let binders, _ = strip_forall (conclusion axiom) in
      let renamed = rename_outer_universals
          (List.mapi (fun index variable -> make_variable ("renamed_" ^ string_of_int index, type_of variable)) binders) axiom in
      check "the test uses structurally different alpha-equivalent propositions"
        (not (term_equal (conclusion axiom) (conclusion renamed))
         && alpha_equal (conclusion axiom) (conclusion renamed));
      let supplied = weaken [witness] (add_assum premise axiom) in
      let target = add_assum retained (assumption (conclusion renamed)) in
      let result = cut_hypothesis supplied target in
      check "the advertised hypothesis is discharged by alpha-equivalence"
        (alpha_equal (conclusion result) (conclusion target)
         && not (List.exists (alpha_equal (conclusion axiom)) (hypotheses result)));
      check "both actual assumption sets remain"
        (List.equal alpha_equal (hypotheses result) (List.sort_uniq Kernel.alpha_compare [premise; retained]));
      check "the needed classical axiom and explicit witness remain"
        (World.equal (grade result) World.classical
         && Kernel.axiom_dependencies result = Kernel.axiom_dependencies supplied
         && List.mem witness (context result));
      check "the resulting proof is admitted in its actual signature"
        (Kernel.Signature.admits Kernel.Signature.initial result));
  run "existential introduction accepts an eta-contracted predicate" (fun () ->
      let x = make_variable ("x",alpha_type) and predicate = make_variable ("P",make_function_type (alpha_type,prop_type)) in
      let member = make_application (predicate,x) in
      let existential = contracted_quantifier make_exists x predicate in
      List.iter (fun (world, bound) ->
        let evidence = lift bound (assumption member) in
        let introduced = exists existential x evidence in
        check ("the exact existential predicate is retained at " ^ world) (alpha_equal (conclusion introduced) existential);
        check ("introduction retains context and hypotheses at " ^ world)
          (List.equal term_equal (context introduced) (context evidence)
           && List.equal alpha_equal (hypotheses introduced) (hypotheses evidence));
        check ("introduction retains the premise's world at " ^ world) (World.equal (grade introduced) bound))
        ["the constructive world", World.intuitionistic; "the classical world", World.classical]);
  run "universal specialisation accepts an eta-contracted predicate" (fun () ->
      let x = make_variable ("x",alpha_type) and predicate = make_variable ("P",make_function_type (alpha_type,prop_type)) in
      let universal = contracted_quantifier make_forall x predicate in
      let specialised = specialise x (lift (World.classical) (assumption universal)) in
      check "specialisation applies the predicate to its witness"
        (alpha_equal (conclusion specialised) (make_application (predicate,x)) && List.equal alpha_equal (hypotheses specialised) [universal]);
      check "specialisation retains its context and world"
        (List.equal term_equal (context specialised) (free_set (make_application (predicate,x)))
         && World.equal (grade specialised) (World.classical)));
  run "existential elimination accepts eta-contracted predicates without escaping witnesses" (fun () ->
      let x = make_variable ("x",alpha_type) and y = make_variable ("y",alpha_type) in
      let predicate = make_variable ("P",make_function_type (alpha_type,prop_type)) and q = make_variable ("Q",prop_type) in
      let existential = contracted_quantifier make_exists x predicate in
      let member = make_application (predicate,y) in
      let eliminated = choose y (lift (World.classical) (assumption existential))
          (add_assum member (assumption q)) in
      check "elimination discharges only its witness assumption"
        (same_theorem eliminated (lift (World.classical) (add_assum existential (assumption q))));
      refused_with "the conclusion cannot expose the witness" "choose: the witness escapes" (fun () ->
          choose y (assumption existential) (assumption member));
      refused_with "another hypothesis cannot expose the witness" "choose: the witness occurs in a hypothesis" (fun () ->
          choose y (assumption existential) (add_assum (make_equation (y,x)) (add_assum member (assumption q)))));
  run "unique existence rules accept eta-contracted predicates" (fun () ->
      let x = make_variable ("x",alpha_type) and y = make_variable ("y",alpha_type) in
      let predicate = make_variable ("P",make_function_type (alpha_type,prop_type)) in
      let existential = contracted_quantifier make_exists x predicate
      and unique = contracted_quantifier make_unique_exists x predicate in
      let premise = lift (World.classical) (assumption unique) in
      let existent = existence premise and distinct = uniqueness premise in
      let unique_property = make_forall (x,make_forall (y,make_implication
          (make_conjunction (make_application (predicate,x),make_application (predicate,y)),make_equation (x,y)))) in
      check "existence retains the contracted predicate" (alpha_equal (conclusion existent) existential);
      check "uniqueness retains the predicate's meaning" (alpha_equal (conclusion distinct) unique_property);
      check "unique elimination retains hypotheses and world"
        (List.equal alpha_equal (hypotheses existent) [unique] && List.equal alpha_equal (hypotheses distinct) [unique]
         && World.equal (grade existent) (World.classical)
         && World.equal (grade distinct) (World.classical));
      let introduced = uexists_intro (assumption existential) (assumption unique_property) in
      check "unique introduction retains the exact contracted predicate" (alpha_equal (conclusion introduced) unique));
  run "matching several witnesses preserves their simultaneous types" (fun () ->
      let gamma_type = make_type_variable "γ" in
      let x = make_variable ("x", alpha_type) and y = make_variable ("y", beta_type) in
      let source = generalise_list [x; y] (conj (reflexive x) (reflexive y)) in
      let first = make_variable ("first", make_function_type (beta_type, gamma_type))
      and second = make_variable ("second", gamma_type) in
      let expected = make_conjunction (make_equation (first, first), make_equation (second, second)) in
      let result = specialise_matching_list [first; second] source in
      check "later matching does not retype the first witness"
        (alpha_equal (conclusion result) expected);
      check "both supplied witnesses retain their exact context types"
        (List.equal term_equal (context result) (free_set expected));
      check "simultaneous specialisation retains its constructive certificate"
        (World.equal (grade result) World.intuitionistic && hypotheses result = []));
  run "matching witnesses rejects incompatible shared type instances" (fun () ->
      let x = make_variable ("x", alpha_type) and y = make_variable ("y", alpha_type) in
      let source = generalise_list [x; y] (conj (reflexive x) (reflexive y)) in
      refused_with "a shared source type must match both actual witness types"
        "type matching: a type variable would stand for two different types"
        (fun () -> specialise_matching_list [x; zero_term] source));
  run "counted operands" (fun () ->
      let conjunction = assumption (make_conjunction (pv, make_conjunction (qv, rv))) in
      check_eq "no conjuncts of zero parts" ~show:string_of_int 0 (List.length (conj_parts 0 conjunction));
      check "one part is the theorem itself" (match conj_parts 1 conjunction with [one] -> one == conjunction | _ -> false);
      check "three parts" (List.equal equal_term (List.map conclusion (conj_parts 3 conjunction)) [pv; qv; rv]);
      check "no operands of zero parts" (List.is_empty (Syntax.split_n destruct_conjunction 0 (conclusion conjunction)));
      check "two operands keep the right-nested rest"
        (List.equal equal_term (Syntax.split_n destruct_conjunction 2 (conclusion conjunction)) [pv; make_conjunction (qv, rv)]);
      invalid_with "a negative count is rejected" "conj_parts: negative count"
        (fun () -> conj_parts (-1) conjunction));
  run "disjunct injection" (fun () ->
      let ds = [pv; qv; rv] in
      check "the middle disjunct" (alpha_equal (conclusion (disj_inject ds 1 (assumption qv))) (Syntax.make_disjunctions ds));
      check "the last disjunct" (alpha_equal (conclusion (disj_inject ds 2 (assumption rv))) (Syntax.make_disjunctions ds));
      refused_with "an index past the end is rejected" "disj_inject: no disjunct 3 among 3"
        (fun () -> disj_inject ds 3 (assumption rv));
      refused_with "a negative index is rejected" "disj_inject: no disjunct -1 among 3"
        (fun () -> disj_inject ds (-1) (assumption pv));
      refused_with "the theorem must prove the chosen disjunct" "disj_inject: the theorem does not prove disjunct 0"
        (fun () -> disj_inject ds 0 (assumption qv)));
  run "specialisation previews retain exact hygienic parameters" (fun () ->
      let x = make_variable ("x", alpha_type) and y = make_variable ("y", alpha_type) in
      let shadowed = generalise x (generalise x (reflexive x)) in
      let cases = [shadowed; generalise x (reflexive y); generalise_list [x; y] (conj (reflexive x) (reflexive y))] in
      let other_type_x = make_variable ("x", make_function_type (alpha_type, alpha_type)) in
      List.iter (fun theorem ->
          let parameters, statement = specialise_all_preview [other_type_x] theorem in
          let actual_parameters, actual = specialise_all_variables [other_type_x] theorem in
          check "preview parameters equal those of the checked derivation"
            (List.equal term_equal parameters actual_parameters);
          check "shadowing and contextual variables predict the actual specialised statement"
            (alpha_equal statement (conclusion actual));
          let exact = List.fold_left (fun theorem parameter -> specialise parameter theorem) theorem parameters in
          check "the retained parameters reconstruct the identical statement"
            (alpha_equal statement (conclusion exact));
          check "names are fresh even across different types"
            (List.for_all (fun parameter -> fst (destruct_variable parameter) <> "x") parameters)) cases);
  run "outer universals are renamed positionally" (fun () ->
      let x = make_variable ("x",alpha_type) and y = make_variable ("y",alpha_type) and z = make_variable ("z",alpha_type) in
      let both = generalise_list [x; y] (conj (reflexive x) (reflexive y)) in
      let renamed = rename_outer_universals [z; x] both in
      check "each binder takes its new variable, in order"
        (alpha_equal (conclusion renamed) (make_forall (z, make_forall (x, make_conjunction (make_equation (z, z), make_equation (x, x))))));
      check "the statement is the same up to the names of bound variables" (alpha_equal (conclusion renamed) (conclusion both));
      check "a theorem is renamed to itself" (alpha_equal (conclusion (rename_outer_universals [x; y] both)) (conclusion both));
      (* [∀x. ∀x. x = x]: the outer binder is vacuous. *)
      let shadowed = generalise x (generalise x (reflexive x)) in
      let renamed = rename_outer_universals [y; z] shadowed in
      check "of binders sharing a variable, the innermost is the one the body means"
        (alpha_equal (conclusion renamed) (make_forall (y, make_forall (z, make_equation (z, z)))));
      check "an outer binder renamed to the shared variable's own name keeps the inner meaning"
        (alpha_equal (conclusion (rename_outer_universals [y; x] shadowed)) (make_forall (y, make_forall (x, make_equation (x, x)))));
      invalid_with "a mismatched list is refused" "rename_outer_universals: one new variable for each outer universal"
        (fun () -> rename_outer_universals [y] both));
  finish ()
