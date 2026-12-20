(* Primitive folds retain exact equations and explicit parameter dependence. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let () =
  run "datatype primitive folds specialise checked recursion" (fun () ->
    let source = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
        "data chain α = End α | Link (chain α)")) in
    let alpha = make_type_variable "α" and beta = make_type_variable "β" in
    let target = Datatype.instantiate [beta,to_type_variable alpha] source in
    let f = make_variable ("f",Syntax.make_function_type (alpha,beta)) and x = make_variable ("x",alpha) in
    let child = make_variable ("child",source.ty) and result = make_variable ("result",target.ty) in
    let cases = [make_abstraction (x,make_application ((List.hd target.constructors).constant,make_application (f,x)));
      Syntax.make_abstractions ([child;result],make_application ((List.nth target.constructors 1).constant,result))] in
    let name = Ident.of_string "map_chain" in
    let mapping,equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
      Datatype_fold.define environment ~name ~parameters:[f] source ~result_type:target.ty ~cases) in
    check "a parameterised fold has independent source and target types"
      (type_equal (type_of mapping) (Syntax.make_function_type (type_of f,Syntax.make_function_type (source.ty,target.ty))));
    let equations = Logic.conjuncts (Logic.specialise f equations) in
    let first = Logic.generalise_list [f;x] (Logic.specialise x (List.hd equations)) in
    let second = Logic.generalise_list [f;child] (Logic.specialise child (List.nth equations 1)) in
    let mapped value = Syntax.make_applications (mapping,[f;value]) in
    let expected_first = Syntax.make_iterated_forall ([f;x],Syntax.make_equation (
      mapped (make_application ((List.hd source.constructors).constant,x)),
      make_application ((List.hd target.constructors).constant,make_application (f,x)))) in
    let expected_second = Syntax.make_iterated_forall ([f;child],Syntax.make_equation (
      mapped (make_application ((List.nth source.constructors 1).constant,child)),
      make_application ((List.nth target.constructors 1).constant,mapped child))) in
    check "fold equations preserve the exact constructor algebra"
      (closed_constructive first && closed_constructive second && Kernel.alpha_equal (conclusion first) expected_first
       && Kernel.alpha_equal (conclusion second) expected_second);
    let snapshot = Environment.snapshot environment in
    invalid_with "folds reject unabstracted free parameters"
      "datatype fold: an algebra operation has an undeclared free parameter"
      (fun () -> Datatype_fold.define environment ~name:(Ident.of_string "bad_free_fold") source ~result_type:target.ty ~cases);
    invalid_with "folds reject incorrectly typed algebra operations"
      "datatype fold: an algebra operation has the wrong type or signature"
      (fun () -> Datatype_fold.define environment ~name:(Ident.of_string "bad_type_fold") ~parameters:[f] source
        ~result_type:target.ty ~cases:[Syntax.truth_term;Syntax.truth_term]);
    check "invalid fold presentations preserve the exact environment" (Environment.snapshot environment == snapshot));
  finish ()
