[@@@warning "+4"]

open Kernel
open Syntax
open Conversion

let define ?(parameters=[]) environment ~name (datatype : Datatype.t) ~result_type ~cases =
  Environment.transaction environment (fun () ->
    let signature = Environment.signature environment in
    if not (context datatype.recursion = [] && hypotheses datatype.recursion = [] && Signature.admits signature datatype.recursion) then
      invalid_arg "datatype fold: the recursion theorem belongs to another signature";
    if not (List.for_all is_variable parameters && List.length parameters = List.length (List.sort_uniq term_compare parameters)) then
      invalid_arg "datatype fold: parameters must be distinct variables";
    if List.length cases <> List.length datatype.constructors then
      invalid_arg "datatype fold: one algebra operation is required per constructor";
    List.iter2 (fun (constructor : Datatype.constructor) operation ->
      let arguments = List.map (Datatype.argument_type datatype.ty) constructor.arguments in
      let recursive_results = List.filter_map (function
          | Datatype.Rec -> Some result_type
          | Nested nesting -> Some (substitute_types [ result_type, to_type_variable nesting.hole ] nesting.body)
          | Field _ -> None) constructor.arguments in
      let expected = List.fold_right (fun domain range -> make_function_type (domain,range)) (arguments @ recursive_results) result_type in
      if not (type_equal (type_of operation) expected && Signature.admits_term signature operation) then
        invalid_arg "datatype fold: an algebra operation has the wrong type or signature";
      if List.exists (fun variable -> not (List.exists (term_equal variable) parameters)) (free_variables operation) then
        invalid_arg "datatype fold: an algebra operation has an undeclared free parameter") datatype.constructors cases;
    let recursion = instantiate_type_variables [result_type,to_type_variable datatype.result_ty] datatype.recursion in
    let unique = beta_rule (Logic.specialise_list cases recursion) in
    let unique = if parameters = [] then unique else Schemas.unique_skolem parameters (Logic.generalise_list parameters unique) in
    let equations = Environment.declare environment (fun signature ->
      new_specification signature (Ident.to_string name) unique) in
    make_constant (Environment.signature environment) (Ident.to_string name,[]),equations)
