[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

(* The arity of a definition with the given number of parameters, counting
   its body's leading abstractions, and the type within them. *)
let leading count body =
  let bindings, body = Functional_ir.lambdas body in
  count + List.length bindings, body.Functional_ir.ty

let lower_all program ~lower =
  let control = control (Rust_program.context program) and input = input (Rust_program.context program) in
  let {Rust_program.values; constants; clone_requirements; static_requirements; callable_requirements;
       shared_parameters; lent_parameters; lent_callback_arguments; callable_results; parameter_types; opaque_results; settled; _} = Rust_program.tables program in
  (* The functions of a call cycle are lowered together, until the Clone
     and static bounds each of them requires of the others' type variables
     settle; a call's arity and result are known before any is lowered. *)
  let cycle (definition : Functional_program.definition) = match definition.recursion with
    | Some receipt when List.compare_length_with (Functional_recursion.group receipt) 1 > 0 ->
        Functional_recursion.group receipt
    | _ -> [] in
  (* A call of a shared instance runs its generic definition's item, whose
     Clone and static bounds on a type parameter become bounds on the
     variables of the type the instance substitutes for it. *)
  let share instance generic =
    let definition = List.find (fun (definition : Functional_program.definition) ->
        term_equal definition.code.source instance) input.source.order in
    let substitution = Syntax.type_match (type_of generic) (type_of instance) [] in
    let carried names = Names.fold (fun name found ->
        Names.union found (Names.of_list (Type_parameters.names ~control (substitute_types substitution (make_type_variable name)))))
        names Names.empty in
    callable_results := Terms.add instance
        (leading (List.length definition.code.parameters) definition.code.body) !callable_results;
    Option.iter (fun types -> parameter_types := Terms.add instance types !parameter_types)
      (Terms.find_opt generic !parameter_types);
    clone_requirements := Terms.add instance (carried (Terms.find generic !clone_requirements)) !clone_requirements;
    static_requirements := Terms.add instance (carried (Terms.find generic !static_requirements)) !static_requirements;
    Option.iter (fun requirements -> callable_requirements := Terms.add instance requirements !callable_requirements)
      (Terms.find_opt generic !callable_requirements);
    Option.iter (fun shared -> shared_parameters := Terms.add instance shared !shared_parameters)
      (Terms.find_opt generic !shared_parameters);
    Option.iter (fun lent -> lent_parameters := Terms.add instance lent !lent_parameters)
      (Terms.find_opt generic !lent_parameters);
    Option.iter (fun lent -> lent_callback_arguments := Terms.add instance lent !lent_callback_arguments)
      (Terms.find_opt generic !lent_callback_arguments);
    values := Terms.add instance (Terms.find generic !values) !values;
    List.iter (fun table -> if Terms.mem generic !table then table := Terms.add instance () !table)
      [opaque_results; settled; constants] in
let shared_instances = Functional_program.shared_instances ~control input.source in
let rec lower_all = function
    | [] -> []
    | (definition : Functional_program.definition) :: rest when cycle definition <> [] ->
        let group = cycle definition in
        let members, rest = List.partition (fun (other : Functional_program.definition) ->
            List.exists (term_equal other.code.source) group) (definition :: rest) in
        List.iter (fun (member : Functional_program.definition) ->
            callable_results := Terms.add member.code.source
                (leading (List.length member.code.parameters) member.code.body) !callable_results;
            parameter_types := Terms.add member.code.source (List.map (fun (binding : Functional_ir.binding) -> binding.ty)
                (member.code.parameters @ fst (Functional_ir.lambdas member.code.body))) !parameter_types;
            clone_requirements := Terms.add member.code.source Names.empty !clone_requirements;
            static_requirements := Terms.add member.code.source Names.empty !static_requirements) members;
        (* A member's calls lend the parameters its callee borrows, so
           those settle too. *)
        let requirements () = List.map (fun (member : Functional_program.definition) ->
            Terms.find member.code.source !clone_requirements, Terms.find member.code.source !static_requirements,
            (Terms.find_opt member.code.source !lent_parameters,
             Terms.find_opt member.code.source !lent_callback_arguments)) members in
        let rec settle bound =
          let before = requirements () in
          let lowered = List.filter_map lower members in
          if List.equal (fun (clone, static, lent) (clone', static', lent') ->
                 Names.equal clone clone' && Names.equal static static' && lent = lent')
              before (requirements ()) || bound = 0 then lowered
          else settle (bound - 1) in
        let lowered = settle (List.length (Type_parameters.names ~control (type_of definition.code.source)) * 2 + List.length members + 1) in
        lowered @ lower_all rest
    | definition :: rest ->
        match lower definition with
        | None -> lower_all rest
        | Some lowered ->
            List.iter (fun (instance, generic) -> if term_equal generic definition.code.source then share instance generic)
              shared_instances;
            lowered :: lower_all rest in
lower_all
