[@@@warning "+4"]

open Kernel

let name = "structural_size"

let roles : Derivation_handler.role list = [
  {role = "plus"; description = "the addition of the natural numbers"};
  {role = "less"; description = "the strict order of the natural numbers"};
]

let fail message = Refusal.refuse (name ^ ": " ^ message)

let apply operation arguments = Matching.beta_norm (Syntax.make_applications (operation, arguments))

(* The datatype of the naturals [ν], by shape: a constructor without fields,
   its zero, and one whose only field is recursive, its successor. *)
let naturals environment ty =
  let head = fst (Syntax.destruct_type ty) in
  let shaped (_, (datatype : Datatype.t)) =
    if fst (Syntax.destruct_type datatype.ty) <> head then None
    else match datatype.constructors with
      | [ first; second ] ->
          (match first.arguments, second.arguments with
          | [], [ argument ] when argument = Datatype.Rec -> Some (first.constant, second.constant)
          | [ argument ], [] when argument = Datatype.Rec -> Some (second.constant, first.constant)
          | _ -> None)
      | _ -> None in
  List.find_map shaped (Datatype.datatypes environment)

(* The four statements the size laws are built from, in the variables
   [m], [n] and [p] of [ν]. *)
let statements ~plus ~less ~successor ty =
  let m = make_variable ("m", ty) and n = make_variable ("n", ty) and p = make_variable ("p", ty) in
  let suc value = make_application (successor, value) in
  let below small large = apply less [ small; large ] in
  Syntax.make_iterated_forall ([ m; n ], below m (suc (apply plus [ m; n ]))),
  Syntax.make_iterated_forall ([ m; n; p ],
      Syntax.make_implication (below m (suc n), below m (suc (apply plus [ p; n ])))),
  Syntax.make_forall (m, below m (suc m)),
  Syntax.make_iterated_forall ([ m; n; p ],
      Syntax.make_implication (below m (suc n), below m (suc (apply plus [ n; p ]))))

module Vocabulary = struct
  type t = { plus : term; less : term; zero : term; successor : term; left : thm; step : thm; self : thm; right : thm }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "plus", vocabulary.plus; "less", vocabulary.less; "zero", vocabulary.zero;
                                    "successor", vocabulary.successor ];
      facts = [ "left", vocabulary.left; "step", vocabulary.step; "self", vocabulary.self; "right", vocabulary.right ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { plus = term "plus"; less = term "less"; zero = term "zero"; successor = term "successor";
      left = fact "left"; step = fact "step"; self = fact "self"; right = fact "right" }
end

type vocabulary = Vocabulary.t

let encode = Vocabulary.encode
let decode = Vocabulary.decode

let accept environment ~scope ~type_class ~terms ~facts =
  if Option.is_some type_class then fail "the size is an operation, not an instance: name no class";
  let syntax = Environment.syntax environment in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
  let role name = match List.assoc_opt name terms with
    | Some term -> term
    | None -> fail ("no term is bound to " ^ name) in
  let plus = role "plus" and less = role "less" in
  let ty = match Syntax.as_function_type (type_of plus) with
    | Some (domain, _) -> domain
    | None -> fail "plus must be a function of two arguments" in
  let expect role term expected =
    if not (type_equal (type_of term) expected) then
      fail (Printf.sprintf "%s must have type %s, not %s" role (show_type expected) (show_type (type_of term))) in
  expect "plus" plus (Syntax.make_function_type (ty, Syntax.make_function_type (ty, ty)));
  expect "less" less (Syntax.make_function_type (ty, Syntax.make_function_type (ty, prop_type)));
  let zero, successor = match naturals environment ty with
    | Some constructors -> constructors
    | None ->
        fail (Printf.sprintf "%s must be a datatype with a constructor without fields and one whose only field is recursive"
                (show_type ty)) in
  let bound = List.fold_left (fun bound fact -> World.join bound (grade fact)) World.intuitionistic facts in
  let ss = Simp.addsimps Simp.basic_ss facts in
  let proved statement =
    match Tactics.prove ~bound statement (Reasoner.auto ~ss facts) with
    | theorem -> theorem
    | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> fail ("the facts cited do not prove " ^ show statement) in
  let left, step, self, right = statements ~plus ~less ~successor ty in
  let left = proved left in
  let step = proved step in
  let self = proved self in
  let right = proved right in
  { Vocabulary.plus; less; zero; successor; left; step; self; right }

let derive (vocabulary : Vocabulary.t) (context : Derivation_handler.context) : Derivation_handler.product =
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let datatype = context.datatype in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let refuse message =
    Refusal.refuse (Printf.sprintf "deriving %s for %s: %s" (Ident.basename context.derivation)
                (show_type datatype.ty) message) in
  if Option.is_some context.adopted then refuse "the size is defined by the derivation, not adopted";
  let {Vocabulary.plus; less; zero; successor; left; step; self; right} = vocabulary in
  List.iter (fun law ->
      if not (World.leq (grade law) context.bound) then
        refuse (Printf.sprintf "the facts of the size are at grade %s, beyond the bound %s"
                  (World_name.name (grade law)) (World_name.name context.bound))) [ left; step; self; right ];
  let natural = snd (Syntax.destruct_function_type (type_of successor)) in
  let size_name = Generated_name.member "size" context.name in
  let signature = Syntax.make_function_type (datatype.ty, natural) in
  let recursive = make_variable (Ident.to_string size_name, signature) in
  let suc value = make_application (successor, value) in
  let rec sum = function
    | [] -> zero
    | [ value ] -> value
    | value :: rest -> apply plus [ value; sum rest ] in
  let fields (constructor : Datatype.constructor) =
    List.mapi (fun index argument ->
        make_variable ("x" ^ string_of_int (index + 1), Datatype.argument_type datatype.ty argument), argument)
      constructor.arguments in
  (* The total of a container the datatype is stored in, at the naturals,
     and the law that each of its elements is below the successor of the
     total of a value, which its laws as recorded must prove. *)
  let totals = ref [] in
  let total (nesting : Datatype_registry.nesting) =
    let shown = Printer.string_of_type_in (Printer.options syntax) context.scope
        (Datatype.argument_type datatype.ty (Datatype.Nested nesting)) in
    match List.assq_opt nesting !totals with
    | Some found -> found
    | None ->
        let operation = match nesting.total with
          | Some operation -> operation
          | None -> refuse ("the container of " ^ shown ^ " records no total of its elements; adopt one with total = … where its interface is registered") in
        let member = Kernel.instantiate [ natural, to_type_variable nesting.hole ] nesting.member in
        let values = substitute_types [ natural, to_type_variable nesting.hole ] nesting.body in
        let constant = try Syntax.at_type operation.constant (Syntax.make_function_type (values, natural))
          with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse ("the total of the container of " ^ shown ^ " does not total naturals") in
        let n = make_variable ("n", natural) and v = make_variable ("v", values) in
        let law = Syntax.make_iterated_forall ([ n; v ], Syntax.make_implication (
            Syntax.make_applications (member, [ n; v ]), apply less [ n; suc (make_application (constant, v)) ])) in
        let law = try Container_proof.derive operation.laws law
          with Failure _ | Kernel.Refused _ | Refusal.Refused _ ->
            refuse (Printf.sprintf "the laws recorded with the total of the container of %s do not show %s" shown
                      (Printer.string_of_term_in (Printer.options syntax) context.scope law)) in
        totals := (nesting, (constant, law)) :: !totals;
        constant, law in
  (* The summand of a field in the size of its value: the size of a
     recursive field and the total of the sizes of the values a container
     stores, as the image of its map. *)
  let summand size (field, argument) = match argument with
    | Datatype.Rec -> Some (make_application (size, field))
    | Datatype.Nested (nesting : Datatype_registry.nesting) ->
        let constant, _ = total nesting in
        let map = Kernel.instantiate [ datatype.ty, to_type_variable nesting.hole; natural, to_type_variable nesting.target ]
            nesting.map in
        Some (make_application (constant, Syntax.make_applications (map, [ size; field ])))
    | Datatype.Field _ -> None in
  let children size fields = List.filter_map (summand size) fields in
  let body size fields = match children size fields with
    | [] -> suc zero
    | children -> suc (sum children) in
  let clause (constructor : Datatype.constructor) =
    let fields = fields constructor in
    { Definition_spec.quantified = [];
      arguments = [ Definition_spec.Constructor (constructor.constant,
                                                  List.map (fun (field, _) ->
                                                      Definition_spec.Variable (Syntax.destruct_variable field)) fields) ];
      body = body recursive fields } in
  let spec = { Definition_spec.name = size_name; signature; context = [];
               clauses = List.map clause datatype.constructors } in
  let defined = Definition.define_function environment spec in
  let size = make_constant_at_type (Environment.signature environment) (Ident.to_string size_name, signature) in
  let equations = Logic.conjuncts defined.equations in
  (* [b < S (s₁ + (… + sₘ))] for a bound [b] of the summand [sⱼ]: [sⱼ]
     itself, from the first statement, or the third for the last summand,
     or else [b] with [base], [⊢ b < S sⱼ], widened by the fourth to the
     suffix of the sum starting with [sⱼ]; then the second for each earlier
     summand. *)
  let below children index ~bound ~base =
    let child = Internal_error.nth children index in
    let suffix = List.filteri (fun other _ -> other > index) children in
    let innermost = match base, suffix with
      | None, [] -> Logic.specialise child self
      | None, _ -> Logic.specialise_list [ child; sum suffix ] left
      | Some base, [] -> base
      | Some base, _ -> Logic.modus_ponens (Logic.specialise_list [ bound; child; sum suffix ] right) base in
    List.fold_left (fun theorem earlier ->
        let rest = List.filteri (fun other _ -> other > earlier) children in
        Logic.modus_ponens (Logic.specialise_list [ bound; sum rest; Internal_error.nth children earlier ] step) theorem)
      innermost (List.rev (List.init index Fun.id)) in
  let compared what statement tactic =
    try Tactics.prove ~bound:context.bound statement tactic
    with Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("the size of " ^ what ^ " could not be compared: " ^ message) in
  (* Each recursive field is below its value, and so is each value stored
     in a nested field: [size t < size (C … ts …)] where [member t ts]. *)
  let child_facts, member_facts = List.split (List.map (fun (constructor : Datatype.constructor) ->
      let fields = fields constructor in
      let summands = List.filter_map (fun field -> Option.map (fun term -> field, term) (summand size field)) fields in
      let children = List.map snd summands in
      let value = Syntax.make_applications (constructor.constant, List.map fst fields) in
      let introduce = Tactics.(every (List.map (fun _ -> gen_tac) fields)) in
      List.partition_map (fun (index, ((field, argument), child)) ->
          match argument with
          | Datatype.Nested (nesting : Datatype_registry.nesting) ->
              let _, law = total nesting in
              let t = variant (List.map fst fields) (make_variable ("t", datatype.ty)) in
              let member = Syntax.make_applications (Kernel.instantiate [ datatype.ty, to_type_variable nesting.hole ] nesting.member,
                                                     [ t; field ]) in
              let member_map = instantiate_type_variables
                  [ datatype.ty, to_type_variable nesting.hole; natural, to_type_variable nesting.target ] nesting.member_map in
              let sized = make_application (size, t) in
              let base = Logic.undischarge (Container_proof.derive [ member_map; law ]
                                              (Syntax.make_implication (member, apply less [ sized; suc child ]))) in
              let statement = Syntax.make_iterated_forall (List.map fst fields @ [ t ], Syntax.make_implication (
                  member, apply less [ sized; make_application (size, value) ])) in
              Right (compared ("a value stored in " ^ Ident.basename constructor.name) statement
                       Tactics.(introduce >> gen_tac >> disch_tac >> rewrite_tac equations
                                >> accept_tac (below children index ~bound:sized ~base:(Some base))))
          | Datatype.Field _ | Rec ->
              let statement = Syntax.make_iterated_forall (List.map fst fields, apply less [ child; make_application (size, value) ]) in
              Left (compared "a child" statement
                      Tactics.(introduce >> rewrite_tac equations >> accept_tac (below children index ~bound:child ~base:None))))
        (List.mapi (fun index summand -> index, summand) summands)) datatype.constructors) in
  let published name facts = match List.concat facts with
    | [] -> []
    | facts -> [ Generated_name.member name context.name, facts, [] ] in
  { instances = []; operations = [ "size", size ]; laws = [ "simps", defined.equations ];
    facts = (Generated_name.member "simps" size_name, equations, [ Attribute.Simp ])
            :: published "size_child" child_facts @ published "size_member" member_facts }
