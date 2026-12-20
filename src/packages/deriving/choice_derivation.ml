[@@@warning "+4"]

open Kernel

let name = "structural_choice"

let roles : Derivation_handler.role list =
  [ { role = "select";
      description = "the selection of a listed value by a choice, of type α → list α → δ → α, with δ the method's argument" } ]

let fail message = Refusal.refuse (name ^ ": " ^ message)

(* The work any one automated step of a derivation may do. *)
let budget = 100_000

(* The class's method [m : δ → α] and its law [∃d. m d = x], checked by
   shape, with the positions of the dictionary and the value among the
   law's universals. *)
type shape = {
  class_ : Type_class.t;
  operation : Type_class.operation;
  source : simple_type;  (** [δ], the method's argument. *)
  law : thm;  (** [⊢ ∀…. ∃d. m dictionary d = x], its universals in their own order. *)
  dictionary_at : int;
  value_at : int;
}

let shape ~type_class =
  let class_ : Type_class.t = match type_class with
    | Some class_ -> class_
    | None -> fail "the derivation declares instances of a class: name the class after derivation" in
  let class_name = Ident.basename class_.name in
  let operation, law = match class_.superclasses, class_.methods, class_.laws with
    | [], [ operation ], [ (_, law) ] -> operation, law
    | _ -> fail ("class " ^ class_name ^ " must have one method, one law and no superclasses") in
  let method_name = Ident.basename operation.name in
  let source = match Syntax.as_function_type operation.ty with
    | Some (source, target) when Kernel.type_equal target class_.parameter
                          && not (List.exists (Kernel.type_equal class_.parameter) (Kernel.type_variables source)) -> source
    | Some _ | None ->
        fail ("the method of " ^ class_name ^ " must map a type not mentioning the class's parameter to it") in
  let law = Logic.generalise_all law in
  let wrong () = fail ("the law of " ^ class_name ^ " must state ∃d. " ^ method_name ^ " d = x") in
  let variables, body = Syntax.strip_forall (conclusion law) in
  if not (Syntax.is_exists body) then wrong ();
  let digits, equation = Syntax.destruct_exists body in
  if not (Syntax.is_equation equation) then wrong ();
  let chosen, value = Syntax.destruct_equation equation in
  let position term = match List.find_index (Kernel.alpha_equal term) variables with
    | Some index -> index
    | None -> wrong () in
  match Syntax.strip_applications chosen with
  | applied, [ dictionary; argument ] when Kernel.alpha_equal applied operation.constant && Kernel.alpha_equal argument digits ->
      { class_; operation; source; law; dictionary_at = position dictionary; value_at = position value }
  | _ -> wrong ()

(* The law of the selection, [∀…. x ∈ values ⇒ ∃d. select fallback values d = x],
   with the membership constant and the positions of the fallback, the list
   and the value among its universals. *)
type listed = { fact : thm; membership : term; fallback_at : int; values_at : int; listed_at : int }

let listed ~select fact =
  let fact = Logic.generalise_all fact in
  let variables, body = Syntax.strip_forall (conclusion fact) in
  let position term = List.find_index (Kernel.alpha_equal term) variables in
  if not (Syntax.is_implication body) then None
  else
    let premise, consequence = Syntax.destruct_implication body in
    if not (Syntax.is_exists consequence) then None
    else
      let digits, equation = Syntax.destruct_exists consequence in
      if not (Syntax.is_equation equation) then None
      else
        let selected, value = Syntax.destruct_equation equation in
        match Syntax.strip_applications selected, Syntax.strip_applications premise with
        | (applied, [ fallback; values; argument ]), (membership, [ element; list ])
          when Syntax.is_constant applied && fst (Syntax.destruct_constant applied) = fst (Syntax.destruct_constant select)
               && Kernel.alpha_equal argument digits && Syntax.is_constant membership
               && Kernel.alpha_equal element value && Kernel.alpha_equal list values ->
            (match position fallback, position values, position value with
             | Some fallback_at, Some values_at, Some listed_at -> Some { fact; membership; fallback_at; values_at; listed_at }
             | _ -> None)
        | _ -> None

(* The membership law of a nonempty list, [∀…. x ∈ c h t = (x = h ∨ x ∈ t)],
   with its list constructor and the positions of [x], [h] and [t]. *)
type cons = { rule : thm; cons : term; element_at : int; head_at : int; tail_at : int }

let cons ~membership fact =
  let fact = Logic.generalise_all fact in
  let variables, body = Syntax.strip_forall (conclusion fact) in
  let position term = List.find_index (Kernel.alpha_equal term) variables in
  if not (Syntax.is_equation body) then None
  else
    let left, right = Syntax.destruct_equation body in
    match Syntax.strip_applications left with
    | applied, [ element; list ] when Syntax.is_constant applied
                                      && fst (Syntax.destruct_constant applied) = fst (Syntax.destruct_constant membership) ->
        (match Syntax.strip_applications list with
         | cons, [ head; tail ] when Syntax.is_constant cons ->
             let expected = Syntax.make_disjunction (Syntax.make_equation (element, head),
                                                     Syntax.make_applications (applied, [ element; tail ])) in
             if not (Kernel.alpha_equal right expected) then None
             else (match position element, position head, position tail with
                 | Some element_at, Some head_at, Some tail_at -> Some { rule = fact; cons; element_at; head_at; tail_at }
                 | _ -> None)
         | _ -> None)
    | _ -> None

module Vocabulary = struct
  type t = {
    method_ : term;
    select : term;
    membership : term;
    cons : term;
    law : thm;
    listed : thm;
    member_cons : thm;
  }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "method", vocabulary.method_; "select", vocabulary.select;
                                    "membership", vocabulary.membership; "cons", vocabulary.cons ];
      facts = [ "law", vocabulary.law; "listed", vocabulary.listed; "member_cons", vocabulary.member_cons ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { method_ = term "method"; select = term "select"; membership = term "membership"; cons = term "cons";
      law = fact "law"; listed = fact "listed"; member_cons = fact "member_cons" }
end

type vocabulary = Vocabulary.t

let encode = Vocabulary.encode
let decode = Vocabulary.decode

let accept environment ~scope ~type_class ~terms ~facts =
  let shape = shape ~type_class in
  let syntax = Environment.syntax environment in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  let select = match List.assoc_opt "select" terms with
    | Some select when Syntax.is_constant select -> select
    | Some _ -> fail "select must be a constant"
    | None -> fail "the role select is not bound" in
  (match Syntax.as_function_type (Kernel.type_of select) with
   | Some (element, rest) ->
       let list, rest = Syntax.destruct_function_type rest in
       let source, result = Syntax.destruct_function_type rest in
       if not (Kernel.type_equal element result && Kernel.type_equal source shape.source
               && Syntax.is_type_application list
               && (match Syntax.destruct_type list with _, [ argument ] -> Kernel.type_equal argument element | _ -> false))
       then fail ("select must have type α → list α → " ^ show_type shape.source ^ " → α")
   | None -> fail ("select must have type α → list α → " ^ show_type shape.source ^ " → α"));
  let listed = match List.find_map (listed ~select) facts with
    | Some listed -> listed
    | None -> fail "no fact given states x ∈ values ⇒ ∃d. select fallback values d = x" in
  let cons = match List.find_map (cons ~membership:listed.membership) facts with
    | Some cons -> cons
    | None -> fail "no fact given states the membership of a nonempty list, x ∈ h # t ⇔ x = h ∨ x ∈ t" in
  { Vocabulary.method_ = shape.operation.constant; select; membership = listed.membership; cons = cons.cons;
    law = shape.law; listed = listed.fact; member_cons = cons.rule }

let member name suffix = Ident.make (Ident.components name @ [ suffix ])

(* A polymorphic constant applied to arguments, at the instance of its type
   their types determine. *)
let apply_constant constant arguments =
  let rec matched ty arguments substitution = match arguments with
    | [] -> substitution
    | argument :: rest ->
        let domain, codomain = Syntax.destruct_function_type ty in
        matched codomain rest (Syntax.type_match domain (Kernel.type_of argument) substitution) in
  let substitution = matched (Kernel.type_of constant) arguments [] in
  Syntax.make_applications (Kernel.instantiate substitution constant, arguments)

(* Specialise a theorem's universals, given in their own order by position. *)
let specialise_at theorem placed =
  let count = List.length (fst (Syntax.strip_forall (conclusion theorem))) in
  let arguments = List.init count (fun index -> List.assoc index placed) in
  Logic.specialise_matching_list arguments theorem

let derive (vocabulary : Vocabulary.t) (context : Derivation_handler.context) : Derivation_handler.product =
  let shape = shape ~type_class:context.type_class in
  let class_ = shape.class_ and operation = shape.operation in
  if Option.is_some context.adopted then
    fail ("an instance of " ^ Ident.basename class_.name ^ " is derived, not adopted; declare an existing one as an instance");
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let datatype = context.datatype in
  let ty = datatype.ty in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let refuse message = Refusal.refuse (Printf.sprintf "deriving %s for %s: %s" (Ident.basename class_.name) (show_type ty) message) in
  (match Type_class.declared_instance environment ~type_class:class_.name ~head:(fst (Syntax.destruct_type ty)) with
   | Some existing -> refuse ("the instance " ^ Ident.to_string existing ^ " is already declared")
   | None -> ());
  List.iter (fun (constructor : Datatype.constructor) ->
      List.iter (function
          | Datatype.Rec -> refuse "it is recursive, and only enumerations and datatypes of one constructor are chosen structurally"
          | Datatype.Nested _ -> refuse "it is nested, and only enumerations and datatypes of one constructor are chosen structurally"
          | Datatype.Field _ -> ()) constructor.arguments) datatype.constructors;
  let constraints = match Derivation_constraints.infer syntax ~scope:context.scope ~type_class:class_.name datatype with
    | Ok constraints -> constraints
    | Error message -> refuse message in
  let signature = Environment.signature environment in
  let dictionaries = List.map (fun (type_class, variable) ->
      make_variable (Instance_spec.dictionary_name ~type_class (Syntax.destruct_type_variable variable),
                     Kernel.make_type signature (Ident.to_string type_class, [ variable ]))) constraints in
  let classes = List.map fst constraints in
  let digits = make_variable ("digits", shape.source) in
  let module Tuple = (val context.tuple) in
  (* The body of the choice at [digits], and the proof that a value is
     chosen, [⊢ ∃digits. body = value] for the value of a constructor at
     fresh fields. *)
  let body, chosen, used =
    let fieldless (constructor : Datatype.constructor) = constructor.arguments = [] in
    match datatype.constructors with
    | [] -> refuse "it has no constructors"
    | first :: _ when List.for_all fieldless datatype.constructors ->
        (* An enumeration: the constructor listed at the index the digits
           name, by the selection. *)
        let list_cons = vocabulary.Vocabulary.cons in
        let nil = match List.find_opt (fun (constructor : Datatype.constructor) -> constructor.arguments = [])
                          (Datatype.datatype_of_constructor environment
                             (Ident.of_string (fst (Syntax.destruct_constant list_cons)))).constructors with
          | Some nil -> nil.constant
          | None -> refuse "the list of the selection has no empty list" in
        let list_type =
          let element, rest = Syntax.destruct_function_type (Kernel.type_of vocabulary.Vocabulary.select) in
          Kernel.substitute_types (Syntax.type_match element ty []) (fst (Syntax.destruct_function_type rest)) in
        let nil = Kernel.instantiate (Syntax.type_match (Kernel.type_of nil) list_type []) nil in
        let values = List.map (fun (constructor : Datatype.constructor) -> constructor.constant) datatype.constructors in
        let suffixes = List.fold_right (fun value suffixes -> apply_constant list_cons [ value; Internal_error.head suffixes ] :: suffixes)
            values [ nil ] in
        let list = Internal_error.head suffixes in
        let body = apply_constant vocabulary.Vocabulary.select [ first.constant; list; digits ] in
        let membership = vocabulary.Vocabulary.membership in
        let rule = vocabulary.Vocabulary.member_cons in
        let positions = match cons ~membership rule with
          | Some positions -> positions
          | None -> refuse "the membership law of the selection's list is not of the expected shape" in
        let listed = match listed ~select:vocabulary.Vocabulary.select vocabulary.Vocabulary.listed with
          | Some listed -> listed
          | None -> refuse "the law of the selection is not of the expected shape" in
        let suffixes = Array.of_list suffixes and listed_values = Array.of_list values in
        (* [⊢ x ∈ list = (x = c₀ ∨ (x = c₁ ∨ … ∨ x ∈ []))] at a variable
           [x], unfolded once for each constructor from the end, so that each
           step adds one disjunct and compares only shared terms. *)
        let element = make_variable ("x", ty) in
        let unfolded =
          let last = Array.length listed_values in
          let rec unfold position =
            if position = last then Kernel.reflexivity (apply_constant membership [ element; suffixes.(last) ])
            else
              let step = specialise_at positions.rule
                  [ (positions.element_at, element); (positions.head_at, listed_values.(position));
                    (positions.tail_at, suffixes.(position + 1)) ] in
              let disjunction, arguments = Syntax.strip_applications (Syntax.right_side (conclusion step)) in
              Kernel.transitivity step
                (Conversion.apply_to_term (Syntax.make_applications (disjunction, [ Internal_error.head arguments ]))
                   (unfold (position + 1))) in
          Logic.generalise element (unfold 0) in
        (* [⊢ cᵢ ∈ list]: the disjunct [cᵢ = cᵢ], reached past the [i]
           disjuncts before it. *)
        let contains index =
          let value = listed_values.(index) in
          let unfolded = Logic.specialise value unfolded in
          let rec disjuncts position disjunction =
            let first, rest = Syntax.destruct_disjunction disjunction in
            if position = index then Logic.left_disjunction (Kernel.reflexivity value) rest
            else Logic.right_disjunction first (disjuncts (position + 1) rest) in
          Kernel.equality_modus_ponens (Conversion.sym unfolded) (disjuncts 0 (Syntax.right_side (conclusion unfolded))) in
        let chosen index _ =
          let value = listed_values.(index) in
          let law = specialise_at listed.fact
              [ (listed.fallback_at, first.constant); (listed.values_at, list); (listed.listed_at, value) ] in
          Logic.modus_ponens law (contains index) in
        body, chosen, []
    | [ constructor ] ->
        (* One constructor: its fields are the components of the choice at
           their product. *)
        let types = List.map (Datatype.argument_type ty) constructor.arguments in
        let product = Tuple.tuple_type types in
        let scope = List.map Syntax.destruct_variable dictionaries in
        let dictionary = match Dictionary.resolve syntax ~scope
                                 (Kernel.substitute_types [ (product, Kernel.to_type_variable class_.parameter) ] class_.ty) with
          | Ok dictionary -> dictionary
          | Error _ ->
              refuse (Printf.sprintf "the fields of %s range over %s: import the %s instance at that type"
                        (Ident.basename constructor.name) (show_type product) (Ident.basename class_.name)) in
        let method_ = apply_constant operation.constant [ dictionary ] in
        let arity = List.length types in
        let fields_of at = match types with
          | [ _ ] -> [ at ]
          | _ -> Tuple.projections arity at in
        let body_at digits =
          Syntax.make_applications (constructor.constant, fields_of (Syntax.make_applications (method_, [ digits ]))) in
        let chosen _ fields =
          let tuple = Tuple.tuple fields in
          let law = specialise_at vocabulary.Vocabulary.law [ (shape.dictionary_at, dictionary); (shape.value_at, tuple) ] in
          let value = Syntax.make_applications (constructor.constant, fields) in
          let witness = Kernel.variant (fields @ dictionaries) digits in
          let statement = Syntax.make_exists (digits, Syntax.make_equation (body_at digits, value)) in
          let named = Syntax.make_equation (Syntax.make_applications (method_, [ witness ]), tuple) in
          let assumed = Kernel.assume named in
          let computed =
            Conversion.then_conversion (Rewrite.pure_rewrite_conversion [ assumed ])
              (Conversion.depth_conversion (Conversion.changed_conversion Tuple.projection_conversion))
              (body_at witness) in
          Logic.choose witness law (Logic.exists statement witness computed) in
        body_at digits, chosen, [ dictionary ]
    | _ -> refuse "only enumerations and datatypes of one constructor are chosen structurally, and it has several constructors with fields" in
  (match List.filter (fun dictionary -> not (World.leq (Kernel.term_support dictionary) context.bound)) used with
   | [] -> ()
   | beyond ->
       refuse (Printf.sprintf "%s %s beyond the bound %s; derive it at a stronger grade"
                 (String.concat ", " (List.map (fun dictionary ->
                      Printer.string_of_term_in (Printer.options syntax) context.scope dictionary
                      ^ " (" ^ World_name.name (Kernel.term_support dictionary) ^ ")") beyond))
                 (if List.length beyond = 1 then "is" else "are")
                 (World_name.name context.bound)));
  (* The choice, a local constant of the instance after its dictionaries. *)
  let instance_name = Instance_spec.default_name context.scope ~type_class:class_.name ~head:ty ~context:classes in
  let choice_name = member instance_name (Ident.basename operation.name) in
  let choice_type = List.fold_right (fun dictionary result -> Syntax.make_function_type (Kernel.type_of dictionary, result))
      dictionaries (Syntax.make_function_type (shape.source, ty)) in
  let definition = Definition.define environment ~simp:false
      { Definition_spec.name = choice_name; signature = choice_type; context = classes;
        clauses = [ { quantified = [];
                      arguments = List.map (fun variable -> Definition_spec.Variable (Syntax.destruct_variable variable))
                          (dictionaries @ [ digits ]);
                      body } ] } in
  let choice = Syntax.make_applications
      (Kernel.make_constant_at_type (Environment.signature environment) (Ident.to_string choice_name, choice_type), dictionaries) in
  let spec = { Instance_spec.name = instance_name; type_class = class_.name; head = ty; context = dictionaries;
               superclasses = []; methods = [ { name = operation.name; value = choice } ] } in
  let open Tactics in
  (* Each constructor's value is chosen, by the explicit witness above. *)
  let case index (constructor : Datatype.constructor) : tactic = fun goal ->
    let fresh = List.fold_left (fun fresh argument ->
        let v = make_variable ("x" ^ string_of_int (List.length fresh + 1), Datatype.argument_type ty argument) in
        fresh @ [ readable_variant (goal_frees goal @ fresh) v ]) [] constructor.arguments in
    (map_every x_gen_tac fresh >> accept_tac (chosen index fresh)) goal in
  let value = make_variable ("x", ty) in
  (* Stated of the choice and unfolded once, so that the law is met by the
     statement itself rather than by rewriting through the definition's
     body, which for an enumeration lists every constructor. *)
  let chosen_by = Syntax.make_applications (choice, [ digits ]) in
  let statement = Syntax.make_forall (value, Syntax.make_exists (digits, Syntax.make_equation (chosen_by, value))) in
  let covered =
    try prove ~bound:context.bound statement
          (pure_rewrite_tac [ definition ]
           >> (Datatype.induction_tactic datatype >> repeat conj_tac) >>> List.mapi case datatype.constructors)
    with Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("every value could not be shown to be chosen: " ^ message) in
  let obligation = Type_class.obligation class_ spec in
  let proof =
    if Kernel.alpha_equal obligation statement then covered
    else
      let control = Search_control.start { Search_control.default with max_steps = budget } in
      try prove ~bound:context.bound obligation (rewrite_tac ~control [ covered ])
      with
      | Search_control.Resource_limit _ -> refuse "the law was not proved within the work budget"
      | Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("the law could not be proved: " ^ message) in
  let instance = context.define_instance class_ spec proof in
  { instances = [ class_, instance ]; operations = []; laws = [];
    facts = [ member choice_name "def", [ definition ], [] ] }
