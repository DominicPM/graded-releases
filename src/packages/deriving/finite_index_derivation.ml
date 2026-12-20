[@@@warning "+4"]

open Kernel

let name = "finite_enumeration"

let roles : Derivation_handler.role list = []

let fail message = Refusal.refuse (name ^ ": " ^ message)

(* The work any one automated step of a derivation may do. *)
let budget = 100_000

(* The class's method, the finite-set type constructor and the law
   [elements (m d) = univ], with its two constants, checked by shape. *)
let shape ~type_class =
  let class_ : Type_class.t = match type_class with
    | Some class_ -> class_
    | None -> fail "the derivation declares instances of a class: name the class after derivation" in
  let class_name = Ident.basename class_.name in
  let operation, law = match class_.superclasses, class_.methods, class_.laws with
    | [], [ operation ], [ (_, law) ] -> operation, law
    | _ -> fail ("class " ^ class_name ^ " must have one method, one law and no superclasses") in
  (* The method must be a finite set on the parameter. *)
  let[@warning "-4"] finite = match operation.ty with
    | Type_application (_, [ argument ], _) as finite when Kernel.type_equal argument class_.parameter ->
        fst (Syntax.destruct_type finite)
    | _ -> fail ("the method of " ^ class_name ^ " must be a finite set of the class's parameter") in
  let law = Logic.generalise_all law in
  let elements, universe = match Syntax.strip_forall (conclusion law) with
    | [ dictionary ], body when Syntax.is_equation body ->
        (* The law must state the elements of the universe. *)
        (match[@warning "-4"] Syntax.destruct_equation body with
         | Application (elements, value, _), universe
           when Syntax.is_constant elements && Syntax.is_constant universe
                && (match Syntax.strip_applications value with
                    | applied, [ argument ] -> Kernel.alpha_equal applied operation.constant && Kernel.alpha_equal argument dictionary
                    | _ -> false) -> elements, universe
         | _ -> fail ("the law of " ^ class_name ^ " must state elements " ^ Ident.basename operation.name ^ " = univ"))
    | _ -> fail ("the law of " ^ class_name ^ " must state elements " ^ Ident.basename operation.name ^ " = univ") in
  class_, operation, finite, law, elements, universe

let constant_name term = fst (Syntax.destruct_constant term)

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

(* The finite-set operations, recognised by the arguments of their
   specifications [elements (op …) = …]: a singleton takes one value, a
   union a dictionary and two finite sets, and an image a dictionary, a
   function and a finite set. *)
type operation = Singleton | Union | Image

let operation ~finite ~elements rule =
  match Syntax.strip_forall (conclusion rule) with
  | _, body when Syntax.is_equation body ->
      (* Only this equation is about the elements. *)
      (match[@warning "-4"] Syntax.destruct_equation body with
       | Application (applied, value, _), _ when Syntax.is_constant applied && constant_name applied = constant_name elements ->
           let operator, arguments = Syntax.strip_applications value in
           let finite_set ty = Syntax.is_type_application ty && fst (Syntax.destruct_type ty) = finite in
           if not (Syntax.is_constant operator) then None
           else (match List.map Kernel.type_of arguments with
               | [ value ] when not (finite_set value) -> Some (Singleton, operator)
               | [ _; first; second ] when finite_set first && finite_set second -> Some (Union, operator)
               | [ _; mapped; source ] when finite_set source && (try ignore (Syntax.destruct_function_type mapped); true
                                                                 with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> false) -> Some (Image, operator)
               | _ -> None)
       | _ -> None)
  | _ -> None

module Vocabulary = struct
  type t = {
    method_ : term;
    elements : term;
    universe : term;
    membership : term;
    singleton : term;
    union : term;
    image : term;
    universe_law : thm;
    singleton_rule : thm;
    union_rule : thm;
    image_rule : thm;
    extensionality : thm;
    member_universe : thm;
    member_singleton : thm;
    member_union : thm;
    member_image : thm;
  }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "method", vocabulary.method_; "elements", vocabulary.elements; "universe", vocabulary.universe;
                                    "membership", vocabulary.membership; "singleton", vocabulary.singleton;
                                    "union", vocabulary.union; "image", vocabulary.image ];
      facts = [ "universe", vocabulary.universe_law; "singleton", vocabulary.singleton_rule; "union", vocabulary.union_rule;
                "image", vocabulary.image_rule; "extensionality", vocabulary.extensionality;
                "member_universe", vocabulary.member_universe; "member_singleton", vocabulary.member_singleton;
                "member_union", vocabulary.member_union; "member_image", vocabulary.member_image ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { method_ = term "method"; elements = term "elements"; universe = term "universe"; membership = term "membership";
      singleton = term "singleton"; union = term "union"; image = term "image"; universe_law = fact "universe";
      singleton_rule = fact "singleton"; union_rule = fact "union"; image_rule = fact "image";
      extensionality = fact "extensionality"; member_universe = fact "member_universe";
      member_singleton = fact "member_singleton"; member_union = fact "member_union"; member_image = fact "member_image" }
end

type vocabulary = Vocabulary.t

let encode = Vocabulary.encode
let decode = Vocabulary.decode

let accept environment ~scope ~type_class ~terms:_ ~facts =
  let _, (operation_ : Type_class.operation), finite, law, elements, universe = shape ~type_class in
  let syntax = Environment.syntax environment in
  let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
  let rules = List.concat_map Rewrite.make_rewrites facts in
  let specification kind description =
    match List.find_map (fun rule ->
        match operation ~finite ~elements rule with
        | Some (found, operator) when found = kind -> Some (Logic.generalise_all rule, operator)
        | _ -> None) rules with
    | Some found -> found
    | None -> fail ("no fact given states the elements of " ^ description) in
  let singleton_rule, singleton = specification Singleton "a singleton"
  and union_rule, union = specification Union "a union"
  and image_rule, image = specification Image "an image" in
  let dictionary_class operator =
    fst (Syntax.destruct_type (fst (Syntax.destruct_function_type (Kernel.type_of operator)))) in
  if dictionary_class union <> dictionary_class image then
    fail "the union and the image must decide equality by the same class";
  (* Membership, from extensionality: [(s = t) = (∀x. M x s = M x t)]. *)
  let extensionality, membership =
    let pointwise s t = function
      | [ x ], body when Syntax.is_equation body ->
          (match Syntax.destruct_equation body with
           | left, right ->
               (match Syntax.strip_applications left, Syntax.strip_applications right with
                | (member, [ x'; s' ]), (member', [ x''; t' ])
                  when Syntax.is_constant member && Kernel.alpha_equal member member'
                       && List.for_all (fun (a, b) -> Kernel.alpha_equal a b) [ (x, x'); (x, x''); (s, s'); (t, t') ] ->
                    Some member
                | _ -> None))
      | _ -> None in
    match List.find_map (fun rule ->
        match Syntax.strip_forall (conclusion rule) with
        | _, body when Syntax.is_equation body ->
            let equation, quantified = Syntax.destruct_equation body in
            if Syntax.is_equation equation then
              let s, t = Syntax.destruct_equation equation in
              if Kernel.is_variable s && Kernel.is_variable t && not (Kernel.alpha_equal s t) then
                Option.map (fun member -> Logic.generalise_all rule, member) (pointwise s t (Syntax.strip_forall quantified))
              else None
            else None
        | _ -> None) rules with
    | Some found -> found
    | None -> fail "no fact given states the extensionality of sets, s = t ⇔ (∀x. x ∈ s ⇔ x ∈ t)" in
  let member x set =
    let element = fst (Syntax.destruct_function_type (Kernel.type_of membership)) in
    let instantiated = Kernel.instantiate [ (Kernel.type_of x, Kernel.to_type_variable element) ] membership in
    Syntax.make_applications (instantiated, [ x; set ]) in
  let rule ~left ~right =
    match Derivation_handler.rule facts ~left ~right with
    | Some rule -> Logic.generalise_all rule
    | None -> fail (Printf.sprintf "no fact given rewrites %s to %s" (show left) (show right)) in
  let instance theorem = snd (Logic.specialise_all_variables [] theorem) in
  let right theorem = Syntax.right_side (conclusion (instance theorem)) in
  let element_of set = match Syntax.destruct_type (Kernel.type_of set) with
    | _, [ element ] -> element
    | _ -> fail "a set must have one type argument" in
  let member_universe, member_singleton, member_union, member_image =
    let set = right singleton_rule in
    let y = match Syntax.strip_applications (Syntax.left_side (conclusion (instance singleton_rule))) with
      | _, [ value ] -> (match Syntax.strip_applications value with _, [ y ] -> y | _ -> fail "a singleton takes one value")
      | _ -> fail "a singleton takes one value" in
    let x = make_variable ("x", Kernel.type_of y) in
    let joined = right union_rule in
    let left_set, right_set = match Syntax.strip_applications joined with
      | _, arguments when List.length arguments >= 2 ->
          Internal_error.nth arguments (List.length arguments - 2), Internal_error.nth arguments (List.length arguments - 1)
      | _ -> fail "a union of sets takes two sets" in
    let z = make_variable ("z", element_of left_set) in
    let mapped = right image_rule in
    let f, source = match Syntax.strip_applications mapped with
      | _, arguments when List.length arguments >= 2 ->
          Internal_error.nth arguments (List.length arguments - 2), Internal_error.nth arguments (List.length arguments - 1)
      | _ -> fail "an image of a set takes a function and a set" in
    let target = make_variable ("y", snd (Syntax.destruct_function_type (Kernel.type_of f))) in
    let preimage = make_variable ("x", element_of source) in
    let member_universe = rule ~left:(member z (Kernel.instantiate
                                                  [ (Kernel.type_of z, Kernel.to_type_variable (element_of universe)) ] universe))
        ~right:Syntax.truth_term in
    let member_singleton = rule ~left:(member x set) ~right:(Syntax.make_equation (x, y)) in
    let member_union = rule ~left:(member z joined)
        ~right:(Syntax.make_disjunction (member z left_set, member z right_set)) in
    let member_image = rule ~left:(member target mapped)
        ~right:(Syntax.make_exists (preimage, Syntax.make_conjunction (member preimage source,
                                                                       Syntax.make_equation (target, Syntax.make_applications (f, [ preimage ]))))) in
    member_universe, member_singleton, member_union, member_image in
  { Vocabulary.method_ = operation_.constant; elements; universe; membership; singleton; union; image; universe_law = law;
    singleton_rule; union_rule; image_rule; extensionality; member_universe; member_singleton; member_union; member_image }

let member name suffix = Ident.make (Ident.components name @ [ suffix ])

(* A finite set of the datatype's values as the derivation builds it, with
   the indices of the constructors whose values it contains: the singleton
   of a constructor without fields, the image of a constructor with fields
   over the index of their product, or the union of two such sets. *)
type node = { set : term; covers : int list; kind : kind }

and kind =
  | Point
  | Mapped of { mapping : term; universal : thm; arity : int }
      (** [mapping] sends the product of the fields to the value; [universal]
          is the class law at the product, [elements source = univ]. *)
  | Joined of node * node

let derive (vocabulary : Vocabulary.t) (context : Derivation_handler.context) : Derivation_handler.product =
  let class_, (operation_ : Type_class.operation), _, _, _, _ = shape ~type_class:context.type_class in
  if Option.is_some context.adopted then
    fail ("an instance of " ^ Ident.basename class_.name ^ " is derived, not adopted; declare an existing one as an instance");
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let datatype = context.datatype in
  let ty = datatype.ty in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let refusal = Printf.sprintf "deriving %s for %s: " (Ident.basename class_.name) (show_type ty) in
  let refuse message = Refusal.refuse (refusal ^ message) in
  let {Vocabulary.elements; membership; singleton; union; image; universe_law; singleton_rule; union_rule; image_rule;
       extensionality; member_universe; member_singleton; member_union; member_image; _} = vocabulary in
  (match Type_class.declared_instance environment ~type_class:class_.name ~head:(fst (Syntax.destruct_type ty)) with
   | Some existing -> refuse ("the instance " ^ Ident.to_string existing ^ " is already declared")
   | None -> ());
  if datatype.constructors = [] then refuse "it has no constructors";
  List.iter (fun (constructor : Datatype.constructor) ->
      List.iter (function
          | Datatype.Rec -> refuse "it is recursive, so its values are not finitely many"
          | Datatype.Nested _ -> refuse "it is recursive through a nested type, so its values are not finitely many"
          | Datatype.Field _ -> ()) constructor.arguments) datatype.constructors;
  let constraints = match Derivation_constraints.infer syntax ~scope:context.scope ~type_class:class_.name datatype with
    | Ok constraints -> constraints
    | Error message -> refuse message in
  let signature = Environment.signature environment in
  let dictionaries = List.map (fun (type_class, variable) ->
      make_variable (Instance_spec.dictionary_name ~type_class (Syntax.destruct_type_variable variable),
                     Kernel.make_type signature (Ident.to_string type_class, [ variable ]))) constraints in
  let classes = List.map fst constraints in
  let scope = List.map Syntax.destruct_variable dictionaries in
  (* The instances the construction uses, each resolved once. *)
  let used = ref [] in
  let resolve wanted message =
    match Dictionary.resolve syntax ~scope wanted with
    | Ok dictionary -> used := dictionary :: !used; dictionary
    | Error _ -> refuse message in
  let class_at ty = Kernel.substitute_types [ (ty, Kernel.to_type_variable class_.parameter) ] class_.ty in
  (* Unions and images decide the equality of the datatype's values, by the
     class their specifications name. *)
  let equality = lazy (
    let deciding = fst (Syntax.destruct_function_type (Kernel.type_of union)) in
    let wanted = match Kernel.type_variables deciding with
      | [ element ] -> Kernel.substitute_types [ (ty, Kernel.to_type_variable element) ] deciding
      | _ -> refuse "the union must take a dictionary at the type of its elements" in
    resolve wanted
      (Printf.sprintf "its values form a union or an image, which needs %s: derive it first" (show_type wanted))) in
  let module Tuple = (val context.tuple) in
  let leaf index (constructor : Datatype.constructor) =
    match List.map (Datatype.argument_type ty) constructor.arguments with
    | [] -> { set = apply_constant singleton [ constructor.constant ]; covers = [ index ]; kind = Point }
    | types ->
        let product = Tuple.tuple_type types in
        let dictionary = resolve (class_at product)
            (Printf.sprintf "the fields of %s range over %s: import the %s instance at that type"
               (Ident.basename constructor.name) (show_type product) (Ident.basename class_.name)) in
        let source = apply_constant operation_.constant [ dictionary ] in
        let arity = List.length types in
        let mapping = match types with
          | [ _ ] -> constructor.constant
          | _ ->
              let p = make_variable ("p", product) in
              Kernel.make_abstraction (p, Syntax.make_applications (constructor.constant, Tuple.projections arity p)) in
        { set = apply_constant image [ Lazy.force equality; mapping; source ]; covers = [ index ];
          kind = Mapped { mapping; universal = Logic.specialise_matching dictionary universe_law; arity } } in
  let tree = match List.mapi leaf datatype.constructors with
    | [] -> refuse "it has no constructors"
    | first :: rest ->
        List.fold_left (fun joined node ->
            { set = apply_constant union [ Lazy.force equality; joined.set; node.set ];
              covers = joined.covers @ node.covers; kind = Joined (joined, node) }) first rest in
  (match List.filter (fun dictionary -> not (World.leq (Kernel.term_support dictionary) context.bound)) (List.rev !used) with
   | [] -> ()
   | beyond ->
       refuse (Printf.sprintf "%s %s beyond the bound %s; derive it at a stronger grade"
                 (String.concat ", " (List.map (fun dictionary ->
                      Printer.string_of_term_in (Printer.options syntax) context.scope dictionary
                      ^ " (" ^ World_name.name (Kernel.term_support dictionary) ^ ")") beyond))
                 (if List.length beyond = 1 then "is" else "are")
                 (World_name.name context.bound)));
  (* [⊢ M value (elements set) = …]: the set's specification, then the
     membership law of the set it denotes. *)
  let unfold (specification, member_rule) value set =
    let specified = Rewrite.top_rewrite_conversion specification (apply_constant elements [ set ]) in
    let lifted = Conversion.apply_to_term (apply_constant membership [ value ]) specified in
    Kernel.transitivity lifted (Rewrite.top_rewrite_conversion member_rule (Syntax.right_side (conclusion lifted))) in
  let holds equation proof = Kernel.equality_modus_ponens (Conversion.sym equation) proof in
  (* [⊢ M (C xs) (elements node.set)] for the constructor [index], with the
     tuple of its fields as the explicit witness of an image. *)
  let rec contains node index value fields =
    match node.kind with
    | Point -> holds (unfold (singleton_rule, member_singleton) value node.set) (Conversion.reflexive value)
    | Joined (left, right) ->
        let equation = unfold (union_rule, member_union) value node.set in
        let first, second = Syntax.destruct_disjunction (Syntax.right_side (conclusion equation)) in
        holds equation
          (if List.mem index left.covers then Logic.left_disjunction (contains left index value fields) second
           else Logic.right_disjunction first (contains right index value fields))
    | Mapped { mapping; universal; arity } ->
        let equation = unfold (image_rule, member_image) value node.set in
        let witness = if arity = 1 then Internal_error.head fields else Tuple.tuple fields in
        let everything = Conversion.apply_to_term (apply_constant membership [ witness ]) universal in
        let indexed = Logic.from_equals_truth (Kernel.transitivity everything
            (Rewrite.top_rewrite_conversion member_universe (Syntax.right_side (conclusion everything)))) in
        let mapped = Conversion.sym (Conversion.then_conversion Conversion.beta_normalise_conversion
            (Conversion.depth_conversion (Conversion.changed_conversion Tuple.projection_conversion))
            (Syntax.make_applications (mapping, [ witness ]))) in
        holds equation (Logic.exists (Syntax.right_side (conclusion equation)) witness (Logic.conj indexed mapped)) in
  (* The indices, a local constant of the instance after its dictionaries. *)
  let instance_name = Instance_spec.default_name context.scope ~type_class:class_.name ~head:ty ~context:classes in
  let indices_name = member instance_name (Ident.basename operation_.name) in
  let indices_type = List.fold_right (fun dictionary result -> Syntax.make_function_type (Kernel.type_of dictionary, result))
      dictionaries (Kernel.type_of tree.set) in
  let definition = Definition.define environment ~simp:false
      { Definition_spec.name = indices_name; signature = indices_type; context = classes;
        clauses = [ { quantified = [];
                      arguments = List.map (fun dictionary -> Definition_spec.Variable (Syntax.destruct_variable dictionary)) dictionaries;
                      body = tree.set } ] } in
  let indices = Syntax.make_applications
      (Kernel.make_constant_at_type (Environment.signature environment) (Ident.to_string indices_name, indices_type), dictionaries) in
  let spec = { Instance_spec.name = instance_name; type_class = class_.name; head = ty; context = dictionaries;
               superclasses = []; methods = [ { name = operation_.name; value = indices } ] } in
  let open Tactics in
  (* The value of each constructor is in the indices, and so is in them
     exactly when it is in the universe. *)
  let case index (constructor : Datatype.constructor) : tactic = fun goal ->
    let fresh = List.fold_left (fun fresh argument ->
        let v = make_variable ("x" ^ string_of_int (List.length fresh + 1), Datatype.argument_type ty argument) in
        fresh @ [ readable_variant (goal_frees goal @ fresh) v ]) [] constructor.arguments in
    let value = Syntax.make_applications (constructor.constant, fresh) in
    let close goal =
      let everything = Rewrite.top_rewrite_conversion member_universe (Syntax.right_side goal.w) in
      accept_tac (Kernel.transitivity (Logic.to_equals_truth (contains tree index value fresh)) (Conversion.sym everything)) goal in
    (map_every x_gen_tac fresh >> close) goal in
  let proof =
    let control = Search_control.start { Search_control.default with max_steps = budget } in
    try
      prove ~bound:context.bound (Type_class.obligation class_ spec)
        (pure_rewrite_tac ~control [ definition ]
         >> conv_tac (Rewrite.top_rewrite_conversion extensionality)
         >> (Datatype.induction_tactic datatype >> repeat conj_tac) >>> List.mapi case datatype.constructors)
    with
    | Search_control.Resource_limit _ -> refuse "the indices were not shown to cover the datatype within the work budget"
    | Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("the indices could not be shown to cover the datatype: " ^ message) in
  let instance = context.define_instance class_ spec proof in
  { instances = [ class_, instance ]; operations = []; laws = [];
    facts = [ member indices_name "def", [ definition ], [] ] }
