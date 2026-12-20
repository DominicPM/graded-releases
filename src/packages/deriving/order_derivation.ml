[@@@warning "+4"]

open Kernel

let name = "lexicographic_order"

let roles : Derivation_handler.role list = [
  {role = "truth"; description = "the comparison of a value with one of a later constructor"};
  {role = "falsity"; description = "the comparison of a value with one of an earlier constructor"};
  {role = "conjunction"; description = "the conjunction of two comparisons"};
  {role = "disjunction"; description = "the disjunction of two comparisons"};
  {role = "negation"; description = "the negation of a comparison"};
  {role = "reflection"; description = "the proposition a comparison value reflects"};
]

let fail message = Refusal.refuse (name ^ ": " ^ message)

(* The work any one automated step of a derivation may do. Each law of a
   field, each propositional step and each pair of constructors is proved
   separately within it, so the budget bounds every search whatever the
   size of the datatype. *)
let budget = 200_000

(* The class's method and result type, checked by shape: one superclass,
   one method taking two arguments of the parameter, and one law. *)
let shape ~type_class =
  let class_ : Type_class.t = match type_class with
    | Some class_ -> class_
    | None -> fail "the derivation declares instances of a class: name the class after derivation" in
  let class_name = Ident.basename class_.name in
  let operation = match class_.superclasses, class_.methods, class_.laws with
    | [ _ ], [ operation ], [ _ ] -> operation
    | _ -> fail ("class " ^ class_name ^ " must have one superclass, one method and one law") in
  let result = try
      let argument, rest = Syntax.destruct_function_type operation.ty in
      let argument', result = Syntax.destruct_function_type rest in
      if not (Kernel.type_equal argument class_.parameter && Kernel.type_equal argument' class_.parameter) then raise Exit;
      result
    with Exit | Failure _ | Kernel.Refused _ | Refusal.Refused _ ->
      fail ("the method of " ^ class_name ^ " must take two arguments of the class's parameter") in
  class_, operation, result

(* The datatype of the comparison values, whose two constructors must be
   [truth] and [falsity]: its case analysis decides every comparison. *)
let values environment ~truth ~falsity result =
  let head = fst (Syntax.destruct_type result) in
  match Datatype.datatype_opt environment (Ident.of_string head) with
  | None -> None
  | Some values ->
      let constant (constructor : Datatype.constructor) =
        if constructor.arguments = [] then Some constructor.constant else None in
      (match List.map constant values.constructors with
       | [ Some first; Some second ]
         when (Kernel.alpha_equal first truth && Kernel.alpha_equal second falsity)
              || (Kernel.alpha_equal first falsity && Kernel.alpha_equal second truth) -> Some values
       | _ -> None)

module Vocabulary = struct
  type t = {
    method_ : term;
    truth : term;
    falsity : term;
    conjunction : term;
    disjunction : term;
    negation : term;
    reflection : term;
    law : thm;
    truth_rule : thm;
    falsity_rule : thm;
    conjunction_rule : thm;
    disjunction_rule : thm;
    negation_rule : thm;
  }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "truth", vocabulary.truth; "falsity", vocabulary.falsity;
                                    "conjunction", vocabulary.conjunction; "disjunction", vocabulary.disjunction;
                                    "negation", vocabulary.negation; "reflection", vocabulary.reflection;
                                    "method", vocabulary.method_ ];
      facts = [ "truth", vocabulary.truth_rule; "falsity", vocabulary.falsity_rule;
                "conjunction", vocabulary.conjunction_rule; "disjunction", vocabulary.disjunction_rule;
                "negation", vocabulary.negation_rule; "reflection", vocabulary.law ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { method_ = term "method"; truth = term "truth"; falsity = term "falsity"; conjunction = term "conjunction";
      disjunction = term "disjunction"; negation = term "negation"; reflection = term "reflection";
      law = fact "reflection"; truth_rule = fact "truth"; falsity_rule = fact "falsity";
      conjunction_rule = fact "conjunction"; disjunction_rule = fact "disjunction"; negation_rule = fact "negation" }
end

type vocabulary = Vocabulary.t

let encode = Vocabulary.encode
let decode = Vocabulary.decode

let accept environment ~scope ~type_class ~terms ~facts =
  let class_, (operation : Type_class.operation), result = shape ~type_class in
  let syntax = Environment.syntax environment in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
  let term role = match List.assoc_opt role terms with
    | Some term -> term
    | None -> fail ("no term is bound to " ^ role) in
  let typed role ty =
    let value = term role in
    if not (Kernel.type_equal (Kernel.type_of value) ty) then
      fail (Printf.sprintf "%s must have type %s, not %s" role (show_type ty) (show_type (Kernel.type_of value)));
    value in
  let binary = Syntax.make_function_type (result, Syntax.make_function_type (result, result)) in
  let truth = typed "truth" result and falsity = typed "falsity" result in
  let conjunction = typed "conjunction" binary and disjunction = typed "disjunction" binary in
  let negation = typed "negation" (Syntax.make_function_type (result, result)) in
  let reflection = typed "reflection" (Syntax.make_function_type (result, Kernel.prop_type)) in
  if Option.is_none (values environment ~truth ~falsity result) then
    fail (Printf.sprintf "truth and falsity must be the two constructors of the datatype %s" (show_type result));
  let reflect value = Syntax.make_applications (reflection, [ value ]) in
  let a = make_variable ("a", result) and b = make_variable ("b", result) in
  let rule ~left ~right =
    match Derivation_handler.rule facts ~left ~right with
    | Some rule -> Logic.generalise_all rule
    | None -> fail (Printf.sprintf "no fact given rewrites %s to %s" (show left) (show right)) in
  let truth_rule = rule ~left:(reflect truth) ~right:Syntax.truth_term in
  let falsity_rule = rule ~left:(reflect falsity) ~right:Syntax.falsity_term in
  let conjunction_rule = rule ~left:(reflect (Syntax.make_applications (conjunction, [ a; b ])))
      ~right:(Syntax.make_conjunction (reflect a, reflect b)) in
  let disjunction_rule = rule ~left:(reflect (Syntax.make_applications (disjunction, [ a; b ])))
      ~right:(Syntax.make_disjunction (reflect a, reflect b)) in
  let negation_rule = rule ~left:(reflect (Syntax.make_applications (negation, [ a ])))
      ~right:(Syntax.make_negation (reflect a)) in
  let law = Logic.generalise_all (snd (Internal_error.head class_.laws)) in
  (* The law reflects the comparison into the order: R (m d x y) = le D x y,
     the order applied to the same two arguments. *)
  let reflects = match Syntax.strip_forall (conclusion law) with
    | ([ _; _; _ ] as variables), body when Syntax.is_equation body ->
        (* Only this reflection law is the expected one. *)
        (match[@warning "-4"] Syntax.destruct_equation body with
         | (Application (reflected, test, _), order) when Kernel.alpha_equal reflected reflection ->
             let applied, arguments = Syntax.strip_applications test in
             let _, compared = Syntax.strip_applications order in
             Kernel.alpha_equal applied operation.constant
             && (match arguments, List.rev compared with
                 | [ dictionary; x; y ], y' :: x' :: _ ->
                     Kernel.alpha_equal x' x && Kernel.alpha_equal y' y
                     && List.for_all (fun v -> Syntax.term_member v variables) [ dictionary; x; y ]
                 | _ -> false)
         | _ -> false)
    | _ -> false in
  if not reflects then
    fail (Printf.sprintf "the law of %s must state %s (%s x y) = x ≤ y, with the order of its superclasses"
            (Ident.basename class_.name) (show reflection) (Ident.basename operation.name));
  { Vocabulary.method_ = operation.constant; truth; falsity; conjunction; disjunction; negation; reflection; law;
    truth_rule; falsity_rule; conjunction_rule; disjunction_rule; negation_rule }

(* The class of a superclass coercion, from its result type [S α]. *)
let superclass_name (operation : Type_class.operation) =
  let _, result = Syntax.destruct_function_type (Kernel.type_of operation.constant) in
  Ident.of_string (fst (Syntax.destruct_type result))

let member name suffix = Ident.make (Ident.components name @ [ suffix ])

let rec apply theorem = function
  | [] -> theorem
  | premise :: premises -> apply (Logic.modus_ponens theorem premise) premises

(* What the derivation knows of a class's chain once it has been checked:
   the classes from the root up, the root's relation, the method, and how
   to reach each class's laws at a type from a dictionary of the class. *)
type chain = {
  class_ : Type_class.t;
  operation : Type_class.operation;
  classes : Type_class.t list;
  root : Type_class.t;
  order : Type_class.operation;
  type_class_of : Ident.t -> Type_class.t;
}

(* The dictionary of each class of the chain at [ty], reached from the
   class's own [top] through the superclass coercions, and the laws of the
   chain at [ty] stated with them, from the root up. *)
let laws_at chain ty top =
  let rec down (member : Type_class.t) dictionary acc =
    let acc = (member, dictionary) :: acc in
    match member.superclasses with
    | [ coercion ] ->
        let parameter = Kernel.to_type_variable member.parameter in
        let coerce = Kernel.instantiate [ (ty, parameter) ] coercion.constant in
        down (chain.type_class_of (superclass_name coercion)) (Syntax.make_applications (coerce, [ dictionary ])) acc
    | _ -> acc in
  let dictionaries = down chain.class_ top [] in
  let dictionary_of (member : Type_class.t) =
    snd (List.find (fun ((other : Type_class.t), _) -> Ident.to_string other.name = Ident.to_string member.name) dictionaries) in
  List.concat_map (fun (member : Type_class.t) ->
      List.map (fun (_, law) ->
          Logic.specialise (dictionary_of member)
            (Kernel.instantiate_type_variables [ (ty, Kernel.to_type_variable member.parameter) ] law))
        member.laws) chain.classes

(* The derivation's own names, its instances' specifications and the
   declaration of the chain from its root, each instance binding the one
   below; shared by both forms of the order. *)
let declare (context : Derivation_handler.context) chain ~dictionaries ~classes:constraint_classes ~compare ~le ~prove_obligation =
  let datatype = context.datatype in
  let instance_name (member : Type_class.t) =
    Instance_spec.default_name context.scope ~type_class:member.name ~head:datatype.ty ~context:constraint_classes in
  let applied constant = Syntax.make_applications (constant, dictionaries) in
  let _, _, instances =
    List.fold_left (fun (below, unfoldings, instances) (member : Type_class.t) ->
        let superclasses = match member.superclasses, below with
          | [ coercion ], Some (instance : Type_class.instance) ->
              [ { Instance_spec.name = coercion.name; value = applied instance.constant } ]
          | _ -> [] in
        let methods = List.map (fun (method_ : Type_class.operation) ->
            { Instance_spec.name = method_.name;
              value = applied (if Ident.to_string member.name = Ident.to_string chain.root.name then le else compare) })
            member.methods in
        let spec = { Instance_spec.name = instance_name member; type_class = member.name; head = datatype.ty;
                     context = dictionaries; superclasses; methods } in
        let proof = prove_obligation unfoldings (Type_class.obligation member spec) in
        let instance = context.define_instance member spec proof in
        Some instance, unfoldings @ instance.unfoldings, instances @ [ member, instance ]) (None, [], []) chain.classes in
  instances

(* The equations of a definition again, with the comparison and the order
   at the derived instances in place of the local operations, as a reader
   writes them. *)
let stated instances ~operations theorem =
  let unfoldings = List.concat_map (fun (_, (instance : Type_class.instance)) -> instance.unfoldings) instances in
  let defines_operation unfolding =
    let operation, _ = Syntax.strip_applications (Syntax.right_side (snd (Syntax.strip_forall (conclusion unfolding)))) in
    List.exists (Kernel.alpha_equal operation) operations in
  let folded = List.map (fun unfolding ->
      let variables, unfolding = Logic.specialise_all_variables [] unfolding in
      Logic.generalise_list variables (Conversion.sym unfolding)) (List.filter defines_operation unfoldings) in
  Rewrite.pure_rewrite_rule folded theorem

(* A plain definition of a two-place operation at the datatype, after its
   dictionaries. *)
let define_binary (context : Derivation_handler.context) ~dictionaries ~classes name result body =
  let environment = context.environment in
  let ty = context.datatype.ty in
  let signature = List.fold_right (fun dictionary signature -> Syntax.make_function_type (Kernel.type_of dictionary, signature))
      dictionaries (Syntax.make_function_type (ty, Syntax.make_function_type (ty, result))) in
  let x = make_variable ("x", ty) and y = make_variable ("y", ty) in
  let spec = { Definition_spec.name; signature; context = classes;
               clauses = [ { quantified = [];
                             arguments = List.map (fun dictionary -> Definition_spec.Variable (Syntax.destruct_variable dictionary)) dictionaries
                                         @ [ Variable ("x", ty); Variable ("y", ty) ];
                             body = body x y } ] } in
  let equation = Definition.define environment ~simp:false spec in
  equation, Kernel.make_constant_at_type (Environment.signature environment) (Ident.to_string name, signature)

(* An enumeration compares the indices of its constructors with the
   comparison at ℕ, and every law of the chain is carried back from there
   through the injectivity of the index. *)
let enumeration (vocabulary : Vocabulary.t) (context : Derivation_handler.context) chain (enumeration : Datatype_registry.enumeration) ~refusal =
  let refuse message = Refusal.refuse (refusal ^ message) in
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let datatype = context.datatype in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let index_type = snd (Syntax.destruct_function_type (Kernel.type_of enumeration.index)) in
  let at (member : Type_class.t) ty = Kernel.substitute_types [ (ty, Kernel.to_type_variable member.parameter) ] member.ty in
  let top = match Dictionary.resolve syntax ~scope:[] (at chain.class_ index_type) with
    | Ok dictionary -> dictionary
    | Error _ ->
        refuse ("an enumeration is ordered by its index: import the " ^ Ident.basename chain.class_.name
                ^ " instance at " ^ show_type index_type) in
  if not (World.leq (Kernel.term_support top) context.bound) then
    refuse (Printf.sprintf "the instance at %s is beyond the bound %s; derive it at a stronger grade"
              (show_type index_type) (World_name.name context.bound));
  let laws_at_index = laws_at chain index_type top in
  let reflects_at_index = Internal_error.nth laws_at_index (List.length laws_at_index - 1) in
  let instance_name (member : Type_class.t) =
    Instance_spec.default_name context.scope ~type_class:member.name ~head:datatype.ty ~context:[] in
  let index value = Syntax.make_applications (enumeration.index, [ value ]) in
  let method_at (member : Type_class.t) (operation : Type_class.operation) ty =
    Kernel.instantiate [ (ty, Kernel.to_type_variable member.parameter) ] operation.constant in
  let _, result = Syntax.destruct_function_type (snd (Syntax.destruct_function_type chain.operation.ty)) in
  let compare_name = member (instance_name chain.class_) (Ident.basename chain.operation.name) in
  let compare_definition, compare =
    define_binary context ~dictionaries:[] ~classes:[] compare_name result (fun x y ->
        Syntax.make_applications (method_at chain.class_ chain.operation index_type, [ top; index x; index y ])) in
  let reflection = vocabulary.Vocabulary.reflection in
  let le_name = member (instance_name chain.root) (Ident.basename chain.order.name) in
  let le_definition, le =
    define_binary context ~dictionaries:[] ~classes:[] le_name Kernel.prop_type (fun x y ->
        Syntax.make_applications (reflection, [ Syntax.make_applications (compare, [ x; y ]) ])) in
  let open Tactics in
  let definitions = [ le_definition; compare_definition; reflects_at_index ] in
  let prove_obligation unfoldings goal =
    try prove ~bound:context.bound goal
          (rewrite_tac (unfoldings @ definitions)
           >> Reasoner.auto (laws_at_index @ [ enumeration.index_injective ]))
    with Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("a law could not be proved: " ^ message) in
  let instances = declare context chain ~dictionaries:[] ~classes:[] ~compare ~le ~prove_obligation in
  let x = make_variable ("x", datatype.ty) and y = make_variable ("y", datatype.ty) in
  let le_by_index = prove ~bound:context.bound
      (Syntax.make_iterated_forall ([ x; y ], Syntax.make_equation (
           Syntax.make_applications (le, [ x; y ]),
           Syntax.right_side (snd (Syntax.strip_forall (conclusion (Logic.specialise_list [ index x; index y ] reflects_at_index)))))))
      (rewrite_tac definitions) in
  let top_instance = snd (Internal_error.nth instances (List.length instances - 1)) in
  let stated = stated instances ~operations:[ le; compare ] in
  { Derivation_handler.instances; operations = []; laws = [];
    facts = [ member compare_name "def", [ compare_definition ], [];
              member le_name "def", [ le_definition ], [];
              member top_instance.name "simps", [ stated compare_definition; stated le_by_index ], [ Attribute.Simp ] ] }

(* A field of a constructor as the comparison sees it: the datatype itself,
   compared by the recursive comparison, a type with an instance of the
   class, compared by the method at that instance, or the datatype stored in
   a container, compared through the container's comparison of its elements
   with the recursive comparison. *)
type field =
  | Recursive
  | Ordered of { ty : simple_type; compare : term  (** The method at the field's instance. *) }
  | Contained of Datatype_registry.nesting

(* The facts the lexicographic step needs of a field of an ordered type,
   for its strict and weak comparisons [lt a b] and [le a b], values of the
   comparison type: transitivity in its three forms, the weak comparison of
   a strict one, reflexivity, irreflexivity, trichotomy, asymmetry and
   antisymmetry. *)
type facts = {
  le : term -> term -> term;
  lt : term -> term -> term;
  transitive : term -> term -> term -> thm;  (** [R (le a b) ⇒ R (le b c) ⇒ R (le a c)] *)
  strict_left : term -> term -> term -> thm;  (** [R (lt a b) ⇒ R (le b c) ⇒ R (lt a c)] *)
  strict_right : term -> term -> term -> thm;  (** [R (le a b) ⇒ R (lt b c) ⇒ R (lt a c)] *)
  weaken : term -> term -> thm;  (** [R (lt a b) ⇒ R (le a b)] *)
  reflexive : term -> thm;  (** [R (le a a)] *)
  irreflexive : term -> thm;  (** [¬R (lt a a)] *)
  trichotomy : term -> term -> thm;  (** [R (lt a b) ∨ R (lt b a) ∨ (R (le a b) ∧ R (le b a))] *)
  asymmetric : term -> term -> thm;  (** [R (lt a b) ⇒ R (le b a) ⇒ ⊥] *)
  antisymmetric : term -> term -> thm;  (** [R (le a b) ⇒ R (le b a) ⇒ a = b] *)
}

(* The five laws of a container's comparison [K c xs ys s] at [xs], each
   [⊢ ∀c xs. (∀x. member x xs ⇒ law (c) x) ⇒ law (K c) xs]: the law of the
   comparison of the members of [xs] lifted to [xs]. *)
type lifted = {
  monotone_lifted : thm;
  reflexive_lifted : thm;
  transitive_lifted : thm;
  trichotomous_lifted : thm;
  antisymmetric_lifted : thm;
}

let structural (vocabulary : Vocabulary.t) (context : Derivation_handler.context) chain ~result ~refusal =
  let refuse message = Refusal.refuse (refusal ^ message) in
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let signature = Environment.signature environment in
  let datatype = context.datatype in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let {Vocabulary.truth; falsity; conjunction; disjunction; negation; reflection; truth_rule = truth_fact;
       falsity_rule = falsity_fact; conjunction_rule; disjunction_rule; negation_rule; _} = vocabulary in
  let lifting = [ truth_fact; falsity_fact; conjunction_rule; disjunction_rule; negation_rule ] in
  let values = match values environment ~truth ~falsity result with
    | Some values -> values
    | None -> refuse ("the comparison values " ^ show_type result ^ " are not the datatype of truth and falsity") in
  let eliminator = datatype.eliminator in
  let parameter = Kernel.to_type_variable chain.class_.parameter in
  let class_type ty = Kernel.substitute_types [ (ty, parameter) ] chain.class_.ty in
  let method_at ty = Kernel.instantiate [ (ty, parameter) ] chain.operation.constant in
  let constraints = match Derivation_constraints.infer syntax ~scope:context.scope ~type_class:chain.class_.name datatype with
    | Ok constraints -> constraints
    | Error message -> refuse message in
  let dictionaries = List.map (fun (type_class, variable) ->
      make_variable (Instance_spec.dictionary_name ~type_class (Syntax.destruct_type_variable variable),
                     Kernel.make_type signature (Ident.to_string type_class, [ variable ]))) constraints in
  let classes = List.map fst constraints in
  let scope = List.map Syntax.destruct_variable dictionaries in
  (* The field instances, each resolved once, and their grades. *)
  let resolved = ref [] in
  let dictionary ty =
    match List.find_opt (fun (other, _) -> Kernel.type_equal other ty) !resolved with
    | Some (_, dictionary) -> dictionary
    | None ->
        let dictionary = match Dictionary.resolve syntax ~scope (class_type ty) with
          | Ok dictionary -> dictionary
          | Error message -> refuse message in
        resolved := (ty, dictionary) :: !resolved;
        dictionary in
  let fields (constructor : Datatype.constructor) =
    List.map (function
        | Datatype.Rec -> Recursive
        | Datatype.Nested nesting -> Contained nesting
        | Datatype.Field ty -> Ordered { ty; compare = Syntax.make_applications (method_at ty, [ dictionary ty ]) })
      constructor.arguments in
  let fields_of = List.map (fun (constructor : Datatype.constructor) -> constructor, fields constructor) datatype.constructors in
  (match List.filter (fun (_, dictionary) -> not (World.leq (Kernel.term_support dictionary) context.bound)) (List.rev !resolved) with
   | [] -> ()
   | beyond ->
       refuse (Printf.sprintf "%s %s beyond the bound %s; derive it at a stronger grade"
                 (String.concat ", " (List.map (fun (_, dictionary) ->
                      Printer.string_of_term_in (Printer.options syntax) context.scope dictionary
                      ^ " (" ^ World_name.name (Kernel.term_support dictionary) ^ ")") beyond))
                 (if List.length beyond = 1 then "is" else "are")
                 (World_name.name context.bound)));
  let instance_name (member : Type_class.t) =
    Instance_spec.default_name context.scope ~type_class:member.name ~head:datatype.ty ~context:classes in
  let ty = datatype.ty in
  let arrows domains codomain = List.fold_right (fun domain rest -> Syntax.make_function_type (domain, rest)) domains codomain in
  let with_dictionaries ty = arrows (List.map Kernel.type_of dictionaries) ty in
  (* The recursive comparison [L x y s]: whether [x] precedes [y], or they
     are equal and [s] holds. The comparison is [L x y truth] and its strict
     form [L x y falsity]. *)
  let lexicographic_name = member (instance_name chain.class_) "lexicographic" in
  let lexicographic_type = with_dictionaries (arrows [ ty; ty; result ] result) in
  let app f arguments = Syntax.make_applications (f, arguments) in
  let reflect value = app reflection [ value ] in
  let implies a b = Syntax.make_implication (a, b) in
  let lifted = List.map reflect in
  let chain_of premises conclusion = List.fold_right implies premises conclusion in
  let trichotomy_of a b c d = Syntax.make_disjunctions [ reflect a; reflect b; Syntax.make_conjunction (reflect c, reflect d) ] in
  let s = make_variable ("s", result) and t = make_variable ("t", result) and u = make_variable ("u", result)
  and v = make_variable ("v", result) and e = make_variable ("e", Kernel.prop_type) in
  (* The laws of a lexicographic comparison [compare a b s], "a precedes b,
     or they are equal and s holds", at its first argument [x]:
     - monotonicity, [∀y s t. (R s ⇒ R t) ⇒ R (compare x y s) ⇒ R (compare x y t)];
     - reflexivity, [∀s. R (compare x x s) = R s];
     - transitivity, [∀y z s t u. (R s ⇒ R t ⇒ R u) ⇒ R (compare x y s) ⇒
       R (compare y z t) ⇒ R (compare x z u)];
     - trichotomy, [∀y s t u v. R s ∨ R t ∨ (R u ∧ R v) ⇒ R (compare x y s) ∨
       R (compare y x t) ∨ (R (compare x y u) ∧ R (compare y x v))];
     - antisymmetry, [∀y s t e. (R s ⇒ R t ⇒ e) ⇒ R (compare x y s) ⇒
       R (compare y x t) ⇒ x = y ∧ e].
     Each holds for every settling value, so that a comparison passing the
     comparison of the rest to that of a field, as the recursive comparison
     does at a recursive field and a container's at its elements, inherits
     the law of the field's. *)
  let others x =
    let y = variant [ x ] (make_variable ("y", Kernel.type_of x)) in
    y, variant [ x; y ] (make_variable ("z", Kernel.type_of x)) in
  let monotone_by compare x =
    let y, _ = others x in
    Syntax.make_iterated_forall ([ y; s; t ], chain_of [ implies (reflect s) (reflect t); reflect (compare x y s) ]
                                   (reflect (compare x y t))) in
  let reflexive_by compare x = Syntax.make_forall (s, Syntax.make_equation (reflect (compare x x s), reflect s)) in
  let transitive_by compare x =
    let y, z = others x in
    Syntax.make_iterated_forall ([ y; z; s; t; u ], chain_of [ chain_of (lifted [ s; t ]) (reflect u);
                                                              reflect (compare x y s); reflect (compare y z t) ]
                                   (reflect (compare x z u))) in
  let trichotomous_by compare x =
    let y, _ = others x in
    Syntax.make_iterated_forall ([ y; s; t; u; v ], implies (trichotomy_of s t u v)
                                   (trichotomy_of (compare x y s) (compare y x t) (compare x y u) (compare y x v))) in
  let antisymmetric_by compare x =
    let y, _ = others x in
    Syntax.make_iterated_forall ([ y; s; t; e ], chain_of [ chain_of (lifted [ s; t ]) e; reflect (compare x y s);
                                                           reflect (compare y x t) ]
                                   (Syntax.make_conjunction (Syntax.make_equation (x, y), e))) in
  (* The containers the datatype is stored in: the comparison of each, at
     elements of any type compared with values of the datatype, its five
     laws lifted from those of the comparison of its elements, which the
     facts recorded with it must prove, and those facts that are equations,
     which restate the comparison through the container's map. *)
  let containers = ref [] in
  let container (nesting : Datatype_registry.nesting) =
    match List.assq_opt nesting !containers with
    | Some found -> found
    | None ->
        let hole = Kernel.to_type_variable nesting.hole in
        let shown = show_type (Datatype.argument_type ty (Datatype.Nested nesting)) in
        let operation = match nesting.compare_by with
          | Some operation -> operation
          | None ->
              refuse ("the container of " ^ shown ^ " records no comparison of its elements; adopt one with compare_by = … where its interface is registered") in
        let stored = Kernel.substitute_types [ (ty, hole) ] nesting.body in
        let compare_by element =
          let elements = Kernel.substitute_types [ (element, hole) ] nesting.body in
          try Syntax.at_type operation.constant (arrows [ arrows [ element; ty; result ] result; elements; stored; result ] result)
          with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse ("the comparison of the container of " ^ shown ^ " does not settle by " ^ show_type result) in
        let member = Kernel.instantiate [ (ty, hole) ] nesting.member in
        let c = make_variable ("c", arrows [ ty; ty; result ] result) in
        let xs = make_variable ("xs", stored) and x = make_variable ("x", ty) in
        let by_elements a b flag = app c [ a; b; flag ] and by_container a b flag = app (compare_by ty) [ c; a; b; flag ] in
        (* A recorded law whose first premise is the law of the elements
           gives, from that premise, the law of the container up to the
           order of its quantifiers, which a short search settles. *)
        let lift what law =
          let premise = Syntax.make_forall (x, implies (app member [ x; xs ]) (law by_elements x)) in
          let assumed = Conversion.assumption premise in
          let attempt recorded = match Rewrite.match_mp recorded assumed with
            | instance -> (try Some (Container_proof.derive [ instance ] (law by_container xs)) with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None)
            | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _ | Invalid_argument _) -> None in
          match List.find_map attempt operation.laws with
          | Some lifted -> Logic.generalise_list [ c; xs ] (Logic.discharge premise lifted)
          | None ->
              refuse (Printf.sprintf "the laws recorded with the comparison of the container of %s do not show its %s" shown what) in
        let found = compare_by,
                    { monotone_lifted = lift "monotonicity" monotone_by; reflexive_lifted = lift "reflexivity" reflexive_by;
                      transitive_lifted = lift "transitivity" transitive_by;
                      trichotomous_lifted = lift "trichotomy" trichotomous_by;
                      antisymmetric_lifted = lift "antisymmetry" antisymmetric_by },
                    List.filter (fun law -> Syntax.is_equation (snd (Syntax.strip_forall (conclusion law)))) operation.laws in
        containers := (nesting, found) :: !containers;
        found in
  (* The weak and strict comparisons of two values of an ordered type by
     the method at its instance: [a ≤ b] and [¬(b ≤ a)]. *)
  let weakly compare a b = app compare [ a; b ] and strictly compare a b = app negation [ app compare [ b; a ] ] in
  let step lt le rest = app disjunction [ lt; app conjunction [ le; rest ] ] in
  (* The comparison of a field followed by [rest]. A field of an ordered
     type strictly below decides, one above refutes, and an equal one defers
     to the rest. A recursive field passes the rest to the recursive
     comparison, [L x y rest], which settles equal values by it: one call
     for each recursive field, so that a comparison of two values compares
     each pair of their corresponding subterms at most once. The datatype
     stored in a container is compared by the container's comparison, which
     likewise passes the rest to the comparison of its elements: as written,
     [compare_by L x y rest], and, as structural recursion requires, through
     the comparisons of the images of the container's map with complete
     calls, [compare_by (λg b s. g b s) (map (λt u s. L t u s) x) y rest]. *)
  let contribution ~readable recursive field x y rest = match field with
    | Recursive -> app recursive [ x; y; rest ]
    | Ordered { compare; _ } -> step (strictly compare x y) (weakly compare x y) rest
    | Contained nesting ->
        let compare_by, _, _ = container nesting in
        if readable then app (compare_by ty) [ recursive; x; y; rest ]
        else
          let compared = arrows [ ty; result ] result in
          let g = make_variable ("g", compared) and b = make_variable ("b", ty) in
          let t = make_variable ("t", ty) and u = make_variable ("u", ty) in
          let map = Kernel.instantiate [ (ty, Kernel.to_type_variable nesting.hole);
                                         (compared, Kernel.to_type_variable nesting.target) ] nesting.map in
          app (compare_by compared) [
            Syntax.make_abstractions ([ g; b; s ], app g [ b; s ]);
            app map [ Syntax.make_abstractions ([ t; u; s ], app recursive [ t; u; s ]); x ]; y; rest ] in
  (* The comparison of the fields of one constructor in declared order;
     [flag] settles equal values. *)
  let lexicographic ~readable recursive fields xs ys flag =
    List.fold_right (fun (field, (x, y)) rest -> contribution ~readable recursive field x y rest)
      (List.combine fields (List.combine xs ys)) flag in
  let variables prefix (constructor : Datatype.constructor) =
    List.mapi (fun index argument ->
        make_variable (prefix ^ string_of_int (index + 1), Datatype.argument_type ty argument)) constructor.arguments in
  let clauses ~readable recursive =
    let branch_type (constructor : Datatype.constructor) = arrows (List.map Kernel.type_of (variables "z" constructor)) result in
    let case = Syntax.at_type eliminator.combinator
        (arrows (List.map branch_type datatype.constructors) (Syntax.make_function_type (ty, result))) in
    let y = make_variable ("y", ty) in
    let clause index ((constructor : Datatype.constructor), fields) =
      let xs = variables "x" constructor in
      let branches = List.mapi (fun other_index ((other : Datatype.constructor), _) ->
          let ys = variables "z" other in
          let body =
            if other_index < index then falsity
            else if other_index > index then truth
            else lexicographic ~readable recursive fields xs ys s in
          Syntax.make_abstractions (ys, body)) fields_of in
      let pattern v = Definition_spec.Variable (Syntax.destruct_variable v) in
      { Definition_spec.quantified = [];
        arguments = List.map pattern dictionaries
                    @ [ Constructor (constructor.constant, List.map pattern xs); pattern y; pattern s ];
        body = app case (branches @ [ y ]) } in
    List.mapi clause fields_of in
  let defined =
    let self = make_variable (Ident.to_string lexicographic_name, lexicographic_type) in
    Definition.define_function environment
      { Definition_spec.name = lexicographic_name; signature = lexicographic_type; context = classes;
        clauses = clauses ~readable:false (app self dictionaries) } in
  let lexicographic_constant =
    Kernel.make_constant_at_type (Environment.signature environment) (Ident.to_string lexicographic_name, lexicographic_type) in
  let recursive = app lexicographic_constant dictionaries in
  (* The equations as written, proved from those defined through the
     containers' maps by the equations recorded with their comparisons. *)
  let nestings = List.concat_map (fun (_, fields) ->
      List.filter_map (function Contained nesting -> Some nesting | Recursive | Ordered _ -> None) fields) fields_of in
  let equations =
    if nestings = [] then defined.equations
    else
      let rewrites = List.concat_map (fun (nesting : Datatype_registry.nesting) ->
          let _, _, rewrites = container nesting in
          rewrites @ [ nesting.identity; nesting.composition ]) nestings in
      let ss = Simp.addsimps Simp.basic_ss (Logic.conjuncts defined.equations @ rewrites) in
      Logic.list_conj (List.map (fun (clause : Definition_spec.clause) ->
          let variables = List.map (fun (name, ty) -> make_variable (name, ty))
              (List.concat_map Definition_spec.pattern_variables clause.arguments) in
          let statement = Syntax.make_iterated_forall (variables, Syntax.make_equation (
              app lexicographic_constant (List.map Definition_spec.pattern_term clause.arguments), clause.body)) in
          try Tactics.prove ~bound:context.bound statement Tactics.(repeat gen_tac >> Simp.simp_tactic ss [])
          with Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("the equations could not be stated through the containers' comparisons: " ^ message))
          (clauses ~readable:true recursive)) in
  let compared a b flag = app recursive [ a; b; flag ] in
  let open Tactics in
  let bounded what goal tactic =
    let control = Search_control.start { Search_control.default with max_steps = budget } in
    try prove ~bound:context.bound goal (tactic control) with
    | Search_control.Resource_limit _ -> refuse (what ^ " was not proved within its work budget")
    | Failure message | Kernel.Refused message | Refusal.Refused message -> refuse (what ^ " could not be proved: " ^ message) in
  (* Propositional steps over comparison values, each proved once by
     reflecting the values into propositions. *)
  let propositional what goal =
    bounded what goal (fun control -> rewrite_tac ~control lifting >> Reasoner.auto ~control []) in
  let value name = make_variable (name, result) in
  let p1 = value "p1" and q1 = value "q1" and p2 = value "p2" and q2 = value "q2" and p3 = value "p3" and q3 = value "q3" in
  let a = value "a" and b = value "b" and c = value "c" and d = value "d" in
  let f = make_variable ("f", Kernel.prop_type) in
  let monotone_step = propositional "the monotonicity of a lexicographic step" (Syntax.make_iterated_forall ([ p1; q1; a; b ],
      chain_of [ implies (reflect a) (reflect b); reflect (step p1 q1 a) ] (reflect (step p1 q1 b)))) in
  let reflexive_step = propositional "the reflexivity of a lexicographic step" (Syntax.make_iterated_forall ([ p1; q1; a ],
      chain_of [ reflect q1; Syntax.make_negation (reflect p1) ]
        (Syntax.make_equation (reflect (step p1 q1 a), reflect a)))) in
  let transitive_step = propositional "the transitivity of a lexicographic step" (Syntax.make_iterated_forall ([ p1; q1; p2; q2; p3; q3; a; b; c ],
      chain_of [ chain_of (lifted [ q1; q2 ]) (reflect q3); chain_of (lifted [ p1; q2 ]) (reflect p3);
                 chain_of (lifted [ q1; p2 ]) (reflect p3); implies (reflect p2) (reflect q2);
                 chain_of (lifted [ a; b ]) (reflect c); reflect (step p1 q1 a); reflect (step p2 q2 b) ]
        (reflect (step p3 q3 c)))) in
  let trichotomous_step = propositional "the trichotomy of a lexicographic step" (Syntax.make_iterated_forall ([ p1; q1; p2; q2; a; b; c; d ],
      chain_of [ trichotomy_of p1 p2 q1 q2; trichotomy_of a b c d ]
        (trichotomy_of (step p1 q1 a) (step p2 q2 b) (step p1 q1 c) (step p2 q2 d)))) in
  let antisymmetric_step = propositional "the antisymmetry of a lexicographic step" (Syntax.make_iterated_forall ([ p1; q1; p2; q2; a; b; e; f ],
      chain_of [ chain_of (lifted [ p1; q2 ]) Syntax.falsity_term; chain_of (lifted [ p2; q1 ]) Syntax.falsity_term;
                 implies (reflect p2) (reflect q2); chain_of (lifted [ q1; q2 ]) e; chain_of (lifted [ a; b ]) f;
                 reflect (step p1 q1 a); reflect (step p2 q2 b) ]
        (Syntax.make_conjunction (e, f)))) in
  let total_step = propositional "the totality of a comparison" (Syntax.make_iterated_forall ([ a; b; c; d ],
      chain_of [ implies (reflect a) (reflect b); implies (reflect c) (reflect d); trichotomy_of a c b d ]
        (Syntax.make_disjunction (reflect b, reflect d)))) in
  let flags premises conclusion = propositional "a law of the flags" (chain_of (lifted premises) (reflect conclusion)) in
  let weak_weak = flags [ truth; truth ] truth and strict_weakens = flags [ falsity ] truth in
  let holds = Logic.from_equals_truth truth_fact in
  let trichotomy_base = propositional "the trichotomy of equal values" (trichotomy_of falsity falsity truth truth) in
  let antisymmetry_base = propositional "the antisymmetry of equal values"
      (chain_of (lifted [ truth; truth ]) Syntax.truth_term) in
  let decided = bounded "the decision of a comparison"
      (Syntax.make_forall (a, Syntax.make_disjunction (reflect a, Syntax.make_negation (reflect a))))
      (fun control -> Datatype.induction_tactic values >> rewrite_tac ~control lifting >> Reasoner.auto ~control []) in
  (* The facts of a field of an ordered type, proved once for each type from
     the laws of the class at its instance. *)
  let ordered_facts = ref [] in
  let ordered (ordered : field) = match ordered with
    | Recursive | Contained _ -> Internal_error.violated "lexicographic_order: an ordered field is of an ordered type"
    | Ordered { ty = field_type; compare } ->
        match List.find_opt (fun (other, _) -> Kernel.type_equal other field_type) !ordered_facts with
        | Some (_, facts) -> facts
        | None ->
            let laws = laws_at chain field_type (dictionary field_type) in
            let reflects = Internal_error.nth laws (List.length laws - 1) in
            let x = make_variable ("a", field_type) and y = make_variable ("b", field_type) and z = make_variable ("c", field_type) in
            let le = weakly compare and lt = strictly compare in
            let law what variables premises conclusion ~using =
              let goal = Syntax.make_iterated_forall (variables, chain_of premises conclusion) in
              let theorem = bounded ("the " ^ what ^ " of the order at " ^ show_type field_type) goal (fun control ->
                  map_every x_gen_tac variables >> map_every mp_tac (using ()) >> rewrite_tac ~control (reflects :: lifting)
                  >> Reasoner.auto ~control laws) in
              fun arguments -> Logic.specialise_list arguments theorem in
            let none () = [] in
            let transitive = law "transitivity" [ x; y; z ] (lifted [ le x y; le y z ]) (reflect (le x z)) ~using:none
            and strict_left = law "transitivity" [ x; y; z ] (lifted [ lt x y; le y z ]) (reflect (lt x z)) ~using:none
            and strict_right = law "transitivity" [ x; y; z ] (lifted [ le x y; lt y z ]) (reflect (lt x z)) ~using:none
            and weaken = law "totality" [ x; y ] (lifted [ lt x y ]) (reflect (le x y)) ~using:none
            and reflexive = law "reflexivity" [ x ] [] (reflect (le x x)) ~using:none
            and irreflexive = law "irreflexivity" [ x ] [] (Syntax.make_negation (reflect (lt x x))) ~using:none
            and trichotomy = law "trichotomy" [ x; y ] [] (trichotomy_of (lt x y) (lt y x) (le x y) (le y x))
                ~using:(fun () -> [ Logic.specialise (le x y) decided; Logic.specialise (le y x) decided ])
            and asymmetric = law "asymmetry" [ x; y ] (lifted [ lt x y; le y x ]) Syntax.falsity_term ~using:none
            and antisymmetric = law "antisymmetry" [ x; y ] (lifted [ le x y; le y x ]) (Syntax.make_equation (x, y))
                ~using:none in
            let facts = {
              le; lt;
              transitive = (fun a b c -> transitive [ a; b; c ]);
              strict_left = (fun a b c -> strict_left [ a; b; c ]);
              strict_right = (fun a b c -> strict_right [ a; b; c ]);
              weaken = (fun a b -> weaken [ a; b ]);
              reflexive = (fun a -> reflexive [ a ]);
              irreflexive = (fun a -> irreflexive [ a ]);
              trichotomy = (fun a b -> trichotomy [ a; b ]);
              asymmetric = (fun a b -> asymmetric [ a; b ]);
              antisymmetric = (fun a b -> antisymmetric [ a; b ]) } in
            ordered_facts := (field_type, facts) :: !ordered_facts;
            facts in
  (* [L (C xs) (C ys) s] is the lexicographic comparison of the fields. *)
  let unfolding fields (constructor : Datatype.constructor) xs ys =
    let left = compared (app constructor.constant xs) (app constructor.constant ys) s in
    let equation = bounded "the comparison of equal constructors"
        (Syntax.make_equation (left, lexicographic ~readable:true recursive fields xs ys s))
        (fun control -> rewrite_tac ~control (equations :: eliminator.equations)) in
    Logic.generalise s equation in
  (* Distinct constructors compare by [truth] or [falsity] alone. *)
  let different control = rewrite_tac ~control (equations :: eliminator.equations @ [ truth_fact; falsity_fact ]) in
  (* Analyse the goal [∀v. P v] into one case for each constructor, with
     fresh variables for its fields, keeping the induction hypotheses of
     the recursive and nested fields when [keep] is set. *)
  let cases ~keep prefix continue : tactic =
    let case (constructor : Datatype.constructor) : tactic = fun goal ->
      let fresh = List.fold_left (fun fresh v -> fresh @ [ readable_variant (goal_frees goal @ fresh) v ]) []
          (variables prefix constructor) in
      let inductive = List.exists (function Datatype.Rec | Datatype.Nested _ -> true | Datatype.Field _ -> false)
          constructor.arguments in
      let rest =
        if inductive then
          disch_then (fun hypotheses ->
              if keep then assume_tac hypotheses >> continue constructor fresh (Logic.conjuncts hypotheses)
              else continue constructor fresh [])
        else continue constructor fresh [] in
      (map_every x_gen_tac fresh >> rest) goal in
    (Datatype.induction_tactic datatype >> repeat conj_tac) >>> List.map case datatype.constructors in
  let fields_of_constructor (constructor : Datatype.constructor) =
    snd (List.find (fun ((other : Datatype.constructor), _) -> Kernel.alpha_equal other.constant constructor.constant) fields_of) in
  let same (first : Datatype.constructor) (second : Datatype.constructor) = Kernel.alpha_equal first.constant second.constant in
  (* The induction hypothesis of a recursive field, among those of a case. *)
  let hypothesis law hypotheses x =
    match List.find_opt (fun hypothesis -> Kernel.alpha_equal (conclusion hypothesis) (law x)) hypotheses with
    | Some hypothesis -> hypothesis
    | None -> Internal_error.violated "lexicographic_order: a recursive field has no induction hypothesis" in
  (* The induction hypothesis of a field [x] storing the datatype in a
     container, [every P x], as the law at each value it stores,
     [∀t. member t x ⇒ P t]. *)
  let members (nesting : Datatype_registry.nesting) hypotheses x =
    let every_member = instantiate_type_variables [ (ty, Kernel.to_type_variable nesting.hole) ] nesting.every_member in
    let stored hypothesis = match Syntax.strip_applications (conclusion hypothesis) with
      | _, [ predicate; value ] when Kernel.alpha_equal value x ->
          Some (Kernel.equality_modus_ponens (Logic.specialise_list [ predicate; x ] every_member) hypothesis)
      | _ -> None in
    match List.find_map stored hypotheses with
    | Some members -> Conversion.conversion_rule Conversion.beta_normalise_conversion members
    | None -> Internal_error.violated "lexicographic_order: a nested field has no induction hypothesis" in
  (* A law of the container's comparison at [x] with the recursive
     comparison, from the law of the recursive comparison at the values [x]
     stores. *)
  let through select (nesting : Datatype_registry.nesting) hypotheses x =
    let _, lifted, _ = container nesting in
    Container_proof.discharge_premise (Logic.specialise_list [ recursive; x ] (select lifted)) (members nesting hypotheses x) in
  (* A law, for every settling value, of the comparison of a field [x]
     holding the datatype: at a recursive field the induction hypothesis
     [law x], and at a field in a container the container's law selected
     from {!lifted}. *)
  let inductive law select field hypotheses x = match field with
    | Recursive -> hypothesis law hypotheses x
    | Contained nesting -> through select nesting hypotheses x
    | Ordered _ -> Internal_error.violated "lexicographic_order: an ordered field has no induction hypothesis" in
  let induction what law tactic =
    let x = make_variable ("x", ty) in
    bounded what (Syntax.make_forall (x, law x)) tactic in
  (* Each law is proved at one constructor field by field, from the last: a
     field holding the datatype passes the rests to its own law, and a field
     of an ordered type takes a propositional step with the laws of its
     instance. *)
  let next field = contribution ~readable:true recursive field in
  (* Monotonicity in the flag: [(R s ⇒ R t) ⇒ R (L x y s) ⇒ R (L x y t)]. *)
  let monotone_law = monotone_by compared in
  let monotone = induction "the monotonicity of the comparison" monotone_law
      (fun control -> cases ~keep:true "x" (fun cx xs hypotheses -> cases ~keep:false "y" (fun cy ys _ ->
           if not (same cx cy) then different control
           else
             let fields = fields_of_constructor cx in
             let premise = implies (reflect s) (reflect t) in
             let _, _, theorem = List.fold_right (fun (field, (x, y)) (rest_s, rest_t, theorem) ->
                 let level = match field with
                   | Recursive | Contained _ ->
                       Logic.specialise_list [ y; rest_s; rest_t ]
                         (inductive monotone_law (fun lifted -> lifted.monotone_lifted) field hypotheses x)
                   | Ordered _ ->
                       let facts = ordered field in
                       Logic.specialise_list [ facts.lt x y; facts.le x y; rest_s; rest_t ] monotone_step in
                 next field x y rest_s, next field x y rest_t, Logic.modus_ponens level theorem)
                 (List.combine fields (List.combine xs ys)) (s, t, Conversion.assumption premise) in
             pure_rewrite_tac [ unfolding fields cx xs ys ]
             >> accept_tac (Logic.generalise_list [ s; t ] (Logic.discharge premise theorem))))) in
  (* Reflexivity: [R (L x x s) = R s]. *)
  let reflexive_law = reflexive_by compared in
  let reflexive = induction "the reflexivity of the comparison" reflexive_law
      (fun _ -> cases ~keep:true "x" (fun cx xs hypotheses ->
           let fields = fields_of_constructor cx in
           let _, theorem = List.fold_right (fun (field, x) (rest, theorem) ->
               let level = match field with
                 | Recursive | Contained _ ->
                     Logic.specialise rest (inductive reflexive_law (fun lifted -> lifted.reflexive_lifted) field hypotheses x)
                 | Ordered _ ->
                     let facts = ordered field in
                     apply (Logic.specialise_list [ facts.lt x x; facts.le x x; rest ] reflexive_step)
                       [ facts.reflexive x; facts.irreflexive x ] in
               next field x x rest, Kernel.transitivity level theorem)
               (List.combine fields xs) (s, Conversion.reflexive (reflect s)) in
           pure_rewrite_tac [ unfolding fields cx xs xs ] >> accept_tac (Logic.generalise s theorem))) in
  (* Transitivity, with the flags combined: [(R s ⇒ R t ⇒ R u) ⇒
     R (L x y s) ⇒ R (L y z t) ⇒ R (L x z u)]. *)
  let transitive_law = transitive_by compared in
  let transitive = induction "the transitivity of the comparison" transitive_law
      (fun control -> cases ~keep:true "x" (fun cx xs hypotheses -> cases ~keep:false "y" (fun cy ys _ -> cases ~keep:false "z" (fun cz zs _ ->
           if not (same cx cy && same cy cz) then different control
           else
             let fields = fields_of_constructor cx in
             let premise = chain_of (lifted [ s; t ]) (reflect u) in
             let _, _, _, theorem = List.fold_right (fun (field, (x, (y, z))) (rest_xy, rest_yz, rest_xz, theorem) ->
                 let level = match field with
                   | Recursive | Contained _ ->
                       Logic.specialise_list [ y; z; rest_xy; rest_yz; rest_xz ]
                         (inductive transitive_law (fun lifted -> lifted.transitive_lifted) field hypotheses x)
                   | Ordered _ ->
                       let facts = ordered field in
                       apply (Logic.specialise_list
                                [ facts.lt x y; facts.le x y; facts.lt y z; facts.le y z; facts.lt x z; facts.le x z;
                                  rest_xy; rest_yz; rest_xz ] transitive_step)
                         [ facts.transitive x y z; facts.strict_left x y z; facts.strict_right x y z; facts.weaken y z ] in
                 next field x y rest_xy, next field y z rest_yz, next field x z rest_xz, Logic.modus_ponens level theorem)
                 (List.combine fields (List.combine xs (List.combine ys zs))) (s, t, u, Conversion.assumption premise) in
             pure_rewrite_tac [ unfolding fields cx xs ys; unfolding fields cx ys zs; unfolding fields cx xs zs ]
             >> accept_tac (Logic.generalise_list [ s; t; u ] (Logic.discharge premise theorem)))))) in
  (* Trichotomy, for every four flags of which one of the first two, or the
     last two, hold: [R s ∨ R t ∨ (R u ∧ R v) ⇒ R (L x y s) ∨ R (L y x t) ∨
     (R (L x y u) ∧ R (L y x v))]. *)
  let trichotomous_law = trichotomous_by compared in
  let trichotomous = induction "the trichotomy of the comparison" trichotomous_law
      (fun control -> cases ~keep:true "x" (fun cx xs hypotheses -> cases ~keep:false "y" (fun cy ys _ ->
           if not (same cx cy) then different control
           else
             let fields = fields_of_constructor cx in
             let premise = trichotomy_of s t u v in
             let _, theorem = List.fold_right (fun (field, (x, y)) ((xy_strict, yx_strict, xy, yx), theorem) ->
                 let level = match field with
                   | Recursive | Contained _ ->
                       Logic.specialise_list [ y; xy_strict; yx_strict; xy; yx ]
                         (inductive trichotomous_law (fun lifted -> lifted.trichotomous_lifted) field hypotheses x)
                   | Ordered _ ->
                       let facts = ordered field in
                       Logic.modus_ponens
                         (Logic.specialise_list [ facts.lt x y; facts.le x y; facts.lt y x; facts.le y x;
                                                  xy_strict; yx_strict; xy; yx ] trichotomous_step)
                         (facts.trichotomy x y) in
                 (next field x y xy_strict, next field y x yx_strict, next field x y xy, next field y x yx),
                 Logic.modus_ponens level theorem)
                 (List.combine fields (List.combine xs ys)) ((s, t, u, v), Conversion.assumption premise) in
             pure_rewrite_tac [ unfolding fields cx xs ys; unfolding fields cx ys xs ]
             >> accept_tac (Logic.generalise_list [ s; t; u; v ] (Logic.discharge premise theorem))))) in
  (* Antisymmetry, with what the flags give together: [(R s ⇒ R t ⇒ e) ⇒
     R (L x y s) ⇒ R (L y x t) ⇒ x = y ∧ e]. *)
  let antisymmetric_law = antisymmetric_by compared in
  let antisymmetric = induction "the antisymmetry of the comparison" antisymmetric_law
      (fun control -> cases ~keep:true "x" (fun cx xs hypotheses -> cases ~keep:false "y" (fun cy ys _ ->
           if not (same cx cy) then different control
           else
             let fields = fields_of_constructor cx in
             let premise = chain_of (lifted [ s; t ]) e in
             let _, theorem = List.fold_right (fun (field, (x, y)) ((xy, yx), theorem) ->
                 let rest = snd (Syntax.destruct_implication (snd (Syntax.destruct_implication (conclusion theorem)))) in
                 let level = match field with
                   | Recursive | Contained _ ->
                       Logic.specialise_list [ y; xy; yx; rest ]
                         (inductive antisymmetric_law (fun lifted -> lifted.antisymmetric_lifted) field hypotheses x)
                   | Ordered _ ->
                       let facts = ordered field in
                       apply (Logic.specialise_list
                                [ facts.lt x y; facts.le x y; facts.lt y x; facts.le y x; xy; yx; Syntax.make_equation (x, y); rest ]
                                antisymmetric_step)
                         [ facts.asymmetric x y; facts.asymmetric y x; facts.weaken y x; facts.antisymmetric x y ] in
                 (next field x y xy, next field y x yx), Logic.modus_ponens level theorem)
                 (List.combine fields (List.combine xs ys)) ((s, t), Conversion.assumption premise) in
             (* The fields are equal one by one, and so are the values; what
                the flags give follows them. *)
             let first, second = match Syntax.strip_forall (conclusion theorem) with
               | _, body ->
                   let first, rest = Syntax.destruct_implication body in
                   first, fst (Syntax.destruct_implication rest) in
             let parts = Logic.conj_parts (List.length fields + 1)
                 (apply theorem [ Conversion.assumption first; Conversion.assumption second ]) in
             let equations = List.filteri (fun index _ -> index < List.length fields) parts in
             let given = Internal_error.nth parts (List.length fields) in
             let equal = Conversion.substitution_conversion equations (app cx.constant xs) in
             pure_rewrite_tac [ unfolding fields cx xs ys; unfolding fields cx ys xs ]
             >> accept_tac (Logic.generalise_list [ s; t; e ]
                              (Logic.discharge premise (Logic.discharge first (Logic.discharge second (Logic.conj equal given)))))))) in
  (* The laws of the order [R (L x y truth)] the class asks for, from those
     of the recursive comparison at the flags [truth] and [falsity]. *)
  let x = make_variable ("x", ty) and y = make_variable ("y", ty) and z = make_variable ("z", ty) in
  let reflexive_order = Logic.generalise x
      (Kernel.equality_modus_ponens (Conversion.sym (Logic.specialise_list [ x; truth ] reflexive)) holds) in
  let transitive_order = Logic.generalise_list [ x; y; z ]
      (Logic.modus_ponens (Logic.specialise_list [ x; y; z; truth; truth; truth ] transitive) weak_weak) in
  let antisymmetric_order =
    let forward = reflect (compared x y truth) and backward = reflect (compared y x truth) in
    let both = apply (Logic.specialise_list [ x; y; truth; truth; Syntax.truth_term ] antisymmetric)
        [ antisymmetry_base; Conversion.assumption forward; Conversion.assumption backward ] in
    Logic.generalise_list [ x; y ] (Logic.discharge forward (Logic.discharge backward (Logic.left_conjunct both))) in
  let weaken a b = Logic.modus_ponens (Logic.specialise_list [ a; b; falsity; truth ] monotone) strict_weakens in
  let trichotomy =
    Logic.modus_ponens (Logic.specialise_list [ x; y; falsity; falsity; truth; truth ] trichotomous) trichotomy_base in
  let total_order = Logic.generalise_list [ x; y ]
      (apply (Logic.specialise_list [ compared x y falsity; compared x y truth; compared y x falsity; compared y x truth ]
                total_step)
         [ weaken x y; weaken y x; trichotomy ]) in
  let compare_name = member (instance_name chain.class_) (Ident.basename chain.operation.name) in
  let compare_definition, compare =
    define_binary context ~dictionaries ~classes compare_name result (fun x y -> compared x y truth) in
  let le_name = member (instance_name chain.root) (Ident.basename chain.order.name) in
  let le_definition, le =
    define_binary context ~dictionaries ~classes le_name Kernel.prop_type (fun x y ->
        reflect (app compare (dictionaries @ [ x; y ]))) in
  let definitions = [ le_definition; compare_definition ] in
  let prove_obligation unfoldings goal =
    bounded "a law of the order" goal (fun control ->
        rewrite_tac ~control (unfoldings @ definitions)
        >> Reasoner.auto ~control [ reflexive_order; transitive_order; antisymmetric_order; total_order ]) in
  let instances = declare context chain ~dictionaries ~classes ~compare ~le ~prove_obligation in
  let le_by_comparison = bounded "the order by the comparison"
      (Syntax.make_iterated_forall ([ x; y ], Syntax.make_equation (app le (dictionaries @ [ x; y ]), reflect (compared x y truth))))
      (fun control -> rewrite_tac ~control definitions)
    |> Logic.generalise_list dictionaries in
  let top_instance = snd (Internal_error.nth instances (List.length instances - 1)) in
  let stated = stated instances ~operations:[ le; compare ] in
  { Derivation_handler.instances; operations = []; laws = [];
    facts = [ member compare_name "def", [ compare_definition ], [];
              member le_name "def", [ le_definition ], [];
              member lexicographic_name "simps", [ equations ], [ Attribute.Simp ];
              member top_instance.name "simps", [ stated compare_definition; stated le_by_comparison ], [ Attribute.Simp ] ] }

let derive (vocabulary : Vocabulary.t) (context : Derivation_handler.context) : Derivation_handler.product =
  let class_, operation, result = shape ~type_class:context.type_class in
  if Option.is_some context.adopted then
    fail ("an instance of " ^ Ident.basename class_.name ^ " is derived, not adopted; declare an existing one as an instance");
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let datatype = context.datatype in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let refusal = Printf.sprintf "deriving %s for %s: " (Ident.basename class_.name) (show_type datatype.ty) in
  let refuse message = Refusal.refuse (refusal ^ message) in
  (* The superclass chain, from its root to the class: each class extends at
     most one other, and only the root and the class itself have methods. *)
  let rec classes_from (current : Type_class.t) above =
    match current.superclasses with
    | [] -> current :: above
    | [ coercion ] -> classes_from (context.type_class_of (superclass_name coercion)) (current :: above)
    | _ -> refuse ("the superclasses of " ^ Ident.basename current.name ^ " are not a chain") in
  let classes = classes_from class_ [] in
  let root = Internal_error.head classes in
  let order = match root.methods with
    | [ order ] when Kernel.type_equal order.ty
          (Syntax.make_function_type (root.parameter, Syntax.make_function_type (root.parameter, Kernel.prop_type))) -> order
    | _ -> refuse ("the root class " ^ Ident.basename root.name ^ " must have one method, a relation") in
  List.iter (fun (middle : Type_class.t) ->
      if middle.methods <> [] && Ident.to_string middle.name <> Ident.to_string class_.name
         && Ident.to_string middle.name <> Ident.to_string root.name then
        refuse ("the class " ^ Ident.basename middle.name ^ " between them has methods of its own")) classes;
  let head = fst (Syntax.destruct_type datatype.ty) in
  List.iter (fun (member : Type_class.t) ->
      match Type_class.declared_instance environment ~type_class:member.name ~head with
      | Some existing -> refuse ("the instance " ^ Ident.to_string existing ^ " is already declared; the derivation declares the whole chain")
      | None -> ()) classes;
  let chain = { class_; operation; classes; root; order; type_class_of = context.type_class_of } in
  match Datatype_registry.as_enumeration datatype with
  | Some index -> enumeration vocabulary context chain index ~refusal
  | None -> structural vocabulary context chain ~result ~refusal
