[@@@warning "+4"]

open Kernel

let name = "discriminators"

let roles : Derivation_handler.role list = [
  {role = "truth"; description = "the true value"};
  {role = "falsity"; description = "the false value"};
  {role = "reflection"; description = "the proposition a value states"};
]

let fail message = Refusal.refuse (name ^ ": " ^ message)

module Vocabulary = struct
  type t = { truth : term; falsity : term; reflection : term; truth_rule : thm; falsity_rule : thm }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "truth", vocabulary.truth; "falsity", vocabulary.falsity; "reflection", vocabulary.reflection ];
      facts = [ "truth", vocabulary.truth_rule; "falsity", vocabulary.falsity_rule ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { truth = term "truth"; falsity = term "falsity"; reflection = term "reflection";
      truth_rule = fact "truth"; falsity_rule = fact "falsity" }
end

type vocabulary = Vocabulary.t

let encode = Vocabulary.encode
let decode = Vocabulary.decode

let accept environment ~scope ~type_class ~terms ~facts =
  if Option.is_some type_class then fail "the discriminators are operations, not an instance: name no class";
  let syntax = Environment.syntax environment in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
  let term role = match List.assoc_opt role terms with
    | Some term -> term
    | None -> fail ("no term is bound to " ^ role) in
  let truth = term "truth" in
  let result = type_of truth in
  let typed role ty =
    let value = term role in
    if not (type_equal (type_of value) ty) then
      fail (Printf.sprintf "%s must have type %s, not %s" role (show_type ty) (show_type (type_of value)));
    value in
  let falsity = typed "falsity" result in
  let reflection = typed "reflection" (Syntax.make_function_type (result, prop_type)) in
  let reflect value = make_application (reflection, value) in
  let rule ~left ~right =
    match Derivation_handler.rule facts ~left ~right with
    | Some rule -> Logic.generalise_all rule
    | None -> fail (Printf.sprintf "no fact given rewrites %s to %s" (show left) (show right)) in
  let truth_rule = rule ~left:(reflect truth) ~right:Syntax.truth_term in
  let falsity_rule = rule ~left:(reflect falsity) ~right:Syntax.falsity_term in
  { Vocabulary.truth; falsity; reflection; truth_rule; falsity_rule }

let derive (vocabulary : Vocabulary.t) (context : Derivation_handler.context) : Derivation_handler.product =
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let datatype = context.datatype in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let refuse message =
    Refusal.refuse (Printf.sprintf "deriving %s for %s: %s" (Ident.basename context.derivation)
                (show_type datatype.ty) message) in
  if Option.is_some context.adopted then refuse "the discriminators are defined by the derivation, not adopted";
  if Option.is_some (Datatype_registry.as_enumeration datatype) then
    refuse "an enumeration's constructors are told apart by its equality: use x == C";
  (match datatype.constructors with
   | [ _ ] -> refuse "a datatype of one constructor has no constructors to tell apart"
   | _ -> ());
  let {Vocabulary.truth; falsity; reflection; truth_rule; falsity_rule} = vocabulary in
  let reflections = [ truth_rule; falsity_rule ] in
  List.iter (fun law ->
      if not (World.leq (grade law) context.bound) then
        refuse (Printf.sprintf "the facts of the discriminators are at grade %s, beyond the bound %s"
                  (World_name.name (grade law)) (World_name.name context.bound))) reflections;
  let result = type_of truth in
  let fields (constructor : Datatype.constructor) =
    List.mapi (fun index argument ->
        make_variable ("x" ^ string_of_int (index + 1), Datatype.argument_type datatype.ty argument))
      constructor.arguments in
  let signature = Syntax.make_function_type (datatype.ty, result) in
  let t = make_variable ("t", datatype.ty) in
  let rules = datatype.injective @ Datatype.distinct datatype @ reflections in
  let ss = Simp.addsimps Simp.basic_ss rules in
  (* [lift (T.is_c t) ⇔ ∃xs. t = C xs], by cases on [t]: at each
     constructor the discriminator's equation leaves [⊤] or [⊥], and the
     constructors' injectivity and distinctness the other side. *)
  let characterise (constructor : Datatype.constructor) discriminator equations =
    let xs = fields constructor in
    let statement = Syntax.make_forall (t, Syntax.make_iff (make_application (reflection, make_application (discriminator, t)),
        Syntax.make_iterated_exists (xs, Syntax.make_equation (t, Syntax.make_applications (constructor.constant, xs))))) in
    let open Tactics in
    let case (other : Datatype.constructor) : tactic = fun goal ->
      let fresh = List.fold_left (fun fresh argument ->
          let v = make_variable ("y" ^ string_of_int (List.length fresh + 1), Datatype.argument_type datatype.ty argument) in
          fresh @ [ readable_variant (goal_frees goal @ fresh) v ]) [] other.arguments in
      let hypotheses = not (List.for_all Datatype_registry.is_field other.arguments) in
      (map_every x_gen_tac fresh >> (if hypotheses then disch_then (fun _ -> all_tac) else all_tac)
       >> rewrite_tac equations >> Reasoner.auto ~ss rules) goal in
    try prove ~bound:context.bound statement
          ((Datatype.induction_tactic datatype >> repeat conj_tac) >>> List.map case datatype.constructors)
    with Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("the discriminator of " ^ Ident.basename constructor.name ^ " was not characterised: " ^ message) in
  let declare (constructor : Datatype.constructor) base =
    let discriminator_name = Generated_name.member base context.name in
    let clause (other : Datatype.constructor) =
      { Definition_spec.quantified = [];
        arguments = [ Definition_spec.Constructor (other.constant,
                                                    List.map (fun field -> Definition_spec.Variable (Syntax.destruct_variable field))
                                                      (fields other)) ];
        body = (if Ident.to_string other.name = Ident.to_string constructor.name then truth else falsity) } in
    let spec = { Definition_spec.name = discriminator_name; signature; context = [];
                 clauses = List.map clause datatype.constructors } in
    let defined = Definition.define_function environment spec in
    let discriminator = make_constant_at_type (Environment.signature environment) (Ident.to_string discriminator_name, signature) in
    let equations = Logic.conjuncts defined.equations in
    let characterisation = characterise constructor discriminator equations in
    ((base, discriminator), (base, defined.equations),
     [ (Generated_name.member "simps" discriminator_name, equations, [ Attribute.Simp ]);
       (Generated_name.member (base ^ "_iff") context.name, [ characterisation ], []) ]) in
  let names = Constructor_name.prefixed "is_"
      (List.map (fun (constructor : Datatype.constructor) -> Ident.basename constructor.name) datatype.constructors) in
  let declared = List.map2 declare datatype.constructors names in
  { instances = []; operations = List.map (fun (operation, _, _) -> operation) declared;
    laws = List.map (fun (_, law, _) -> law) declared; facts = List.concat_map (fun (_, _, facts) -> facts) declared }
