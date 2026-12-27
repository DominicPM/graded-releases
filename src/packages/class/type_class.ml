[@@@warning "+4"]

(** Type classes, derived by conservative extension.

    The class is the comprehension of its operations record cut down to the
    lawful bundles, its methods are that record's selectors after the
    representation, and its instances are introduced by unique specification
    from the user's proof of the laws.  Every step is a principle the system
    already has; nothing here is axiomatic. *)

open Kernel
open Syntax
open Conversion
open Logic

type operation = {
  name : Ident.t;
  ty : simple_type;
  field : Ident.t;
  constant : term;
  unfold : thm;
}

type t = {
  name : Ident.t;
  parameter : simple_type;
  ty : simple_type;
  carrier : Subtype.t;
  operations_record : Structure.t;
  superclasses : operation list;
  methods : operation list;
  laws : (Ident.t * thm) list;
  coherence : thm list;
  presentation : Type_class_spec.t;
}

type instance = {
  name : Ident.t;
  type_class : Ident.t;
  head : string option;
  constant : term;
  defining : thm;
  unfoldings : thm list;
  laws : (Ident.t * thm) list;
}

let restore_operation ~name ~ty ~field ~constant ~unfold = {name; ty; field; constant; unfold}

let restore ~name ~parameter ~ty ~carrier ~operations_record ~superclasses ~methods ~laws ~coherence ~presentation =
  {name; parameter; ty; carrier; operations_record; superclasses; methods; laws; coherence; presentation}

let operations (class_ : t) = class_.superclasses @ class_.methods

let operation (class_ : t) name =
  match
    List.find_opt (fun (op : operation) -> Ident.to_string op.name = Ident.to_string name) (operations class_)
  with
  | Some op -> op
  | None ->
      Refusal.refuse
        ("class: " ^ Ident.to_string class_.name ^ " has no operation " ^ Ident.to_string name)

(** Representation fields belong to their class. Two classes in the same
    namespace may inherit the same superclass without sharing a field. *)
let field_of class_name name = Ident.make (Ident.components class_name @ ["op_" ^ Ident.basename name])

(** The constant an operation becomes.  A method keeps the name it was
    declared with; a superclass becomes a coercion within the class. *)
let constant_of class_name (name, _) ~superclass =
  if superclass then Ident.make (Ident.components class_name @ ["super_" ^ Ident.basename name]) else name

(** The term the instance binds to an operation. *)
let binding (spec : Instance_spec.t) name =
  match
    List.find_opt
      (fun (b : Instance_spec.binding) -> Ident.to_string b.name = Ident.to_string name)
      (spec.superclasses @ spec.methods)
  with
  | Some b -> b.value
  | None -> Refusal.refuse ("instance: nothing is supplied for " ^ Ident.to_string name)

(** The laws, with each operation variable replaced by a term of the same
    type at [ty].  The class's predicate, an instance's obligation and an
    instance's membership statement are the three instances of this. *)
let laws_over (presentation : Type_class_spec.t) ty replacements =
  let theta = [ (ty, to_type_variable (make_type_variable presentation.parameter)) ] in
  let pairs = List.map2 (fun replacement variable -> (replacement, to_variable (instantiate theta variable)))
      replacements (Type_class_spec.variables presentation) in
  match presentation.laws with
  | [] -> truth_term
  | laws -> make_conjunctions (List.map (fun (law : Type_class_spec.law) -> substitute pairs (instantiate theta law.statement)) laws)

let obligation (class_ : t) (spec : Instance_spec.t) =
  laws_over class_.presentation spec.head
    (List.map (fun (name, _) -> binding spec name) (Type_class_spec.operations class_.presentation))

let dictionaries environment name =
  Class_registry.dictionaries (Environment.classes environment) (Ident.to_string name)

let declared_instance environment ~type_class ~head =
  Option.map
    (fun (instance : Class_registry.instance) -> instance.name)
    (Class_registry.find_instance (Environment.classes environment) ~type_class ~head)

let sort environment classes = Class_registry.superclass_closure (Environment.classes environment) classes

module type Package = sig
  val define : Environment.t -> superclasses:t list -> Type_class_spec.t -> t
  val dictionary_intro : t -> thm
  val define_instance : Environment.t -> t -> Instance_spec.t -> thm -> instance
end

module Make (R : Structure.Package) = struct
  let signature environment = Environment.signature environment

  let constant environment name = make_constant (signature environment) (Ident.to_string name, [])

  (** The selector for an operation's field, at an instance of the class's
      parameter. *)
  let selector (class_ : t) theta (op : operation) =
    let host = substitute_types theta class_.operations_record.Structure.ty in
    at_type (Structure.select class_.operations_record op.field) (make_function_type (host, substitute_types theta op.ty))

  let declare environment (presentation : Type_class_spec.t) ~superclasses =
    (* Equality of complete ancestor dictionaries is part of the class's
       defining predicate, not an assumption made by dictionary resolution.
       Parent coherence means one route per parent and ancestor suffices. *)
    let registry = Environment.classes environment in
    let ancestors = Class_registry.superclass_closure registry
        (List.map (fun (parent : t) -> parent.name) superclasses) in
    let project value name =
      let constant = constant environment name in
      let domain, _ = destruct_function_type (type_of constant) in
      let theta = type_match domain (type_of value) [] in
      make_application (instantiate theta constant, value) in
    let coherence = List.concat_map (fun ancestor ->
        let routes = List.filter_map (fun (parent : Type_class_spec.superclass) ->
            match Class_registry.coercion registry ~from:parent.name ~into:ancestor with
            | Unreachable -> None
            | Unique route ->
                let value = List.fold_left project (make_variable (Ident.basename parent.name, parent.ty)) route in
                let field = constant_of presentation.name (parent.name, parent.ty) ~superclass:true in
                Some (field :: route, value)) presentation.superclasses
          |> List.sort (fun (left, _) (right, _) -> Class_registry.compare_routes left right) in
        match routes with
        | [] | [_] -> []
        | (_, canonical) :: rest -> List.map (fun (_, other) -> make_equation (other, canonical)) rest) ancestors in
    List.iter (fun (law : Type_class_spec.law) ->
        if Type_class_spec.reserved law.name then
          Refusal.refuse ("class: the law name " ^ Ident.to_string law.name
                    ^ " is reserved for the coherence laws the package generates; give the law another name"))
      presentation.laws;
    let generated = List.mapi (fun index statement ->
        {Type_class_spec.name = Type_class_spec.coherence_law (index + 1); statement}) coherence in
    let presentation = {presentation with laws = presentation.laws @ generated} in
    Type_class_spec.check presentation;
    let declared = List.map (fun (s : Type_class_spec.superclass) -> Ident.to_string s.name) presentation.superclasses in
    if List.map (fun (class_ : t) -> Ident.to_string class_.name) superclasses <> declared then
      Refusal.refuse "class: the resolved superclasses are not the ones declared";
    let parameter = make_type_variable presentation.parameter in
    (* A superclass field holds that class's dictionary at this parameter, and
       nothing else: a field at another type would name the superclass but
       carry an unrelated dictionary through every coercion. *)
    let show ty = Printer.string_of_type (Printer.options (Environment.syntax environment)) ty in
    List.iter2
      (fun (declared : Type_class_spec.superclass) (class_ : t) ->
        let expected = substitute_types [ (parameter, to_type_variable class_.parameter) ] class_.ty in
        if not (type_equal declared.ty expected) then
          Refusal.refuse ("class: the superclass " ^ Ident.to_string class_.name ^ " must be held at " ^ show expected
                    ^ ", its dictionary at the parameter, not at " ^ show declared.ty))
      presentation.superclasses superclasses;
    let declarations = Type_class_spec.operations presentation in
    let count = List.length presentation.superclasses in

    (* The operations record: one field per superclass, then one per method.
       A dictionary is only ever built whole and read, so it has no updates. *)
    let record =
      R.define_structure environment ~updates:false
        {
          Structure_spec.name = Ident.make (Ident.components presentation.name @ ["operations"]);
          parameters = [ presentation.parameter ];
          fields =
            List.map
              (fun (name, ty) -> { Structure_spec.name = field_of presentation.name name; ty })
              declarations;
        }
    in

    (* The class, as the comprehension of the lawful bundles.  No inhabitance
       is claimed: an unsatisfiable class is an empty type. *)
    let o = make_variable ("o", record.Structure.ty) in
    let selectors =
      List.map (fun (name, _) -> make_application (Structure.select record (field_of presentation.name name), o)) declarations
    in
    let carrier =
      Environment.declare environment (fun signature ->
          Subtype.define signature
            {
              Subtype_spec.name = presentation.name;
              representation = Generated_name.sibling "rep" presentation.name;
              parameters = [ presentation.parameter ];
              predicate = make_abstraction (o, laws_over presentation parameter selectors);
            })
    in

    (* The methods and superclass coercions.  Their defining equations are not
       registered as rewrites: unfolding [C.m d] into [ops.m (rep d)]
       everywhere would expose the representation in every goal. *)
    let d = make_variable ("d", carrier.Subtype.ty) in
    let declare_operation index (name, ty) =
      let spelling = constant_of presentation.name (name, ty) ~superclass:(index < count) in
      let field = field_of presentation.name name in
      let unfold =
        Definition.define environment ~simp:false
          {
            Definition_spec.name = spelling;
            context = [];
            signature = make_function_type (carrier.Subtype.ty, ty);
            clauses =
              [
                {
                  Definition_spec.quantified = [];
                  arguments = [ Definition_spec.Variable ("d", carrier.Subtype.ty) ];
                  body = make_application (Structure.select record field, make_application (carrier.Subtype.rep, d));
                };
              ];
          }
      in
      { name; ty; field; constant = constant environment spelling; unfold }
    in
    let declared_operations = List.mapi declare_operation declarations in

    (* The laws, recovered from membership and restated of the methods. *)
    let folds = List.map (fun (op : operation) -> generalise d (sym (Logic.specialise d op.unfold))) declared_operations in
    let expected =
      laws_over presentation parameter (List.map (fun (op : operation) -> make_application (op.constant, d)) declared_operations)
    in
    let laws =
      match presentation.laws with
      | [] -> []
      | statements ->
          let member = Rewrite.pure_rewrite_rule folds (Subtype.member_rep carrier d) in
          if not (alpha_equal (conclusion member) expected) then
            Package_diagnostic.mismatch ~syntax:(Environment.syntax environment)
              "class: a law did not restate itself in terms of the class's methods" ~expected ~reached:(conclusion member);
          List.map2
            (fun (law : Type_class_spec.law) part -> (law.name, generalise d part))
            statements
            (conj_parts (List.length statements) member)
    in
    let superclasses, methods =
      (List.filteri (fun index _ -> index < count) declared_operations,
       List.filteri (fun index _ -> index >= count) declared_operations)
    in

    (* What a parse and a print need: every operation takes this class's
       dictionary as its leading argument, and the elaborator supplies it. *)
    Environment.register_class environment
      (Class_registry.make ~name:presentation.name ~parameter ~ty:carrier.Subtype.ty
         ~superclasses:
           (List.map
              (fun (op : operation) -> (op.name, constant_of presentation.name (op.name, op.ty) ~superclass:true))
              superclasses)
         ~methods:(List.map (fun (op : operation) -> op.name) methods));
    List.iteri
      (fun index (name, ty) ->
        Environment.register_dictionaries environment
          (constant_of presentation.name (name, ty) ~superclass:(index < count))
          [ presentation.name ])
      declarations;
    {
      name = presentation.name;
      parameter;
      ty = carrier.Subtype.ty;
      carrier;
      operations_record = record;
      superclasses;
      methods;
      laws;
      coherence = List.filter_map (fun (name, theorem) ->
          if List.exists (fun (law : Type_class_spec.law) -> law.name = name) generated
          then Some theorem else None) laws;
      presentation;
    }

  let define environment ~superclasses presentation =
    Environment.transaction environment (fun () -> declare environment presentation ~superclasses)

  let operation_bundle (class_ : t) theta head values =
    let host = substitute_types theta class_.operations_record.Structure.ty in
    let bundle =
      make_applications
        ( at_type class_.operations_record.Structure.construct
            (List.fold_right (fun value ty -> make_function_type (type_of value, ty)) values host),
          values )
    in
    let target =
      laws_over class_.presentation head
        (List.map (fun op -> make_application (selector class_ theta op, bundle)) (operations class_))
    in
    let reduced = Conversion.try_conversion (Rewrite.pure_rewrite_conversion class_.operations_record.Structure.simps) target in
    let goal = laws_over class_.presentation head values in
    if not (alpha_equal (right_side (conclusion reduced)) goal) then
      Package_diagnostic.mismatch "instance: the laws did not reduce to the operations supplied"
        ~expected:goal ~reached:(right_side (conclusion reduced));
    bundle, goal, reduced

  (* Membership gives a local dictionary without choosing an instance.
     Retain every law, including the equations between superclass routes. *)
  let dictionary_intro (class_ : t) =
    let values = Type_class_spec.variables class_.presentation in
    let bundle, goal, reduced = operation_bundle class_ [] class_.parameter values in
    let proof = if class_.laws = [] then truth else assumption goal in
    let member = equality_modus_ponens (sym reduced) proof in
    let witness = existence (Subtype.unique_element class_.carrier bundle member) in
    let result = choose_chain_fresh values 1 witness (fun variables representation ->
        let d = List.hd variables in
        let project (op : operation) =
          Rewrite.pure_rewrite_rule (representation :: class_.operations_record.Structure.simps)
            (Logic.specialise d op.unfold) in
        simple_exists d (list_conj (List.map project (operations class_)))) in
    generalise_list values (if class_.laws = [] then result else discharge goal result)

  let declare_instance environment (class_ : t) (spec : Instance_spec.t) proof =
    Instance_spec.check spec;
    if Ident.to_string spec.type_class <> Ident.to_string class_.name then
      Refusal.refuse
        ("instance: " ^ Ident.to_string spec.type_class ^ " is not " ^ Ident.to_string class_.name);
    let declarations = Type_class_spec.operations class_.presentation in
    List.iter
      (fun (b : Instance_spec.binding) ->
        if not (List.exists (fun (name, _) -> Ident.to_string name = Ident.to_string b.name) declarations) then
          Refusal.refuse
            (Ident.to_string b.name ^ " is not an operation of " ^ Ident.to_string class_.name))
      (spec.superclasses @ spec.methods);
    let theta = [ (spec.head, to_type_variable class_.parameter) ] in
    let values = List.map (fun (name, _) -> binding spec name) declarations in

    (* The bundle the instance supplies, and the laws of it, which is what the
       user proved: the record's own rules carry one statement to the other. *)
    let bundle, goal, reduced = operation_bundle class_ theta spec.head values in
    if not (alpha_equal (conclusion proof) goal) then Refusal.refuse "instance: the proof does not establish the laws";
    if hypotheses proof <> [] then Refusal.refuse "instance: the proof of the laws rests on hypotheses";
    let member = equality_modus_ponens (sym reduced) proof in

    (* The constant.  A ground instance is an element; a parametric one is a
       function of its context, assembled by unique choice at the grade of the
       law proof, so it costs nothing beyond it. *)
    let one = Subtype.unique_element (Subtype.instantiate theta class_.carrier) bundle member in
    let existence =
      if spec.context = [] then one else Schemas.unique_skolem spec.context (generalise_list spec.context one)
    in
    let bound, body = destruct_unique_exists (conclusion existence) in
    let defining =
      Specification.define environment
        { Specification_spec.name = spec.name; context = []; predicate = make_abstraction (bound, body) }
        existence
    in
    let dictionary = make_applications (constant environment spec.name, spec.context) in

    (* Each method at this instance returns the operation supplied for it.
       The method's definition is unfolded at the top only: the operation
       supplied may itself use the method at another instance, as zero of
       the reals is the real of the rational zero, and that use stays. *)
    let class_at = substitute_types theta class_.ty in
    let unfolding (op : operation) value =
      let applied =
        make_application (at_type op.constant (make_function_type (class_at, substitute_types theta op.ty)), dictionary)
      in
      let rule =
        Conversion.then_conversion (Rewrite.top_rewrite_conversion op.unfold)
          (Rewrite.pure_rewrite_conversion (defining :: class_.operations_record.Structure.simps))
          applied
      in
      if not (alpha_equal (right_side (conclusion rule)) value) then
        Refusal.refuse ("instance: " ^ Ident.to_string op.name ^ " did not reduce to the operation supplied");
      generalise_list spec.context rule
    in
    let head = Instance_spec.head_constructor spec in
    let constant = constant environment spec.name in
    let unfoldings = List.map2 unfolding (operations class_) values in

    (* The laws again, at this instance.  A class-generic law is conditional
       on a dictionary and so is not matched at a concrete type by first-order
       rewriting; the same law with this instance's dictionary supplied and
       its methods reduced away is unconditional, and is.  [Logic.specialise] does
       not instantiate types, so the law is carried to the instance's head
       first. *)
    let specialise (name, law) =
      (name, generalise_list spec.context
               (Rewrite.pure_rewrite_rule unfoldings (Logic.specialise dictionary (instantiate_type_variables theta law)))) in
    Environment.register_instance environment
      { Class_registry.name = spec.name; type_class = class_.name; head; ty = type_of constant; unfoldings };
    {
      name = spec.name;
      type_class = class_.name;
      head;
      constant;
      defining;
      unfoldings;
      laws = List.map specialise class_.laws;
    }

  let define_instance environment class_ spec proof =
    Environment.transaction environment (fun () -> declare_instance environment class_ spec proof)
end
