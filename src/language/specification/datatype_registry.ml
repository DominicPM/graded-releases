[@@@warning "+4"]

(** Constructor interfaces, which parsing and the definition package read.
    Datatypes, structures and the built-in representations construct entries
    from their checked laws; Definition consumes their recursors. *)
open Kernel

type arg = Field of simple_type | Rec | Nested of nesting

and nesting = {
  body : simple_type;
  hole : simple_type;
  container : Container_certificate.t;
  mapping : term;
  target : simple_type;
  contents_map : thm;
  injective : thm;
  lift : thm;
  injective_on : thm;
  lift_on : thm;
  related_map : thm;
  map : term;
  map_law : thm;
  every : term;
  every_law : thm;
  member : term;
  member_law : thm;
  composition : thm;
  identity : thm;
  congruence : thm;
  member_map : thm;
  every_member : thm;
  member_equations : thm list;
  paths : thm list;
  equal_by : Container_interface_registry.operation option;
  compare_by : Container_interface_registry.operation option;
  total : Container_interface_registry.operation option;
  relation : (relation, string) result;
}

and relation = {
  related : term;
  related_law : thm;
  related_equality : thm;
  related_converse : thm;
  related_compose : thm;
  related_member : thm;
  related_mono_member : thm;
  related_map_left : thm;
  related_map_right : thm;
}

type constructor = {
  name : Ident.t;
  constant : term;
  arguments : arg list;
}

type eliminator = {
  combinator : term;
  equations : thm list;
}

type enumeration = {
  index : term;
  values : thm list;
  index_injective : thm;
}

type shape =
  | Enumeration of { enumeration : enumeration; basis : Constructor_distinctness.t }
  | Indexed of { basis : Constructor_distinctness.t; distinct : thm list Deferred.t }
  | General of { distinct : thm list Deferred.t }

type group = { sorts : simple_type list; sort : int; mutual_induct : thm; mutual_recursion : thm }

type t = {
  ty : simple_type;
  constructors : constructor list;
  shape : shape;
  injective : thm list;
  induct : thm;
  cases : thm;
  recursion : thm;
  result_ty : simple_type;
  eliminator : eliminator;
  group : group option;
}

let internal message = invalid_arg ("internal: datatype registry: " ^ message)

let group ~sorts ~sort ~mutual_induct ~mutual_recursion =
  if sort < 0 || sort >= List.length sorts || List.length sorts < 2 then
    internal "a datatype is one sort of a group of several";
  { sorts; sort; mutual_induct; mutual_recursion }

let argument_type ty = function
  | Field field -> field
  | Rec -> ty
  | Nested nesting -> substitute_types [ ty, to_type_variable nesting.hole ] nesting.body

let relation ~related ~related_law ~related_equality ~related_converse ~related_compose ~related_member
    ~related_mono_member ~related_map_left ~related_map_right =
  { related; related_law; related_equality; related_converse; related_compose; related_member; related_mono_member;
    related_map_left; related_map_right }

let relation_laws relation =
  [ relation.related_law; relation.related_equality; relation.related_converse; relation.related_compose;
    relation.related_member; relation.related_mono_member; relation.related_map_left; relation.related_map_right ]

let nesting ~equal_by ~compare_by ~total ~relation ~container ~mapping ~target ~contents_map ~injective ~lift ~injective_on ~lift_on ~related_map ~map
    ~map_law ~every ~every_law ~member ~member_law ~composition ~identity ~congruence ~member_map ~every_member
    ~member_equations ~paths =
  let presentation = container.Container_certificate.presentation in
  let hole = presentation.parameter and body = presentation.value_type in
  if not (is_type_variable hole) then internal "the hole of a nested argument is not a type variable";
  if not (is_type_variable target) || Syntax.type_member target (hole :: type_variables body) then
    internal "the target of a nested map is not a fresh type variable";
  let arrow = Syntax.make_function_type in
  let mapped = substitute_types [ target, to_type_variable hole ] body in
  let expect what term ty =
    if not (type_equal (type_of term) ty) then internal ("the " ^ what ^ " of a nested argument has the wrong type") in
  expect "container map" mapping (arrow (arrow (hole, target), arrow (body, mapped)));
  expect "public map" map (type_of mapping);
  expect "universal predicate" every (arrow (arrow (hole, prop_type), arrow (body, prop_type)));
  expect "membership" member (arrow (hole, arrow (body, prop_type)));
  if not (List.for_all (fun law -> hypotheses law = [] && free_variables (conclusion law) = [])
            (composition :: identity :: congruence :: member_map :: every_member :: paths @ member_equations
             @ (match relation with Ok relation -> relation_laws relation | Error _ -> []))) then
    internal "the public, membership and path laws of a nested argument are not closed";
  Result.iter (fun relation ->
      expect "relation lift" relation.related
        (arrow (arrow (hole, arrow (target, prop_type)), arrow (body, arrow (mapped, prop_type))))) relation;
  List.iter (fun (kind, operation) -> match operation with
      | None -> ()
      | Some (operation : Container_interface_registry.operation) ->
          let typed = Syntax.is_constant operation.constant
            && Option.equal term_equal
                 (Container_interface_registry.checked kind ~value_type:body ~parameter:hole ~target_parameter:target operation.constant)
                 (Some operation.constant) in
          if not typed then internal ("the " ^ Container_interface_registry.kind_name kind ^ " of a nested argument has the wrong type"))
    [ Container_interface_registry.Equal_by, equal_by; Compare_by, compare_by; Total, total ];
  { body; hole; container; mapping; target; contents_map; injective; lift; injective_on; lift_on; related_map; map; map_law; every;
    every_law; member; member_law; composition; identity; congruence; member_map; every_member; member_equations;
    paths; equal_by; compare_by; total; relation }

let related nesting ~element relation value other =
  let target = fst (Syntax.destruct_function_type (snd (Syntax.destruct_function_type (type_of relation)))) in
  (* Built in the hole and the target, which are apart from each other
     and from the body's type variables, and then instantiated at both at
     once, as the container's laws are: the element and the other value's
     elements are the caller's types, which may name a type variable as
     the hole is named, as a function over [list α] may. *)
  let instance = [ element, to_type_variable nesting.hole; target, to_type_variable nesting.target ] in
  let generic = nesting.container.Container_certificate.presentation in
  let variables = [ make_variable ("relation", Syntax.make_function_type (nesting.hole,
                                                                         Syntax.make_function_type (nesting.target, prop_type)));
                    make_variable ("value", generic.value_type);
                    make_variable ("other", substitute_types [ nesting.target, to_type_variable nesting.hole ] nesting.body) ] in
  let lifted = match variables with
    | [ r; v; o ] -> Container_certificate.related generic r v o
    | _ -> internal "a lifted relation has a relation and two values" in
  substitute (List.map2 (fun actual variable -> actual, to_variable (Kernel.instantiate instance variable))
                [ relation; value; other ] variables)
    (Kernel.instantiate instance lifted)

type step = Apply of term | Project of term

let path nesting ~field term =
  let projection constant = List.find_map (fun rule ->
      let _, law = Syntax.strip_forall (conclusion rule) in
      let head = fst (Syntax.strip_applications (Syntax.left_side law)) in
      if Syntax.is_constant head && Syntax.is_constant constant
         && fst (Syntax.destruct_constant head) = fst (Syntax.destruct_constant constant) then Some head else None)
      nesting.paths in
  let rec go term =
    if Kernel.alpha_equal term field then Some []
    else if Syntax.is_application term then
      let operator, operand = Syntax.destruct_application term in
      match go operator with
      | Some steps -> Some (steps @ [ Apply operand ])
      | None ->
          match projection operator with
          | Some generic -> Option.map (fun steps -> steps @ [ Project generic ]) (go operand)
          | None -> None
    else None in
  go term

(** A law with its own type variables, those beyond the body's, hole and
    target, as the composition and relation-composition laws have, renamed
    apart from a substitution's, so that instantiating the parameters leaves
    it as general as it was. *)
let apart substitution nesting law =
  let own = nesting.hole :: nesting.target :: type_variables nesting.body in
  let taken = List.concat_map (fun (ty, variable) -> (variable : type_variable :> simple_type) :: type_variables ty) substitution
              @ own in
  let names = ref (List.map Syntax.destruct_type_variable (taken @ term_type_variables (conclusion law))) in
  let renaming = List.filter_map (fun variable ->
      if Syntax.type_member variable own || not (Syntax.type_member variable taken) then None
      else
        let rec fresh name = if List.mem name !names then fresh (name ^ "'") else name in
        let name = fresh (Syntax.destruct_type_variable variable) in
        names := name :: !names;
        Some (make_type_variable name, to_type_variable variable))
      (term_type_variables (conclusion law)) in
  if renaming = [] then law else instantiate_type_variables renaming law

(* The nesting with [substitution] applied throughout, its hole and target
   among the rest, and [general] applied first to the laws with type
   variables of their own. *)
let substitute ~general substitution nesting =
  let ty = substitute_types substitution and tm = Kernel.instantiate substitution
  and th = instantiate_type_variables substitution in
  let operation = Option.map (fun (operation : Container_interface_registry.operation) ->
      Container_interface_registry.with_constant operation (tm operation.constant)) in
  { body = ty nesting.body; hole = ty nesting.hole; container = Container_certificate.instantiate substitution nesting.container;
    mapping = tm nesting.mapping; target = ty nesting.target; contents_map = th nesting.contents_map;
    injective = th nesting.injective; lift = th nesting.lift; injective_on = th nesting.injective_on;
    lift_on = th nesting.lift_on; related_map = th nesting.related_map;
    map = tm nesting.map; map_law = th nesting.map_law; every = tm nesting.every; every_law = th nesting.every_law;
    member = tm nesting.member; member_law = th nesting.member_law;
    composition = th (general nesting.composition); identity = th nesting.identity;
    congruence = th nesting.congruence; member_map = th nesting.member_map; every_member = th nesting.every_member;
    member_equations = List.map th nesting.member_equations; paths = nesting.paths;
    equal_by = operation nesting.equal_by; compare_by = operation nesting.compare_by;
    total = operation nesting.total;
    relation = Result.map (fun relation ->
        let general law = th (general law) in
        { related = tm relation.related; related_law = th relation.related_law;
          related_equality = th relation.related_equality; related_converse = th relation.related_converse;
          related_compose = general relation.related_compose; related_member = th relation.related_member;
          related_mono_member = th relation.related_mono_member;
          related_map_left = general relation.related_map_left;
          related_map_right = general relation.related_map_right }) nesting.relation }

(* The nesting with its hole and target renamed apart from the type
   variables [substitution] introduces: instantiating a parameter at the
   type variable that names the hole, as the certificate of a datatype
   nested in another may, would otherwise make the parameter and the hole
   one variable. *)
let hole_apart substitution nesting =
  let introduced = List.concat_map (fun (ty, _) -> type_variables ty) substitution in
  let clashing = List.filter (fun variable -> Syntax.type_member variable introduced) [ nesting.hole; nesting.target ] in
  if clashing = [] then nesting
  else
    let laws = nesting.composition :: (match nesting.relation with
        | Ok relation -> [ relation.related_compose; relation.related_map_left; relation.related_map_right ]
        | Error _ -> []) in
    let names = ref (List.map Syntax.destruct_type_variable
                       (introduced @ List.map (fun (_, variable) -> (variable : type_variable :> simple_type)) substitution
                        @ nesting.hole :: nesting.target :: type_variables nesting.body
                        @ List.concat_map (fun law -> term_type_variables (conclusion law)) laws)) in
    let renaming = List.map (fun variable ->
        let rec fresh name = if List.mem name !names then fresh (name ^ "'") else name in
        let name = fresh (Syntax.destruct_type_variable variable) in
        names := name :: !names;
        make_type_variable name, to_type_variable variable) clashing in
    substitute ~general:Fun.id renaming nesting

let instantiate_nesting substitution nesting =
  let keep = [ nesting.hole; nesting.target ] in
  let substitution = List.filter (fun (_, variable) ->
      not (Syntax.type_member (variable : type_variable :> simple_type) keep)) substitution in
  if substitution = [] then nesting
  else
    let nesting = hole_apart substitution nesting in
    substitute ~general:(apart substitution nesting) substitution nesting

let constructor ~name ~constant ~arguments =
  let rec domains ty = function
    | [] -> ()
    | _ :: rest ->
        (match Syntax.as_function_type ty with
         | Some (_, range) -> domains range rest
         | None ->
             internal (Ident.to_string name ^ " takes fewer arguments than are listed"))
  in
  domains (type_of constant) arguments;
  { name; constant; arguments }

let eliminator ~combinator ~equations = { combinator; equations }

let enumeration ~index ~values ~index_injective = { index; values; index_injective }

let enumeration_shape enumeration basis = Enumeration { enumeration; basis }

let general_shape theorems = General { distinct = Deferred.settled theorems }

let indexed_shape basis = Indexed { basis; distinct = Deferred.defer (fun () -> Constructor_distinctness.all basis) }

let as_enumeration datatype = match datatype.shape with
  | Enumeration { enumeration; _ } -> Some enumeration
  | Indexed _ | General _ -> None

let distinct datatype = match datatype.shape with
  | General { distinct } | Indexed { distinct; _ } -> Deferred.force distinct
  | Enumeration { basis; _ } -> Constructor_distinctness.all basis

type distinctness = Derived of Constructor_distinctness.t | Stated of thm list

let distinctness datatype = match datatype.shape with
  | Enumeration { basis; _ } | Indexed { basis; _ } -> Derived basis
  | General { distinct } -> Stated (Deferred.force distinct)

(* An enumeration has no type parameters, so no instance of it differs
   from it. An instance of an indexed datatype keeps the rules mapped,
   proved once for the datatype itself, and not its basis. *)
let map_distinct f datatype = match datatype.shape with
  | General { distinct } | Indexed { distinct; _ } ->
      General { distinct = Deferred.defer (fun () -> List.map f (Deferred.force distinct)) }
  | Enumeration _ -> datatype.shape

let make ~eliminator ?group ~ty ~constructors ~shape ~injective ~induct ~cases ~recursion ~result_ty () =
  let names = List.map (fun c -> Ident.to_string c.name) constructors in
  if List.length (List.sort_uniq String.compare names) <> List.length names then
    internal "two constructors share a name";
  List.iter (fun c ->
      let range = List.fold_left (fun remaining argument ->
          let domain, range = Syntax.destruct_function_type remaining in
          (match argument with
           | Rec when not (type_equal domain ty) ->
               internal ("a recursive argument of " ^ Ident.to_string c.name ^ " is not of the datatype")
           | Field field when not (type_equal domain field) ->
               internal ("a field of " ^ Ident.to_string c.name ^ " is not of its declared type")
           | Nested _ when not (type_equal domain (argument_type ty argument)) ->
               internal ("a nested argument of " ^ Ident.to_string c.name ^ " does not store the datatype")
           | Rec | Field _ | Nested _ -> ());
          range) (type_of c.constant) c.arguments in
      if not (type_equal range ty) then
        internal (Ident.to_string c.name ^ " does not construct the datatype")) constructors;
  let count = List.length constructors in
  (match shape with
   (* An instantiated copy has the length of the rules it was mapped from. *)
   | General { distinct } ->
       (match Deferred.peek distinct with
        | Some rules when List.length rules <> count * (count - 1) ->
            internal "there is not one distinctness rule for each ordered pair of constructors"
        | Some _ | None -> ())
   | Indexed { basis; _ } ->
       if not (List.equal term_equal basis.Constructor_distinctness.constructors
                 (List.map (fun c -> c.constant) constructors)) then
         internal "the distinctness of an indexed datatype is not that of its own constructors"
   | Enumeration { enumeration; basis } ->
       if not (alpha_equal basis.Constructor_distinctness.index enumeration.index && List.length basis.constructors = count) then
         internal "the distinctness of an enumeration is not derived from its own index";
       if List.exists (fun c -> c.arguments <> []) constructors then
         internal "a datatype whose constructors take arguments is not an enumeration";
       if List.length enumeration.values <> count then internal "there is not one index value for each constructor";
       if not (Syntax.is_constant enumeration.index) then internal "the index is not a constant");
  if not (is_type_variable result_ty) then internal "the recursion result type is not a type variable";
  if Syntax.type_member result_ty (type_variables ty) then internal "the recursion result type occurs among datatype parameters";
  if List.length eliminator.equations <> count then
    internal "there is not one eliminator equation for each constructor";
  if not (Syntax.is_constant eliminator.combinator) then internal "the eliminator is not a constant";
  Option.iter (fun group -> if not (type_equal (Internal_error.nth group.sorts group.sort) ty) then
                  internal "a datatype is not the sort of its group it is registered as") group;
  { ty; constructors; shape; injective; induct; cases; recursion; result_ty; eliminator; group }

type fields = {
  names : Ident.t option list list;
  selectors : (Ident.t * term) list;
  updates : (Ident.t * term) list;
}

let fields ~names ~selectors ~updates =
  let named = List.sort_uniq String.compare
      (List.filter_map (Option.map Ident.to_string) (List.concat names)) in
  if List.map (fun (name, _) -> Ident.to_string name) selectors <> named then
    invalid_arg "Datatype_registry.fields: the selectors must be the named fields, in name order";
  if List.length updates <> List.length selectors then
    invalid_arg "Datatype_registry.fields: every selector has one update";
  List.iter (fun (_, term) -> if not (Syntax.is_constant term) then
                invalid_arg "Datatype_registry.fields: a selector or update must be a constant") (selectors @ updates);
  { names; selectors; updates }

module Names = Shared_map.Make (String)

type subterm = {
  relation : term;
  equations : thm list;
  well_founded : thm;
}

type state = {
  by_name : t Names.t;
  by_constructor : t Names.t;
  by_type : t Names.t;
  by_fields : fields Names.t;
  subterms : subterm Names.t;
}

let empty = { by_name = Names.empty; by_constructor = Names.empty; by_type = Names.empty; by_fields = Names.empty; subterms = Names.empty }

let datatypes state = Names.bindings state.by_name |> List.map (fun (name, datatype) -> Ident.of_string name, datatype)

let datatype_opt state name = Names.find_opt (Ident.to_string name) state.by_name

let datatype state name =
  match datatype_opt state name with
  | Some dt -> dt
  | None -> Refusal.refuse ("no datatype " ^ Ident.to_string name)

let datatype_of_constructor_opt state name = Names.find_opt (Ident.to_string name) state.by_constructor

let datatype_of_constructor state name =
  match datatype_of_constructor_opt state name with
  | Some dt -> dt
  | None -> Refusal.refuse (Ident.to_string name ^ " is not a constructor")

let is_constructor state name = Names.mem name state.by_constructor

(* The name of a datatype's type constructor. *)
let type_name datatype = match datatype.ty with
  | Type_application (symbol, _, _) -> Some symbol.name
  | Type_variable _ -> None

let declared_at state ty = match ty with
  | Type_variable _ -> None
  | Type_application (symbol, _, _) ->
      Option.bind (Names.find_opt symbol.name state.by_type) (fun datatype ->
          match datatype.ty with
          | Type_application (declared, _, _) when symbol_equal symbol declared -> Some datatype
          | Type_variable _ | Type_application _ -> None)

let file_under_type datatype index =
  match type_name datatype with
  | Some name -> Names.add name datatype index
  | None -> index

let register state name dt =
  if Names.mem (Ident.to_string name) state.by_name then
    Refusal.refuse ("datatype " ^ Ident.to_string name ^ " is already registered");
  let by_constructor = List.fold_left (fun index constructor ->
      Names.add (Ident.to_string constructor.name) dt index) state.by_constructor dt.constructors in
  { state with by_name = Names.add (Ident.to_string name) dt state.by_name; by_constructor;
               by_type = file_under_type dt state.by_type }

let field_names state name = Names.find_opt (Ident.to_string name) state.by_fields

let register_fields state name fields =
  let key = Ident.to_string name in
  let datatype = datatype state name in
  if Names.mem key state.by_fields then Refusal.refuse ("the fields of datatype " ^ key ^ " are already registered");
  if List.length fields.names <> List.length datatype.constructors
     || not (List.for_all2 (fun names (constructor : constructor) -> List.length names = List.length constructor.arguments)
               fields.names datatype.constructors) then
    invalid_arg "Datatype_registry.register_fields: one name for each argument of each constructor";
  { state with by_fields = Names.add key fields state.by_fields }

let record_subterm state name subterm =
  if not (Names.mem (Ident.to_string name) state.by_name) then
    Refusal.refuse ("no datatype " ^ Ident.to_string name ^ " is registered for its subterm relation");
  if Names.mem (Ident.to_string name) state.subterms then
    Refusal.refuse ("the subterm relation of " ^ Ident.to_string name ^ " is already recorded");
  { state with subterms = Names.add (Ident.to_string name) subterm state.subterms }

let subterm state name = Names.find_opt (Ident.to_string name) state.subterms

(** Kernel values are compared by identity stamp and logical content, never
    structurally: they carry certificates whose shape depends on history. *)
let rec same_type a b = match a, b with
  | Type_variable x, Type_variable y -> String.equal x y
  | Type_application (c, xs, _), Type_application (d, ys, _) -> c.stamp = d.stamp && List.equal same_type xs ys
  | (Type_variable _ | Type_application _), _ -> false

let same_term a b = alpha_equal a b

let same_theorem a b =
  let context, hypotheses, conclusion, grade = destruct_theorem a
  and context', hypotheses', conclusion', grade' = destruct_theorem b in
  List.equal same_term context context' && List.equal same_term hypotheses hypotheses'
  && same_term conclusion conclusion' && World.leq grade grade' && World.leq grade' grade

let same_datatype a b =
  a == b ||
  (same_type a.ty b.ty && same_type a.result_ty b.result_ty
   && List.equal (fun (c : constructor) (d : constructor) ->
       Ident.to_string c.name = Ident.to_string d.name && same_term c.constant d.constant
       && List.equal (fun x y -> match x, y with
           | Field x, Field y -> same_type x y
           | Rec, Rec -> true
           | Nested x, Nested y -> same_type x.body y.body && same_type x.hole y.hole && same_term x.map y.map
           | (Field _ | Rec | Nested _), _ -> false) c.arguments d.arguments) a.constructors b.constructors
   && (match a.shape, b.shape with
       | General { distinct = x }, General { distinct = y } -> List.equal same_theorem (Deferred.force x) (Deferred.force y)
       (* An enumeration's distinctness is determined by its constructors,
          compared above, and its index values, compared here. *)
       | Enumeration { enumeration = x; _ }, Enumeration { enumeration = y; _ } ->
           same_term x.index y.index && List.equal same_theorem x.values y.values
           && same_theorem x.index_injective y.index_injective
       (* An indexed datatype's is determined by its index values. *)
       | Indexed { basis = x; _ }, Indexed { basis = y; _ } ->
           same_term x.index y.index && List.equal same_theorem x.values y.values
       | (Enumeration _ | Indexed _ | General _), _ -> false)
   && List.equal same_theorem a.injective b.injective
   && same_theorem a.induct b.induct && same_theorem a.cases b.cases && same_theorem a.recursion b.recursion
   && same_term a.eliminator.combinator b.eliminator.combinator
   && List.equal same_theorem a.eliminator.equations b.eliminator.equations)

let same_fields a b =
  List.equal (List.equal (Option.equal (fun x y -> Ident.to_string x = Ident.to_string y))) a.names b.names
  && List.equal (fun (x, s) (y, t) -> Ident.to_string x = Ident.to_string y && same_term s t) a.selectors b.selectors
  && List.equal (fun (x, s) (y, t) -> Ident.to_string x = Ident.to_string y && same_term s t) a.updates b.updates

let same_subterm a b =
  a == b || (same_term a.relation b.relation && List.equal same_theorem a.equations b.equations
             && same_theorem a.well_founded b.well_founded)

(* The datatypes are joined by name, then filed under their constructors
   again in name order, as registering each would file them. *)
(* The indexes by constructor and by type are joined as the datatypes are:
   each state's are its datatypes', and a constructor or type belongs to one
   datatype, so the first state's entry is the joined datatype's. *)
let merge states =
  let named ~kind ~equal part =
    Context_merge.named_maps ~kind ~empty:Names.empty ~union:Names.union ~for_all:Names.for_all
      ~find_opt:Names.find_opt ~equal (List.map part states) in
  let by_name = named ~kind:"datatype" ~equal:same_datatype (fun state -> state.by_name) in
  let by_fields = named ~kind:"datatype fields" ~equal:same_fields (fun state -> state.by_fields) in
  let subterms = named ~kind:"subterm relation" ~equal:same_subterm (fun state -> state.subterms) in
  let index part = named ~kind:"datatype" ~equal:(fun _ _ -> true) part in
  { by_name; by_constructor = index (fun state -> state.by_constructor); by_type = index (fun state -> state.by_type);
    by_fields; subterms }

let is_field = function
  | Field _ -> true
  | Rec | Nested _ -> false
