[@@@warning "+4"]

(** Theory image records of registrations; see the interface. *)
module C = Image_codec

let tag writer n = C.int writer n

let bad what = C.malformed what

(* {1 Attributes} *)

let attributes = List.map Attribute.of_string Attribute.builtin

(* A rule set follows the built-in attributes, with its canonical name. *)
let attribute writer = function
  | Attribute.Set name -> C.int writer (List.length attributes); C.ident writer name
  | (Simp | Cong | Intro | Elim | Dest | Split | Trans | Sym | Algebra | Code | Recursion | Sep | Wp | Spec) as attribute ->
      let rec find index = function
        | [] -> invalid_arg "Registry_codec: unknown attribute"
        | candidate :: rest -> if candidate = attribute then index else find (index + 1) rest in
      C.int writer (find 0 attributes)

let read_attribute reader =
  let index = C.read_int reader in
  if index = List.length attributes then Attribute.Set (C.read_ident reader)
  else match List.nth_opt attributes index with Some attribute -> attribute | None -> bad "attribute"

(* {1 Notation} *)

let rec mixfix_term writer : Mixfix.term -> unit = function
  | Parameter name -> tag writer 0; C.string writer name
  | Constant name -> tag writer 1; C.string writer name
  | Captured capture -> tag writer (if capture.specialises then 2 else 11); C.term writer capture.value
  | Application (f, x) -> tag writer 3; mixfix_term writer f; mixfix_term writer x
  | Abstraction (name, body) -> tag writer 4; C.string writer name; mixfix_term writer body
  | Local name -> tag writer 5; C.string writer name
  | Fold (cons, nil, slot) -> tag writer 6; mixfix_term writer cons; mixfix_term writer nil; C.string writer slot
  | Binary (one, bit0, bit1, slot) ->
      tag writer 7; mixfix_term writer one; mixfix_term writer bit0; mixfix_term writer bit1; C.string writer slot
  | Scalar (zero, one, positive, slot) ->
      tag writer 8; mixfix_term writer zero; mixfix_term writer one; mixfix_term writer positive; C.string writer slot
  | Characters (cons, nil, element, slot) ->
      tag writer 9; mixfix_term writer cons; mixfix_term writer nil; mixfix_term writer element; C.string writer slot
  | Call (name, arguments) -> tag writer 10; C.string writer name; C.list mixfix_term writer arguments

let rec read_mixfix_term reader : Mixfix.term =
  match C.read_int reader with
  | 0 -> Parameter (C.read_string reader)
  | 1 -> Constant (C.read_string reader)
  | 2 -> Captured (Mixfix.scoped_capture (C.read_term reader))
  | 11 ->
      let value = C.read_term reader in
      if not (Syntax.is_constant value) then bad "notation constant scheme";
      Captured (Mixfix.constant_scheme value)
  | 3 -> let f = read_mixfix_term reader in Application (f, read_mixfix_term reader)
  | 4 -> let name = C.read_string reader in Abstraction (name, read_mixfix_term reader)
  | 5 -> Local (C.read_string reader)
  | 6 ->
      let cons = read_mixfix_term reader in
      let nil = read_mixfix_term reader in
      Fold (cons, nil, C.read_string reader)
  | 7 ->
      let one = read_mixfix_term reader in
      let bit0 = read_mixfix_term reader in
      let bit1 = read_mixfix_term reader in
      Binary (one, bit0, bit1, C.read_string reader)
  | 8 ->
      let zero = read_mixfix_term reader in
      let one = read_mixfix_term reader in
      let positive = read_mixfix_term reader in
      Scalar (zero, one, positive, C.read_string reader)
  | 9 ->
      let cons = read_mixfix_term reader in
      let nil = read_mixfix_term reader in
      let element = read_mixfix_term reader in
      Characters (cons, nil, element, C.read_string reader)
  | 10 -> let name = C.read_string reader in Call (name, C.read_list read_mixfix_term reader)
  | _ -> bad "notation term"

let spellings writer = C.list C.string writer
let read_spellings reader = C.read_list C.read_string reader

let item writer : Mixfix.item -> unit = function
  | Literal spellings' -> tag writer 0; spellings writer spellings'
  | Argument (name, precedence) -> tag writer 1; C.string writer name; C.signed writer precedence
  | Sequence (name, precedence, separator) ->
      tag writer 2; C.string writer name; C.signed writer precedence; spellings writer separator
  | Binder name -> tag writer 3; C.string writer name
  | Binders name -> tag writer 4; C.string writer name
  | Numeral name -> tag writer 5; C.string writer name
  | Character name -> tag writer 6; C.string writer name
  | Text name -> tag writer 7; C.string writer name
  | Category (name, category) -> tag writer 8; C.string writer name; C.string writer category

let read_item reader : Mixfix.item =
  match C.read_int reader with
  | 0 -> Literal (read_spellings reader)
  | 1 -> let name = C.read_string reader in Argument (name, C.read_signed reader)
  | 2 ->
      let name = C.read_string reader in
      let precedence = C.read_signed reader in
      Sequence (name, precedence, read_spellings reader)
  | 3 -> Binder (C.read_string reader)
  | 4 -> Binders (C.read_string reader)
  | 5 -> Numeral (C.read_string reader)
  | 6 -> Character (C.read_string reader)
  | 7 -> Text (C.read_string reader)
  | 8 -> let name = C.read_string reader in Category (name, C.read_string reader)
  | _ -> bad "notation item"

let rec typ writer : Mixfix.typ -> unit = function
  | Type_parameter name -> tag writer 0; C.string writer name
  | Type_constructor (name, args) -> tag writer 1; C.string writer name; C.list typ writer args
  | Type_binary (slot, base, double, successor) ->
      tag writer 2; C.string writer slot; C.string writer base; C.string writer double; C.string writer successor

let rec read_typ reader : Mixfix.typ =
  match C.read_int reader with
  | 0 -> Type_parameter (C.read_string reader)
  | 1 -> let name = C.read_string reader in Type_constructor (name, C.read_list read_typ reader)
  | 2 ->
      let slot = C.read_string reader in
      let base = C.read_string reader in
      let double = C.read_string reader in
      Type_binary (slot, base, double, C.read_string reader)
  | _ -> bad "notation type"

let argument writer : Mixfix.argument -> unit = function
  | Variable name -> tag writer 0; C.string writer name
  | Construct (name, variables) -> tag writer 1; C.string writer name; C.list C.string writer variables

let read_argument reader : Mixfix.argument =
  match C.read_int reader with
  | 0 -> Variable (C.read_string reader)
  | 1 -> let name = C.read_string reader in Construct (name, C.read_list C.read_string reader)
  | _ -> bad "notation argument"

let expansion writer : Mixfix.expansion -> unit = function
  | Term {template; _} -> tag writer 0; mixfix_term writer template
  | Type ty -> tag writer 1; typ writer ty
  | Equations equations ->
      tag writer 2;
      C.list (fun writer (equation : Mixfix.equation) ->
          C.list argument writer equation.arguments; mixfix_term writer equation.body) writer equations
  | Production name -> tag writer 3; C.string writer name
  | Cases (combinator, constructors) -> tag writer 4; C.string writer combinator; C.list C.string writer constructors
  | Pattern {category; body; template} ->
      tag writer 5; C.string writer category; C.string writer body; mixfix_term writer template

let read_expansion reader : Mixfix.expansion =
  match C.read_int reader with
  | 0 -> Mixfix.term_expansion (read_mixfix_term reader)
  | 1 -> Type (read_typ reader)
  | 2 -> Equations (C.read_list (fun reader ->
      let arguments = C.read_list read_argument reader in
      {Mixfix.arguments; body = read_mixfix_term reader}) reader)
  | 3 -> Production (C.read_string reader)
  | 4 -> let combinator = C.read_string reader in Cases (combinator, C.read_list C.read_string reader)
  | 5 ->
      let category = C.read_string reader in
      let body = C.read_string reader in
      Pattern {category; body; template = read_mixfix_term reader}
  | _ -> bad "notation expansion"

let modes = Mixfix.[Both; Input; Output]

let mixfix writer (notation : Mixfix.t) =
  C.ident writer notation.name;
  C.list item writer notation.pattern;
  C.signed writer notation.precedence;
  expansion writer notation.expansion;
  C.option mixfix_term writer (Mixfix.operator notation);
  C.list (C.pair C.string (C.list C.string)) writer (Mixfix.scope notation);
  C.int writer (match notation.mode with Both -> 0 | Input -> 1 | Output -> 2);
  C.list C.int writer notation.breaks;
  C.list C.int writer notation.glued;
  C.bool writer notation.preferred;
  C.option C.range writer notation.origin

let read_mixfix reader =
  let name = C.read_ident reader in
  let pattern = C.read_list read_item reader in
  let precedence = C.read_signed reader in
  let expansion = read_expansion reader in
  let operator = C.read_option read_mixfix_term reader in
  let scope = C.read_list (C.read_pair C.read_string (C.read_list C.read_string)) reader in
  let mode = match List.nth_opt modes (C.read_int reader) with Some mode -> mode | None -> bad "notation mode" in
  let breaks = C.read_list C.read_int reader in
  let glued = C.read_list C.read_int reader in
  let preferred = C.read_bool reader in
  let origin = C.read_option C.read_range reader in
  let expansion : Mixfix.expansion = match expansion with
    | Term term -> Term {term with operator; scope}
    | Type _ | Equations _ | Production _ | Cases _ | Pattern _ -> expansion in
  let notation = match Mixfix.make ~mode ~breaks ~glued ~preferred ~name ~pattern ~precedence ~expansion () with
    | notation -> notation
    | exception Mixfix.Invalid _ -> bad "notation" in
  match origin with None -> notation | Some range -> Mixfix.locate range notation

(* {1 Presentations} *)

let variable writer (name, ty) = C.string writer name; C.type_ writer ty
let read_variable reader = let name = C.read_string reader in name, C.read_type reader

let rec pattern writer : Match_spec.pattern -> unit = function
  | Variable v -> tag writer 0; variable writer v
  | Constructor (constant, arguments) -> tag writer 1; C.term writer constant; C.list pattern writer arguments
  | And (left, right) -> tag writer 2; pattern writer left; pattern writer right
  | Or (left, right) -> tag writer 3; pattern writer left; pattern writer right
  | As (inner, v) -> tag writer 4; pattern writer inner; variable writer v
  | When (inner, guard) -> tag writer 5; pattern writer inner; C.term writer guard
  | Literal literal -> tag writer 6; C.term writer literal

let rec read_pattern reader : Match_spec.pattern =
  match C.read_int reader with
  | 0 -> Variable (read_variable reader)
  | 1 -> let constant = C.read_term reader in Constructor (constant, C.read_list read_pattern reader)
  | 2 -> let left = read_pattern reader in And (left, read_pattern reader)
  | 3 -> let left = read_pattern reader in Or (left, read_pattern reader)
  | 4 -> let inner = read_pattern reader in As (inner, read_variable reader)
  | 5 -> let inner = read_pattern reader in When (inner, C.read_term reader)
  | 6 -> Literal (C.read_term reader)
  | _ -> bad "pattern"

let presentation writer (spec : Match_spec.t) =
  C.ident writer spec.name;
  C.type_ writer spec.signature;
  C.list (fun writer (clause : Match_spec.clause) ->
      C.list pattern writer clause.arguments; C.option C.term writer clause.guard; C.term writer clause.body)
    writer spec.clauses;
  C.list C.ident writer spec.context

let read_presentation reader : Match_spec.t =
  let name = C.read_ident reader in
  let signature = C.read_type reader in
  let clauses = C.read_list (fun reader ->
      let arguments = C.read_list read_pattern reader in
      let guard = C.read_option C.read_term reader in
      {Match_spec.arguments; guard; body = C.read_term reader}) reader in
  {name; signature; clauses; context = C.read_list C.read_ident reader}

let code writer (entry : Code_registry.entry) =
  presentation writer entry.presentation;
  C.thm writer entry.equations;
  (match entry.kind with
   | Plain -> tag writer 0
   | Structural -> tag writer 1
   | Well_founded induction -> tag writer 2; C.thm writer induction
   | Corecursive theorems -> tag writer 3; C.list C.thm writer theorems);
  C.list C.thm writer entry.witnesses;
  tag writer (match entry.origin with Declaration -> 0 | Code_equations -> 1);
  tag writer (if entry.oracle then 1 else 0)

let read_code reader =
  let presentation = read_presentation reader in
  let equations = C.read_thm reader in
  let kind : Code_registry.kind = match C.read_int reader with
    | 0 -> Plain
    | 1 -> Structural
    | 2 -> Well_founded (C.read_thm reader)
    | 3 -> Corecursive (C.read_list C.read_thm reader)
    | _ -> bad "code kind" in
  let witnesses = C.read_list C.read_thm reader in
  let origin : Code_registry.origin = match C.read_int reader with
    | 0 -> Declaration
    | 1 -> Code_equations
    | _ -> bad "code origin" in
  let oracle = match C.read_int reader with
    | 0 -> false
    | 1 -> true
    | _ -> bad "code oracle mark" in
  Code_registry.make ~origin ~oracle (C.signature reader) ~presentation ~equations ~kind ~witnesses

(* {1 Containers and codata} *)

let container_operation writer (operation : Container_interface_registry.operation) =
  C.term writer operation.constant; C.list C.thm writer operation.laws

let read_container_operation reader =
  let constant = C.read_term reader in
  Container_interface_registry.restore_operation ~constant ~laws:(C.read_list C.read_thm reader)

let container_interface writer (entry : Container_interface_registry.entry) =
  C.type_ writer entry.value_type; C.type_ writer entry.parameter; C.type_ writer entry.target_parameter;
  C.term writer entry.mapping; C.list C.thm writer entry.map_equations;
  C.term writer entry.lifting; C.list C.thm writer entry.related_equations;
  C.term writer entry.member; C.list C.thm writer entry.member_equations;
  C.term writer entry.every; C.list C.thm writer entry.every_equations;
  C.list C.thm writer entry.monotone; C.option C.thm writer entry.invariance;
  C.option container_operation writer entry.equal_by; C.option container_operation writer entry.compare_by;
  C.option container_operation writer entry.total

let read_container_interface reader =
  let value_type = C.read_type reader in
  let parameter = C.read_type reader in
  let target_parameter = C.read_type reader in
  let mapping = C.read_term reader in
  let map_equations = C.read_list C.read_thm reader in
  let lifting = C.read_term reader in
  let related_equations = C.read_list C.read_thm reader in
  let member = C.read_term reader in
  let member_equations = C.read_list C.read_thm reader in
  let every = C.read_term reader in
  let every_equations = C.read_list C.read_thm reader in
  let monotone = C.read_list C.read_thm reader in
  let invariance = C.read_option C.read_thm reader in
  let equal_by = C.read_option read_container_operation reader in
  let compare_by = C.read_option read_container_operation reader in
  let total = C.read_option read_container_operation reader in
  Container_interface_registry.make ?invariance ?equal_by ?compare_by ?total (C.signature reader) ~value_type ~parameter
    ~target_parameter ~mapping ~map_equations ~lifting ~related_equations ~member ~member_equations ~every
    ~every_equations ~monotone

let container writer (container : Container.t) =
  let presentation = container.presentation in
  C.type_ writer presentation.parameter; C.type_ writer presentation.value_type; C.type_ writer presentation.shape_type;
  C.type_ writer presentation.position_type; C.term writer presentation.shape; C.term writer presentation.contents;
  C.term writer presentation.enabled; C.thm writer container.admissibility; C.thm writer container.representation

let read_container reader =
  let parameter = C.read_type reader in
  let value_type = C.read_type reader in
  let shape_type = C.read_type reader in
  let position_type = C.read_type reader in
  let shape = C.read_term reader in
  let contents = C.read_term reader in
  let enabled = C.read_term reader in
  let admissibility = C.read_thm reader in
  let representation = C.read_thm reader in
  let signature = C.signature reader in
  Container.certify signature
    (Container.prepare signature {parameter; value_type; shape_type; position_type; shape; contents; enabled})
    admissibility representation

let relation writer (relation : Datatype_registry.relation) =
  C.term writer relation.related; C.list C.thm writer (Datatype_registry.relation_laws relation)

let read_relation reader =
  let related = C.read_term reader in
  match C.read_list C.read_thm reader with
  | [ related_law; related_equality; related_converse; related_compose; related_member; related_mono_member;
      related_map_left; related_map_right ] ->
      Datatype_registry.relation ~related ~related_law ~related_equality ~related_converse ~related_compose
        ~related_member ~related_mono_member ~related_map_left ~related_map_right
  | _ -> bad "relation lift"

(* A nested argument's relation lift, or why it has none. *)
let relation_result writer = function
  | Ok lift -> tag writer 1; relation writer lift
  | Error reason -> tag writer 0; C.string writer reason

let read_relation_result reader =
  match C.read_int reader with
  | 1 -> Ok (read_relation reader)
  | 0 -> Error (C.read_string reader)
  | _ -> bad "relation lift"

let nesting writer (nesting : Datatype_registry.nesting) =
  container writer nesting.container; C.term writer nesting.mapping; C.type_ writer nesting.target;
  C.thm writer nesting.contents_map; C.thm writer nesting.injective; C.thm writer nesting.lift;
  C.thm writer nesting.injective_on; C.thm writer nesting.lift_on;
  C.thm writer nesting.related_map; C.term writer nesting.map; C.thm writer nesting.map_law;
  C.term writer nesting.every; C.thm writer nesting.every_law; C.term writer nesting.member;
  C.thm writer nesting.member_law; C.thm writer nesting.composition; C.thm writer nesting.identity;
  C.thm writer nesting.congruence; C.thm writer nesting.member_map; C.thm writer nesting.every_member;
  C.list C.thm writer nesting.member_equations; C.list C.thm writer nesting.paths;
  C.option container_operation writer nesting.equal_by; C.option container_operation writer nesting.compare_by;
  C.option container_operation writer nesting.total; relation_result writer nesting.relation

let read_nesting reader =
  let container = read_container reader in
  let mapping = C.read_term reader in
  let target = C.read_type reader in
  let contents_map = C.read_thm reader in
  let injective = C.read_thm reader in
  let lift = C.read_thm reader in
  let injective_on = C.read_thm reader in
  let lift_on = C.read_thm reader in
  let related_map = C.read_thm reader in
  let map = C.read_term reader in
  let map_law = C.read_thm reader in
  let every = C.read_term reader in
  let every_law = C.read_thm reader in
  let member = C.read_term reader in
  let member_law = C.read_thm reader in
  let composition = C.read_thm reader in
  let identity = C.read_thm reader in
  let congruence = C.read_thm reader in
  let member_map = C.read_thm reader in
  let every_member = C.read_thm reader in
  let member_equations = C.read_list C.read_thm reader in
  let paths = C.read_list C.read_thm reader in
  let equal_by = C.read_option read_container_operation reader in
  let compare_by = C.read_option read_container_operation reader in
  let total = C.read_option read_container_operation reader in
  let relation = read_relation_result reader in
  Datatype_registry.nesting ~equal_by ~compare_by ~total ~relation ~container ~mapping ~target ~contents_map ~injective
    ~lift ~injective_on ~lift_on ~related_map ~map ~map_law ~every ~every_law ~member ~member_law ~composition ~identity ~congruence
    ~member_map ~every_member ~member_equations ~paths

let codata_result writer : Codata_spec.result -> unit = function
  | Value ty -> tag writer 0; C.type_ writer ty
  | Recursive types -> tag writer 1; C.list C.type_ writer types
  | Nested {parameter; body} -> tag writer 2; C.type_ writer parameter; C.type_ writer body

let read_codata_result reader : Codata_spec.result = match C.read_int reader with
  | 0 -> Value (C.read_type reader)
  | 1 -> Recursive (C.read_list C.read_type reader)
  | 2 -> let parameter = C.read_type reader in Nested {parameter; body = C.read_type reader}
  | _ -> bad "codata result"

let rec codata_mapping writer (mapping : Codata_registry.mapping) =
  C.term writer mapping.constant; C.thm writer mapping.computation; C.list C.thm writer mapping.equations;
  C.list C.thm writer mapping.reductions; C.thm writer mapping.admissibility; C.thm writer mapping.separating;
  C.thm writer mapping.composition; C.list codata_mapping writer mapping.components;
  C.list C.term writer mapping.constructors

let rec read_codata_mapping reader : Codata_registry.mapping =
  let constant = C.read_term reader in
  let computation = C.read_thm reader in
  let equations = C.read_list C.read_thm reader in
  let reductions = C.read_list C.read_thm reader in
  let admissibility = C.read_thm reader in
  let separating = C.read_thm reader in
  let composition = C.read_thm reader in
  let components = C.read_list read_codata_mapping reader in
  {constant; computation; equations; reductions; admissibility; separating; composition; components;
   constructors = C.read_list C.read_term reader}

let codata writer (codata : Codata_registry.t) =
  C.type_ writer codata.ty;
  C.list (fun writer (observation : Codata_registry.observation) ->
      C.ident writer observation.name; C.term writer observation.constant; codata_result writer observation.result;
      C.option codata_mapping writer observation.mapping) writer codata.observations;
  C.thm writer codata.coinduct; C.thm writer codata.representation_coinduct; C.thm writer codata.inhabited;
  C.term writer codata.unfold; C.list C.thm writer codata.unfold_simps; C.type_ writer codata.state_ty;
  C.type_ writer codata.layer_ty

let read_codata reader =
  let ty = C.read_type reader in
  let observations = C.read_list (fun reader ->
      let name = C.read_ident reader in
      let constant = C.read_term reader in
      let result = read_codata_result reader in
      let mapping = C.read_option read_codata_mapping reader in
      Codata_registry.observation ~mapping ~name ~constant ~result) reader in
  let coinduct = C.read_thm reader in
  let representation_coinduct = C.read_thm reader in
  let inhabited = C.read_thm reader in
  let unfold = C.read_term reader in
  let unfold_simps = C.read_list C.read_thm reader in
  let state_ty = C.read_type reader in
  Codata_registry.make ~ty ~observations ~coinduct ~representation_coinduct ~inhabited ~unfold ~unfold_simps ~state_ty
    ~layer_ty:(C.read_type reader)

let view writer (view : Codata_view.t) =
  C.ident writer view.codata; C.type_ writer view.ty; C.term writer view.observation; C.ident writer view.layer;
  C.list C.term writer view.constructors; C.term writer view.case; C.list C.thm writer view.view_constructors;
  C.thm writer view.exhaust; C.list C.thm writer view.distinct; C.list C.thm writer view.injective;
  C.list C.thm writer view.case_simps; C.thm writer view.case_view; C.thm writer view.extensional

let read_view reader =
  let codata = C.read_ident reader in
  let ty = C.read_type reader in
  let observation = C.read_term reader in
  let layer = C.read_ident reader in
  let constructors = C.read_list C.read_term reader in
  let case = C.read_term reader in
  let view_constructors = C.read_list C.read_thm reader in
  let exhaust = C.read_thm reader in
  let distinct = C.read_list C.read_thm reader in
  let injective = C.read_list C.read_thm reader in
  let case_simps = C.read_list C.read_thm reader in
  let case_view = C.read_thm reader in
  Codata_view.make ~codata ~ty ~observation ~layer ~constructors ~case ~view_constructors ~exhaust ~distinct ~injective
    ~case_simps ~case_view ~extensional:(C.read_thm reader)


(* {1 Datatypes} *)

let datatype writer (datatype : Datatype_registry.t) =
  C.type_ writer datatype.ty;
  C.list (fun writer (constructor : Datatype_registry.constructor) ->
      C.ident writer constructor.name; C.term writer constructor.constant;
      C.list (fun writer -> function
          | Datatype_registry.Field ty -> tag writer 0; C.type_ writer ty
          | Rec -> tag writer 1
          | Nested nesting' -> tag writer 2; nesting writer nesting') writer constructor.arguments)
    writer datatype.constructors;
  let basis writer (basis : Constructor_distinctness.t) =
    C.term writer basis.index; C.list C.term writer basis.constructors;
    C.list C.thm writer basis.values; C.list C.thm writer basis.laws;
    C.thm writer basis.zero_not_suc; C.thm writer basis.suc_inj in
  (match datatype.shape with
   | General { distinct } -> tag writer 0; C.list C.thm writer (Deferred.force distinct)
   | Enumeration { enumeration; basis = enumeration_basis } ->
       tag writer 1; basis writer enumeration_basis;
       C.term writer enumeration.index; C.list C.thm writer enumeration.values;
       C.thm writer enumeration.index_injective
   | Indexed { basis = indexed; _ } -> tag writer 2; basis writer indexed);
  C.list C.thm writer datatype.injective;
  C.thm writer datatype.induct; C.thm writer datatype.cases; C.thm writer datatype.recursion;
  C.type_ writer datatype.result_ty;
  C.term writer datatype.eliminator.combinator; C.list C.thm writer datatype.eliminator.equations;
  C.option (fun writer (group : Datatype_registry.group) ->
      C.list C.type_ writer group.sorts; C.int writer group.sort;
      C.thm writer group.mutual_induct; C.thm writer group.mutual_recursion) writer datatype.group

let read_datatype reader =
  let ty = C.read_type reader in
  let constructors = C.read_list (fun reader ->
      let name = C.read_ident reader in
      let constant = C.read_term reader in
      let arguments = C.read_list (fun reader -> match C.read_int reader with
          | 0 -> Datatype_registry.Field (C.read_type reader)
          | 1 -> Rec
          | 2 -> Nested (read_nesting reader)
          | _ -> bad "constructor argument") reader in
      Datatype_registry.constructor ~name ~constant ~arguments) reader in
  let read_basis reader =
    let index = C.read_term reader in
    let constructors = C.read_list C.read_term reader in
    let values = C.read_list C.read_thm reader in
    let laws = C.read_list C.read_thm reader in
    let zero_not_suc = C.read_thm reader in
    let suc_inj = C.read_thm reader in
    Constructor_distinctness.make ~index ~constructors ~values ~laws ~zero_not_suc ~suc_inj in
  let distinct = match C.read_int reader with
    | 0 -> Datatype_registry.general_shape (C.read_list C.read_thm reader)
    | 1 ->
        let basis = read_basis reader in
        let index = C.read_term reader in
        let values = C.read_list C.read_thm reader in
        let enumeration = Datatype_registry.enumeration ~index ~values ~index_injective:(C.read_thm reader) in
        Datatype_registry.enumeration_shape enumeration basis
    | 2 -> Datatype_registry.indexed_shape (read_basis reader)
    | _ -> bad "distinctness" in
  let injective = C.read_list C.read_thm reader in
  let induct = C.read_thm reader in
  let cases = C.read_thm reader in
  let recursion = C.read_thm reader in
  let result_ty = C.read_type reader in
  let eliminator =
    let combinator = C.read_term reader in
    Datatype_registry.eliminator ~combinator ~equations:(C.read_list C.read_thm reader) in
  let group = C.read_option (fun reader ->
      let sorts = C.read_list C.read_type reader in
      let sort = C.read_int reader in
      let mutual_induct = C.read_thm reader in
      Datatype_registry.group ~sorts ~sort ~mutual_induct ~mutual_recursion:(C.read_thm reader)) reader in
  Datatype_registry.make ~eliminator ?group ~ty ~constructors ~shape:distinct ~injective ~induct ~cases
    ~recursion ~result_ty ()

let named_terms writer = C.list (C.pair C.ident C.term) writer
let read_named_terms reader = C.read_list (C.read_pair C.read_ident C.read_term) reader

let roles writer item = C.list (C.pair C.string item) writer
let read_roles item reader = C.read_list (C.read_pair C.read_string item) reader

(* {1 Operations} *)

let selection writer (selection : Environment.selection) =
  C.term writer selection.select; C.term writer selection.update;
  C.list C.thm writer selection.select_laws; C.list C.thm writer selection.update_laws

let read_selection reader : Environment.selection =
  let select = C.read_term reader in
  let update = C.read_term reader in
  let select_laws = C.read_list C.read_thm reader in
  {select; update; select_laws; update_laws = C.read_list C.read_thm reader}

let operation writer : Environment.operation -> unit = function
  | Code entry -> tag writer 0; code writer entry
  | Reflection _ -> C.unsupported "a reflection interface"
  | Target_mapping _ -> C.unsupported "a target mapping"
  | Container_interface entry -> tag writer 20; container_interface writer entry
  | Derivation registration ->
      tag writer 1; C.ident writer registration.name; C.option C.ident writer registration.type_class;
      C.string writer registration.handler; roles writer C.term registration.terms; roles writer C.thm registration.facts
  | Derived result ->
      tag writer 2; C.ident writer result.derivation; C.ident writer result.datatype;
      C.option C.ident writer result.instance; roles writer C.term result.operations; roles writer C.thm result.laws
  | Mixfixes {activate; mixfixes} -> tag writer 3; C.bool writer activate; C.list mixfix writer mixfixes
  | Datatype (name, entry) -> tag writer 4; C.ident writer name; datatype writer entry
  | Fields (name, fields) ->
      tag writer 5; C.ident writer name;
      C.list (C.list (C.option C.ident)) writer fields.names;
      named_terms writer fields.selectors; named_terms writer fields.updates
  | Subterm (name, subterm) ->
      tag writer 6; C.ident writer name; C.term writer subterm.relation;
      C.list C.thm writer subterm.equations; C.thm writer subterm.well_founded
  | Codata (name, entry) -> tag writer 21; C.ident writer name; codata writer entry
  | View entry -> tag writer 22; view writer entry
  | Class class_ ->
      tag writer 7; C.ident writer class_.name; C.type_ writer class_.parameter; C.type_ writer class_.ty;
      C.list (C.pair C.ident C.ident) writer class_.superclasses; C.list C.ident writer class_.methods
  | Instance instance ->
      tag writer 8; C.ident writer instance.name; C.ident writer instance.type_class;
      C.option C.string writer instance.head; C.type_ writer instance.ty; C.list C.thm writer instance.unfoldings
  | Dictionaries (name, classes) -> tag writer 9; C.ident writer name; C.list C.ident writer classes
  | Simps theorems -> tag writer 10; C.list C.thm writer theorems
  | Opened_simps (variables, theorems) -> tag writer 11; C.list C.term writer variables; C.list C.thm writer theorems
  | Procedure {procedure = None; name; _} -> C.unsupported ("the simplification procedure " ^ name)
  | Procedure {citation; name; key; operand; procedure = Some procedure; _} ->
      tag writer 12; C.bool writer (citation = Citable); C.string writer name; C.option C.string writer key;
      C.option C.string writer operand;
      (match procedure with
       | Distinctness datatype -> tag writer 0; C.ident writer datatype
       | Field_selection {datatype; fields; eta; field; overwrite} ->
           tag writer 1; C.ident writer datatype; C.list selection writer fields; C.option C.thm writer eta;
           C.int writer field; C.bool writer overwrite
       | Structure_selection {construct; fields; field; overwrite} ->
           tag writer 2; C.term writer construct; C.list selection writer fields; C.int writer field; C.bool writer overwrite
       | Enumeration_equality {constructors; equations} -> tag writer 3; C.list C.term writer constructors; C.thm writer equations)
  | Congruences theorems -> tag writer 13; C.list C.thm writer theorems
  | Rules {kind; theorems} ->
      tag writer 14; attribute writer kind; C.list C.thm writer theorems
  | Registered {unusable; attributes; theorems} ->
      tag writer 15; C.bool writer (unusable = Refuse_unusable); C.list attribute writer attributes; C.list C.thm writer theorems
  | Pattern entry ->
      tag writer 16; C.ident writer entry.name; C.list variable writer entry.parameters;
      pattern writer entry.pattern; C.range writer entry.range
  | Type_defaults (name, defaults) ->
      tag writer 17; C.ident writer name;
      C.list (fun writer (default : Type_default.default) -> C.string writer default.variable; C.type_ writer default.value)
        writer defaults
  | Type_alias entry ->
      tag writer 18; C.ident writer entry.name; C.list C.string writer entry.parameters;
      C.type_ writer entry.body; C.range writer entry.range
  | Retained {name; dictionaries; code = entry; simp} ->
      tag writer 19; C.ident writer name; C.list C.ident writer dictionaries;
      C.option code writer entry; C.option C.thm writer simp
  | Rule_set name -> tag writer 23; C.ident writer name

(* A described procedure is computed again by the replay that performs it. *)
let unresolved (_ : Simp.simpset) _ = raise Simp.Not_applicable

let read_operation reader : Environment.operation =
  let signature = C.signature reader in
  match C.read_int reader with
  | 0 -> Code (read_code reader)
  | 1 ->
      let name = C.read_ident reader in
      let type_class = C.read_option C.read_ident reader in
      let handler = C.read_string reader in
      let terms = read_roles C.read_term reader in
      let facts = read_roles C.read_thm reader in
      Derivation (Derivation_registry.registration signature ~name ~type_class ~handler ~terms ~facts)
  | 2 ->
      let derivation = C.read_ident reader in
      let datatype = C.read_ident reader in
      let instance = C.read_option C.read_ident reader in
      let operations = read_roles C.read_term reader in
      let laws = read_roles C.read_thm reader in
      Derived (Derivation_registry.result signature ~derivation ~datatype ~instance ~operations ~laws)
  | 3 ->
      let activate = C.read_bool reader in
      Mixfixes {activate; mixfixes = C.read_list read_mixfix reader}
  | 4 -> let name = C.read_ident reader in Datatype (name, read_datatype reader)
  | 5 ->
      let name = C.read_ident reader in
      let names = C.read_list (C.read_list (C.read_option C.read_ident)) reader in
      let selectors = read_named_terms reader in
      let updates = read_named_terms reader in
      Fields (name, Datatype_registry.fields ~names ~selectors ~updates)
  | 6 ->
      let name = C.read_ident reader in
      let relation = C.read_term reader in
      let equations = C.read_list C.read_thm reader in
      Subterm (name, {relation; equations; well_founded = C.read_thm reader})
  | 7 ->
      let name = C.read_ident reader in
      let parameter = C.read_type reader in
      let ty = C.read_type reader in
      let superclasses = C.read_list (C.read_pair C.read_ident C.read_ident) reader in
      let methods = C.read_list C.read_ident reader in
      Class (Class_registry.make ~name ~parameter ~ty ~superclasses ~methods)
  | 8 ->
      let name = C.read_ident reader in
      let type_class = C.read_ident reader in
      let head = C.read_option C.read_string reader in
      let ty = C.read_type reader in
      Instance {name; type_class; head; ty; unfoldings = C.read_list C.read_thm reader}
  | 9 -> let name = C.read_ident reader in Dictionaries (name, C.read_list C.read_ident reader)
  | 10 -> Simps (C.read_list C.read_thm reader)
  | 11 -> let variables = C.read_list C.read_term reader in Opened_simps (variables, C.read_list C.read_thm reader)
  | 12 ->
      let citation : Environment.citation = if C.read_bool reader then Citable else Uncitable in
      let name = C.read_string reader in
      let key = C.read_option C.read_string reader in
      let operand = C.read_option C.read_string reader in
      let procedure : Environment.procedure = match C.read_int reader with
        | 0 -> Distinctness (C.read_ident reader)
        | 1 ->
            let datatype = C.read_ident reader in
            let fields = C.read_list read_selection reader in
            let eta = C.read_option C.read_thm reader in
            let field = C.read_int reader in
            Field_selection {datatype; fields; eta; field; overwrite = C.read_bool reader}
        | 2 ->
            let construct = C.read_term reader in
            let fields = C.read_list read_selection reader in
            let field = C.read_int reader in
            Structure_selection {construct; fields; field; overwrite = C.read_bool reader}
        | 3 ->
            let constructors = C.read_list C.read_term reader in
            Enumeration_equality {constructors; equations = C.read_thm reader}
        | _ -> bad "procedure" in
      Procedure {citation; name; key; operand; procedure = Some procedure; conversion = unresolved}
  | 13 -> Congruences (C.read_list C.read_thm reader)
  | 14 ->
      let kind = read_attribute reader in
      Rules {kind; theorems = C.read_list C.read_thm reader}
  | 15 ->
      let unusable : Environment.unusable_rules = if C.read_bool reader then Refuse_unusable else Ignore_unusable in
      let attributes = C.read_list read_attribute reader in
      Registered {unusable; attributes; theorems = C.read_list C.read_thm reader}
  | 16 ->
      let name = C.read_ident reader in
      let parameters = C.read_list read_variable reader in
      let pattern = read_pattern reader in
      Pattern {name; parameters; pattern; range = C.read_range reader}
  | 17 ->
      let name = C.read_ident reader in
      Type_defaults (name, C.read_list (fun reader ->
          let variable = C.read_string reader in
          {Type_default.variable; value = C.read_type reader}) reader)
  | 18 ->
      let name = C.read_ident reader in
      let parameters = C.read_list C.read_string reader in
      let body = C.read_type reader in
      Type_alias {name; parameters; body; range = C.read_range reader}
  | 20 -> Container_interface (read_container_interface reader)
  | 21 -> let name = C.read_ident reader in Codata (name, read_codata reader)
  | 22 -> View (read_view reader)
  | 23 -> Rule_set (C.read_ident reader)
  | 19 ->
      let name = C.read_ident reader in
      let dictionaries = C.read_list C.read_ident reader in
      let code = C.read_option read_code reader in
      Retained {name; dictionaries; code; simp = C.read_option C.read_thm reader}
  | _ -> bad "registration"

(* {1 Fact values} *)

let fact_value writer (value : Fact_value.t) =
  C.thm writer value.theorem;
  C.option (fun writer -> function
      | Fact_value.Continuation names -> tag writer 0; C.list C.string writer names
      | Induction {predicates; branches} ->
          tag writer 1; C.int writer predicates;
          C.list (fun writer (branch : Proof_case.t) ->
              C.string writer branch.name;
              let rec hypothesis writer : Proof_case.hypothesis -> unit = function
                | Ordinary -> tag writer 0
                | Induction -> tag writer 1
                | Both (left, right) -> tag writer 2; hypothesis writer left; hypothesis writer right in
              C.list hypothesis writer branch.premises) writer branches) writer value.cases;
  C.option C.thm writer value.general;
  C.list (C.pair C.string C.string) writer value.renamed

let read_fact_value_deferred reader =
  let theorem = C.read_thm_deferred reader in
  let cases = C.read_option (fun reader -> match C.read_int reader with
      | 0 -> Fact_value.Continuation (C.read_list C.read_string reader)
      | 1 ->
          let predicates = C.read_int reader in
          let rec hypothesis reader : Proof_case.hypothesis = match C.read_int reader with
            | 0 -> Ordinary
            | 1 -> Induction
            | 2 -> let left = hypothesis reader in Both (left, hypothesis reader)
            | _ -> bad "case hypothesis" in
          Induction {predicates; branches = C.read_list (fun reader ->
              let name = C.read_string reader in
              {Proof_case.name; premises = C.read_list hypothesis reader}) reader}
      | _ -> bad "cases") reader in
  let general = C.read_option C.read_thm_deferred reader in
  let renamed = C.read_list (C.read_pair C.read_string C.read_string) reader in
  fun () ->
    let theorem = theorem () in
    let general = Option.map (fun general -> general ()) general in
    Fact_value.restore ~theorem ~cases ~general ~renamed

let read_fact_value reader = read_fact_value_deferred reader ()

(* {1 Classes and quotients} *)

let class_operation writer (operation : Type_class.operation) =
  C.ident writer operation.name; C.type_ writer operation.ty; C.ident writer operation.field;
  C.term writer operation.constant; C.thm writer operation.unfold

let read_class_operation reader =
  let name = C.read_ident reader in
  let ty = C.read_type reader in
  let field = C.read_ident reader in
  let constant = C.read_term reader in
  Type_class.restore_operation ~name ~ty ~field ~constant ~unfold:(C.read_thm reader)

let type_class writer (class_ : Type_class.t) =
  C.ident writer class_.name; C.type_ writer class_.parameter; C.type_ writer class_.ty;
  let carrier = class_.carrier in
  C.type_ writer carrier.ty; C.term writer carrier.rep; C.thm writer carrier.injective; C.thm writer carrier.range;
  let record = class_.operations_record in
  C.ident writer record.name; C.type_ writer record.ty; C.term writer record.rep; C.term writer record.construct;
  C.list (fun writer (field : Structure.field) ->
      C.ident writer field.name; C.type_ writer field.ty; C.term writer field.select; C.option C.term writer field.update)
    writer record.fields;
  C.list C.thm writer record.simps; C.thm writer record.eta; C.thm writer record.injective; C.thm writer record.cases;
  C.list class_operation writer class_.superclasses;
  C.list class_operation writer class_.methods;
  C.list (C.pair C.ident C.thm) writer class_.laws;
  C.list C.thm writer class_.coherence;
  let spec = class_.presentation in
  C.ident writer spec.name; C.string writer spec.parameter;
  C.list (fun writer (superclass : Type_class_spec.superclass) -> C.ident writer superclass.name; C.type_ writer superclass.ty)
    writer spec.superclasses;
  C.list (fun writer (method_ : Type_class_spec.method_) -> C.ident writer method_.name; C.type_ writer method_.ty)
    writer spec.methods;
  C.list (fun writer (law : Type_class_spec.law) -> C.ident writer law.name; C.term writer law.statement) writer spec.laws

let read_type_class reader =
  let name = C.read_ident reader in
  let parameter = C.read_type reader in
  let ty = C.read_type reader in
  let carrier =
    let ty = C.read_type reader in
    let rep = C.read_term reader in
    let injective = C.read_thm reader in
    Subtype.restore ~ty ~rep ~injective ~range:(C.read_thm reader) in
  let operations_record =
    let name = C.read_ident reader in
    let ty = C.read_type reader in
    let rep = C.read_term reader in
    let construct = C.read_term reader in
    let fields = C.read_list (fun reader ->
        let name = C.read_ident reader in
        let ty = C.read_type reader in
        let select = C.read_term reader in
        Structure.restore_field ~name ~ty ~select ~update:(C.read_option C.read_term reader)) reader in
    let simps = C.read_list C.read_thm reader in
    let eta = C.read_thm reader in
    let injective = C.read_thm reader in
    Structure.restore ~name ~ty ~rep ~construct ~fields ~simps ~eta ~injective ~cases:(C.read_thm reader) in
  let superclasses = C.read_list read_class_operation reader in
  let methods = C.read_list read_class_operation reader in
  let laws = C.read_list (C.read_pair C.read_ident C.read_thm) reader in
  let coherence = C.read_list C.read_thm reader in
  let presentation : Type_class_spec.t =
    let name = C.read_ident reader in
    let parameter = C.read_string reader in
    let superclasses = C.read_list (fun reader : Type_class_spec.superclass ->
        let name = C.read_ident reader in {name; ty = C.read_type reader}) reader in
    let methods = C.read_list (fun reader : Type_class_spec.method_ ->
        let name = C.read_ident reader in {name; ty = C.read_type reader}) reader in
    let laws = C.read_list (fun reader ->
        let name = C.read_ident reader in {Type_class_spec.name; statement = C.read_term reader}) reader in
    {name; parameter; superclasses; methods; laws} in
  Type_class.restore ~name ~parameter ~ty ~carrier ~operations_record ~superclasses ~methods ~laws ~coherence ~presentation

let quotient writer (quotient : Quotient.t) =
  C.ident writer quotient.name; C.type_ writer quotient.ty; C.term writer quotient.rep;
  C.term writer quotient.projection; C.term writer quotient.relation; C.thm writer quotient.eq_iff;
  C.thm writer quotient.represented; C.thm writer quotient.cases; C.thm writer quotient.induct; C.thm writer quotient.lift

let read_quotient reader =
  let name = C.read_ident reader in
  let ty = C.read_type reader in
  let rep = C.read_term reader in
  let projection = C.read_term reader in
  let relation = C.read_term reader in
  let eq_iff = C.read_thm reader in
  let represented = C.read_thm reader in
  let cases = C.read_thm reader in
  let induct = C.read_thm reader in
  Quotient.restore ~name ~ty ~rep ~projection ~relation ~eq_iff ~represented ~cases ~induct ~lift:(C.read_thm reader)
