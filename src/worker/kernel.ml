(** The client stores references; every constructor and inference is remote. *)
open Graded
open Kernel_request

type simple_type = Type_reference of reference

type term = Term_reference of reference

type thm = Theorem_reference of reference

let type_reference (Type_reference reference) = reference

let term_reference (Term_reference reference) = reference

let theorem_reference (Theorem_reference reference) = reference

type value = Type of simple_type | Term of term | Theorem of thm

let import connection references =
  let kinds = Connection.call connection (Kernel_rpc.Kinds references) in
  if List.length kinds <> List.length references then
    raise (Connection.Error "kind reply has the wrong number of results");
  List.map2 (fun (kind : Kernel_service.kind) reference -> match kind with
      | Type_kind -> Type (Type_reference reference)
      | Term_kind -> Term (Term_reference reference)
      | Theorem_kind -> Theorem (Theorem_reference reference)) kinds references

let expected kind = raise (Connection.Error ("expected a " ^ kind ^ " reference"))

let as_type = function Type value -> value | _ -> expected "type"

let as_term = function Term value -> value | _ -> expected "term"

let as_theorem = function Theorem value -> value | _ -> expected "theorem"

let import_one connection reference = match import connection [reference] with
  | [value] -> value
  | _ -> raise (Connection.Error "kind reply has the wrong number of results")

let import_type connection reference = as_type (import_one connection reference)

let import_term connection reference = as_term (import_one connection reference)

let import_theorem connection reference = as_theorem (import_one connection reference)

let batch connection operations =
  let references = Connection.call connection (Kernel_rpc.Batch operations) in
  if List.length references <> List.length operations then
    raise (Connection.Error "kernel batch reply has the wrong number of results");
  List.map2 (fun operation references ->
      let convert, expected = match operation with
        | Make_type _ ->
            (fun reference -> Type (Type_reference reference)), Some 1
        | Make_term _ ->
            (fun reference -> Term (Term_reference reference)), Some 1
        | Comprehension_facts _ ->
            (fun reference -> Theorem (Theorem_reference reference)), Some 2
        | Fact _ -> (fun reference -> Theorem (Theorem_reference reference)), None
        | Infer _ | Axiom_fact _ | Definition_fact _ ->
            (fun reference -> Theorem (Theorem_reference reference)), Some 1 in
      (match expected with
       | Some count when List.length references <> count ->
           raise (Connection.Error "kernel operation returned the wrong number of objects")
       | Some _ | None -> ());
      List.map convert references) operations references

let one connection operation =
  match batch connection [operation] with
  | [[value]] -> value
  | _ -> raise (Connection.Error "kernel operation did not return one object")

let typ connection expression =
  match one connection (Make_type expression) with
  | Type ty -> ty
  | _ -> raise (Connection.Error "kernel operation did not return a type")

let term connection expression =
  match one connection (Make_term expression) with
  | Term tm -> tm
  | _ -> raise (Connection.Error "kernel operation did not return a term")

let infer connection rule =
  match one connection (Infer rule) with
  | Theorem th -> th
  | _ -> raise (Connection.Error "kernel operation did not return a theorem")

let type_argument typ = Existing (type_reference typ)

let term_argument term = Existing (term_reference term)

let theorem_argument theorem = Existing (theorem_reference theorem)

let type_substitution substitutions = List.map (fun (ty, variable) ->
    type_argument ty, type_argument variable) substitutions

let term_substitution substitutions = List.map (fun (tm, variable) ->
    term_argument tm, term_argument variable) substitutions

let context variables = List.map term_argument variables

let make_type_variable connection name = typ connection (Type_variable name)

let make_type connection name arguments = typ connection (Type_application (name, List.map type_argument arguments))

let make_variable connection name typ = term connection (Variable (name, type_argument typ))

let make_constant connection name substitutions =
  term connection (Constant_instance (name, type_substitution substitutions))

let make_application connection f x = term connection (Application (term_argument f, term_argument x))

let make_abstraction connection variable body = term connection (Abstraction (term_argument variable, term_argument body))

let reflexivity connection variables tm = infer connection (Reflexivity (context variables, term_argument tm))

let transitivity connection left right = infer connection (Transitivity (theorem_argument left, theorem_argument right))

let application_congruence connection left right = infer connection (Combination (theorem_argument left, theorem_argument right))

let abstraction_congruence connection variable theorem = infer connection (Abstract (term_argument variable, theorem_argument theorem))

let beta connection variables tm = infer connection (Beta (context variables, term_argument tm))

let assume connection variables tm = infer connection (Assume (context variables, term_argument tm))

let equality_modus_ponens connection equation theorem =
  infer connection (Equality_elimination (theorem_argument equation, theorem_argument theorem))

let deduction_antisymmetry connection left right =
  infer connection (Deduction_antisymmetry (theorem_argument left, theorem_argument right))

let instantiate_type_variables connection substitutions theorem =
  infer connection (Instantiate_types (type_substitution substitutions, theorem_argument theorem))

let instantiate_variables connection variables substitutions theorem =
  infer connection (Instantiate_terms (context variables, term_substitution substitutions, theorem_argument theorem))

let lift connection grade theorem = infer connection (Lift (grade, theorem_argument theorem))

let fact connection name =
  match batch connection [Fact name] with
  | [values] -> List.map (function
      | Theorem theorem -> theorem
      | _ -> raise (Connection.Error "fact contains a non-theorem")) values
  | _ -> raise (Connection.Error "fact lookup returned the wrong number of results")

let definition connection name =
  match one connection (Definition_fact name) with
  | Theorem theorem -> theorem
  | _ -> raise (Connection.Error "definition lookup did not return a theorem")

let render connection reference = Connection.call connection (Kernel_rpc.Render reference)

let render_type connection typ = render connection (type_reference typ)

let render_term connection term = render connection (term_reference term)

let render_theorem connection theorem = render connection (theorem_reference theorem)

type symbol = Kernel_service.symbol_view = { name : string; identity : int }

type type_view =
  | Type_variable_view of string
  | Type_application_view of symbol * simple_type list

type term_view =
  | Variable_view of string * simple_type
  | Constant_view of symbol * simple_type
  | Application_view of term * term
  | Abstraction_view of term * term

type theorem_view = { context : term list; hypotheses : term list; conclusion : term; world : World.t }

let describe connection reference what = match Connection.call connection (Kernel_rpc.Inspect reference) with
  | description -> description
  | exception Connection.Error message -> raise (Connection.Error ("inspecting a " ^ what ^ ": " ^ message))

let unexpected what = raise (Connection.Error ("kernel inspection did not describe a " ^ what))

let inspect_type connection typ = match describe connection (type_reference typ) "type" with
  | Kernel_service.Type_view (Kernel_service.Type_variable_view name) -> Type_variable_view name
  | Kernel_service.Type_view (Kernel_service.Type_application_view (symbol, arguments)) ->
      Type_application_view (symbol, List.map (fun reference -> Type_reference reference) arguments)
  | Kernel_service.Term_view _ | Kernel_service.Theorem_view _ -> unexpected "type"

let inspect_term connection term = match describe connection (term_reference term) "term" with
  | Kernel_service.Term_view (Kernel_service.Variable_view (name, typ)) -> Variable_view (name, Type_reference typ)
  | Kernel_service.Term_view (Kernel_service.Constant_view (symbol, typ)) -> Constant_view (symbol, Type_reference typ)
  | Kernel_service.Term_view (Kernel_service.Application_view (f, x)) -> Application_view (Term_reference f, Term_reference x)
  | Kernel_service.Term_view (Kernel_service.Abstraction_view (v, body)) ->
      Abstraction_view (Term_reference v, Term_reference body)
  | Kernel_service.Type_view _ | Kernel_service.Theorem_view _ -> unexpected "term"

let inspect_theorem connection theorem = match describe connection (theorem_reference theorem) "theorem" with
  | Kernel_service.Theorem_view view ->
      let term reference = Term_reference reference in
      {context = List.map term view.context; hypotheses = List.map term view.hypotheses;
       conclusion = term view.conclusion; world = view.world}
  | Kernel_service.Type_view _ | Kernel_service.Term_view _ -> unexpected "theorem"
