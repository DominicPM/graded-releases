(** A typed JSON boundary around the kernel service. Incoming data can select
    checked operations and references, never supply a serialised theorem. *)
open Graded_wire
open Kernel_request
open Codec

let name = map (fun parts -> try Ident.make parts with Refusal.Refused {reason = message; _} -> reject message) Ident.components (list string)

let world = {
  encode = (fun value -> Json.String (World_name.name value));
  decode = (fun json ->
      let name = Json.as_string json in
      match World_name.of_name name with
      | Some world -> world
      | None -> reject ("unknown world " ^ name));
}

let reference = map
    (fun (session, slot) -> {session; slot})
    (fun reference -> reference.session, reference.slot)
    (pair integer integer)

let argument = variant [
  case "reference" reference (fun reference -> Existing reference)
    (function Existing reference -> Some reference | _ -> None);
  case "result" (pair integer integer) (fun (step, item) -> Result {step; item})
    (function Result {step; item} -> Some (step, item) | _ -> None);
]

let logical_constants = [
  "equality", Equality; "truth", Truth; "falsity", Falsity;
  "conjunction", Conjunction; "disjunction", Disjunction;
  "implication", Implication; "negation", Negation;
  "universal", Universal; "existential", Existential;
  "unique_existential", Unique_existential;
]

let logical_constant = {
  encode = (fun value ->
      let spelling, _ = List.find (fun (_, constant) -> constant = value) logical_constants in
      Json.String spelling);
  decode = (fun json ->
      let spelling = Json.as_string json in
      match List.assoc_opt spelling logical_constants with
      | Some value -> value
      | None -> reject ("unknown logical constant " ^ spelling));
}

let constant = variant [
  case "logical" logical_constant (fun constant -> Logical constant)
    (function Logical constant -> Some constant | _ -> None);
  case "named" name (fun name -> Named name)
    (function Named name -> Some name | _ -> None);
]

let type_expression = variant [
  case "variable" string (fun name -> Type_variable name)
    (function Type_variable name -> Some name | _ -> None);
  case "application" (pair name (list argument)) (fun (name, arguments) -> Type_application (name, arguments))
    (function Type_application (name, arguments) -> Some (name, arguments) | _ -> None);
]

let term_expression = variant [
  case "variable" (pair string argument) (fun (name, typ) -> Variable (name, typ))
    (function Variable (name, typ) -> Some (name, typ) | _ -> None);
  case "constant" (pair constant (list (pair argument argument))) (fun (name, substitutions) -> Constant_instance (name, substitutions))
    (function Constant_instance (name, substitutions) -> Some (name, substitutions) | _ -> None);
  case "application" (pair argument argument) (fun (function_, argument) -> Application (function_, argument))
    (function Application (function_, argument) -> Some (function_, argument) | _ -> None);
  case "abstraction" (pair argument argument) (fun (variable, body) -> Abstraction (variable, body))
    (function Abstraction (variable, body) -> Some (variable, body) | _ -> None);
  case "substitute_types" (pair (list (pair argument argument)) argument) (fun (substitutions, term) -> Substitute_types (substitutions, term))
    (function Substitute_types (substitutions, term) -> Some (substitutions, term) | _ -> None);
  case "substitute_terms" (pair (list (pair argument argument)) argument) (fun (substitutions, term) -> Substitute_terms (substitutions, term))
    (function Substitute_terms (substitutions, term) -> Some (substitutions, term) | _ -> None);
]

let rule = variant [
  case "refl" (pair (list argument) argument) (fun (context, term) -> Reflexivity (context, term))
    (function Reflexivity (context, term) -> Some (context, term) | _ -> None);
  case "trans" (pair argument argument) (fun (left, right) -> Transitivity (left, right))
    (function Transitivity (left, right) -> Some (left, right) | _ -> None);
  case "combination" (pair argument argument) (fun (left, right) -> Combination (left, right))
    (function Combination (left, right) -> Some (left, right) | _ -> None);
  case "abstract" (pair argument argument) (fun (variable, theorem) -> Abstract (variable, theorem))
    (function Abstract (variable, theorem) -> Some (variable, theorem) | _ -> None);
  case "beta" (pair (list argument) argument) (fun (context, term) -> Beta (context, term))
    (function Beta (context, term) -> Some (context, term) | _ -> None);
  case "assume" (pair (list argument) argument) (fun (context, term) -> Assume (context, term))
    (function Assume (context, term) -> Some (context, term) | _ -> None);
  case "eq_mp" (pair argument argument) (fun (equation, theorem) -> Equality_elimination (equation, theorem))
    (function Equality_elimination (equation, theorem) -> Some (equation, theorem) | _ -> None);
  case "deduct_antisym" (pair argument argument) (fun (left, right) -> Deduction_antisymmetry (left, right))
    (function Deduction_antisymmetry (left, right) -> Some (left, right) | _ -> None);
  case "inst_type" (pair (list (pair argument argument)) argument) (fun (substitutions, theorem) -> Instantiate_types (substitutions, theorem))
    (function Instantiate_types (substitutions, theorem) -> Some (substitutions, theorem) | _ -> None);
  case "inst_term" (triple (list argument) (list (pair argument argument)) argument) (fun (context, substitutions, theorem) -> Instantiate_terms (context, substitutions, theorem))
    (function Instantiate_terms (context, substitutions, theorem) -> Some (context, substitutions, theorem) | _ -> None);
  case "lift" (pair world argument) (fun (grade, theorem) -> Lift (grade, theorem))
    (function Lift (grade, theorem) -> Some (grade, theorem) | _ -> None);
]

let operation = variant [
  case "type" type_expression (fun expression -> Make_type expression)
    (function Make_type expression -> Some expression | _ -> None);
  case "term" term_expression (fun expression -> Make_term expression)
    (function Make_term expression -> Some expression | _ -> None);
  case "infer" rule (fun rule -> Infer rule)
    (function Infer rule -> Some rule | _ -> None);
  case "fact" name (fun name -> Fact name)
    (function Fact name -> Some name | _ -> None);
  case "axiom_fact" name (fun name -> Axiom_fact name)
    (function Axiom_fact name -> Some name | _ -> None);
  case "definition_fact" constant (fun name -> Definition_fact name)
    (function Definition_fact name -> Some name | _ -> None);
  case "comprehension_facts" name (fun name -> Comprehension_facts name)
    (function Comprehension_facts name -> Some name | _ -> None);
]

let symbol_view = map
    (fun (name, identity) -> {Kernel_service.name; identity})
    (fun (symbol : Kernel_service.symbol_view) -> symbol.name, symbol.identity)
    (pair string integer)

let theorem_view = {
  encode = (fun (theorem : Kernel_service.theorem_view) -> Json.Object [
      "context", (list reference).encode theorem.context;
      "hypotheses", (list reference).encode theorem.hypotheses;
      "conclusion", reference.encode theorem.conclusion;
      "world", world.encode theorem.world;
    ]);
  decode = (fun json -> {
      Kernel_service.context = member "context" (list reference) json;
      hypotheses = member "hypotheses" (list reference) json;
      conclusion = member "conclusion" reference json;
      world = member "world" world json;
    });
}

let description = let open Kernel_service in variant [
  case "type_variable" string (fun name -> Type_view (Type_variable_view name))
    (function Type_view (Type_variable_view name) -> Some name | _ -> None);
  case "type_application" (pair symbol_view (list reference))
    (fun (symbol, arguments) -> Type_view (Type_application_view (symbol, arguments)))
    (function Type_view (Type_application_view (symbol, arguments)) -> Some (symbol, arguments) | _ -> None);
  case "variable" (pair string reference) (fun (name, typ) -> Term_view (Variable_view (name, typ)))
    (function Term_view (Variable_view (name, typ)) -> Some (name, typ) | _ -> None);
  case "constant" (pair symbol_view reference) (fun (symbol, typ) -> Term_view (Constant_view (symbol, typ)))
    (function Term_view (Constant_view (symbol, typ)) -> Some (symbol, typ) | _ -> None);
  case "application" (pair reference reference) (fun (f, x) -> Term_view (Application_view (f, x)))
    (function Term_view (Application_view (f, x)) -> Some (f, x) | _ -> None);
  case "abstraction" (pair reference reference) (fun (v, body) -> Term_view (Abstraction_view (v, body)))
    (function Term_view (Abstraction_view (v, body)) -> Some (v, body) | _ -> None);
  case "theorem" theorem_view (fun theorem -> Theorem_view theorem)
    (function Theorem_view theorem -> Some theorem | _ -> None);
]

let kind = enumeration ["type", Kernel_service.Type_kind; "term", Kernel_service.Term_kind; "theorem", Kernel_service.Theorem_kind]

type _ request =
  | Batch : operation list -> reference list list request
  | Inspect : reference -> Kernel_service.description request
  | Kinds : reference list -> Kernel_service.kind list request
  | Render : reference -> string request

let reply : type a. a request -> a Codec.t = function
  | Batch _ -> list (list reference)
  | Inspect _ -> description
  | Kinds _ -> list kind
  | Render _ -> string

type any_request = Request : 'a request -> any_request

let request = variant [
  case "batch" (list operation) (fun operations -> Request (Batch operations))
    (function Request (Batch operations) -> Some operations | Request _ -> None);
  case "inspect" reference (fun reference -> Request (Inspect reference))
    (function Request (Inspect reference) -> Some reference | Request _ -> None);
  case "kinds" (list reference) (fun references -> Request (Kinds references))
    (function Request (Kinds references) -> Some references | Request _ -> None);
  case "render" reference (fun reference -> Request (Render reference))
    (function Request (Render reference) -> Some reference | Request _ -> None);
]

let encode_request ~id value = Json.Object [
    "version", Json.integer 1;
    "id", Json.integer id;
    "request", request.encode (Request value);
  ]

let answer : type a. Kernel_service.t -> a request -> (a, Kernel_service.error) result = fun service -> function
  | Batch operations -> Kernel_service.batch service operations
  | Inspect reference -> Kernel_service.inspect service reference
  | Kinds references ->
      (* The first reference that is not available fails the request at its
         position, as a failing batch operation does. *)
      let rec kinds step acc = function
        | [] -> Ok (List.rev acc)
        | reference :: rest ->
            match Kernel_service.kind service reference with
            | Error problem -> Error {problem with step = Some step}
            | Ok kind -> kinds (step + 1) (kind :: acc) rest in
      kinds 0 [] references
  | Render reference -> Kernel_service.render service reference

let handle ?(max_steps = 1_000_000) ?(poll = fun () -> ()) service json =
  try Work_budget.with_limit ~steps:max_steps ~observe:(Kernel_service.interruptible poll)
        ~poll:(Kernel_service.interruptible poll) (fun () ->
  let id = ref Json.Null in
  let error code message step = Json.Object [
      "version", Json.integer 1; "id", !id;
      "error", Json.Object ["code", Json.String code; "message", Json.String message;
        "step", (match step with None -> Json.Null | Some step -> Json.integer step)];
    ] in
  try
    let members = Json.as_object json in
    if List.sort String.compare (List.map fst members) <> ["id"; "request"; "version"] then
      reject "expected exactly version, id and request fields";
    id := Json.integer (Json.as_integer (Json.member "id" json));
    if Json.as_integer (Json.member "version" json) <> 1 then reject "unsupported protocol version";
    let (Request request) = Json.field "request" request.decode json in
    let result = Result.map (reply request).encode (answer service request) in
    match result with
    | Ok result -> Json.Object ["version", Json.integer 1; "id", !id; "result", result]
    | Error problem -> error problem.code problem.message problem.step
  with
  | Json.Error problem -> error "protocol.invalid" problem.message None
  | Json.Schema {path; message} -> error "protocol.invalid" (Json.schema_message path message) None
  | Invalid_argument message -> error "protocol.invalid" message None
  | Work_budget.Exhausted -> error "request.resource_limit" "kernel request work budget exhausted" None
  | Kernel_service.Interrupted _ as interrupted -> raise interrupted
  | unexpected when not (Control_exception.is_control unexpected) ->
      error Internal_error.code (Internal_error.describe unexpected) None)
  with Kernel_service.Interrupted (error, backtrace) -> Printexc.raise_with_backtrace error backtrace
