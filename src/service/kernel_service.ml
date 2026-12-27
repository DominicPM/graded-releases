(** Kernel objects live in this process. Batches construct objects in the
    current theory and publish their reference table only when every step
    succeeds; no batch changes the theory. *)
open Kernel_request

module Slots = Map.Make (Int)

type object_value =
  | Type of Kernel.simple_type
  | Term of Kernel.term
  | Theorem of Kernel.thm

type kind = Type_kind | Term_kind | Theorem_kind

type error = { code : string; message : string; step : int option }

exception Reject of string * string

(* Whether an object is known to be within a request's size limits: it was
   checked when published under a work budget, when first used by a request,
   or is part of an object that was. An object published outside any request
   is [Unchecked] until a request uses it. *)
type size = Within_limits | Unchecked

type stored_object = { value : object_value; mutable size : size }

type t = {
  session : int;
  mutable next_slot : int;
  mutable theory : Theory.t;
  mutable objects : stored_object Slots.t;
  mutable object_count : int;
  max_objects : int;
  owner : Domain.id;
  mutable transaction_depth : int;
}

let next_session = Atomic.make 0

let fresh_session () =
  let rec allocate () =
    let old = Atomic.get next_session in
    if old = max_int then Internal_error.violated "service: session identity space exhausted";
    if Atomic.compare_and_set next_session old (old + 1) then old + 1 else allocate () in
  allocate ()

let create ?(max_objects = 100_000) theory =
  if max_objects < 1 then invalid_arg "service: object limit must be positive";
  { session = fresh_session (); next_slot = 0; theory;
    objects = Slots.empty; object_count = 0; max_objects; owner = Domain.self ();
    transaction_depth = 0 }

(* A request from another domain is refused with an error; the host's own
   operations are misused when called from one. *)
let check_owner service =
  if Domain.self () <> service.owner then
    raise (Reject ("service.domain", "service used outside its owning domain"))

let require_owner operation service =
  if Domain.self () <> service.owner then
    invalid_arg ("Kernel_service." ^ operation ^ ": the service belongs to another domain")

let theory service = service.theory

let rebase service theory =
  require_owner "rebase" service;
  if service.transaction_depth <> 0 then
    invalid_arg "Kernel_service.rebase: the context cannot change during an extension transaction";
  service.theory <- theory

let scoped ?(after_enter = fun () -> ()) ?(before_diagnostics = fun () -> ()) ~retain service action =
  require_owner (if retain then "transaction" else "invocation") service;
  let objects = service.objects in
  let count = service.object_count in
  let depth = service.transaction_depth in
  let restore () =
    service.objects <- objects;
    service.object_count <- count in
  let run () =
    service.transaction_depth <- depth + 1;
    after_enter ();
    action () in
  match run () with
  | result ->
      if not retain then restore ();
      service.transaction_depth <- depth;
      result
  | exception error ->
      restore ();
      service.transaction_depth <- depth;
      before_diagnostics ();
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

let transaction service action = scoped ~retain:true service action

let invocation service action = scoped ~retain:false service action

exception Interrupted of exn * Printexc.raw_backtrace

let interruptible poll () =
  try poll () with error -> raise (Interrupted (error, Printexc.get_raw_backtrace ()))

let protect ?step f =
  match f () with
  | result -> Ok result
  | exception (Interrupted _ as interrupted) -> raise interrupted
  | exception Reject (code, message) -> Error {code; message; step}
  | exception Refusal.Refused {origin = Kernel_condition; reason = message} -> Error {code = "kernel.rejected"; message; step}
  | exception Refusal.Refused {origin = Grade_exceeded | Not_applicable; reason = message} -> Error {code = "request.refused"; message; step}
  | exception (Refusal.Refused {origin = Fault; _} as fault) ->
      Error {code = Internal_error.code; message = Internal_error.describe fault; step}
  | exception Invalid_argument message -> Error {code = "request.invalid"; message; step}
  | exception Work_budget.Exhausted -> Error {code = "request.resource_limit";
      message = "kernel request work budget exhausted"; step}
  | exception error when not (Control_exception.is_control error) ->
      Error {code = Internal_error.code; message = Internal_error.describe error; step}

(* Both the answer and its result wrapper must exist before publication.
   After the match succeeds, only nonallocating field stores remain. *)
let atomic ?(before_commit = fun () -> ()) service action =
  match protect (fun () ->
      check_owner service;
      let objects = ref service.objects and count = ref service.object_count in
      let value = action objects count in
      let accepted = Ok value in
      before_commit ();
      accepted, !objects, !count) with
  | Error error -> Error error
  | Ok (accepted, objects, count) ->
      service.objects <- objects;
      service.object_count <- count;
      accepted

(** Bound unfolded input size as well as handle count. This also bounds the
    structural comparisons inside OCaml's collection operations. The explicit
    stack rejects deep inputs before recursive kernel or printer traversals.
    Sharing is deliberately counted at each occurrence: a small DAG can have
    an enormous textual expansion or substitution result. *)
let check_size value =
  if Work_budget.active () then (
    let remaining = ref 65_536 in
    let rec visit = function
      | [] -> ()
      | (value, depth) :: rest ->
          Work_budget.step ();
          if !remaining = 0 || depth > 256 then
            raise (Reject ("request.resource_limit", "kernel object exceeds the request's syntax size or depth limit"));
          decr remaining;
          let name text =
            if String.length text > !remaining then
              raise (Reject ("request.resource_limit", "kernel object exceeds the request's syntax size limit"));
            remaining := !remaining - String.length text in
          let children values = List.fold_left (fun rest value -> (value, depth + 1) :: rest) rest values in
          match value with
          | Type (Kernel.Type_variable text) -> name text; visit rest
          | Type (Kernel.Type_application (symbol, args, _)) -> name symbol.name; visit (children (List.map (fun ty -> Type ty) args))
          | Term (Kernel.Variable { var_name = text; var_ty = ty; _ }) -> name text; visit ((Type ty, depth + 1) :: rest)
          | Term (Kernel.Constant (symbol, ty)) -> name symbol.name; visit ((Type ty, depth + 1) :: rest)
          | Term (Kernel.Application (f, x, _)) -> visit ((Term f, depth + 1) :: (Term x, depth + 1) :: rest)
          | Term (Kernel.Abstraction (v, x, _)) -> visit ((Term (Kernel.var_term v), depth + 1) :: (Term x, depth + 1) :: rest)
          | Theorem theorem ->
              let context, hypotheses, conclusion, _ = Kernel.destruct_theorem theorem in
              visit (children (List.map (fun tm -> Term tm) (conclusion :: context @ hypotheses)))
    in
    visit [value, 0])

let admitted signature = function
  | Type ty -> Kernel.Signature.admits_type signature ty
  | Term tm -> Kernel.Signature.admits_term signature tm
  | Theorem th -> Kernel.Signature.admits signature th

let resolve service objects signature (reference : reference) =
  if reference.session <> service.session then
    raise (Reject ("reference.session", "reference belongs to a different extension session"));
  match Slots.find_opt reference.slot objects with
  | None -> raise (Reject ("reference.unknown", "reference has not been published by this service"))
  | Some stored ->
      (* A successful check holds for every later use, and for every version
         of the object table that shares the object. *)
      if stored.size = Unchecked && Work_budget.active () then (
        check_size stored.value;
        stored.size <- Within_limits);
      if not (admitted signature stored.value) then
        raise (Reject ("reference.signature", "reference requires declarations outside this theory"));
      stored

(* [within] is set for a part of an object already within the limits, which
   is no larger and no deeper than the whole. *)
let allocate ?(within = false) service objects count signature value =
  if not within then check_size value;
  if not (admitted signature value) then
    raise (Reject ("reference.signature", "result requires declarations outside this theory"));
  if !count >= service.max_objects then
    raise (Reject ("service.capacity", Printf.sprintf "kernel object limit of %d reached" service.max_objects));
  if service.next_slot = max_int then
    raise (Reject ("service.capacity", "reference identity space exhausted"));
  let slot = service.next_slot in
  service.next_slot <- slot + 1;
  let size = if within || Work_budget.active () then Within_limits else Unchecked in
  objects := Slots.add slot {value; size} !objects;
  incr count;
  { session = service.session; slot }

let expected kind = raise (Reject ("reference.kind", "expected a " ^ kind ^ " reference"))

let as_type = function Type ty -> ty | _ -> expected "type"

let as_term = function Term tm -> tm | _ -> expected "term"

let as_theorem = function Theorem th -> th | _ -> expected "theorem"

let evaluate service signature results step operation =
  let argument = function
    | Existing reference -> reference
    | Result {step = previous; item} ->
        if previous < 0 || previous >= step then
          raise (Reject ("batch.reference", "a batch reference must name an earlier result"));
        let references = results.(previous) in
        if item < 0 || item >= List.length references then
          raise (Reject ("batch.reference", "batch result index is out of range"));
        List.nth references item in
  fun objects ->
    let resolve arg = (resolve service !objects signature (argument arg)).value in
    let ty arg = as_type (resolve arg) in
    let tm arg = as_term (resolve arg) in
    let th arg = as_theorem (resolve arg) in
    let type_substitution pairs = List.map (fun (a, b) -> ty a, Kernel.to_type_variable (ty b)) pairs in
    let term_substitution pairs = List.map (fun (a, b) -> tm a, Kernel.to_variable (tm b)) pairs in
    let variables args = List.map tm args in
    let open Kernel in
    match operation with
    | Make_type (Type_variable name) -> [Type (make_type_variable name)]
    | Make_type (Type_application (name, args)) ->
        [Type (make_type signature (Ident.to_string name, List.map ty args))]
    | Make_term expression ->
        let value = match expression with
          | Variable (name, arg) -> make_variable (name, ty arg)
          | Constant_instance (name, substitutions) ->
              make_constant signature (constant_name name, type_substitution substitutions)
          | Application (f, x) -> make_application (tm f, tm x)
          | Abstraction (v, body) -> make_abstraction (tm v, tm body)
          | Substitute_types (substitutions, body) -> instantiate (type_substitution substitutions) (tm body)
          | Substitute_terms (substitutions, body) -> substitute (term_substitution substitutions) (tm body) in
        [Term value]
    | Infer rule ->
        let value = match rule with
          | Reflexivity (ctx, term) -> reflexivity ~context:(Kernel.Context.of_terms (variables ctx)) (tm term)
          | Transitivity (left, right) -> transitivity (th left) (th right)
          | Combination (left, right) -> application_congruence (th left) (th right)
          | Abstract (variable, theorem) -> abstraction_congruence (tm variable) (th theorem)
          | Beta (ctx, term) -> beta ~context:(Kernel.Context.of_terms (variables ctx)) (tm term)
          | Assume (ctx, term) -> assume ~context:(Kernel.Context.of_terms (variables ctx)) (tm term)
          | Equality_elimination (equality, theorem) -> equality_modus_ponens (th equality) (th theorem)
          | Deduction_antisymmetry (left, right) -> deduction_antisymmetry (th left) (th right)
          | Instantiate_types (substitutions, theorem) -> instantiate_type_variables (type_substitution substitutions) (th theorem)
          | Instantiate_terms (ctx, substitutions, theorem) ->
              instantiate_variables ~context:(Kernel.Context.of_terms (variables ctx)) (term_substitution substitutions) (th theorem)
          | Lift (bound, theorem) -> lift (bound) (th theorem) in
        [Theorem value]
    | Fact name -> List.map (fun th -> Theorem th) (Theory.fact service.theory name).theorems
    | Axiom_fact name ->
        (match axiom signature (Ident.to_string name) with
         | Some theorem -> [Theorem theorem]
         | None -> Refusal.refuse ("unknown axiom " ^ Ident.to_string name))
    | Definition_fact name ->
        (match definition signature (constant_name name) with
         | Some theorem -> [Theorem theorem]
         | None -> Refusal.refuse ("unknown definition " ^ constant_name name))
    | Comprehension_facts name ->
        (match type_definition signature (Ident.to_string name) with
         | Some (_, injective, range) -> [Theorem injective; Theorem range]
         | None -> Refusal.refuse ("unknown comprehension " ^ Ident.to_string name))

let batch_with ?before_commit before_operation service operations =
  let failed_step = ref None in
  let result = atomic ?before_commit service (fun objects count ->
      if List.length operations > 1024 then
        raise (Reject ("batch.capacity", "a batch may contain at most 1024 operations"));
      let results = Array.make (List.length operations) [] in
      let signature = Theory.signature service.theory in
      List.iteri (fun step operation ->
          failed_step := Some step;
          Work_budget.step ();
          before_operation step;
          let values = evaluate service signature results step operation objects in
          results.(step) <- List.map (allocate service objects count signature) values) operations;
      Array.to_list results) in
  match result with
  | Ok _ -> result
  | Error error -> Error {error with step = !failed_step}

let batch service operations = batch_with ignore service operations

module For_test = struct
  let batch ?before_commit ~before_operation service operations =
    batch_with ?before_commit before_operation service operations

  let scoped ?after_enter ?before_diagnostics ~retain service action =
    scoped ?after_enter ?before_diagnostics ~retain service action
end

let theorem service reference = protect (fun () ->
    check_owner service;
    (resolve service service.objects (Theory.signature service.theory) reference).value |> as_theorem)

let kind service reference = protect (fun () ->
    check_owner service;
    match (resolve service service.objects (Theory.signature service.theory) reference).value with
    | Type _ -> Type_kind
    | Term _ -> Term_kind
    | Theorem _ -> Theorem_kind)

let render service reference = protect (fun () ->
    check_owner service;
    let options = Printer.options (Theory.syntax service.theory) in
    let value = (resolve service service.objects (Theory.signature service.theory) reference).value in
    let buffer = Buffer.create 256 in
    let output text offset length =
      Work_budget.step ();
      if length > 131_072 - Buffer.length buffer then
        raise (Reject ("request.resource_limit", "rendered kernel object exceeds 128 KiB"));
      Buffer.add_substring buffer text offset length in
    let formatter = Format.make_formatter output (fun () -> ()) in
    (match value with
     | Type ty -> Printer.pp_type options formatter ty
     | Term tm -> Printer.pp_term options formatter tm
     | Theorem th -> Printer.pp_thm options formatter th);
    Format.pp_print_flush formatter ();
    Buffer.contents buffer)

(** Inspection produces descriptions and references to certified children;
    descriptions are never accepted as certificates on the return path. *)
type symbol_view = { name : string; identity : int }

type type_view =
  | Type_variable_view of string
  | Type_application_view of symbol_view * reference list

type term_view =
  | Variable_view of string * reference
  | Constant_view of symbol_view * reference
  | Application_view of reference * reference
  | Abstraction_view of reference * reference

type theorem_view = {
  context : reference list;
  hypotheses : reference list;
  conclusion : reference;
  world : World.t;
}

type description = Type_view of type_view | Term_view of term_view | Theorem_view of theorem_view

let symbol_view (symbol : _ Kernel.symbol) = {name = symbol.name; identity = symbol.stamp}

let inspect service reference = atomic service (fun objects count ->
    let signature = Theory.signature service.theory in
    let stored = resolve service service.objects signature reference in
    let value = stored.value in
    let add value = allocate ~within:(stored.size = Within_limits) service objects count signature value in
    let typ ty = add (Type ty) and term tm = add (Term tm) in
    let description = match value with
      | Type (Kernel.Type_variable name) -> Type_view (Type_variable_view name)
      | Type (Kernel.Type_application (symbol, args, _)) ->
          Type_view (Type_application_view (symbol_view symbol, List.map typ args))
      | Term (Kernel.Variable { var_name = name; var_ty = ty; _ }) -> Term_view (Variable_view (name, typ ty))
      | Term (Kernel.Constant (symbol, ty)) -> Term_view (Constant_view (symbol_view symbol, typ ty))
      | Term (Kernel.Application (f, x, _)) -> Term_view (Application_view (term f, term x))
      | Term (Kernel.Abstraction (v, body, _)) -> Term_view (Abstraction_view (term (Kernel.var_term v), term body))
      | Theorem theorem ->
          let context, hypotheses, conclusion, grade = Kernel.destruct_theorem theorem in
          Theorem_view { context = List.map term context; hypotheses = List.map term hypotheses;
            conclusion = term conclusion; world = grade } in
    description)

let publish service value = atomic service (fun objects count ->
    allocate service objects count (Theory.signature service.theory) value)

let publish_type service ty = publish service (Type ty)

let publish_term service term = publish service (Term term)

let publish_theorem service theorem = publish service (Theorem theorem)
