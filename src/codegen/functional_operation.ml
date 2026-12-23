[@@@warning "+4"]

open Graded
open Kernel
open Syntax
module U = Unsigned_addition_reference
module N = Natural_operation
module Q = Source_quotient_operation
module R = Native_mapping_registry
module A = Array_operation

(* A view's own encode or decode, at the view entry it belongs to. *)
type direction = Encode | Decode
(* A Boolean connective a selected presentation binds by its law. *)
type connective = {connective : Native_datatype_package.connective; operation : term; law : thm}
(* A list scan a selected presentation binds by its law, its operation at the
   law's own instance or, in a matched call, at the call's. *)
type scan = {scan : Native_datatype_package.scan; operation : term; law : thm}
(* An option's alternative a selected presentation binds by its law, its
   operation at the law's own instance or, in a matched call, at the call's. *)
type alternative = {operation : term; law : thm}
type t = Addition of U.t | Arithmetic of N.t | Quotient of Q.t | Conversion of direction * R.entry
  | Equality of Enumeration_equality.t | Indexed of A.t | Connective of connective | Scan of scan
  | Alternative of alternative
type kind = Unsigned_addition | Unsigned_encode | Unsigned_decode | Natural of N.kind | Quotient_operation
  | Enumeration_equality | Array of A.kind | Boolean_connective of Native_datatype_package.connective
  | List_scan of Native_datatype_package.scan | Option_alternative

(* A validation records the immutable inputs it was performed against, so a
   repeated check of the same selection against the same inputs is not
   rebuilt. Inputs are compared by identity. *)
type validation = {theory : Theory.t; world : World.t; implementations : Equation_bundle.selection option;
                   contexts : Theory.t list; mappings : Mapping.t}
(* Discovery proves, at most once per candidate operation and instantiated
   view entry, whether a call of a view-typed binary head is a checked
   operation. A definitive refusal of the candidate is cached too, so an
   ordinary helper costs one attempt; any other failure is an error and is
   not cached. [found] lists the successes, most recent first. A view's
   conversions need no proof; [views] remembers each scalar type's view, so
   probing a unary call does not revalidate its package. *)
type discovery = {
  theory : Theory.t; world : World.t; implementations : Equation_bundle.selection option;
  contexts : Theory.t list; additions : bool;
  resolve : simple_type -> (R.entry option, Problem.t list) result;
  mutable attempts : (term * R.entry * t option) list;
  mutable views : (simple_type * R.entry option) list;
  mutable found : t list;
}
type selection = {unsigned : t list; quotients : t list; equalities : t list; connectives : t list; scans : t list;
                  alternatives : t list;
                  naturals : N.catalogue;
                  arrays : A.catalogue; mutable validated : validation list; discovery : discovery option}
let empty () = {unsigned = []; quotients = []; equalities = []; connectives = []; scans = []; alternatives = [];
                naturals = N.constructors;
                arrays = A.none;
                validated = []; discovery = None}
let same_selection first second = first == second
type call = {operation : t; operands : term list}

let kind = function
  | Addition _ -> Unsigned_addition | Arithmetic operation -> Natural (N.kind operation) | Quotient _ -> Quotient_operation
  | Conversion (Encode, _) -> Unsigned_encode | Conversion (Decode, _) -> Unsigned_decode
  | Equality _ -> Enumeration_equality
  | Indexed operation -> Array (A.kind operation)
  | Connective bound -> Boolean_connective bound.connective
  | Scan bound -> List_scan bound.scan
  | Alternative _ -> Option_alternative
let addition = function Addition addition -> Some addition | Arithmetic _ | Quotient _ | Conversion _ | Equality _ | Indexed _ | Connective _ | Scan _ | Alternative _ -> None
let natural = function Arithmetic operation -> Some operation | Addition _ | Quotient _ | Conversion _ | Equality _ | Indexed _ | Connective _ | Scan _ | Alternative _ -> None
let quotient = function Quotient operation -> Some operation | Addition _ | Arithmetic _ | Conversion _ | Equality _ | Indexed _ | Connective _ | Scan _ | Alternative _ -> None
let conversion = function Conversion (_, entry) -> Some entry | Addition _ | Arithmetic _ | Quotient _ | Equality _ | Indexed _ | Connective _ | Scan _ | Alternative _ -> None
let equality = function Equality test -> Some test | Addition _ | Arithmetic _ | Quotient _ | Conversion _ | Indexed _ | Connective _ | Scan _ | Alternative _ -> None
let array = function Indexed operation -> Some operation | Addition _ | Arithmetic _ | Quotient _ | Conversion _ | Equality _ | Connective _ | Scan _ | Alternative _ -> None
let operation call = call.operation
let operands call = call.operands
(* A connective's or an alternative's first operand decides whether the
   second is evaluated. *)
let strict_operands operation operands = match operation with
  | Connective _ | Alternative _ -> List.filteri (fun index _ -> index = 0) operands
  | Addition _ | Arithmetic _ | Quotient _ | Conversion _ | Equality _ | Indexed _ | Scan _ -> operands
let source = function
  | Addition addition -> U.operation addition | Arithmetic operation -> N.source operation
  | Quotient operation -> Q.operation operation
  | Conversion (Encode, entry) -> entry.encode | Conversion (Decode, entry) -> entry.decode
  | Equality test -> test.test
  | Indexed operation -> A.source operation
  | Connective bound -> bound.operation
  | Scan bound -> bound.operation
  | Alternative bound -> bound.operation
let evidence = function
  | Addition addition -> U.evidence addition | Arithmetic operation -> N.evidence operation
  | Quotient operation -> [Q.law operation] | Conversion (_, entry) -> [entry.representation_laws]
  | Equality test -> [test.law]
  | Indexed operation -> A.evidence operation
  | Connective bound -> [bound.law]
  | Scan bound -> [bound.law]
  | Alternative bound -> [bound.law]
let problem operation code message = match operation with
  | Addition addition -> Problem.make ?primary:(U.source addition).origin.source code message
  | Conversion (_, entry) -> Problem.make ?primary:entry.origin code message
  | Arithmetic _ | Quotient _ | Equality _ | Indexed _ | Connective _ | Scan _ | Alternative _ -> Problem.make code message

let validate_one control world implementations contexts theory mappings operation =
  (* The operation's view must still resolve to its same immutable package;
     resolving it revalidates the package, whose representation laws are a
     conversion's whole evidence. *)
  let same_view (entry : R.entry) check =
    let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
    let context = Mapping_entry.context ~control ~world ~original_selection theory in
    Result.bind (Mapping_unsigned.resolve context mappings entry.source_type) (function
      | Some view when Mapping_unsigned.entry view == entry -> check ()
      | _ -> Error [problem operation Problem.FunctionalOperationView
          "Selected source operation requires its same immutable unsigned source package"]) in
  match operation with
  | Arithmetic _ | Indexed _ -> Ok ()
  | Quotient operation ->
      Result.bind (Q.validate ~world theory operation) (fun () ->
          let quotient = Q.quotient operation in
          (* A projection's representative is its input, computed by no helper. *)
          let represented = Option.is_some (Q.helper operation) || Q.is_projection operation in
          match Mapping.operation mappings (Q.operation operation), Mapping.representation mappings quotient.ty with
          (* A nullary operation, such as a runtime's zero, may be an
             external constant rather than a function of no arguments. *)
          | Some mapping, Some _ when represented && (mapping.kind = Mapping.Function
                                               || mapping.kind = Mapping.Constant && Q.inputs operation = [])
              && mapping.arity = List.length (Q.inputs operation) -> Ok ()
          | _ -> Error [problem (Quotient operation) Problem.QuotientOperationMapping
              "A selected quotient operation requires its exact external function, or constant for a nullary one, and quotient carrier contracts and a named representative helper"])
  | Addition addition ->
      let entry = U.entry addition in
      same_view entry (fun () -> U.validate ~control ~world ?implementations ~contexts theory ~entry addition)
  | Conversion (_, entry) -> same_view entry (fun () -> Ok ())
  | Equality test ->
      let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
      Enumeration_equality.validate (Mapping_entry.context ~control ~world ~original_selection theory) mappings theory test
  | Connective bound ->
      let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
      Result.bind (Mapping_presentation.connectives (Mapping_entry.context ~control ~world ~original_selection theory) mappings)
        (fun bound_now ->
           if List.exists (fun (connective, operation, law) -> connective = bound.connective
               && term_equal operation bound.operation && alpha_equal (conclusion law) (conclusion bound.law)) bound_now
           then Ok ()
           else Error [problem (Connective bound) Problem.FunctionalOperationConnective
               "a Boolean connective is no longer bound by its law in the selected Boolean presentation"])
  | Scan bound ->
      let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
      Result.bind (Mapping_presentation.scans (Mapping_entry.context ~control ~world ~original_selection theory) mappings)
        (fun bound_now ->
           if List.exists (fun (scan, operation, law) -> scan = bound.scan
               && term_equal operation bound.operation && alpha_equal (conclusion law) (conclusion bound.law)) bound_now
           then Ok ()
           else Error [problem (Scan bound) Problem.FunctionalOperationConnective
               "a list scan is no longer bound by its law in the selected list presentation"])
  | Alternative bound ->
      let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
      Result.bind (Mapping_presentation.alternatives (Mapping_entry.context ~control ~world ~original_selection theory) mappings)
        (fun bound_now ->
           (* A matched call holds the operation at the call's instance. *)
           if List.exists (fun (operation, law) ->
               (match type_match_opt (type_of operation) (type_of bound.operation) [] with
                | Some instance -> term_equal (instantiate instance operation) bound.operation
                | None -> false)
               && alpha_equal (conclusion law) (conclusion bound.law)) bound_now
           then Ok ()
           else Error [problem (Alternative bound) Problem.FunctionalOperationConnective
               "an option's alternative is no longer bound by its law in the selected option presentation"])

let validate ?control ?(world = World.intuitionistic) ?implementations ?(contexts = [])
    theory ~mappings selection =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let current = {theory; world; implementations; contexts; mappings} in
  let same (previous : validation) =
    previous.theory == theory && previous.world == world && previous.mappings == mappings
    && Option.equal (==) previous.implementations implementations
    && List.equal (==) previous.contexts contexts in
  let discovered = match selection.discovery with Some discovery -> List.rev discovery.found | None -> [] in
  if List.exists same selection.validated then Ok () else
  let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
  let context = Mapping_entry.context ~control ~world ~original_selection theory in
  let result = Result.bind (Mapping.validate context mappings) (fun () ->
    Result.bind (N.validate ~control ~world ~contexts theory mappings selection.naturals) (fun () ->
    Result.bind (A.validate ~control ~world theory mappings selection.arrays) (fun () ->
      List.fold_left (fun result operation -> Result.bind result (fun () ->
          Search_control.step control;
          validate_one control world implementations contexts theory mappings operation)) (Ok ())
        (selection.unsigned @ selection.quotients @ selection.equalities @ selection.connectives @ selection.scans
         @ selection.alternatives @ discovered)))) in
  if Result.is_ok result then selection.validated <- current :: selection.validated;
  result

(* Composition may start with the constructor-only selection even when a
   natural or array presentation is selected. Bind those missing catalogues
   before the whole selection is validated; never replace an already-bound
   catalogue. *)
let bind_missing_naturals ?control ?world ?contexts theory ~mappings selection =
  Result.bind (if N.bound selection.naturals then Ok selection else
    Result.map (fun naturals -> {selection with naturals; validated = []})
      (N.create ?control ?world ?contexts theory mappings)) (fun selection ->
    if A.bound selection.arrays then Ok selection else
      Result.map (fun arrays -> {selection with arrays; validated = []}) (A.create ?control ?world theory mappings))

let select ?control ?world ?implementations ?contexts theory ~mappings receipts =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rec collect found = function
    | [] -> Ok (List.rev found)
    | addition :: rest ->
        Search_control.step control;
        let operation = Addition addition in
        if List.exists (fun previous -> Search_control.step control;
            term_equal (source previous) (source operation)) found then
          Error [problem operation Problem.FunctionalOperationDuplicate
              "The exact typed source operation was selected more than once"]
        else collect (operation :: found) rest in
  Result.bind (collect [] receipts) (fun unsigned ->
    let selection = {unsigned; quotients = []; equalities = []; connectives = []; scans = []; alternatives = [];
                     naturals = N.constructors;
                     arrays = A.none;
                     validated = []; discovery = None} in
    Result.bind (bind_missing_naturals ~control ?world ?contexts theory ~mappings selection) (fun selection ->
      Result.map (fun () -> selection)
        (validate ~control ?world ?implementations ?contexts theory ~mappings selection)))

let with_quotients ?control ?world ?implementations ?contexts theory ~mappings receipts selection =
  let operations = List.map (fun receipt -> Quotient receipt) receipts in
  let seen = ref [] in
  let duplicates = List.exists (fun operation ->
      let repeated = List.exists (term_equal (source operation)) !seen in
      seen := source operation :: !seen; repeated) (selection.unsigned @ operations) in
  if duplicates then Error [Problem.make Problem.FunctionalOperationDuplicate
      "The exact typed source operation was selected more than once"]
  else
    let selection = {selection with quotients = operations; validated = []} in
    Result.bind (bind_missing_naturals ?control ?world ?contexts theory ~mappings selection) (fun selection ->
      Result.map (fun () -> selection)
        (validate ?control ?world ?implementations ?contexts theory ~mappings selection))

let quotients selection = List.filter_map quotient selection.quotients

let with_equalities tests selection =
  {selection with equalities = List.map (fun test -> Equality test) tests; validated = []}

let with_connectives bound selection =
  {selection with connectives = List.map (fun (connective, operation, law) -> Connective {connective; operation; law}) bound;
                  validated = []}

let with_scans bound selection =
  {selection with scans = List.map (fun (scan, operation, law) -> Scan {scan; operation; law}) bound; validated = []}

let with_alternatives bound selection =
  {selection with alternatives = List.map (fun (operation, law) -> Alternative {operation; law}) bound; validated = []}

let with_naturals ?control ?world ?implementations ?contexts theory ~mappings selection =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Result.bind (N.create ~control ?world ?contexts theory mappings) (fun naturals ->
  Result.bind (A.create ~control ?world theory mappings) (fun arrays ->
    let selection = if N.bound naturals then {selection with naturals; validated = []} else selection in
    let selection = if A.bound arrays then {selection with arrays; validated = []} else selection in
    Result.map (fun () -> selection)
      (validate ~control ?world ?implementations ?contexts theory ~mappings selection)))

let with_views ?(world = World.intuitionistic) ?implementations ?(contexts = []) ?(additions = true) theory ~resolve
    selection =
  {selection with validated = [];
   discovery = Some {theory; world; implementations; contexts; additions; resolve; attempts = []; views = []; found = []}}

let discovered selection = match selection.discovery with Some discovery -> List.rev discovery.found | None -> []

let selected_evidence selection =
  List.concat_map evidence (selection.unsigned @ selection.quotients @ selection.equalities @ selection.connectives
                            @ selection.scans @ selection.alternatives)
  @ List.concat_map N.evidence (N.operations selection.naturals) @ A.laws selection.arrays
  @ List.concat_map evidence (discovered selection)

let naturals selection = selection.naturals

let scalar = function
  | Type_application (symbol, _, _) -> not (symbol_equal symbol function_symbol)
  | Type_variable _ -> false

(* A head applied to a prefix and one operand is a view's conversion when it
   is exactly that view's own encode, applied at the view's source type, or
   its own decode, with the view's source type as its result. *)
let convert control selection discovery term head arguments =
  match List.rev arguments with
  | [] -> None
  | operand :: prefix ->
      let candidate = make_applications (head, List.rev prefix) in
      let view ty =
        if not (scalar ty) then None else
        match List.find_map (fun (known, entry) -> Search_control.step control;
            if type_equal known ty then Some entry else None) discovery.views with
        | Some entry -> entry
        | None ->
            (* A type whose view fails is refused by type admission, which
               reports the failure; the call is then ordinary here. *)
            let entry = match discovery.resolve ty with Ok entry -> entry | Error _ -> None in
            discovery.views <- (ty, entry) :: discovery.views; entry in
      let own direction ty = Option.bind (view ty) (fun (entry : R.entry) ->
          let applied = match direction with Encode -> entry.encode | Decode -> entry.decode in
          if term_equal candidate applied then Some (Conversion (direction, entry)) else None) in
      let found = match own Encode (type_of operand) with Some _ as found -> found | None -> own Decode (type_of term) in
      Option.map (fun operation ->
          let same previous = kind previous = kind operation
            && Option.equal (==) (conversion previous) (conversion operation) in
          if not (List.exists same discovery.found) then begin
            discovery.found <- operation :: discovery.found;
            selection.validated <- []
          end;
          {operation; operands = [operand]}) found

(* A head applied to a prefix and two operands of one instantiated view type,
   with that result type, is a candidate; its checked receipt is proved by
   [U.create] from the head's own selected source equation. *)
let discover control selection term head arguments =
  match selection.discovery, head with
  | None, _ | _, (Variable _ | Application _ | Abstraction _) -> Ok None
  | Some discovery, Constant _ ->
      match convert control selection discovery term head arguments with
      | Some call -> Ok (Some call)
      | None ->
      let count = List.length arguments in
      if not discovery.additions || count < 2 then Ok None else
      let prefix = List.filteri (fun index _ -> index < count - 2) arguments in
      let left = Internal_error.nth arguments (count - 2) and right = Internal_error.nth arguments (count - 1) in
      let ty = type_of term in
      if not (scalar ty && type_equal (type_of left) ty && type_equal (type_of right) ty) then Ok None else
      Result.bind (discovery.resolve ty) (function
        | None -> Ok None
        | Some entry ->
            let candidate = make_applications (head, prefix) in
            let known = List.find_map (fun (previous, other, result) ->
                Search_control.step control;
                if other == entry && term_equal previous candidate then Some result else None) discovery.attempts in
            let result = match known with
              | Some result -> Ok result
              | None ->
                  let result = match U.attempt ~control ~world:discovery.world ?implementations:discovery.implementations
                      ~contexts:discovery.contexts discovery.theory ~entry candidate with
                    | Ok addition -> Ok (Some (Addition addition))
                    | Error (U.Not_addition _) -> Ok None
                    | Error (U.Failed problems) -> Error problems in
                  Result.iter (fun result ->
                      discovery.attempts <- (candidate, entry, result) :: discovery.attempts;
                      Option.iter (fun operation ->
                          discovery.found <- operation :: discovery.found;
                          selection.validated <- []) result) result;
                  result in
            Result.map (Option.map (fun operation -> {operation; operands = [left; right]})) result)

let match_unsigned control ~allow_partial selection term =
  (* Only an application has a head to follow. *)
  let[@warning "-4"] rec spine count arguments = function
    | Application (operator, argument, _) ->
        Search_control.step control;
        if count >= 128 then Search_control.exceeded "selected source call exceeds 128 spine arguments";
        spine (count + 1) (argument :: arguments) operator
    | head -> head, arguments in
  let head, arguments = spine 0 [] term in
  let related = List.filter (fun operation -> Search_control.step control;
      term_equal head (fst (strip_applications (source operation)))) (selection.unsigned @ selection.quotients) in
  let rec drop_prefix prefix arguments = match prefix, arguments with
    | [], remaining -> Some remaining
    | expected :: prefix, actual :: arguments when term_equal expected actual -> drop_prefix prefix arguments
    | _ -> None in
  (* A call of an admitted enumeration test on two operands of its
     enumeration is that test's equality. *)
  (* Only an equality applied to two arguments is one. *)
  let equal = List.find_map (fun operation -> match[@warning "-4"] operation, arguments with
      | Equality test, [left; right] when term_equal head test.test
          && type_equal (type_of left) test.enumeration && type_equal (type_of right) test.enumeration ->
          Some {operation; operands = [left; right]}
      | _ -> None) selection.equalities in
  (* A call of a bound connective on two operands is that connective, whose
     second operand the target evaluates only when the first does not
     decide. *)
  (* Only a connective applied to two arguments is one. *)
  let connective = List.find_map (fun operation -> match[@warning "-4"] operation, arguments with
      | Connective bound, [_; _] when term_equal head bound.operation -> Some {operation; operands = arguments}
      | _ -> None) selection.connectives in
  (* A call of a bound scan, at an instance of its law's operation, on a
     test and a list is that scan, which the target stops at the first
     entry that decides it. *)
  (* Only a constant scan applied to two arguments is one. *)
  let scan = List.find_map (fun operation -> match[@warning "-4"] operation, head, arguments with
      | Scan ({operation = Constant (bound_symbol, _); _} as bound), Constant (symbol, _), [_; _]
        when symbol_equal symbol bound_symbol ->
          (match type_match_opt (type_of bound.operation) (type_of head) [] with
           | Some instance ->
               let at = instantiate instance bound.operation in
               if term_equal at head then Some {operation = Scan {bound with operation = at}; operands = arguments}
               else None
           | None -> None)
      | _ -> None) selection.scans in
  (* A call of a bound alternative, at an instance of its law's operation,
     on two options is that alternative, whose second operand the target
     evaluates only when the first is absent. *)
  (* Only a constant alternative applied to two arguments is one. *)
  let alternative = List.find_map (fun operation -> match[@warning "-4"] operation, head, arguments with
      | Alternative ({operation = Constant (bound_symbol, _); _} as bound), Constant (symbol, _), [_; _]
        when symbol_equal symbol bound_symbol ->
          (match type_match_opt (type_of bound.operation) (type_of head) [] with
           | Some instance ->
               let at = instantiate instance bound.operation in
               if term_equal at head then Some {operation = Alternative {bound with operation = at}; operands = arguments}
               else None
           | None -> None)
      | _ -> None) selection.alternatives in
  let native = match equal, connective, scan with
    | Some _, _, _ -> equal | None, Some _, _ -> connective | None, None, Some _ -> scan
    | None, None, None -> alternative in
  let rec choose = function
    | [] -> (match related, native with
        | _, Some call -> Ok (Some call)
        | [], None -> discover control selection term head arguments
        | operation :: _, None ->
        Error [problem operation Problem.FunctionalOperationPrefix
            "Selected source call does not carry its exact admitted dictionary prefix"])
    | (Arithmetic _ | Conversion _ | Equality _ | Indexed _ | Connective _ | Scan _ | Alternative _) :: rest -> choose rest
    | (Quotient quotient as operation) :: rest ->
        Search_control.step control;
        (match drop_prefix (snd (strip_applications (source operation))) arguments with
         | None -> choose rest
         | Some operands ->
             (* A partial call is the function of the remaining inputs. *)
             let supplied = List.length operands in
             let types = Q.argument_types quotient in
             let remaining = List.filteri (fun index _ -> index >= supplied) types in
             let result_type = List.fold_right (fun input result -> make_function_type (input, result))
                 remaining (Q.result_type quotient) in
             if supplied > List.length types || (supplied < List.length types && not allow_partial) then
               Error [problem operation Problem.FunctionalOperationArity "The selected quotient operation must be fully applied"]
             else if not (List.for_all2 (fun operand expected -> type_equal (type_of operand) expected)
                            operands (List.filteri (fun index _ -> index < supplied) types)
                          && type_equal (type_of term) result_type) then
               Error [problem operation Problem.FunctionalOperationType "The selected quotient operation has different operand or result types"]
             else Ok (Some {operation; operands}))
    | (Addition addition as operation) :: rest ->
        Search_control.step control;
        match drop_prefix (snd (strip_applications (source operation))) arguments with
        | None -> choose rest
        | Some [left; right] ->
            let ty = (U.entry addition).source_type in
            if type_equal (type_of left) ty && type_equal (type_of right) ty && type_equal (type_of term) ty then
              Ok (Some {operation; operands = [left; right]})
            else Error [problem operation Problem.FunctionalOperationType
                "Selected binary source call has different operand or result types"]
        | Some _ -> Error [problem operation Problem.FunctionalOperationArity
            "Selected binary source operation requires exactly two operands after its admitted dictionary prefix"] in
  choose related

let match_call ?control ?(allow_partial = false) selection term =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  (* Only an undecided result tries the next classifier. *)
  match[@warning "-4"] match_unsigned control ~allow_partial selection term with
  | Ok None ->
      (match N.match_call ~control ~allow_partial selection.naturals term with
       | Ok None -> Ok (Option.map (fun (operation, operands) -> {operation = Indexed operation; operands})
           (A.match_call ~control ~allow_partial selection.arrays term))
       | found -> Result.map (Option.map (fun (operation, operands) -> {operation = Arithmetic operation; operands})) found)
  | found -> found
