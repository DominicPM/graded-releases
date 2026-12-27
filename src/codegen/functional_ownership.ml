[@@@warning "+4"]

open Graded
open Kernel

module Terms = Map.Make (struct type t = term let compare = term_compare end)
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
module Ids = Map.Make (Int)
module Id_set = Set.Make (Int)

type copy = {constant : term; value : string; ty : simple_type; reason : string; holds : (simple_type * (term * int) option) list}

type eliminated = {
  handlers : Functional_ir.expression list;
  scrutinee : Functional_ir.expression;
  constructors : Functional_ir.constructor list option;
}

(* A step from a value into one of its parts: a constructor's field, or an
   entry of an array. *)
type step = Field of term * int | Entry
type path = {root : int; steps : step list}

(* A place a value may occupy, whether the code holding it may consume it,
   and the branches, by match and branch, that produced it there. A value
   may occupy any of several places, such as the results of the branches of
   a match; a closure holds the places it captures. A value just
   built by a constructor, and not yet handed on, holds its fields' values
   instead, so that a field it never hands on is never used: [fields] is
   then present and [places] and [captures] are empty. A closure whose code
   is known keeps it, so that a call of it is analysed where it is made,
   with what it captures as it is then. *)
type place = {path : path; consumable : bool; branches : (int * int) list}
type value = {places : place list; captures : place list; fields : (term * value list) option;
              code : code option}
(* An abstraction, with the values of the bindings it may use, or a partial
   application of a definition to typed values; each with the copies it makes
   when it is called by code that may call it again. A definition named as a
   value is called as the definition is. A closure read from a constructor's
   field of function type, by the constructor and the field's position, is
   called as any closure the program builds that field with may be; it
   captures nothing of its reader's. *)
and code =
  | Abstraction of value Ids.t * Functional_ir.expression * copy list
  | Partial of term * (simple_type * value) list * copy list
  | Named of term
  | Stored of term * int
let fresh = {places = []; captures = []; fields = None; code = None}

(* Whether a closure's code is known well enough to be analysed where a
   definition it is passed to calls it. *)
let known value = match value.code with
  | Some (Abstraction _ | Partial _) -> true
  | Some (Named _ | Stored _) | None -> false

(* Every place a value occupies or holds, through the fields it was built of. *)
let rec occupied value = value.places @ value.captures @ match value.fields with
  | Some (_, fields) -> List.concat_map occupied fields
  | None -> []

(* A use of a place: consuming it, reading it with every part it holds, or
   testing only which constructor it has. *)
type use = Consume of place | Borrow of place | Inspect of place

(* What a definition does to a part of a parameter, reached by these steps. *)
type kind = Consumes | Reads | Inspects
type access = kind * step list

(* What a result holds of a definition's parameters: a part of one of them,
   or a value a constructor builds of such results and of values holding
   none of them. A selector's result is a part; a structure's field update
   builds the structure from its other fields and its new value. The
   selector of a field of function type gives a closure read from the field. *)
type shape = Part of int * step list | Built of term * shape list | Field_closure of term * int | Other

(* What a caller needs to know of a definition. *)
type summary = {
  arity : int;  (* Its parameters and leading source lambdas. *)
  accesses : access list array;  (* What it does to the parts of each parameter. *)
  sync : bool array;  (* The function parameters it only invokes while it runs. *)
  mutable shape : shape option;  (* The parts of its parameters its result holds. *)
  outside : bool;  (* It runs external code. *)
  mutable readers : Id_set.t;  (* The definitions whose analysis read its accesses, by position. *)
}

(* What the closures the program builds a constructor's field of function
   type with do to the parts of their arguments, by position, below
   [arity], the least arity among them; an argument from [arity] on is
   handed on. A field that may hold a closure the program does not build,
   or one whose code is unknown where it is stored, is [opened], and its
   calls hand on every argument. Its [readers] are the definitions whose
   analysis read it, by position. *)
type flow = {mutable calls : access list Ids.t; mutable arity : int; mutable opened : bool; mutable readers : Id_set.t}

(* A position that every array of its kind shares: a constructor's field,
   an argument or the result of the closures of a function type, and an
   observation of codata. *)
type shared = Field_of of term * int | Argument of simple_type | Result of simple_type | Observed of simple_type

let shared_compare left right =
  let rank = function Field_of _ -> 0 | Argument _ -> 1 | Result _ -> 2 | Observed _ -> 3 in
  match[@warning "-4"] left, right with
  | Field_of (c, i), Field_of (d, j) -> let order = Int.compare i j in if order <> 0 then order else term_compare c d
  | Argument t, Argument u | Result t, Result u | Observed t, Observed u -> type_compare t u
  | _ -> Int.compare (rank left) (rank right)

module Shared = Map.Make (struct type t = shared let compare = shared_compare end)

(* Sites, by their physical expression: the lowering emits the very
   expressions analysed. *)
module Sites = Hashtbl.Make (struct
    type t = Functional_ir.expression
    let equal = ( == )
    let hash = Hashtbl.hash
  end)

type t = {copies : copy list; entries : int list Terms.t; holds : simple_type -> bool; obstacles : string list;
          closed_data : simple_type -> bool; owned : string list; owns : unit Sites.t; claims : unit Sites.t}

let same_step left right = match[@warning "-4"] left, right with
  | Field (c, i), Field (d, j) -> i = j && term_equal c d
  | Entry, Entry -> true
  | _ -> false

let rec prefix left right = match left, right with
  | [], _ -> true
  | a :: left, b :: right -> same_step a b && prefix left right
  | _ :: _, [] -> false

(* [outer] is [inner] or contains it. *)
let contains outer inner = outer.root = inner.root && prefix outer.steps inner.steps
let overlap a b = contains a b || contains b a
let frozen place = {place with consumable = false}

(* Whether two sets of branches can both be taken: they take no two branches
   of one match. *)
let compatible left right = List.for_all (fun (matching, branch) ->
    match List.assoc_opt matching right with Some other -> other = branch | None -> true) left

(* A part of a place. A place that may only be read may stand for any part
   of the value it names, as an external result may, so its parts are the
   whole of it. *)
let extend step place =
  if place.consumable then {place with path = {place.path with steps = place.path.steps @ [step]}} else place
let within place steps = List.fold_left (fun place step -> extend step place) place steps

(* The part of a value these steps reach, with the fields of built values
   passed through. A value built by a constructor gives its field; a field
   of another constructor is never reached, so the whole value stands for
   it. *)
let rec navigate value steps = match[@warning "-4"] steps, value.fields with
  | [], _ -> [], value
  | Field (constructor, index) :: rest, Some (built, fields)
    when term_equal constructor built && index < List.length fields ->
      let tag, part = navigate (Internal_error.nth fields index) rest in
      index :: tag, part
  | _ :: _, Some _ -> [], value
  | _ :: _, None ->
      (* A closure is no datatype's part: only the whole of a value keeps
         what it captures. *)
      [], {fresh with places = List.map (fun place -> within place steps) value.places}

(* The uses of a value, each tagged by the fields of built values it lies
   in: two fields are two holders, while the places of one value are
   alternatives, only one of which holds it. *)
let rec tagged make value =
  List.map (fun place -> [], make place) (value.places @ value.captures) @ match value.fields with
  | Some (_, fields) -> List.concat (List.mapi (fun index field ->
      List.map (fun (tag, use) -> index :: tag, use) (tagged make field)) fields)
  | None -> []

(* A frozen closure keeps its code only where calling it uses nothing it
   captures. *)
let rec freeze value = {places = List.map frozen value.places; captures = List.map frozen value.captures;
                        fields = Option.map (fun (constructor, fields) -> constructor, List.map freeze fields) value.fields;
                        code = match value.code with
                          | Some (Named _ | Stored _) as code -> code
                          | Some (Abstraction _ | Partial _) | None -> None}

(* The parts of its parameters that a shape hands on in its result. *)
let rec handed = function
  | Part (index, steps) -> [index, steps]
  | Built (_, shapes) -> List.concat_map handed shapes
  | Field_closure _ | Other -> []

(* Accesses deeper than this are widened to their part at this depth, so
   that recursion through a recursive datatype reaches a fixpoint: consuming
   or reading a whole part covers everything below it, and a deep test
   becomes a read. *)
let depth = 8

(* How deep calls of known closures, and of the definitions they are passed
   to, are analysed where they are made; deeper ones use the summaries. *)
let inlining = 4

let rec truncate count = function
  | [] -> []
  | step :: steps -> if count = 0 then [] else step :: truncate (count - 1) steps

let bounded ((kind, steps) as access) =
  if List.length steps <= depth then access
  else (match kind with Inspects -> Reads | Consumes | Reads -> kind), truncate depth steps

(* Whether one access already implies another: consuming a part covers any
   use of it or below it, reading it covers reads and tests, and a test
   covers only itself. *)
let covers (held, above) (kind, steps) = prefix above steps && match held with
  | Consumes -> true
  | Reads -> kind <> Consumes
  | Inspects -> kind = Inspects && List.length above = List.length steps

(* The accesses with one more, or [None] when they already imply it. *)
let record accesses access =
  let access = bounded access in
  if List.exists (fun held -> covers held access) accesses then None
  else Some (access :: List.filter (fun held -> not (covers access held)) accesses)

let owned accesses = List.exists (fun (kind, _) -> kind = Consumes) accesses

let rec leading parameters (body : Functional_ir.expression) = match body.node with
  | Lambda (binding, body) -> leading (parameters @ [binding]) body
  | Local _ | Global _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
  | Measure _ | Present _ | Construct _ | Erased _ -> parameters, body

let function_type ty = match ty with
  | Type_application (symbol, [_; _], _) -> symbol_equal symbol Syntax.function_symbol
  | Type_variable _ | Type_application _ -> false

(* The parameter types of a curried function type, and its final result. *)
let rec domains ty = match ty with
  | Type_application (_, [domain; codomain], _) when function_type ty ->
      let rest, result = domains codomain in domain :: rest, result
  | Type_variable _ | Type_application _ -> [], ty

let element ty = match ty with
  | Type_application (_, [entry], _) -> Some entry
  | Type_variable _ | Type_application _ -> None

(* Whether an operation is a list scan, which calls its test on the list's
   entries while it runs. *)
let scan operation = match Functional_operation.kind operation with
  | List_scan _ -> true
  | Unsigned_addition | Unsigned_encode | Unsigned_decode | Natural _ | Quotient_operation | Enumeration_equality
  | Array _ | Boolean_connective _ | Option_alternative -> false

(* The bindings an expression uses but does not bind. *)
let free (expression : Functional_ir.expression) =
  let found = ref Id_set.empty in
  let rec go bound (expression : Functional_ir.expression) =
    match expression.node with
    | Local binding -> if not (Id_set.mem binding.id bound) then found := Id_set.add binding.id !found
    | Lambda (binding, body) -> go (Id_set.add binding.id bound) body
    | Let definition -> go bound definition.bound; go (Id_set.add definition.binding.id bound) definition.within
    | Match matching ->
        go bound matching.scrutinee;
        List.iter (fun (branch : Functional_ir.branch) ->
            go (List.fold_left (fun bound (field : Functional_ir.binding) -> Id_set.add field.id bound) bound branch.fields)
              branch.body) matching.branches
    | Construct fields -> List.iter (fun (field : Functional_ir.codata_field) ->
        go (List.fold_left (fun bound (index : Functional_ir.binding) -> Id_set.add index.id bound) bound field.arguments)
          field.result) fields
    | Global _ | Apply _ | Operation _ | Represent _ | Restrict _ | Observe _ | Measure _ | Present _ | Erased _ -> List.iter (go bound) (Functional_ir.children expression) in
  go Id_set.empty expression;
  !found

let rec spine arguments (expression : Functional_ir.expression) = match expression.node with
  | Apply (f, x) -> spine (x :: arguments) f
  | Local _ | Global _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
  | Measure _ | Present _ | Construct _ | Erased _ -> expression, arguments

(* The definitions that run: those given, and each shared instance they call,
   which runs its generic definition's code at its own types, at which its
   own definition is analysed. *)
let running ~control (program : Functional_program.t) definitions =
  let instances = List.fold_left (fun found (instance, _) -> Terms.add instance () found) Terms.empty
      (Functional_program.shared_instances ~control program) in
  let order = List.fold_left (fun found (definition : Functional_program.definition) ->
      Terms.add definition.code.source definition found) Terms.empty program.order in
  let rec referenced found (expression : Functional_ir.expression) =
    Search_control.step control;
    let found = match[@warning "-4"] expression.node with
      | Global constant when Terms.mem constant instances -> Terms.add constant () found
      | _ -> found in
    List.fold_left referenced found (Functional_ir.children expression) in
  let rec reach running =
    let grown = Terms.fold (fun constant () found -> match Terms.find_opt constant order with
        | Some (definition : Functional_program.definition) -> referenced found definition.code.body
        | None -> found) running running in
    if Terms.cardinal grown = Terms.cardinal running then running else reach grown in
  let running = reach (List.fold_left (fun found (definition : Functional_program.definition) ->
      Terms.add definition.code.source () found) Terms.empty definitions) in
  List.filter (fun (definition : Functional_program.definition) -> Terms.mem definition.code.source running) program.order

let analyse ?control ~array ~carrier ~external_ ~matched (program : Functional_program.t) definitions =
  let control = Search_control.resolve control in
  let definitions = running ~control program definitions in
  let datatypes = List.fold_left (fun found (datatype : Functional_ir.datatype) ->
      Types.add datatype.ty datatype.constructors found) Types.empty program.datatypes in
  let constructors = List.fold_left (fun found (datatype : Functional_ir.datatype) ->
      List.fold_left (fun found (constructor : Functional_ir.constructor) ->
          Terms.add constructor.constant constructor.fields found) found datatype.constructors)
      Terms.empty program.datatypes in
  let presented ty = Option.value ~default:ty (carrier ty) in
  let memo = ref Types.empty in
  (* Internally, trace arrays through fields and type arguments. At a
     boundary, instead reject functions and open types, including those
     stored in arrays. The access summaries decide whether an incoming
     array is borrowed. *)
  let rec holds boundary seen ty =
    Search_control.step control;
    let ty = presented ty in
    (not boundary && array ty) || match ty with
    | Type_variable _ -> boundary
    | _ when function_type ty -> boundary
    | Type_application (_, arguments, _) ->
        if List.exists (type_equal ty) seen then false else
        match Types.find_opt ty datatypes with
        | Some constructors -> List.exists (fun (constructor : Functional_ir.constructor) ->
            List.exists (holds boundary (ty :: seen)) constructor.fields) constructors
        | None -> List.exists (holds boundary (ty :: seen)) arguments in
  let linear ty = match Types.find_opt ty !memo with
    | Some found -> found
    | None -> let found = holds false [] ty in memo := Types.add ty found !memo; found in
  let is_array ty = array (presented ty) in
  (* Whether a value of a type may hold a function that takes a value
     holding an array: external code given one might pass it a shared one. *)
  let rec calls_back seen ty =
    Search_control.step control;
    let ty = presented ty in
    match ty with
    | Type_application (symbol, [domain; codomain], _) when symbol_equal symbol Syntax.function_symbol ->
        linear domain || calls_back seen codomain
    | Type_application (_, arguments, _) ->
        if List.exists (type_equal ty) seen then false else
        (match Types.find_opt ty datatypes with
         | Some constructors -> List.exists (fun (constructor : Functional_ir.constructor) ->
             List.exists (calls_back (ty :: seen)) constructor.fields) constructors
         | None -> List.exists (calls_back (ty :: seen)) arguments)
    | Type_variable _ -> false in
  let summaries = ref (List.fold_left (fun found (definition : Functional_program.definition) ->
      let parameters, _ = leading definition.code.parameters definition.code.body in
      let arity = List.length parameters in
      let outside = external_ definition.code.source in
      Terms.add definition.code.source {
        arity; accesses = Array.make arity [];
        sync = Array.of_list (List.map (fun (binding : Functional_ir.binding) -> function_type binding.ty) parameters);
        shape = None; outside; readers = Id_set.empty} found)
      Terms.empty definitions) in
  (* A function parameter is synchronous when every use of it, during the
     call, invokes it or hands it to a synchronous position. *)
  let escaping (definition : Functional_program.definition) summary =
    let parameters, body = leading definition.code.parameters definition.code.body in
    let positions = List.fold_left (fun (found, index) (binding : Functional_ir.binding) ->
        Ids.add binding.id index found, index + 1) (Ids.empty, 0) parameters |> fst in
    let escapes = ref [] in
    let rec walk ~running ~held (expression : Functional_ir.expression) =
      Search_control.step control;
      match expression.node with
      | Local binding -> (match Ids.find_opt binding.id positions with
          | Some index when not (running && held) -> escapes := index :: !escapes
          | _ -> ())
      | Lambda _ ->
          let _, body = leading [] expression in
          walk ~running:(running && held) ~held:false body
      | Apply _ ->
          let head, arguments = spine [] expression in
          let positions = match head.node with
            | Global constant -> (match Terms.find_opt constant !summaries with
                | Some callee when not callee.outside ->
                    (* An unsaturated call builds a closure, which may call
                       its arguments after this one returns. *)
                    let saturated = List.length arguments >= callee.arity in
                    List.mapi (fun index _ -> saturated && index < callee.arity && callee.sync.(index)) arguments
                | _ -> List.map (fun _ -> false) arguments)
            | Local _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _
            | Observe _ | Measure _ | Present _ | Construct _ | Erased _ -> List.map (fun _ -> false) arguments in
          (match head.node with
           | Local _ -> walk ~running ~held:true head
           | Lambda _ -> let _, body = leading [] head in walk ~running ~held:false body
           | Global _ -> ()
           | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
           | Present _ | Construct _ | Erased _ -> walk ~running ~held:false head);
          List.iter2 (fun argument held -> walk ~running ~held argument) arguments positions
      | Operation (operation, operands) ->
          (* A fold's combiner and a scan's test are called while it runs. *)
          let calling = match Functional_operation.array operation with
            | Some array -> Array_operation.kind array = Native_array_package.Fold
            | None -> scan operation in
          List.iteri (fun index operand -> walk ~running ~held:(calling && index = 0) operand) operands
      | Match matching ->
          walk ~running ~held:false matching.scrutinee;
          List.iter (fun (branch : Functional_ir.branch) -> walk ~running ~held branch.body) matching.branches
      | Represent (_, value) -> walk ~running ~held value
      | Restrict restriction -> walk ~running ~held restriction.value
      | Let definition -> walk ~running ~held:false definition.bound; walk ~running ~held definition.within
      | Construct fields -> List.iter (fun (field : Functional_ir.codata_field) ->
          walk ~running:false ~held:false field.result) fields
      | Global _ | Observe _ | Measure _ | Present _ | Erased _ ->
          List.iter (walk ~running ~held:false) (Functional_ir.children expression) in
    walk ~running:true ~held:false body;
    List.iter (fun index -> summary.sync.(index) <- false) !escapes;
    !escapes <> [] in
  let rec settle_escapes () =
    let changed = List.fold_left (fun changed (definition : Functional_program.definition) ->
        let summary = Terms.find definition.code.source !summaries in
        let before = Array.copy summary.sync in
        ignore (escaping definition summary);
        changed || before <> summary.sync) false definitions in
    if changed then settle_escapes () in
  settle_escapes ();
  (* The fields of function type that may hold a closure the program does
     not build where it stores it: every field of a datatype whose values
     may come from a root's caller or from external code, and every field
     of a constructor named other than as the head of a call giving it each
     field, from the first field such a call leaves out. *)
  let heads = List.map (fun (datatype : Functional_ir.datatype) -> match datatype.ty with
      | Type_application (symbol, _, _) -> Some symbol
      | Type_variable _ -> None) program.datatypes in
  let mentioned = ref [] and visited = ref Types.empty in
  let rec mention ty =
    Search_control.step control;
    let ty = presented ty in
    match ty with
    | Type_application (symbol, arguments, _) when not (Types.mem ty !visited) ->
        visited := Types.add ty () !visited;
        if not (List.exists (symbol_equal symbol) !mentioned) then mentioned := symbol :: !mentioned;
        List.iter mention arguments;
        Option.iter (List.iter (fun (constructor : Functional_ir.constructor) -> List.iter mention constructor.fields))
          (Types.find_opt ty datatypes)
    | Type_variable _ | Type_application _ -> () in
  List.iter (fun (definition : Functional_program.definition) ->
      if external_ definition.code.source || List.exists (term_equal definition.code.source) program.roots then begin
        List.iter (fun (binding : Functional_ir.binding) -> mention binding.ty) definition.code.parameters;
        mention definition.code.body.ty
      end) definitions;
  let entering = List.concat (List.map2 (fun (datatype : Functional_ir.datatype) head -> match head with
      | Some symbol when List.exists (symbol_equal symbol) !mentioned ->
          List.map (fun (constructor : Functional_ir.constructor) -> Symbol_reference.name constructor.constant)
            datatype.constructors
      | _ -> []) program.datatypes heads) in
  let unbuilt = Hashtbl.create 16 in
  let leave_out constructor from =
    let name = Symbol_reference.name constructor in
    let earlier = Option.value ~default:max_int (Hashtbl.find_opt unbuilt name) in
    if from < earlier then Hashtbl.replace unbuilt name from in
  let rec named (expression : Functional_ir.expression) =
    Search_control.step control;
    match expression.node with
    | Apply _ ->
        let head, arguments = spine [] expression in
        (match head.node with
         | Global constant when Terms.mem constant constructors ->
             let supplied = List.length arguments in
             if supplied < List.length (Terms.find constant constructors) then leave_out constant supplied
         | Local _ | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _
         | Observe _ | Measure _ | Present _ | Construct _ | Erased _ -> named head);
        List.iter named arguments
    | Global constant when Terms.mem constant constructors -> leave_out constant 0
    | Local _ | Global _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
    | Measure _ | Present _ | Construct _ | Erased _ -> List.iter named (Functional_ir.children expression) in
  List.iter (fun (definition : Functional_program.definition) -> named definition.code.body) definitions;
  (* The definitions to analyse again, by position, and the one being
     analysed, which becomes a reader of each summary and flow it reads. *)
  let order = Array.of_list definitions in
  let dirty = Array.make (Array.length order) true and reading = ref 0 in
  let reread readers = Id_set.iter (fun position -> dirty.(position) <- true) readers in
  let flows = Hashtbl.create 16 in
  let flow constructor index =
    let name = Symbol_reference.name constructor in
    match Hashtbl.find_opt flows (name, index) with
    | Some flow -> flow
    | None ->
        let opened = List.mem name entering
                     || Option.fold ~none:false ~some:(fun from -> index >= from) (Hashtbl.find_opt unbuilt name) in
        let flow = {calls = Ids.empty; arity = max_int; opened; readers = Id_set.empty} in
        Hashtbl.replace flows (name, index) flow;
        flow in
  (* A flow the analysis reads: a call of a closure from its field reads
     it, as does a store of such a closure into another field. A store into
     the field itself reads nothing of it, since an opened field ignores
     what is stored there. *)
  let read constructor index =
    let flow = flow constructor index in
    flow.readers <- Id_set.add !reading flow.readers;
    flow in
  let open_flow flow = if not flow.opened then (flow.opened <- true; reread flow.readers) in
  (* The flow takes in what a closure stored in its field does to its
     arguments, by position, below that closure's arity, beyond which the
     closure's result takes them; like the summaries, a flow only grows, so
     its arity only falls. A read or test of any part is a read of the whole
     argument, which keeps a flow joining many closures small; a call still
     uses its arguments less than one of unknown code, which hands them
     on. *)
  let coarse = function
    | Consumes, _ as access -> access
    | (Reads | Inspects), _ -> Reads, [] in
  let widen flow arity calls =
    if arity < flow.arity then (flow.arity <- arity; reread flow.readers);
    List.iter (fun (position, access) ->
        let held = Option.value ~default:[] (Ids.find_opt position flow.calls) in
        match record held (coarse access) with
        | Some accesses -> flow.calls <- Ids.add position accesses flow.calls; reread flow.readers
        | None -> ()) calls in
  (* A field rebuilt from its own closure, as a structure's update rebuilds
     its other fields, adds nothing. *)
  let join flow other =
    if other.opened then open_flow flow
    else if other != flow then widen flow other.arity (Ids.fold (fun position accesses found ->
        List.map (fun access -> position, access) accesses @ found) other.calls []) in
  let nonrecursive = List.fold_left (fun found (definition : Functional_program.definition) ->
      if Option.is_none definition.recursion && Option.is_none definition.corecursion
         && not (external_ definition.code.source) then Terms.add definition.code.source definition found
      else found) Terms.empty definitions in
  (* Analyse one definition under the current summaries: report its copy
     sites, what it does to the parts of its parameters, and what its result
     holds of them. *)
  let analyse_definition (definition : Functional_program.definition) =
    let code = definition.code in
    let names = Hashtbl.create 16 and parameter_roots = Hashtbl.create 8 in
    let next = ref 0 in
    let root ?parameter name ty =
      let id = !next in
      incr next;
      Hashtbl.replace names id (name, ty);
      Option.iter (Hashtbl.replace parameter_roots id) parameter;
      id in
    (* What is consumed, with the branches it is consumed in, and the
       branches the evaluation is in. *)
    let consumed = ref [] and wanted = ref [] and copies = ref [] and taken = ref [] and matches = ref 0 in
    let within_branches place = place.branches @ !taken in
    (* The arguments of the stored closures being probed, each probe's by
       root, with what the closure does to them. *)
    let probes = ref [] in
    (* What this body does to the parts of its own parameters, and a probed
       closure to its arguments. *)
    let note kind path = match Hashtbl.find_opt parameter_roots path.root with
      | Some index -> wanted := (index, (kind, path.steps)) :: !wanted
      | None -> List.iter (fun (arguments, found) -> match Hashtbl.find_opt arguments path.root with
          | Some position ->
              let held = Option.value ~default:[] (Ids.find_opt position !found) in
              Option.iter (fun accesses -> found := Ids.add position accesses !found)
                (record held (coarse (kind, path.steps)))
          | None -> ()) !probes in
    (* The type of the value at a place, from its root's, and the
       constructor's field the value is, when it is one. *)
    let part path =
      let _, ty = Hashtbl.find names path.root in
      List.fold_left (fun ty step -> match step with
          | Field (constructor, index) ->
              (match Terms.find_opt constructor constructors with
               | Some fields when index < List.length fields -> Internal_error.nth fields index
               | _ -> ty)
          | Entry -> Option.value ~default:ty (element (presented ty))) ty path.steps,
      match List.rev path.steps with
      | Field (constructor, index) :: _ -> Some (constructor, index)
      | Entry :: _ | [] -> None in
    (* What a closure captures, by part. *)
    let captured value = List.map (fun place -> part place.path) (occupied value) in
    let copy ?holds value ty reason =
      let holds = Option.value ~default:[ty, None] holds in
      copies := {constant = code.source; value; ty; reason; holds} :: !copies in
    (* A copy of the value at a place, named and typed from its root. *)
    let copy_at path reason =
      let name, _ = Hashtbl.find names path.root in
      let ty, field = part path in
      let value = if List.exists (function Entry -> true | Field _ -> false) path.steps then "an entry of " ^ name
        else if path.steps <> [] then "a part of " ^ name else name in
      copy ~holds:[ty, field] value ty reason in
    (* An earlier consumption, in branches that can be taken with this use,
       that reaches it. *)
    let after reaches place =
      let branches = within_branches place in
      List.exists (fun (path, earlier) -> reaches path place.path && compatible earlier branches) !consumed in
    let used place = if after overlap place then copy_at place.path "is used after it is updated or handed on" in
    let borrow place = used place; note Reads place.path in
    let inspect place =
      if after contains place then copy_at place.path "is matched after it is updated or handed on";
      note Inspects place.path in
    (* A place that may only be read is copied where it is handed on, and so
       stays as it was. *)
    let consume places =
      List.iter used places;
      List.iter (fun place ->
          if place.consumable then note Consumes place.path
          else (copy_at place.path "is handed on although it may only be read"; note Reads place.path)) places;
      consumed := List.filter_map (fun place -> if place.consumable then Some (place.path, within_branches place) else None)
          places @ !consumed in
    (* The uses one call makes of its operands, all at once: uses with
       different tags are made by different holders. *)
    let frame operands =
      let indexed = List.concat (List.mapi (fun index uses -> List.map (fun (tag, use) -> index :: tag, use) uses)
                                   operands) in
      List.iter (fun (tag, use) -> match use with
          | Consume place -> List.iter (fun (other, use) ->
              let conflict, used = match use with
                | Consume other -> overlap place.path other.path, other
                | Borrow other -> overlap place.path other.path, other
                | Inspect other -> contains place.path other.path, other in
              if tag <> other && conflict && compatible place.branches used.branches then
                copy_at place.path "is handed on beside another use of it in the same call") indexed
          | Borrow _ | Inspect _ -> ()) indexed;
      List.iter (fun (_, use) -> match use with
          | Borrow place -> borrow place
          | Inspect place -> inspect place
          | Consume _ -> ()) indexed;
      List.iter (fun uses ->
          consume (List.filter_map (function _, Consume place -> Some place | _, (Borrow _ | Inspect _) -> None) uses))
        operands in
    (* A known closure handed to code that may call it again makes the copies
       its body would make then. *)
    let rec release value =
      (match value.code with
       | Some (Abstraction (_, _, pending)) -> copies := pending @ !copies
       | Some (Partial (_, values, pending)) -> copies := pending @ !copies; List.iter (fun (_, value) -> release value) values
       | Some (Named _ | Stored _) | None -> ());
      Option.iter (fun (_, fields) -> List.iter release fields) value.fields in
    let consuming value = release value; tagged (fun place -> Consume place) value in
    let borrowing value = release value; tagged (fun place -> Borrow place) value in
    let inlined = ref 0 in
    (* Testing a constructor reads only the place itself, unless the place may
       stand for a part of it. *)
    let testing place = if place.consumable then Inspect place else Borrow place in
    (* A callee's accesses to a parameter, made to the parts of its argument;
       the closures it captures are the caller's to account for. *)
    let replay accesses value = List.concat_map (fun (kind, steps) ->
        let tag, part = navigate {value with captures = []} steps in
        List.map (fun (inner, use) -> tag @ inner, use) (match kind with
          | Consumes -> consuming part
          | Reads -> borrowing part
          | Inspects -> List.map (fun place -> [], testing place) part.places)) accesses in
    (* A linear value with no place yet is a fresh one, which its binder owns;
       so is each such field of a value just built, at the field's steps
       from the binding, so that a use of it after the value is handed on
       is seen. *)
    let bound (binding : Functional_ir.binding) value =
      let named = lazy (root binding.name binding.ty) in
      let rec placed steps ty value = match value.fields with
        | Some (constructor, fields) ->
            let types = Option.value ~default:[] (Terms.find_opt constructor constructors) in
            {value with fields = Some (constructor, List.mapi (fun index field -> match List.nth_opt types index with
                 | Some field_ty -> placed (steps @ [Field (constructor, index)]) field_ty field
                 | None -> field) fields)}
        | None when value.places = [] && linear ty ->
            {value with places = [{path = {root = Lazy.force named; steps}; consumable = true; branches = []}]}
        | None -> value in
      placed [] binding.ty value in
    let temporary name ty = {path = {root = root name ty; steps = []}; consumable = false; branches = []} in
    (* A field of a matched value whose fields were not seen built: a
       closure of a field of function type is read from it. *)
    let unseen constructor index ty = if function_type ty then {fresh with code = Some (Stored (constructor, index))}
      else fresh in
    let rec eval env (expression : Functional_ir.expression) =
      Search_control.step control;
      match expression.node with
      | Local binding -> Option.value ~default:fresh (Ids.find_opt binding.id env)
      | Global constant when function_type expression.ty && Terms.mem constant !summaries ->
          {fresh with code = Some (Named constant)}
      | Global _ | Erased _ -> fresh
      | Lambda _ -> closure env expression
      | Apply _ ->
          let head, arguments = spine [] expression in
          (match matched head arguments with
           | Some eliminated -> eliminate env eliminated expression.ty
           | None ->
               let typed = List.map (fun (argument : Functional_ir.expression) -> argument.ty, argument) arguments in
               call env head typed expression.ty)
      | Operation (operation, operands) -> operate env operation operands expression.ty
      | Represent (_, value) -> eval env value
      | Restrict restriction -> eval env restriction.value
      | Measure measurement -> ignore (eval env measurement.dictionary); fresh
      | Present presentation -> ignore (eval env presentation.computed); fresh
      | Let definition ->
          (* A known closure is accounted where it is called or handed on. *)
          let value = eval env definition.bound in
          let value = if Option.is_some value.code then value else escape value in
          eval (Ids.add definition.binding.id (bound definition.binding value) env) definition.within
      | Observe call ->
          (* The observed field may keep its indices. *)
          let observed = eval env call.observed in
          let indices = List.map (eval env) call.indices in
          frame (borrowing observed :: List.map consuming indices);
          if linear expression.ty then {fresh with places = [temporary "an observation" expression.ty]} else fresh
      | Construct _ ->
          (* A lazy layer holds what its fields capture. *)
          let value = closure env expression in
          frame [consuming value]; fresh
      | Match matching -> select env matching
    (* A closure that may outlive the place it is bound or stored in holds
       its captures from then on. *)
    and escape value = if value.captures = [] then value else (frame [consuming {fresh with captures = value.captures}];
                                                             {value with captures = []})
    (* A value built by a constructor, which a merge of branches hands on. *)
    and settled value = if Option.is_none value.fields then value else (frame [consuming value]; fresh)
    and closure env (expression : Functional_ir.expression) =
      let captured = Id_set.fold (fun id found -> match Ids.find_opt id env with
          | Some value -> occupied value @ found
          | None -> found) (free expression) [] in
      (* A captured closure may be called by this one at any time. *)
      let inner = Id_set.fold (fun id inner -> match Ids.find_opt id env with
          | Some value -> release value; Ids.add id (freeze value) inner
          | None -> inner) (free expression) env in
      let saved = !consumed and made = !copies in
      consumed := [];
      copies := [];
      (match expression.node with
       | Construct fields -> List.iter (fun (field : Functional_ir.codata_field) ->
           let inner = List.fold_left (fun inner (index : Functional_ir.binding) ->
               Ids.add index.id (bound index fresh) inner) inner field.arguments in
           let result = eval inner field.result in
           frame [consuming result]; consumed := []) fields
       | Local _ | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _
       | Observe _ | Measure _ | Present _ | Erased _ ->
           let parameters, body = leading [] expression in
           let inner = List.fold_left (fun inner (binding : Functional_ir.binding) ->
               Ids.add binding.id (bound binding fresh) inner) inner parameters in
           (* A closure of known code that this one returns, as each layer
              of a curried abstraction over a pattern does, reads what it
              holds of this one's captures, which no call of this one
              consumes; what its own calls do is in its own copies, which
              handing it on releases. *)
           let result = eval inner body in
           let shared place = not place.consumable
                              && List.exists (fun (held : place) -> held.path.root = place.path.root) captured in
           let read, handed = if known result then List.partition shared result.captures else [], result.captures in
           frame [borrowing {fresh with captures = read}];
           frame [consuming {result with captures = handed}]);
      consumed := saved;
      let pending = !copies in
      copies := made;
      match expression.node with
      | Construct _ -> copies := pending @ !copies; {fresh with captures = captured}
      | Local _ | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _
      | Observe _ | Measure _ | Present _ | Erased _ -> {fresh with captures = captured; code = Some (Abstraction (env, expression, pending))}
    (* A call of a closure whose code is known is analysed as its body, at
       the arguments, with what it captures as it is now. *)
    and invoke invoked values ty =
      match[@warning "-4"] invoked.code with
      | Some (Named constant) -> apply constant values ty
      | Some (Stored (constructor, index)) when not (read constructor index).opened ->
          (* The call does to each argument what a closure stored in the
             field may. It hands on what an argument captures, unless the
             argument is a function that every such closure only invokes
             while it runs, which reads it. *)
          let flow = read constructor index in
          frame (borrowing invoked :: List.mapi (fun position (argument, value) ->
              if position >= flow.arity then consuming value
              else
                let accesses = Option.value ~default:[] (Ids.find_opt position flow.calls) in
                let captures = {fresh with captures = value.captures} in
                replay accesses value
                @ (if function_type argument && not (owned accesses) then borrowing captures else consuming captures))
              values);
          fresh
      | Some (Abstraction (env, abstraction, _)) when !inlined < inlining ->
          inline (fun () ->
              let parameters, body = leading [] abstraction in
              let count = List.length parameters in
              if List.length values < count then
                (frame (borrowing invoked :: List.map (fun (_, value) -> consuming value) values); fresh)
              else
                let now = List.filteri (fun index _ -> index < count) values
                and later = List.filteri (fun index _ -> index >= count) values in
                let env = List.fold_left2 (fun env (binding : Functional_ir.binding) (_, value) ->
                    Ids.add binding.id (bound binding value) env) env parameters now in
                let result = eval env body in
                if later = [] then result else invoke result later ty)
      | Some (Partial (constant, captured, _)) when !inlined < inlining ->
          inline (fun () -> apply constant (captured @ values) ty)
      | _ -> frame (borrowing invoked :: List.map (fun (_, value) -> consuming value) values); fresh
    and inline analysis =
      incr inlined;
      let result = analysis () in
      decr inlined;
      result
    (* The fields of function type of a value a constructor builds widen
       their flows by what the closures given them do to their arguments. *)
    and store constructor typed =
      List.iteri (fun index (ty, value) ->
          let field = lazy (flow constructor index) in
          if function_type ty && not (Lazy.force field).opened then begin
            let field = Lazy.force field in
            let arguments = fst (domains ty) in
            let arity = List.length arguments in
            (* A definition's accesses, past the arguments a partial
               application of it already has; its result takes the rest. A
               function it may keep or hand on is consumed whole. *)
            let summarised constant offset = match Terms.find_opt constant !summaries with
              | Some summary when not summary.outside ->
                  summary.readers <- Id_set.add !reading summary.readers;
                  widen field arity (List.concat (List.mapi (fun position argument ->
                      let index = offset + position in
                      if index < summary.arity then
                        List.map (fun access -> position, access) summary.accesses.(index)
                        @ (if function_type argument && not summary.sync.(index) then [position, (Consumes, [])] else [])
                      else [position, (Consumes, [])]) arguments))
              | Some _ | None -> open_flow field in
            match value.code with
            | Some (Stored (source, position)) -> join field (read source position)
            | Some (Named constant) -> summarised constant 0
            | Some (Partial (constant, captured, _)) -> summarised constant (List.length captured)
            | Some (Abstraction (env, abstraction, _)) ->
                (* An abstraction is probed where the analysis of its own
                   definition, not inlined nor itself probed, stores it;
                   every store is met there too. *)
                if !inlined = 0 && !probes = [] then widen field arity (probe env abstraction ty)
            | None -> open_flow field
          end) typed
    (* What an abstraction stored in a field does to its arguments, analysed
       with fresh ones and with what it captures frozen, as for a closure
       that may be called again; the account of the definition storing it
       is left as it was. *)
    and probe env abstraction ty =
      let arguments, result = domains ty in
      let roots = Hashtbl.create 8 and found = ref Ids.empty in
      let saved_consumed = !consumed and saved_copies = !copies and saved_wanted = !wanted
      and saved_taken = !taken and saved_inlined = !inlined in
      consumed := [];
      taken := [];
      inlined := 0;
      probes := (roots, found) :: !probes;
      (* A function argument captures a place of its own, which the closure
         reads when it only invokes the function while it runs and consumes
         when it may keep it. *)
      let values = List.mapi (fun position argument ->
          let place () =
            let id = root "an argument" argument in
            Hashtbl.replace roots id position;
            {path = {root = id; steps = []}; consumable = true; branches = []} in
          argument, if function_type argument then {fresh with captures = [place ()]}
            else if linear argument then {fresh with places = [place ()]} else fresh) arguments in
      let closure = {fresh with code = Some (Abstraction (Ids.map freeze env, abstraction, []))} in
      frame [consuming (invoke closure values result)];
      probes := Internal_error.tail !probes;
      consumed := saved_consumed;
      copies := saved_copies;
      wanted := saved_wanted;
      taken := saved_taken;
      inlined := saved_inlined;
      Ids.fold (fun position accesses calls -> List.map (fun access -> position, access) accesses @ calls) !found []
    and call env (head : Functional_ir.expression) arguments ty =
      let evaluated () = List.map (fun (ty, argument) -> ty, eval env argument) arguments in
      match head.node with
      | Global constant -> apply constant (evaluated ()) ty
      | Lambda _ ->
          (* An abstraction applied at once runs now. *)
          let applied = closure env head in
          invoke applied (evaluated ()) ty
      | Local _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
      | Present _ | Construct _ | Erased _ ->
          let invoked = eval env head in
          invoke invoked (evaluated ()) ty
    and apply constant typed ty =
      let values = List.map snd typed in
      let callee = Option.map (fun (summary : summary) ->
          summary.readers <- Id_set.add !reading summary.readers;
          constant, summary) (Terms.find_opt constant !summaries) in
      match callee with
      | None when Terms.mem constant constructors ->
          if List.length values < List.length (Terms.find constant constructors) then begin
            (* Each call of a partial application builds a value holding
               what it captures. *)
            if List.exists (fun value -> occupied value <> []) values then
              copy ~holds:(List.concat_map captured values) "a partial application" ty
                "puts what it captures into the value each call builds";
            {fresh with captures = List.concat_map occupied values}
          end
          else begin
            store constant typed;
            if linear ty && not (is_array ty) then begin
              (* Built, its fields are handed on only with it. A closure
                 stored in a field may be called later through the field,
                 from anywhere, so it holds what it captures from now on and
                 makes the copies a closure called again makes, as one that
                 escapes does. *)
              let stored = List.filter (fun (field_ty, _) -> function_type field_ty) typed in
              frame (List.map (fun (_, value) -> consuming value) stored);
              {fresh with fields = Some (constant, List.map (fun (field_ty, value) ->
                   if function_type field_ty then fresh else value) typed)}
            end
            else (frame (List.map consuming values); fresh)
          end
      | None | Some (_, {outside = true; _}) ->
          (* External code only reads its arguments, but may return them. *)
          List.iter (fun (argument, value) -> if calls_back [] argument then
                        (* It may be called with any value of its parameters' types. *)
                        copy ~holds:(captured value @ List.map (fun domain -> domain, None) (fst (domains argument)))
                          "a function" argument "is passed to external code, which may call it with a value it shares")
            typed;
          frame (List.map borrowing values);
          if linear ty then
            {fresh with places = temporary "an external result" ty ::
                                 List.concat_map (fun value -> List.map frozen (occupied value)) values}
          else fresh
      | Some (_, summary) when !inlined < inlining && List.length values >= summary.arity
                               && List.exists known values && Terms.mem constant nonrecursive ->
          (* A known closure passed to a nonrecursive definition is called
             where the definition's body calls it. *)
          incr inlined;
          let definition : Functional_program.definition = Terms.find constant nonrecursive in
          let parameters, body = leading definition.code.parameters definition.code.body in
          let now = List.filteri (fun index _ -> index < summary.arity) typed
          and later = List.filteri (fun index _ -> index >= summary.arity) typed in
          let env = List.fold_left2 (fun env (binding : Functional_ir.binding) (_, value) ->
              Ids.add binding.id (bound binding value) env) Ids.empty parameters now in
          let result = eval env body in
          decr inlined;
          if later = [] then result else invoke result later ty
      | Some (_, summary) ->
          let supplied = List.length values in
          let uses ?(handed = []) values = List.mapi (fun index value ->
              if index >= summary.arity then consuming value else
                (* What the result holds is handed on with the result,
                   including what a whole argument captures. *)
                let holds steps = List.exists (fun (held, part) -> held = index && List.equal same_step part steps) handed in
                let accesses = List.filter (fun (kind, steps) -> not (kind = Consumes && holds steps))
                    summary.accesses.(index) in
                let captures = {fresh with captures = if holds [] then [] else value.captures} in
                replay accesses value @ (if summary.sync.(index) then borrowing captures else consuming captures)) values in
          (match[@warning "-4"] summary.shape with
           | Some shape when supplied = summary.arity ->
               (* The result holds the parts of the arguments it rearranges. *)
               frame (uses ~handed:(handed shape) values);
               let rec result = function
                 | Part (index, steps) -> snd (navigate (Internal_error.nth values index) steps)
                 | Built (constructor, shapes) -> {fresh with fields = Some (constructor, List.map result shapes)}
                 | Field_closure (constructor, index) -> {fresh with code = Some (Stored (constructor, index))}
                 | Other -> fresh in
               (* A part holding no array, such as a count, occupies no place;
                  a whole closure keeps what it captures. *)
               let value = result shape in
               if linear ty then value else {fresh with captures = value.captures; code = value.code}
           | Some (Field_closure (constructor, index)) when supplied > summary.arity ->
               (* A selector's field closure, called at once. *)
               frame (uses (List.filteri (fun position _ -> position < summary.arity) values));
               invoke {fresh with code = Some (Stored (constructor, index))}
                 (List.filteri (fun position _ -> position >= summary.arity) typed) ty
           | _ when supplied < summary.arity ->
               (* Each call of a partial application passes what it captures
                  again, so it may only read it, unless it is called once
                  where its code is known. *)
               let pending = List.concat (List.mapi (fun index value ->
                   if owned summary.accesses.(index) && occupied value <> [] then
                     [{constant = code.source; value = "a partial application"; ty;
                       reason = "hands on what it captures at each call"; holds = captured value}]
                   else []) values) in
               {fresh with captures = List.concat_map occupied values; code = Some (Partial (constant, typed, pending))}
           | _ -> frame (uses values); fresh)
    and operate env operation operands ty =
      let values = List.map (eval env) operands in
      match Functional_operation.array operation, values with
      | None, [test; list] when scan operation ->
          (* A scan reads its test and list, and hands each entry it tests
             to the test, which may keep it. *)
          frame [borrowing test; borrowing list];
          (match operands with
           | [_; (scanned : Functional_ir.expression)] ->
               Option.iter (fun entry -> if linear entry then
                   copy "a list entry" entry "is handed by a scan to its test, which may keep it")
                 (element scanned.ty)
           | _ -> ());
          fresh
      | None, _ ->
          (* Any other operation only reads its operands, but may return one. *)
          frame (List.map borrowing values);
          if linear ty then
            {fresh with places = temporary "an operation's result" ty ::
                                 List.concat_map (fun value -> List.map frozen (occupied value)) values}
          else fresh
      | Some array_operation, _ ->
          let entry = element (Array_operation.array array_operation) in
          let entry_linear = match entry with Some entry -> linear entry | None -> true in
          let entry_type = Option.value ~default:(Array_operation.array array_operation) entry in
          match[@warning "-4"] Array_operation.kind array_operation, values with
          | Index, [array; index] ->
              frame [borrowing array; borrowing index];
              if entry_linear && linear ty then
                {fresh with places = temporary "an array entry" ty :: List.map (fun place -> frozen (extend Entry place)) array.places}
              else fresh
          | Length, [array] -> frame [borrowing array]; fresh
          | Update, [array; index; entry] -> frame [consuming array; borrowing index; consuming entry]; fresh
          | Push, [array; entry] -> frame [consuming array; consuming entry]; fresh
          | Make, [size; entry] ->
              frame [borrowing size; consuming entry];
              if entry_linear then copy "an array entry" entry_type "is repeated by make, which shares it between entries";
              fresh
          | Fold, [combine; initial; array] ->
              frame [borrowing combine; consuming initial; borrowing array];
              if entry_linear then copy "an array entry" entry_type "is handed by fold to its combiner, which may keep it";
              fresh
          | _ -> frame (List.map consuming values); fresh
    (* A matched value with no place yet is a fresh one, which the match
       owns. *)
    and matched_value scrutinee ty =
      if scrutinee.places = [] && Option.is_none scrutinee.fields && linear ty then
        {scrutinee with places = [{path = {root = root "a matched value" ty; steps = []};
                                   consumable = true; branches = []}]}
      else scrutinee
    (* The branches of one match, each run from the account before it.
       Branches merge into one value, which holds no fields apart, and each
       place it occupies is one its branch produced. Each branch's account
       extends the one it started from, which every branch shares, so the
       merge keeps that one once. *)
    and alternatives runs =
      let before = !consumed and outer = !taken and single = List.compare_length_with runs 1 = 0 in
      let identity = !matches in
      incr matches;
      let results = List.mapi (fun position run ->
          consumed := before;
          if not single then taken := (identity, position) :: outer;
          let result = run () in
          let result = if single then result else
              let mark place = {place with branches = (identity, position) :: place.branches} in
              let result = settled result in
              release result;
              {result with places = List.map mark result.places; captures = List.map mark result.captures; code = None} in
          result, !consumed) runs in
      taken := outer;
      let rec added consumed = if consumed == before then [] else match consumed with
        | entry :: rest -> entry :: added rest
        | [] -> [] in
      consumed := List.concat_map (fun (_, consumed) -> added consumed) results @ before;
      match results with
      | [result, _] -> result
      | _ -> {fresh with places = List.concat_map (fun (result, _) -> result.places) results;
                         captures = List.concat_map (fun (result, _) -> result.captures) results}
    (* A saturated eliminator call that the target emits as a match is that
       match: the scrutinee is tested first, and each handler runs only in
       its own branch, applied to the fields of its constructor, which are
       the parts of the scrutinee as a match's fields are. *)
    and eliminate env (eliminated : eliminated) ty =
      let scrutinee = eval env eliminated.scrutinee in
      frame [List.map (fun place -> [], testing place) scrutinee.places];
      let scrutinee = matched_value scrutinee eliminated.scrutinee.ty in
      let fields position = match eliminated.constructors with
        | None -> if position = 0 then [] else [eliminated.scrutinee.ty, fresh]
        | Some constructors ->
            let (constructor : Functional_ir.constructor) = Internal_error.nth constructors position in
            List.mapi (fun index field_ty -> field_ty, match scrutinee.fields with
                | Some (built, values) ->
                    if term_equal built constructor.constant && index < List.length values
                    then Internal_error.nth values index else fresh
                | None when not (linear field_ty) -> unseen constructor.constant index field_ty
                | None -> {fresh with places = List.map (fun place ->
                    extend (Field (constructor.constant, index)) place) scrutinee.places}) constructor.fields in
      (* A handler's leading abstractions take its fields; any it does not
         open is applied to the rest. *)
      let rec opened env values (handler : Functional_ir.expression) = match[@warning "-4"] values, handler.node with
        | [], _ -> eval env handler
        | (_, value) :: rest, Lambda (binding, body) -> opened (Ids.add binding.id (bound binding value) env) rest body
        | _ :: _, _ -> invoke (eval env handler) values ty in
      alternatives (List.mapi (fun position handler () -> opened env (fields position) handler) eliminated.handlers)
    and select env (matching : Functional_ir.matching) =
      let entries = is_array matching.scrutinee.ty and observed = Option.is_some matching.view in
      (* A view's fields are observations, never a built value's own. *)
      let scrutinee = eval env matching.scrutinee in
      let scrutinee = if observed then settled scrutinee else scrutinee in
      frame [List.map (fun place -> [], testing place) scrutinee.places];
      let scrutinee = matched_value scrutinee matching.scrutinee.ty in
      alternatives (List.map (fun (branch : Functional_ir.branch) () ->
          let env, _ = List.fold_left (fun (env, position) (field : Functional_ir.binding) ->
              let value = match scrutinee.fields with
                | Some (constructor, fields) ->
                    (* A built value's own branch is known; no other runs. *)
                    if term_equal constructor branch.constructor && position < List.length fields
                    then Internal_error.nth fields position else fresh
                | None when not (linear field.ty) ->
                    if observed || entries then fresh else unseen branch.constructor position field.ty
                | None when entries -> {fresh with places = List.map (fun place -> frozen (extend Entry place)) scrutinee.places}
                | None -> {fresh with places = List.map (fun place ->
                    let part = extend (Field (branch.constructor, position)) place in
                    if observed then frozen part else part) scrutinee.places} in
              Ids.add field.id (bound field value) env, position + 1) (env, 0) branch.fields in
          eval env branch.body) matching.branches) in
    let parameters, body = leading code.parameters code.body in
    let env, _ = List.fold_left (fun (env, index) (binding : Functional_ir.binding) ->
        let value = if function_type binding.ty || not (linear binding.ty) then fresh
          else {fresh with places = [{path = {root = root ~parameter:index binding.name binding.ty; steps = []};
                                      consumable = true; branches = []}]} in
        Ids.add binding.id value env, index + 1) (Ids.empty, 0) parameters in
    let result = eval env body in
    let rec described value = match value.fields with
      | Some (constructor, fields) -> Built (constructor, List.map described fields)
      | None -> match[@warning "-4"] value.places, value.captures, value.code with
        | [{path; consumable = true; branches = []}], [], _ when Hashtbl.mem parameter_roots path.root ->
            Part (Hashtbl.find parameter_roots path.root, path.steps)
        | [], [], Some (Stored (constructor, index)) -> Field_closure (constructor, index)
        | _ -> Other in
    frame [consuming result];
    !wanted, List.rev !copies, (match[@warning "-4"] described result with Other -> None | shape -> Some shape) in
  (* What a nonrecursive result holds depends only on what its callees'
     results hold, so one pass in the program's order finds it. *)
  Array.iteri (fun position (definition : Functional_program.definition) ->
      let summary = Terms.find definition.code.source !summaries in
      if Option.is_none definition.recursion && Option.is_none definition.corecursion && not summary.outside then begin
        reading := position;
        let _, _, shape = analyse_definition definition in
        summary.shape <- shape
      end) order;
  (* The summaries and the flows grow together until neither does. Each
     definition is analysed once more, and then again only when a summary
     or a flow that it read has grown since, so each one's copy sites are
     those of its last analysis. *)
  let latest = Array.make (Array.length order) [] in
  let rec settle position =
    if position < Array.length order then begin
      if dirty.(position) then begin
        dirty.(position) <- false;
        reading := position;
        let definition = order.(position) in
        let wanted, copies, _ = analyse_definition definition in
        latest.(position) <- copies;
        let summary = Terms.find definition.code.source !summaries in
        let changed = List.fold_left (fun changed (index, access) -> match record summary.accesses.(index) access with
            | Some accesses -> summary.accesses.(index) <- accesses; true
            | None -> changed) false wanted in
        if changed then reread summary.readers
      end;
      settle (position + 1)
    end
    else if Array.exists Fun.id dirty then settle 0 in
  settle 0;
  (* Both of two uses that conflict see the conflict; it is one site. *)
  let copies = List.fold_left (fun found (copy : copy) ->
      if List.exists (fun (other : copy) -> term_equal other.constant copy.constant && other.value = copy.value
                                            && other.reason = copy.reason) found then found
      else copy :: found) [] (List.concat (Array.to_list latest))
               |> List.rev in
  (* The classes of the arrays the program holds. An array lies at a
     position: a parameter or the result of a definition, the value of a
     local or of another expression, or a position that every array of its
     kind shares ([shared]). The positions an array moves between, by a
     binding, a call, a constructor or a match, an update or a push, are
     one class. A call joins its arguments and result as its definition's
     body joins that definition's parameters and result, and joins them to
     the shared positions that body reaches, so the arrays of two callers
     of one definition are one class only where its body makes them one; a
     call of a closure whose code is not known joins its arguments and
     result to those of every closure of its type. Passes over every
     definition join classes until one changes no class of a parameter, a
     result or a shared position, which are what every call reads. *)
  let above = Hashtbl.create 4096 and anchored = Hashtbl.create 1024 and kinds = Hashtbl.create 1024 in
  let count = ref 0 in
  let node () = let id = !count in incr count; id in
  let rec find id = match Hashtbl.find_opt above id with
    | Some next -> let top = find next in if top <> next then Hashtbl.replace above id top; top
    | None -> id in
  let join a b =
    let a = find a and b = find b in
    if a <> b then begin
      Hashtbl.replace above a b;
      if Hashtbl.mem anchored a then Hashtbl.replace anchored b ()
    end in
  let joining a b = match a, b with Some a, Some b -> join a b | _ -> () in
  let persistent ty = let id = node () in Hashtbl.replace kinds id ty; id in
  (* What the latest pass over the definitions found: the type of each
     array it placed at a local or an expression, each flow from a call's
     argument to its definition's parameter and from that definition's
     result to the call's, and the array that each site building an array,
     or updating or pushing onto one, makes. *)
  let typed = Hashtbl.create 4096 and passed = ref [] and returned_to = ref [] in
  let built = Sites.create 256 and updated = Sites.create 256 in
  let local ty = let id = node () in Hashtbl.replace typed id ty; id in
  let positions = ref Shared.empty in
  let at key ty = match Shared.find_opt key !positions with
    | Some id -> id
    | None ->
        let id = persistent ty in
        Hashtbl.replace anchored id ();
        positions := Shared.add key id !positions;
        id in
  let positioned key ty = if is_array ty then Some (at key ty) else None in
  let slots = List.fold_left (fun found (definition : Functional_program.definition) ->
      let parameters, body = leading definition.code.parameters definition.code.body in
      let slot ty = if is_array ty then Some (persistent ty) else None in
      Terms.add definition.code.source
        (Array.of_list (List.map (fun (binding : Functional_ir.binding) -> slot binding.ty) parameters),
         slot body.ty, body.ty) found) Terms.empty definitions in
  (* The types whose arrays are entries of arrays, which no class of them
     owns. *)
  let entries = ref [] in
  let entry_of ty = match element (presented ty) with
    | Some entry when linear entry -> entries := entry :: !entries
    | Some _ | None -> () in
  (* A call of a closure of a function type with these arguments: each
     joins the argument of its layer, and the result the result of the
     last. *)
  let rec through ty actuals result = match[@warning "-4"] actuals, ty with
    | actual :: rest, Type_application (_, [domain; codomain], _) when function_type ty ->
        joining actual (positioned (Argument ty) domain);
        if rest = [] then joining result (positioned (Result ty) codomain) else through codomain rest result
    | _ -> () in
  (* The arguments of the first layers of a closure, and the result of the
     last of them. *)
  let rec layers ty count = match ty with
    | Type_application (_, [domain; codomain], _) when count > 0 && function_type ty ->
        let argument = positioned (Argument ty) domain in
        if count = 1 then [argument], positioned (Result ty) codomain
        else let rest, result = layers codomain (count - 1) in argument :: rest, result
    | Type_variable _ | Type_application _ -> [], None in
  (* A call of a definition: its arguments and result join as its
     parameters and result are joined, and each joins the shared positions
     those reach. *)
  let summon constant actuals result = match Terms.find_opt constant slots with
    | None -> ()
    | Some (parameters, returned, _) ->
        (match returned, result with
         | Some slot, Some result -> returned_to := (slot, result) :: !returned_to
         | _ -> ());
        List.iteri (fun index actual -> match actual with
            | Some actual when index < Array.length parameters ->
                Option.iter (fun slot -> passed := (actual, slot) :: !passed) parameters.(index)
            | Some _ | None -> ()) actuals;
        let met = List.filter_map (fun (slot, actual) -> match slot, actual with
            | Some slot, Some actual -> Some (find slot, actual)
            | _ -> None)
            ((returned, result) :: List.mapi (fun index actual -> parameters.(index), actual)
                                     (List.filteri (fun index _ -> index < Array.length parameters) actuals)) in
        let firsts = Hashtbl.create 4 in
        List.iter (fun (top, actual) ->
            (match Hashtbl.find_opt firsts top with
             | Some other -> join actual other
             | None -> Hashtbl.replace firsts top actual);
            if Hashtbl.mem anchored (find top) then join actual top) met in
  let classify (definition : Functional_program.definition) =
    let parameters, body = leading definition.code.parameters definition.code.body in
    let own, returned, _ = Terms.find definition.code.source slots in
    let fresh ty = if is_array ty then Some (local ty) else None in
    let bound (binding : Functional_ir.binding) value =
      if is_array binding.ty then (match value with Some _ -> value | None -> Some (local binding.ty)) else None in
    (* A polymorphic definition's code may serve instances at other types,
       analysed apart from it: none of its sites is anyone's. *)
    let generic = type_variables (type_of definition.code.source) <> [] in
    let site table (expression : Functional_ir.expression) value =
      if not generic then Option.iter (Sites.replace table expression) value in
    let rec flow env (expression : Functional_ir.expression) =
      Search_control.step control;
      match expression.node with
      | Local binding -> (match Ids.find_opt binding.id env with Some value -> value | None -> fresh expression.ty)
      | Global constant -> applied env constant [] expression.ty
      | Erased _ -> fresh expression.ty
      | Lambda _ -> abstraction env expression.ty expression; None
      | Apply _ ->
          let head, arguments = spine [] expression in
          (match matched head arguments with
           | Some eliminated -> eliminate env eliminated expression.ty
           | None -> call env expression head arguments expression.ty)
      | Operation (operation, operands) -> operate env expression operation operands expression.ty
      | Represent (_, value) -> flow env value
      | Restrict restriction -> flow env restriction.value
      | Measure measurement -> ignore (flow env measurement.dictionary); positioned (Observed expression.ty) expression.ty
      | Present presentation -> ignore (flow env presentation.computed); positioned (Observed expression.ty) expression.ty
      | Let definition ->
          let value = flow env definition.bound in
          flow (Ids.add definition.binding.id (bound definition.binding value) env) definition.within
      | Observe call ->
          ignore (flow env call.observed);
          List.iter (fun index -> ignore (flow env index)) call.indices;
          positioned (Observed expression.ty) expression.ty
      | Construct fields ->
          List.iter (fun (field : Functional_ir.codata_field) ->
              let env = List.fold_left (fun env (index : Functional_ir.binding) ->
                  Ids.add index.id (bound index None) env) env field.arguments in
              joining (flow env field.result) (positioned (Observed field.result.ty) field.result.ty)) fields;
          None
      | Match matching -> select env matching expression.ty
    (* A closure that may be called anywhere: its parameters are the
       arguments of the closures of its type, and its result theirs. *)
    and abstraction env ty (expression : Functional_ir.expression) = match expression.node with
      | Lambda (binding, inner) ->
          let env = Ids.add binding.id (positioned (Argument ty) binding.ty) env in
          (match inner.node with
           | Lambda _ -> abstraction env inner.ty inner
           | Local _ | Global _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
           | Measure _ | Present _ | Construct _ | Erased _ -> joining (flow env inner) (positioned (Result ty) inner.ty))
      | Local _ | Global _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
      | Measure _ | Present _ | Construct _ | Erased _ -> ()
    and call env application (head : Functional_ir.expression) arguments ty = match head.node with
      | Global constant -> applied env ~application constant arguments ty
      | Lambda _ ->
          (* An abstraction applied at once takes its arguments. *)
          let rec opened env (expression : Functional_ir.expression) actuals = match[@warning "-4"] expression.node, actuals with
            | Lambda (binding, inner), actual :: actuals -> opened (Ids.add binding.id (bound binding actual) env) inner actuals
            | _, [] -> flow env expression
            | _, actuals ->
                ignore (flow env expression);
                let result = fresh ty in
                through expression.ty actuals result;
                result in
          opened env head (List.map (flow env) arguments)
      | Local _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
      | Present _ | Construct _ | Erased _ ->
          ignore (flow env head);
          let actuals = List.map (flow env) arguments in
          let result = fresh ty in
          through head.ty actuals result;
          result
    and applied env ?application constant arguments ty =
      let actuals = List.map (flow env) arguments in
      match Terms.find_opt constant constructors, Terms.find_opt constant !summaries with
      | Some fields, _ ->
          (* A constructor's arguments are its fields; those it leaves to
             later come from the closure's arguments. *)
          List.iteri (fun index field ->
              let actual = match List.nth_opt actuals index with
                | Some actual -> actual
                | None -> None in
              joining actual (positioned (Field_of (constant, index)) field)) fields;
          let later, _ = layers ty (List.length fields - List.length actuals) in
          List.iteri (fun position argument ->
              let index = List.length actuals + position in
              joining argument (positioned (Field_of (constant, index)) (Internal_error.nth fields index))) later;
          if is_array ty then begin
            (* The array wrapping a list is built here. *)
            entry_of ty;
            let result = fresh ty in
            Option.iter (fun application -> site built application result) application;
            result
          end
          else None
      | None, Some summary when not summary.outside && Terms.mem constant slots ->
          let now = List.filteri (fun index _ -> index < summary.arity) actuals
          and later = List.filteri (fun index _ -> index >= summary.arity) actuals in
          if List.length now < summary.arity then begin
            (* A partial application, whose later arguments and result are
               those of the closures of its type. *)
            let rest, result = layers ty (summary.arity - List.length now) in
            summon constant (now @ rest) result;
            None
          end
          else begin
            let _, _, returns = Terms.find constant slots in
            let result = if later = [] then fresh ty else None in
            summon constant now result;
            if later = [] then result
            else (let final = fresh ty in through returns later final; final)
          end
      | None, _ ->
          (* External code only reads its arguments, but may return them. *)
          let result = fresh ty in
          List.iter (fun actual -> joining actual result) actuals;
          result
    and operate env expression operation operands ty =
      let values = List.map (flow env) operands in
      match Functional_operation.array operation with
      | None ->
          (* Any other operation may return its operands. *)
          let result = fresh ty in
          List.iter (fun value -> joining value result) values;
          result
      | Some array_operation ->
          entry_of (Array_operation.array array_operation);
          let result = fresh ty in
          (match[@warning "-4"] Array_operation.kind array_operation, values, operands with
           | (Update | Push), array :: _, _ -> joining array result; site updated expression result
           | Make, _, _ -> site built expression result
           | Fold, [_; initial; _], (combine : Functional_ir.expression) :: _ ->
               joining initial result;
               through combine.ty [initial; None] result
           | _ -> ());
          result
    and eliminate env (eliminated : eliminated) ty =
      ignore (flow env eliminated.scrutinee);
      if is_array eliminated.scrutinee.ty then entry_of eliminated.scrutinee.ty;
      let result = fresh ty in
      List.iteri (fun position handler ->
          let fields = match eliminated.constructors with
            | None -> if position = 0 then [] else [None]
            | Some constructors ->
                let (constructor : Functional_ir.constructor) = Internal_error.nth constructors position in
                List.mapi (fun index field -> positioned (Field_of (constructor.constant, index)) field) constructor.fields in
          (* A handler's leading abstractions take its fields; any it does
             not open is applied to the rest. *)
          let rec opened env fields (handler : Functional_ir.expression) = match[@warning "-4"] fields, handler.node with
            | [], _ -> flow env handler
            | field :: rest, Lambda (binding, body) -> opened (Ids.add binding.id (bound binding field) env) rest body
            | _ :: _, _ ->
                ignore (flow env handler);
                let value = fresh ty in
                through handler.ty fields value;
                value in
          joining (opened env fields handler) result) eliminated.handlers;
      result
    and select env (matching : Functional_ir.matching) ty =
      ignore (flow env matching.scrutinee);
      let observed = Option.is_some matching.view and arrayed = is_array matching.scrutinee.ty in
      if arrayed then entry_of matching.scrutinee.ty;
      let result = fresh ty in
      List.iter (fun (branch : Functional_ir.branch) ->
          let env, _ = List.fold_left (fun (env, position) (field : Functional_ir.binding) ->
              let value = if observed then positioned (Observed field.ty) field.ty
                else if arrayed then fresh field.ty
                else positioned (Field_of (branch.constructor, position)) field.ty in
              Ids.add field.id value env, position + 1) (env, 0) branch.fields in
          joining (flow env branch.body) result) matching.branches;
      result in
    let env, _ = List.fold_left (fun (env, index) (binding : Functional_ir.binding) ->
        Ids.add binding.id own.(index) env, index + 1) (Ids.empty, 0) parameters in
    joining (flow env body) returned in
  (* Each persistent position's class, by its first member, and whether it
     holds a shared position. *)
  let signature () =
    let least = Hashtbl.create 1024 in
    Hashtbl.iter (fun id _ -> let top = find id in match Hashtbl.find_opt least top with
        | Some first when first <= id -> ()
        | Some _ | None -> Hashtbl.replace least top id) kinds;
    List.sort compare (Hashtbl.fold (fun id _ found ->
        let top = find id in (id, Hashtbl.find least top, Hashtbl.mem anchored top) :: found) kinds []) in
  (* Each pass places the definitions' locals and expressions afresh, so
     what it finds replaces what the one before it found. *)
  let rec settle_classes previous =
    Hashtbl.reset typed; passed := []; returned_to := []; Sites.reset built; Sites.reset updated;
    List.iter (fun (definition : Functional_program.definition) ->
        if not (external_ definition.code.source) then classify definition) definitions;
    let current = signature () in
    if current <> previous then settle_classes current in
  settle_classes [];
  (* A class is not owned when a copy site holds one of its arrays, or one
     is an entry of an array. A copied value holds the arrays at its field
     when it is one, and otherwise every array of its type: those of its
     own type for an array, wherever the program places one, and those of
     its constructors' fields and of the datatypes in them. *)
  let held = Hashtbl.create 64 in
  let demote id = Hashtbl.replace held (find id) () in
  let index found table = Hashtbl.fold (fun id kind found ->
      Types.update (presented kind) (fun ids -> Some (id :: Option.value ~default:[] ids)) found) table found in
  let placed = index (index Types.empty kinds) typed in
  let rec demote_type seen ty =
    let ty = presented ty in
    if not (List.exists (type_equal ty) seen) && linear ty then begin
      let seen = ty :: seen in
      if is_array ty then begin
        List.iter demote (Option.value ~default:[] (Types.find_opt ty placed));
        Option.iter (demote_type seen) (element ty)
      end
      else match[@warning "-4"] Types.find_opt ty datatypes, ty with
        | Some constructors, _ -> List.iter (fun (constructor : Functional_ir.constructor) ->
            List.iteri (fun index field ->
                if is_array field then Option.iter demote (Shared.find_opt (Field_of (constructor.constant, index)) !positions)
                else demote_type seen field) constructor.fields) constructors
        | None, Type_application (_, arguments, _) -> List.iter (demote_type seen) arguments
        | None, _ -> ()
    end in
  List.iter (fun (copy : copy) -> List.iter (fun (ty, field) -> match field with
      | Some (constructor, index) when is_array ty ->
          Option.iter demote (Shared.find_opt (Field_of (constructor, index)) !positions)
      | Some _ | None -> demote_type [] ty) copy.holds) (List.concat (Array.to_list latest));
  List.iter (demote_type []) !entries;
  (* A call joins only what its definition's body joins, so an array still
     moves between classes: from an argument's class to its parameter's,
     and from a definition's result to its call's. An array of an owned
     class must never reach a place a copy site holds. So a class is also
     demoted when it passes its arrays to a parameter whose class is, and
     is not owned when its definition returns its arrays to a class that is
     demoted or not owned. A class claims the arrays reaching it, copying
     one it was not given as its own, when it is owned and no demoted class
     passes or returns arrays to it, directly or through others: a demoted
     class may hand it one shared array again and again. *)
  let reached edges start =
    let graph = Hashtbl.create 1024 in
    List.iter (fun (source, target) -> Hashtbl.add graph (find source) (find target)) edges;
    let seen = Hashtbl.create 1024 and pending = Stack.create () in
    List.iter (fun id -> Stack.push (find id) pending) start;
    while not (Stack.is_empty pending) do
      let id = Stack.pop pending in
      if not (Hashtbl.mem seen id) then begin
        Hashtbl.replace seen id ();
        List.iter (fun next -> Stack.push next pending) (Hashtbl.find_all graph id)
      end
    done;
    seen in
  let backwards = List.map (fun (source, target) -> target, source) in
  let members table = Hashtbl.fold (fun id () found -> id :: found) table [] in
  let demoted = reached (backwards !passed) (members held) in
  let unowned = reached (backwards !returned_to) (members demoted) in
  let supplied = reached (!passed @ !returned_to) (members demoted) in
  (* Each owned class holding a constructor's field, named by the first of
     them in the program's order, with how many others it holds. *)
  let fields = Shared.fold (fun key id found -> match key with
      | Field_of (constructor, index) -> (id, constructor, index) :: found
      | Argument _ | Result _ | Observed _ -> found) !positions [] |> List.sort (fun (a, _, _) (b, _, _) -> Int.compare a b) in
  let owned_classes = List.fold_left (fun found (id, constructor, index) ->
      let top = find id in
      if Hashtbl.mem unowned top then found
      else match List.assoc_opt top found with
        | Some (first, others) -> (top, (first, others + 1)) :: List.remove_assoc top found
        | None -> (top, ((constructor, index), 0)) :: found) [] fields
              |> List.rev_map (fun (_, ((constructor, index), others)) ->
                  Printf.sprintf "%s field %d%s" (Symbol_reference.name constructor) index
                    (if others = 0 then "" else Printf.sprintf ", with %d other constructor fields" others)) in
  (* Whether a value holding an array may reach the program from the
     caller of a root through a value of a type: as what a callback the
     caller passes returns, or as an argument with which the caller calls a
     closure the program hands it. A value the caller passes directly is a
     root's parameter, which the entry copies instead. *)
  let rec inward seen ty =
    Search_control.step control;
    let ty = presented ty in
    match ty with
    | Type_application (symbol, [domain; codomain], _) when symbol_equal symbol Syntax.function_symbol ->
        outward seen domain || linear codomain || inward seen codomain
    | Type_variable _ | Type_application _ -> within inward seen ty
  and outward seen ty =
    Search_control.step control;
    let ty = presented ty in
    match ty with
    | Type_application (symbol, [domain; codomain], _) when symbol_equal symbol Syntax.function_symbol ->
        linear domain || inward seen domain || outward seen codomain
    | Type_variable _ | Type_application _ -> within outward seen ty
  and within direction seen ty = match ty with
    | Type_application (_, arguments, _) ->
        if List.exists (type_equal ty) seen then false else
        (match Types.find_opt ty datatypes with
         | Some constructors -> List.exists (fun (constructor : Functional_ir.constructor) ->
             List.exists (direction (ty :: seen)) constructor.fields) constructors
         | None -> List.exists (direction (ty :: seen)) arguments)
    | Type_variable _ -> false in
  (* A definition another one calls, or that runs as or for a shared
     instance, may be entered other than from its caller. *)
  let shared = List.fold_left (fun found (instance, generic) -> Terms.add instance () (Terms.add generic () found))
      Terms.empty (Functional_program.shared_instances ~control program) in
  let rec referenced found (expression : Functional_ir.expression) =
    Search_control.step control;
    let found = match[@warning "-4"] expression.node with
      | Global constant -> Terms.add constant () found
      | _ -> found in
    List.fold_left referenced found (Functional_ir.children expression) in
  let called = List.fold_left (fun found (definition : Functional_program.definition) ->
      referenced found definition.code.body) shared definitions in
  (* A root's caller keeps what it passes: the root's entry copies each value
     holding an array that the root consumes. It can when the value is an
     array whose entries hold none and nothing else enters the root. *)
  let boundaries = List.map (fun root ->
      match Terms.find_opt root !summaries,
            List.find_opt (fun (definition : Functional_program.definition) ->
                term_equal definition.code.source root) definitions with
      | Some summary, Some definition ->
          let parameters, body = leading definition.code.parameters definition.code.body in
          let consumed = List.concat (List.mapi (fun index (binding : Functional_ir.binding) ->
              if owned summary.accesses.(index) && not (function_type binding.ty) && linear binding.ty
              then [index, binding] else []) parameters) in
          let copied (_, (binding : Functional_ir.binding)) = is_array binding.ty
            && Option.fold ~none:false ~some:(fun entry -> not (linear entry)) (element (presented binding.ty)) in
          let names bindings = String.concat ", " (List.map (fun (_, (binding : Functional_ir.binding)) -> binding.name) bindings) in
          let name = Symbol_reference.name root in
          let received = List.exists (fun (binding : Functional_ir.binding) -> inward [] binding.ty) parameters
                         || outward [] body.ty in
          let obstacle =
            if received then
              Some (name ^ " may receive a value holding an array from its caller other than as a parameter, \
                            through what a callback returns or an argument of a closure it returns")
            else match List.filter (fun parameter -> not (copied parameter)) consumed with
              | _ :: _ as kept -> Some (name ^ " consumes " ^ names kept ^ " from its caller, which its entry cannot copy \
                                                entry by entry")
              | [] when consumed <> [] && Terms.mem root called ->
                  Some (name ^ " consumes " ^ names consumed ^ " from its caller, but the program enters it too")
              | [] -> None in
          root, List.map fst consumed, obstacle, received
      | _ -> root, [], None, false) program.roots in
  let entries = List.fold_left (fun entries (root, consumed, _, _) ->
      if consumed = [] then entries else Terms.add root consumed entries) Terms.empty boundaries in
  let obstacles = List.filter_map (fun (_, _, obstacle, _) -> obstacle) boundaries in
  (* A call owns the arrays built for it, and those it claims, only while
     no array reaches it from its caller other than as a parameter: the
     caller could keep one that a callback hands back. *)
  let sites table admitted =
    let found = Sites.create 64 in
    if not (List.exists (fun (_, _, _, received) -> received) boundaries) then
      Sites.iter (fun site id -> if admitted (find id) then Sites.replace found site ()) table;
    found in
  let owns = sites built (fun top -> not (Hashtbl.mem unowned top)) in
  let claims = sites updated (fun top -> not (Hashtbl.mem unowned top || Hashtbl.mem supplied top)) in
  let closed_data ty =
    let arguments, result = domains ty in
    arguments <> [] && not (List.exists (holds true []) (result :: arguments)) in
  {copies; entries; closed_data; holds = linear; obstacles; owned = owned_classes; owns; claims}

let closed_data analysis = analysis.closed_data
let copies analysis = analysis.copies
let holds analysis = analysis.holds
let entries analysis root = Option.value ~default:[] (Terms.find_opt root analysis.entries)
let obstacles analysis = analysis.obstacles
let in_place analysis = analysis.copies = [] && analysis.obstacles = []
let owned analysis = analysis.owned
let owns analysis site = Sites.mem analysis.owns site
let claims analysis site = Sites.mem analysis.claims site
let text copy = Symbol_reference.name copy.constant ^ ": " ^ copy.value ^ " " ^ copy.reason
