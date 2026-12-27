[@@@warning "+4"]

open Graded
open Kernel

module Locals = Map.Make (Int)
module Names = Set.Make (String)
module Terms = Map.Make (struct type t = term let compare = term_compare end)
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
module Calls = Map.Make (String)

let rec function_type = function
  | Type_application (symbol, [a; b], _) when symbol_equal symbol Syntax.function_symbol ->
      let parameters, result = function_type b in a :: parameters, result
  | (Type_variable _ | Type_application _) as ty -> [], ty
let is_function ty = not (List.is_empty (fst (function_type ty)))

(* A [Callable] is a shared [Rc<dyn Fn>] value; an [Opaque] callable is the
   [impl Fn] that a function returns when its result is a single closure. A
   [Boxed] type is a recursive field's [Link], which owns its value on the
   heap and frees and copies it without native recursion. *)
type ty = Parameter of string | Named of string * ty list | Tuple of ty list | Boxed of ty | Shared of ty | Slice of ty
  | Callable of ty list * ty | Opaque of ty list * ty
type constructor_form = Named_constructor of string option | Boolean_literal of bool
  | Record_constructor of Functional_native.datatype_field list * Source.range option
  | Tuple_constructor
  | Option_constructor of bool (** [Some] when [true], [None] when [false]. *)
  | List_constructor of bool (** Cons when [true], empty when [false]. *)
  | Array_constructor (** The constructor of a native array, from the list it wraps. *)
(* [option] marks the native [Some] ([true]) and [None] ([false]), as [list]
   marks the native cons and empty list. *)
type constructor_ref = {path : string; fields : string list option; tuple : bool; list : bool option; option : bool option;
                        phantom : string option}
(* [phantom] is the marker field of a struct with a type parameter no field
   uses: its name in a record, and [""] in a tuple struct. *)
type local = {id : int; name : string; ty : simple_type; boxed : bool}
(* A [boxed] local is a recursive field bound by a pattern: the [Link]
   holding its value. A [Box] expression puts a value into a new link. *)
(* An escaping helper consumes its callback even if other uses require [Fn];
   ownership may clone that parameter before emitting the call. *)
type expression = Local of local | Callback of local | Owned_callback of local | Borrow of expression | Dereference of expression | Reference of string
  | Boolean of bool | Decimal_string of string | Integer_literal of string | Negate of expression | Conjoin of expression * expression | Disjoin of expression * expression
  | Equal of expression * expression
      (** [a == b] at an enumeration or Boolean, whose derived equality is
          constructor identity. *)
  | Conditional of expression * expression * expression
  | Convert of string * bool * expression
  | Normalize_unsigned of Rust_word.storage * expression
  | Word of Rust_word.expression * expression list
  | Clone of expression | Construct of constructor_ref * expression list
  | List_cons of expression * expression * local * local
  | List_empty
  | List_match of expression * local * expression * local * local * expression
  | Project of expression * string * local
  | Observation of expression * string * bool
      (** [value.field] of a codata value, through its forced layer, which
          borrows [value]; with [true] the field is cloned into an owned value. *)
  | Call of string * expression list | Invoke of local * expression list | Invoke_value of expression * expression list | Box of expression
  | Shared_callable of expression | Closure of closure
  | Let of local * expression * expression
  | Match of expression * (constructor_ref * local list * expression) list
  | Vector of vector * expression list
      (** A native array operation, or scan of a native list, on its operands, as
          {!vector} lists them. *)
(* The native array operations. A read borrows its array, the first operand;
   an update or push moves it into the named mutable array and returns that.
   The string is the natural model's conversion of a natural to an index, or
   for the length of an index to a natural. *)
and vector =
  | Vector_get of string * local
      (** [array; index]: the entry as an option, the local naming the
          converted index. *)
  | Vector_length of string  (** [array]. *)
  | Vector_set of string * local * local * local
      (** [array; index; entry]: the mutable array, the converted index and
          the slot written. *)
  | Vector_push of local  (** [array; entry]: the mutable array. *)
  | Vector_make of string  (** [count; entry]. *)
  | Vector_fold of bool
      (** [array; initial; combine]: the entries combined from the left,
          each cloned from the borrowed array, or, when the flag is set,
          moved out of the array itself. *)
  | Vector_scan of bool * bool
      (** [list; test]: whether some entry passes the test, with the first
          flag, or every entry does, testing them in order until one
          decides; each entry is cloned from the borrowed list, or, when the
          second flag is set, moved out of the list itself. *)
  | Vector_modify of string * local * local * local * local
      (** [array; index; absent; entry]: an update of a slot by an entry
          computed from what the slot held, taken out of it meanwhile; the
          converted index, the mutable array, the slot and the taken entry.
          Beyond the end it is [absent], which may use the mutable array. *)
(* How a function receives a callback: called at most once, called any number
   of times, by shared reference for recursive forwarding, or by value into
   an escaping closure, which may also require a clone. *)
and callback = Once | Repeated | Borrowed | Escaping of bool
and closure = {parameters : (local * ty) list; captures : local list; repeatable : bool; escaping : bool;
               result : ty option;
               (** A result type written on the closure, where its body is a
                   shared callable that must coerce to [Rc<dyn Fn>]. *)
               initializers : (local * expression) list; body : expression}
type callable = {name : string; arguments : ty list; result : ty; repeated : bool; cloned : bool; escaping : bool}
(* The Rust type a natively represented datatype is declared as an alias
   of: [bool], a tuple, [Option], [VecDeque] for a list, or [Vec] for an
   array. *)
type alias = Bool_alias | Tuple_alias | Option_alias | Deque_alias | Vec_alias

(* [debug] holds when no field, directly or through another datatype, is a
   callable, which has no [Debug] implementation. [ordered] holds when the
   structural order agrees with a derived representation order
   ({!Order_admission}). [equated] holds when the program runs an admitted
   equality test of the type, an enumeration, as the target's equality
   ({!Enumeration_equality}). *)
type datatype = {name : string; parameters : string list; copy : bool; debug : bool; ordered : bool; equated : bool; tuple : bool;
                 alias : alias option;  (** Declared as an alias of a native Rust type. *)
                 record_fields : Functional_native.datatype_field list option;
                 selectors : string list;
                     (** The name of each field of a sole constructor: its
                         record field, or else its checked source selector.
                         Empty when a field has none. *)
                 lazy_layer : (ty * string) option;
                     (** A codata type: a shared, lazily computed value of this
                         layer, held in the cell type of this name. *)
                 field_documentation : Doc_ir.t option list;
                 constructors : (string * ty list * Doc_ir.t option) list; destination : Layout.destination;
                 phantom : (string * string list) option;
                     (** The marker field, as for {!constructor_ref}, and the parameters it uses. *)
                 linked : bool;
                     (** A recursive field holds values of this type through
                         links, so it implements the link module's [Linked]
                         and [Duplicate] traits. *)
                 documentation : Doc_ir.t option}
type definition = {destination : Layout.destination; constant : bool; parameters : (local * ty) list;
                   generics : (string * string) list; clone_variables : Names.t; static_variables : Names.t; result : ty;
                   callables : callable list;
                   conversions : (local * expression) list; body : expression; documentation : Doc_ir.t option}
type program = {datatypes : datatype list; definitions : definition list;
                unsigned_documents : (string * Doc_ir.t) list; arithmetic : bool; conversions : bool;
                constructor_links : (string * string) list;
                predicate : string;
                    (** The crate-root alias of an erased predicate, [Rc<dyn Fn(T)>]. *)
                link : string;
                    (** The crate-root module defining [Link], the owned
                        indirection of a recursive field, in each file
                        declaring a recursive datatype. *)
                aliases : ((string * string list * ty) * string) list;
                    (** The names of the deeply nested ground types the
                        program writes, such as an index type built by
                        repeated doubling, by the file and module writing
                        them and their spelling there. *)
                field_aliases : (Layout.destination * string list * ty) list;
                    (** The name of a callable field type, beside its datatype,
                        with the datatype's parameters it uses. *)
                clones : Native.clone list;
                    (** Each copy of a sequence or structured value, in order. *)
                field_names : (Layout.destination * (ty * ty) list) list;
                    (** For each definition writing a callable field type
                        within a tuple, that type as written there and its
                        named form. *)
                source : Functional_native.input}
let add = Locals.union (fun _ a b -> Some (a + b))
and maximum = Locals.union (fun _ a b -> Some (max a b))
let rec uses = function
  | Local local | Callback local | Owned_callback local -> Locals.singleton local.id 1
  | Borrow value | Dereference value -> uses value
  | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | List_empty -> Locals.empty
  | Closure closure -> List.fold_left (fun used (local : local) ->
      Locals.add local.id 1 used) Locals.empty closure.captures
  | Clone value | Box value | Shared_callable value | Negate value | Convert (_, _, value) | Normalize_unsigned (_, value) -> uses value
  | Conjoin (first, second) | Disjoin (first, second) | Equal (first, second) | List_cons (first, second, _, _) ->
      add (uses first) (uses second)
  | List_match (value, _, nil, head, tail, cons) ->
      add (uses value) (maximum (uses nil) (Locals.remove head.id (Locals.remove tail.id (uses cons))))
  | Conditional (condition, yes, no) -> add (uses condition) (maximum (uses yes) (uses no))
  | Project (value, _, _) | Observation (value, _, _) -> uses value
  | Call (_, arguments) | Construct (_, arguments) | Word (_, arguments) | Vector (_, arguments) ->
      List.fold_left (fun used argument -> add used (uses argument)) Locals.empty arguments
  | Invoke (local, arguments) -> List.fold_left (fun used argument -> add used (uses argument)) (Locals.singleton local.id 1) arguments
  | Invoke_value (value, arguments) -> List.fold_left (fun used argument -> add used (uses argument)) (uses value) arguments
  | Let (local, value, body) -> add (uses value) (Locals.remove local.id (uses body))
  | Match (value, branches) -> add (uses value) (List.fold_left (fun used (_, fields, body) ->
      let free = List.fold_left (fun free (field : local) -> Locals.remove field.id free) (uses body) fields in
      maximum used free) Locals.empty branches)

(* These are target Boolean identities after the actual constructor polarity
   has been checked. Every form evaluates its condition once and keeps its
   branch evaluation lazy; no source name or path string selects this pass. *)
let conditional condition yes no = match[@warning "-4"] yes, no with
  | Boolean true, Boolean false -> condition
  | Boolean false, Boolean true -> Negate condition
  | _, Boolean false -> Conjoin (condition, yes)
  | Boolean true, _ -> Disjoin (condition, no)
  | _ -> Conditional (condition, yes, no)

(* [a && b || a && c] is written [a && (b || c)], the minimal form Clippy
   requires, when [a] is a local: reading it again decides nothing new, and
   [b] and [c] are still evaluated exactly when they were, in order. Only
   adjacent disjuncts are joined, so no operand moves past another. *)
let disjoin first second = match[@warning "-4"] first, second with
  | Conjoin ((Local left as shared), yes), Conjoin (Local right, no) when left.id = right.id ->
      Conjoin (shared, Disjoin (yes, no))
  | Conjoin ((Local left as shared), yes), Disjoin (Conjoin (Local right, no), rest) when left.id = right.id ->
      Disjoin (Conjoin (shared, Disjoin (yes, no)), rest)
  | _ -> Disjoin (first, second)


(* A self-recursive definition run as a loop rather than by native
   recursion. [Exit] leaves with a value. [Next] assigns the parameters that
   a self tail call changes and goes round again. [Then] first performs an
   effect: it appends an element to the accumulated front of a deque result,
   for a call under a list constructor, or saves the other arguments of a
   call that encloses the self call, to apply it once the loop is done. A
   [Pop] takes the front of a deque parameter in place, the parameter then
   standing for the tail. *)
type loop_body =
  | Exit of expression
  | Next of (local * expression) list
  | Then of loop_effect * loop_body
  | Bind of local * expression * loop_body
  | Branch of expression * (constructor_ref * local list * loop_body) list
  | If of expression * loop_body * loop_body
  | Pop of local * local * loop_body * loop_body
and loop_effect = Push_back of expression | Push_frame of expression list
(* [While] pops a deque parameter until it is empty and then finishes with
   the value, returning early only when no frames wait to be resumed; every
   other loop is [Forever]. *)
type loop_shape = While of local * local * loop_body * expression | Forever of loop_body
type recursion_loop = {
  updated : int list;  (* The parameters the loop assigns. *)
  accumulator : string option;
  frames : (string * local list * expression) option;
  (* The pending stack, the binders of a saved frame and the call that
     resumes it, applied to [result]; no binders count frames instead. *)
  boxed : (int * int * bool) list;
  (* The positions of a frame whose saved closures are boxed, with each
     closure's arity and whether it may be called again: closures saved
     where the loop calls itself at several places have distinct types,
     which one stack holds only as boxed trait objects. *)
  result : local;
  shape : loop_shape;
  iterated : local list;
  (* The borrowed deque parameters the loop pops, which it walks through
     their iterators instead. *)
}

(* Every type an item writes, in its declaration and in its closures. *)
let rec types_in ty = ty :: match ty with
  | Parameter _ -> []
  | Named (_, types) | Tuple types -> List.concat_map types_in types
  | Boxed value | Shared value | Slice value -> types_in value
  | Callable (arguments, result) | Opaque (arguments, result) -> List.concat_map types_in (result :: arguments)

(* A ground type of named types only, nested at least three deep, reads
   better under a name of its own. *)
let rec ground_depth = function
  | Named (_, []) -> Some 1
  | Named (_, types) ->
      List.fold_left (fun found ty -> match found, ground_depth ty with
          | Some deepest, Some depth -> Some (max deepest (depth + 1)) | _ -> None) (Some 0) types
  | Parameter _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> None
let aliased ty = match ground_depth ty with Some depth -> depth >= 3 | None -> false

(* A generated type's path as written in a module, from the crate root. *)
let absolute_path modules name =
  if String.starts_with ~prefix:"::" name || String.starts_with ~prefix:"crate::" name then name
  else "crate::" ^ String.concat "::" (match List.filter (( <> ) "") (String.split_on_char ':' name) with
    | "super" :: rest -> List.filteri (fun index _ -> index < List.length modules - 1) modules @ rest
    | path -> modules @ path)
let rec map_type ~parameter ~named = function
  | Parameter name -> parameter name
  | Named (name, types) -> Named (named name, List.map (map_type ~parameter ~named) types)
  | Tuple types -> Tuple (List.map (map_type ~parameter ~named) types)
  | Boxed value -> Boxed (map_type ~parameter ~named value)
  | Shared value -> Shared (map_type ~parameter ~named value)
  | Slice value -> Slice (map_type ~parameter ~named value)
  | Callable (arguments, result) ->
      Callable (List.map (map_type ~parameter ~named) arguments, map_type ~parameter ~named result)
  | Opaque (arguments, result) -> Opaque (List.map (map_type ~parameter ~named) arguments, map_type ~parameter ~named result)
let absolute_type modules = map_type ~parameter:(fun name -> Parameter name) ~named:(absolute_path modules)
let substitute bindings = map_type ~named:Fun.id
    ~parameter:(fun name -> Option.value (List.assoc_opt name bindings) ~default:(Parameter name))

let children = function
  | Local _ | Callback _ | Owned_callback _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | List_empty -> []
  | Borrow value | Dereference value | Negate value | Convert (_, _, value) | Normalize_unsigned (_, value)
  | Clone value | Box value | Shared_callable value | Project (value, _, _) | Observation (value, _, _) -> [value]
  | Conjoin (first, second) | Disjoin (first, second) | Equal (first, second) | List_cons (first, second, _, _)
  | Let (_, first, second) -> [first; second]
  | Conditional (condition, yes, no) -> [condition; yes; no]
  | List_match (value, _, nil, _, _, cons) -> [value; nil; cons]
  | Word (_, values) | Call (_, values) | Construct (_, values) | Invoke (_, values) | Vector (_, values) -> values
  | Invoke_value (value, values) -> value :: values
  | Closure closure -> List.map snd closure.initializers @ [closure.body]
  | Match (value, branches) -> value :: List.map (fun (_, _, body) -> body) branches

(* Whether [value] passes the callback [local] on as an owned callback. *)
let rec owns (local : local) value = match value with
  | Owned_callback candidate -> candidate.id = local.id
  | (Local _ | Callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
    | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
    | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _
    | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _
    | Vector _) as value -> List.exists (owns local) (children value)

(* [value] with [go] applied to each of its immediate subexpressions. *)
let map_children go value = match value with
  | Local _ | Callback _ | Owned_callback _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | List_empty -> value
  | Borrow value -> Borrow (go value)
  | Dereference value -> Dereference (go value)
  | Negate value -> Negate (go value)
  | Convert (path, constant_safe, value) -> Convert (path, constant_safe, go value)
  | Normalize_unsigned (storage, value) -> Normalize_unsigned (storage, go value)
  | Clone value -> Clone (go value)
  | Box value -> Box (go value)
  | Shared_callable value -> Shared_callable (go value)
  | Project (value, field, projected) -> Project (go value, field, projected)
  | Observation (value, field, cloned) -> Observation (go value, field, cloned)
  | Conjoin (first, second) -> Conjoin (go first, go second)
  | Disjoin (first, second) -> Disjoin (go first, go second)
  | Equal (first, second) -> Equal (go first, go second)
  | List_cons (head, tail, element, collection) -> List_cons (go head, go tail, element, collection)
  | Let (bound, value, body) -> Let (bound, go value, go body)
  | Conditional (condition, yes, no) -> Conditional (go condition, go yes, go no)
  | List_match (value, collection, nil, head, tail, cons) -> List_match (go value, collection, go nil, head, tail, go cons)
  | Word (word, values) -> Word (word, List.map go values)
  | Call (name, values) -> Call (name, List.map go values)
  | Construct (constructor, values) -> Construct (constructor, List.map go values)
  | Vector (operation, values) -> Vector (operation, List.map go values)
  | Invoke (callee, values) -> Invoke (callee, List.map go values)
  | Invoke_value (value, values) -> Invoke_value (go value, List.map go values)
  | Closure closure -> Closure {closure with
      initializers = List.map (fun (bound, value) -> bound, go value) closure.initializers; body = go closure.body}
  | Match (value, branches) -> Match (go value, List.map (fun (constructor, fields, body) -> constructor, fields, go body) branches)

(* [value] with [go] applied to each subexpression evaluated whenever
   [value] is. An update writes its entry only within the bounds. *)
let map_strict_children go value = match[@warning "-4"] value with
  | Conditional (condition, yes, no) -> Conditional (go condition, yes, no)
  | Conjoin (first, second) -> Conjoin (go first, second)
  | Disjoin (first, second) -> Disjoin (go first, second)
  | Match (scrutinee, branches) -> Match (go scrutinee, branches)
  | List_match (list, collection, nil, head, tail, cons) -> List_match (go list, collection, nil, head, tail, cons)
  | Closure closure -> Closure {closure with
      initializers = List.map (fun (bound, value) -> bound, go value) closure.initializers}
  | Vector ((Vector_set _ | Vector_modify _) as operation, array :: position :: rest) ->
      Vector (operation, go array :: go position :: rest)
  | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
    | Decimal_string _ | Integer_literal _ | Negate _ | Equal _ | Convert _ | Normalize_unsigned _ | Word _
    | Clone _ | Construct _ | List_cons _ | List_empty | Project _ | Observation _ | Call _ | Invoke _
    | Invoke_value _ | Box _ | Shared_callable _ | Let _ | Vector _) as value -> map_children go value

(* Every use of the local [from] becomes one of [target]. *)
let rec rename (from : local) (target : local) value =
  let local (candidate : local) = if candidate.id = from.id then target else candidate in
  let go = rename from target in
  match value with
  | Local candidate -> Local (local candidate)
  | Callback candidate -> Callback (local candidate)
  | Owned_callback candidate -> Owned_callback (local candidate)
  | Invoke (callee, values) -> Invoke (local callee, List.map go values)
  | Closure closure -> Closure {closure with captures = List.map local closure.captures;
      initializers = List.map (fun (bound, value) -> bound, go value) closure.initializers; body = go closure.body}
  | (Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
    | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke_value _
    | Box _ | Shared_callable _ | Let _ | Match _ | Vector _) as value -> map_children go value

(* The names a definition's body binds or calls, which a local the loop
   introduces must not shadow. *)
let rec spelled value =
  let own = match[@warning "-4"] value with
    | Local local | Callback local | Owned_callback local | Let (local, _, _) | Invoke (local, _) -> [local.name]
    | List_cons (_, _, element, collection) -> [element.name; collection.name]
    | List_match (_, collection, _, head, tail, _) -> [collection.name; head.name; tail.name]
    | Vector ((Vector_get (_, index)), _) -> [index.name]
    | Vector ((Vector_set (_, array, index, slot)), _) -> [array.name; index.name; slot.name]
    | Vector ((Vector_modify (_, index, array, slot, field)), _) -> [index.name; array.name; slot.name; field.name]
    | Vector ((Vector_push array), _) -> [array.name]
    | Match (_, branches) -> List.concat_map (fun (_, fields, _) -> List.map (fun (field : local) -> field.name) fields) branches
    | Closure closure -> List.map (fun ((local : local), _) -> local.name) closure.parameters @
        List.map (fun ((local : local), _) -> local.name) closure.initializers
    | Call (name, _) -> [Internal_error.nth (String.split_on_char ':' name) (List.length (String.split_on_char ':' name) - 1)]
    | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
    | Construct _ | List_empty | Project _ | Observation _ | Invoke_value _ | Box _ | Shared_callable _
    | Vector _ -> [] in
  own @ List.concat_map spelled (children value)

let rec loop_uses = function
  | Exit value -> uses value
  | Next updates -> List.fold_left (fun used (_, value) -> add used (uses value)) Locals.empty updates
  | Then (Push_back value, rest) -> add (uses value) (loop_uses rest)
  | Then (Push_frame values, rest) -> List.fold_left (fun used value -> add used (uses value)) (loop_uses rest) values
  | Bind (local, value, rest) -> add (uses value) (Locals.remove local.id (loop_uses rest))
  | Branch (value, branches) -> add (uses value) (List.fold_left (fun used (_, fields, body) ->
      maximum used (List.fold_left (fun free (field : local) -> Locals.remove field.id free) (loop_uses body) fields))
      Locals.empty branches)
  | If (condition, yes, no) -> add (uses condition) (maximum (loop_uses yes) (loop_uses no))
  | Pop (list, head, nil, cons) -> add (Locals.singleton list.id 1) (maximum (loop_uses nil) (Locals.remove head.id (loop_uses cons)))

(* A self-recursive definition whose self calls are all in tail position,
   under list constructors in tail position, or as the last argument of
   enclosing calls of one function in tail position, runs as a loop. Each
   step evaluates what the recursive call would have, in the same order, so
   the loop computes the same value without native recursion: a tail call
   assigns the changed parameters, a constructor's element is appended to an
   accumulated front, and an enclosing call's other arguments are saved and
   the call applied to the result in reverse order. A parameter that holds a
   callback, or a reference, is never assigned, and a definition whose
   parameters are converted on entry is left recursive. *)
let recursion_loop (definition : definition) =
  let self = definition.destination.name and arity = List.length definition.parameters in
  let self_arguments = function
    | Call (name, arguments) when name = self && List.length arguments = arity -> Some arguments
    | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
    | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
    | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
    | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
    | Closure _ | Let _ | Match _ | Vector _ -> None in
  let rec mentions value = Option.is_some (self_arguments value) || List.exists mentions (children value) in
  if definition.constant || definition.conversions <> [] || arity = 0 || not (mentions definition.body) then None else
  let parameters = List.map fst definition.parameters in
  let assignable = function
    | Parameter name -> not (List.exists (fun (callback : callable) -> callback.name = name) definition.callables)
    | Shared _ -> false
    | Named _ | Tuple _ | Boxed _ | Slice _ | Callable _ | Opaque _ -> true in
  let unchanged (parameter : local) = function
    | Local local | Callback local | Owned_callback local | Borrow (Local local | Callback local) -> local.id = parameter.id
    | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
    | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _
    | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> false in
  let exception Unsupported in
  let accumulating = ref false and frame = ref None and updated = ref [] and iterated = ref [] in
  let sites = ref [] in
  let borrowed (list : local) = List.exists (fun ((parameter : local), kind) ->
      parameter.id = list.id && match kind with Shared _ -> true | Parameter _ | Named _ | Tuple _ | Boxed _ | Slice _ | Callable _ | Opaque _ -> false) definition.parameters in
  let assign (parameter : local) = if not (List.mem parameter.id !updated) then updated := parameter.id :: !updated in
  (* Whether [tail] occurs in [value] other than as a self call's
     argument in the place of the parameter [list]. *)
  let read_elsewhere (list : local) (tail : local) value =
    let place = List.find_index (fun (parameter : local) -> parameter.id = list.id) parameters in
    let rec elsewhere value = match self_arguments value with
      | Some arguments -> List.exists Fun.id (List.mapi (fun index argument -> match argument with
          | Local local | Borrow (Local local) when local.id = tail.id -> Some index <> place
          | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as argument -> elsewhere argument) arguments)
      | None -> (match[@warning "-4"] value with
          | Local local | Callback local | Owned_callback local -> local.id = tail.id
          | Invoke (callee, _) when callee.id = tail.id -> true
          | value -> List.exists elsewhere (children value)) in
    elsewhere value in
  let same_callee first second = match[@warning "-4"] first, second with
    | Call (first, _), Call (second, _) -> first = second
    | Invoke (first, _), Invoke (second, _) -> first.id = second.id
    | Invoke_value (first, _), Invoke_value (second, _) -> first = second
    | _ -> false in
  (* A call's last argument is the value it resumes with; the arguments
     before it, and an invoked value's callee, are saved in its frame, a
     borrowed clone as the owned clone that the frame lends. The frame is
     recorded before [recursion] walks the resumed value, which must see it. *)
  let resumed_last call = match[@warning "-4"] call with
    | Call (_, (_ :: _)) | Invoke (_, (_ :: _)) | Invoke_value (_, (_ :: _)) -> true
    | _ -> false in
  let frame_site call recursion =
    let saved = List.filteri (fun index _ -> index < List.length (children call) - 1) (children call) in
    (* A saved argument outlives its iteration, so it may borrow only
       a callback parameter, which the loop never assigns. *)
    let rec durable = function
      | Borrow (Callback local | Local local) ->
          List.exists (fun ((parameter : local), kind) -> parameter.id = local.id && not (assignable kind))
            definition.parameters
      | Borrow (Clone _ as owned) -> durable owned
      | Borrow _ | Dereference _ -> false
      | Local _ | Callback _ | Owned_callback _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _
      | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _
      | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _
      | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> true in
    if List.exists mentions saved || not (List.for_all durable saved) then raise Unsupported;
    (match !frame with
     | None -> frame := Some (call, List.length saved)
     | Some (first, count) -> if not (same_callee first call) || count <> List.length saved then raise Unsupported);
    sites := saved :: !sites;
    let saved = List.map (function[@warning "-4"] Borrow (Clone _ as owned) -> owned | value -> value) saved in
    Then (Push_frame saved, recursion ()) in
  (* The parameters a let-bound self call is passed as clones, so that the
     call consuming its result may take them: in a loop the next iteration
     reads them, so each frame takes the clone instead, and the loop makes
     no copy the recursion did not. *)
  let kept arguments = List.concat (List.map2 (fun (parameter : local) argument -> match[@warning "-4"] argument with
      | Clone (Local local) when local.id = parameter.id -> [parameter.id]
      | _ -> []) parameters arguments) in
  (* The other parameters it reads and the loop may assign, which a frame
     could save only by a copy the recursion did not make. *)
  let read arguments kept = List.filter_map (fun ((parameter : local), kind) ->
      if assignable kind && not (List.mem parameter.id kept)
         && List.exists (fun argument -> Locals.mem parameter.id (uses argument)) arguments
      then Some parameter.id else None) definition.parameters in
  let rec cloned ids value = match[@warning "-4"] value with
    | Local local when List.mem local.id ids -> Clone value
    | Borrow (Local local) when List.mem local.id ids -> Borrow (Clone (Local local))
    | Borrow _ | Clone _ -> value
    | Closure _ when List.exists (fun id -> Locals.mem id (uses value)) ids -> raise Unsupported
    | value -> map_children (cloned ids) value in
  let rec walk value =
    if not (mentions value) then Exit value else
    match self_arguments value with
    | Some arguments ->
        if List.exists mentions arguments then raise Unsupported;
        Next (List.concat (List.map2 (fun ((parameter : local), kind) argument ->
            if unchanged parameter argument then []
            else if assignable kind then (assign parameter; [parameter, argument])
            else raise Unsupported) definition.parameters arguments))
    | None -> match[@warning "-4"] value with
      | Let (local, bound, body) when not (mentions bound) -> Bind (local, bound, walk body)
      | Let (local, bound, call) when not !accumulating && resumed_last call ->
          let arguments = match self_arguments bound with Some arguments -> arguments | None -> raise Unsupported in
          let last = Internal_error.nth (children call) (List.length (children call) - 1) in
          (match[@warning "-4"] last with
           | Local result when result.id = local.id -> ()
           | _ -> raise Unsupported);
          let earlier = List.filteri (fun index _ -> index < List.length (children call) - 1) (children call) in
          if List.exists (fun value -> Locals.mem local.id (uses value)) earlier then raise Unsupported;
          let ids = kept arguments in
          if List.exists (fun value -> List.exists (fun id -> Locals.mem id (uses value)) (read arguments ids)) earlier
          then raise Unsupported;
          (* A parameter passed on as a clone is passed on unchanged. *)
          let bound = Call (self, List.map2 (fun (parameter : local) argument -> match[@warning "-4"] argument with
              | Clone (Local local) when local.id = parameter.id -> Local local
              | argument -> argument) parameters arguments) in
          frame_site (map_children (cloned ids) call) (fun () -> walk bound)
      | Match (scrutinee, branches) when not (mentions scrutinee) ->
          Branch (scrutinee, List.map (fun (constructor, fields, body) -> constructor, fields, walk body) branches)
      | Conditional (condition, yes, no) when not (mentions condition) -> If (condition, walk yes, walk no)
      | List_match (Local list, collection, nil, head, tail, cons)
        when List.exists (fun (parameter : local) -> parameter.id = list.id) parameters
             && not list.boxed && not head.boxed && not tail.boxed
             && List.for_all (fun body -> let used = uses body in
                  not (Locals.mem list.id used) && not (Locals.mem collection.id used)) [nil; cons] ->
          if not (borrowed list) then assign list
          (* A borrowed list is walked by its iterator, which stands for
             the tail only where the self call passes it on in the list's
             place: any other use reads the tail as a list. *)
          else if read_elsewhere list tail cons then raise Unsupported
          else if not (List.exists (fun (other : local) -> other.id = list.id) !iterated) then
            iterated := list :: !iterated;
          Pop (list, head, walk nil, walk (rename tail list cons))
      | List_cons (element, rest, _, _) when not (mentions element) && Option.is_none !frame ->
          accumulating := true;
          Then (Push_back element, walk rest)
      | (Call (_, (_ :: _ as arguments)) | Invoke (_, (_ :: _ as arguments))) as call when not !accumulating ->
          frame_site call (fun () -> walk (Internal_error.nth arguments (List.length arguments - 1)))
      | _ -> raise Unsupported in
  match walk definition.body with
  | exception Unsupported -> None
  | body ->
      let rec loops = function
        | Next _ -> true | Exit _ -> false
        | Then (_, rest) | Bind (_, _, rest) -> loops rest
        | Branch (_, branches) -> List.exists (fun (_, _, rest) -> loops rest) branches
        | If (_, yes, no) | Pop (_, _, yes, no) -> loops yes || loops no in
      let rec exits = function
        | Exit _ -> true | Next _ -> false
        | Then (_, rest) | Bind (_, _, rest) -> exits rest
        | Branch (_, branches) -> List.exists (fun (_, _, rest) -> exits rest) branches
        | If (_, yes, no) | Pop (_, _, yes, no) -> exits yes || exits no in
      if not (loops body) then None else
      let taken = ref (Names.of_list (self :: List.map (fun (local : local) -> local.name) parameters @ spelled definition.body)) in
      let fresh base =
        let rec next index = let name = Layout.numbered base index in
          if Names.mem name !taken then next (index + 1) else (taken := Names.add name !taken; name) in
        next 0 in
      let template = Internal_error.head parameters in
      let introduced = ref 0 in
      let local name = decr introduced; {template with id = !introduced; name = fresh name; boxed = false} in
      let accumulator = if !accumulating then Some (fresh "result") else None in
      let result = local "result" in
      let frames = Option.map (fun (call, count) ->
          let saved = List.filteri (fun index _ -> index < count) (children call) in
          let binders = List.map (function Local saved -> local saved.name | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> local "frame") saved in
          (* A frame holds an owned clone in place of a borrow, which it
             lends when it resumes. *)
          let resumed = List.map2 (fun saved (binder : local) -> match[@warning "-4"] saved with
              | Borrow (Clone _) -> Borrow (Local binder)
              | _ -> Local binder) saved binders @ [Local result] in
          let resume = match[@warning "-4"] call, resumed with
            | Call (name, _), _ -> Call (name, resumed)
            | Invoke (callee, _), _ -> Invoke (callee, resumed)
            | Invoke_value _, callee :: arguments -> Invoke_value (callee, arguments)
            | _ -> Internal_error.violated "a resumed call has the operands of its callee" in
          fresh "pending", binders, resume) !frame in
      let shape = match body with
        | Pop (list, head, Exit final, cons) when Option.is_none !frame || not (exits cons) -> While (list, head, cons, final)
        | (Exit _ | Next _ | Then _ | Bind _ | Branch _ | If _ | Pop _) as body -> Forever body in
      (* A closure saved at one place has a type of its own; closures saved
         at several places meet in the stack only boxed. *)
      let boxed = match !sites with
        | [] | [_] -> []
        | first :: _ ->
            List.filter_map (fun position ->
                (* A closure may follow the bindings of what it captures. *)
                let rec closure = function[@warning "-4"]
                  | Closure closure -> Some (position, List.length closure.parameters, closure.repeatable)
                  | Let (_, _, value) -> closure value
                  | _ -> None in
                List.find_map (fun saved -> closure (Internal_error.nth saved position)) !sites)
              (List.init (List.length first) Fun.id) in
      Some {updated = !updated; accumulator; frames; boxed; result; shape; iterated = !iterated}

let rec constant_expression ~control value =
  Search_control.step control;
  match value with
  | Boolean _ | Reference _ -> true
  | Negate value -> constant_expression ~control value
  | Convert (_, constant_safe, value) -> constant_safe && constant_expression ~control value
  | Conjoin (first, second) | Disjoin (first, second) | Equal (first, second) ->
      constant_expression ~control first && constant_expression ~control second
  | Conditional (condition, yes, no) ->
      constant_expression ~control condition && constant_expression ~control yes && constant_expression ~control no
  | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Decimal_string _ | Integer_literal _
  | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
  | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _
  | Let _ | Match _ | Vector _ -> false

let local_of = function
  | Local local -> Some local
  | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
  | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
  | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
  | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _
  | Let _ | Match _ | Vector _ -> None
