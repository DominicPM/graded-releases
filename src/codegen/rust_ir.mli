(** The Rust intermediate form the backend lowers to and serialises, with its
    generic traversals and the detection of a recursion that can run as a
    loop. Nothing here consults a source program. *)

open Graded
open Kernel

module Locals : Map.S with type key = int
module Names : Set.S with type elt = string
module Terms : Map.S with type key = Kernel.term
module Types : Map.S with type key = Kernel.simple_type
module Calls : Map.S with type key = string

val function_type : Kernel.simple_type -> Kernel.simple_type list * Kernel.simple_type
(** The parameter types of a function type, and its final result. *)

val is_function : Kernel.simple_type -> bool

(** A [Callable] is a shared [Rc<dyn Fn>] value; an [Opaque] callable is the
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

(** [option] marks the native [Some] ([true]) and [None] ([false]), as [list]
   marks the native cons and empty list. *)
type constructor_ref = {path : string; fields : string list option; tuple : bool; list : bool option; option : bool option;
                        phantom : string option}
(* [phantom] is the marker field of a struct with a type parameter no field
   uses: its name in a record, and [""] in a tuple struct. *)
type local = {id : int; name : string; ty : simple_type; boxed : bool}
(** A [boxed] local is a recursive field bound by a pattern: the [Link]
    holding its value. A [Box] expression puts a value into a new link. *)

(** An escaping helper consumes its callback even if other uses require [Fn];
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

(** The native array operations. A read borrows its array, the first operand;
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

(** How a function receives a callback: called at most once, called any number
   of times, by shared reference for recursive forwarding, or by value into
   an escaping closure, which may also require a clone. *)
and callback = Once | Repeated | Borrowed | Escaping of bool
and closure = {parameters : (local * ty) list; captures : local list; repeatable : bool; escaping : bool;
               result : ty option;
               (** A result type written on the closure, where its body is a
                   shared callable that must coerce to [Rc<dyn Fn>]. *)
               initializers : (local * expression) list; body : expression}
type callable = {name : string; arguments : ty list; result : ty; repeated : bool; cloned : bool; escaping : bool}

(** The Rust type a natively represented datatype is declared as an alias
   of: [bool], a tuple, [Option], [VecDeque] for a list, or [Vec] for an
   array. *)
type alias = Bool_alias | Tuple_alias | Option_alias | Deque_alias | Vec_alias

(** [debug] holds when no field, directly or through another datatype, is a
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

(** A self-recursive definition run as a loop rather than by native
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

(** [While] pops a deque parameter until it is empty and then finishes with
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

val add : int Locals.t -> int Locals.t -> int Locals.t

(** Use counts of two evaluations that both happen. *)

val maximum : int Locals.t -> int Locals.t -> int Locals.t

(** Use counts of two alternative evaluations. *)

val uses : expression -> int Locals.t

(** How many times each free local may be read. *)

val conditional : expression -> expression -> expression -> expression

(** A conditional, written as a Boolean connective where the branches allow.
    The condition is evaluated once and the branches stay lazy. *)

val disjoin : expression -> expression -> expression

(** A disjunction, factoring a shared local conjunct of adjacent disjuncts. *)

val types_in : ty -> ty list

(** A type and every type within it. *)

val aliased : ty -> bool

(** Whether a ground type is nested deeply enough to deserve its own name. *)

val absolute_path : string list -> string -> string

(** A generated type's path as written in the given module, from the crate root. *)

val map_type : parameter:(string -> ty) -> named:(string -> string) -> ty -> ty
val absolute_type : string list -> ty -> ty
val substitute : (string * ty) list -> ty -> ty

val children : expression -> expression list

(** The immediate subexpressions. *)

val owns : local -> expression -> bool

(** Whether a value passes the callback on as an owned callback. *)

val map_children : (expression -> expression) -> expression -> expression

(** A value with a function applied to each immediate subexpression. *)

val map_strict_children : (expression -> expression) -> expression -> expression

(** {!map_children} restricted to the subexpressions evaluated whenever the
    expression is, leaving the others as they are: the condition of a
    conditional, the first operand of a Boolean connective, the scrutinee of
    a match, the list of a list match, the initializers of a closure, the
    array and position of an update, and every subexpression of any other
    expression. A rewrite that makes a computation earlier takes it only
    from these, since the source evaluates only the branch taken, and the
    second operand of a connective only when the first does not decide. *)

val rename : local -> local -> expression -> expression

(** Every use of the first local becomes one of the second. *)

val spelled : expression -> string list

(** The names a body binds or calls, which an introduced local must not shadow. *)

val loop_uses : loop_body -> int Locals.t

(** {!uses} of a loop body. *)

val recursion_loop : definition -> recursion_loop option

(** The loop a self-recursive definition runs as, when every self call is in
    tail position, under list constructors in tail position, or the last
    argument of enclosing calls of one function in tail position. *)

val constant_expression : control:Graded.Search_control.t -> expression -> bool
(** Whether an expression can initialise a Rust constant: Booleans and
    references combined by negation, constant-safe conversion, the
    connectives, equality and conditionals. *)

val local_of : expression -> local option
(** The local a local reference reads. *)
