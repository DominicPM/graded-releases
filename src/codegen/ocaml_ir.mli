(** The OCaml intermediate form the backend lowers to and serialises, with
    the generic traversals both use. Nothing here consults a source
    program. *)

open Graded
open Kernel

module Names : Set.S with type elt = string
module Native_names : Map.S with type key = string
module Terms : Map.S with type key = Kernel.term

type ty = Variable of string | Named of string * ty list | Arrow of ty * ty | External_type of string list
  | Unsigned of Ocaml_word.storage

type unsigned_binding = {view : Mapping_unsigned.view; storage : Ocaml_word.storage; origins : Mapping_entry.origins}

type constructor_template = Named_template of string | Boolean_template of bool
  | Record_template of string list * simple_type
  | Tuple_template | Option_template of bool | List_template of bool
  | Array_template  (** The wrapping of a list as a native array. *)

type constructor_form = Named_constructor of string | Boolean_literal of bool
  | Record_constructor of string list * ty
  | Tuple_constructor
  | Option_constructor of bool | List_constructor of bool
      (** [Some] when [true], [None] when [false]. *)

(** Structural equality, [=], or physical identity, [==]. *)
type equality = Structural | Physical

type expression = Local of string | Global of string | Decimal_string of string | Integer_literal of string
  | Apply of expression * expression
  | External_call of string list * expression list | External_value of string list
  | Lambda of string * expression | Construct of constructor_form * expression list
  | Let_tuple of string list * expression * expression
  | Project of expression * string * ty
  | Force of expression * string * ty
      (** [(Lazy.force v : layer).field]: one observation of a codata value. *)
  | Delay of expression
      (** [lazy v]: a codata value whose layer [v] is computed when first forced. *)
  | Conditional of expression * expression * expression
  | Negate of expression | Conjoin of expression * expression | Disjoin of expression * expression
  | Equal of equality * expression * expression
      (** [a = b] at an enumeration or Boolean, whose structural equality is
          constructor identity, or [a == b], which only shares a record a
          branch would rebuild. *)
  | Unsigned_input of string * Ocaml_word.expression
  | Word of Ocaml_word.expression * expression list
  | Match of expression * (constructor_form * string list * expression) list

(** How a datatype is declared: as a variant of its constructors, as an
    abbreviation of a native type, or as a record. *)
type form =
  | Variant
  | Boolean_alias  (** [Stdlib.Bool.t]. *)
  | Tuple_alias  (** The tuple of its one constructor's fields. *)
  | Option_alias  (** [Stdlib.Option.t] of its one constructor's field. *)
  | List_alias  (** [Stdlib.List.t] of the entry of its two-field constructor. *)
  | Array_alias of ty  (** A native array of entries of this type. *)
  | Record_type of (string * Doc_ir.t option) list
      (** A record of its one constructor's fields, with these labels. *)
  | Lazy_alias of ty  (** A codata type: an abbreviation of its layer under [Lazy.t]. *)

type datatype = {name : string; parameters : string list; form : form;
                 constructors : (string * ty list * Doc_ir.t option) list;
                 destination : Layout.destination; documentation : Doc_ir.t option}

type definition = {name : string; parameters : string list; signature : ty;
                   body : expression; recursive : bool; destination : Layout.destination; documentation : Doc_ir.t option}

type declaration = Datatypes of datatype list | Definitions of definition list
    (** Definitions that call one another form one group; any other stands alone. *)

type compilation_unit = {file : string; prefix : string list; declarations : declaration Ocaml_scope.node list}

(** How the [Term_codec] functor reads and writes one source type's values:
   the codec of a type parameter of the datatype whose codec is being
   defined, by the name of its argument; the naturals' or a numeric
   carrier's, by its name; a function type's, from those of its domain and
   range; a datatype's, by its name, at the codecs of its parameters, or of
   the unit value when it has none; or one refusing both directions, with
   the reason. *)
type codec =
  | Codec_parameter of string
  | Codec_named of string
  | Codec_function of codec * codec * simple_type option
  | Codec_whole of simple_type * codec
  | Codec_datatype of string * codec list
  | Codec_unsupported of simple_type * string

(** A source constructor, by its qualified name, its native form and its
   fields' source types and codecs. *)
type codec_case = {constructor : string; form : constructor_form; fields : (simple_type * codec) list}

(** The values of a datatype: its constructors, or a native array converted
   from and to the list its constructor wraps. *)
type codec_shape =
  | Codec_cases of codec_case list
  | Codec_array of {constructor : string; list : simple_type * codec; of_list : string list; to_list : string list}

(** A datatype's codec: its name, its native type, its source type, and its
   source type parameters with the names of their codec arguments. *)
type codec_datatype = {codec_name : string; native : ty; source : simple_type; codec_parameters : (string * string) list;
                       shape : codec_shape; exposed : bool}

(** A numeric carrier's codec: its name, its native type, its source type,
   the paths converting a value to its decimal and back, and whether it is
   a unit thunk. Every carrier but the naturals is one, as a datatype
   without parameters is, so that a host whose theory does not declare the
   carrier can still run the roots that do not reach it. *)
type codec_numeral = {numeral_name : string; numeral_native : ty; numeral_source : simple_type;
                      decimal : string list; of_decimal : string list; numeral_thunk : bool}

(** A root called on terms: its source name, the digest of its source term,
   the digest of the equations of each constant it reaches, which the export
   writes once in a table shared by its roots, the native value, whether
   that value is a unit thunk, and the codecs of its arguments and result. *)
type codec_root = {root_name : string; digest : string; equations : (string * string) list; value : string; thunk : bool;
                   arguments : codec list; result : codec}

(** A root read natively where an argument applies it: its source name, the
   instances its dictionaries name, the codecs of the arguments it is
   applied to, its native value and whether that is a unit thunk. *)
type codec_partial = {partial_root : string; dictionaries : string list; given : codec list;
                      partial_value : string; partial_thunk : bool}

(** The native readings of a type a root argument has: the name of the
   reader, the type, and the roots that, applied to arguments, are of it. *)
type codec_whole = {whole_name : string; whole_source : simple_type; partials : codec_partial list}

type term_codecs = {numerals : codec_numeral list; codec_datatypes : codec_datatype list; codec_roots : codec_root list;
                    wholes : codec_whole list}

type program = {units : compilation_unit list; multiple : bool; arrays : bool;
                in_place : bool;  (** Whether arrays are updated in place. *)
                owned_used : string list;
                    (** The operations on arrays a root's call owns that the
                       generated code uses, if its arrays stay persistent. *)
                reads : bool;  (** Whether a generated read tests its slot against the length. *)
                defaults : bool;  (** Whether a generated read takes its entry or a value at hand. *)
                hybrid : Natural_model.t option;
                    (** A hybrid natural model, before its operations are
                       routed through the inline support module. *)
                datatypes : datatype list list; unsigned : unsigned_binding list; arithmetic : bool; conversions : bool;
                constructor_links : (string * string) list; clones : Native.clone list;
                obstacles : string list;  (** Why roots keep arrays persistent. *)
                owned : string list;  (** The classes of persistent arrays that have one holder. *)
                codecs : term_codecs option;  (** The [Term_codec] functor, when selected. *)
                source : Functional_native.input}

val unit_parameter : string
(** The parameter of a definition that takes the unit value. *)

val record_fields : datatype -> (string * Doc_ir.t option) list option
(** The labels of a record declaration, and [None] for any other form. *)

val without : string list -> Names.t -> Names.t
(** The names less those listed. *)

val local_of : expression -> string option
(** The name a local reference reads. *)

val local_uses : expression -> Names.t
(** The locals an expression uses free. *)

val binders : expression -> string list
(** Every local an expression binds, in order, with repetitions. *)

(** What a value is physically, where a loop may hand an argument on
   unchanged: the parameter at a position, a tuple of such values, or
   anything else; [Unknown] is not known yet, as the result of a call that
   is still being shown to return something. *)
type identity = Unknown | Parameter of int | Components of identity list | Other

val meet : identity -> identity -> identity
(** What a value is that is one or the other: [Unknown] yields to the other,
    agreeing identities are kept and any others are [Other]. *)

val component : int -> identity -> identity
(** The identity of a component of a tuple. *)

val bind_components : identity Native_names.t -> string list -> identity -> identity Native_names.t
(** The locals that a tuple binds, given the identity of the tuple. *)

val identity_of : updates:string list list -> returned:(string -> (int * identity) option) ->
  identity Native_names.t -> expression -> identity
(** The identity of a value, given those of the locals in scope, the calls
    that return the array they are given, and what each definition returns,
    by its qualified name, with its number of parameters. *)

val unit_name : string -> string
(** The compilation unit of a file, as its capitalised basename. *)

val module_scope : bool -> Layout.destination -> string list
(** The modules enclosing a destination, its unit's first when the program
    has several units. *)

val qualified : bool -> Layout.destination -> string
(** A destination's dotted path, from its unit when the program has
    several. *)

val conditional : expression -> expression -> expression -> expression
(** A conditional, as the Boolean connective it is when a branch is a
    literal. *)

val map_children : (expression -> expression) -> expression -> expression
(** Transform immediate native children; binding-sensitive rewrites handle
    lambdas, lets and match branches before falling back to this traversal. *)
