[@@@warning "+4"]

open Graded
open Kernel

module Names = Set.Make (String)
module Native_names = Map.Make (String)
module Terms = Map.Make (struct type t = term let compare = term_compare end)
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
(* Structural equality, [=], or physical identity, [==]. *)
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
(* The labels of a record declaration. *)
let record_fields (datatype : datatype) = match datatype.form with
  | Record_type fields -> Some fields
  | Variant | Boolean_alias | Tuple_alias | Option_alias | List_alias | Array_alias _ | Lazy_alias _ -> None
type definition = {name : string; parameters : string list; signature : ty;
                   body : expression; recursive : bool; destination : Layout.destination; documentation : Doc_ir.t option}
type declaration = Datatypes of datatype list | Definitions of definition list
    (** Definitions that call one another form one group; any other stands alone. *)
type compilation_unit = {file : string; prefix : string list; declarations : declaration Ocaml_scope.node list}
(* How the [Term_codec] functor reads and writes one source type's values:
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
(* A source constructor, by its qualified name, its native form and its
   fields' source types and codecs. *)
type codec_case = {constructor : string; form : constructor_form; fields : (simple_type * codec) list}
(* The values of a datatype: its constructors, or a native array converted
   from and to the list its constructor wraps. *)
type codec_shape =
  | Codec_cases of codec_case list
  | Codec_array of {constructor : string; list : simple_type * codec; of_list : string list; to_list : string list}
(* A datatype's codec: its name, its native type, its source type, and its
   source type parameters with the names of their codec arguments. *)
type codec_datatype = {codec_name : string; native : ty; source : simple_type; codec_parameters : (string * string) list;
                       shape : codec_shape; exposed : bool}
(* A numeric carrier's codec: its name, its native type, its source type,
   the paths converting a value to its decimal and back, and whether it is
   a unit thunk. Every carrier but the naturals is one, as a datatype
   without parameters is, so that a host whose theory does not declare the
   carrier can still run the roots that do not reach it. *)
type codec_numeral = {numeral_name : string; numeral_native : ty; numeral_source : simple_type;
                      decimal : string list; of_decimal : string list; numeral_thunk : bool}
(* A root called on terms: its source name and the digest of its source
   term, the native value, whether that value is a unit thunk, and the codecs
   of its arguments and result. *)
type codec_root = {root_name : string; digest : string; equations : (string * string) list; value : string; thunk : bool;
                   arguments : codec list; result : codec}
(* A root read natively where an argument applies it: its source name, the
   instances its dictionaries name, the codecs of the arguments it is
   applied to, its native value and whether that is a unit thunk. *)
type codec_partial = {partial_root : string; dictionaries : string list; given : codec list;
                      partial_value : string; partial_thunk : bool}
(* The native readings of a type a root argument has: the name of the
   reader, the type, and the roots that, applied to arguments, are of it. *)
type codec_whole = {whole_name : string; whole_source : simple_type; partials : codec_partial list}
type term_codecs = {numerals : codec_numeral list; codec_datatypes : codec_datatype list; codec_roots : codec_root list;
                    wholes : codec_whole list}
type program = {units : compilation_unit list; multiple : bool; arrays : bool;
                in_place : bool;  (* Whether arrays are updated in place. *)
                owned_used : string list;
                    (* The operations on arrays a root's call owns that the
                       generated code uses, if its arrays stay persistent. *)
                reads : bool;  (* Whether a generated read tests its slot against the length. *)
                defaults : bool;  (* Whether a generated read takes its entry or a value at hand. *)
                hybrid : Natural_model.t option;
                    (* A hybrid natural model, before its operations are
                       routed through the inline support module. *)
                datatypes : datatype list list; unsigned : unsigned_binding list; arithmetic : bool; conversions : bool;
                constructor_links : (string * string) list; clones : Native.clone list;
                obstacles : string list;  (* Why roots keep arrays persistent. *)
                owned : string list;  (* The classes of persistent arrays that have one holder. *)
                codecs : term_codecs option;  (* The [Term_codec] functor, when selected. *)
                source : Functional_native.input}
(* The parameter of a definition that takes the unit value. *)
let unit_parameter = "()"
let without names used = List.fold_left (fun used name -> Names.remove name used) used names
let local_of = function
  | Local name -> Some name
  | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _
  | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _
  | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> None
let rec local_uses = function
  | Local name -> Names.singleton name
  | Unsigned_input (name, _) -> Names.singleton name
  | Global _ | External_value _ | Decimal_string _ | Integer_literal _ -> Names.empty
  | Apply (f, x) -> Names.union (local_uses f) (local_uses x)
  | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> Names.union (local_uses a) (local_uses b)
  | Negate value -> local_uses value
  | Conditional (condition, yes, no) -> Names.union (local_uses condition) (Names.union (local_uses yes) (local_uses no))
  | External_call (_, arguments) | Construct (_, arguments) | Word (_, arguments) ->
      List.fold_left (fun used argument -> Names.union used (local_uses argument)) Names.empty arguments
  | Lambda (name, body) -> Names.remove name (local_uses body)
  | Project (value, _, _) | Force (value, _, _) | Delay value -> local_uses value
  | Let_tuple (fields, value, body) -> Names.union (local_uses value) (without fields (local_uses body))
  | Match (value, branches) -> List.fold_left (fun used (_, fields, body) ->
      Names.union used (without fields (local_uses body))) (local_uses value) branches
let rec binders = function
  | Local _ | Global _ | External_value _ | Unsigned_input _ | Decimal_string _ | Integer_literal _ -> []
  | Apply (f, x) | Conjoin (f, x) | Disjoin (f, x) | Equal (_, f, x) -> binders f @ binders x
  | Negate value | Project (value, _, _) | Force (value, _, _) | Delay value -> binders value
  | Conditional (condition, yes, no) -> binders condition @ binders yes @ binders no
  | External_call (_, arguments) | Construct (_, arguments) | Word (_, arguments) -> List.concat_map binders arguments
  | Lambda (name, body) -> name :: binders body
  | Let_tuple (fields, value, body) -> fields @ binders value @ binders body
  | Match (value, branches) -> binders value @ List.concat_map (fun (_, fields, body) -> fields @ binders body) branches
(* What a value is physically, where a loop may hand an argument on
   unchanged: the parameter at a position, a tuple of such values, or
   anything else; [Unknown] is not known yet, as the result of a call that
   is still being shown to return something. *)
type identity = Unknown | Parameter of int | Components of identity list | Other
let rec meet first second = match[@warning "-4"] first, second with
  | Unknown, value | value, Unknown -> value
  | Parameter first, Parameter second when first = second -> Parameter first
  | Components first, Components second when List.length first = List.length second ->
      Components (List.map2 meet first second)
  | _ -> Other
let component index = function
  | Components values when index < List.length values -> Internal_error.nth values index
  | Unknown -> Unknown
  | Parameter _ | Components _ | Other -> Other
(* The locals that a tuple binds, given the identity of the tuple. *)
let bind_components environment names value =
  let components = match value with
    | Components values when List.length values = List.length names -> values
    | Unknown -> List.map (fun _ -> Unknown) names
    | Parameter _ | Components _ | Other -> List.map (fun _ -> Other) names in
  List.fold_left2 (fun environment name component -> Native_names.add name component environment) environment names components
(* The identity of a value, given those of the locals in scope, the calls
   that return the array they are given, and what each definition returns,
   by its qualified name, with its number of parameters. *)
let rec identity_of ~updates ~returned environment value =
  let identity = identity_of ~updates ~returned in
  let rec spine value arguments = match value with Apply (f, x) -> spine f (x :: arguments) | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as f -> f, arguments in
  match[@warning "-4"] value with
  | Local name -> Option.value ~default:Other (Native_names.find_opt name environment)
  | External_call (path, array :: _) when List.mem path updates -> identity environment array
  | External_call (["Stdlib"; "fst"], [pair]) -> component 0 (identity environment pair)
  | External_call (["Stdlib"; "snd"], [pair]) -> component 1 (identity environment pair)
  | Construct (Tuple_constructor, [field]) -> identity environment field
  | Construct (Tuple_constructor, (_ :: _ :: _ as fields)) -> Components (List.map (identity environment) fields)
  | Apply _ -> (match spine value [] with
      | Global name, arguments -> (match returned name with
          | Some (arity, result) when arity = List.length arguments ->
              let arguments = Array.of_list (List.map (identity environment) arguments) in
              let rec substitute = function
                | Parameter index -> arguments.(index)
                | Components values -> Components (List.map substitute values)
                | (Unknown | Other) as value -> value in
              substitute result
          | _ -> Other)
      | _ -> Other)
  | Let_tuple ([name], value, body) -> identity (Native_names.add name (identity environment value) environment) body
  | Let_tuple (names, value, body) -> identity (bind_components environment names (identity environment value)) body
  | Conditional (_, yes, no) -> meet (identity environment yes) (identity environment no)
  | Match (_, branches) -> List.fold_left (fun found (_, fields, body) ->
      meet found (identity (bind_components environment fields Other) body)) Unknown branches
  | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _
  | Construct _ | Project _ | Force _ | Delay _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _
  | Word _ -> Other
let unit_name file = String.capitalize_ascii (Filename.remove_extension (Filename.basename file))
let module_scope multiple (destination : Layout.destination) =
  (if multiple then [unit_name destination.file] else []) @ destination.modules
let qualified multiple destination =
  Layout.qualified ~separator:"." {destination with modules = module_scope multiple destination}

let conditional condition yes no = match[@warning "-4"] yes, no with
  | Construct (Boolean_literal true, []), Construct (Boolean_literal false, []) -> condition
  | Construct (Boolean_literal false, []), Construct (Boolean_literal true, []) -> Negate condition
  | _, Construct (Boolean_literal false, []) -> Conjoin (condition, yes)
  | Construct (Boolean_literal true, []), _ -> Disjoin (condition, no)
  | _ -> Conditional (condition, yes, no)

(* Transform immediate native children; binding-sensitive rewrites handle
   lambdas, lets and match branches before falling back to this traversal. *)
let map_children f = function
  | Apply (a, b) -> Apply (f a, f b)
  | External_call (path, arguments) -> External_call (path, List.map f arguments)
  | Lambda (name, body) -> Lambda (name, f body)
  | Construct (form, fields) -> Construct (form, List.map f fields)
  | Let_tuple (names, value, body) -> Let_tuple (names, f value, f body)
  | Project (value, field, ty) -> Project (f value, field, ty)
  | Force (value, field, ty) -> Force (f value, field, ty)
  | Delay value -> Delay (f value)
  | Conditional (condition, yes, no) -> Conditional (f condition, f yes, f no)
  | Negate value -> Negate (f value)
  | Conjoin (a, b) -> Conjoin (f a, f b)
  | Disjoin (a, b) -> Disjoin (f a, f b)
  | Equal (equality, a, b) -> Equal (equality, f a, f b)
  | Word (word, operands) -> Word (word, List.map f operands)
  | Match (value, branches) -> Match (f value,
      List.map (fun (form, fields, body) -> form, fields, f body) branches)
  | (Local _ | Global _ | Decimal_string _ | Integer_literal _ |
      External_value _ | Unsigned_input _) as value -> value
