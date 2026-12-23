(** Recursive calls, read from source terms and translated into relational
    expressions.

    Every package that defines a function by recursion reads its calls here,
    and only here: {!call_arguments} recognises a call and checks the rules
    every call keeps, {!sites} collects the calls of a body with the binders
    and case guards that reach them, and {!rewrite_calls} rewrites them. The
    structural package abstracts its calls with these, functional induction
    states its hypotheses from {!sites}, and the well-founded package reads
    the same sites against the relational translation of its body.

    The translation, {!compile}, keeps case branches lazy and abstracts
    recursive calls as relations. It therefore never asks for an arbitrary
    element of the result type. Every binder is fresh with respect to the
    presentation. *)

open Kernel

(** {1 Names} *)

val type_hint : simple_type -> string
(** A short name for a value of a type, when nothing better is known. *)

val apart : term list -> string -> simple_type -> term
(** A variable of the given name and type, primed until no variable in the
    list has that name, whatever its type. *)

val field_types : int -> simple_type -> simple_type list
(** The first [n] argument types of a function type. *)

val public_map : Datatype_registry.nesting -> simple_type -> simple_type -> term
(** [public_map nesting source target] instantiates the container's map
    from elements of type [source] to elements of type [target]. *)

val case_operators : Environment.t -> (string * string list) list
(** The case-analysis combinators declared by notation, each with its
    constructors in its argument order. *)

val arity_of : Environment.t -> term -> int
(** The number of fields of a constructor constant. *)

(** [constructors environment operator scrutinee]: the constructors of the
    case analysis [operator] at the scrutinee's type, each with its case
    theorem, recovered from the registered case syntax. *)
val constructors : Environment.t -> string -> term -> (term * thm) list

(** {1 Recursive calls in source terms}

    The fixed rule for every recursive definition: a call applies the
    function to at least its [arity] arguments, the leading ones being the
    fixed [parameters] themselves, unchanged. Arguments beyond the arity
    apply the call's result. A rejection is worded for [package], the
    prefix of the definition's other messages, and quotes the call. *)

val call_arguments :
  Environment.t -> package:string -> function_:term -> arity:int -> parameters:term list -> term ->
  (term list * term list) option
(** [Some (arguments, trailing)] when the term is a call of [function_]: its
    first [arity] arguments, the fixed parameters among them, and the rest;
    [None] when the term's head is not [function_]. Fails, quoting the call,
    when it changes a fixed parameter. A reference with too few arguments
    is not a call: every reader takes it as its {!expansion} first. *)

val show : Environment.t -> term -> string
(** A term as a rejection quotes it, its free variables printed as written. *)

val expansion : (term * int) list -> avoid:term list -> term -> term option
(** [expansion functions ~avoid term]: [Some] of the eta-expansion of a
    reference to one of the [functions], each given with its arity, applied
    to fewer arguments than it takes, over binders named after their types
    apart from [avoid], from each other and from the reference's free
    variables, as [λy z. f x y z] for [f x] when [f] takes three; [None]
    for any other term. The expansion equals the reference by eta, so
    {!sites}, {!group_sites}, {!rewrite_calls} and {!compile} read it in the
    reference's place: [List.map f ts], for an [f] of two arguments, has
    the call [f t y] under [member t ts]. *)

exception Unregistered_map of { message : string; operation : term }
(** A refusal of [op F v], with [F] passing calls of a function being
    defined, when [operation], the constant [op], is the public map or
    universal predicate of a registered datatype's nested argument but no
    container interface visible here makes [op F v] a congruence. Only such
    an interface reads the calls through [op], so the calls are not wrong:
    an import is missing. [message] is the refusal, worded for the package,
    which a caller that knows the ancestry completes with the import it
    needs, the theory registering the interface. {!sites}, {!group_sites}, {!rewrite_calls} and {!compile}
    raise it for a function passed with too few arguments for a call, as in
    [List.map (f t) ts], to such an operation. *)

val require_congruence : Environment.t -> package:string -> functions:term list -> term -> unit
(** Raise {!Unregistered_map} for [op F v], [F] passing calls of the
    [functions] and [op] a constant, unless a container interface visible
    here makes it a congruence: a reading of [F]'s calls through [op] that needs their
    membership, as a structural definition through a nested argument's
    public map does, needs that interface. *)

(** A call in a source term: the binders and case guards that enclose it,
    outermost first, and its explicit arguments, those after the fixed
    parameters and up to the arity. *)
type site = { binders : term list; guards : term list; arguments : term list }

val sites :
  Environment.t -> package:string -> function_:term -> arity:int -> parameters:term list -> ?avoid:term list ->
  term -> site list
(** The calls of a body, read in beta-normal form, in order: a call's own
    arguments first, then the call, then its trailing arguments. A case
    analysis by a registered combinator guards each branch's calls with the
    equation [scrutinee = C fields], and its fields, like a lambda's binder,
    are named apart from [avoid] and every variable of the body. A
    conditional is a case analysis on a truth value, so its condition is a
    guard like any other. A local definition [let x = v in b], read by
    {!Local_definition.recognise}, binds [x] for the calls of [b] and
    guards them with [x = v], kept as {!relevant} keeps an element's
    guard. A registered container's map, universal predicate or relation
    lift, or its [equal_by] or [compare_by], [op F v ⋯] for an entry of the
    environment's container interfaces, applies [F] only to the members of
    [v]: the calls of [F x],
    for a binder [x] named as [F]'s own or after its type, are guarded by
    the public membership [member x v], beta-normal, which a call keeps
    when [x] occurs in its arguments or in another guard it keeps. So
    [List.map f ts] has the call [f t] under [member t ts], and a call that
    does not mention the binder is reached as it would be under a lambda.
    A bounded quantifier [∀x. member x v ⇒ body] over such an entry's
    membership is read as its universal predicate [every (λx. body) v],
    so its calls are guarded by [member x v] alike. *)

val group_sites :
  Environment.t -> package:string -> functions:(term * int) list -> parameters:term list -> ?avoid:term list ->
  term -> (int * site) list
(** {!sites} for the calls of several functions defined together, each
    given with its arity: every call of any of them, read in the same order
    as {!sites} reads the calls of one, with the index in [functions] of
    the function it calls. *)

val rewrite_calls :
  Environment.t -> ?partial:bool -> package:string -> function_:term -> arity:int -> parameters:term list ->
  (term list -> term list -> term list -> term) -> term -> term
(** [rewrite_calls … rewrite term] replaces each call, innermost first, by
    [rewrite bound arguments trailing], [bound] being the variables bound
    around the call, innermost first. The replacement has the call's type.
    A reference with too few arguments is rewritten as its {!expansion};
    with [partial] it is left as it is, its arguments rewritten, for a
    later reading to take as a map's function or refuse, as
    [Product.map f identity] is read once it is unfolded. *)

(** {1 Relational expressions} *)

(** A compiled body: a value, a recursive call at an argument of a result
    type, a binding of a call's result, an abstraction, a case analysis by
    a combinator with its branches' variables and bodies, a nested
    argument's public map of a function of calls, or a local definition
    around calls. *)
type t =
  | Return of term
  | Call of term * simple_type
  | Bind of term * t * t
  | Lambda of term * t
  | Cases of term * string * simple_type * (term list * t) list
  | Map of map
  | Let of local

(** The public map of [value], a nested field of a case analysis of the
    compiled body or any value of a certified container, over
    [λelement. body]. The body is needed only at
    the values stored in [value], those satisfying [membership], the public
    membership [member element value] beta-normal, which guards its calls:
    its relational reading is the container's lifted relation,
    {!Datatype_registry.related}, between [value] and the result, of the
    body's relation at each stored value, beta-normal, so that a step built
    from it is unchanged by beta reduction; a result exists and is unique
    when the body's is at each stored value, with no value asked for
    elsewhere. [nesting] is the nested field's or the container's, its
    parameters instantiated; its hole is the type of [element]. A map
    that reads another operation's function has the [naturality] laws by
    which that operation reads the image: the law {!naturality} gives, or
    a registered one with the definitions of the combinators its right
    side mentions; empty for a map that is the body's own. Its [readings]
    then read that operation back as the equation writes it: for a bounded
    quantifier [∀x. member x v ⇒ body], read as the universal predicate,
    the nesting's [every_member]; otherwise none. *)
and map = {
  element : term;
  value : term;
  body : t;
  nesting : Datatype_registry.nesting;
  membership : term;
  naturality : thm list;
  readings : thm list;
}

(** A local definition [let variable = bound in body], written
    [combinator bound (λvariable. within)] with the combinator that
    {!Local_definition.recognise} recognises by its [definition],
    [⊢ c = λa f. f a]. The bound value has no calls; one written with calls
    is bound to their results first. Its relational reading, and its
    reading by a function, keep the local definition around those of
    [within], whose calls are guarded by the equation [variable = bound]. *)
and local = { combinator : term; definition : thm; variable : term; bound : term; within : t }

(** [naturality nesting ~position name]: for the operation [name] of the
    nesting's interface other than its map, whose function argument is at
    [position] and container argument after it, the law by which it reads
    an image of the public map, [⊢ op G (map f v) ⋯ = op (λx ⋯. G (f x) ⋯)
    v ⋯]: for the universal predicate, proved from [every_member] and
    [member_map]; for the relation lift, its [related_map_left]; for
    [equal_by] and [compare_by], the recorded law whose left side applies
    the operation to an image there. [None] for another operation, or where
    the nesting records no such law. *)
val naturality : Datatype_registry.nesting -> position:int -> string -> thm option

(** The {!naturality} laws a compiled body's maps record, by which an
    equation's check reads the operations they stand for back, followed by
    their readings, which apply once every image is read through its map. *)
val naturality_laws : t -> thm list

(** [lifted relate map]: the relation [λelement image. relate body image]
    that a map node lifts, its body's relation at each stored value, with
    [image] named apart from the node's variables. *)
val lifted : (t -> term -> term) -> map -> term

(** The result type, including unapplied function results. *)
val result_type : t -> simple_type

(** Build a constant application at types inferred from its arguments. *)
val apply_constant : signature -> string -> term list -> simple_type -> term

(** [relation signature previous expression output]: the relational
    interpretation of the expression, with predecessor graph [previous]. *)
val relation : signature -> term -> t -> term -> term

(** [local_definition signature local body]: [c bound (λvariable. body)],
    the local definition's combinator [c] at the type of [body]. *)
val local_definition : signature -> local -> term -> term

(** [value signature f expression] interprets the calls by the function [f]. *)
val value : signature -> term -> t -> term

(** Translate a typed body. Its calls keep the rule of {!call_arguments}
    and must be monomorphic. A call passes the tuple of its explicit
    arguments, built by [tuple]; its own calls are translated first, then
    the call, then its trailing arguments, the order of {!sites}. A
    registered map of a function of calls becomes a {!Map} when the
    registered membership is its nesting's: a nested field's, of which it
    is the public map at the hole, or else its container's own, which
    [resolve ~hole body] certifies at the interface's value type [body]
    and parameter [hole], refusing ({!Refusal}) where it cannot. The
    function's calls are then guarded by their element's membership, so
    that a call on a member of a composite nesting's elements, or inside
    an inner container's map, is read as stored in the structure. The
    interface's other operations that apply a function only to stored
    values, its universal predicate, relation lift, [equal_by] and
    [compare_by], are read through the map, by their {!naturality}: [op F v
    ⋯] becomes the {!Map} of [F] over [v], recording the law, bound to an
    image [w] on which the operation is taken at the identity, [op (λg. g)
    w ⋯]. A bounded quantifier over a container's members, [∀x. member x v
    ⇒ body], is read as the universal predicate [every (λx. body) v],
    which it is by [every_member], so that its calls are guarded by
    [member x v]. So is an operation with a naturality law registered
    [[recursion]], [⊢ op ⋯ G ⋯ (map f v) ⋯ = op ⋯ E ⋯ v ⋯], whose [E],
    its combinators unfolded, is [λy₁ ⋯ yₙ. G t₁ ⋯ tₙ] with one [tⱼ] the
    [f yₚ] and the others the other binders: [op ⋯ F ⋯ v ⋯] is read with
    [f := λyₚ ⋯. F y₁ ⋯ yₙ], the map's values awaiting the other binders,
    and [G] passing them on, as [foldl F e v] is [foldl (λb g. g b) e (map
    (λx b. F b x) v)]. A reference with too few arguments is read as its
    {!expansion}. A local definition around calls becomes a {!Let}. Any other
    abstraction with calls is a {!Lambda}, which needs a result at every
    argument. *)
val compile :
  Environment.t -> ?resolve:(hole:simple_type -> simple_type -> Datatype_registry.nesting) ->
  control:Search_control.t -> tuple:(module Tuple.S) -> function_:term -> arity:int ->
  parameters:term list -> term -> t

(** All variables, including bound ones, reserved when introducing proof binders. *)
val variables : t -> term list

(** One call site, quantified over the enclosing input and expression binders.
    Guards are constructor equations from the branches actually taken, and
    the memberships of the maps and the equations of the local definitions
    that reach it which it keeps, by {!relevant}. *)
type call = { argument : term; variables : term list; guards : term list }

val relevant : (term * term option) list -> term list -> term list
(** [relevant guards arguments]: the guards a call on [arguments] keeps,
    from the guards that reach it, each a case guard [(g, None)] or the
    guard [(g, Some x)] of an element [x], a map's membership or a local
    definition's equation: every case guard, and an element's guard when
    the element occurs in the arguments or in another kept guard.
    {!sites} and {!calls} keep the same guards. *)

(** Whether two call sites have the same argument, binders and guards,
    compared structurally by the kernel's term equality. *)
val same_call : call -> call -> bool

(** The calls reached within each case branch, depth first in branch order:
    the order in which {!sites} reads the same body. *)
val calls : Environment.t -> t -> call list
