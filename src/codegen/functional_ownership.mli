(** Where a functional program hands on, reads and would have to copy the
    values that hold arrays.

    A target that updates arrays in place is correct only when no value it
    updates is used again, nor is shared with another holder. This analysis
    decides that for a whole program, before any target code exists, and is
    conservative: whatever it cannot show to be used once is a copy site.

    A value holds an array when its type does, through datatype fields and
    type arguments; function types and type variables hold none, because
    every instance a program runs has its own definition, analysed at its own
    types. Each such value occupies places: a parameter, a local, a fresh
    result, or a part of one of them, reached through a constructor's field
    or an array entry. A place is consumed when it is updated, pushed onto,
    returned, passed to a parameter that consumes, passed to a callback or
    captured by a closure that may outlive the call; it is borrowed when it
    is read, or passed to a parameter that only reads or to a callback
    parameter that the callee only invokes while it runs. A place is consumed
    at most once and never used afterwards, and parts of one value are
    independent places, so a record can be taken apart field by field. Array
    entries holding arrays, observations and the results of external code or
    other operations may only be read, and stand for any of their parts. A
    constant is a fresh value wherever it is used, so a target that updates
    in place evaluates one holding an array anew at each use. External code
    may call a function it receives with a value it shares, so passing it
    one that takes a value holding an array is a copy site.

    A value a constructor builds holds its fields' values until it is itself
    handed on, and two of its fields are two holders: a field it never hands
    on, such as one a later field update replaces, is never used. Where
    branches meet, the value each builds is handed on, and a use of what one
    branch produced never conflicts with what another consumed.

    A closure whose code is known, an abstraction or a partial application
    of a definition, is analysed where it is called, with what it captures as
    it is then, and so, to a bounded depth, is a nonrecursive definition it
    is passed to: a closure called once, such as the body of a pattern
    [let], may consume what it captures, and one called twice may not. A
    closure handed to code that may call it again, by storing, returning or
    passing it on, may only read what it captures there; a partial
    application whose calls would consume what it captures is then a copy
    site. A closure of known code that such a closure returns, as each layer
    of a curried abstraction over a pattern does, reads what it holds of
    those captures too, and its own calls are accounted where it is handed
    on. A definition named as a value is called as the definition is. A
    closure read from a constructor's field of function type, such as a
    structure's callback, is called as any closure the program builds that
    field with may be: what each such closure does to its arguments,
    analysed where it is stored with what it captures as a closure called
    again may use it, is joined over the program with the summaries below.
    A field that may hold a closure the program does not build there hands
    on every argument of its calls: a field of a datatype whose values may
    come from a root's caller or from external code, one that a constructor
    named without all its fields leaves to later, and one stored with code
    that is not known.

    Evaluation follows the order the OCaml and Rust lowerings preserve: a
    local definition, a match's scrutinee and a condition come before what
    depends on them, and an application evaluates its computed operands in
    source order before the call uses its place operands together, so two
    operands of one call never consume overlapping places, nor does one
    consume what another reads. Each definition is summarised by what it does
    to the parts of each parameter: those it consumes, those it reads, and
    those whose constructor alone it tests. The summaries are decided for all
    definitions together by a monotone fixpoint over parts of bounded depth,
    and a call applies them to the parts of its arguments. A nonrecursive
    definition whose result holds parts of its parameters, such as a
    selector, [fst], the identity, a structure's field update, or a
    definition updating one field and handing on the others, yields those
    parts in its result rather than consuming them. So
    [with_f (set (f r) i x) r] uses no part of [r] twice, and neither does
    [with_g (set (g r) i y) (with_f (set (f r) i x) r)].

    A root's caller keeps what it passes, so the root's entry copies each
    value holding an array that the root consumes: {!entries} lists them,
    and they are no copy sites. Past a copy site the account assumes the
    copy was made, so a target may update in place only a program with no
    copy site at all ({!in_place}). It may not either when its entry cannot
    copy what a root consumes, an array of entries holding arrays or a
    structure holding one, or when a root may be entered otherwise, called
    by the program or shared between instances. Nor may it when a value
    holding an array can reach the program from a root's caller other than
    as a parameter: as the result of a callback the caller passes, or as an
    argument of a closure a root returns to it. The result is a
    target-independent account, not a proof: the lowering that relies on it
    must preserve the evaluation order above and evaluate each constant
    holding an array anew at each use. *)

type copy = private {
  constant : Graded.Kernel.term;  (** The definition that would copy. *)
  value : string;  (** The value it would copy, by its source name. *)
  ty : Graded.Kernel.simple_type;  (** That value's type. *)
  reason : string;  (** Why the value is not used once. *)
  holds : (Graded.Kernel.simple_type * (Graded.Kernel.term * int) option) list;
      (** The values whose arrays the copy holds, each by its type and the
          constructor's field, by position, that it is when it is one: the
          copied value itself, what a closure captures, and, for a function
          passed to external code, any value of its parameters' types. *)
}

type t

type eliminated = {
  handlers : Functional_ir.expression list;
      (** One handler for each constructor, in declared order. *)
  scrutinee : Functional_ir.expression;
  constructors : Functional_ir.constructor list option;
      (** The scrutinee's constructors, whose fields the handlers take in
          order; [None] for a presented natural, whose handlers are its
          zero value and a function of its predecessor. *)
}
(** A saturated application of a datatype's eliminator that a target emits
    as a match of its scrutinee. *)

val analyse : ?control:Graded.Search_control.t -> array:(Graded.Kernel.simple_type -> bool) ->
  carrier:(Graded.Kernel.simple_type -> Graded.Kernel.simple_type option) ->
  external_:(Graded.Kernel.term -> bool) ->
  matched:(Functional_ir.expression -> Functional_ir.expression list -> eliminated option) ->
  Functional_program.t -> Functional_program.definition list -> t
(** [array] tells the types a target presents as arrays, [carrier] the type
    a target presents a comprehension type by, and [external_] the
    definitions that run external code rather than their source body, whose
    arguments are only read and whose result may be any of them. [matched]
    takes the head and arguments of an application and gives its
    eliminator's handlers and scrutinee exactly when the target emits the
    call as a match that evaluates the scrutinee and then only the handler
    of its constructor; the call is then analysed as that match, each
    handler in its own branch. For any other call it must give [None]: the
    call's operands are then evaluated before it, as an ordinary call's
    are. A target that shares this predicate with its lowering keeps the
    account sound. The definitions are those the target runs, in the
    program's order; each shared instance they call is analysed by its own
    definition, at its own types. *)

val closed_data : t -> Graded.Kernel.simple_type -> bool
(** Whether a function takes arguments and all its arguments and its final
    result are free of functions and open type variables, including
    through fields of the datatypes the program presents. *)

val copies : t -> copy list
(** Every copy site, in program order; empty when the program uses every
    value holding an array once. *)

val holds : t -> Graded.Kernel.simple_type -> bool
(** Whether values of a type may hold an array; a target updating in place
    evaluates a constant of such a type anew at each use. *)

val entries : t -> Graded.Kernel.term -> int list
(** The positions of the parameters holding arrays that a root's entry
    copies. *)

val obstacles : t -> string list
(** Why roots keep a target from updating arrays in place, besides any copy
    site: one line for each root whose entry cannot copy what it consumes,
    that the program enters too, or that may receive a value holding an
    array from its caller other than as a parameter. *)

val in_place : t -> bool
(** Whether a target may update the program's arrays in place: it has no
    copy site and no obstacle. *)

val owned : t -> string list
(** The classes of the program's arrays that hold a constructor's field and
    that no copy site holds, nor any array's entries, and whose arrays no
    call passes or returns to such a class (see {!owns}): one line for each,
    naming its first field in the program's order and how many others it
    holds. A class is a set of positions an array may move between: the
    parameters, results and locals of definitions, each constructor's
    field, and the arguments and results of the closures of each function
    type. A call joins its arguments and result as the body of its
    definition joins that definition's parameters, result and fields, so
    two callers of one definition share a class only where its body makes
    them share one; a call of a closure whose code is not known joins them
    to every closure of its type. A copy holds the arrays of each value in
    its [holds]: those at the value's field when it is one, and otherwise
    every array of the value's type. Every array of an owned class has one
    holder at a time as far as the program's own code goes; a root's caller
    may still keep what it passes. *)

val owns : t -> Functional_ir.expression -> bool
(** Whether the arrays an expression builds, by [make] or by wrapping a
    list, may belong to the call of a root that builds them, so that a
    target updates them in place while that call runs: the expression's
    class is owned, its arrays reach no class a copy site holds, whether
    as arguments of a call or as its result, and no array may reach a
    root otherwise than as a parameter. Calls join classes only as their
    definitions' bodies do, so this follows each array from class to class
    as calls pass and return it. A site in a polymorphic definition, whose
    code may serve other instances, is never one. The expression is the
    one analysed, by physical identity. *)

val claims : t -> Functional_ir.expression -> bool
(** Whether an update of, or push onto, an array at this expression may
    take for the running call an array it does not own yet, by updating a
    copy of it in place: the site satisfies {!owns}, and no class a copy
    site holds passes or returns arrays to its class, directly or through
    others, since such a class may hand it one shared array again and
    again. Any other update keeps an array the call does not own
    persistent. *)

val text : copy -> string
(** One line naming the definition, the value and the reason. *)
