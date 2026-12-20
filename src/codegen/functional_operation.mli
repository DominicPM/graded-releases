(** Backend-neutral selection of checked source operations. No target arithmetic,
    compiler, runtime or serialization correctness is certified here. *)
type t
type kind = Unsigned_addition | Unsigned_encode | Unsigned_decode | Natural of Natural_operation.kind
  | Quotient_operation | Enumeration_equality | Array of Array_operation.kind
  | Boolean_connective of Graded.Native_datatype_package.connective
  | List_scan of Graded.Native_datatype_package.scan | Option_alternative
(** [Unsigned_encode] and [Unsigned_decode] are a selected unsigned view's own
    [encode] (viewed value to natural) and [decode] (natural to viewed value,
    reduced modulo two to the width), justified by the view's checked
    representation laws: the encoded value is below two to the width,
    [decode (encode x) = x] and [encode (decode n) = n mod 2 ^ width].
    [Enumeration_equality] is an admitted equality test of an enumeration
    ({!Enumeration_equality}), which a target runs as its own equality.
    [Boolean_connective] is a conjunction or disjunction that a selected
    Boolean presentation binds by its short-circuit law, which a target runs
    as its own short-circuit operator, evaluating the second operand only when
    the first does not decide. [List_scan] is an existential or universal
    scan of a list by a Boolean test that a selected list presentation binds
    by its short-circuit law, which a target runs as its own scan, testing
    the entries in order and stopping at the first that decides.
    [Option_alternative] is the alternative of two options that a selected
    option presentation binds by its short-circuit law: the first when it is
    present, and otherwise the second, which a target evaluates only when the
    first is absent. *)
type selection
type call
val empty : unit -> selection
(** A fresh selection with no unsigned additions and only the kernel natural
    constructors. Selections keep mutable per-selection validation and discovery
    state and must not be used concurrently by multiple domains. *)

val same_selection : selection -> selection -> bool
(** Exact handoff identity; this does not validate a selection. *)

val kind : t -> kind
val addition : t -> Unsigned_addition_reference.t option
val natural : t -> Natural_operation.t option
val quotient : t -> Source_quotient_operation.t option
val conversion : t -> Graded.Native_mapping_registry.entry option
val array : t -> Array_operation.t option
(** The view whose own encode or decode a conversion applies. *)

val equality : t -> Enumeration_equality.t option
(** The admitted enumeration test an equality operation runs. *)

val source : t -> Graded.Kernel.term
(** The source term an operation node applies to its operands. *)

val evidence : t -> Graded.Kernel.thm list
val operation : call -> t
val operands : call -> Graded.Kernel.term list
(** Operands in source order, after any admitted dictionary prefix. *)

val strict_operands : t -> 'a list -> 'a list
(** Those of an operation's operands, in source order, that are evaluated
    whenever the operation is: the first of a [Boolean_connective] or an
    [Option_alternative], and every operand of any other operation. *)

val naturals : selection -> Natural_operation.catalogue

val select : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> mappings:Mapping.t -> Unsigned_addition_reference.t list ->
  (selection, Problem.t list) result
val with_quotients : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> mappings:Mapping.t -> Source_quotient_operation.t list -> selection ->
  (selection, Problem.t list) result
(** Select exact quotient operation receipts only when matching external
    function and scalar quotient carrier contracts are selected, and the
    representative equation names a saturated helper on the original inputs.
    A missing natural catalogue is bound from the same selected mappings
    before the whole selection is revalidated; an existing catalogue is never
    silently replaced. The source program must separately admit that helper's execution before
    the operation can be generated. No native semantic proof follows from the
    external contracts. *)

val quotients : selection -> Source_quotient_operation.t list

val with_equalities : Enumeration_equality.t list -> selection -> selection
(** The same selection with the admitted enumeration tests as operations: a
    call of a test's exact constant on two operands of its enumeration is
    that test's equality, after any explicitly selected operation of the
    same head. Validation rechecks each test against the selected
    presentations. *)

val with_connectives : (Graded.Native_datatype_package.connective * Graded.Kernel.term * Graded.Kernel.thm) list ->
  selection -> selection
(** The same selection with the bound connectives ({!Mapping_presentation.connectives})
    as operations: a call of a connective's exact operation on two operands
    is that connective, after any explicitly selected operation of the same
    head and after an enumeration's equality. A partial call is no
    operation, and stays a call of the source function. Validation rechecks
    each connective against the selected presentations. *)

val with_scans : (Graded.Native_datatype_package.scan * Graded.Kernel.term * Graded.Kernel.thm) list ->
  selection -> selection
(** The same selection with the bound scans ({!Mapping_presentation.scans}) as
    operations: a call of an instance of a scan's operation on a test and a
    list is that scan, after any explicitly selected operation of the same
    head, an enumeration's equality and a connective. A partial call is no
    operation. Validation rechecks each scan against the selected
    presentations. *)

val with_alternatives : (Graded.Kernel.term * Graded.Kernel.thm) list -> selection -> selection
(** The same selection with the bound alternatives
    ({!Mapping_presentation.alternatives}) as operations: a call of an
    instance of an alternative's operation on two options is that
    alternative, after any explicitly selected operation of the same head, an
    enumeration's equality, a connective and a scan. A partial call is no
    operation. Validation rechecks each alternative against the selected
    presentations. *)

val with_naturals : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> mappings:Mapping.t -> selection -> (selection, Problem.t list) result
(** The same unsigned additions with the natural operations bound by the
    checked law facts visible in the theory and its contexts, and the array
    operations by the laws of the array presentations selected in the
    mappings ({!Array_operation.create}), validated. Without such facts the
    supplied selection itself is returned. *)

val with_views : ?world:Graded.World.t -> ?implementations:Equation_bundle.selection ->
  ?contexts:Graded.Theory.t list -> ?additions:bool -> Graded.Theory.t ->
  resolve:(Graded.Kernel.simple_type -> (Graded.Native_mapping_registry.entry option, Problem.t list) result) ->
  selection -> selection
(** The same selection with operations discovered at instantiated views.
    A saturated application of a view's own [encode] to an operand of its
    source type, or of its own [decode] at its source type, compared as exact
    kernel terms of the entry [resolve] supplies, is that view's conversion;
    nothing else is proved, since the entry's representation laws are its
    evidence. A failure of [resolve] there is left to the type admission that
    reports it, and the call stays ordinary. With [additions] (the default),
    a call of a constant head, after any prefix, on exactly two operands of
    one scalar type that [resolve] maps to a checked view entry, with that
    result type, becomes a candidate: the head applied to its prefix is
    proved an unsigned addition by {!Unsigned_addition_reference.create} from
    its own selected source equation at that entry. Each (candidate, entry)
    pair is attempted at most once. Only a definitive refusal of the
    candidate ({!Unsigned_addition_reference.Not_addition}) is cached and
    leaves an ordinary helper call; any other failure is returned by
    {!match_call} as an error, and cancellation or an exhausted budget
    propagates, so the generated code never depends on the budget.
    Conversions are discovered at every view [resolve] supplies, additions
    only with [additions]. Explicitly selected operations are matched first and
    keep precedence. Discovered receipts are ordinary checked receipts, which
    {!validate} rechecks with the explicit ones; nothing is stored per width
    beyond the instances [resolve] supplies. *)

val discovered : selection -> t list
(** The operations discovered so far, in discovery order. *)

val selected_evidence : selection -> Graded.Kernel.thm list
(** The evidence of every operation the selection binds: the explicitly
    selected ones, the law-bound natural and array operations, then those
    discovered so far, each in its own order. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> mappings:Mapping.t -> selection -> (unit, Problem.t list) result
(** Revalidate complete mapping selection, each same immutable source package,
    original equations/choices, registered dictionaries and source world under
    shared control. Duplicate exact operations fail. Backend storage capability
    checks belong to target consumers; selection has no backend operation flag.
    The natural catalogue is reconstructed and compared. A successful check
    is recorded against its exact inputs, compared by identity, so repeating
    it for the same immutable inputs costs nothing. *)

val match_call : ?control:Graded.Search_control.t -> ?allow_partial:bool -> selection -> Graded.Kernel.term ->
  (call option, Problem.t list) result
(** Inspect one MAXIMAL application spine, preserving exact operand order and
    source syntax. A selected unsigned addition head requires its admitted
    dictionary prefix followed by exactly two source-typed operands and the
    same result type. Missing/changed prefixes and partial calls have distinct
    diagnostics. Otherwise {!Natural_operation.match_call} recognises the
    kernel natural constructors and the law-bound natural operations, and
    then {!Array_operation.match_call} the law-bound array operations.
    Unmatched ordinary heads return [None] without changing the term. Callers
    must validate the selection in the current context before consuming matches.
    [allow_partial] admits exact natural-operation, quotient-operation and
    array-operation prefixes as source-valued applications, the functions of
    their remaining operands; it does not grant callable or native execution
    authority.
    No helper unfolding, beta conversion or evidence by printed name occurs. *)
