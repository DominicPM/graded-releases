(** Checked natural-number source operations for functional lowering.

    The kernel natural constructors are always recognised: [Zero] is the
    literal [0] and [Suc] the successor. Other operations are bound only by
    the checked laws of the selected natural presentation
    ({!Graded.Native_natural_package}), whose definitions were reconstructed
    from kernel constructors when it was declared; each operation is its law's
    actual argument after canonical instance dispatch. Under a selected
    presentation the source's literals [0] and [1] at [ℕ], the values of its
    zero and one instances, are also the decimal literals they compute to. Native
    representations, precision, failure behaviour and target code remain
    backend obligations. *)

type kind =
  | Add
  | Subtract  (** Subtraction truncated at zero. *)
  | Multiply
  | Equal
  | Compare  (** The Boolean test of [m ≤ n]. *)
  | Divide_remainder  (** Quotient and remainder as one pair. *)
  | Successor
  | Predecessor
      (** The bound subtraction of the numeral one, from {!predecessor} only:
          a consumer that builds it proves its operand nonzero. *)
  | Literal of string
      (** Decimal digits, without sign or leading zeros: [Zero], a closed
          numeral, or one of the {!literals}. *)

type t
type catalogue

val kind : t -> kind
val source : t -> Graded.Kernel.term
(** The operation term with any dictionary prefix. A literal call carries its
    complete closed source term, and the successor is the kernel constant. *)

val arity : t -> int
(** Operands after the source term: two for the binary operations, one for
    the successor and the predecessor, and none for a literal. *)

val law : t -> Graded.Kernel.thm option
(** The closed law theorem about the dispatched source operation, and for
    one of the {!literals} its computation [⊢ source = Suc (… (Suc Zero))].
    Kernel constructors have none. *)

val evidence : t -> Graded.Kernel.thm list
(** The original law fact, its dispatch conversion and the reconstructed law
    definitions. *)

val constructors : catalogue
(** Only the kernel constructors. *)

val operations : catalogue -> t list
(** The law-bound binary operations, in the order [Add], [Subtract],
    [Multiply], [Equal], [Compare], [Divide_remainder] when present. *)

val predecessor : catalogue -> (t, Problem.t list) result
(** The predecessor, whose source term is [fun n -> subtract n 1] over the
    bound subtraction and numeral one, with both laws as its evidence. It is
    refused with [export.natural.law] unless both are bound. It is never
    matched in source: the subtraction leaves it truncating at zero, so only
    a consumer that proves its operand nonzero may build it. *)

val literals : catalogue -> t list
(** The source's literals [0] and [1] at [ℕ], bound with a selected
    presentation. Each source term is the literal as the source spells it,
    the zero or one class constant at the instance dictionary that
    {!Graded.Natural_numeral} finds by class and carrier, after canonical
    instance dispatch. Its digits are read from its law, the computation of
    that term to successor form through the instance's registered
    unfoldings and the code equations they reach; its evidence is that
    computation, the dispatch conversion and the law. A literal whose
    evidence the selected world does not admit is not bound. No constant is
    recognised by name, and a nullary natural that is not one of these
    literals, such as a definition whose body is a constructor numeral, is
    left a call. *)

val bound : catalogue -> bool
(** Whether any law-bound operation, including numerals and the
    {!literals}, is present. *)

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?contexts:Graded.Theory.t list -> Graded.Theory.t -> Mapping.t -> (catalogue, Problem.t list) result
(** Bind every law of the natural presentation selected in the mappings,
    revalidated in the theory's signature and world, and the {!literals}
    when the theory states the natural numerals. Without one, only
    {!constructors} are bound. The equality's truth value must be that of the
    selected Boolean presentation of its result, and the division's pair the
    constructor of the selected tuple presentation of its result. An open,
    foreign or excessive-world law, a failed dispatch, or a multiplication,
    division or numeral law over another bound operation, or a literal that
    does not compute to a successor form, is refused with
    [export.natural.law]. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?contexts:Graded.Theory.t list -> Graded.Theory.t -> Mapping.t -> catalogue -> (unit, Problem.t list) result
(** Reconstruct the catalogue in the current signature and world and require
    the same operations and evidence. *)

val match_call : ?control:Graded.Search_control.t -> ?allow_partial:bool -> catalogue -> Graded.Kernel.term ->
  ((t * Graded.Kernel.term list) option, Problem.t list) result
(** Inspect one maximal application spine. A recognised head needs its exact
    dictionary prefix, all of its natural operands and a closed binary
    numeral for a literal; one of the {!literals} is its exact source term. Unsaturated law-bound operations and numerals are
    refused with [export.functional.operation.arity], and a numeral of an
    open digit term with [export.natural.literal]. A bare successor, as in a
    constructor pattern, a numeral at another carrier and every other head
    return [None]. With [allow_partial], a law-bound binary operation at its
    exact admitted dictionary prefix may be recognised with zero or one natural
    operand, and the bare successor with none, as a source function value; the
    returned receipt retains the full source operation and law.
    This represents source syntax only and does not authorize executing an
    incomplete native operation. Partial numerals remain refused. *)
