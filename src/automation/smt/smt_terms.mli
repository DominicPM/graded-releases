(** The term table of the SMT engine, with the kernel term each node stands
    for.

    Quotation interns the propositions of a goal into the generated table
    (`Logic.SMT.Terms.Table`) faithfully, so that every position denotes
    exactly the kernel term built from its operator and arguments:
    - the connectives [⊤ ⊥ ¬ ∧ ∨ ⇒] at their arities;
    - equality as [Equal], except that an equation between formulas, at
      [prop], is the equivalence [Iff], as `Logic.SMT.Terms.Operator`
      documents the two: [Equal] relates terms of a sort other than the
      Booleans, so the E-graph never merges two formulas as terms, and a
      fact's matrix, which preprocessing never sees, keeps the form
      preprocessing gives a ground assertion. An equation that is an
      argument of an operator comparing its arguments as terms stands under
      a [Proxy]. Quotation refuses, as an internal error, to intern a node
      that would break either invariant, on which the engine's E-graph
      explains what it implies;
    - at an ordered carrier ({!Linear_arithmetic.ordered_carrier}): its
      zero, one and binary numerals as numerals, its addition, subtraction,
      multiplication and negation, and its comparisons [≤] and [<]; at a
      discrete one also its quotient [div], remainder [mod] and absolute
      value [|x|], and a test [k ∣ x] of its divisibility relation (its
      [divides]) by a positive numeral [k] as [Divisible k]; at another, a quotient [p / q] of numerals in lowest
      terms, with [p] positive and [q > 1], as the rational numeral [p/q];
      at the carrier that owns [Real], the integer cast [c t] of its floor
      law (its [cast]) of a term [t] of the carrier that owns [Integer] as
      [ToReal], and at the carrier that owns [Integer], the floor [f x] of
      that law (its [floor]) at a term [x] of the carrier that owns [Real]
      as [ToInteger], and at the carrier that owns [Real] a test [P x] of
      its integer test (its [integral]) as [IsInteger];
    - at an array carrier, the carrier of an arrays descriptor
      ({!Array_solver}), which is the sort [ArraySort] of its index and
      element sorts: a complete store of the descriptor's update as
      [Store]; a constant array of its constant role, or, when the
      descriptor binds no constant role, an abstraction [λx. v] whose body
      does not mention [x], as [ConstantArray]; and an application [a j] of
      a term of the carrier as [Select]. The stores of a carrier are those
      of the operation, with its dictionary arguments, of the first one
      quoted, and likewise its constant arrays, so that each such node has
      one term; another is uninterpreted;
    - at a ground instance of a registered datatype ({!Datatype_registry}),
      which is a datatype sort: a full application of one of its
      constructors as [Constructor], the selector of one of its named fields
      applied to a value as [Selector], and its eliminator at [prop] over
      branches [λx₁ … xₖ. ⊤] or [λx₁ … xₖ. ⊥], exactly one of them [⊤],
      applied to a value as the [Tester] of that branch's constructor; at
      an instance of two constructors without fields whose eliminator has
      an instance at [prop] ({!conditional_instance}), its eliminator at
      any other branches [x] and [y] applied to a value [v] as the
      conditional [IfThenElse] of the tester of the first constructor at
      [v], [x] and [y], so that [if b then x else y] is the conditional of
      [b]'s test for [True], its node standing for the case analysis
      itself; its eliminator at any other instance and any type, a machine
      word's among them, applied to a value [v] over branches that all
      read at [v], a branch without fields as itself and a branch
      [λx₁ … xₖ. b] as [b] at the selectors [f₁ v … fₖ v] of its
      constructor's fields, stays uninterpreted and, when it mentions no
      bound variable, is defined ({!definitions}): by [t = r] when every
      branch reads [r], so that a record's [T.case (λa b. g a b) v] is
      [g (f₁ v) (f₂ v)], and otherwise by [c ⇒ t = r] for the tester [c]
      at [v] and the reading [r] of each constructor, so that a case
      analysis of a list is its empty branch where the list is empty and
      its other branch at the list's head and tail where it is not;
    - at the word carrier of a strings interface ({!Reflective_strings}):
      the empty word and a literal word, letters [character n] added in
      front by [word_cons], each [n] a scalar value of SMT-LIB's alphabet
      (at most U+2FFFF, no surrogate), as [Literal]; a concatenation of two
      words as [Concatenate]; and, when the natural numbers own [Integer],
      [take n s] as [Substring [s; 0; n]] and [drop n s] as
      [Substring [s; n; length s]], and the length of a word as [Length]. A
      membership of a word in the language of a closed expression at the
      bound coding is [Member], its expression a [Regex] read by the
      constructors of the expressions' datatype, which must have the
      engine's nine constructors and classes of intervals; each number in a
      literal or an expression is read as the natural numbers' carrier
      writes it;
    - at the type of a machine-words descriptor ({!Machine_words}), the
      sort [BitVector w] of its width [w]: a word operation that a law of
      the descriptor reads as that operator over its operands, and a
      literal below two to the width as the constant of the width; a
      proposition comparing two of its words that a comparison law of the
      descriptor reads ({!Machine_words.read_comparison}) as that
      comparison, of the Boolean sort, ahead of any reading of the type's
      order as an arithmetic carrier's; only
      the first type of each width that quotation meets is read, so that no
      constraint relates the words of two types, and the words of a later
      one are uninterpreted;
    - an application [f t₁ … tₙ] of an opaque head as an uninterpreted
      function, or, for a head that occurs as a value in the propositions
      given to {!create}, as the application of the apply symbol of the
      type of [f t₁ … tₙ₋₁] to that partial application and [tₙ], each
      symbol an uninterpreted function with the key [λf x. f x] at its
      type, so that congruence relates applications of [f] and [g] once
      [f = g]; the node of each stands for the application itself, so a
      congruence step over it replays by application congruence. When
      such an application [t] mentions no bound variable, it is also
      defined ({!definitions}). An application [f a₁ … aₙ] of a function
      by pattern matching on one argument [v] is defined by its case form
      [t = e b₁ … bₘ v], when the function's own equations ([equations],
      given to {!create}) hold at grade I, have a clause for each
      constructor of [v]'s datatype instance with a constructor applied to
      variables at [v]'s place and variables everywhere else, each variable
      once, and right sides that mention neither [f] nor an abstraction:
      [e] is the instance's eliminator at [t]'s type and [bⱼ] the right
      side of the [j]th constructor's clause, with the other arguments for
      their variables, abstracted over the constructor's fields. So
      [lift b], [lift True = ⊤ | lift False = ⊥], is read as the case
      analysis on [b], which is then defined as any case analysis is.
      Quoting the case form is subject to the same eight nodes for each
      occurrence below, and it must read at [v], as a case analysis does.
      Otherwise, [t] is defined by its unfolding [t = r] when its head is
      a constant [c] with a basic definition [c = λx₁ … xₖ. b] at grade I,
      [b] has no abstraction, so no quantifier, [t] applies [c] to at
      least [k] arguments, and quoting [r] adds at most eight nodes for
      each occurrence of a variable, a constant, an abstraction or an
      application in [t]; [r] is [b] with the first [k] arguments for
      [x₁ … xₖ], applied to the rest, with the redexes at the head of its
      spine reduced, so that [let x = a in b], which is
      [let_in a (λx. b)], is [b] with [a] for [x], and a Boolean
      operation such as [p && q] is its case analysis. A definition at a
      stronger grade stays opaque, as do a recursive one, one whose body
      binds a variable, and one that mentions the representation constant
      of a defined type, as a structure's field selector does, since the
      representation is no part of the type's interface. A cited fact that
      defines [t]'s head gives [t] its instance as a definition too
      ({!quote_fact});
    - a universal proposition in a ground one, when quotation knows its
      propositions beforehand, as the atom of a quantified fact of its own
      ({!quote_fact}) that is not asserted: the engine instantiates it where
      its atom holds and chooses a counterexample where it fails;
    - any other term, a variable, a constant, an abstraction or a
      quantified proposition, as an uninterpreted constant.
    Alpha-equivalent terms share a node. A discrete ordered carrier is the
    sort [Integer] and another the sort [Real]; only the first carrier of
    each kind that quotation meets is read, so that no constraint relates
    two carriers, and the terms of a later one are uninterpreted. Each
    datatype instance is numbered when quotation first meets its type,
    before its fields' sorts are read, so that a recursive field finds it;
    its constructors are numbered after those of every earlier instance and
    its selectors per problem, as {!problem} describes them to the engine.
    The natural numbers are a discrete carrier: when a goal's natural
    numbers are met before its integers, they take [Integer] and the
    integers' terms are uninterpreted. No fact [0 ≤ n] is added for a
    natural number, so an engine verdict that such a problem is satisfiable
    means nothing; a refutation is still replayed in full. A type of no
    carrier is an uninterpreted sort numbered per table. A number written
    otherwise than as its carrier's zero, one, numeral or fraction in lowest
    terms, such as [2 / 4] or [2⁻¹], is an uninterpreted term, so that each
    numeral has one term. An abstraction is quoted as it is written: a
    caller that wants [λx. f x] read as [f] contracts it first
    ({!Matching.binder_eta_conversion}). Nothing is recognised by a library
    declaration name.

    A universal fact [∀x₀ … xₙ₋₁. φ] cited to the engine is quoted by
    {!quote_fact}: its prefix is opened as [specialise] opens it, each
    bound variable [xᵢ] renamed apart, and [φ] is quoted with [xᵢ] as the
    node [Bound i] of [xᵢ]'s sort. The fact's atom, the node
    [Quantifier k] of the [k]th fact, stands for the closed proposition.
    The node [Bound i] of a sort is shared by every fact, so a position
    that is a bound variable, or has an argument under a binder, has no
    kernel term: {!term} refuses it, and so does {!denote} as an
    argument. The matrix must be read over its bound variables
    structurally, so no term with a bound variable free becomes an
    uninterpreted constant or function head.

    A certificate may add nodes after the quoted ones. {!denote} gives each
    such node the kernel term its operator builds from its arguments' terms.
    No theorem is produced here; the nodes and terms carry no proof
    authority. *)

type t
(** A table under construction, with its kernel terms. *)

val create : control:Search_control.t -> signature:Kernel.signature ->
  ?carrier:(Kernel.simple_type -> Linear_arithmetic.ordered_carrier option) ->
  ?arrays:Array_solver.t list -> ?datatypes:Datatype_registry.state ->
  ?strings:Reflective_strings.t -> ?words:Machine_words.t list -> ?propositions:Kernel.term list ->
  ?equations:(string -> Kernel.thm list) -> unit -> t
(** The table holding only [⊤] and [⊥], at positions 0 and 1. [carrier]
    reads the ordered carrier of a type, once per type; without it no type
    is arithmetic. [arrays] are the admitted arrays descriptors; a type is
    an array carrier when it is exactly the carrier of one of them, the
    first one read for it. Without them no type is an array carrier.
    [datatypes] are the registered datatypes; a type of no arithmetic
    carrier whose head is one of them is a datatype instance. Without them
    no type is a datatype. [strings] is the strings interface: its word
    carrier is the sort [String], and the expressions of its memberships,
    read through [datatypes], the sort [RegularLanguage]. Without it no type
    is a string sort. [words] are the machine-words descriptors; a type is
    a bit-vector sort when it is the carrier of one of them. Without them no
    type is. [propositions] are those that quotation will read, given
    beforehand: a variable or constant of a function type that heads a term
    of a function type in them, other than as the head of an application,
    as an argument, a side of an equation or alone, is a head occurring as
    a value, applied through the apply symbols. Without them, and in a
    problem where no function occurs so, every application is read
    first-order. Their free variables must be those of every term quoted,
    so that the bound variables of a universal quoted inside a ground
    proposition are named apart from them; without them, such a universal
    is an uninterpreted constant. [equations] gives a constant's own equations by its name,
    a [fun]'s [f.simps], from which an application of a function by pattern
    matching is read by its case form; without it, none is. Every interned
    node is charged to the control,
    and so is every step of the generated code that the table runs. *)

val machine_words : t -> Kernel.simple_type -> Machine_words.t option
(** The machine-words descriptor of a word type, as quotation reads it:
    [None] for a type of no descriptor, or a later type of a width that
    another type's words have. *)

val words : t -> Machine_words.t list
(** The machine-words descriptors that quotation was given. *)

val reals : t -> Linear_arithmetic.ordered_carrier option
(** The carrier that quotation reads as the reals, the first one met that is
    not discrete, if any. *)

val datatypes : t -> Datatype_registry.state option
(** The registered datatypes that quotation was given. *)

val array : t -> Kernel.simple_type -> Array_solver.t option
(** The arrays descriptor of an array carrier, as quotation reads it. *)

val strings : t -> Reflective_strings.t option
(** The strings interface that quotation reads words through, if any. *)

val constructors : t -> Kernel.simple_type -> Kernel.term list option
(** The constructors of the registered datatype declared at a type,
    instantiated there in declared order; [None] at a type of no registered
    datatype. *)

type instance = private {
  ty : Kernel.simple_type;  (** The instance's type. *)
  datatype : Datatype_registry.t;  (** The registered datatype, uninstantiated. *)
  subterm : Datatype_registry.subterm option;  (** Its recorded subterm relation, if any. *)
  constructors : (Kernel.term * (Kernel.simple_type * Ident.t option) list) array;
      (** Each constructor at the instance, in declared order, with the
          types and selector names of its fields. *)
  first : int;  (** The engine's number of its first constructor. *)
  selectors : (Kernel.term * int) list;
      (** The selector of each named field at the instance, with its
          engine number. *)
  tester : Kernel.term option;
      (** The eliminator at the instance with result [prop], when it has
          that instance. *)
}
(** A ground instance of a registered datatype, as quotation reads it. *)

val constructor : t -> int -> (instance * int) option
(** The instance of an engine constructor number, with the constructor's
    place among the instance's constructors. *)

val conditional_instance : instance -> bool
(** Whether a case analysis at the instance is quoted as a conditional
    [IfThenElse]: the instance has two constructors, neither with fields,
    and its eliminator has an instance at [prop]. *)

val eliminator : instance -> Kernel.simple_type -> Kernel.term option
(** The eliminator at the instance with the given result type, over one
    branch for each constructor from its fields to the result, when it has
    that instance. *)

val selector : t -> int -> (instance * Kernel.term) option
(** The instance of an engine selector number, with the selector at the
    instance. *)

val field_selectors : t -> instance -> int -> Kernel.term list option
(** The selectors at the instance of the fields of its constructor at a
    place, in field order, when every field has one. *)

val datatype : t -> int -> instance option
(** The instance of an engine datatype number. *)

(** How quotation found a definition of an uninterpreted application,
    which its replay follows. *)
type definition =
  | Case of instance
      (** [t = r] or [c ⇒ t = r] for a case analysis [t] on a value [v] of
          the instance, whose branches read [r] at [v] or, under the
          tester [c] at [v], whose constructor's branch does. *)
  | Unfolding
      (** [c a₁ … aₙ = r] for an application of a constant whose basic
          definition holds at grade I, [r] its unfolding: the definition's
          body at the arguments, its head redexes reduced. *)
  | Equations of {instance : instance; column : int}
      (** [f a₁ … aₙ = e b₁ … bₘ v] for an application of a function by
          pattern matching on its argument [v], at the position [column]
          among [a₁ … aₙ], a value of the instance: its case form, read
          from the function's own equations ({!function_equations}). *)
  | Cited of {fact : int; witnesses : Kernel.term list}
      (** [h a₁ … aₙ = r'], the instance at the [witnesses], outermost
          first, of the quantified fact whose atom is at the position
          [fact] and whose matrix defines [h] ({!quote_fact}). *)

val function_equations : t -> string -> Kernel.thm list
(** The own equations of a function by its name, as {!create} was given
    them: those from which an [Equations] definition is read. *)

val definitions : t -> (int * definition) list
(** The positions of the definitions quoted so far, in order, each with
    its kind. A position is defined once. *)

val quote : t -> Kernel.term -> int
(** The position of a proposition or a term, interning it and its
    subterms. *)

val quote_fact : t -> avoid:Kernel.term list -> instances:int -> Kernel.term -> (int, string) result
(** [quote_fact quotation ~avoid ~instances proposition] is the position of
    the atom of the universal [proposition] as a quantified fact, numbered
    after the facts quoted before it, with its matrix interned over the
    nodes [Bound i] of its bound variables, outermost first, as
    [Logic.specialise_list] and an engine instance number them. An
    existential prefix just after the universal one,
    [∀x₁ … xₙ. ∃y₁ … yₘ. φ], binds the fact's witness variables, the nodes
    [Bound (n + j)], which each instance eliminates at fresh constants; such
    a fact defines nothing. The bound
    variables are renamed apart from [avoid], the proposition's free
    variables and the bound variables of earlier facts; [avoid] must hold
    the free variables of every term quoted after it, so that none meets a
    bound variable. A proposition quoted before as a fact gives its atom.
    A fact whose matrix defines a head [h], an equation
    [h x₁ … xₙ = r] whose left side applies a variable or a constant [h]
    to the bound variables, each once, also defines ({!definitions}) the
    first [instances] uninterpreted applications [h a₁ … aₙ] that mention
    no bound variable, quoted before or after it, by its instance at them:
    an instance that the engine makes has no definitions of its own case
    analyses or unfoldings, which quoting the instance gives it. The fact
    is asserted as well.
    [Error] gives the reason, before anything is interned, when the
    proposition is no universal, was quoted before as a ground term, or
    has a matrix in which a bound variable is applied, or occurs under an
    abstraction, a quantifier or a logical constant that is not fully
    applied. *)

val under_binder : t -> int -> bool
(** Whether a position is a bound variable of a quoted fact or has an
    argument under a binder, and so has no kernel term.
    @raise Refusal.Refused for a position the table does not hold. *)

val size : t -> int
(** The number of positions. *)

val problem : t -> int list -> Graded_solvers.Smt_engine.Logic.SMT.Certificate.Check.problem
(** The engine's problem of the table built so far, asserting the Boolean
    nodes at the positions given, in order, then the definitions quoted so
    far ({!definitions}), with the facts quoted so far in
    their numbers' order, and the datatype signature of the instances
    quoted so far, each field with its sort and coded selector. A fact is
    instantiated only once its atom is asserted. *)

val term : t -> int -> Kernel.term
(** The kernel term of a position; the term of a fact's atom is its closed
    proposition.
    @raise Refusal.Refused for a position the table does not hold, or one under a
    binder. *)

val generated : t -> (unit -> 'a) -> 'a
(** [generated quotation action] runs [action], which calls generated code,
    under the table's control, which charges each of its steps. *)

val node : t -> int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node
(** The generated node of a position, read under the table's control.
    @raise Refusal.Refused for a position the table does not hold. *)

val index : Graded_rational.natural -> int
(** The machine integer of a natural that generated code gives, such as a
    table position or a clause identifier.
    @raise Refusal.Refused for one outside the machine range. *)

val affine : t -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Sort.sort ->
  (Graded_rational.rational * Kernel.term) list -> Graded_rational.rational -> Kernel.term
(** [affine quotation sort terms constant] is [constant + Σ r ⋅ t] at the
    carrier that owns the numeric [sort], summed from the constant, each
    coefficient written as {!denote} writes a rational numeral.
    @raise Refusal.Refused for a sort that no quoted term has, or a carrier without
    multiplication. *)

type difference
(** A term of a carrier without subtraction, such as the natural numbers,
    that a certificate writes with a subtraction, a negation or a negative
    numeral, as the integers read it: the difference [p - m] of two terms
    of the carrier, either of which may be absent, standing for zero. It
    has no kernel term of its own; only a comparison or an equation of it
    is denoted ({!denote}). *)

val owned : t -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Sort.sort -> bool
(** [owned quotation sort] is whether the carrier of a quoted term owns the
    arithmetic sort [sort], so that {!denote} gives a node of that sort the
    carrier's operations. A certificate node of an arithmetic sort that no
    carrier owns has none, and {!denote} refuses one that needs them. *)

val difference :
  t -> (int -> Kernel.term) -> (int -> difference option) ->
  Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node -> difference option
(** [difference quotation term differences node] is the difference of a
    node that a certificate adds, given the terms and the differences of
    earlier positions, when its arithmetic sort is owned by a carrier
    without subtraction and the node is a subtraction, a negation, a
    negative numeral, or a sum or product with an argument that is a
    difference: [x - y] gives [x⁺ + y⁻ - (x⁻ + y⁺)], and a product
    [(x⁺ x'⁺ + x⁻ x'⁻) - (x⁺ x'⁻ + x⁻ x'⁺)]. Any other node has none.
    @raise Refusal.Refused for a carrier without multiplication under a product. *)

val denote :
  ?differences:(int -> difference option) ->
  t -> (int -> Kernel.term) -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node -> Kernel.term
(** [denote ~differences quotation term node] is the kernel term of a node
    that a certificate adds, given the terms of earlier positions and the
    differences of those that have one:
    - a comparison or an equation between [x] and [y], one of them a
      difference ({!difference}), relates [x⁺ + y⁻] to [y⁺ + x⁻], an absent
      side being zero, so that no subtraction is written: the remainder
      axiom [t = x - d q] at the natural numbers gives [t + d q = x];
    - a Boolean core operator at its arity gives its connective, with
      conjunction and disjunction folded to the right, truth and falsity at
      arity zero and the argument itself at arity one;
    - equivalence and equality give equations, and a proxy gives its
      argument's term;
    - an arithmetic operator gives the operation of the carrier that owns
      its sort, folded to the left over two or more arguments, an integer
      quotient, remainder or absolute value that of the integer carrier, an
      integer read as a real the integer cast of the carrier that owns
      [Real], an integer part the floor of its argument's carrier, and a
      comparison that of its arguments' carrier, [≥] and [>] with their
      arguments exchanged;
    - a rational numeral gives its carrier's numeral, negated when negative,
      and a fraction in lowest terms [p / q], as quotation reads it, or at a
      carrier without division [p ⋅ q⁻¹];
    - a read gives the application of its array to its index, a store the
      update operation, with its dictionary arguments, of the first quoted
      store at its array's carrier, and a constant array the operation of
      the first quoted constant array of its carrier, or, at a carrier whose
      descriptor binds no constant role, [λx. v] over the index type of the
      quoted array type of its sort;
    - a constructor gives the constructor applied to its arguments, a
      selector its application to its argument, and a tester the
      eliminator at [prop] over [λx₁ … xₖ. ⊤] for its constructor and
      [λx₁ … xₖ. ⊥] for every other, applied to its argument;
    - a conditional of [c], [x] and [y], where [c] is the tester of a
      constructor at a value [v] of an instance of two constructors without
      fields ({!conditional_instance}), gives the instance's eliminator at
      [x]'s type over [x] for that constructor and [y] for the other,
      applied to [v], as quotation reads a conditional; one of any other
      condition is refused;
    - a concatenation gives [++] folded to the right, the empty word at
      arity zero; a literal its word of characters, refused for a code
      that no character of the alphabet has; a length the length of its
      word; [Substring [x; i; n]] gives [take n x] when [i] is zero,
      [drop i x] when [n] is the length of [x], and [take n (drop i x)]
      otherwise, so that a quoted slice denotes its own term;
      [At [x; i]] gives [take 1 (drop i x)], [Prefix [x; n]] [take n x] and
      [Suffix [x; n]] [drop n x]; [FirstDifference [x; y]] gives the
      interface's first difference of [x] and [y], which quotation does not
      read; a membership gives the bound membership in
      the language of its expression at the coding; and an expression its
      term by the constructors that quotation reads;
    - a bit-vector operation gives the word that the laws of the words of
      its width denote by it ({!Machine_words.denote});
    - an uninterpreted application, as a quantifier instance adds, gives
      its symbol's head, as quotation numbered it, applied to its
      arguments, and the apply symbol of a function type its first argument
      applied to its second; an argument outside its symbol's domain is
      refused.
    Any other node, a node with an argument under a binder, or an operation
    its carrier lacks, is refused with a diagnostic. *)
