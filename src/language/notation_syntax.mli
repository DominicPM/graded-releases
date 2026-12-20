(** Human-facing notation declarations, separate from the structured notation
    API and from logical term elaboration. *)
type reference = Constant of string | Type_constructor of string | Type_alias of string * Kernel.simple_type list option | Notation of string
(** What a name or literal written in an expansion denotes, by canonical
    name: a constant or term alias, a type constructor, or a literal of the
    notation named. *)

val parse : ?cancelled:(unit -> bool) -> ?fixed:Kernel.term list -> ?on_reference:(Source.range -> reference -> unit) ->
  Syntax_context.t -> scope:Namespace.t -> Source.range -> Mixfix.t
(** Read [notation name : "literal" x:1001 at 900 = constant x].
    Term slots carry their minimum precedence; [binder x] declares a binder
    slot, used as [\x. body] in the expansion, and [binders x] one that takes
    several bound variables and iterates the notation over them through the
    argument slot ending the pattern. A literal may list alternative
    spellings, as ["⋅" | "*"]: each is read, and the first printed, or the
    first ASCII one in an ASCII display.

    The shorthands [infixl "+" at 8 = add], [infixr], [infix], [prefix] and
    [postfix] give an operator its operand slots and precedences, and apply
    the expansion to the operands; [binder "∀" = all] reads [∀x y. P] as
    [all (λx. all (λy. P))]. An infix, prefix or binder shorthand also writes
    its operator alone in parentheses, as [(+)] or [(¬)], which denotes the
    expansion as a function; a postfix one does not, since its literal may
    spell another operator's section, as a factorial [!] would the
    universal quantifier's [(!)]. A type notation takes the infix, prefix and
    postfix shorthands, appending the operands to its type constructor's
    arguments.

    A literal in backticks, as [infix "`coprime`" at 6 = coprime], is the
    one spelling of an infix, infixl or infixr term operator whose expansion
    resolves to the name it encloses: it gives that name's operator in
    backticks its own precedence, associativity and printed display, never
    another meaning, and has no section, since the name alone is the
    function. Without one, the operator is read at
    {!Math_syntax.backtick_precedence} and never printed.

    The expansion permits named slots, resolved constants, typed constants,
    fixed parameters, named term views, notation in scope, application and
    abstractions over binder slots. A typed constant, as
    [@c("=", prop → prop → prop)], is captured at the type written, and its
    type variables are instantiated afresh at each use. Parameters and views
    are captured at declaration time and cannot be captured by binders at the
    use site.
    [xs:0 separated by ";"] declares a sequence slot, used by
    [fold cons nil xs] in the expansion. Separators cannot trail the sequence.
    [n:numeral] declares a numeral slot, reading a decimal numeral of at least
    2, used by [binary one bit0 bit1 n] in the expansion, which spells it in
    binary: [one] for 1, [bit0 m] for [2m] and [bit1 m] for [2m + 1]. A
    numeral may be written in decimal, or as [0x2A], [0b101010] or [0o52].
    [c:character] declares a character slot, reading a character literal
    ['a'], used by [scalar zero one positive c] in the expansion, which
    writes the character's code, its Unicode scalar value, as a natural
    numeral is written: [zero] for 0, [one] for 1, and otherwise [positive],
    within which [binary one' bit0 bit1 c] spells the code in binary.
    [s:string] declares a string slot, reading a string literal ["ab"], used
    by [characters cons nil element s], the right fold of [cons] over its
    characters ending in [nil], where [element] is the template of each
    character, within which [scalar zero one positive s] writes that
    character's code.
    [syntax name : category ::= pattern] declares a production of a syntax
    category, by pattern alone; a slot [rest:category] reads a production of
    a category in scope. A notation with category slots is translated by
    equations after [where], [notation args = body] separated by [|]: an
    argument is a variable or a parenthesised production with a variable for
    each of its slots, and the body a template that may call translated
    notation in scope, or this notation on syntax the equation took apart.
    Self-calls decrease category arguments lexicographically in slot order:
    before the first strict child, each category argument is passed unchanged
    in its own slot. Later arguments may be reordered or duplicated.
    The equations must translate every combination of productions in scope,
    and pass syntax only to calls of the right category. Coverage checking
    permits at most 4096 combinations, rejects larger products before
    enumerating them, and observes cancellation and the active work budget.
    [syntax name : binder ::= pattern binding body = template] declares a
    pattern binder, whose pattern has literals and binder slots and whose
    template says what abstracting [body] over it means. A production of
    another category with a [binding] clause is a pattern of that category,
    read by the category slots of other patterns, as the components of an
    n-ary tuple pattern are: a category's productions are all patterns or
    all terms, and only a pattern's category slots read patterns.
    [notation name : cases C₁ … Cₙ = combinator] declares case analysis.
    [notation type name : ...] instead declares type syntax; its expansion
    contains type argument slots and resolved type constructors, whose arities
    must match. Type notation cannot use term binders. Neither expansion may
    introduce a fresh free variable. A type notation may also declare a
    numeral slot, used by [binary base double successor n], where the three
    are type constructors, of no argument, one argument and one argument: the
    numeral in binary is the type whose most significant digit is [base], and
    which applies [double] for each digit 0 and [successor] for each digit 1
    after it, so [12] is [double (double (successor base))]. The printer
    inverts it on any chain of [double] and [successor] ending in [base].

    [on_reference] is told what each name and literal the
    accepted expansion writes resolved to; slots, binders and fixed
    parameters are not reported.

    An invalid declaration raises {!Diagnostic.Rejected}, located at the
    token or pattern item at fault; where a part does not read as
    mathematics, the grammar's own diagnostic is its cause. *)
