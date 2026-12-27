(** Native OCaml datatypes, applications, closures and pattern matches.
    Recovered source local definitions become scoped [let] bindings; their
    bound expressions are evaluated once even when the binding is unused.
    Computed fields of multi-field constructors are evaluated in source order;
    supplied fields of partial constructors are captured before the closure.
    An application evaluates a computed head, then its computed operands in
    source order, before the call uses its operands together, as the ownership
    analysis assumes ({!Functional_ownership}): even a callee given more
    arguments than it takes, a callback included, runs its first layer only
    after every later operand. Values, closures, constructors of such values,
    and unmonitored calls of generated helpers that apply no callback, selected
    operation or conversion are not computed operands: no client code can
    observe their evaluation order, so they are neither sequenced nor captured.
    Callback application and applications beyond a helper's parameters, its
    recovered ones and its body's leading lambdas, remain computed operands,
    including when a pure helper returns a callback.
    Computed constants retain their evaluation positions before the
    later unit-thunk rewrite; binding a function value does not call it.
    A ground registered codata instance can use an external observation
    contract; source laws are checked, while the target carrier and observers
    remain external assumptions. This does not admit corecursive construction.
    Without a selected natural presentation, zero and successor use the
    registered Peano constructors; other natural operations remain refused.
    An explicitly contracted natural model supports selected binary operations
    as curried callbacks and partial applications. Supplied operands are
    evaluated once, and comparison and division retain their result ABI checks.
    Explicit two-constructor layouts use native Booleans with the requested
    polarity, preserving type and constructor documentation in both artifacts.
    Exhaustive native Boolean cases use conditionals and short-circuit operators
    according to actual branch shapes, retaining lazy branch evaluation.
    Saturated direct helpers whose checked body selects one constructor handler
    use native matches without handler closures. Computed supplied handlers
    remain eager, in source order; the helper is not recursive and charges
    no work hook; partial and first-class applications remain ordinary
    applications.
    Direct applications of an earlier nonrecursive, same-ABI unary identity
    reduce to their argument, including identity constructor handlers. The
    argument retains its original single evaluation; a function value is not
    called by the reduction. Recursive entries retain their work hook, and
    callback applications their evaluation. Computed constants retain their
    original unit-thunk interface after reduction. Private
    selector or identity helpers left without callers are omitted unless
    selected as roots.
    A local native algebraic match reuses its scrutinee when a branch rebuilds
    exactly its nonempty constructor from unchanged bound fields in order,
    with the exact same source type, including phantom parameters. Computed
    operands, external constructor calls, record conversions and shadowed
    scrutinees retain their original evaluation and reconstruction.
    A branch that rebuilds a record with one field changed to a value that
    may be the field's own, as an array updated in place is, reuses the
    scrutinee when a physical test finds that it is. That test keeps the
    matched record and the field's old value live while the new value is
    computed, and a persistent array's old version so kept retains every
    difference written meanwhile; in a unit whose arrays are persistent the
    branch therefore always rebuilds the record.
    External first-order Boolean representations decode ordinary parameters and
    encode computed results; mapped operations receive their native arguments
    directly. Composite and callable conversion boundaries are refused.
    Explicit record layouts retain source field documentation and annotate
    construction and patterns to disambiguate repeated labels. Independent
    private/crate fields and empty records are refused with their layout origin.
    A record or pair with a field used once after a call of generated code,
    or in a closure, is read by projections where it is matched, which OCaml
    does not defer to the use: the matched value does not keep its other
    fields live across the call. A variant of several fields stays matched.
    A checked native-list presentation uses [Stdlib.List.t] with [[]] and
    [(::)] for its constructors; recursive functions retain their source logic.
    Native array lookups match the converted index directly without allocating
    a getter closure. Supplied array and index computations still run once in
    source order, including when the index cannot be represented natively.
    With the natural model's slot, a lookup matched at once, including one of
    an array named for it alone, tests the slot against the length instead of
    building an option; one giving its entry, or a local or constant when
    absent, takes the one or the other in one call of the support module.
    A saturated call of a small nonrecursive helper whose
    body only binds, tests and matches down to absent values, present values
    and lookups, matched at once, is that body with the match taken into each
    leaf, so that it builds no option either; its arguments are evaluated
    once, before the body, and a branch reached from several leaves is copied
    only when it is small. A private such helper left without callers is
    omitted.
    A saturated call of a nonrecursive helper whose body binds the two fields
    of a pair it takes is a binding of the pair's fields, as a native match
    is. With a hybrid natural model, a pair from its division of which only
    one component is used is that component's own inline operation, which
    builds no pair.
    A closure that a local function builds from values bound outside it is
    bound once, before the function, rather than built at each call: a
    closure is a value, so this runs nothing earlier.
    Explicit tuple layouts use unit for no fields, erase a singleton wrapper,
    and use ordinary products for larger arities. Recursive tuple alias cycles
    are refused before serialization, including cycles through generic arguments.
    Direct record selectors retain exact type annotations for label resolution.
    Checked unsigned views use [Stdlib.Int32.t], [int] or [Stdlib.Int64.t] for scalar
    word functions, whose parameters and results all have selected views and
    whose bodies combine those parameters, selected checked unsigned additions
    and saturated calls of earlier scalar word functions. Checked unary
    identities are eliminated at call sites; multi-argument helpers are called.
    Only used narrow-view inputs are masked, once on entry; every formal and
    supplied argument evaluation remains, and full-width views need no mask.
    Each distinct addition is revalidated through [Unsigned_addition_native]
    before emission. Selected unused views and mapped constructors, cases,
    unselected operations, composite values and callable boundaries are refused. Source type and package documentation
    remains in the companion documentation without inventing datatype metadata.
    This is an external-contract candidate backend, not native proof evidence. *)
include Generator.S with type settings = Ocaml_backend.settings and type program = Ocaml_ir.program
