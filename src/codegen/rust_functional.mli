(** Owning Rust candidates for admitted typed source programs. Structural
    self recursion requires revalidated finite-call execution receipts.
    Recovered source local definitions become scoped blocks; bound expressions
    are evaluated once and move/clone analysis respects their lexical scope.
    A ground registered codata instance can use an external observation
    contract; source laws are checked, while the target carrier and observers
    remain external assumptions. This does not admit corecursive construction.
    Without a selected natural presentation, zero and successor use the
    registered Peano constructors; other natural operations remain refused.
    An explicitly contracted natural model also supports selected binary
    operations as callbacks or stored partial applications. Supplied operands
    are evaluated once, and repeatable callbacks clone retained naturals.
    Comparison and division callbacks retain the required result ABI checks.
    Saturated callbacks and source closures passed in callback positions
    support captures, with branch-sensitive FnOnce/Fn and ownership requirements.
    A source closure opening with fewer parameters than its callback position,
    such as [λm (k, v). t], takes the others too at an unmapped boundary and
    applies its body's value to them, calling a helper short of them, such as
    [uncurry], with them.
    Escaping source closures use owned shared callables with first-order,
    unmapped boundaries; borrowed recursive callback captures remain refused.
    Native enums represent actual datatype instances; recursive fields are boxed.
    A checked native-list presentation uses [VecDeque], consuming matches
    with [pop_front] and constructing cons cells with [push_front]. These
    operations preserve order and evaluate a cons head before its tail.
    A checked right fold with an unchanged callback and base is emitted as
    reverse iterator folding, avoiding recursion while retaining callback order.
    An explicit checked two-constructor layout can instead use the native
    Boolean type, with requested polarity and original type/constructor docs.
    Its actual nullary constructor identities determine Boolean literals and
    lazy native conditionals, negation, conjunction and disjunction; printed
    source names and target paths grant no Boolean interpretation.
    Single-constructor record layouts use named struct fields with exactly the
    requested field visibility; inaccessible construction or matching is refused.
    Explicit tuple aliases use unit and singleton tuple syntax where required;
    recursive alias dependency cycles are refused before serialization.
    Single-branch record and tuple selectors use native field access after
    placement and visibility validation; other branch computations remain matches.
    Nullary values of the validated source Boolean model use Rust constants
    when the admitted native Boolean layout and lowered initializer are
    constant-safe. Reads retain value syntax; unsupported computed initializers
    fail explicitly. Allocated names and source documentation are preserved.
    External representation contracts on scalar native Boolean signatures use
    explicit incoming/outgoing conversions, including typed helper boundaries.
    Mapped operations forward native arguments directly. Composite and callable
    representation boundaries are refused; conversions remain external contracts.
    The constructor's constant-safety flag does not admit decoder calls inside
    constant initializers; such dependent values are refused before serialization.
    Checked unsigned views selected through the generic mapping collection use
    native 8- to 64-bit storage for scalar word functions, whose parameters and
    results all have selected views and whose bodies combine those parameters,
    selected checked unsigned additions ([wrapping_add], revalidated through
    [Unsigned_addition_native]) and saturated calls of earlier scalar word
    functions. Narrow views normalize each used raw incoming value once;
    exact-width views add no mask. Actual checked unary identity helper calls
    are eliminated while their requested declarations and documentation remain.
    Functions with several parameters are not added to that helper table, so
    supplying another argument cannot silently lose its evaluation.
    Unused parameters retain their configured names and their places in the
    public signature, without unnecessary masking work.
    This view grants no constructor, literal or operation interpretation;
    arithmetic, cases, composite and callable boundaries are explicitly refused.
    Moves, branch-sensitive reuse and required Clone bounds are planned before
    serialization. Independent declarations may occupy distinct source files,
    each compiled as its own library crate. Names and modules are scoped per
    file; ordinary value and nominal-type dependencies between files are
    refused with both locations. A validated native Boolean layout uses the
    primitive type across files while its allocated alias and documentation
    remain in their requested file. This supplies no cross-crate linking.
    A partially applied named helper can be passed synchronously as a callback
    when supplied arguments are already-evaluated locals or unmapped named function items exposing their
    full source arity, remaining arguments are first-order, the
    helper has no operation mapping, and no argument or result uses a mapped
    representation.
    A callable parameter or stored callable may also be partially applied for
    a synchronous callback when supplied arguments are already-evaluated
    locals, its argument types are first-order, and the complete boundary has
    no mapped representation. Captures follow the same move and clone rules as
    source lambdas; repeated callbacks require a repeatable callable.
    An unmapped named helper or constructor may also be partially applied as a
    stored repeatable callable when its remaining arguments are first-order.
    Supplied expressions are evaluated once, in order, before the closure is
    built. Data captures are cloned as needed; captured callback parameters
    must be owned and cannot be borrowed recursive callbacks. An eligible
    partial callable may be wrapped for an escaping callback at an unmapped
    first-order boundary.
    Saturated applications may call computed stored callables at an unmapped
    boundary, evaluating the callable before its arguments.
    Stored callable values use reference-counted [Fn] objects. Helpers may
    return a stored callable at their recovered parameter boundary, including
    datatype selectors. A direct application evaluates its computed operands
    in source order before it calls the helper, binding them first when the
    returned callable takes a computed one, as {!Functional_ownership}
    assumes. An actual helper application that returns
    a callable can supply a synchronous callback by borrowing the stored result;
    named callable-return helpers and mapped callable-return boundaries remain
    refused.
    Stored callables can be invoked or borrowed for a synchronous helper call;
    callers must supply an
    implementation of the source function. Source lambdas can be stored when
    captures are data or stored callables; retained values are cloned and
    captured type variables require ['static], with both bounds propagated to
    callers. Stored closures may capture non-recursive callback parameters,
    requiring [Fn + 'static] and [Clone] when retained. Calls to such helpers
    accept owned callback parameters or named functions and propagate these
    requirements. Escaping source closures, unsupported stored callable
    arguments and borrowed recursive captures remain unsupported. *)
include Generator.S with type settings = Rust_backend.settings and type program = Rust_ir.program
