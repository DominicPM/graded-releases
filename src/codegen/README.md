# Code generation

The `graded_codegen` library plans dependencies and generates OCaml and Rust.
It runs outside the trusted kernel. The planner tracks declaration identities
and type instances and reports which representations a target needs. The
generator checks source transformations, builds a target syntax tree and
writes source files. A successful plan does not guarantee that generation
will succeed. Even after generation, `certified` remains `false` because the
kernel has checked neither the native program nor the emitted bytes.

For a complete first example, see the [export tutorial](../../docs/export.md).

## Using the planner

For a checked theory `Example` containing an executable constant `Example.flip`,
write an export profile:

```toml
version = 1
theories = ["Example"]
roots = ["Example.flip"]
world = "I"
max_symbols = 100000

[targets.ocaml]
profile = "ocaml-5.5-v1"

[targets.rust]
profile = "rust-2024-v1"
```

Run:

```sh
graded_cli export plan --root path/to/theories --profile export.toml \
  --json plan.json --events progress.jsonl
```

The command uses the normal import loader, namespace and embedded-OCaml setup.
Multiple theories are joined through an ordinary synthetic import theory.
Private names remain subject to namespace visibility; implementation dependencies
of visible roots remain available. Exit status is zero only when all requested
targets pass planning. Missing roots and unsupported dependencies are recorded
while independent roots continue.

A root can select an exact value type with `name : type`, for example
`"Example.identity : bool → bool"`. The ordinary elaborator resolves the
declaration and any canonical class dictionaries at that type. Dictionary
arguments must form a closed registered prefix and receive the same checked
specialisation receipt as other dictionary-specialised calls. Missing or
invisible instances and mismatched types are errors; no arbitrary root
expressions or computed arguments are accepted. The annotation supplies no
native representation or termination evidence. Every selector written
`name : type`, in a symbol placement or an operation mapping as in a root,
denotes the same elaborated instance, so a placement written as its root's
selector names the specialised entry point.

Each symbol progress record gives the target, the constant's canonical name
and actual type, the dependency path, the current state and any local problems.
The complete report identifies both the original failures and callers blocked
by them. Symbol and type
instance limits bound discovery; the library also accepts ordinary search
control for cancellation and shared budgets. Output paths must be new files.
The complete JSON report appears atomically; live JSONL is intentionally visible
while planning runs and may be incomplete if the process is interrupted.
Records carry a `kind` discriminator: symbol transitions use `symbol`, and a
target's failed code-equation configuration uses `configuration` with its
problems. Independent targets still run after such a failure.

A root written `Theory.*`, such as `"Data.List.Basic.*"`, stands for every
constant that the loaded theory of that name declares itself, private ones
included, except datatype constructors, propositions, quotient presentations
and internal constants used to construct a package. A root named twice is planned once.

By default, one refused root blocks publication for all targets. Set
`partial = true` at the top of the profile to publish successful roots
independently for each target. The exporter first removes roots that failed
during planning. If generation fails, it removes every root that depends on
a failed symbol and retries. A target with no surviving roots publishes
nothing. Each surviving root needs the same evidence as a separate export.

The report lists refused roots under `refused`, with the responsible symbol
(`cause`) and its diagnostics. The plan lists selectors that resolve to
nothing, such as an unknown theory or constant, under `unresolved`.

Two profile settings limit the work.

- `max_symbols` limits the number of symbols and the number of type instances
  separately. The default is 100,000. Valid values range from 1 to 1,000,000.
- `max_steps` sets the search budget for planning and for each generation
  attempt on each target. It defaults to 1,000,000 steps. Traversing retained
  terms, types, equations, patterns and functional IR costs one step per node.
  `Retained_size` measures evidence with an explicit work list, keeping
  stack usage constant. Diagnostic reports have separate size limits.

A root may also name a visible interpreted definition view. The planner
reconstructs its selected source equation after substituting the view's fixed
arguments and retains the view identity and proof receipt through functional
recovery. Non-dictionary fixed arguments must be fully saturated datatype
constructor values or named functions with selected source equations;
computed expressions and arbitrary closures are refused. A named function's
source choice does not establish its native representation or termination.
Registered dictionary prefixes are checked separately.
Specialised references report their fixed-argument count and a structural
BLAKE2b-256 digest; this is provenance, not execution evidence. As with any
root, native generation still requires the relevant representation, operation
and recursion evidence.

Profiles accept a bounded TOML subset: dotted bare/quoted keys, single-line basic
and literal strings, Booleans, decimal integers without separators, and arrays
with comments and line breaks. Basic-string escapes must also be accepted by
the JSON string decoder. Dates, floats, inline tables and arrays of tables are
unsupported. Unknown and duplicate configuration is rejected at source ranges.
Backend options live in `[targets.NAME.options]`. Rust and OCaml accept
`forbid_clones`. OCaml also accepts `linear_roots` to check individual entry
points. Both options are described under [array representations](#array-representations).
OCaml also accepts `step`, the absolute path of a `unit -> unit` work hook
such as `["Solver_control", "step"]`. The generator inserts a call at the
start of every recursive definition and once per entry visited during an
array traversal. Non-recursive helpers, selectors and inlined case helpers
add no charge, so the count is deterministic. Exceptions from the hook
propagate and let the host enforce a budget or cancel the computation.
A computed constant that can incur a charge becomes a function taking unit.
This defers its evaluation until the caller invokes it under its own control.
Other constants remain values. With `step_inline = "scope-counter"`, the
hook's module must meet the contract documented by `Solver_control`. The
generated `Work_hook.step` increments the current domain's scope counter
directly while its batch has room. Otherwise it calls the hook. Both paths
give the same count as calling the hook for every step. OCaml also accepts `term_codec`, a
Boolean described under term codecs below, and `arrays = "persistent"`,
described with arrays below. Per-symbol placement is supported
as described below. General type/function representation refinement proofs
remain pending. Explicit external-contract mappings for the current native
fragment are supported below.

## Generating native candidates

The generators accept admitted typed datatypes, functions, constructor matches,
sequential Boolean guards and saturated callbacks. Actual native Boolean layouts
permit negation, conditionals and short-circuit operators. Recursive functions
require the selected implementation's checked operational receipt. The normal
loader loads the configured theories and their ordinary imports; extraction adds
no implicit Boolean proof model.

```sh
graded_cli export generate --root path/to/theories --profile export.toml \
  --output generated --external-contract --json generation.json \
  --events generation.jsonl
```

Before native translation, Graded reconstructs a correspondence theorem
for each source root. The backend’s `Generator.S` implementation receives
a single graph containing the selected definitions and their dependencies.
Named optimisations determine both the equations and the dependencies.
Graded recovers shared helpers once per type instance.

Live `functional` records identify source clauses and leaves of the decision
tree. The final report records each helper’s proof status and outstanding
recursion obligations. The backend emits `native-functional` records for
functions and constructors. A failure identifies the responsible symbol
and blocks its callers. Configuration and layout errors can affect the
entire target. The final `nativeStates` record the outcome even when the
backend produced no files. A native failure leaves source proofs intact.

Documentation for reachable datatypes and their constructors comes from the
checked import closure, including private dependencies whose types occur in
the generated representations. Import visibility of source facts is preserved.

Ordinary datatype instances get backend names by default. Optional tables
address the actual source type syntax and its actual constructors:

```toml
[targets.rust.datatypes."Example.bit"]
name = "Flag"
visibility = "public"
constructors = [["Example.Low", "Off"], ["Example.High", "On"]]
```

The table also accepts `file` and `modules`. Both backends support nested
modules. OCaml supports multiple linked compilation units. Rust supports
independent source files, compiled as separate library crates; ordinary value
and named-type dependencies must remain within one file.
Symbol tables name roots or helpers. Helpers are private by default, and
datatypes are public by default. Only theories declaring export roots determine
default placement. Adding a theory that supplies a mapping, presentation or
extraction support leaves root placement unchanged. When all roots come from
one theory, its definitions go at the top level. Other definitions go in
modules named after their declaring theories, such as `data::list::basic`
in Rust or `Data.List.Basic` in OCaml. This keeps same-named definitions in
different theories apart. A spelling the target reserves takes a trailing underscore. A
Rust helper in such a module is crate-visible by default, since another
theory's module may call it. Local value names are never freshened against
module names, since values and modules occupy separate namespaces. Datatypes
are placed at the root by default. A Rust variant is always written through
its enum, as `Tree::Node`. OCaml constructors share a namespace, and
`-w +A` warns when a reference relies on type-directed disambiguation.
If constructor names clash, the generator puts each variant in the module
named after its source namespace, such as `Data.Tree.Rose`, unless the
profile specifies another placement. Uses elsewhere are qualified, as in
`Rose.Node`. If a root declaration depends on a type placed in a module
that in turn depends on the root, the generator also places the root in its
source namespace's module. This applies to codata too. Theory modules
nest by namespace, so a namespace may need another that needs it in turn
although no theory does: `Arithmetic.Natural` uses `Data.Boolean` and
`Data.Word` uses `Arithmetic.Natural`. In one OCaml file such a module is
placed in parts at the level of its children: an earlier part, here `Data1`
holding `Boolean`, precedes what needs it, and the module itself follows,
beginning with `include Data1`, so `Data.Boolean` keeps its path. Code
before the module, including another part of it, reaches `Boolean` as
`Data1.Boolean`. A cycle that still passes through a child, such as
`Data.Multiset` and `Algebra.BigOperators` needing each other, places that
child in pieces too, and so on down: every piece of a module includes the
piece printed before it, so the last holds the whole module. A type and value with the same path occupy separate OCaml namespaces.
If they land in different parts, references use the part that declares
each item. Part numbers follow
the program and shift as an export grows, so code outside the unit names a
declaration by its unnumbered path, as `Data.Boolean`, never through a
numbered part such as `Data1`: the last piece reaches every type, label,
constructor and value of its module. That path costs nothing at compile or
run time, since it is the module the unit already declares.
Explicit parameter names follow recovered binders and
leading source lambdas. External scalar conversion contracts have the limits
described below. OCaml and Rust share an ordinary polymorphic declaration across
the concrete instances of each source datatype by default, including nested
and recursive data. Its type parameters follow the source declaration order.
An ordinary instance table selects separate representations for that entire
datatype family; names and constructor names must then distinguish its used
instances.
To control a shared declaration, select it through one actual used instance
and set `generic = true`:

```toml
[targets.ocaml.datatypes."Example.box Example.bit"]
generic = true
name = "container"
constructors = [["Example.Box", "Pack"]]
```

This table controls every used instance of that original declaration, including
its file, module and visibility settings. Multiple generic tables for the same
declaration, mixed generic/instance tables, and a backend profile without generic
representations are diagnosed at the configuration entry. `generic` defaults
to `false` on explicit tables, preserving instance-layout behaviour.
If a generic declaration's field refers to a family configured with separate
instance representations, configure the enclosing family by instance too;
the backend diagnoses an unavailable schematic representation explicitly.
Borrowed Rust representations remain a separate refinement.
Type, function and constructor documentation attaches to native declarations
and survives in the companion document. OCaml constructor comments containing
lexically hazardous text use constructor-level documentation attributes.
Datatype prose inherited by generated constructor metadata is emitted on the
datatype once. Explicit constructor comments are retained, including identical
text written in a separate source block; suppression follows source identity.

The required `--external-contract` flag accepts the assumptions about
compilation, the runtime and serialisation. The report distinguishes
checked source equations from compiler acceptance and certification of
the final bytes. Native candidates always report `certified: false`.

By default, and with `--validate`, the generator probes and compiles the actual staged native units of each target whose compiler is found; `--validate` also refuses a target whose compiler is missing, and `--no-validate` skips compilation. A target left uncompiled is reported in the warning, the manifest and the report. The measured
compiler must satisfy the profile minimum; Rust compilation explicitly passes
`--edition=2024`. `--target NAME --compiler PROGRAM` selects and overrides one
compiler. `--compiler-timeout SECONDS` bounds the processor time of each
invocation (default five), so that a loaded machine does not refuse a
compiler that is working; a child that stops computing, waiting on a pipe or a
lock, is refused after ten times that in elapsed time.
Validation retains actual arguments, measured versions and diagnostics. A failed build prevents publication,
and each problem of a refused publication is printed as a `problem:` line
with its code, a failed compilation's quoting the compiler's first lines.
Validation compiles the units against the external modules they name.
`--include DIRECTORY`, repeatable, names a directory of compiled ones, which
the compiler searches after the units' own: OCaml interfaces, or Rust library
crates, each `lib`*name*`.rlib` of which a unit may name as the crate *name*,
with the directory searched for the crates those depend on. The SDK's
directory `sdk` (the Dune alias `@src/sdk/sdk`, beside `--ml-sdk`) is searched
last for OCaml: it holds the interfaces of the OCaml runtime, `Z`, `Q`,
`Graded_rational`, `Solver_control` and `Term_view`, beside `ocamlc.path`, the
compiler that built them, which validation must use to read them. The Rust
runtime is a Cargo crate that the SDK does not build; the Dune rule in
`tests/rust_runtime` builds it and its dependencies once, with Cargo, into
`_build/default/tests/rust_runtime`, which a Rust export naming
`graded_rational` includes:

```sh
opam exec -- dune build --root . @tests/native_inputs
graded_cli export generate --root src/libraries/machine-learning \
  --library-path src/mathematics \
  --profile src/codegen/examples/naive_bayes.toml --output generated \
  --external-contract --validate --include _build/default/tests/rust_runtime
graded_cli export generate --root src/mathematics \
  --profile src/automation/solvers/profiles/smt_engine.toml --output generated-smt \
  --external-contract --validate --compiler "$(cat _build/default/src/sdk/ocamlc.path)" \
  --compiler-timeout 900
```

The output is an atomic no-overwrite symlink to a new private sibling generation
directory, `.graded-generation-` and random characters. Keep that sibling when
moving or removing the link, and copy the package with `cp -rL`, since `cp -r`
copies the link. Files are staged and validated before the public link appears. Every final source/document file
is compared byte-for-byte against its candidate, unrecorded outputs are refused,
and the manifest records BLAKE2b-256 digests. Build products are removed. These
host checks are useful integrity checks, not kernel byte-evidence proofs.
Existing outputs, including dangling links, are never replaced. Failure,
cancellation and the signals SIGINT, SIGTERM and SIGHUP remove the private
stage; after SIGKILL the next export beside the same output removes it.

## Trust and evidence

No kernel rule, axiom, theorem constructor or trusted evaluator is added.
`Code_registry` retains presentations and existing checked equations in immutable
theory environments, separately from simplifier registrations. Import diamonds
coalesce identical entries and reject conflicting ones. Transactions restore the
registry together with declarations. Private imports retain implementation
dependencies. Declaration names alone never identify kernel objects.

A selected constant's equations come from the registry of the retained theory
that declares it: the context with the longest theory name prefixing the
constant's name among those whose signature declares it. A constant of the
foundation, such as the eliminator `nat.case` of the primitive numbers, has no
such theory; every retained context declares it, and its equations come from
the foundation's registrations, which every context shares. A constant that
neither a named retained theory nor every context declares is refused.

Registry metadata is a hint. In particular, a recursion tag and an equation
theorem are not a certificate that executing a selected equation set terminates
or implements a function. A later exporter must establish that correspondence
for the actual selected program, including overlapping clauses, guards,
coverage, recursive components and every replacement equation. Simplifier
configuration must not select an implementation implicitly.

The intended checked export chain is:

1. Resolve roots and select an immutable implementation bundle.
2. Reconstruct source correspondence and admissible total execution for the
   selected equations, using ordinary Graded proofs.
3. Translate to a shared functional IR and prove its relationship to the roots.
4. Apply target representation and control-flow refinements with evidence.
5. Relate the target AST to a versioned target semantic model.
6. Bind the final serialised bytes, including documentation and layout, to that
   AST through checked parsing/serialisation evidence.
7. Publish exactly those bytes and their manifest as one artefact transaction.

These proofs are subject-theory theorems checked by the existing kernel.
Untrusted translation passes may propose terms and proofs; failure cannot grant
publication authority. The general functional semantics, native target semantics
and byte-evidence chain are not yet implemented. The initial target profiles
therefore have no semantic-model identity.

Source certification, validation by a native compiler, and machine-code
correctness are distinct claims. Native OCaml and Rust compilers, runtime
libraries, platform ABIs and external functions are recorded assumptions for
execution; compiling a sample does not turn them into proved components.
An explicitly selected external-contract mode can emit source with
named unproved mapping obligations. It must never report checked certification.
Generated results cannot be imported as theorems by trusting a native process.

`Native_assumptions` states this boundary once for both backends. Every
candidate's external assumptions begin with the same entries: the compiler and
runtime conform to the target profile, the lowering of the checked IR to target
source is unverified, native recursion runs on the target call stack and aborts
on an input deeper than that stack, supplied callbacks implement the source
functions they stand for, and the serialised bytes carry no proof. Backend
entries and the selected mappings' contracts follow. Each generated source and
interface file opens with a comment naming the world, the BLAKE2b-256 digest of
the checked definitions and laws it implements, and the fact that the file is
uncertified and regenerated rather than edited.

`Source_semantics.digest` covers the text of the profile that selected the
export, the plan's constants with the statements of their selected equations
and those of every consumed mapping and operation law, and every declaration
these reach: a constant by its generic type and the statement and grade of its
definition, a type constructor by its representation laws, and what those
mention in turn, much as the kernel fingerprints a declaration's meaning. Terms
are digested by structure, so the digest does not depend on how they are
shared in memory, nor on whether a theory was checked from source or loaded
from its image. Proofs, theorem names, documentation and declarations nothing
reaches never enter it: a lemma or a proof added to a theory of the export's cone leaves
a checked-in export current, while any change to a definition, a selected
equation or a law changes the digest. A documentation change still changes the
generated comments, so a comparison with the checked-in files fails exactly
when regenerating would change them. Like the inventory, the digest describes
inputs and certifies nothing.

## Checked functional case recovery

`Functional_lower` recovers typed decision trees from executable presentations,
retaining actual constructor symbols, field binders, branch order and
sequential Boolean tests. Each result carries a
closed theorem identifying its explicit logical evaluation relation with the
source application. The relation uses leaf equality and existential constructor
alternatives; user datatypes need no pre-existing case combinator. Reconstruction
uses the selected equations and recorded constructor theorems, with no ambient
simplifier implementation selection. Proposed replacement presentations pass
the same reconstruction. `Functional_lower.refine` checks a proposed typed
source expression against the recovered function and reconstructs its universal
equation; free variables outside the function parameters are rejected.
`Functional_lower.materialize` additionally reconstructs a source case term
when the datatype has a declared combinator with checked executable equations.
Pattern compilation and proofs share the request budget, and events identify
each source clause being proved.

`Functional_ir.lower` reifies recovered leaves and cases into a shared,
typed expression representation. Applications, lambdas, globals, local binders
and matches remain structural; binding identifiers distinguish shadowed names
and preserve captures. Actual datatype instances retain instantiated constructor
fields and checked evidence, including types used only locally. A value of a
proposition, of a predicate, or of a comprehension over predicates such as
`set α`, is `Erased`: it is never evaluated, and a target presents a
proposition by its unit value and a predicate by the function returning it. Abstract types without representations are refused. Each
instance also retains its original polymorphic declaration, schematic
constructor fields and separately checked closed evidence. Backend representation passes can therefore
identify a shared declaration without inferring it from specialised types or
printed names. `Datatype_layout` validates shared representation groups against
these original declarations, retaining every actual instance for tracing.
Reconstructing the IR's
logical evaluation relation must match the closed source correspondence theorem
up to alpha equivalence. This is a source-level reification check; it does not
choose target ownership, evaluation order, layout, or an operational recursion
semantics. No target-language snippets enter this representation.

Checked quotient declarations are retained across theory imports, including
their projection, relation and original laws. `Source_quotient` finds and
revalidates the instantiated declaration by source type identity. It never
mistakes the predicate-valued comprehension carrier of a quotient for a native
datatype or a subtype.

A quotient with no selected representation is presented by its
representatives: an ordinary datatype whose one constructor is the projection,
with the host type as its field. The IR records only the quotient's `cases`
law, `⊢ ∀z. ∃a. z = q a`, as its evidence: the projection is exhaustive but not
injective, so a value has many presentations and nothing may compare two
presentations structurally. The backends derive no equality or order for it.
An operation the quotient package defined by lifting has, in the kernel's
record of its specification, one closed equation
`⊢ ∀x₁ … xₙ. f a₁ … aₙ = r`, each `aᵢ` a projection `q xᵢ` or a bare
variable; `Source_quotient_lift` recognises it by that shape, by the
constant's identity and never by name. `Functional_lower.lift` recovers it as
a single-branch split on each projected parameter, binding a representative,
with `r` at the leaf, and proves the correspondence from the specification and
the `cases` laws alone, so it holds whichever representative an implementation
presents. Respectfulness was the package's obligation when it defined `f`, and
is not needed again. Equality of quotient values is therefore executable only
through a source operation, such as a decidable equality defined by lifting;
clients of generated code must likewise not compare or inspect
representatives where the source does not. With an explicitly selected external carrier and
contract, generated OCaml and Rust hold quotient values as the carrier's target
type. The contract must describe a total, pure representation; it is an
external obligation, not a proof of target behaviour. Executable quotient
equality, projections and operations are not admitted by the carrier mapping
alone. A quotient declaration supplies no chosen representative and no
authority for a lifted native operation. A quotient carrier is normally written
without codecs, as the carrier mapping rules below describe, and may then sit
inside public and private composite and callable types alike.

`Source_quotient_operation` checks a supplied closed equation of an exact
source constant with either a projected result or a direct result, such as a
Boolean observation. Each distinct input is either direct or projected from
that quotient; their application order need not match the quantifier order.
An operation may have no inputs, as a quotient's zero does, when its equation
is unquantified.
The original law and representative expression are retained without beta
reduction. This correspondence alone grants no operational or
target implementation authority. A target profile can select the receipt:

```toml
[targets.native.quotients."Theory.operation"]
type = "Theory.quotient_type"
law = "Theory.representative_law"
```

The quotient's own projection, such as `fraction` taking a representative
pair to its rational, omits `law`: its reflexive law `∀p. q p = q p` makes its
input the representative. Its external function builds the target value of the
class of a representative, so a carrier that is not presented by its
representatives can still be constructed from them.

The same target must separately select the external quotient-carrier and
operation contracts. Other than for the projection, the representative
expression must be a saturated call to a named helper on the original inputs;
that helper remains a source-program dependency with an earlier operational
account. Native ABI checks apply to actual runtime operations, while every
selected source law, helper, and external contract remains validated and
reported. A Rust operation's parameters and results are scalars. An OCaml
operation's may be composite, such as the projection's representative pair or
a list of rationals, and cross in their generated representation, which the
OCaml compiler checks against the external code's type; a carrier with codecs
still crosses only whole. An operation whose signature holds a represented
carrier converts nothing else at its boundary, so its other values must be
ones external code, compiled apart from the generated module, can name: a
native scalar, a type variable, a function, or a native tuple, option, list
or array of such values. A generated variant, record or lazy codata type, or
a unary natural without a native natural ABI, is refused there, except where
the operation's declared type has a type variable, which external code takes
polymorphically, as an oracle `route : ℕ → α → α` passes on the answer it is
given. For other operations, values are checked by the OCaml compiler alone,
as `Fun.id` may implement an identity on a generated variant. Implicit
quotient equality and public composite conversions remain unsupported.

Comprehension types that no datatype or codata package claims are
subtypes of the IR over their carrier, recognised by kernel identity through
`Source_subtype`. A class's dictionary type is one: the comprehension of the
lawful bundles of its operations, over the class's operations record. Applying a comprehension's representation map is a
`Represent` node. A saturated call of a constant whose specification has
exactly the shape `rep (f x₁ … xₙ) = e` is a `Restrict` node: the carrier
value `e` is lowered in place of the call. The node retains the source element, the
characterisation `⊢ rep (f a₁ … aₙ) = e`, and membership `⊢ P e` from the
range law. Each IR lists its subtype instances with their declarations and laws.
`Functional_program.validate_execution` rechecks every restriction's evidence
against the guards in scope at that node. A comprehension with a selected view
is presented by the view alone. Both backends write any other comprehension
instance as its carrier type, so `Represent` is its element and `Restrict` its
value, with no conversion: the evidence already shows the value lies in the
range. Neither node grants native representation beyond the carrier's own.
A class-generic function therefore takes each dictionary as an ordinary
argument of its operations record, and a method reads its operation from the
record. The record's selector laws are internal to the class, not published
facts, so `Source_normalisation` adds them to its catalogue of selector
equations directly from the class. A constant characterised as an element of
a comprehension, such as an instance with `⊢ ∀d. rep (eq_list d) = bundle`,
is planned with the equation `c x̄ = c x̄`: its body is the restriction, so the
instance is emitted as the construction of its operations record from the
dictionaries of its context.

A local definition `let x = v in b` is an application `c v (λx. b)` of a
combinator whose checked definition is exactly `c = λa f. f a`. The
recursion packages share `Graded.Local_definition`, which recognises the
combinator from its definition. The IR lowers the application to a `Let`
node that evaluates `v` once, before `b`. This removes the combinator from
the globals and plan dependencies and treats the abstraction as a local
binding. Inside `b`, the equation `x = v` is a guard, available to
restriction evidence like a branch equation. Reconstruction rebuilds
`c v (λx. b)` exactly.

A codata type registered by the codata package is known to the IR only
through its observations. `Source_codata` finds its registry entry by the type
constructor's identity and instantiates the observations, the corecursor, its
computation laws and the coinduction principle at each used instance. An
observation applied to exactly its value and indices is an `Observe` node:
total, forcing at most one layer of its value. The observation is neither a
global nor a plan dependency. Each IR lists its codata instances with their
declarations and closed laws, and the plan inspects each observation's index
and result types inside the codata type. An observation used as a function
value, including as an export root, is selected as its own function, whose
equation is reflexivity and whose body applies it to its value and indices.
A source match on the view constructors of a codata type, such as a lazy
list's `Done` and `More`, is a `Match` of the value's view observation on
the layer datatype's constructors, whose guards keep the source's
`value = C fields`. A recursion account takes such a match apart through
the view's case combinator, with the view's computation, distinctness and
injectivity laws as facts and its exhaustion as a split rule, so a function
such as a lazy list's `take`, recursive in a natural, is admitted as usual.
The map the codata package builds for a nested observation's layer, which
a corecursor's computation law applies, is planned by its checked equations,
one for each constructor of the layer (`Source_codata.mapping`); a function
layer's map is presented by its own equation, and the map of its component
as a component of its own.
Codata equality remains unrepresentable.

A codata declaration without an external observation contract is placed by
`Functional_configuration` as one generic native type with a layer type
holding a field for each observation, an indexed observation being a
function of its indices. OCaml declares the type as its layer record under
`Lazy.t`, as `type 'a stream = 'a stream_layer Lazy.t and 'a stream_layer =
{ head : 'a; tail : 'a stream }`, and an observation forces one layer and
reads one field. Rust declares a newtype, `pub struct Stream<T>(StreamCell<T>)`,
over its named shared cell
`type StreamCell<T> = Rc<LazyCell<StreamLayer<T>, Box<dyn FnOnce() -> StreamLayer<T>>>>`,
with a `new` constructor taking the layer's thunk and `Deref` to the layer, so an
observation is a field read in place, `s.tail.head.clone()`, which borrows
the value and clones only its result. The package's coinduction principle is why a layer of
observations determines the value; laziness and sharing are target
properties, named in the assumptions rather than proved.

A function into a codata type whose package states one checked equation
for each observation of its result, a `cofun`'s copattern equations or a
corecursor's computation laws (`Source_corecursion`), is selected by those
equations instead of by its definition through the corecursor. It reifies
as a `Construct` node holding one field for each observation, and its
correspondence is the equations themselves, which by coinduction determine
the constructed value. OCaml delays the layer record,
`lazy ({ head = x; tail = s } : 'a stream_layer)`; Rust passes a thunk of
it to `new`, `Stream::new(move || StreamLayer { head: x, tail: s })`, an
indexed field being a shared callable of its indices. A construction that
calls itself needs an account of its calls before it is admitted: each
call must only be stored, as a recursive field, among a constructor's
arguments, as the body of a function a constructor's argument stores,
such as a request's continuation `λanswer. f (next answer)`, or as what a
nested observation's container map returns for a partial call, written either `m (f a₁ … aₙ) xs` or, as copatterns write
it, `m (λx. f a₁ … aₙ x) xs`. This account is a syntactic check of the IR,
not a checked theorem as a recursion's termination receipt is, so each
export naming such a construction lists its productivity among the
assumptions.

A nominal external codata observation contract can present one exact, ground
registered instance to one selected OCaml or Rust functional backend. It identifies
every observer by its typed source constant, retains the registered closed
corecursor laws and coinduction theorem, and supplies external carrier and
observer paths, with its full contract and paths included in mapping provenance.
Observer arguments and results must be ground first-order
native types without external conversions. Native clients must provide total,
pure and observationally coherent implementations; Rust cloning must preserve
the represented value. These target obligations are assumptions, not theorems.
This contract does not present a corecursor or certify productive constructions.
The provider is currently available through the OCaml mapping API, not profile
configuration.

`Functional_program.build` connects these expressions into one selected,
dependency-complete source graph. Each actual typed helper that the roots reach
through the globals of recovered IR, or that the selected equations of a refused
definition name, is recovered once; a selected helper that nothing reaches, such
as a case combinator whose every application the IR presents as a match, or the
combinator of a local definition, is not recovered. Optimised equation bundles
supply their own bodies. Symbols retain their documentation, declaring
contexts and implementation provenance. Progress includes
each source clause/decision leaf being proved. Ordinary failures preserve
independent successes and block transitive callers, retaining any earlier source
proof. An explicit dependency-first order covers the acyclic portion; remaining
cycles and their callers expose recursion obligations. A source theorem never
admits recursive native execution merely because the equation was checked.
`Plan.functional_selection` supplies the immutable selection input; selection
flags and constructor hints confer no proof authority. Actual source equations,
constructor identities, worlds and signatures are checked independently.

A retained source self reference grants no termination certificate for native
recursion. The bounded structural admission described below reconstructs its
own finite source call-model proofs. The native CLI uses the same general typed
pipeline for every source root. Nested helpers
are recovered once per actual type instance. Library receipts retain the proofs;
reports and manifests retain their certification and world information. Plans
also retain each declaring theory's local matching context, so private case
notation need not be exposed by an importing root. All source terms and proofs
are still admitted against the requested checked signature.

## Implementations and mappings

`Native_natural_model` validates source arithmetic using checked equations over
the initial natural constructors: addition zero/successor, powers of two
zero/doubling, and remainder zero/reset/successor. It reconstructs the actual
typed predicate definition and retains the original fact and derived laws.
Neither predicate names nor operation names grant meaning. Normalisation uses
the request budget, cancellation observer and conversion depth bound. This
model alone grants no representation, executable or native-code authority.

`Natural_operation` binds natural-number source operations for functional
lowering. The kernel constructors are always operations: `Zero` is the literal
`0` and `Suc` the successor. Other operations are bound only through the laws
of the natural presentation selected in the target's `mappings`, described
under the source declarations below, whose definitions were checked against
their constructor-anchored bodies when it was declared. The operation is the
law's actual argument after canonical instance dispatch, such as
`plus_nat.add`. The source's own literals `0` and `1` at `ℕ`, the values its
zero and one instances supply, are bound with the presentation as the decimal
literals a closed numeral gets. `Natural_numeral` finds those instances by
class and carrier, and their registered unfoldings and the code equations they
reach compute each literal to its successor form; that checked computation,
after the same dispatch, is the literal's evidence and fixes its digits. A
nullary natural that is not one of these literals, such as a definition whose
body is `Suc Zero`, remains a call. The equality's truth value must be that of the selected
Boolean presentation of its result, and the division's pair the constructor of
the selected tuple presentation, so each result is presented as the type a
backend computes natively. `Plan.build` binds this catalogue only when a
natural presentation is selected; otherwise `ℕ` keeps only its constructors.
Natural operations are opaque typed nodes in the functional IR, with ordered operands, and a
closed numeral is a decimal literal. When no natural presentation is selected, the registered
Peano datatype is retained for values and fields. Both functional backends lower the
kernel zero and successor operations and source matches to those constructors. Under a
selected natural presentation a source match keeps its `Zero` and `Suc` branches in the IR,
provided the catalogue binds the equality, the subtraction and the numeral one; otherwise it
is refused. A backend tests the value against the literal zero and binds the predecessor of a
nonzero one, the subtraction of one, which is exact there. A bare successor used as a value
is refused.
A saturated application of a datatype's eliminator that the IR keeps as an application, such
as an inner `case n of Zero ⇒ a | Suc m ⇒ b` or a clause's `if t then a else b` on a
computed Boolean, is a case analysis all the same: each backend compiles it as a match of its
scrutinee, or as the test of a presented natural, so only the branch taken is evaluated,
however much computing another would take. A handler's fields are the abstractions it opens
with; OCaml applies any other handler to fresh fields within its branch, while Rust keeps
such an application a call. A private eliminator left with no call is not emitted.
An explicitly configured natural target model lowers saturated operations and
partially applied binary operations to its external implementation. A
successor chain over a literal, as in `Suc (Suc 0)`, is written as the one
literal it denotes when the model supplies literals: the model's literal and
successor are both exact, so they agree on that natural. Supplied
operands are evaluated once before constructing a callback; Rust repeatable
callbacks clone captured naturals as needed. A missing model or required
operation is refused.
Native representation, precision and failure behaviour remain external obligations.

`Target_mapping_registry` retains source packages under nominal provider
identities. The unsigned provider retains checked range/roundtrip receipts and
static-width equalities separately from target storage requests. Its
`Native_mapping_registry` implementation validates those receipts; all selected
packages enter the same `Mapping.t` used by planning and native generation.
Alternative packages may coexist in the source catalogue. Selecting conflicting
representations for the same actual type fails without an implicit override.
Source view evidence grants neither primitive operation lowering nor native
correctness.

`Native_mapping_check` resolves explicit source model/view facts and reconstructs
the actual width equality with ordinary source proof methods. Current-world,
groundness and nominal identity checks apply to the source type, map terms and
every retained witness. The source library supplies word4/5/19/32/64 view facts;
source declarations publish checked packages selected through the ordinary
target mapping configuration. Primitive operations require their own evidence.

`Equation_bundle` supplies named immutable equation selections through the
library API. Entries bind actual typed constants to closed, signature-admitted
theorems and provenance. `Equation_bundle.presentation` recovers typed
variable/constructor clauses from those selected equations for functional
recovery, so an optimised body replaces the original declaration body. This is
still an untrusted proposal: source correspondence is reconstructed separately,
and incomplete, nonlinear or non-constructor patterns cannot acquire compilation
authority merely from equation membership. The initial interface accepts universally quantified
equations and conjunctions, refusing logical premises rather than treating them
as executable guards. Duplicate names and overlapping declaration selections
fail before planning. Type schemes instantiate at actual requested constants;
an unsupported instance fails without falling back to declaration equations.
`Plan.build ~implementations` uses the instantiated selected terms for its
dependency graph and reports bundle provenance on symbol transitions. The
shared functional pipeline independently reconstructs correspondence for the
selected replacement.

Declare an implementation in the export profile using visible checked facts:

```toml
[implementations.fast_flip]
constant = "Example.flip"
equations = ["Example.flip_optimized"]
```

Add `implementations = ["fast_flip"]` inside each existing target table that
should use it. Targets without that selection retain declaration equations.
Names resolve through the loaded theory namespace; private facts do not become
visible through export configuration, and a fact's owner must be imported.
`Profile.implementation_selection` resolves a target's selection; the export
command, and any caller that plans a profile's roots itself, passes it to
`Plan.build ~implementations`. Each selected bundle's origin is its table, so
missing facts and conflicting selections are target failures at the table that
made them. Dotted keys that introduce implicit target or implementation tables
participate in validation too.

Coverage and termination are not consequences of a bundle's equation theorems.
The general implementation interface must add correspondence facts and actual
selected-program obligations, including guarded and recursive components. A
reflexive equation is not an executable implementation simply because it is
proved. Richer replacement and representation facilities must retain that
distinction.

Target mappings are structured packages for types, constructors, functions,
constants and operations. Packages describe source/target representation
relations, supported type instances, arity, evaluation requirements, ownership,
effects, failure behaviour, imports, capabilities and semantic obligations.
Precedence and binding are target-AST structure, not unchecked format strings.
Opaque handwritten code requires an external contract unless its behaviour is
established against the relevant model. Includes reserve all names they export.
Integer overflow, division domains, equality, partiality and exceptions need
explicit treatment; they cannot inherit an accidental host-language meaning.

`Mapping` supplies immutable typed operation and representation packages. The
shared typed pipeline accepts external function/value operations for recovered
first-order roots and helpers. Without a conversion package, these operations
use the generated data representation. Every mapped source still needs its
actual source correspondence and operational admission; an external contract
cannot admit a selected self-equality or an unproved cycle.
Typed API packages address actual type instances; profile type names currently
select nullary source types. Unused, foreign and mismatched-instance operations
fail rather than being ignored: a bare name maps the schematic declaration,
which is refused when the roots call only its instances. External representation conversions support
scalar first-order programs whose recovered datatypes use validated
`Native_boolean` layouts. A carrier with codecs is converted only where a
boundary sees it whole, as a parameter or result of an emitted item; one inside
a composite type, a datatype field or a callable type of an emitted public item
or external operation is refused, naming the item and the component, at the
selected conversion contract when it carries a source range.

Profile operation keys can select distinct actual instances of one declaration,
for example `"Example.identity : Example.flag → Example.flag"`. Type syntax and
qualified names use the checked theory's ordinary parser and nominal namespace;
bare names preserve their original schematic type. Multiple selected instances
can coexist, while aliases of the same actual instance conflict. Invalid names,
types and non-instance annotations are reported at the selector key, including
quoted keys in implicit dotted tables. Contract provenance retains the separate
contract binding, and mapping reports show each instantiated source type.
Selecting a nominal constant supplies no missing equation evidence or
operational admission.

```toml
[targets.rust.operations."Example.identity"]
path = ["core", "convert", "identity"]
kind = "function"
contract = "Total pure Boolean identity under the selected representation"

[targets.rust.types."Data.Boolean.Basic.bool"]
path = ["bool"]
to_native = ["core", "convert", "identity"]
from_native = ["core", "convert", "identity"]
constant_safe = true
contract = "Both conversions are total pure inverses on the represented carrier"

[targets.rust.types."Arithmetic.Rational.Basic.rat"]
path = ["graded_rational", "Rational"]
contract = "The runtime's normalised rationals represent the source quotient"
```

An oracle is mapped like an operation, in an `oracles` table with a `path`
and a `contract` but no `kind`. It may replace only a constant declared with
`def NAME [oracle]` (see [definitions](../../docs/language/definitions.md)),
and the profile is refused, with `export.mapping.oracle`, at any other
constant. Its code need not compute the constant's definition: it returns
some value of the constant's type, without effects or failure, within the
work hook of its scope, and whatever uses that value must check it, as a
certified search checks the certificate it builds from a hint. The manifest
lists oracles under their own heading, "Oracles (no semantic contract)",
after the operations, and the export's digest covers the reference
definition as it covers every declaration the roots reach.

```toml
[targets.ocaml.oracles."Optimisation.Linear.Simplex.hint : …"]
path = ["Graded_lp", "hint"]
contract = "A floating-point hint: any rows and weights are acceptable"
```

A carrier entry has one of two forms. A carrier with an ordinary backend
representation, such as the Boolean type, gives the codecs `to_native` and
`from_native` together, with `constant_safe` only beside them. An opaque
quotient carrier, whose values generated code reaches only through mapped
quotient operations, has no ordinary representation: its target type is its
representation, so it omits all three and nothing converts at any boundary.
A carrier may also give `decimal` and `of_decimal` together, total pure
inverses between its target values and the decimals of `Term_view`
numerals, by which OCaml term codecs write and read it; an export without
term codecs, and every Rust export, refuses them.
Omitting the codecs elsewhere is refused, and so are identity codecs on a
quotient carrier, so each carrier has one spelling. Codecs on a quotient
carrier remain supported for a genuine conversion between two target
encodings, such as a complemented Boolean quotient whose codecs both negate;
such a carrier then obeys the whole-boundary rule above, except that an
opaque quotient may sit inside the composite types of private items, whose
values never leave generated code.

Paths contain identifier components, never source templates. Backends check
their own qualified-path syntax; Rust uses absolute external crate paths or an
explicit `crate` prefix. OCaml refuses generated modules which would shadow a
configured external module. Operation kinds are `function` (default) and
`constant`; the latter requires a nullary source. An explicitly mapped operation
receives represented arguments and returns its native result directly, without
a conversion round trip. Ordinary generated definitions decode each incoming
scalar parameter once through `from_native`, including unused parameters, and
encode their computed result through `to_native`. Generated helper calls adapt
arguments and results at each helper's boundary. OCaml captures an internal
partial helper application's supplied arguments and their encodings once,
before creating its closure. Rust supports partial applications only under
the callback and ownership restrictions described below. Helper-call
conversions stay inside their source branch. `to_native` maps an ordinary backend
Boolean to the configured target type; `from_native` maps the represented carrier
back to an ordinary Boolean. A generated Rust constant additionally requires a
constant-capable lowered initialiser and `constant_safe = true` for its
`to_native` constructor. This flag gives no constant-evaluation guarantee for
`from_native`; dependent constant aliases whose initialiser needs decoding are
refused. An explicitly mapped native constant is forwarded without a generated
conversion.

Operations and conversion functions use qualified module/value paths in OCaml
and absolute external crate/value paths or explicit `crate` paths in Rust. Generated OCaml
modules and compilation units cannot shadow the selected external module; a
Rust mapping cannot delegate to one of the generated wrappers. Operations
receive the complete exposed argument list, curried in OCaml and uncurried in
Rust. A nullary `function` uses a unit/empty-argument call, while `constant`
uses a native value reference. Original source documentation, requested
placement and visibility remain attached to the generated declaration. Mapping
contracts appear in the generation report and candidate's external assumptions;
delegation gives no native or serialised-byte proof.

Contracts must state totality, purity and correspondence to the actual source
declaration/representation. They remain external obligations, visible with
source positions in reports and manifests. Conflicting aliases are detected
after nominal resolution. Mapping selection does not grant native proof
authority, erase source worlds or discharge compiler/linkage requirements.
External dependencies must be supplied when integrating the generated units;
native validation does not discover or build handwritten source. Standard-library
operation paths can compile with generated artefacts alone. A custom implementation
needs its separately supplied native dependencies; absent dependencies are recorded
as compiler failures during `--validate`, retaining the compiler's diagnostics.
Candidate external assumptions record this dependency boundary alongside each
named operation contract.

The default world is constructive `I`. Higher worlds and unresolved identities
are surfaced, not erased. Logical `prop` is not a machine Boolean: a definition
whose result is a proposition is refused, since computing it requires an
executable Boolean and checked reflection. A proposition elsewhere, such as the
comparison field of an order class's operations record or a datatype's
proposition field, or a set such as the universe a dimension class reads its
count from, has no computational content. No computation inspects it, so
it is erased and presented by the unit type, and nothing inside it is a
dependency. Abstract types require an admitted representation.

### Selecting checked source packages

Save this checked source as `Mapped.grd` in a theory root where the library
imports are available:

```graded
theory Mapped where
import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension
/// The four-bit words in the natural model, at their proved dimension.
lemma nibble_representation:
  shows natural_representation plus_nat.add powers_of_two (mod) 4
    (unsigned : word 4 → ℕ) (from_natural : ℕ → word 4)
using word_natural_representation[where α = 4]
by simp
/// A checked four-bit source view with separate target storage requests.
native_mapping nibble_view : word 4 where
  unsigned_bitvector 4
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
  certificate nibble_representation
  target rust unsigned 32
  target ocaml unsigned 32
/// Preserve this four-bit value.
def preserve : word 4 → word 4 where preserve value = value
/// Forward to the same checked source identity.
def forward : word 4 → word 4 where forward = preserve
```

The declaration registers actual typed maps and source proofs in the general
package catalogue. Normal checked document processing reconstructs its width and
view evidence; a raw parsed command cannot register a package. Select that
package explicitly for each target in `mapped.toml`:

```toml
version = 1
theories = ["Mapped"]
roots = ["Mapped.preserve", "Mapped.forward"]
[targets.ml]
profile = "ocaml-5.5-v1"
mappings = ["Mapped.nibble_view"]
[targets.rs]
profile = "rust-2024-v1"
mappings = ["Mapped.nibble_view"]
```

Run the same general planner and generator:

```sh
graded_cli export plan --root path/to/theories --profile mapped.toml \
  --json mapped-plan.json

graded_cli export generate --root path/to/theories --profile mapped.toml \
  --output generated-mapped --external-contract --validate \
  --json mapped.json --events mapped.jsonl
```

This profile exposes both functions as `Int32.t → Int32.t` in OCaml and
`u32 → u32` in Rust. The native containers carry unsigned bit patterns;
entry normalisation retains the low four bits. A native input of 16 produces
0, and an all-ones container produces 15. Function documentation is emitted on
the native declarations. Source type and package documentation remain in the
companion document.
The report retains the selected package, actual source type, declaration and
individual manifest selection locations, and actual witness worlds.

Validation requires compilers accepted by both selected compatibility profiles.
`--validate` compiles the generated units and records the compiler observation
and build result. It does not prove native execution or serialised bytes: the source correspondence can be
certified while `nativeModelChecked`, `serializedBytesChecked` and publication
`certified` remain false. The native clients in the export regression also run
the boundary values above; these checks supplement the source proofs.

The example uses scalar identity functions and named helper aliases. More
generally, both backends accept scalar word functions: every parameter and the
result has a selected view, possibly different ones, and the body combines
those parameters, selected checked source operations and saturated calls of
earlier scalar word functions. Each narrow-view parameter that the body uses is
normalised once on entry, and every helper result is already normalised, so
operands are never masked twice. Calls of checked unary identities are
eliminated; calls with several arguments are kept. Per-backend storage
capability and supported-body checks apply.

A storage request lists the containers a backend may use, in strictly
ascending order of bits, and each package uses the first one that holds its
logical width. `Backend.S.unsigned_capacity` states the widest logical width
each container holds under the selected profile, and the export command passes
it to mapping configuration. Rust holds 8, 16, 32 and 64 bits, as `u8`,
`u16`, `u32` and `u64`. OCaml holds 32 bits as `Int32.t`, 64 bits as
`Int64.t`, and at most 62 bits in the 63-bit immediate `int`. Every value
stored in an `int` is then non-negative, so the generated code uses the ordinary
integer operators (`+`, `land`, `<`) and needs no unsigned comparison. The
narrowing follows from the choice: a container exactly as wide as the logical
width holds it exactly, and a wider one masks the low bits. A width above every
listed container, or above every container the backend can use, is refused
with the request's source location; a value is never moved silently to a
container the request does not list.

A view family covers every ground instance of a source type with type
parameters, declared over a class context as a definition is:

```graded
/// The words of every finite dimension.
native_mapping word_view : dimension α ⇒ word α where
  unsigned_bitvector (dimension_of (univ : set α))
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
  certificate word_natural_representation
  target rust unsigned 8 16 32 64
  target ocaml unsigned 63 64
```

Its width is a term over the class dictionaries, and its certificate
quantifies them. Declaration checks the certificate at the dictionaries; no
width exists yet. Selecting the family in a profile's `mappings` keeps it as a
family. When the planner reaches a ground instance such as `word 12`, it
instantiates the family in its declaring theory: it resolves the canonical
dictionary of the instance, evaluates the width with that theory's simplifier
to a numeral, and proves the width equal to it in the kernel. The result is an
ordinary ground package, rechecked like a declared one, with its own container:
`word 12` uses `u16` and `int`, `word 64` uses `u64` and `Int64.t`. An exact
ground package at the same type takes precedence; two families covering one
type conflict. An instance that still has a type variable, such as `word α`
in a definition generic over its dimension, has no static width and so no
view: it keeps the presentation its type has without one, for a word its
comprehension over the naturals. A family over exactly one class dictionary
also presents that dictionary at run time by its width: `dimension α` is the
natural `dimension_of (univ : set α)`. Code generic over the width receives
that natural as its dictionary parameter, a term that is exactly the width at
a dictionary becomes a `Measure` node reading it, and the dictionary has no
other runtime content, so any other use of it is refused. A dictionary built
by instances and held as a value, such as the `dimension` superclass field of
a `float_format` instance, is a `Present` node: its width with the instance's
operation dispatched. A closed one is computed by the specialised call; one
built from dictionary parameters, such as the superclass field of an instance
over class-constrained parameters, calls the instance's operation with those
parameters' widths. Rust declares no
type parameter for a variable that only indexes such a carrier. A ground dimension that does not evaluate to
a numeral is refused with `export.mapping.width`, and a width no listed
container holds with `export.mapping.storage`. A ground declaration remains
the per-type override.

With a view family selected, operations on its instances are discovered by
their checked shape rather than selected by hand. A call of a constant head,
after any dictionary prefix, on two operands of an instantiated view type with
that result type is a candidate: the head applied to its prefix is proved an
unsigned addition from its own selected source equation at that instance, as
an explicitly selected receipt is. A success becomes an ordinary operation
node; a refusal leaves an ordinary call. Each candidate is attempted once per
instance entry, so `x + y` costs one proof at `word 12` and another at
`word 64`, and nothing is stored per width. Explicitly selected receipts are
matched first and keep precedence, and discovered receipts are revalidated with
them. Without a family, selection is exactly the explicit one.

A call of a class-polymorphic helper at closed dictionaries, such as `double x`
at `word 12` inside `double12`, is planned as its own symbol: the helper applied
to that dictionary prefix. `Source_specialisation` proves its equations by
instantiating the helper's selected equations at the dictionaries, and
the specialised symbol then has no dictionary parameter, so its operations are
discovered at the instance's view and nested polymorphic calls are specialised
in turn. A helper's single equation may bind values in its body, as the
handlers of a case analysis do, but must not mention the helper itself. Each
prefix is specialised once per plan, and no dictionary constructor is planned. Layout names a specialisation after its helper and the
types its dictionaries are instances at, a numeral type by its numeral
(`double_12` and `double_64` for two widths), with the ordinary collision
suffix only as a last resort; a bare symbol selector places every
specialisation of its helper. An unconditional pattern-equation family may
also be specialised without reducing its bodies. Recursive calls must be
saturated, retain the same dictionary prefix, and occur outside beta redexes;
their structural recursion is certified separately. Unsupported selections keep
their dictionary arguments, which still need a representation. A saturated
helper may take first-order callbacks: specialisation replaces only its registered
dictionary prefix, keeps callbacks as ordinary parameters and does not beta-reduce
its source body. Callable representation and execution still require the separate
backend and termination checks. An unsaturated helper with callable parameters
remains refused.

The backends lower a selected unsigned-addition node to native modular
addition using `Int32.add` or `Int64.add` in OCaml and `wrapping_add` in
Rust. They mask the result for a narrow view. Each backend revalidates every distinct
selected operation through `Unsigned_addition_native` before emitting it; the
emitted arithmetic is an external contract, not a native semantics proof. Other
arithmetic, comparisons, bitwise operations, shifts and source literals still
need their own operation receipts and refuse. Constructor inspection,
composite or callable boundaries, and explicit datatype layouts for a selected
opaque type remain refusals.
A view certificate supplies no operation implementation or selected-body
termination evidence. Selected equations still pass ordinary source and
operational admission.

`Language.Extraction.Mappings.UnsignedWord` supplies the replaceable view family
`word_view` over the words of every finite dimension. Importing it makes the
family available; select `Language.Extraction.Mappings.UnsignedWord.word_view`
through the same `mappings` array. Each width it reaches takes the smallest
Rust primitive that holds it, and the OCaml `int` up to 62 bits and `Int64.t`
above. Its certificate,
`Language.Extraction.Mappings.Word.word_natural_representation`, certifies the
words of every dimension; a ground package proves its own certificate from it
at its numeral type, as `nibble_representation` does above.
Other checked source types can use this provider when their actual maps, width
and certificates satisfy its laws. Unknown providers and conflicting selections
are diagnosed at their configuration sites.

A `native_mapping` whose first clause is `boolean`, `option` or `tuple` presents
a datatype as the target's own Boolean, option or tuple:

```graded
/// Booleans are each target's own Boolean.
native_mapping boolean : bool where
  boolean False True
  reflection lift
  conjunction boolean_conjunction
  disjunction boolean_disjunction
  target rust boolean
  target ocaml boolean

/// Optional values are each target's own option.
native_mapping option : maybe α where
  option Nothing Just
  target rust option
  target ocaml option

/// Pairs are each target's own tuple.
native_mapping tuple : α × β where
  tuple pair
  target rust tuple
  target ocaml tuple
```

The source type must instantiate a checked datatype declaration, and the
written constructors must be exactly its constructors: false then true, absent
then present, or the one constructor of at least two fields. The datatype's
exhaustion theorem is retained as evidence. A Boolean also names its reflection
into propositions, whose laws `lift True = ⊤` and `lift False = ⊥` are proved
from its own checked equations, so the polarity never comes from a name. A
Boolean may then bind its connectives, conjunction before disjunction, each to
a fact such as `conjunction_law (&&)` from `Language.Extraction.Connectives`.
The law constant's checked definition must be exactly the short-circuit body
rebuilt from the presented false and true values: the deciding first argument
gives the result, and otherwise the second argument is the result. A
saturated call of a bound connective runs as the target's own `&&` or `||`,
which evaluates the second operand only when the first does not decide. An
option may likewise bind its alternative, after its constructors, as
`or_else maybe_or_else`, a fact `alternative_law or_else` whose law constant
is defined as exactly

```graded
def alternative_law : (maybe α → maybe α → maybe α) → prop where
  alternative_law choose =
    ((∀b. choose Nothing b = b) ∧ (∀x b. choose (Just x) b = Just x))
```

over the presented absent and present constructors. A saturated call of the
bound alternative, at any instance, runs as a match on its first operand whose
absent arm is the second operand, so the second operand is evaluated only when
the first is absent; an ordinary function's arguments are evaluated before the
call. Each `target` clause restates the presentation for one backend. A
profile selects a presentation by name in a target's `mappings`, and a type is presented as
the target's own Boolean, option or tuple only through a selected
presentation; nothing is recognised by its name or selected implicitly. A
profile may put `mappings = ["Language.Extraction.Mappings.Boolean.boolean"]`
at the top level to select the same package for all targets. A target's own
`mappings` replaces that default; use `mappings = []` there to disable it.
Selections still require the package to be imported and checked for each
backend. The present
constructor of an option may hold a value of any type, so `data reply = Silent
| Said flag` can be presented as `flag option`. Two selected presentations
covering one type are a conflict.

A `native_mapping` of `ℕ` whose first clause is `arbitrary_precision` presents
the natural numbers as each target's arbitrary-precision naturals, and binds the
operations implemented natively to checked law facts, in role order:

```graded
/// Naturals are each target's arbitrary-precision naturals.
native_mapping natural : ℕ where
  arbitrary_precision
  addition natural_addition
  subtraction natural_subtraction
  multiplication natural_multiplication
  equality natural_equality
  comparison natural_comparison
  division natural_division
  numeral natural_numeral
  target rust arbitrary_precision
  target ocaml arbitrary_precision
```

Each fact must state a law constant of its operation, and that constant's
actual definition must be the constructor-anchored body rebuilt from `Zero` and
`Suc`: recursion on the first argument for addition and for multiplication over
the bound addition, reflection of equality for the test, the binary reading of
numerals over the bound addition, and, for division,
`∀n d q r. divide n d = (q, r) ⇒ euclidean_division addition multiplication n d q r`,
whose Euclidean decomposition has its own checked definition with quotient zero
and remainder `n` at divisor zero. The equality test's truth value is that of
the one Boolean presentation of its result in scope, and the division's pair
the constructor of the one tuple presentation of its result; a missing or
ambiguous presentation is refused. A presentation lists only the roles it
binds. Selecting it binds those operations for `Natural_operation`. To supply
the corresponding external implementation, configure each target separately:

```toml
[targets.native.natural]
type = ["graded_rational", "Natural"]
literal = ["graded_rational", "natural_literal"]
small_literal = ["graded_rational", "natural_of_small"]
successor = ["graded_rational", "successor_natural"]
add = ["graded_rational", "add_natural"]
multiply = ["graded_rational", "multiply_natural"]
contract = "Exact unbounded naturals and source operations; allocation succeeds"
```

The example uses the Rust runtime crate. OCaml uses its own qualified module
and type paths. Supply the roles the program uses.
A missing implementation for a required role prevents generation.

| Keys | Contract |
| --- | --- |
| `literal`, `small_literal` | Parse non-empty decimal digits or construct a natural directly from a `u64` in Rust or a non-negative `int` in OCaml. |
| `successor`, `predecessor`, `add`, `subtract`, `multiply`, `divrem` | Implement exact natural arithmetic. |
| `equal`, `compare` | Test equality and less than or equal to, respectively. |
| `low_bits` | Return the low 64 bits as a Rust `u64` or an OCaml `Int64.t` bit pattern. |
| `index`, `of_index` | Convert a natural to an optional array index and an index back to a natural. An index too large for the target gives `None`. |
| `slot` | Convert to an OCaml array index, using `max_int` for an out-of-range natural. |
| `decimal` | Write decimal digits for an OCaml term codec. |
| `is_small`, `to_small` | For a hybrid OCaml representation: test whether a natural is held as an unboxed `int`, and read such a natural as that `int`. |

When `small_literal` is available, the generator uses it for literals that
fit the native type, avoiding a run-time parse.
Subtraction and predecessor truncate at zero, `compare` tests less-than-or-equal, and division
by zero returns quotient zero and the dividend as remainder. Equality and
comparison return the selected native Boolean; division returns the selected
native pair. In Rust, `equal` and `compare` borrow both operands, as in
`equal_natural(&n, &m)`. The `index` operation also borrows its argument. The explicit contract is reported as an external assumption,
not a proof that the runtime implements it. Matching a mapped natural uses the
`literal`, `equal` and `predecessor` roles.

An OCaml natural table may also say `representation = "hybrid"` (the default
is `"external"`). The model's type must then hold every natural that fits an
`int` as that `int` itself, unboxed, and no other value unboxed, as Zarith's
integers and `Graded_rational.natural` do, and the table must give the
`is_small`, `to_small` and `small_literal` roles, so that the generated code
asks the runtime, and never reinterprets a value of the model's type itself.
The generated unit declares a
support module, `Hybrid_natural`, first among its items and in its interface,
and every natural role except the decimal `literal` calls it. Each of its
operations tests whether its operands are unboxed and computes on them with
native `int` arithmetic wherever the result cannot overflow (a sum is tested
for a negative result, factors are bounded by 2^31, a divisor must be
nonzero), and otherwise calls the role's own operation. Because the module is
in the generated unit, these paths are inlined into the code that calls them
even when the runtime library's interface is compiled opaquely, as Dune's
development profile compiles every library. The representation is recorded
in the export's mapping metadata and its manifest assumptions. A Rust natural
that fits a `u64` is a variant of the runtime crate's own type, which
generated code does not inspect, so the Rust backend refuses the hybrid
representation.

A `native_mapping` whose first clause is `recursion` declares the finite
evaluation model that runs selected recursive definitions, stated over its
computation datatype at two distinct type variables:

```graded
/// Selected recursive definitions run by finite evaluation.
native_mapping model : computation α β where
  recursion evaluates
  return evaluates_return_iff
  recur evaluates_recur_iff
  calls evaluates_calls_iff
  results call_results_nil_iff call_results_cons_iff
  bind evaluates_bind_iff
```

The datatype's first three constructors, in declaration order, return a value,
make one call and make a list of calls; the list type is the one the third of them
holds, and its two constructors are taken from its declaration. The relation
and the constructors must have exactly the types of the
`Language.Extraction.Recursion` model, up to a renaming of their type
variables. Each law is a closed theorem within the requested grade: an
evaluation law mentions the relation and its own constructor, and the two
results laws their own list constructors. Their meaning is checked by the
kernel proofs that use them. A model has no targets. The library declares
`Language.Extraction.Recursion.model`, and code generation takes the
computation type, its constructors, the list of pending calls, the relation
and every law from the one model package visible to an export, never from
library names.

A model may additionally declare a fourth constructor of type
`α → (β → computation α β) → computation α β`, and a final
`bind bind_law` clause after `results`. Its evaluation law sequences the
recursive input with evaluation of the continuation at that call's actual
result. The constructor and closed law are an explicit capability; an
independent-call model without them does not admit dependent continuations.
Registering this capability grants no execution evidence by itself: the
exporter still has to reconstruct finite evaluation and exact source
correspondence for the selected body.

A tuple pattern `let (a, b) = v in t` is the local definition
`c v (uncurry (λa b. t))`, whose continuation is no abstraction but the pair's
eliminator awaiting its scrutinee. The functional IR presents it as the
definition of a fresh value and a case on that value by the eliminator of its
datatype: each handler takes its constructor's fields by its own binders, and a
nested pattern such as `(a, b, c)`, `uncurry (λa. uncurry (λb c. t))`, cases on
its last field in turn. The IR rebuilds the source from the eliminator and the
handlers without the added abstractions, so its correspondence is exact. A
target so evaluates the pattern as a `let` and a `match`, and neither the
ownership analysis nor a step sees a callback: the self calls in the branches
stay within the definition, and a pattern of a call's result is sequenced as a
directly bound call is, by the model's `bind`.

A recursion through a function-space field calls the function at a whole
family of inputs, which no finite list holds. Its model is a second kind,
whose clauses name a `settle` and a `branch` law in place of the finite
model's four:

```graded
/// Recursions through a function-space field run by branching evaluation.
native_mapping branching_model : branching α β ρ where
  recursion branch_evaluates
  settle branch_evaluates_settle_iff
  branch branch_evaluates_branch_iff
```

Its computation datatype is stated at three distinct type variables, the
inputs of the calls, their results and the branch indices, and its two
constructors, in declaration order, settle on a value and branch, as
`Branch : (ρ → α) → ((ρ → β) → β) → branching α β ρ`. The relation and the
laws are checked as the finite model's are. The two kinds are separate
packages, so an export that sees one model of each kind takes each where a
step needs it. The library declares
`Language.Extraction.Recursion.branching_model`.

An unsigned view may also name the finite evaluation law of its arithmetic
model's addition, after its `model` clause, as
`evaluation add_evaluates_model`. The law must be a closed theorem stated under
the certificate's own predicate applied to three variables, so that it holds of
every model. The proof that uses it checks its conclusion. Code generation
takes finite addition evidence only from this declared law: a view without one
has none, and every reference that needs that evidence is refused.

## Extensible backends and idiomatic output

`Backend` is an immutable open registry of first-class implementations, not a
closed target enumeration. Its current contract covers compatibility profiles,
private settings, capability requirements, reserved names and documentation.
A test registers and plans a third language without changing CLI dispatch.
Settings and capability hooks receive the selected compatibility profile.
One language backend can therefore choose its lowering and serialisation
settings separately for each supported compiler baseline or language edition.
Generation and native validation configure against that same profile.

The optional `Backend.S.generator` package accepts the shared checked typed
program and explicit value/datatype/constructor bindings through `Generator.S`.
OCaml and Rust implement this one contract independently. A planning-only
backend may omit it. Each generator owns its private native AST, name policy,
lowering, serialisation and mapping-provider support under the selected profile.
All selected entries pass the actual generator's support hook; support grants
no source proof or native execution authority. There is no frontend target
switch or separate Boolean native generator.

Before it is written, each native form is checked for well-formedness. The
form keeps paths and literals as strings and operands as lists, so a defect of
lowering could otherwise surface only as output that does not compile.
`Ocaml_check` states the invariants of the OCaml form. `Rust_check` states
those of the Rust form: locals read where they are bound and captured, paths
that name generated items, operand counts, values used as the kind of value
they are, matches covering each constructor once, no use of a value after its
move, distinct names, and layouts that fit their constructors. A faulty Rust
form is refused with `export.rust.form`, naming the generated item and its
source declaration. The check is no type checker: what the form does not
determine, such as the result of an external function, it leaves to the
compiler.

The initial `Ocaml_functional` implementation emits ordinary algebraic datatype
groups, curried functions, helper calls, closures and constructor matches. It
supports recursive data, polymorphic functions and datatype instances, while
recursive function execution still requires its separate admission evidence.
`Functional_recursion` constructs that evidence for selected implementations
with finite batches of independent self calls per reached branch. The result
may be a function, such as the partial map `α ⇀ β` that `restrict_list`
builds by updates: the execution evidence equates whole results, so a
function result needs no separate account. A restriction into a subtype, such
as the finite map that `finite_of_list` builds by overrides, stands for its
source element, in which the value of each call within its carrier value
replaces that call's source term. The structural input is the first datatype parameter, in any
position, that every self call replaces by an immediate recursive field of a
match on it, so `map f (Node l x r)` recurses on its tree after the function.
Within a further match on such a field, the constructor applied to that
match's fields is the field itself, as the as-pattern of
`last (_ # ((_ # _) as t)) = last t` binds it.
A parameter passed unchanged to every self call, of any type and functions
included, is closed over by the source computation. A parameter some call
changes is an accumulator: each step receives the right-nested Prelude tuple
of the input and its accumulators, as `foldl f e (h # t) = foldl f (f e h) t`
does with `e`. The proofs bind the structural input outermost, so its
induction hypothesis holds at every accumulator; an accumulator computed from
another self call's result is refused. A step that cases on another value,
such as a Boolean test choosing between calls, is taken apart by that
datatype's split rule. The induction runs over a step function known only by
its value at each constructor of the input, and the actual body is then shown
to be that function by reflexivity. An induction hypothesis about the step at
a field's state, such as `alternate False xs` for a Boolean accumulator the
step tests, therefore applies as written, before the body's own case on the
accumulator is reduced. The step and its defining equations are fixed before
the induction, so that each hypothesis is the exact result at a smaller input,
a rewrite rather than a statement under the defining equations. Each induction
case is then proved one branch of the step at a time. The step's evaluation and
the source's value case on the same tests in the same order, so the simplifier
splits their equivalence whole on its first test, one split at a time, and each
case it leaves is proved apart, assuming its own path condition. A later test
then splits only its own branch, where splitting the whole proposition on every
test would copy each case beside it and double the cases at each test of a
tree. A first test on a variable the simplifier keeps outside its split scope,
such as the field of a field that nested patterns bind, is split explicitly
before the simplifier splits anything: the simplifier would otherwise split
the tests within that test's branches first, each hoisted over every other
branch. A value of the input's type is split so only where no induction
hypothesis mentions it, such as a list within an element of the input list,
which no call state holds. A branch with no test left is closed by simplification and, failing
that, by search. It reconstructs the actual selected IR
as a computation of the recursion model package and uses checked datatype
induction to prove both finite evaluation and its exact result. Exactly one
model package must be visible in the retained declaring context, or else in
the current theory; two visible models are refused rather than chosen
between. A state of several components is a right-nested tuple of the
foundation's own products. Receipts
bind the actual selected equations, typed source, reconstructed body and
source correspondence; consumption rechecks their signature and world.
An original termination theorem or recursion hint grants no such admission.
A call whose input is no field of the matched input, such as one on a
coordinate of a decoded pair, is admitted by the function's checked
functional induction instead, which ranges over all its parameters in
declared order: those passed unchanged come first, then the input, then the
accumulators. Its predicate is the exact-result statement over the
parameters, and only that predicate's applications are reduced.
Batch inputs retain source order and multiplicity, including repeated calls
on one field. The checked result-list relation enforces their exact arity;
the total continuation returns the actual first result on other list shapes,
which evaluation cannot supply. Single calls retain the original `Recur`
model. Top-level matches compile separately for each reached branch. Calls
inside embedded case branches are refused rather than evaluated together.
Helper calls, selected source operations such as the natural successor,
invocations of stored or selected callables and source lambdas without self
calls are pure terms of the source computation. The receipt does not account
for their execution: every such global needs its own earlier operational
account in the dependency order, and every operation its validated selection,
so a helper calling back into its caller leaves both in an unproved cycle. A
self call inside a source lambda escapes the computation and is refused,
unless a selected nonrecursive helper consumes the lambda, as `Sum.bind`
consumes its continuation: the step's analysis then expands the helper's body
around it, and the call sits in the helper's own case branches. A tuple
pattern's handler `uncurry (λa b. t)` is consumed alike, and its `uncurry` is
expanded in turn once the helper applies it.
Result-dependent call inputs require further operational accounts and are
refused. Schematic constructor copies use the same induction proof.

Functions that call one another, such as those of `fun f … and g …`, are
admitted together. The program finds each call cycle among the recovered
definitions and gives all of its functions one joint account: they run as one
computation of the model, whose state holds one list of the model for each
function, as does its result. A call of the `i`th function is the state whose
`i`th list holds that function's own state alone, the tuple of its
structural input and all its other parameters, with every other list empty,
and the `i`th function's value comes back alone in the `i`th result list. A
result found in another list is passed on unchanged, which evaluation never
does, so no value of any type is invented. Each function's structural input
is its first datatype parameter that its body matches; the inputs are sorts
of one group of datatypes declared together, whose joint induction proves the
functions of every sort at once, or all one datatype. Every call, whether of
the function itself or of another function of the cycle, passes a recursive
field of the input its caller matched, a field of a sibling sort counting as
recursive. Each function's receipt binds the whole cycle and the joint body,
and validation rechecks a cycle once, at its first function. The functions
of a cycle are placed together in the program's order once all of their
other dependencies are. This source call-model evidence certifies neither native execution nor
emitted bytes.

A nested datatype, which stores itself in a container such as the list of a
rose tree's children, is exported as its container holding the datatype, and
the case analysis of such a type is exported like any other. A function may
recurse through the container's public map, as `map (f fixed) children` with
its structural input last and every other parameter passed unchanged, when the
container is the recursion model's own list. The step then cases on the
children: without any it returns, the map being empty, and otherwise it calls
the function on the first child and the others, continuing with the ordered
results, which are the map's value. The proof fixes the step and the other
parameters, and the datatype's induction, whose hypothesis holds of every
child, proves the step exact with a lemma, by list induction, that the actual
results of a list of children are the map of the function over them. A mapped
call must be the only call of its step, and no other parameter may change.
The mapped function may also be written eta-expanded, as
`map (λt u. f fixed t u) children` in a derived equality, which compares the
children of two nodes through their container's test. The input `t` then
precedes trailing parameters `u`, and the function is accounted for curried:
its value at the fixed parameters and the input is the function of the
trailing ones, which the step returns after the mapped call, so a case on a
trailing parameter becomes part of the returned function. A call in a case
branch that reads none of the branch's fields runs before the case.
Recursion through another container, or within a group of datatypes declared
together, is refused with `export.recursion.nested`.

A function-space field `k : ρ → T` of the matched input holds a child `k r`
at every branch index, as a fold's node does. A step whose only self call is
the family `λr. f fixed (k r)`, with every other parameter passed unchanged,
runs by the branching model: it branches on `k` with the continuation that
receives the family of results in place of the family of calls, and a step
without calls settles on its value. The proof is the structural one, by the
datatype's induction, whose hypothesis holds at every child, with the
settle and branch laws and the checked pointwise law that a family of
results equal to the function's value at every child is the family of those
values. A recursion through a function-space field that makes any other
call, or changes a parameter, is refused with `export.recursion.branching`.

An export profile can list both the source theory and
`Language.Extraction.Recursion` in its existing `theories` array. The ordinary
loader checks them in one private import closure while the plan retains each
source's declaring matching context. Domain theories need no extraction-model
import; omitting the model gives an explicit `export.recursion.model` refusal.
Its default datatype representations share the checked source schemes rather
than emitting a duplicate declaration for each concrete use. The backend's
profile-sensitive `polymorphic_datatypes` hook selects this representation
policy; backends that do not support it keep explicit instance bindings.
Grouping preserves documentation once per native declaration while retaining
the original typed constructor identities in progress reports.
Functions are shared the same way: a call of a declaration at a type
instance, such as `map` at `α → list β` inside `bind`, runs the generic
`map` when the program holds its definition, since native code is parametric
in its type parameters. The planner plans the generic constant beside every
selected type instance, even when no root calls it generically; it is no
dependency, and when it or what it calls cannot be admitted it is left out
without a problem and each instance keeps its own item. The instance keeps its own recovered and checked
definition; only the item its callers name changes, and Rust carries the
generic item's `Clone` and `'static` bounds through the instance's
substitution. A root, a mapped operation, a member of a call cycle (OCaml's
`let rec` is monomorphic), an instance the generic definition itself calls,
an instance whose parameters differ from the generic one's, and an instance
that a profile's symbol layout selects without its generic definition keep
their own items, the last because the generic item carries neither the
requested name nor the requested parameter names.
OCaml type parameters use declaration-local names such as `'a` and `'b`.
Function type parameters follow their first occurrence in the signature.
Datatype declarations follow their dependencies; `and` groups contain only
mutually recursive types, keeping independent declarations separate.
The profile-sensitive `separate_type_namespace` hook also allows OCaml types,
functions and parameters to share a name where the language permits it.
Source function and type documentation attaches to implementations/interfaces
and remains in a companion document. Private helpers stay out of `.mli` files;
public signatures cannot expose hidden datatype declarations. Partially applied
constructors receive ordinary curried adapters, and leading lambdas become
native function parameters. No interpreter is emitted.

Each functional symbol's `parameters` setting names its recovered parameters
and leading source lambda binders in order. This applies to roots and helpers.
The backend preserves the exact names and binder identities, freshening local
pattern variables and generated adapters around them. Incorrect arity,
duplicate or reserved identifiers, and names that shadow placed global values
fail at the configuration entry rather than silently changing the requested
API. Type names also reserve parameter names in profiles with a shared namespace.
Additional adapter binders introduced by native lowering keep generated
names.

Configuring a helper's layout or parameter names preserves its default private
visibility. Public or crate-visible helpers require an explicit visibility
setting; roots remain public by default.

`Ocaml_functional` emits `let rec` for admitted self calls, and one
`let rec … and …` for the functions of a call cycle, which must share a
module; ordinary helpers remain nonrecursive. A self call that is the one recursive argument of a
constructor in tail position, as in `map` and `append`, marks the definition
`[@tail_mod_cons]`, so that the compiler runs it in constant stack; a
constructor with two recursive arguments would be ambiguous and is left alone.
Both functional backends revalidate attached execution
receipts before constructing native code. The CLI integration test supplies
the proof model through the export profile, leaves the source theory free of
extraction-model imports, and compiles and runs the emitted OCaml modules.

`Rust_functional` admits selected recursive functions only after revalidating
their attached source call-model receipts and every actual selected dependency.
It preserves the full operational refusal list. A self-recursive function
runs as a loop when every self call is in tail position, is the tail of a list
constructor in tail position, or is the last argument of calls of one other
function in tail position. A tail call assigns the parameters it changes; a
list constructor's element is appended to an accumulated front of the result;
the other arguments of an enclosing call are saved, and the call is applied to
the result in reverse order once the loop ends, or counted when there are
none. A deque parameter matched at the front is popped in place, so that
`foldl`, `map`, `filter` and `length` become `while let` loops over it. A
parameter holding a callback or a reference is never assigned, and a function
that converts its parameters on entry stays recursive, as does one with any
other self call, such as a tree's two. A right fold over a deque is a reversed
iteration. The functions of a call cycle call one another directly; they
are lowered together until the Clone and static bounds each requires of the
others settle. A callback forwarded from one function of a cycle to another
is refused. Native integration tests compile and run actual
linked constructor copying, including a recursively selected implementation of
a nonrecursive source identity, and refuse selected self equality.
`Rust_functional` emits owning enums and structs, saturated ordinary function
calls and constructor matches. A single-constructor datatype whose constructor
has the same target name as its type becomes a tuple struct (or a unit struct
with no fields). Its fields have the type's requested visibility. Distinct
requested type and constructor names retain an enum with that exact variant
name. Shared declarations retain their original parameter order and native type
arguments, including nested generic data. Recursive fields receive a `Link`
along cycles of the representation graph, including dependencies through native
type arguments; see below. Acyclic declarations derive conditional `Copy`; the use analysis
checks actual field types before treating a concrete value as `Copy`. Every
declaration derives `Clone`, and `Debug` unless a field holds a callable, an
external codata or quotient type, or a datatype that cannot derive it; the
natural runtime's type must implement `Debug`, as machine words do.
A branch-sensitive use analysis moves final uses and
copies concrete `Copy` data; other repeated uses receive `Clone`. Generic
`Clone` bounds are attached only where required and propagated to callers.
Native generic names are scoped to each declaration, starting with `T`, `U`,
`V` and `W`, while avoiding placed item and module names. Clone requirements follow the
actual source type variables across helper calls; they do not depend on the
native name chosen in another function's scope.
Affine polymorphic functions accept move-only types. Constructor fields are
moved out of links in matches. Source type/function comments become Rust docs,
with original material retained in a companion. Signature visibility follows
the actual Rust audience: public APIs require public datatypes; crate APIs
may use private datatypes declared at the crate root, which all descendant
modules can access. Private nested types cannot cover a crate-wide API.
Function parameters called at their full
arity become generic callbacks: branch-sensitive single use permits `FnOnce`,
and repeated use requires `Fn`. Multiple arguments use ordinary native argument
lists. Callbacks need no allocation or `Clone` bound, and mutually exclusive
branches can consume a single `FnOnce`. Supplying callbacks that implement the
source functions remains an explicit native contract.
Callbacks can be forwarded to helpers, propagating the callee's call trait.
Repeated or repeatable callbacks are borrowed when forwarded, including when
the same callback supplies two arguments of one call. A single consuming use
can move its `FnOnce` value. A recursive function that forwards a callback
unchanged to its own calls receives it by shared reference, as in
`fn map<T, U, F: Fn(T) -> U>(f: &F, list: List<T>)`, and passes that reference
on, so it is never instantiated at a new callback type; callers pass `&f`, a
borrowed closure or a borrowed function item. A self call may pass an erased
predicate where the function receives its own, which it forwards. A recursive
function whose self call passes another function, as `tabulate f` calls itself
on `f ∘ Suc`, would be instantiated at a new closure type at each depth;
it receives that parameter as a shared `Rc<dyn Fn(…)>` value instead, of one
type at every depth, which its callers construct. Placed first-order functions can
supply ordinary function items; their required `Clone` bounds propagate to the
caller.
A partially applied named helper can also supply a synchronous callback when
its supplied arguments are already-evaluated locals, its remaining arguments
are first-order, its helper has no selected operation mapping, and its
argument/result types have no selected mapping. The
lowerer captures those locals in a closure and invokes the original placed
helper at callback invocation; it never moves an unevaluated source expression
across the callback boundary. Returned partial applications of unmapped named
helpers and constructors with first-order remaining arguments are stored as
reference-counted repeatable closures. Supplied expressions are evaluated once,
in order, before the closure is constructed; data captures are cloned when the
closure calls the helper again. Captured callback parameters must be owned, and
borrowed recursive callbacks cannot escape. A stored returned callable may also
be passed to a synchronous callback; eligible partial applications can be
wrapped for an escaping callback. Callable-return and mapped boundaries remain
subject to their own admission checks.
Capture-free source lambdas become ordinary native closures, including
multi-argument lambdas and constructor matches. Their local repeated uses
receive the same ownership analysis, with required `Clone` bounds propagated
to the enclosing function. Pattern-bound fields remain local to their branches.
Source data captures use native `move` closures. A consumed capture needs no
`Clone` bound; if the outer function retains the value, a local clone supplies
the closure's environment. Repeated callbacks clone non-`Copy` captures inside
the closure, preserving its `Fn` interface. Required `Clone` bounds propagate
to the enclosing function. `Copy` captures need neither clones nor extra bounds.
Recursive pattern fields retain their native `Link` binding in the closure
environment. Single-use closures move it; retaining the outer field clones the
link, while repeated callbacks clone its contents on invocation. Captured callback
parameters move into single-use environments. If the outer function retains
the callback, its closure borrows it; repeated environments or body calls
propagate `Fn` to the enclosing parameter. Callback environments require no
`Clone` bound or dynamic dispatch.
Function-valued data fields use reference-counted `Fn` trait objects; existing
stored callables can be cloned, retained, invoked at full arity or borrowed
for a synchronous callback argument. A native caller supplying such a field
must implement the corresponding source function. Stored source lambdas are
repeatable closures when their captures are data or stored callables; retained
values are cloned as needed and captured generic types carry the Rust `'static`
bound. These bounds propagate to callers. Stored closures can capture
non-recursive callback parameters, requiring `Fn + 'static` and `Clone` when
the callback is retained. Helpers with escaping callback parameters can
receive owned callback parameters or named functions; their `Fn`, `Clone` and
`'static` requirements propagate to callers. A callback parameter used as a
value, such as a function stored in a record field, is shared as
`Rc::new(f)` and requires `Fn + 'static`. Escaping source closures, borrowed
recursive callbacks and unsupported stored callable arguments remain explicit
refusals. Borrowed representations and ownership
refinements remain extension work; an owning match may clone its scrutinee
when the original is also retained by a branch.
A function whose result is a single closure returns it as `impl Fn`, as in
`fn map<…>(f: F, g: F1) -> impl Fn((T, V)) -> (U, W)`. A caller that keeps
the result shares it as an `Rc`; one that calls it at once or passes it as a
callback uses it directly. A result chosen between closures, or one that a
definition already used as a shared callable before its own lowering, stays a
reference-counted `Fn` trait object.

Rust honours nested module placement for functions and datatypes. References use
relative paths, so the generated file can itself be loaded as a module. Item
names may repeat in separate modules; module/item collisions and inaccessible
private sibling dependencies fail without widening requested visibility.
Diagnostics name the placed caller and target and explain the required module
ancestry or explicit visibility change. Private ancestor helpers remain usable
from descendant APIs. Independent declarations may occupy separate source
files; names and modules are scoped per file, and the build recipe compiles
each as an independent library crate. Cross-file value and nominal-type
dependencies are refused with both placed locations. A validated native Boolean
alias uses the primitive type when referenced from another file; its allocated
alias and documentation remain in their requested file. No cross-crate linking
is supplied. Embedding a generated file under a host module gives root-private
items that host module's narrower scope.
Containing modules receive the visibility needed for their placed public or
crate-visible declarations. Datatype and constructor docs stay attached to
their declarations, with qualified names retained in the companion.
Within each scope, datatypes precede functions and functions retain their
selected dependency order; child modules have stable lexical order. Rust's
legal forward references and module dependency cycles remain available.

These candidate entry points are available through the library API and ordinary
`export generate`. Rust supports independent compilation units with the dependency
limits described above. OCaml supports multiple explicitly placed `.ml`/`.mli` pairs,
including source subdirectories, with distinct portable compilation-unit
basenames. Actual type and value dependencies order both the compilation units
and their nested modules; the native build recipe preserves that order.
Cross-unit references use the target unit's real name. A private declaration
cannot be referenced from another unit: it must be explicitly made public or
co-located with its caller. Requested placement and visibility are retained.
OCaml orders declarations and nested modules by their type and value
dependencies. The generator can split a namespace into numbered parts as
described above. It rejects unresolved placement cycles and mutually
recursive datatypes split across modules.
A placement cycle names the definitions behind its cheapest edge, those
whose dependencies alone induce it, so that a partial export sets aside only
the roots that reach them.
References respect lexical scope, and a requested shadowing layout fails
instead of binding a different declaration. OCaml has no root path for the
modules of one unit, so a top-level module hidden by a nested module of the
same name is reached through an alias such as `module Root_model = Model`,
declared at the top of the implementation or interface, only when needed,
before the first module whose body uses it; its name avoids every module the
unit declares. Only shadowing within the hidden module itself is refused. Private helpers remain available
inside the implementation and are omitted from the public interface. Public
signatures may expose only public datatypes. Qualified documentation names
retain the requested modules and, for multiple units, their actual unit names.
Native OCaml documentation references include their compilation-unit names.
The integration gate validates a three-unit package, compiles its public
interfaces and implementations, and executes an external client using both
ordinary helpers and receipt-backed recursive calls. Unit cycles, duplicate
basenames and private cross-unit calls have explicit refusal tests.
Every used type instance and constructor must have an explicit placement, with
nominal identity, arity, identifier, collision and visibility checks. Its
serialisation and runtime representations remain external contracts.

`Layout.allocate` addresses actual typed declarations, checks explicit names,
relative paths, module/value collisions and visibility support, and allocates
stable default names independently of root order. Rules can set each root's
file, nested modules, name and visibility. Explicit collisions fail rather
than silently renaming a requested API. Backend entry points repeat layout,
arity and expression checks for API callers that bypass the allocator.

Profile symbol keys also accept `"Example.copy : Example.flag → Example.flag"`.
Typed selectors can place, rename and name the parameters of individual recovered
instances of a polymorphic helper. Bare names continue to apply to every
recovered instance of the declaration. Broad and exact selectors that overlap
are duplicate rules and fail; no selector silently overrides another. Selection
uses kernel declaration and type identity, with invalid or unused selections
reported at the written key and native layout errors at the setting binding.

The generators emit typed data and function declarations, nested modules and
native Boolean operators. Parameter and constructor-field names come from the
source clauses: a variable pattern names the value it binds, so
`mirror (Node left label right)` binds `left`, `label` and `right`. Where the
clauses binding a value name it differently, or none names it, the value takes
its type's name, such as `tree` or `light`. Names are escaped for the target
and freshened only on an actual clash; sibling branches may bind the same
name. OCaml emits `.ml` and `.mli` units; private declarations are absent from
interfaces. Rust emits native declarations
with private, `pub` or `pub(crate)` visibility; ancestor modules expose the
requested API. Helpers remain explicit typed calls. Cross-file references follow
the backend's compilation-unit rules; unsupported dependencies and placement
cycles fail explicitly. Documentation references resolve after allocation, and
the original documentation is retained in a companion file.

`make test` compiles the generated OCaml implementation/interface and Rust
edition-2024 library, then executes clients over all inputs of representative
functions, including nested conditionals and operator precedence. It therefore
requires `ocamlc` and `rustc`, and for the clients of exact arithmetic `cargo`,
`ocamlfind` and Zarith; a missing one fails the test that needs it, by name.
Each compiler is probed against its profile first, so one below the profile's
minimum fails too. `GRADED_OCAMLC` and `GRADED_RUSTC` name other compilers,
which are probed in the same way; `ocamlopt` is the one beside the probed
`ocamlc`. Compiler acceptance is validation, not a theorem about native
compilation.

### Native regression tests

`opam exec -- dune build @tests/native-codegen` runs a longer regression
suite over `Data/` and `Codata/`. It requests partial publication and
compares the generated files, refusal codes and test results with
[`tests/cli/codegen-corpus`](../../tests/cli/codegen-corpus).

The suite compiles both targets against the exact arithmetic libraries,
treats OCaml warnings as errors, runs Clippy with warnings denied and
checks formatting with `ocamlformat` and `rustfmt`. It compares the two
implementations on pseudo-random inputs for supported first-order types
and attempts to prove agreed results by simplification. Read
[`outcomes.expected`](../../tests/cli/codegen-corpus/outcomes.expected)
carefully. It distinguishes agreement confirmed by the kernel from
unchecked agreement and records roots it could not test. Stress tests
include million-element lists and a tree a million levels deep.

The regression fails when an outcome changes. An unchanged failure can
therefore survive a passing run. Review differences before setting
`GRADED_UPDATE_EXPECTED=1` to update the baseline; a lost check or a newly
refused root must also be accepted, as the
[contributor guide](../../docs/contributing.md#testing) explains. The suite needs
`ocamlfind`, Zarith, `ocamlformat`, Cargo, Clippy and `rustfmt`. Cargo
needs network access for dependencies missing from its cache.

`opam exec -- dune build @tests/native-codegen-hybrid` runs the same corpus
with OCaml's naturals hybrid, so that the generated code computes on naturals
that fit an `int` inline, and compares it with
`tests/cli/codegen-corpus-hybrid`; Rust's naturals stay external there, so
its Rust code is the main gate's and is not recorded again.

### Recursive Rust values

A user-defined recursive datatype keeps the value of each recursive field in a
`Link`, an owned heap indirection that a module of each crate declaring such a
type defines at the crate root, named `link` unless an item takes that name.
`Link::new` makes one and `into_inner` gives up its value; it dereferences to
the value, and compares and prints as the value does. A `Box`-based type
recurses on the call stack once for each level when it is freed or cloned, so
a deep value can overflow the stack. A link instead frees and copies the value
it holds through an explicit list of the nodes still to visit: each type a link
holds implements the module's `Linked` trait, which moves a node's links to
that list, and `Duplicate`, which copies a node with empty links and pairs each
of them with the link whose copy fills it. A tree a million levels deep is
freed and cloned in the corpus gate's `deep` stress workload. Native recursion
remains through a value held otherwise than by a link, such as an element of a
native list inside a recursive datatype, and in the derived comparisons and
`Debug` output. Cloning still copies every node, so a value that shares a
subtree in the source, as `Node (t, t)` does, costs its whole size to clone.
Every Rust manifest states both. A variant of a recursive enum more than 200
bytes larger than the next, by an estimate of the sizes of its fields on a
64-bit target, also holds its largest datatype fields in links until it is
within that margin, as Clippy's `large_enum_variant` asks: a finger tree's
`Deep` holds its digits by link. Lists, naturals, options and tuples map to
native types and are unaffected.

### Backend design goals

Further backend work includes representation refinement, optimisation, native
semantic evidence and richer build metadata. Language-specific state stays
behind the generator boundary. The frontend must not accumulate OCaml/Rust
cases or assume every target has algebraic datatypes, modules, static typing, strict evaluation,
closures, garbage collection or ownership. Adding C, Java, Haskell or Python
must supply explicit capabilities and obligations rather than emulate ML
inside a universal target AST.

The shared IR preserves pure application, binding, constructors, case structure,
ordered guards, recursion and provenance. Evaluation strategy and data layout
are refinement choices. Lowering should recover native constructs and idioms
inside implementation bodies as well as public wrappers. Hooks include:

- representations and specialised operations, including container and numeric
  choices with checked relations;
- specialisation, dictionary elimination, recursion-to-loop conversion,
  fusion and allocation reduction where their preconditions hold;
- calling conventions, currying, ownership and borrowing, closure conversion,
  error models and placement of runtime support;
- public names, signatures, documentation, modules and build integration.

OCaml should use natural algebraic datatypes, pattern matching, functions,
module interfaces and odoc. Rust should use enums/structs, native matches,
generics and borrowing where possible, and introduce clones only when the
ownership analysis requires them. Dynamic closure dispatch is an explicit
opt-in cost, not a universal representation. Neither backend should expose
proof machinery, encoded dictionaries or an interpreter as its default API.

### Term codecs

The OCaml option `term_codec = true` ends a single-unit export with a functor
`Term_codec (T : Term_view.S)` over the runtime's `Term_view`, by which a
host, such as the prover, calls the export's roots on its own terms. `T`
builds types, constants, applications and numerals, evaluates a closed term
to its head, and reports the constant a value applies or the decimal it
denotes. The functor gives a codec for each type the roots' arguments and
results reach: `natural`, and a codec for each carrier with numeral
conversions, read numerals and write them, given the unit value as a
datatype without parameters is, so that a host whose theory does not
declare the carrier can still run the roots that never reach it; a
datatype's combinator, taking the codecs of its parameters or the unit
value, reads a constructor application into the native value and writes a
native value as constructor constants at their types, an array as its
constructor applied to the list of its entries; `arrow` reads a function
term as a native function that writes its argument, applies the term and
reads the result. A root's function argument may instead be read whole: the generator collects, for each such
argument's type, the roots that after leading arguments take that type's
domains to its range, and `arrow_whole` reads a term whose value applies one
of them, at the instances of its dictionaries, to such arguments as that
native root applied to them, each read once. Any other term is read by
`arrow`. A function inside data, such as the distance function of a
search's problem tuple, is read the same way, through the codec given for
that parameter of the datatype's combinator. An argument of another type
without type variables is read so by `whole`, from the head of the term as
given, before any evaluation: a term applying a root that returns the type,
such as a tour computed by one root for another to improve, is computed
natively, and any other is read by its type's codec. The readers of the
types are defined together when one reads an argument by another, and
`T.note` tells the host which reading ran. A type with no term form, such
as an unsigned word view, a subtype, codata or the propositions, has a codec
refusing both directions, so only a value that actually holds one fails. Every failure raises `Failure` with a reason.

A datatype's combinator takes the datatype's name, qualified by its
enclosing modules, innermost first, when a root value or another combinator
has taken it, as `theory_operator` beside `operator`; a name that a codec
parameter, field or argument of the functor's code could take gains the
prefix `of_`.

`roots` lists each root with arguments at a type without variables, by its
qualified name and the BLAKE2b-256 digest of its source term with the
equations of every constant it reaches (`Native_search.digest`), and runs it
on a list of argument terms. A host consults first the root whose digest
is that of the search it is asked to run, but may still call a stale export,
since nothing a codec writes carries authority: a host checks every term it
receives, so a stale root can cost only a refused proposal. The
interface exposes the codecs of public datatypes, `natural`, the numeral
codecs, `arrow` and `roots`; `arrow_whole`, `dictionaries` and the readers
it takes stay inside the functor. The functor opens `Term_view`, so an export
whose root scope declares a module `T`, `Term_view` or `Term_codec`, a type
`codec` or `root`, or a record field named after a `Term_view` label is
refused, as is a root printed as one of the functor's own local names.

An export that its host calls directly, without term codecs, can record the
same digests: the OCaml option `equation_table = true` publishes, beside a
single unit `NAME.ml`, a file `NAME.equations` with the digest of each reached
constant's own equations and its qualified name, one constant to a line. A
host compares it with the library (`Native_search.export_staleness`) before
it calls the unit. The option excludes `term_codec`.

### Layout and path spelling

Both printers use `Pretty`, a shared layout engine that chooses line breaks
according to the available width. They aim to produce files that
`ocamlformat --profile=default` and `rustfmt --edition 2024` leave unchanged.
The printers never run those tools. The native regression suite checks the
formatting of the Data and Codata exports.

The Rust output is also meant to pass `cargo clippy -D warnings`. No binder is
left unused: an unused parameter is written `_`, an unused field of a pattern
is a wildcard, and a nested `let` whose value is its last binding is the value
itself. A match on a native option that only tests, keeps or maps its contents
becomes `is_some`, `is_none`, the option itself or `map`, and a match on the
front of a deque pops it in place. Runtime functions are imported by `use` like
any other item, so a call reads `successor_natural(n)`.

A backend or mapping names each external item once by its absolute path, such
as `std::boxed::Box` or `Stdlib.Int64.add`. `Target_path` gives each generated
unit a scope of every name it declares and spells each path as briefly as the
unit allows: a Rust prelude item bare, any other Rust item through a sorted
`use` declaration and its short name, and an OCaml standard-library item
without its `Stdlib` prefix, with `bool`, `int`, `option` and the other
predefined types under their own names. A path is written in full only where a
generated declaration takes the short name it would otherwise use.

A Rust scope is one module, since a `use` declaration does not reach a nested
`mod` block: each generated module opens with its own imports. A generated item
one module up is written through `super`; one further away is reached from the
crate root and imported like any other path, as `use crate::data::list;` and
then `list::basic::append`. A module whose name is taken, such as a module's own
name within it, is reached through its parent.

## Names, visibility and placement

The exporter allocates names before rendering documentation or source.
Rules address actual source entities and type instances and assign target
names, visibility, modules/namespaces, files, interface membership and re-exports.
Specific rules override declared defaults; overlapping incompatible rules fail.
Private implementation dependencies remain private unless explicitly exported.
Target keywords, includes, generated support and user names participate in one
collision check, with stable recorded disambiguations.

Backend layout checks must cover dependency cycles, mutually recursive groups,
visibility leaks, file/module naming, target-specific accessibility, and build
boundaries. An impossible requested placement is an explained failure, not an
unannounced movement or public promotion. Manifests retain the source-to-target
name and placement map.

The profile can configure each root separately.

```toml
[targets.rust.symbols."Example.both"]
name = "conjunction"
file = "lib.rs"
modules = ["logic"]
visibility = "crate"
parameters = ["left", "right"]
```

All fields are optional. Visibility is `public`, `private` or `crate`; OCaml
refuses `crate`. Explicit argument names must match arity and be distinct valid
target identifiers. Explicit names never silently change. A rule can configure a root or a
helper. Naming a private helper does not make it public.
Relative paths cannot traverse directories or contain non-portable
components. Diagnostics for naming conflicts and unsupported placements
point to the corresponding source location.

## Documentation

`Doc_ir` transports checked source documentation structurally: paragraphs,
headings, emphasis, lists, references, links, mathematics, examples and diagrams.
References resolve after target names are allocated. Automatic labels follow
the generated names; custom prose labels remain intact. A reference to a source
constructor names its target spelling: `None` and `Some` for a native option,
`false` and `true` for a native Boolean, `[]` and `::` for an OCaml list, and
the variant or struct path otherwise. A tuple, an OCaml record or a Rust deque
has no constructor to name. Missing destinations
retain readable source text. Unsupported material is preserved in a companion
document, with notices, rather than silently discarded.

The initial renderers provide odoc and Rust-compatible Markdown attachments.
Foreign and unlabelled examples are text fences, so Graded source cannot become
a Rust doctest accidentally. Native Rust examples remain explicitly labelled.
Hazardous OCaml comment text uses an escaped `ocaml.doc` string attribute.
Constructor documentation of a type presented as an alias, record or struct
joins the type's own block under a heading for each source constructor, and a
field or projection whose comment is the datatype's own does not repeat it.
Documentation is not evidence, and its parser does not enter the TCB. Final
byte evidence must nevertheless include it so a comment cannot alter source
syntax unnoticed.

## Versions, editions and reproducibility

Profiles separate semantic-model revision, language edition, minimum compiler,
required features. The initial planning
profiles are `ocaml-5.5-v1` (minimum 5.5.1) and `rust-2024-v1` (edition 2024,
minimum 1.92.0). Neither has a semantic model.
They are declared requirements, not assertions of native validation. The host
compiler used to build Graded is independent of the selected target compiler.

`graded_cli export toolchain --profile export.toml` observes the configured
compilers without loading source theories. Select one target and override its
compiler with `--target rust --compiler /path/to/rustc`; `--compiler-timeout`
bounds each probe's processor time and `--json` saves a complete report. Drivers belong to the
open backend registry and invoke argument lists without a shell. Reports retain
the configured command spelling, resolved invocation path, canonical entrypoint,
arguments, raw output and reported stable release. Preserving the invocation name is essential for rustup-style
multicall executables. Pre-release versions are rejected by these initial
stable-release drivers instead of being silently treated as final releases.
A version observation explicitly records that edition testing, native build
validation and certification have not occurred.
Observed entrypoint snapshots compare canonical paths, file metadata and
BLAKE2b-256 content digests before and after the version probe and every build
command. Capturing a regular executable has a 256 MiB byte limit, request
polling and a deadline of the compiler bound's elapsed safety net. An observed change gives `export.compiler.changed` and refuses
validation while retaining probe output and completed command history. Reports
separate literal version compatibility from the historical probe's usability,
and show each command's attempted execution and before/after snapshots.
These are provenance and change detection: equal snapshots do not attest which
bytes executed during a transient replacement or identify a delegated compiler
behind a wrapper. Native and source certification claims remain separate.

Edition validation additionally requires the backend driver's check of every
planned command's actual arguments before any build command runs. A profile's
edition field alone cannot grant `editionChecked`. The initial Rust driver
requires a leading matching `--edition=2024` or `--edition 2024` selector and
refuses repeated selectors and unexpanded response-file arguments. Other
backends supply their own command-edition verifier through `Toolchain`; native
validation does not dispatch on target names. A missing or unsuccessful check
reports `export.compiler.edition` with the affected command's description.
The edition-check ledger retains every planned argument list, distinguishing
accepted, refused, unnecessary and unperformed checks after an earlier refusal.
The report's edition-check scope is command selection and compiler acceptance,
carrying no source, native-semantics or executed-byte certification.

Compiler timeout and output-limit refusals retain the bounded raw output prefix
already captured, including lossless hexadecimal bytes for malformed UTF-8.
Probe refusals report `export.compiler.timeout` or `export.compiler.output`
with that prefix and any observed entrypoint change; they cannot manufacture a
successful version observation. Build executions additionally record the
refusal reason, observed process status and whether output capture completed.
A timeout prefix need not include all bytes emitted before termination. The
recorded runner terminates and reaps its owned child on refusal, cancellation
or callback exceptions; request cancellation and resource exhaustion propagate.

Newer compatible compilers need not change generated source. Edition changes
and semantic-model changes require explicit new profiles; existing identities
must not silently acquire new meanings. Build-tool pins and lockfiles are
separate from compatibility requirements. Validation records observed entrypoint
snapshots, reported version, selected profile/edition, actual argument lists,
bounded compiler diagnostics and artefact digests. A compiler below the minimum fails. Formatter output must be
revalidated before it replaces certified bytes.

## Diagnostics and publication

Events describe different stages of the export. Symbol events identify the
typed declaration and its dependencies. Configuration errors can arise
before the planner resolves any symbols. Each discovered item
receives a terminal status on an ordinary completed run. The native failure ledger
includes recursive definitions and their callers,
even when they cannot enter dependency-first lowering. Configuration and source
failures also mark every discovered native item blocked with their reason.
Functional native blocked records use `blockedBy` to reference the enclosing
generation's complete `problems` list. The live stream publishes that list once
as `generation-diagnostics` before those references. Each blocked item retains a
concise local explanation; actual failed native items retain their exact local
errors. This preserves complete causes and terminal coverage without copying a
large failure list into every blocked declaration or increasing JSON limits.
Dependency discovery and datatype inspection use explicit work lists; failure propagation follows
reverse dependency edges once, including recursive components. Retaining full
dependency paths charges the shared request budget; type diagnostics have a
128 KiB output limit. Root failures, local
failures and blocked dependants remain distinguishable. Cancellation, resource
limits and internal defects must not be recast as mathematical rejection. At
the codegen boundary, `Plan.build` and `Generation.build` report an exhausted
work budget, step budget or stack as the single problem
`export.resource_limit`, naming the exhausted budget and the requested roots;
generation blocks every root with it. Cancellation and internal defects still
propagate.

Native candidate runs emit `generation` transitions (`lowering`,
`recovering-cases`, `cases-certified`, `source-certified`, `serialized`,
`failed`, `blocked`), `validation` transitions
and `publication` transitions. Only source-expression theorems receive the
`source-certified` label. Reports retain the full dependency plan, actual
source-proof status, target bindings, artefact sizes and external assumptions.
Case-recovery events identify the actual helper and its parent root. Final root
records report the helper's source-case certification and actual proof world,
including when subsequent lowering fails; library receipts retain the actual
closed proof objects.
Functional progress separately reports `checking-recursion`,
`recursion-certified` and `recursion-refused`. A refused operational account
retains any successful source equality proof. The completed functional ledger
records each attached source call-model receipt's status and world, plus the
actual symbol-indexed `recursionProblems`; native and byte certification remain
false until their own models and evidence are available.
The final optional report also records validation and publication failures.
Compiler output is recorded as bounded bytes: readable UTF-8 replaces malformed
sequences, and hexadecimal metadata preserves the original malformed output.
Encoding errors therefore cannot erase the final generation report.

Publication stages the complete package in a private directory and checks
the files against the generated bytes before creating the public link.
With partial publication enabled, the manifest covers the surviving roots.
Consult the report for refused roots and for any failed validation.

## Related work

Isabelle’s guides to [code generation](https://isabelle.in.tum.de/website-Isabelle2026-RC3/dist/library/Doc/Codegen/Foundations.html)
and [target adaptation](https://isabelle.in.tum.de/website-Isabelle2026-RC3/dist/library/Doc/Codegen/Adaptation.html)
explain where translation leaves the logic and how custom mappings can
introduce errors. Graded checks mapping types and target capabilities, but
the meaning of a native operation remains an external assumption.

The HOL4-based [CakeML translator](https://www.cakeml.org/index.html) demonstrates
proof-producing translation from HOL functions to target ASTs with behavioural
theorems. It is a useful model for an untrusted producer with checked evidence.
Its verified compiler does not establish correctness of native OCaml or Rust
compilers; each target needs its own stated semantics and execution boundary.

Compatibility policy follows concrete toolchain distinctions, not the current
host executable: [OCaml releases](https://ocaml.org/releases) and the
[Rust edition guide](https://doc.rust-lang.org/edition-guide/editions/index.html)
are the primary references for selecting and maintaining target profiles.

## Field projections and datatype layout

`Source_normalisation` recovers checked unary field projections from the actual
datatype constructor interface and explicit equations in the supplied checked
contexts. Every constructor must be covered, every constructor argument must be
a distinct quantified variable, and the result must be one of those fields.
Additional quantified witnesses, incomplete families and competing field laws
are refused. This supports product projections and structure selectors without
unfolding abstract representation functions. Receipts retain the original fact,
retained checked context and derived equations, and are revalidated against the
current signature and selected world. Recovery grants no execution authority:
the consumer still has to reconstruct source correspondence and operational
evidence. Explicit code-equation selection must precede default recovery.
The planner applies this recovery before expanding ordinary default source
dependencies, and reports its fact provenance separately from selected code
bundles. Functional requests retain the checked contexts needed by private
imports, bind receipts to their exact selected equations and revalidate them
again before native lowering.

When no `form` is configured, a type with a selected presentation keeps it:
a presented product becomes a native tuple, `flag * flag` in OCaml and
`(Flag, Flag)` in Rust. A type declared by `structure`
becomes a native record whose fields are named after its selectors, provided
every slot has exactly one checked projection receipt and every selector name
is a valid, distinct, unreserved target identifier. The receipts are
revalidated like any other projection. A positional `data` declaration with a
single constructor, or a structure whose field names are target keywords,
keeps the variant layout. A presented optional type becomes the target's own
option, as a presented Boolean becomes its own Boolean: `type 'a maybe = 'a
option` in OCaml and `pub type Maybe<T> = Option<T>;` in Rust, with `Nothing`
and `Just` written as `None` and `Some`. Rust code writes such native types
directly, as `bool`, `Option<T>`, a tuple or a `VecDeque`, and declares the
alias only for a public datatype, whose name belongs to the API. An explicit
`form` overrides a
selected presentation. Like a tuple alias, an option alias cannot take part in
a recursive representation, and a generated declaration that would shadow
`Option`, `None` or `Some` is refused.

### Array representations

An array type selected through `Language.Extraction.Mappings.Array.array`
becomes a Rust `Vec<T>`, and an OCaml array updated in place or a persistent
one. OCaml values are shared freely, so an array updated in place would
change every holder of it. A generated OCaml unit with arrays declares one
support module: `Linear_array`, whose arrays are updated in place, when the
ownership analysis below finds that the program uses every value holding an
array once and that each root's entry can copy what it takes from its caller,
and otherwise `Persistent_array`, whose versions all remain valid while the
version last used holds the shared entries, so reading, replacing and
appending at the latest version take constant time and using an older one
first reverts the entries to it. The array type abbreviates the module's
`'a t`, the wrapping constructor is its `of_list`, a match converts back with
its `to_list`, and a program with arrays is one compilation unit. That no
array is used from two domains at once is an assumption of the candidate.
Its operations are the support module's own: a read is
`Option.bind` of the converted index into `get`, the length converts back
from `length`, an update `set`s the converted index and leaves the array
unchanged when the index is no `int`, `push` appends, `make` fails for a
length that is no `int`, and `fold` folds from the left. OCaml generalises a
definition's type only when its body is a syntactic value, so a nullary
definition of a polymorphic type that computes its value, such as the empty
persistent array, takes the unit value instead, `let empty () = ...`, and every
reference supplies it; a body that uses such a definition computes in turn.
Updating in place, every computed constant holding an array does the same,
so that each use updates arrays of its own, and a generated helper that reads
an array is never reordered with the operands beside it.

The exporter rechecks each selected array operation against its law.
In Rust, a read is `get(i).cloned()`, the
length is `len()`, an update writes the slot of an owned vector in place and
leaves a vector without that slot unchanged, as the source does, `push`
appends and `make` is `vec![x; n]`. Indices convert through the natural
model's `index` and `of_index` roles, so an index beyond the address space
reads nothing and updates nothing, and making a longer array panics. A nonrecursive function that only reads an
array parameter borrows it as a slice, and a function taking a record apart
through its selectors destructures it, so moving one field leaves the others
in place. Every copy of a sequence or structured value that remains is listed
in the candidate's `clones` report with the function making it and whether
it holds an array; the Rust target option `forbid_clones = true` refuses a
program that copies an array or a value holding one. OCaml shares values
instead of copying them, and `Functional_ownership` decides for the whole
program where a value holding an array is used again or shared rather than
handed on once: reading it after an update, holding it in two fields or
operands, capturing it in a closure or partial application that outlives
the update, passing it beside a callback that reads it, repeating it as the
entries of `make`, or updating an array entry that holds an array. Its
parameters are summarised by the parts they consume, read or only test, so
a structure's field update hands on only the other fields, and a value a
constructor builds holds its fields until it is handed on, so nested field
updates use each array once. Branches of a match are told apart, and a
closure whose code is known is analysed where it is called, so the body of a
pattern `let` may consume what it captures. Each such site is listed in the
OCaml candidate's `clones` report, and `forbid_clones = true` refuses a
program with any. A program with none is updated in place when each root
the program does not itself call, and that is no shared instance, consumes
from its caller only arrays whose entries hold none, which its entry copies
with `Linear_array.copy`, and when no value holding an array reaches a root
otherwise: as the result of a callback its caller passes, or as an argument
of a closure it returns. Otherwise the candidate's notices name each copy
site and each root that keeps the arrays persistent, and why, and each class
of those arrays, by its first constructor field, that no copy site holds: a
class gathers the positions an array may move between, and a call joins its
arguments as its definition's body joins that definition's parameters, so
the arrays of such a class have one holder within the program.
An array may still move between classes as a call passes it to a
definition's parameter or returns it, so a class whose arrays a call passes
to a class a copy site holds is not owned either, nor is one whose arrays a
definition returns to a class that is not owned. Those owned classes are
updated in place while the call of a root owns them: an owned class's
`make` and wrapping constructor build with `owned_make` and `owned_of_list`
an array that the running call owns, `set` and `push` update an owned array
in place, and `owned_set` and `owned_push`, at the updates of an owned class
to which no class a copy site holds passes or returns arrays, first take the
call's own copy of an array it does not own, such as one the root's caller
passed. Each root taking arguments then computes its body as one call: the
root's entry runs `owning` on the body, which a private `_body` definition
keeps, and the program's own calls of the root call the body. The call
stops owning its arrays when the root returns or raises, and while a root
entered within it runs, so a caller, or external code a call runs, never
sees an array it holds change. A polymorphic definition, whose code may
serve other instances, and a program that may receive an array from its
caller other than as a root's parameter build no owned array.

Use `linear_roots = ["Example.solve"]` in an OCaml target to require
in-place updates for calls to particular entry points in a mixed unit.
Give the qualified source names of the exported functions. The generator
rejects a selected function if it can reach a copy site, partially apply
an array update or consume an array supplied by its caller. Arguments and
results must be closed data without callbacks. A reader can borrow its
input, and a function can return a freshly built array. Ownership ends
before the caller receives it.

The same helper can serve both kinds of call. The generator passes a
private Boolean argument along the paths from selected entries to array
allocations and folds. On a linear call, new arrays belong to that call
and folds read the array directly. Other calls keep the usual ownership
rules and snapshot the array before folding. A nested call through a
public entry chooses its own mode.

The OCaml option `arrays = "persistent"` keeps every array persistent
whatever the program does: the unit declares `Persistent_array` without its
owned operations, no array is updated in place, and the ownership analysis
is not run, so the candidate reports no copy site and its notices say that
the option keeps the arrays persistent. Every value is then immutable, so
neither a site the analysis would miss nor the order in which operands are
evaluated can change a result. An export that checks another's results,
such as the independent certificate checker of the SMT benchmarks, uses it
to share none of the in-place decisions it checks. It excludes
`forbid_clones` and `linear_roots`, which require ownership analysis.
The natural model’s optional `slot` operation converts an index to an `int`,
returning `max_int` if the index is too large. The support module’s `get`
and `set` check this slot against the array length. When a caller immediately
matches the result of a read, as in `default d (get a i)`, generated code
tests `within` and reads the `entry` directly, avoiding an option allocation.

`Linear_array` stores the slots in an array and tracks the number of entries.
Its internal `entry` relies on the preceding `within` check. Neither function
appears in the generated interface.
All versions of a `Persistent_array` share the record held by the
current version. An operation reads it directly for the current version
and reroots it only for an older version. Both modules read and write slots
as `int`s while every slot holds an immediate value. Replacing one immediate
value with another needs no write barrier.

### Constructor names and record fields

The declaration keyword affects the default layout. Each layout represents
the same constructor and fields. OCaml constructor names start with a
capital letter by default. Explicit names must already obey the target
language’s rules.

`Source_normalisation.constructor_projections` presents the sole constructor
of a single-constructor instance as one recovered projection receipt per slot,
in slot order, with each selector instantiated at that instance. Candidates
come only from indexed checked equations whose argument is headed by that
constructor; a slot without a selector or with two selectors gives no
presentation. Backends may name record fields after the selectors, but names
confer no authority and the receipts are revalidated like any projection.

### Instance dispatch

The source-normalisation API also rewrites instance method and superclass
projections using `Theory.instance_reductions`: the canonical checked equations
retained when the actual instance was declared. It does not use the additional
implementation-body definitions in a published `unfoldings` group. Each rule
must project an actual registered operation from its actual registered
dictionary, with precisely its quantified dictionary arguments. Normalisation
rewrites source right-hand sides and retains original equations, derived
equations, explicit selection provenance and only the canonical rules used.
Generic dictionary parameters are left unresolved. Retained evidence is checked
again for nominal identity, availability, closure and the selected world.
The planner applies canonical dispatch before ordinary dependency expansion,
including within explicitly selected equation bundles while retaining their
original choice. Unconditional source equation families are supported by this
interface; guarded declarations retain their original presentation.

Default named aliases of first-order function type receive a separate
checked eta transformation: `f = rhs` becomes `f args = rhs args`, by congruence
and universal introduction. This produces a saturated first-order delegate
without requiring a native callable value. The original equations and derived
equations remain bound in the receipt. The right side may be a closed tree of
admitted constants and applications, such as a named helper with supplied
constant arguments; its depth and expanded size are bounded. The transformation
does not evaluate helper bodies or grant callable or recursive execution
authority. Explicit equation bundles, higher-order exported arguments, variables
and abstractions are not changed. When default canonical dispatch exposes a
supported named alias, eta expansion composes into that same receipt: the original
selection and all canonical evidence remain attached to the final saturated
equations. Explicit bundles may still dispatch, but retain their chosen arity.
The [flag conditions test](../../tests/codegen/test_flag_conditions_codegen.ml)
defines `FlagConditions.condition_holds` over a four-field record. Its OCaml
and Rust clients exercise all sixteen conditions and sixteen flag combinations. These
execution tests do not certify target semantics or serialised bytes.

`Source_constructor_specialisation` is a separate proof producer with no
automatic planner consumer. It instantiates one unary default source equation
over every actual typed datatype constructor, retaining the original selection,
the datatype's admitted cases theorem, and any checked alias eta bridge. Field
quantifiers remain present, including for potentially empty field types. It
does not unfold helpers or reduce projections. Explicit selections and generic
dictionary constraints remain untouched. The immutable generic `Mapping.t`
protects actual represented source types and mapped operation constants; names
and external contracts confer no proof authority. Reconstruction rechecks the
exact original choice and generated branches at the current world. Traversal
shares request control and bounds depth and expanded branch size. Richer checked
mapping kinds require unified protection before helper unfolding or an automatic
consumer can be introduced; separate storage selections are not consumed here.
Its bounded diagnostic formatter reports actual typed source/constructor
identities, field types, original selection origin, retained declaring context,
eta provenance and the separate worlds of source equations and constructor
coverage. It reports source equation evidence only, with execution, native and
byte certification explicitly false; formatting does not revalidate a receipt
against a new context or infer missing locations or fact names.

## Implementation status

1. **Executable metadata:** persistent registry, import/transaction behaviour,
   checked declaration identities; implemented.
2. **Planning:** profiles, open backend registry, dependency/type admission,
   documentation IR, structured report and CLI; implemented with the limits
   stated above.
3. **Checked source semantics and shared IR:** actual subject-theory
   evaluation, selected-equation correspondence, recursion/coverage admission,
   and checked lowering for a useful pure fragment; the Boolean model, proved
   simplifier, symbolic Boolean lowering, Boolean operator recovery and
   bounded Boolean synthesis are implemented. General typed case recovery,
   relational source correspondence, source-expression refinement and typed
   functional IR reification are implemented as library components. Native
   OCaml functional lowering and owning Rust functional lowering with
   saturated callbacks are implemented through the API and CLI; selected
   structural recursion with pass-through parameters and accumulators has
   checked source call-model receipts and dependency admission, composing with the separate
   accounts of the helpers it calls, and structural call cycles are admitted
   together by one joint account. Nonstructural cycles still require their
   own operational evidence.
4. **Backend generation:** target models, native ASTs and bodies, representations,
   mappings, naming/layout, documentation and exact-byte evidence; private
   general typed ASTs, native candidate serialisation, naming/layout and
   documentation are implemented. General representations and checked target/byte semantics
   remain pending.
5. **Publication and toolchains:** transactional packages, manifests, compiler
   probing, exact-version/edition validation and reproducible build outputs;
   bounded shell-free compiler probing, native build/edition validation and
   transactional external-contract publication are implemented. Checked native
   publication and general reproducible build descriptions remain pending.
6. **Broader optimisation and targets:** proved algorithm replacements,
   representation refinements and additional backend implementations; pending.

Each generated-language gate needs realistic source examples, independently
checked correspondence, native compilation/run checks at the minimum and
selected newer compilers, malformed/unsupported-case diagnostics, documentation
checks and human review of idiomatic implementation bodies. Differential
execution, snapshots, formatting or a green native build supplement proofs;
they do not replace them. The current planner tests exercise import/rollback
metadata, dependency failure propagation, polymorphic instances, hidden logical
fields, compatibility distinctions, backend extension and documentation links.

## Source provenance

The CLI captures `Source_inventory` from the checked loader before planning.
Reports and publication manifests retain every supplied loader entry's name,
actual dependency names (including implicit prelude imports), and checked source
URI, version, UTF-8 byte length and BLAKE2b-256 digest. Capturing an inventory
never reopens a source URI, so later filesystem edits cannot replace the bytes
being described. Built-in entries, when present, are identified without inventing
source digests. The inventory must match the actual immutable theory and retained
contexts; another same-named context fails with `export.provenance.context`.
Proof-only model inputs therefore remain visible even when their constants are
absent from the extracted program. Private API callers can omit this metadata,
in which case reports explicitly contain a null input inventory. These source
digests describe inputs; they certify neither generated bytes nor native execution
and provide no cache or proof authority.
