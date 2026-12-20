# Native arithmetic bindings

These libraries provide reusable target implementations for Graded exports
that explicitly select matching external representation and operation
contracts. Importing a binding does not select a Graded mapping, prove a source
operation, or certify a native compiler or executable. Extraction still needs
the checked source correspondence and operational-admission evidence for
its selected operations.

Both libraries use exact integer and rational arithmetic, subject to
available memory. The Rust implementation promotes machine integers to
arbitrary precision when necessary.
Rationals are normalised to lowest terms with a strictly positive denominator;
zero is represented with denominator one. Natural values are non-negative.
Equality and ordering compare exact mathematical values. The implementations
follow Graded's total field convention: the reciprocal of zero and division by
zero both return zero.

Natural operations include zero, successor, predecessor, addition, truncated
subtraction, multiplication, equality, non-strict comparison, and quotient and
remainder. Subtraction and predecessor return zero below the natural range.
Division by zero returns quotient zero and the original dividend as remainder.
`natural_index` converts a natural to an array index (`usize` in Rust,
`int` in OCaml) if it fits. `natural_of_index` converts an index back to a
natural. Decimal parsing accepts non-negative values written entirely in
digits.
The `natural_literal` adapter assumes the generator has supplied a validated,
nonempty string of decimal digits; untrusted callers should use
`natural_of_decimal` instead. The `natural_of_small` adapter takes a generated
literal that fits a native integer (`u64` in Rust, a non-negative `int` in
OCaml) without parsing it. These functions are target implementations under
external contracts; the selected source presentation must separately bind each
required checked law.

The `from_representative` constructor implements the source quotient
representative `(a, d)`, which denotes `a / (d + 1)` for an integer `a` and a
natural `d`. `of_representative` takes that representative as one pair, as
the source projection `fraction` does, so a profile can bind the projection
to it. The separate host-facing `new` (Rust) and `make` (OCaml) take an
ordinary denominator. Both return `None` for a zero denominator. Graded’s
total division operation instead returns zero.

## Rust

`rust/graded-rational` is a Rust library crate. It depends on `num-bigint`,
`num-integer`, and `num-traits`. `Natural` is an opaque exact natural that
holds a value fitting a `u64` inline and a larger one as a `BigUint`, and
`Integer` likewise an opaque exact integer holding a value fitting an `i64`
inline and a larger one as a `BigInt`.
When a result fits in a machine integer again, the library stores it
inline. Cloning and comparing inline values need no allocation.
Clients can convert `Natural` to and from `u64` and `BigUint`. The `Integer`
type supports conversions to and from `BigInt`, conversions from `i32`, `i64`,
`u64` and decimal text, and ordinary arithmetic operators.
`Rational` has private fields
and is constructed through methods that enforce the denominator invariant.
The functions `add`, `multiply`, `negate`, `subtract`, `reciprocal`, `divide`,
`equal`, `less`, and `less_equal` take owned arguments, matching the current
Rust functional generator's external-operation calling convention, and the
constants zero and one are the functions `zero` and `one`. `compare`
accepts references for ordinary Rust clients.

Run its focused checks with `cargo test --manifest-path
runtimes/rust/graded-rational/Cargo.toml`. Cargo must be able to obtain the
listed dependencies or find them in its cache.

## OCaml

`ocaml/graded_rational.ml` and `.mli` use Zarith, and charge the work control
of `ocaml/solver_control.ml` by operand size. The interface keeps both
naturals and rationals abstract: callers cannot introduce a negative natural,
a zero denominator, or one of Zarith's non-finite `Q.t` values. Integer
values are `Z.t`. `natural_of_integer` and `make` expose invalid host inputs as
options; source-style construction and rational arithmetic are total under
the stated representation invariants.

Native proposal clients can use `Graded_rational.with_limits` to bound incoming
and retained scalar magnitudes and arithmetic intermediates separately, with a
work callback before and after substantial arithmetic. Rational addition and
multiplication cancel common factors before forming products. Intermediate
allocation estimates are conservative: exhaustion is a refusal, never an
approximate arithmetic result. These optional scopes are domain-local, preserve
an outer scope's work hook, and restore it on every exit. Unscoped calls retain
the ordinary exact operations. Scalar magnitudes alone do not bound the number
of retained values or total process/GMP memory; a proposal adapter must also
bound its arrays, syntax and certificate sizes.

`Graded_rational.Unlimited` holds the natural operations without those
limits, on the same abstract naturals, for generated programs whose budget and
cancellation are enforced at loop heads instead: such a program calls its work
hook, `Solver_control.step`, at the head of every loop and recursive call, and
its profile states that contract. The host's `Solver_control.with_charge` scope charges those steps in
batches of 64, so it can observe budget exhaustion or cancellation up to
63 steps late. `Graded_rational.Unlimited` also provides integer operations,
with the same results as the monitored versions. For values that fit in an
`int`, it uses native arithmetic where possible and checks for overflow
before accepting the result. An operation whose operands exceed one limb (2^64 in magnitude)
also charges the scope, through `Solver_control.charge`, so that a budget of
steps bounds the time large numbers take: a quarter, rounded up, of the wider
operand's limbs beyond one for an addition, subtraction, comparison or
negation, and of the product of the operands' limbs less one for a
multiplication, a division or a rational operation, which reduces its result
by greatest common divisors. Values of one limb are charged nothing more, and
outside a scope the charge does nothing. The monitored operations charge
likewise when no limit scope holds them. Every OCaml solver export with a work
hook at its loop heads selects them, together with the hybrid natural
representation that inlines the same fast paths into the generated code. Two
exports keep the monitored operations: the integer and linear arithmetic
solvers, whose hosts bound the magnitudes of their values by a limit scope.

`natural_decimal`, `integer_decimal` and `rational_decimal` write a value's
canonical decimal: its digits, after a minus sign when negative, and for a
rational with a denominator other than one, a slash and the digits of that
denominator. `integer_of_decimal` and `rational_of_decimal` read any such
spelling with a positive denominator, reducing a fraction, and raise
`Invalid_argument` on anything else. They are the numeral conversions of
generated term codecs: an OCaml export with the `term_codec` option ends with
a functor over `Term_view.S`, in the `graded_solver_control` library, which
reads native values from a host's terms and writes them back, and calls each
root on terms. A term a codec writes is a proposal for the host to check.

Run the focused arithmetic and scope tests with
`opam exec -- dune exec runtimes/ocaml/test_graded_rational.exe`.
The OCaml compiler, Zarith and GMP are external dependencies.

A scope may also have an observer, given to `Solver_control.with_charge` as
`note`, to which `Solver_control.note` reports a line about the work, such as
which way a search went. A note is for a reader; nothing may depend on it.

### Floating-point hints

`Graded_lp`, in the `graded_lp` library, is the one binding that rounds. It is
a bounded dual simplex method on the sparse LU factors of its basis, with
product-form updates, dual Devex pricing, Harris's ratio test, a small cost
perturbation and Bland's rule after fifty iterations without progress. Its
`hint` reads a linear programme's rows and cost as floating-point numbers and
marks the rows that probably carry a certificate: the rows of a Farkas
combination, with their weights rounded to a fixed grid of multiples of
2^-40 of the largest, or the rows tight at an optimum. Rounding can make a
hint wrong, so it is bound to a source constant only under an oracle mapping,
which states no semantic contract: the source search builds an exact
certificate from whatever the hint says, and the prover checks it. `route`
reports through `Solver_control.note` which way such a search went and
returns its argument. The method counts an iteration as a step and charges
its arithmetic by size. Run its tests with
`opam exec -- dune exec runtimes/ocaml/test_graded_lp.exe`.

## Source operation correspondence

A caller selecting a quotient carrier and operation must provide the matching
checked source law, operation contract, and representation contract. The
following are intended correspondences; the tables do not themselves select
or prove a mapping.

| Graded operation | Rust binding | OCaml binding |
| --- | --- | --- |
| `Arithmetic.Integer.Basic.addition` | `graded_rational::add_integer` | `Graded_rational.add_integer` |
| `Arithmetic.Integer.Basic.multiplication` | `graded_rational::multiply_integer` | `Graded_rational.multiply_integer` |
| `Arithmetic.Integer.Order.at_most` | `graded_rational::less_equal_integer` | `Graded_rational.less_equal_integer` |
| `Arithmetic.Rational.Basic.addition` | `graded_rational::add` | `Graded_rational.add` |
| `Arithmetic.Rational.Basic.multiplication` | `graded_rational::multiply` | `Graded_rational.multiply` |
| `Arithmetic.Rational.Basic.negation` | `graded_rational::negate` | `Graded_rational.negate` |
| `Arithmetic.Rational.Basic.reciprocal` | `graded_rational::reciprocal` | `Graded_rational.reciprocal` |
| `Arithmetic.Rational.Basic.zero_rat.zero_value` | `graded_rational::zero` | `Graded_rational.zero` |
| `Arithmetic.Rational.Basic.one_rat.one_value` | `graded_rational::one` | `Graded_rational.one` |
| `Arithmetic.Rational.Order.at_most_test` | `graded_rational::less_equal` | `Graded_rational.less_equal` |

The quotient carrier targets are `graded_rational::Integer` and
`graded_rational::Rational` in Rust, and `Graded_rational.integer` and
`Graded_rational.rational` in OCaml. Each is the representation of its
quotient, so a profile selects it with `path` and `contract` alone and no
codecs (see the carrier mapping rules in the [generator guide](../src/codegen/README.md)).
The embedding and comparison functions
are supplied for clients, but the current generator needs separate checked
correspondence and native representations at any runtime boundary that uses
them. In particular, this package alone does not make a rational classifier
extractable. The test suites exercise these implementations empirically;
they do not turn their contracts into kernel theorems.

The generated-code integration regressions run under `make test`. Their Rust
clients compile with `rustc` against one shared build of this crate, made by the
rule in `tests/rust_runtime/dune` at the versions fixed in `Cargo.lock`. Their
OCaml clients compile `solver_control` and then `graded_rational` against
Zarith. The tests need `rustc`, Cargo and network access to fetch the crate's
dependencies if they are not in Cargo's cache, and `ocamlfind`, the OCaml
compiler, Zarith and GMP. A missing dependency fails the test that needs it, by
name; it does not silently substitute a different model. For example,
`tests/codegen/test_naive_exact_codegen.ml` covers native Boolean and list
values, exact natural weights, and partial arithmetic callbacks on both
targets. Generated execution remains an empirical runtime check.
