# Contribute to the prover

Read [the repository instructions](../AGENTS.md), check the working tree
with `git status --short --branch` and read the interface of the module you
plan to change. For mathematics, start with the [library style guide](library/style.md).

## What must be trusted

The [soundness argument](../SOUNDNESS.md) states the invariant that every
operation of the kernel must preserve.

For a proof checked from source, the logical rules live in `src/trusted/`.
Dune builds this directory as a separate library. It contains the kernel,
the world lattice, declaration certificates, the tables that share syntax
and contexts, the cooperative work budget and supporting list operations.
Only the kernel, the world lattice, the work budget and the list operations
are visible outside it.

Other modules can inspect terms and types, but they must use the kernel's
constructors to create them. Tactics, definition packages, proof search and
editor tools must reconstruct evidence for the original obligation. The
kernel checks the signature, variables, hypotheses, conclusion and grade.

For example, `Kernel.share` replaces syntax with shared copies to save space.
It preserves the certificate, context and grade, the order and structure of
the hypotheses and the structure of the conclusion. It makes no inference.

### Reusing a previous check

`Kernel.Image` can admit a theorem without deriving it again. This path
also relies on the earlier check and the [trusted image store](checking.md#trusted-theory-images).
The process can grant the admission capability only once. `Theory_image`
claims it when it creates the first store and lends it only to the reader of a sealed
image. The store must belong to the user and the image must carry a valid
seal made with that user's secret. Code running as that user can read the
secret, so the seal guards against accidents and other users, not against
code you run yourself; see the [soundness notes](../SOUNDNESS.md#reusing-earlier-checks).

There are two ways to reuse a theory.

- A compatible front end can install the entire saved theory. It does not
  elaborate the commands again.
- Otherwise, the front end can elaborate the source and check each stored
  theorem against its current obligation. The declarations it uses must
  retain their fingerprints.

The recorded provenance distinguishes reuse from a fresh source proof.
Start the process with `--artefacts verify` to run proofs again and write
new images, or `--artefacts off` to disable both reading and writing.

### Caching and work limits

A cache hit must not change whether a proof fits its work budget. A hit
can depend on the order of earlier requests or the timing of garbage
collection. Use the following rules.

- Compute information determined by declarations, such as import ancestry,
  notation tables, algebraic laws and coercion routes, under
  `Work_budget.uncharged`. The kernel handles free variables of terms this way.
- For proof work, record the cost of a miss with `Work_budget.measured` and
  charge it on every hit. The kernel uses this rule for the free variables
  of assumptions.

Test that malformed evidence and evidence from a different signature are
rejected, even when the declarations have the same printed names.

### Generated solver boundary

The `sat` and `smt` methods use search algorithms written in Graded and
exported to OCaml. [The generated modules](../src/automation/solvers)
include `lra`, `integers`, `bitwise`, `bitvector_compiler` and
`smt_engine`. SAT, SMT and weighted MaxSAT share the CDCL implementation
in `smt_engine`. The separate export `smt_checker` uses persistent arrays to
check the SMT runner's `unsat` certificates independently.

For modules with an [export profile](../src/automation/solvers/profiles),
use `graded_cli export generate` with `--validate` and the compiler recorded
by the SDK. It compiles the export against the SDK's OCaml runtime and
reports compilation failures on a `problem:` line. See the
[generator guide](../src/codegen/README.md) for the full command.
Other generated files name their regeneration test on the first line.

In handwritten code, use stable paths such as `Smt_engine.Logic.SMT.Strings`.
Numbered parts such as `Logic1` can change when the export grows.

Run `opam exec -- dune build @tests/solver-exports` to generate the
profiled solvers afresh and compare their OCaml source, interfaces and external
assumptions with the committed files, which it leaves as they are. The native tests in `make test`
link the committed solvers and exercise their public contracts. The
unprofiled integer export (`integers`) has its own regeneration test,
`test_integer_solver_codegen`.

To regenerate the checked-in solvers, run `make regenerate-exports`. It
regenerates every profiled export and the integer search, and each takes
minutes. `make regenerate-exports EXPORT=smt_engine` regenerates one export:
name a profile without `.toml`, or `integers`. The command writes each file
whole or not at all, and a failed comparison, like the prover's refusal of a
stale native provider, names this command. To write an experimental export
elsewhere, set `GRADED_EXPORT_DIRECTORY` as well.
The digest in each generated header covers the full text of the export
profile as well as the checked definitions and laws. Regenerate the export
even if you only change comments or spacing in the profile.
The front end includes the generated files in its build identity, so
changing an export can invalidate whole-theory images.

An export is out of date when the library equations it was generated from
change. Every export records the digest of each constant's equations: in its
`Term_codec` functor, or in the file `NAME.equations` beside it, which the
profile's OCaml option `equation_table = true` writes. The prover compares
these with the library when a proof first calls the export, and again for
each new declaration of a constant. A stale export is refused, naming the
constants that changed and this command: `certify` refuses the search, `smt`
and `sat` refuse for `smt_engine`, `sat` for `bitwise` and
`bitvector_compiler`, and `arith` and `omega` for `lra` and `integers` where
they would call them. No slower search stands in for a stale one.
`graded_cli smtlib` loads no library, so it compares `smt_checker` with
`smt_engine` and does not run the checker where the two disagree.
The export command and the regeneration tests may load a library whose own
proofs call a stale export, and do not refuse it.
An export whose table is missing cannot be compared, and
`test_native_search` fails until it is regenerated.
`graded_cli export status` compares the header digest without generating
anything. That digest also covers the profile's text.
Set `GRADED_NATIVE=strict` in a checking run so that a search with no
registered provider, or whose providers could not run, is refused instead of
being computed by the kernel with a warning.

The generated `bitvector_compiler` builds bounded circuits for fixed,
variable and masked shifts, multiplication, signed and unsigned division
and remainder, and systems of word equations. The handwritten OCaml wrapper
recognises operations, selects a representation and bounds, calls the
compiler and transports the result. Keep circuit construction in the
generated compiler. Parts of certificate translation and replay, as well
as resource management, remain in OCaml.

The generator, runtime mappings and native execution lie outside the
kernel. To turn a native answer into a theorem, reconstruct the relevant
source laws, theory explanations and propositional certificate for the
original obligation.

## Repository layout

| Area | Responsibility |
| --- | --- |
| `src/core` | Text, files and monotonic deadlines without prover dependencies |
| `src/trusted` | Logical trust boundary |
| `src/control` | Budgets, cancellation, tracing, runtime resource policy and source snapshots |
| `src/derived` | Derived syntax/rules, conversions, matching and rewriting |
| `src/language` | Names, notation, parsing, elaboration and printing, with the declaration specifications the parser builds |
| `src/environment` | The declaration environment that packages and theories build, with its code-presentation and target-mapping registries |
| `src/theory` | Immutable theories, locales and registry encoding |
| `src/frontend` | Loading, command execution, documents and validation |
| `src/packages` | Conservative declaration packages, native mapping packages and bootstrap representations |
| `src/backwards` | Goals, tactics and the facts a structured proof holds |
| `src/proof` | Structured proof checking, proof methods and reports |
| `src/automation` | Simplification, search, arithmetic and computation procedures |
| `src/codegen`, `runtimes` | Export planning, OCaml and Rust generation, and arithmetic runtimes |
| `src/mathematics` | Checked mathematical source |
| `src/document`, `src/editor` | Versioned documents, language-server sessions and queries |
| `src/research` | MCP research, scheduling, handles and guarded publication |
| `src/presentation` | Mathematical-site and handbook rendering |
| `src/service`, `src/wire` | Kernel service protocol, codecs and framing |
| `src/style` | The text-style checker, which decides nothing about what a theory means |
| `src/host`, `src/worker`, `src/sdk` | Isolated compilation and execution of embedded OCaml, and native process measurements |
| `src/smtlib` | SMT-LIB scripts on the generated SMT engine, and their Graded statements |
| `bin` | User-facing tools and separate generators |
| `editors/vscode` | Editor extension and bundled client assets |
| `tests`, `bench` | Regression tests and performance workloads |

The directories of the main library are layers, each depending only on those
below it: `src/control`, `src/derived`, `src/backwards`, `src/document`,
`src/language`, `src/automation`, `src/environment`, `src/packages`, `src/theory`,
`src/proof`, `src/frontend`, `src/service` and `src/style`. A new directory
must fit that order. `test_layering` rejects dependencies on a higher layer.
Moving a module between these directories preserves its unqualified name.

Modules at the root re-export the kernel, worlds, work budget and text
interfaces. Open `Prelude` for interactive development. Put shared
behaviour in the lowest layer that can implement it and reuse existing
helpers. Keep implementation rules independent of particular theory names.

## Changing an interface

Read nearby implementation and callers before editing. Each OCaml module has an
`.mli` explaining public invariants. Keep naming, error behaviour, provenance and
resource ownership consistent with that layer. When replacing an interface,
update its callers, syntax, diagnostics, tests and documentation together. Remove obsolete entry points.

Source moves update qualified names, imports, umbrellas, links and relevant tests
in the same change. Use MCP to publish all changes to `.grd` files,
including whitespace and moves. Use focused tests for implementation
changes.

## Distinguish invalid input from implementation errors

Follow the exception conventions in `src/control/refusal.mli`. Catch only
the category your code can handle.

- A **refusal** reports invalid input. Use `Refusal.refuse` to raise
  `Refusal.Refused`, or a typed exception the caller handles. The kernel
  raises the same exception, declared there as `Kernel.Refused`, if a rule's
  conditions fail. Use `Diagnostic.Rejected`
  when you know the source location, `Runtime_options.Usage` for a command-line
  argument and `Tool_failure.invalid_argument` for an MCP argument.
- A **defect** is a fault in Graded. A state the code's invariants rule out
  raises `Internal_error.Violated`, through `Internal_error.violated`,
  `expected`, `head`, `tail` or `nth`; any exception outside the refusal and control categories
  also counts as a defect. Each entry point reports a defect once, at its
  boundary, under `internal.exception`.
- A **control exception** carries cancellation, an exhausted budget,
  `Out_of_memory`, `Stack_overflow` or
  `Sys.Break` to the code that started the work. Use
  `Control_exception.is_control` to recognise it. Re-raise it in a refusal
  handler. Handle exhaustion at the document or request boundary.

Never refuse input with `Failure`, `Invalid_argument` or `Not_found`, and never
catch a refusal with `with _`. Every layer refuses with `Refusal.Refused` or a
typed exception of its own, so a `Failure` is always a defect and is never
caught beside a refusal. Site and book
publication refuse with `Graded_presentation.Publication_error.Failed`, which
the command-line handlers catch beside them. The command-line
[exit statuses](checking.md#read-the-result-as-a-dependency-report) and the
MCP [failure codes](mcp.md#interpret-a-refusal) follow the same three kinds.

## Testing

The library is the main mathematical regression suite. Exercise successful
proofs in the library. Add a separate test only for a behaviour a checked
library theory cannot establish, such as rejection, identity, freshness,
boundedness, concurrency, failure rollback or agreement with an independent
oracle. Use explicit `Fixture.Make` imports for tests that need library vocabulary.

| Changed subsystem | Useful evidence |
| --- | --- |
| Kernel/derived rules | Rejected malformed evidence, support/context propagation, nominal identity, work bounds |
| Parser/printer | Intended terms, ambiguity, hygiene, positions and round trips |
| Proof engine/automation | Reconstruction, residual goals, exact dependencies, rule choice and exhaustion |
| Packages | Atomic failure, registrations and dictionary coherence |
| Loader/documents | Import order, invalidation, recovery and released historical state |
| RPC/MCP/LSP/workers | Framing, ownership, deadlines, isolation, replay and stale edit refusal |
| Rendering/editor | Links, accessibility, source freshness, themes and publication preservation |

Run `opam exec -- make test` in the repository's switch. Dune reruns tests
whose inputs have changed. See the [installation guide](installation.md)
for the compiler, browser, diagram and native runtime prerequisites.
Worker and MCP tests need subprocesses and Unix-domain sockets. Run
`make test-integration` for the full library style and wiring check,
the Sail golden theories, solver profile regeneration, nested datatype equality,
library-wide CLI export examples, the CLI certificate variants, the
native code export comparisons and the cost of checking a few library theories.
The default suite keeps a checked SMT-LIB certificate and tests status
codes, budgets and statement output. See the [release procedure](../releases/README.md)
for the local checks to run before publication.

Two further targets are not part of `make`. `make test-seeds` repeats the
randomised tests under each seed in `SEEDS`, and `make test-cold` runs a few
library tests with every import checked from source. Run both after changing
the kernel, the loader, theory images, locales or a proof search.

| Setting | Effect |
| --- | --- |
| `GRADED_TEST_SEED` | Override the fixed random seed to reproduce a particular run. |
| `GRADED_CORES` | Limit the OCaml domains used for CPU work in each process. The Make test targets default to two. |
| `GRADED_TEST_IMAGES` | Choose the trusted image store for library fixtures. Set it to the empty string to check all imports from source. |
| `GRADED_TEST_TIMEOUT` | Seconds of processor time after which a test executable ends itself, naming the block it was in. The default is 1800, and 0 removes the limit. |
| `GRADED_TEST_VERBOSE` | Set to 1 to print measurements, the number of assertions that ran, and the blocks in which none did. |

Library fixtures reuse the project's authenticated import images and check
each test theory from its text. Code generation tests compile and run native
clients. A missing toolchain fails the test. To run only the longer export
comparison, use `opam exec -- dune build @tests/native-codegen`. The variant
`@tests/native-codegen-hybrid` uses hybrid natural numbers in OCaml.

`opam exec -- dune build @tests/checking-cost` counts the kernel work of each
declaration of a few library theories and their imports. It fails if one
costs half as much again as `tests/frontend/checking-cost.tsv` records. The
message gives the command that records an intended change.

Set `GRADED_UPDATE_EXPECTED=1` to record an intended change to the corpus of
exported code. Recording a newly refused root or a native check that newly fails also
needs `GRADED_ACCEPT_REFUSALS=1`. Say in the commit why the loss is right.
Run `opam exec -- dune build @tests/linear-performance` to check the linear
solver's work bound on the 1,649-row Flyspeck programme.

A passing test prints nothing. A test that injects a fault asserts the
diagnostics it causes with `Check.reporting`, and reports measurements with
`Check.measure`.

To run one OCaml test, build its executable and run it from the directory
of the built tests, where its relative paths lead:

```sh
opam exec -- dune build ./tests/test_iprover.exe
(cd _build/default/tests && GRADED_CORES=2 ./test_iprover.exe)
```

A test that reads the library reads dune's copy of it, which building the
executable alone does not refresh. After editing a theory, run
`opam exec -- dune build @tests/runtest-test_ring` instead, naming the test.
One class of the command-line tests, or one test of a class, runs with

```sh
opam exec -- dune build bin/graded_cli.exe tests/workers/command_probe.exe @src/sdk/sdk
python3 tests/cli/cli.py _build/default/bin/graded_cli.exe _build/default/tests/workers/command_probe.exe CheckTests
```

### Checking library contributions

Follow the [MCP workflow](mcp.md) for repository theories. Prepare the
change with `graded_commit`, inspect the diagnostics and apply the token
with `graded_apply`. With `checkDependants: true`, inspect `dependantsChecked`
and the list of importers. Record any deferred checks and omitted imports
alongside the receipt.

Repository policy calls for one final check of the integrated library,
including coverage of the source tree, documentation, warnings and the
round trip from printed theorem statements back to parsed statements.
The current MCP interface exposes no single request for that check.
Report it as outstanding unless you have evidence for all of those checks.
Neither `make test` nor a successful edit receipt establishes whole-library
coverage.

## Investigate performance

Use [proof traces](profiling.md) for automation and the checking benchmarks for
cold and warm dependency loads. `make bench-checking` accepts `JOBS`,
`WORKLOAD` and `THEORY`. Use `chain` for dependency chains, `ml` for
embedded OCaml and `artefacts` to compare proof reuse with source
checking for `THEORY`. The default `standard` workload loads the
whole library.
The artefact workload separates proof work from elaboration and other checking.
An RSS peak for one process is not the sum of concurrent worker processes.

Measure a fixed revision and workload. Record the cache state and what
ran. Avoid wall-clock assertions that depend on the machine's load.
When measuring memory, record both reachable data and the memory the
allocator retains after collection.

When reporting results, give the theorem and its hypotheses. For a native
experiment, give the program, toolchain, inputs and observed outcome.
