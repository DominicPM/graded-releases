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

### Images another machine signed

A [signed image](checking.md#trusted-theory-images) extends what is trusted
to a builder whose key this machine lists, and to the build of the kernel that
the builder ran, which must have this executable's `Trusted_identity.digest`.
The kernel and its admission capability are unchanged: a signed image is
admitted by the same reader as a sealed one, under the same key and
fingerprint checks. Two modules decide which images reach that reader.

- `Builder_signature` reads the trust configuration and answers whether a
  listed, unrevoked key signed exact bytes in the namespace
  `graded-image-index`, or `graded-pack-index` for a pack, which the key's
  line must allow if it restricts its namespaces. It finds the signing key in the signature itself and
  refuses an unlisted or revoked key, or another namespace, before running
  anything. It then asks `ssh-keygen -Y verify` for a yes or no on those
  bytes, with an allowed-signers file it writes for that one key. It runs
  `ssh-keygen` from an absolute directory of `PATH`, without a shell, and with
  a time limit. An error, a timeout or a missing program refuses the
  signature; nothing falls back to trusting.
- `Theory_image` verifies each index once, checks that its name is the
  digest of its text and that it names this kernel, and then admits an image
  only when the BLAKE2b-256 digest of its bytes is the digest the index gives
  for its file name and theory. It seals the copy with the user's secret and
  records the signer in it, and on each later read asks `Builder_signature`
  whether that key is still listed.

`ssh-keygen` is an external program, so it is not part of the trusted base in
the way the kernel is. An answer of yes from it is believed. A defect in it,
or a substituted program earlier on `PATH`, could admit an index that no
listed key signed. Code running as you could already forge a sealed image, so
this adds no new power to such code. `--artefacts verify` and `--cold` read
no image of either kind, and `--verify-images` compares signed images with a
fresh check.

### Packs

A [pack](checking.md#packs) adds nothing to what is trusted. It changes only
where an image's bytes are read from: an index and a few segment files of the
same store, in place of a file for each image. Each member is the payload of
an image this store would otherwise read as a loose file, under that image's
file name, and it reaches the same reader of the same module under the same
rules: the key of the theory loaded, the name of the theory, the kernel's
fingerprint checks, and a builder that must still be trusted if one vouched
for the image. Where a loose image carries a seal of its own, a member's
payload has a BLAKE2b-256 digest in the pack's index, checked on a copy of the
bytes before anything reads them. The index is sealed with the same user
secret: the seal covers the index's Merkle root, which covers every block of
its listing, and each block is checked against its digest the first time it is
read. `Pack` is not part of `src/trusted` and the kernel is unchanged. A pack
or member that fails any check is refused, and the loose image or the source
is read instead, so a damaged pack can cost time but never admit a theorem
that the loose image would not.

A member's source digest and interface digest lie in the canonical part, under
the same seal or signature. The interface digest is used only for a member
admitted by these rules and installed whole, from a pack recorded by this
front end, and names the theory in its importers' keys exactly as the digest
the loader would compute of it. The source digest only lets a command-line
check read the header of a theory alone when a check by this front end has
read exactly that source whole without failure, as the member's image shows;
it admits nothing.

A [signed pack](checking.md#signed-packs) adds no trust beyond that of signed
images. Its index is signed by a builder's key in its own OpenSSH namespace,
`graded-pack-index`, verified by the same `Builder_signature` code against the
same trust and revocation lists, over a text naming the kernel and the pack's
root, which covers every member's digest. The client copies it into its own
store and seals the copy, exactly as it copies a signed image, and admits each
member only while the builder's key is still listed and not revoked.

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
A search with no registered provider, or whose providers could not run,
is refused, and the refusal says how to restore the native search. Set
`GRADED_NATIVE=fallback` to let the kernel compute such a search instead,
after a `proof.fallback` warning. Kernel search can take far longer.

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
| `src/mathematics` | Checked mathematical source: the `mathematics` [library](libraries.md) |
| `src/libraries` | Libraries built on the mathematics library: complexity theory, physics, machine learning, economics, parsing, SQL, programming-language theory, the OCaml model and its application to the kernel, the Sail language, the Arm and RISC-V models generated from Sail, the Arm program logic, the Arm cryptography implementations, cryptography and privacy |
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
  conditions fail. A refusal carries its origin: `Kernel_condition` from the
  kernel, `Grade_exceeded` for a proof beyond its goal's grade,
  `Not_applicable` for input a method or package cannot accept, and `Fault`
  for a proof procedure whose own certificate or replay was rejected. A
  handler that falls back when a method does not apply matches the origin
  `Not_applicable`, never the wording of the reason, and lets a kernel
  rejection or a fault pass on. Use `Diagnostic.Rejected`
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

Three further targets are not part of `make`. `make test-seeds` repeats the
randomised tests under each seed in `SEEDS`, and `make test-cold` runs a few
library tests with every import checked from source. Run both after changing
the kernel, the loader, theory images, locales or a proof search.
`make test-soak` has fourteen agents and an editor edit and check through one
research authority for 200 rounds each; run it after changing the research
server's scheduling, handles or memory management.

| Setting | Effect |
| --- | --- |
| `GRADED_TEST_SEED` | Override the fixed random seed to reproduce a particular run. |
| `GRADED_CORES` | Limit the OCaml domains used for CPU work in each process. The Make test targets default to two. |
| `GRADED_TEST_IMAGES` | Choose the trusted image store for library fixtures. Set it to the empty string to check all imports from source. |
| `GRADED_SIGNED_IMAGES` | Set to `off` to keep every image a builder signed out of the tools the tests run ([signed images](checking.md#trusted-theory-images)), as `make release-check` does. |
| `GRADED_TEST_TIMEOUT` | Seconds of processor time after which a test module ends its executable, naming the block it was in. The default is 1800, and 0 removes the limit. |
| `GRADED_TEST_VERBOSE` | Set to 1 to print measurements, the processor time each test module used and the number of assertions that ran. |

Library fixtures reuse the project's authenticated import images and check
each test theory from its text. Code generation tests compile and run native
clients. A missing toolchain fails the test. To run only the longer export
comparison, use `opam exec -- dune build @tests/native-codegen`. The variant
`@tests/native-codegen-hybrid` uses hybrid natural numbers in OCaml.

`opam exec -- dune build @tests/checking-cost` counts the kernel work of each
declaration of a few library theories and their imports. It fails if one
costs half as much again as `tests/frontend/checking-cost.tsv` records. The
message gives the command that records an intended change.

To record an intended change to the corpus of exported code, run its alias
with `GRADED_UPDATE_EXPECTED=1`:

```sh
GRADED_UPDATE_EXPECTED=1 opam exec -- dune build @tests/native-codegen
```

It rewrites the ledgers in `tests/cli/codegen-corpus` of the source tree,
not dune's read-only copies of them; `@tests/native-codegen-hybrid` records
`tests/cli/codegen-corpus-hybrid` in the same way. The ledgers are written
together when the run ends, and none is written if the run loses ground
without leave. A newly refused root needs `GRADED_ACCEPT_REFUSALS=1` as well.
A native check or stress workload that passed and now does not, a
differential root whose outcome is worse, or a root that a target published
before and now refuses, as the recorded differential ledger shows, needs its
name in `GRADED_ACCEPT_LOSSES`, with names separated by semicolons, such as
`GRADED_ACCEPT_LOSSES='native rustfmt lib.rs;refused rs Data.List.Basic.map'`.
The refused run prints every loss it found and the value that would accept
them all. Say in the commit why each loss is right.
Run `opam exec -- dune build @tests/linear-performance` to check the linear
solver's work bound on the 1,649-row Flyspeck programme.

A passing test prints nothing but the name of each block in which no
assertion ran, which checks something only if it raises when that fails.
An executable fails as it ends, with status 2, when an assertion failed or
when a test module ran neither an assertion nor a block, so that every test
module linked into one executable runs; a mode that asserts nothing, such as a
child process a test spawns, calls `Check.helper` first. A test that
injects a fault asserts the
diagnostics it causes with `Check.reporting`, and reports measurements with
`Check.measure`.

Each test is a module `test_*.ml` under `tests`. Small tests of one area
that read the same inputs share an executable, named after the area, so
that the suite links few copies of the prover: their modules form a library
of `tests/dune` linked whole, and each runs as the executable starts. The
modules of `tests/language` that read no library source, for example, run
in `language_tests.exe`. A new test joins its area's executable when it has
the same inputs and changes no state of the process that the tests after it
would see, such as the environment, the working directory, the garbage
collector's settings or the kernel's authority to admit stored theorems;
otherwise it gets its own stanza. The suite checks
that every test module is named by a stanza or such a library.

To run one OCaml test, build its executable and run it from the directory
of the built tests, where its relative paths lead:

```sh
opam exec -- dune build ./tests/automation_tests.exe
(cd _build/default/tests && GRADED_CORES=2 ./automation_tests.exe)
```

A test that reads the library reads dune's copy of it, which building the
executable alone does not refresh. After editing a theory, run
`opam exec -- dune build @tests/runtest-test_simp` instead, naming the test,
or the executable it shares, such as `frontend_library_tests`.
One class of the command-line tests, or one test of a class, runs with

```sh
opam exec -- dune build bin/graded_cli.exe tests/workers/command_probe.exe @src/sdk/sdk
python3 tests/cli/cli.py _build/default/bin/graded_cli.exe _build/default/tests/workers/command_probe.exe CheckTests
```

### Prover changes

A change to automation, such as the simplifier and the other proof methods,
the arithmetic and SMT tactics, or the rules and facts they select, must not
break or markedly slow a library theory. `tests/canary/theories.txt` names the canary theories: every
theory an earlier prover change broke, and a small user of each proof method
and definitional feature. Check them, and the theories the runner selects
as those the change may affect, with the unchanged build and the changed one
before the change lands:

```sh
make canary BASELINE=/path/to/unchanged/checkout/_build
```

`tests/canary/canary.py` runs a standalone `graded_mcp` of each build in turn,
with a fresh private image store and a runtime directory of its own, so that
every theory of the canaries' import closures is checked from source by that
build and neither server meets an editor's shared one. Both builds check the
libraries of this checkout: the mathematics library, or the one `--library`
names, and the [libraries](libraries.md) built on it that `--library-path`
finds, by default those beneath `src/libraries`. They check one snapshot of
these libraries, taken when the run starts, so that a commit landing in the
checkout during the run cannot give the two builds different source. A
library in git is archived at the commit its checkout has, which the results
record as `sources`. Uncommitted and untracked changes beneath it, such as
drafts or an edit between its preparation and its commit, are left out of
the run: it names them as it starts, and the results record them. A library
outside git is copied, and the results record a digest of its files. Each canary is checked by a
server whose root is that of the library owning it, which finds the
libraries it requires on the same path; one store serves a build's servers.
One canary is checked at a time, with `--jobs` theories of its closure at once (two by
default) and the server's `--memory-limit` (6000 MiB by default).

For each theory the runner records its verdict and the work its commands
charged, the `documentSteps` of the [theory profile](profiling.md#time-an-import-closure),
which unlike the elapsed time does not depend on the machine or its load.
It takes them from the theory's first check of the run, which is from its
source. A later canary's closure may check the theory again with the proofs
the run's images recorded, charging little more than the elaboration, so
those checks are not counted, and a theory's steps do not depend on the
canaries before it.
Races between parallel deferred computations can move it by a fraction of a
percent between runs. Work that no proof is charged, such as computing a
deferred value or a theory's cached tables, is counted apart, as
`documentUnchargedSteps`, and this count does depend on the canaries and
theories checked before, which may have computed a shared value already.
The runner prints a table of the canaries before and
after, with steps, uncharged work and seconds, and the totals over every theory both builds
checked. It exits with status 1 when the candidate fails a theory, canary or
import, that the baseline checks, when a theory charges more than `--slack`
(1.5) times what it charged before, measured from at least `--floor` (200,000)
steps, or when it does more than `--slack` times the uncharged work it did
before, measured from at least `--uncharged-floor` (20,000,000) units, which
absorbs the shared work that moves between theories. A build that does not
count uncharged work, such as a baseline saved before the count existed,
shows `-` in the table, and the run notes that it was not compared. Status 2 means the comparison could not be made. A canary that fails
with the unchanged build cannot show whether the change is safe for it. The run
lists it as ungated and judges the change on the remaining canaries, and the
failing canary is a library defect to fix at once. The results, the
table and both servers' logs are kept in `--output`, a new temporary
directory by default; cite them with the change.

A run holds a machine-wide lock directory, `--slot` (default
`GRADED_CANARY_SLOT`, otherwise `/tmp/graded-canary.slot`), and refuses to
start while it is held, unless given `--wait`, or while less than
`--min-free` percent of memory is free. `--only THEORY` checks some canaries
alone. `--baseline-results` reuses the `baseline.json` of an earlier run of
the same baseline build on the same snapshot, the same commit of each
library, so that several candidates against one baseline
check it once. When one canary of such a baseline failed for want of time
under load, or a canary has joined the list since it was made,
`--merge-baseline JSON --only THEORY` checks that canary with the baseline
build alone and writes to `--output` a `baseline.json` that is JSON's with
its rows replaced or added; it exits with status 3 while any canary of the
result still fails.

The list is a floor. The run also selects the theories that the change may
affect, from what their proofs used. Every [theory image](checking.md#trusted-theory-images)
records the methods its proofs called and the engines they entered, and
`tests/canary/mechanisms.txt` names, for each prover module, the engines and
methods it implements: `src/automation/simplifier/simp` the `simplifier`,
`src/proof/proof_induction` the methods `induct`, `coinduct` and `cases`.
A row of `*` marks shared machinery, such as the kernel, that every proof
passes through, and a row of `-` a module that only reports or prints.
Every module beneath the table's gated directories, `src/automation`,
`src/backwards`, `src/derived`, `src/proof` and `src/trusted`, needs a row of
its own. A change to a gated module without one stops the run with status 2,
and `tests/canary/test_canary.py` fails while one is missing, so add the row
with the module. A module outside the gates selects only by a row; the
search controls, work counts and theory registries have rows.

The runner finds the OCaml modules changed by comparing the copies of `src`
from which the two builds were built, which a checkout's `_build` holds, or,
with `--changed-since REVISION` (`make canary SINCE=REVISION`), as what this
checkout changes beneath `src` since that revision, uncommitted and untracked
changes included. Where neither build holds its sources, such as a copy of
a build's `bin` directory, it notes that it cannot tell what changed and
checks the list alone. `--select on` refuses to run then, and `--select off`
never selects.

```sh
make canary BASELINE=/path/to/unchanged/checkout/_build SINCE=main CANARY_FLAGS=--plan
```

The theories selected are those whose recorded proofs used a name the
changed modules map to, or any theory where a module of `*` changed, and a
sample of the other theories, which guards against a row that names too
little. `--users-of NAME`, which may be repeated, adds the theories that used
a name directly. A built-in method is named as it is written, such as
`simp` or `omega`, and a method macro or extension by its qualified name. Every call counts, including
one in a macro's body or in an alternative that failed. An engine is named as
[What proofs used](checking.md#trusted-theory-images) lists, such as
`simplifier` or `omega_test`, and counts whichever method entered it: `auto`
and `clarsimp` run the simplifier without calling `simp`.

The runner reads the record with the baseline build's
`graded_cli users` from the images in `--users-store`, by default this
checkout's artefact store, which the editor and MCP engines keep current: the
store holds images of the unchanged build's format, which a candidate that
changes the image format cannot read. It counts only theories whose source the library
owning them holds, and only images written by a build that records the methods
and engines. A store yielding no image stops a run that asked for a
selection with status 2, saying whether the baseline reads no image, and
whether the candidate reads them, and so does a name of `--users-of` that no
theory used.

A selection is bounded. A theory costs the seconds of its latest check that
the store records, and adding one to the run costs its import closure less
what the list and the theories already chosen check anyway. When more than
`--users-limit` (20) theories used the names, or checking them would add
more than their share of `--users-seconds` (3600) recorded seconds, the run
chooses by cost: in turn for each name, among its users whose proofs took
longest, the one whose proofs took longest for what it adds, while it fits.
`--users-sample` (5) more are drawn from all the other theories, while they
fit what remains, by a generator seeded with `--users-seed`, by default the
names selected, so that a run is repeatable. The selection, with the modules
changed, the names each maps to and why each theory was chosen, is printed
as the run starts, ends the table, and is saved as `selection.json` in
`--output`. `--plan` prints the selection and the theories the run would
check, and stops. `--selected-only` (`make canary SELECTED_ONLY=1`) checks the
theories selected without the list. With `--baseline-results`, the baseline
build checks the selected theories that the saved baseline lacks, and adds
them to it. To see which theories used a name, run
`graded_cli users --root src/mathematics NAME...`. Without a name, it lists
every method and engine recorded, with the number of theories that used it.

The table ends with each library's verdict: of the theories it owns that the
baseline checked, those the candidate checked too, the regressions among
them, and their charged steps and uncharged work before and after. It is
saved as `libraries.json` in `--output`, so that a library's owner can read
what a change did to it.

When a change breaks a theory that the list does not name, add it, with the
reason in a comment. When a method or feature gains library users, add a small
theory that uses it.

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

`make check-libraries` checks every library of the repository:
`src/mathematics`, then each library of `src/libraries` after the libraries
it requires. Each is checked from its own root through the umbrella of every
namespace its `library.json` owns, and the checks share one artefact store.
`LIBRARIES` names a subset, `LIBRARY_JOBS` sets the theories checked at once,
`LIBRARY_WORKERS` the
[worker processes](checking.md#check-in-several-processes) each check
spreads them over, and `LIBRARY_CHECK_FLAGS` passes further `graded_cli check`
options, such as `--cold` to read no image or `--require-documentation`.

## Investigate performance

Use [proof traces](profiling.md) for automation and the checking benchmarks for
cold and warm dependency loads. `make bench-checking` accepts `JOBS`,
`WORKLOAD` and `THEORY`. Use `chain` for dependency chains, `ml` for
embedded OCaml and `artefacts` to compare proof reuse with source
checking for `THEORY`. The default `standard` workload loads the
whole library.
The artefact workload separates proof work from elaboration and other checking.

`make bench-synthetic` measures how checking grows with the size of a
library rather than with its proofs. It generates `THEORIES` in-memory
theories, each importing about `IMPORTS` others, in a graph shaped like the
library's: a common foundation, subjects that build on a few earlier
subjects, and trivial proofs. It checks them cold, then loads them again
with every import installed from its image, and reports seconds per theory
by ancestry size. Time spent outside a theory's commands is spent joining
its imports. It runs with the collector settings, host memory
measurements and memory budget of `graded_cli check`, and reports for each
load the process footprint as the load ended, the largest seen during
the load, the largest since the process started, which a later load
inherits from an earlier one, and the compactions that relieved it.
Compare runs at several sizes to see how a larger library will behave. With `SYNTHETIC_GRAPH=dense` in the environment it generates
the denser graph of the first measurements, in which ancestry grows to
about half the library. With `SYNTHETIC_GRAPH=umbrella` each subject has an
umbrella theory that imports its theories publicly, as each library directory
has, and a theory imports the umbrellas of the earlier subjects it draws on
in place of their theories, so that its imports bring every fact of those
subjects. With `SYNTHETIC_PACK=1` it packs the images the cold
load wrote before loading again, so that the second load reads its imports
from a [pack](checking.md#packs); each load reports the instructions it
retired, the measure to compare. The executable's optional sixth argument samples
the live heap during each load; each sample forces a full collection,
which lengthens the load and keeps the heap smaller than in an unsampled
run, so compare wall time and resident memory only between runs that
sample alike.
An RSS peak for one process is not the sum of concurrent worker processes.
With `SYNTHETIC_WRITE=DIRECTORY` the bench writes the library there as a
theory root and checks nothing, so that `graded_cli check Synthetic.Top`,
with or without [`--workers`](checking.md#check-in-several-processes), can be
measured on it. A check with workers reports the most memory its workers
held together. With `GRADED_WORKER_ESTIMATES=1` it also prints each unit's
memory estimate beside the peak its worker reported: the constants of
`bin/check_workers.ml` are calibrated so that no estimate falls short of its
peak by more than a quarter on calibrated graphs of two sizes; recalibrate
them when a change moves the peaks.
With `GRADED_VALIDATE_ANCESTRY` set, every import and every hint that asks
which theories an ancestry reaches also walks the ancestry as the closures
replaced, and fails on any difference; run it on large synthetic and library
loads after changing how ancestries are joined.
With `GRADED_VALIDATE_EXPORT` set, every theory loaded with an image store
also joins its imports from what they declare themselves, read from their
images, as an importer that installs none of them would, and fails where that
join or the theory read over it differs from its real import join; run it on
library loads, cold and from images, after changing what an image records or
how imports are joined.

Measure a fixed revision and workload. Record the cache state and what
ran. Avoid wall-clock assertions that depend on the machine's load.
When measuring memory, record both reachable data and the memory the
allocator retains after collection.

When reporting results, give the theorem and its hypotheses. For a native
experiment, give the program, toolchain, inputs and observed outcome.
