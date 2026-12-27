# Generate OCaml and Rust

`graded_cli export` generates OCaml and Rust from checked definitions. You
choose the definitions to export (the *roots*). Graded finds their dependencies,
checks the equations it will use and records the assumptions behind the
generated code in a manifest.

## What an export claims

A root marked `sourceCertified` in the report has a kernel-checked
theorem relating its executable equations to the source definition.

Neither backend proves that its target program implements those equations
or that the emitted bytes encode that program. For example, Graded has a
[model of OCaml](../src/libraries/ocaml/Language/OCaml/OCaml.grd), but the exporter
does not verify its output against that model. The report therefore sets
`certified`, `nativeModelChecked` and `serializedBytesChecked` to `false`.
The manifest records assumptions about translation, the compiler, the
runtime and any external operations. Each generated file carries a warning.
Pass `--external-contract` to `export generate` to accept these obligations.
`export generate` also checks that a compiler accepts the output, for every
target whose compiler it finds, and warns loudly about each target it could not
compile (see [Validate with a compiler](#validate-with-a-compiler)).

## Write a profile

For a small example, save this theory as `Example.grd` in an empty directory
called `theories`.

```text
theory Example where

/// Binary trees with unlabelled leaves.
data tree = Leaf | Fork tree tree

/// Exchange the two branches at the root.
fun flip : tree → tree where
  flip Leaf = Leaf |
  flip (Fork l r) = Fork r l
```

In the parent directory, save the following as `export.toml`. It requests
both targets and sets the proof bound to intuitionistic logic.

```toml
version = 1
theories = ["Example"]
roots = ["Example.flip"]
world = "I"

[targets.ml]
profile = "ocaml-5.5-v1"

[targets.rs]
profile = "rust-2024-v1"
```

Use `name : type` to select one instance of a constant. To select all eligible
constants declared in a loaded theory, use `Theory.*`. This includes private
definitions but excludes constructors, propositions, internal constants and
quotient presentations.

Each target table chooses a compatibility profile, which specifies the
language edition and minimum compiler version. Optional tables control
names and placement, select backend options and map types and operations
to native equivalents.
For example, you can map natural numbers to an exact arithmetic library.
See the [mapping reference](../src/codegen/README.md#implementations-and-mappings).

## Plan, then generate

`export plan` loads the theories and reports, for each target, the symbols
that each root reaches, the equations it selects and any unsupported
features. Planning produces a report without generating code.

```sh
graded_cli export plan --root theories --profile export.toml \
  --json plan.json --events plan.jsonl
```

`export generate` plans again, recovers each definition's executable cases
with their proofs, lowers them to the target language and publishes the
package.

```sh
graded_cli export generate --root theories --profile export.toml \
  --output generated --external-contract --json generation.json \
  --events generation.jsonl
```

The output path must be new. The generator stages the package privately
and publishes it by creating a symbolic link at that path. The link
names a hidden sibling directory, `.graded-generation-` followed by random
characters, which holds the package: copy it with `cp -r` and you copy the
link, not the files, and removing the link leaves the sibling. Use
`cp -rL`, or move or delete the sibling directory together with the link.
An interrupted export removes its private stage, named
`.graded-generation-pending-` and the process number, when the process
receives SIGINT, SIGTERM or SIGHUP; after SIGKILL the next export beside the
same output removes it. The package contains one directory per target and
`graded-manifest.json`.
`--events` streams a JSON record each time a symbol changes state during
the export. `--json` writes the complete report when the export ends.
Each names a new file: an existing one, such as the event stream an earlier
failed run left as its record, is refused before anything is loaded.
Progress goes to standard error unless you pass `--quiet`.

By default, a single refused root blocks publication for all targets.
To keep successful roots, set `partial = true` at the top of the profile.
Each target reports the roots it omitted and why.

## Check a checked-in export

A generated file records, in its header, the digest of the definitions and
laws it was generated from. `export status` plans the profile's `ocaml`
target, which loads the theories but generates nothing, and compares the
library's digest with the one in `NAME.ml` of the directory given by
`--exports`, where `NAME` is the profile's file name without `.toml`. It
names the export to regenerate and exits with status 1 when they differ.

```sh
graded_cli export status --root src/mathematics \
  --profile src/automation/solvers/profiles/lra.toml \
  --exports src/automation/solvers
```

## Validate with a compiler

`export generate` compiles every generated unit before publication, with every
compiler warning an error, for each target whose compiler it finds on the
`PATH` or through `--compiler`. A compilation failure prevents publication.
When no usable compiler is found for a target, the package is still published,
but a warning on standard error says that the target's code was published
without being compiled, and the manifest and report record it under
`validation.skipped` and `validationSkipped`, with `validated` false. Treat
that warning as a failure of the export in any automated job. A compiler that
is found but older than the profile's minimum fails validation instead.

Three options choose how strictly to validate:

- `--validate` demands validation: a missing or unusable compiler refuses
  publication. Naming `--compiler` or `--include` has the same effect.
- `--no-validate` publishes without compiling anything and without a warning,
  which suits a regeneration whose output is checked elsewhere.
- With neither, each target is validated if its compiler is found, as above.

```sh
graded_cli export generate --root theories --profile export.toml \
  --output validated --external-contract --validate
```

`--target NAME --compiler PROGRAM` selects one target and its compiler, and
`--compiler-timeout SECONDS` bounds the processor time of each compiler run.
`export toolchain --profile export.toml` reports, without generating
anything, whether the compilers found satisfy each target's profile.

For exports that use exact arithmetic, OCaml validation finds the runtime
interfaces in the Graded SDK automatically.
The Rust runtime is a Cargo crate: build it once with
`opam exec -- dune build --root . @tests/native_inputs` and pass its directory,
`--include _build/default/tests/rust_runtime`. `--include DIRECTORY` names any
further directory containing the required OCaml interfaces or compiled
Rust crates (`lib<name>.rlib`).

## Read the report

Each target in the JSON report has its plan, its generation and, under
partial publication, its refused roots. A generation lists every root with
its state, the functional items recovered with their proof status, and
the assumptions about the generated code. A failure names the symbol
responsible and its source location. The report also lists roots blocked
by another symbol's failure. The code `export.resource_limit` identifies
an exhausted step budget. For a large export, increase `max_steps` in
the profile.

The [code generator guide](../src/codegen/README.md) covers the profile
reference, the trust boundary in full, and how each language lays out
modules, names and documentation. [`src/codegen/examples`](../src/codegen/examples/README.md)
exports a naïve Bayes classifier with exact arithmetic and compiles a client
against it.
