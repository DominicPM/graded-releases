<picture>
  <source media="(prefers-color-scheme: dark)" srcset="src/presentation/assets/graded-mark-dark.svg">
  <img src="src/presentation/assets/graded-mark-light.svg" alt="The Graded logo" width="96">
</picture>

# Graded

Graded is a theorem prover for higher-order logic. It records which
foundational principles each proof uses. You can develop constructive and
classical mathematics in the same library and see which proofs rely on
excluded middle or a form of choice.

For example, the first lemma below uses only intuitionistic logic. The second
uses classical logic, so its statement allows grade `C`.

```text
/// Every proposition implies itself.
lemma identity:
  shows p ⇒ p
by (intro; assumption)

/// Eliminate a double negation using classical logic.
lemma (at grade C) double_negation:
  shows ¬¬p ⇒ p
by blast
```

A theory can import both lemmas and keep its proofs constructive. A proof
that uses the second lemma needs a grade that permits classical logic.
[How to read a grade](docs/grades.md) explains the 22 grades.

## Highlights

- **Library.** The [Graded library](src/mathematics/README.md) and the
  [libraries built on it](docs/libraries.md) contain over five million lines
  of theory source, including definitions, proofs and machine
  specifications. The library has tags for 98 entries in
  Wiedijk’s list of 100 theorems and 610 in the 1000+ catalogue. See the
  [handbook's catalogue coverage](docs/library/catalogue.md#catalogue-coverage)
  for how the entries are counted.
- **Small LCF-style kernel.** Only the [OCaml kernel](src/trusted/kernel.mli)
  can construct theorem values. Graded defines datatypes, quotient types,
  type classes and well-founded recursion using existing kernel rules.
- **Consistency of Graded's logic.** The library proves
  [relative consistency of the formalised calculus and its definitional extensions](src/mathematics/Logic/Graded/Consistency/Definitional.grd)
  assuming a Zermelo universe and unrestricted choice. [The soundness
  argument](SOUNDNESS.md) explains what remains to be proved about the
  OCaml implementation and how to recheck proofs without loading images.
- **Architecture models.** The library includes the
  [Arm v9.4-A theories generated from Sail](src/libraries/aarch64/Language/AArch64/Specification/Specification.grd)
  and the [generated RISC-V theories](src/libraries/riscv/Language/RISCV/RISCV.grd).
  The translator supports [all 16 configurations in the pinned RISC-V test matrix](bin/sail_to_graded/README.md#risc-v-integration).
- **Iris-style separation logic.** Graded’s [step-indexed logic](src/mathematics/Logic/Separation/Separation.grd)
  includes ghost state, invariants and weakest preconditions. Its
  [adequacy theorems](src/mathematics/Logic/Separation/Adequacy.grd) establish
  partial correctness and thread safety for concurrent programs.
- **Solver certificates.** The library proves that any problem the
  [SMT engine](src/mathematics/Logic/SMT/Core/Soundness.grd) refutes has no
  model, and the [`smt`, `omega`, `cp_sat` and `milp` methods](docs/solvers.md)
  turn solver answers into certificates that are checked rather than trusted.
  `graded_cli smtlib` runs [SMT-LIB scripts](docs/solvers.md#smt-lib-scripts-from-the-command-line)
  directly, and `--certify` requests kernel checks for supported answers.
- **OCaml and Rust code generation.** Graded
  [exports checked definitions to OCaml and Rust](docs/export.md) and
  records the assumptions behind the generated code. The
  [naïve Bayes example](src/codegen/examples/README.md) shows how to generate
  and run the same predictor in both languages.
- **HTML generation.** [Publish checked theories](docs/html.md#publish-checked-theories)
  as a searchable HTML site with linked source, typeset mathematics and
  figures. The same tools [build the handbook](docs/html.md#publish-the-handbook).
- **LSP and MCP.** The [language server](docs/editor-protocol.md) powers
  [interactive checking in VS Code](docs/editor.md). The [MCP server](docs/mcp.md)
  lets agents try proofs in private branches and apply checked source edits.
- **Concurrent checking for agent swarms.** One [shared checking authority](docs/mcp.md#start-one-research-session)
  serves the editor and many local agents at once, checking independent
  theories in parallel on every core and sharing each check with everyone
  who needs it. Every agent explores on private branches, and each edit is
  [rechecked against the current library](docs/mcp.md#stale-tokens) as it
  lands, so a swarm can develop one library together without overwriting
  one another's work.
- **Odd Order Theorem.** The [Feit–Thompson theorem](src/mathematics/Algebra/Group/OddOrder/FeitThompson.grd)
  proves that a subgroup of odd order in a finite ambient group is solvable.
- **Proofs in progress.** The [Kepler density bound](src/mathematics/Geometry/Packing/Kepler/Marchal/Density.grd)
  still depends on two geometric inequalities, and the
  [four-colour development](src/mathematics/Geometry/Graph/Critical/FourColour/Core.grd)
  reduces a hypothetical straight-edge counterexample to a critical graph of
  minimum degree at least five. [Fermat’s last theorem](src/mathematics/Numbers/FermatLast/Exponents.grd)
  is proved for every positive exponent divisible by 3, 4, 5 or 7. The general
  case, which adapts the spectral argument of
  [OpenAI’s Lean proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/FermatLastTheorem.lean),
  is [proved conditionally](src/mathematics/Numbers/FermatLast/Conditional.grd):
  every exponent n ≥ 3 follows from the
  [spectral inequality](src/mathematics/Numbers/Spectral/Statement.grd), which is
  stated but not yet proved. Fermat’s last theorem therefore remains open here.
- **OpenAI mathematics releases.** Graded formalises
  [Seymour's second-neighbourhood theorem](src/mathematics/Combinatorics/Graph/SecondNeighbourhood/Seymour.grd)
  and the [generalised star-height bound of three](src/mathematics/Computability/FormalLanguage/Regular/StarHeight/Bound.grd)
  from the [OpenAI mathematics collection](https://github.com/openai/math/blob/main/CONTENTS.md).

## Get started

From the repository root, in an opam switch with OCaml 5.5.1 and flambda
(`make switch` creates one), run

```sh
opam install . --deps-only --locked
opam exec -- make build
opam exec -- dune exec graded_cli -- --version
```

The last command prints the release and the build identifier. Follow the
[installation guide](docs/installation.md) to create a switch, install the
commands on your path, make the mathematics library available to your own
[libraries](docs/libraries.md) or set up the optional tools.

| To get started with… | Read… |
| --- | --- |
| Writing proofs | [Your first theory](docs/first-theory.md) |
| Interactive editing | [VS Code](docs/editor.md) |
| The language | [Language reference](docs/language/README.md) |
| Existing mathematics | [Library guide](docs/library/README.md) and [catalogue](docs/library/catalogue.md) |
| Proof search with agents | [MCP guide](docs/mcp.md) |
| The implementation | [Contributor guide](docs/contributing.md) |

Read the [handbook](docs/README.md) in the repository, or run
`opam exec -- make book` and open `_build/book/index.html`.
The [publication guide](docs/html.md) lists the prerequisites and explains
how to build the separate mathematics site with `make html`.

## Project status

Each theorem's statement gives its assumptions and grade. The
[Kepler development](docs/library/kepler.md), for example, proves the
conjecture subject to inequalities that remain open.

When checking from source, Graded reconstructs proofs in a small OCaml
kernel. The editor can also reuse [trusted theory images](docs/checking.md#trusted-theory-images)
from an earlier check. Use [`graded_cli check --cold`](SOUNDNESS.md#rechecking-a-proof-from-source)
to rerun a theory and all its imports without images. The
[soundness argument](SOUNDNESS.md) explains what each route trusts.
The guarantees for [code export](docs/export.md)
cover the checked source equations. The generated OCaml and Rust programs
run outside the kernel.

## Contribute

Use the [issue tracker](https://github.com/DominicPM/graded-releases/issues) to
report bugs or propose features. For a bug, include the build identifier,
the smallest example that reproduces it and the expected and actual results.

To propose a change, fork the repository, work on a branch and open a pull
request describing the change and how you tested it. Read the
[contributor guide](docs/contributing.md) and [repository instructions](AGENTS.md)
first. Library contributions follow the [style guide](docs/library/style.md)
and use [MCP](docs/mcp.md) to check and apply changes to `.grd` files.

## Citation and licence

Mulligan, Dominic P. (2026). *Graded* [Computer software].
[GitHub repository](https://github.com/DominicPM/graded-releases).

For reproducible experiments, include the Git commit you used.

Graded is distributed under the [BSD 3-Clause licence](LICENSE), which
also lists the notices for the Arm and RISC-V models.
