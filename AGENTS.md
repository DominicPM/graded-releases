# Working on Graded

This file applies to the whole repository. More specific `AGENTS.md` files may
refine it for a subtree. The user's current instructions always take priority.

## Project

Graded is a theorem prover for higher-order logic written in OCaml. The
kernel records the foundational principles used in each proof. A judgement
has a grade, normally `I` for intuitionistic logic. Stronger grades can
permit additional logical principles or forms of choice. Any further
assumption remains an explicit hypothesis.

The repository contains:

- the OCaml parser, elaborator, kernel, proof engine, document engine, and CLI;
- the checked `.grd` mathematics library under `src/mathematics`;
- the Graded MCP research and checked-edit interface;
- the VS Code extension and editor protocol;
- documentation generation and interactive mathematical visualisations.

Read [README.md](README.md) for installation and first steps, then the
[handbook](docs/README.md) for the language reference, proof methods,
implementation conventions and tools. The [contributor guide](docs/contributing.md)
defines the trust boundary, repository layout and testing policy.
Before changing the mathematics library, also read the complete
[library style guide](docs/library/style.md). Pay particular attention to
theories and their imports, statement layout, structured proofs, notation,
foundational assumptions and figures. Each guide is authoritative within
its scope.

## Core priorities

1. Preserve the small trusted kernel and make foundational dependencies
   explicit. Never hide classical reasoning, choice, axioms, or constants.
2. Keep the checked library coherent, readable, reusable, and suitable as an
   example of good Graded proof style.
3. State mathematics with the weakest assumptions and grade the proof needs. Build general
   supporting interfaces before theorem-specific special cases.
4. Prefer familiar mathematical notation, clear definitions, and well-organised
   subject directories over hand-written encodings and duplicated developments.
5. Keep proof checking, editor feedback, and documentation generation fast and
   incremental. Diagnose performance with the Graded research tools.
6. Maintain precise trust and publication boundaries for proof search,
   extraction, code generation, and generated documentation.

Long-term projects include Fermat's last theorem, the four-colour theorem,
library consolidation and mathematical visualisation. The code generator
targets idiomatic Rust and OCaml, with tests on the `Data` and `Codata`
libraries. The executable Arm model translated from Sail is a separate
project. Integrate supporting results as soon as they are ready. Describe
a programme as complete only when its main result has been checked.

## Before changing anything

- Run `git status --short --branch`. The checkout may move during a session.
- Read nearby theories, their directory umbrella, and relevant guide text.
- Search for existing definitions, notation, lemmas, and duplicated material
  before adding anything.
- Preserve unrelated user and agent changes. Never discard or overwrite work
  merely to obtain a clean tree.
- For an audit-only request, do not edit, stage, format, test-fix, or commit.
  Report significant findings with paths, lines, scope, and executed evidence.

## Checked mathematics workflow

Use the Graded MCP server for all `.grd` work.

- Explore privately with `graded_context`, `graded_formulate`,
  `graded_experiment`, `graded_inspect`, and `graded_materialize`.
- A branch is proved only when the MCP result says it is proved after kernel
  reconstruction. An empty goal display alone is insufficient.
- Publish every `.grd` change through `graded_commit` followed by
  `graded_apply`, including imports, documentation, and whitespace changes.
- Do not edit `.grd` files with shell tools, Python, generic patch tools, or an
  editor save. Do not create scratch `.grd` files in the repository.
- Do not use `graded_cli check`, batch builds, or CLI profiling as a substitute
  for MCP checking. Use a traced MCP experiment to investigate a slow proof.
- During multi-stage development, prepare small batches with
  `checkDependants: false` and land them promptly. Run the whole-library check
  once at the end of the integrated programme, or when the user asks for it.
- Use managed MCP jobs for operations expected to exceed roughly two minutes.
  Several independent jobs may run concurrently, but do not duplicate a load or
  check already in flight.
- MCP connections and handle namespaces may be shared. Each worker keeps at
  most one call in flight, releases only handles it created, and never performs
  a bulk release.
- Respond to MCP load reports. Use bounded concurrency: keep independent work
  moving without filling every core with redundant importer checks.

Agents that cannot apply through the lead's MCP connection should return exact
source text or replacements, direct-import validation evidence, and a concise
manifest. The lead reviews and republishes the exact batch on `main`.

## Mathematical design

- Graded types may be empty. Do not assume a polymorphic inhabitant; carry an
  explicit witness or padding value when a construction needs one.
- Keep constructive and classical variants distinct. Give finiteness,
  infinitude, decidability, and choice assumptions their precise meanings.
- Use the weakest algebraic, order, topological, or logical structure required
  by the proof.
- Reuse and extend generic interfaces. Put reusable prerequisites in their own
  subject theories before their concrete consumers.
- Avoid theorem-specific predicates or strengthened assumptions introduced only
  to make automation succeed.
- If a natural proof exposes an automation, elaboration, or notation defect,
  fix the underlying mechanism when feasible instead of encoding a permanent
  workaround in the library.
- Never claim a semantic interpretation, geometric realisation, planarity,
  extraction theorem, or headline mathematical result that the hypotheses and
  proof do not establish.

## Library structure and imports

- Choose the subject, directory, declaration names, and public owner before
  developing a theorem family. A large flat directory is a design defect to
  fix, not a precedent for another long filename.
- Multiple theory filenames sharing a mathematical subject prefix require a
  subject directory. For example, `InjectionFormula.grd`,
  `InjectionSemantics.grd`, and `InjectionComposition.grd` belong together under
  `Graphs/Injections/` as `Formula.grd`, `Semantics.grd`, and `Composition.grd`,
  with an `Injections.grd` umbrella. Apply the same rule recursively:
  `InjectionWitness*.grd` belongs in `Graphs/Injections/Witnesses/` with short
  filenames. Do not wait for a numerical file-count threshold or add another
  prefixed sibling to an existing flat family.
- Before publishing a new theory or extending a family, inspect all sibling
  filenames for shared subject prefixes. If the family is flat, include its
  complete checked migration or complete that migration first. When repairing
  an existing area, inventory and migrate every such family; moving one example
  does not make the remaining layout acceptable. A broad namespace such as
  `Sets.ZFC` must not collect application families as prefixed root files.
- When a subject spans several theories, put them together in a subject
  directory; subdivide substantial families further. Keep a subject's formulas,
  semantics, constructions, and laws together. Do not create parallel global
  `Formulas`, `Semantics`, or `Constructions` directories that scatter one
  mathematical development across implementation layers.
- Place generic material according to what its definitions and hypotheses
  actually express. An arbitrary-target injection is not specifically
  countability, and a generic graph update does not belong to formula coding
  merely because an evaluator uses it. Generic foundations must not live under
  a particular application such as forcing or CH.
- Use short, descriptive names within the subject namespace. Remove redundant
  subject prefixes when choosing new names; use `Basic` for foundational
  definitions and laws. Avoid one-file directories for coherent standalone
  theories and avoid creating a separate tiny theory for every proof step.
- A theory's qualified name matches its path below `src/mathematics`.
- Every directory has an umbrella theory named after the directory. It publicly
  re-exports every sibling theory and subdirectory umbrella in alphabetical
  order and declares nothing else. For example, `Sets/ZFC/Pairs/Pairs.grd`
  owns `Sets.ZFC.Pairs.Pairs`, with sibling theories such as `Basic.grd`.
- Use `import ... public` only in umbrella theories. Ordinary theories import
  their dependencies privately.
- Imports are not transitive. Directly import the theory that owns every used
  declaration, instance, notation, simplification rule, or algebra law.
- Keep imports alphabetised by theory name. Add a new theory and its umbrella
  wiring in the same atomic change.
- Generic interfaces must not import their concrete instances.
- Group related material into coherent directories and subdirectories. When
  moving a theory, update its qualified declarations, every importer, public
  owner, documentation link, guide, catalogue, and affected code or test
  reference in the same coherent change. Search the whole repository.
- Use the checked MCP publication mechanism for source moves as well as text
  changes. Do not leave obsolete copies or forwarding theories to avoid
  completing a migration. Existing namespace exceptions documented in the
  library style guide must be considered explicitly.
- New material can enter the correct subject directory while existing
  dependencies await migration. Import their current actual owners and update
  those imports with the later move; do not block independent proof work on
  nonexistent future dependency paths.

## Statements, notation, and definitions

- Every declaration has useful `///` documentation that explains its
  mathematical meaning, conventions, edge cases, grade, and proof idea where
  helpful.
- Follow the statement alignment and structured-proof indentation rules in the
  library style guide exactly. Existing nonconforming files are not precedents.
- Group variables of the same type, and put different type groups on separate
  `fixes` / `and` lines. Give each assumption its own clause. Align the right
  edges of `fixes`, `assumes`, `shows`, `obtains`, and `and`; apply the analogous
  rule to `fix`, `assume`, and `and` in local blocks. Add type declarations only
  when inference needs them or a deliberate scope restriction requires them.
- Indent nested proof and context bodies by two spaces. Keep reasoning steps
  and their justifications readable on separate lines, following the style guide's
  permitted chaining forms. Put exactly one blank line between declarations;
  attach each documentation block to its declaration. Use unquoted headings,
  such as `section Genericity`.
- Prefer structured proofs with meaningful intermediate facts. Split long or
  slow proofs into reusable helper lemmas.
- Keep a short proof short. Reject ceremonial `proof -` / `show ?thesis` / `qed`
  wrappers around one tactic, repeated identical induction branches, and long
  scripts that manually perform routine logical decomposition. Use calculations
  for equality chains and structured cases when they explain distinct arguments.
- Parenthesise methods with arguments or combinations, such as
  `by (simp add: compose.def)` and `by (unique; auto)`. Leave zero-argument
  methods bare, such as `by simp`. Use `auto` only as a finishing method.
- Use automation deliberately. Cite the local facts and registered rules a step
  needs; do not depend on accidental ambient facts.
- Use familiar Unicode or mixfix notation where mathematicians have an accepted
  notation. Establish the notation before writing its theorem family and use it
  in definitions, statements, proofs, and exposition. Adding an unused notation
  declaration while continuing to spell out its implementation is insufficient.
- Do not invent symbolic notation for concepts normally written as named
  predicates. Avoid raw function names when an established mathematical symbol
  or existing library combinator expresses the statement clearly.
- Keep statements neat: prefer composition, identity, constants, pairing,
  images, products, bounded quantifiers, and subject notation to lambda-expanded
  encodings.
- Introduce shared mathematical quantities and reusable abstractions at their
  natural owner. Do not expose large repeated encodings or copy valuation,
  freshness, coordinate-decoding, or graph-construction scaffolding into every
  theorem. Extend the canonical interface instead.
- Read definition bodies during review. Use `let` and pattern bindings to avoid
  repeated expressions and chains of `fst`/`snd` projections.
- Use natural namespace-scoped names. Fact names use full operation words such
  as `multiply`, `subtract`, `negate`, `member`, and `divide` rather than opaque
  abbreviations.
- Omit redundant `(at grade I)` annotations. State every stronger grade exactly.

### Notation is a checked mathematical interface

- Inspect existing notation and reuse its canonical operation or predicate.
  Prefer `g ∘ f`, `(x, y)`, `f(x := y)`, `𝒫 A`, and ordinary bounded
  quantifiers where their meanings apply. Do not invent symbols for predicates
  normally written by name, or globally reserve ordinary variable names.
- Keep the semantic world explicit. For example, `x ∈[U] A` denotes membership
  in the supplied universe, while `(x, y) ∈[U; C] g` denotes a represented graph
  edge with a carrier-bounded pair witness. Neither means meta-level membership
  `x ∈ C`; neither supplies a chosen pair value or function evaluation.
- Do not present a relation as a total operation without proving the necessary
  existence and uniqueness, or restricting its domain honestly. Function and
  injection notation must describe the actual graph guarantees; a relation
  allowing extraneous edges must not silently acquire the notation of a strict
  function.
- Put optional or conflicting notation in documented bundles. Activate it with
  `context includes ... where ... end` around the declarations that use it.
  Keep bundle declarations outside those scopes and import the actual owner.
- Before publication, check precedence, associativity, binding scope, inferred
  types, and expansion to the intended term. Inspect printing while the notation
  is active, then reparse the exact printed statement. Exercise abstract and
  concrete carriers where relevant, ordinary surrounding notation, and shared
  import ancestry. Successful parsing alone is not sufficient evidence.
- Migrate a coherent existing interface together with its notation, including
  the canonical owner's own statements and proofs. Keep distinct interfaces
  distinct when they express different semantics.

## OCaml and language implementation

- Preserve explicit trust boundaries, provenance, isolated state, and precise
  diagnostics. Reject invalid states early rather than relying on late opaque
  failures.
- Do not special-case a library theory or theorem in the prover.
- Keep one supported syntax. When replacing syntax or semantics, migrate every
  use and remove the superseded form rather than retaining compatibility code.
- Give each OCaml module an `.mli` interface with useful OCamldoc. Follow the
  repository's existing OCaml naming and formatting conventions.
- Keep implementation structure and names consistent with nearby modules.
  Factor reusable mechanisms at their owning layer; avoid duplicated helpers,
  compatibility aliases, theorem-specific branches, and unexplained constants.
  Update interfaces, callers, diagnostics, and focused tests together.
- Language features must have coherent syntax and semantics across the relevant
  constructs, not a runtime-only patch.
- Code generation must preserve grades, provenance, and source-semantics
  assumptions. Generated Rust and OCaml should be idiomatic and reviewable.

## Documentation and visualisations

- Documentation links are checked interfaces. Renames and moves update every
  affected link in the same change.
- Treat warnings, broken links, hidden-constant diagnostics, and failed figure
  renders as errors and fix them immediately.
- `make html` is a documentation-generation task. Keep it incremental and do
  not add an implicit whole-library validation pass.
- Follow the existing Graded diagram palette and shared TikZ styles. Inspect the
  rendered output, including labels, clipping, theme variants, and small sizes.
- Add interactive figures and animations only where they materially clarify the
  mathematics. Follow the existing theming and accessibility conventions, and
  provide a useful static or reduced-motion presentation.
- Keep implementation details out of reader-facing exposition unless they help
  explain a mathematical or semantic choice.

## Validation

- Check the exact theory from its declared imports; a broad scratch context can
  mask missing imports.
- For `.grd` changes, the MCP prepare receipt is the primary proof evidence.
- All proof, importer and whole-library checking goes through the MCP server;
  do not use `graded_cli` batch checking or style commands. The lead enforces
  style by reviewing every change against the library style guide.
- Run focused implementation tests for changed OCaml, editor, protocol, or
  documentation code. Do not add tests that merely restate an implementation.
- Do not run repeated or concurrent whole-library builds. The lead runs one
  final library check after the integrated work is ready.
- Fix every failure or warning encountered, regardless of which change first
  exposed it. Do not dismiss a red result as pre-existing or flaky.
- Use the repository's opam switch for compiled tools: prefix relevant Dune and
  executable commands with `opam exec --` when a build is actually required.

## Multi-agent work

- The lead assigns work and decides which changes to accept. Workers submit
  small changes for review as they finish them. The lead reviews each change,
  integrates accepted work promptly and immediately assigns the next task.
- Isolate filesystem-writing workers in worktrees. Workers doing `.grd` proof
  research use private MCP branches and return exact manifests; they do not
  modify the shared checkout.
- Keep new mathematics to one theory or a few tightly related theories per
  commit. Batch mechanical migrations by coherent area rather than by line.
- Review every definition, statement, proof, import, notation, documentation
  paragraph, and public export. Send mathematically or stylistically defective
  work back with a precise diagnosis.
- Check proofs and source style separately. Neither check proves
  that a development has the right directory, notation, abstraction, assumptions,
  or exposition. The lead must make that judgement from the complete source
  before authorising publication, even when all automated checks pass.
- Require each handoff to identify its actual subject owner, reused interfaces,
  notation, and exact validation evidence. Reject a header-only reorganisation
  that leaves the new body contrary to these rules. Review already-landed
  material when a defect reveals a wider problem; do not only constrain future
  additions.
- Agents do not run baselines, whole-library checks, `make html`, or redundant
  importer checks. The lead owns integration and final validation.
- Keep the machine responsive. Stagger expensive work after a restart, observe
  shared MCP capacity, and cancel redundant work rather than allowing silent
  contention.

## Git and commits

- This project normally lands approved work directly on `main`; do not create a
  PR or merge commit unless the user asks.
- Stage explicit paths. Review `git diff --check`, the complete diff, and the
  worktree status before committing.
- Make atomic commits as soon as a coherent checked unit is ready. Do not hold
  several completed theories for a large milestone commit.
- Commit subjects describe durable mathematical or engineering content in short
  imperative prose. A commit message is not a diary: do not mention agents,
  phases, validation commands, temporary manifests, or orchestration history.
- Do not add `Co-Authored-By` or other agent attribution trailers.
- Never commit scratch files, generated logs, temporary scripts, stale source
  snapshots, or private MCP artefacts.

## Completion and reporting

- Distinguish private proof evidence, focused MCP preparation, applied source,
  git commits, importer checks, and whole-library validation. Report only what
  actually ran.
- Give precise file and declaration names and identify any remaining
  mathematical gap. A supporting layer is not the headline theorem.
- If work is blocked, state the exact failed command or MCP diagnostic and the
  next concrete step. Do not silently wait or repeatedly retry the same load.
- Give active agents distinct tasks and integrate accepted changes on
  `main` throughout a long programme.
