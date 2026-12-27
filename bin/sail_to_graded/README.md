# sail_to_graded

This Sail plugin translates Sail models into Graded theories. The Arm
profile generates `Language.AArch64.Specification`. The
[RISC-V profile](#risc-v-integration) uses the same translator.
The plugin has its own Dune project and opam switch. Run the commands below
from the repository root.

## Toolchain

The plugin links against libsail. Its compiler version differs from the
one used to build Graded.

| Component | Version |
| --- | --- |
| opam switch | `graded-sail` |
| OCaml | 5.4.1 (`ocaml-system.5.4.1`) |
| sail | 0.20.3 |
| libsail | 0.20.3 |
| dune | 3.24.2 |
| z3 | on the `PATH` (Sail uses it to check the model) |
| sail-arm | commit `7d058164` (arm-v9.4-a) |

The setup script needs an existing OCaml 5.4.1 compiler. It looks in
`GRADED_SAIL_OCAML_BIN`, the default opam switch and then `PATH`. If your
default switch builds Graded, set `GRADED_SAIL_OCAML_BIN` to a separate
5.4.1 compiler’s `bin` directory. Install Z3 with your package manager
(`brew install z3` on macOS). To change the switch name, set
`GRADED_SAIL_SWITCH` before setup and use the same value for later commands.

```sh
bin/sail_to_graded/toolchain.sh setup
```

The script creates the switch and installs Sail and libsail. The Makefile
uses `toolchain.sh` to select and check the switch.

```
make sail-to-graded        # build the plugin
make sail-to-graded-test   # the golden tests
make sail-arm-sources      # fetch the pinned Arm model
make sail-arm-model        # translate the pinned Arm model (see Surveying)
make sail-riscv-sources    # fetch the pinned RISC-V model
make sail-riscv-check      # translate the published RISC-V configurations and compare them
bin/sail_to_graded/toolchain.sh check          # preflight alone
bin/sail_to_graded/toolchain.sh exec COMMAND   # any command in the toolchain
```

## Building

`make sail-to-graded` builds `bin/sail_to_graded/_build/default/sail_plugin_graded.cmxs`.
Without `make`, run `bin/sail_to_graded/toolchain.sh exec dune build --root
bin/sail_to_graded ./sail_plugin_graded.cmxs`.

## Testing

`make sail-to-graded-test` translates each `test/NAME.sail` fragment and
compares the output with `test/NAME.expected`. It repeats the test with
`OCAMLRUNPARAM=R` to help detect dependence on hash-table iteration order.

In Graded’s own switch, `opam exec -- dune build @tests/sail-goldens`
checks the expected theories against their library imports and reports
errors, warnings and missing documentation. `make test-integration` also
runs this check. An exception
list records any expected failures and their reasons. An unexpected success
also fails the test so that the corresponding exception can be removed.

## Running

```
bin/sail_to_graded/toolchain.sh exec sail \
  --plugin bin/sail_to_graded/_build/default/sail_plugin_graded.cmxs \
  --graded --graded-output-dir OUT \
  --graded-theory-prefix Language.AArch64.Specification \
  --graded-library bin/sail_to_graded/library.tsv \
  [--graded-names NAMES.tsv] [--graded-words WORDS.tsv] [--graded-docs DOCS.tsv] \
  [--graded-features FEATURES.tsv] [--graded-register-groups GROUPS.tsv] \
  MODEL-FILES...
```

The options are:

- `--graded-allow-partial`: write the theories of a partial translation,
  leaving out each selected type, register, register initialiser, constant,
  function body, requested root or environment outcome that the translator
  cannot handle. Without it a translation must be complete: any such
  omission, or a failed bounded instance without a fallback for its caller
  (recorded in `bounded.tsv`), or a finite-width family missing a width
  instance checked by Sail, fails the run. On failure the translator writes
  coverage reports but leaves existing theory files unchanged. Those files
  belong to an earlier run. Completeness here concerns translation only. It
  establishes neither proof checking nor semantic preservation. A partial
  translation is a survey of what the translator reaches, not the model, and
  its theories should not be committed as one.
- `--graded-output-dir DIR`: where the theories and the name table are
  written (default `graded`).
- `--graded-theory-prefix PATH`: the theory path of the generated theories
  (required; for the Arm model, `Language.AArch64.Specification`).
- `--graded-library FILE`: the binding table of the library interface the
  translation targets (required; `library.tsv`). The translator names no
  library declaration or theory itself: each operation, type and notation
  it emits is a role, and the table gives the role's Graded name and the
  theories that own it, which the generated theories import. An owner with
  the prefix `qualified ` is imported without opening its namespace.
  Reorganising the library means editing the table.
  A role may be bound to a notation template instead of a name: the
  notation's text with `·` for each argument slot in order, as `|·|` for
  `real absolute`, which prints Sail's `abs_real(x)` as `|x|`. The term
  keeps the role, so the translator's checks of a role still apply, and
  the template is used only when the application is printed, its
  arguments written in the slots. A template must begin and end with a
  delimiter token (a run of symbol characters without spaces, letters,
  digits, underscores or primes) that does not recur between its slots,
  and adjacent slots must be separated by text. Such a template encloses
  its arguments, so it is atomic: it is never parenthesised, and its
  arguments are written at the loosest level against its delimiters, as
  the prover itself prints such notation (`||x| - y|`, `|if c then x else y|`).
  Any other template fails the load rather than being given a guessed
  precedence, and an application with the wrong number of arguments is an
  error.
  Entries named `sail external NAME` and
  `sail external signature NAME` additionally record a trusted correspondence
  between a model-declared pure Sail external, its Lem binding and its checked
  Sail signature. A binding entry can list alternative Lem names separated
  by commas when each has the same reviewed meaning at that signature.
  Separate explicitly reviewed signature alternatives with semicolons.
  A missing or mismatched entry refuses intrinsic translation.
  The translator checks the same entries for Sail library primitives
  (`Terms.library_primitives`), including string operations and the integer
  divisions `ediv_int`, `emod_int`, `fdiv_int` and `fmod_int`. If the library
  defines a function in Sail, as for `fdiv_int` and `fmod_int`, the binding
  is `Sail definition`. Table comments specify rounding and the quotient
  and remainder for division by zero.
  These correspondences are assumptions about the external implementation;
  matching its declaration does not prove its native behaviour. Signatures are
  matched exactly after renumbering Sail-generated type variables, so equivalent
  declarations may require a new reviewed entry.
  An effectful Lem binding listed under `sail word choice external NAME`,
  with a checked signature returning a fixed-width word from `unit`, becomes
  one nondeterministic word choice. The RISC-V Lem platform's
  `plat_get_16_random_bits` uses this correspondence.
  The Lem string correspondences assume character sequences. Concatenation,
  length, and prefix and suffix selection use the corresponding Graded
  list operations. Counts are in characters under this contract.
- `--graded-model-profile FILE`: the profile of the model, a tab-separated
  table whose rows are `notice` and a line of the notice that heads every
  generated theory, in order; `subject` and the noun phrase by which the
  generated documentation names the model; and `measure`, the MD5 digest of a
  termination-measure file and its name, which the generated theories note
  when the model's sources include that file (see Surveying). The translator
  names no model itself: without a profile, a theory has no notice and its
  documentation speaks of "the specification". The Arm model's profile is
  `arm/profile.tsv`, with Arm's licence notice; the golden fragments have none.
- `--graded-names FILE`: a tab-separated table of curated names, one Sail
  name and its Graded name per line. Curated names override the mechanical
  naming rules; each Graded name must be a simple non-keyword identifier.
  Curated type and function names are checked for collisions, and function
  names cannot hide library operations. The option may be repeated, and a
  later entry wins. Use `Record.Field` for a field, for example `ProcState.N`.
  The translator prefixes the field name with the record name if it would
  clash with another field, definition, type or library name.

  Use `register Name` to rename only the register. For example, Arm’s SVE
  registers `_P` and `_Z` become `sve_p` and `sve_z`, leaving `p` and `z`
  free for implicit variables. Lines starting with `#` are comments. The Arm
  model's curated names are `arm/names.tsv`, which the golden tests use too.
- `--graded-words FILE`: the table of abbreviations in the names of Arm's
  encodings and instruction classes, one abbreviation and its expansion
  per line, from which the decoders and executions of instructions are
  named (see Naming); the Arm model's is `arm/words.tsv`.
- `--graded-docs FILE`: a tab-separated table of docstrings, one Sail name
  and its documentation per line. Record fields and constructors use
  `Type.Member` (for example, `MAIRType.Attr0` and
  `SecurityState.SS_Secure`); events use `event.SailOutcome`. A bounded
  function instance can have a distinct `Function.bounded` entry. For Arm, `arm/docs.tsv` supplies the prose.
  A declaration without an entry receives the pragma
  `#[allow(missing_documentation)]` on its own line. A member without an
  entry inherits the declaration’s documentation or pragma.
- `--graded-features FILE`: the table of architecture feature names, shared
  with the configuration-theory generator. Feature enumerations are model
  datatypes, and their registers are ordinary mutable state. Register
  initialisers are not imposed by the generated state type; callers must
  supply an appropriate initial state and perform any model initialisation.
  Model functions such as `IsFeatureImplemented` and `HasArchVersion` use their own bodies;
  no correspondence with configuration accessors is assumed. Sail-generated
  default enum-to-number conversions are retained when referenced and their
  complete match agrees with the declaration order; other unsupported
  operations are refused.
- `--graded-register-groups FILE`: a table dividing the machine state into
  groups of registers. Write tab-separated rows as follows.

  - `group NAME DOCUMENTATION` declares a top-level group.
  - `subgroup PARENT NAME DOCUMENTATION` adds a group within a previously
    declared group. Group names use lower_snake_case and are unique
    throughout the table.
  - `registers PATTERN GROUP` puts the matching registers in the group.
    The pattern uses Sail register names, with `*` matching any sequence
    of characters. Use `root` for direct fields of the machine state.

  The first matching rule decides the placement. The translator checks
  the whole model before taking a slice. Every register must match a rule,
  every rule must be the first match of some register, and every group must
  contain a register directly or through a subgroup.

  Each nonempty top-level group has a field `g_group` in `State.state`.
  Its record contains its registers and nonempty subgroup records.
  Every register keeps its lens name and type. The generated lens composes
  the group lenses along the path to the register's field, and the
  vector-length predicate reads it along the same path.
- `--graded-state-shards`: emit machine types, register group records,
  vector lengths, and register lenses as separate theories under
  `State`. The `State.State` umbrella re-exports this interface.
  Generated callers import the owners of the state operations they use.
- `--graded-profile-source FILE`: declare an explicitly selected Sail splice
  as the model profile. This requires exactly one command-line `--splice`
  referring to that file and rejects models containing inline splice options,
  including inactive ones. The generated theories record the splice digest;
  an explicitly selected splice is recorded even without this declaration.
  A saved model retains that selection and refuses a changed source on reload.
  Inline splice options are reported separately because source tracking does
  not establish whether they were active. `--graded-no-profile-source` clears
  a prior declaration in a shared process.
- `--graded-save-ast FILE` and `--graded-load-ast FILE`: save the
  type-checked, rewritten model, or translate a saved one instead of the
  input files. The full model takes about 17 minutes and up to 12 GB to
  check and rewrite, so it is checked once and the translation developed
  against the saved copy, which belongs in a scratch or build directory,
  never in the repository. The copy keeps the type environment's closures,
  so it records the digests of the sail executable, of explicitly requested and
  automatically discovered plugins other than this one, of this plugin's front
  end (below), and of the transitive source
  files, including splice files, project-listed sources and nested and directive-only includes,
  as well as project and configuration files supplied on the command line or
  in source option directives. It tracks
  includes in inactive branches and whether an included file was absent;
  existing included files must be readable and parseable even if inactive.
  Sail's registered option specifications distinguish option arguments from
  `.sail` source arguments; an expanding or rest-consuming option cannot be
  inspected and is refused when the source manifest is needed. Sources handled
  by plugin-defined non-`.sail` file handlers are likewise refused at that
  boundary, because their transitive inputs are not known to this translator.
  A copy is refused if any recorded source changes, disappears or appears.
  Saved models contain marshalled OCaml closures: load only trusted files.
  The digests detect changes and are not authentication against forgery.
  Saving also refuses a destination that names a recorded input, executable
  or plugin, including through a symbolic link.
  Older saved-model formats are refused and must be regenerated.

  The plugin is split into a front end, which prepares and captures the model
  (`saved_model.ml`: the Sail rewrites, the bitfield layouts, the capture, the
  source manifest, saving and loading, with `bitfield_getter.ml` and
  `constant_arithmetic.ml`), and a back end, which translates it (the other
  modules). A saved model is keyed on the front end alone, by the digest of
  its sources that the build generates as `Front_digest.value`, and not on the
  plugin's file or path: the plugin file must be named `sail_plugin_graded`, and
  every other plugin is still identified by its file. Editing the back end
  (`terms.ml`, `context.ml`, `control_flow.ml`, `simplify.ml`,
  `library_terms.ml`, `functions.ml`, `types.ml`, `naming.ml`, `library.ml`,
  `machine.ml`, `graded.ml`, the plugin's options and output) therefore leaves a
  saved model valid, and rebuilding the plugin and loading the saved model
  takes seconds rather than the minutes of checking. A change to the front
  end, including the list of rewrites, makes it stale and it is refused.
- `--graded-progress`: report major front end, snapshot, and translation phases
  to standard error, with elapsed time and allocated OCaml heap words. Report
  individual back end operations taking at least 0.1 seconds,
  including the Sail name for functions and width specialisations.
- `--graded-show NAMES`: print the rewritten Sail of the comma-separated
  functions to standard error, to see what the translation receives.
- `--graded-finite-widths NAMES`: generate one rechecked Sail instance for
  each allowed value of a function's explicitly finite numeric parameter.
  The domain can be supplied by a numeric constraint alias. Functions may
  perform effects or use Sail's explicit recursion measure. The option
  also instantiates the measured helper and preserves its recursion limit.
  Select functions with one finite parameter and at most 32 candidate values.
  Calls with a statically determined value use the corresponding instance.
  Calls can also dispatch on an immutable numeric argument or local
  when Sail proves its values lie in the finite domain. Each branch is
  rechecked at its selected width. Otherwise the call stays generic.
  When the finite index only refines a numeric argument, the original
  nonrecursive entry point can dispatch to the same checked instances
  across the declared Sail domain.
  A slice rooted at a selected function includes all of its instances.
  Set `SAIL_FINITE_WIDTHS` in `survey.sh` or `riscv-survey.sh` to pass this
  option. A specialisation that proves an assertion always fails retains that
  assertion. Its unreachable continuation can use widths such as zero.
- `--graded-experimental-extensions true|false|source`: set the reviewed
  pure RISC-V platform Boolean for experimental extensions. The selected
  value appears in each generated theory. Use `false` to match upstream's
  Lem and Rocq support. The default `source` leaves the external to the
  ordinary translation rules. For `riscv-survey.sh`, set
  `SAIL_EXPERIMENTAL_EXTENSIONS` to select the value.
- `--graded-lem-diagnostics`: explicitly select the sequential Sail Lem
  no-op contract for the checked `print_endline`, `print`, `print_int`,
  `prerr_int`, `putchar` and `prerr_bits` externals. The sequential
  RISC-V Lem bindings also cover `print_string`, `print_bits` and
  `print_log` (bound to `print_dbg`).
  Set `SAIL_LEM_DIAGNOSTICS=true` to select this contract in `riscv-survey.sh`.
  Generated theory notices record this selection. Calls still evaluate their
  arguments; model-defined bodies take precedence, and mismatched signatures,
  bindings or effectful `PRINT_EFFECTS` variants remain unsupported. The
  corresponding Lem OCaml target bindings print; this option does not model
  that host output or claim correspondence to it.
  Use `--graded-no-lem-diagnostics` to disable the diagnostic contract
  for subsequent targets in the same process. A saved AST does not select
  this contract on replay.
- `--graded-external-events NAMES`: report selected comma-separated
  platform externals as machine events. Each must be an impure Sail
  external with a Lem binding, a closed payload type, and a unit result.
  The event carries the arguments as a single value, paired when there are
  several. Numeric refinements can constrain the Sail arguments without
  becoming part of their Graded carrier. The call returns unit. This records
  the request to the environment without prescribing a host implementation.
  In `riscv-survey.sh`, set `SAIL_EXTERNAL_EVENTS=plat_term_write` to
  retain the HTIF terminal's output byte.
- Use `--graded-external-queries NAMES` to ask the platform for the Boolean
  results of selected comma-separated Sail externals with a Lem binding.
  The request carries the arguments in the same closed representation
  as an event. A singleton `Chosen [answer]` supplies the result. A
  call becomes a machine computation even when Sail marks the external
  pure, so callers can express and reason about the platform's state.
  In `riscv-survey.sh`, set `SAIL_EXTERNAL_QUERIES` to select the names.
- `--graded-square-root source|ocaml-rational` selects the square-root
  correspondence. The default `source` requires a translated Sail body.
  `ocaml-rational` uses Sail 0.20.3's rational iteration for the checked
  `sqrt_real` external on non-negative inputs. The Graded function extends the
  operation by returning zero on negative inputs. The generated notice
  records the selection. Set `SAIL_SQRT_PROFILE=ocaml-rational` for `survey.sh`.
- `--graded-integer-slices source|lem-word` selects the semantics of an
  integer slice whose starting position may be negative. With `lem-word`,
  the result is the low `max(0, width + start)` digits of the integer
  when `start < 0`, zero-extended to the result word. This follows Sail's
  Lem machine-word library. The generated notice records the selection.
  The plugin defaults to `source`, which requires Sail to establish a
  non-negative start. The Arm driver defaults to `lem-word` and accepts an
  override through `SAIL_INTEGER_SLICES`.
- `--graded-source-root DIRECTORY` emits verified Sail `__FILE__` values
  beneath the supplied directory as relative paths. The output records
  this choice. Use it for reproducible diagnostics across checkouts.
- `--graded-slice NAMES`: translate only the comma-separated functions and
  the declarations they depend on, with the types of the model's interface
  with its environment. Registers in the generated machine state are inputs.
  A register read does not select its source initialiser, which is still
  recorded in `dependencies.tsv`. Intrinsic calls are classified against the whole
  checked model, so slicing cannot hide a model definition or bypass an
  external binding's validation. Names are trimmed; an empty selection or an unknown
  function name is rejected before output is written.
- Use `--graded-keep-registers` with a slice to preserve every register and
  its type dependencies. Register initialisers stay in the source inventory.
  The Arm driver uses this option to keep the state type independent of the
  selected instruction roots.
- `--graded-register-initializers` selects the explicit initialisers of the
  selected registers and their source dependencies. The generated
  `Initialization` theory exports `initialize_registers`, a computation
  that evaluates and writes each initialiser in Sail's declaration order.
  Supply the values for registers without explicit initialisers in the
  incoming state. The coverage report `initializers.tsv` records the
  result for each initialiser. Use `SAIL_REGISTER_INITIALIZERS=true`
  to select this option with the RISC-V survey driver.
- Use `--graded-implementation-integers NAMES` to identify selected
  implementation choices in the environment. Each name must denote a
  nullary function whose checked body only returns Sail's unspecified
  integer, directly or through a forwarding function. A named request can
  be answered by any integer or by a fixed implementation value. The Arm
  driver defaults to naming the breakpoint, context-aware breakpoint and
  watchpoint counts. Set `SAIL_IMPLEMENTATION_INTEGERS` to override the
  list, or set it to an empty string to name no choices.
- `--graded-enum-dispatch NAMES` splits calls in a recursive group when
  their argument is a known constructor of a selected enum dispatcher.
  Sail rechecks each extracted branch at the declared result type.
  For a dispatcher with a Sail termination measure, specialisation retains
  the limit argument and the failure when that limit has been exhausted.
  The resulting call graph must be acyclic for that dispatcher and its
  extracted branches. The RISC-V driver accepts the same list through
  `SAIL_ENUM_DISPATCH`.
- `--graded-hex-input source|ocaml` defaults to `source`, which leaves the
  runtime parser unspecified. Select `ocaml` to use the OCaml Sail runtime's
  unsigned hexadecimal parser. It accepts a lowercase `0x` prefix, at
  least one digit, either letter case, and values that fit the requested
  width. The RISC-V driver accepts the same setting through `SAIL_HEX_INPUT`.
- `--graded-shards TABLE`: divide the functions and constants into theories
  by subject. Each row contains a theory name, a tab and a Sail function or
  constant name, or a prefix ending in `*`. A function name selects its
  finite-width instances when that specialisation is enabled. A prefix must
  match at least one function in the current slice and selects all matches.
  A dotted theory name such as `Decoding.AArch64.SVE` creates subject
  directories with an umbrella at each level.
  The subjects are taken in the order of their first rows. A
  declaration is placed in the first subject whose roots reach it in Sail's
  call graph, so that a subject depends only on those before it, and in
  `Other` if no subject reaches it. The theories are
  written to the directory `Functions` as `Functions.<Subject>`, each
  importing what its own definitions use and the earlier subjects whose
  declarations they use. The umbrella `Functions.Functions` re-exports them
  alphabetically. An unknown function or constant, a malformed row, or the
  subject `Functions` or `Other` is rejected.
- `--graded-plan FILE`: write the Graded name planned for every type,
  register and term of the whole model, slice or not, as rows of its Sail
  name, its Graded name and its kind (`type`, `register` or `term`). Roots
  and subject tables are written in Sail's names; the plan finds the Sail
  name of a generated declaration.

## Generated theories and reports

The output includes `Types`, `State`, `Functions` and a directory umbrella
named after the final component of the theory prefix. `State` defines
the machine state, the computation type `machine α` and a lens for each
register. Registers may be direct fields or members of grouped records.
The `--graded-register-initializers` option adds `Initialization`.

The prefix cannot have empty components or end in `Types`, `State` or
`Functions`. With register initialisation enabled, `Initialization` is also
reserved. These restrictions prevent the umbrella overwriting a theory.

The translator writes `names.tsv` in sorted order for comparison between
runs. Each emitted source type, register, constant and function has a row
giving its Sail name, primary Graded name and kind. It excludes refused or elided declarations and auxiliary generated
definitions such as bounded-width function instances.

Every run also writes `functions.tsv`, a sorted inventory of function bodies
in the whole rewritten model, including functions outside a requested slice.
Its columns are the Sail name, status and detail. Status is `translated`
(detail gives the Graded name), `specialized` (detail lists every emitted Graded
instance of the finite family), `refused` (detail gives the diagnostic), or
`not_selected` (the body was not attempted). This is a function-body inventory,
not a count of source instructions or proof-checking evidence; external value
specifications and types are not included.

`constants.tsv` uses the same columns for every top-level constant binding,
with statuses `translated`, `refused` and `not_selected`. A refused tuple
binding records every bound name, including names whose references would
otherwise conceal the original refusal. Both inventories are replaced on
each run, including when changing between full and sliced translation.

`types.tsv` inventories named type declarations with those three statuses, plus
`inline` for selected types represented without a separate declaration, such
as numeric abbreviations, transparent word aliases and library-bound types.
A rejected type retains its diagnostic rather than being counted as inline.

`registers.tsv` records every register in the rewritten model, with the same
`translated`, `refused` and `not_selected` statuses. Refusals retain the
original name/type diagnostic, including dependencies on rejected types.

`external_assumptions.tsv` lists the enabled external contracts, including
library correspondences, intrinsic bindings, platform events and queries,
diagnostics and implementation choices. Each row gives the Sail name,
contract kind, back end and symbol checked at admission, checked signature,
and Graded operation or selected value where applicable. The report includes
contracts enabled for the model even when a requested slice does not use them.

`sail_sources.tsv` records the inputs tracked by Sail, including project and
configuration files, includes, and tracked optional files that were absent.
Paths are escaped and are relative to the Sail installation or the selected
model source root when they lie under one of those roots. Other paths are
absolute. The digests are BLAKE2b-256 fingerprints for reproduction; an absent file records `absent`.

`translation_inputs.tsv` records the translator front end fingerprint, BLAKE2b-256
fingerprints of supplied translation tables and the effective generation
options. Tables appear in load order, with the selected subject table last.
Replay and output filenames are omitted so a cold check and a replay using
the same translation inputs can produce the same report.

`dependencies.tsv` records the whole rewritten model's dependency graph,
independently of slice selection. Each sorted row contains the declaration's
kind and Sail name followed by the dependency's kind and Sail name. Edges
point from callers to callees, users to constants and declarations to their
types. Join these identities to the coverage reports to trace a refused
dependency back to an entry point. An edge records a source dependency, not
proof that it caused a refusal: an independently unsupported caller can also
depend on a rejected callee. Constructor, mapping, outcome and measure nodes
are retained rather than silently dropping paths through them.

`python3 bin/sail_to_graded/coverage.py OUT --root ENTRY` summarises these
reports and ranks refused declarations by how many requested entry points
reach them. Repeat `--root` to select several entries; without roots it uses
all attempted functions. Cycles are handled without counting an entry twice.
Reachability identifies candidates for investigation, not causal attribution
of a caller's refusal. Run the report regression with
`python3 bin/sail_to_graded/test/test_coverage.py`.

A sliced run also writes `selection.tsv`, with one sorted row per requested
root. Its status is `translated` for an emitted function, `inline` for a
generated bitfield accessor represented by its translated type, `external`
for an approved external correspondence, or `refused` with a reason. This
reports translation outcomes, not Graded proof checking. A full run removes
a stale `selection.tsv` from the output directory.

The translation represents vectors and words in decreasing Sail order.
Models with increasing default vector order are refused.

Universally quantified type parameters are preserved in unions, records,
aliases and function signatures. Their Graded variables are distinct from
the dimension variables representing word widths. No equality or inhabitant
is assumed for an arbitrary type parameter: generic equality without a
represented equality dictionary is refused. A union can also carry a
word-width index as a dimension parameter, including words within tuple
payloads. The source's numeric constraints still describe the valid
instances. Construction and matching resize between distinct word types
of the same width when a concrete instance needs it. Zero-width and
runtime-bounded indices, dependent nested carriers, existential type
parameters and Boolean parameters on data declarations are still refused.

Before writing output, the translator rejects paths that overlap command-line
arguments, the Sail executable, and source files in the model or a loaded
snapshot. When an output already exists, it also follows syntactic includes,
including directive-only files and inactive branches; those files must be
parseable as for snapshot saving. Symbolic and hard links are considered, and
generated output paths may not overlap each other.

### Environment and memory

The translator reads the concurrency outcomes of the whole model even
when generating a slice. The computation type `machine α` abbreviates
`sail State.state μ ε φ ξ α`. Its parameters describe the following types.

- μ is the memory request from `Language.Sail.Memory`.
- ε is the generated `Types.event` datatype. Its constructors represent
  unit-valued outcomes such as barriers, cache operations, TLB invalidations,
  translation boundaries and exception entry and return. Calls use `signal`.
- φ is the fault that aborts a memory access.
- ξ is the model’s `exception` union.

Missing components use `unit`. Models without registers also use `unit` for
the state, since a structure must have at least one field.

Selected Boolean platform externals use `query_boolean`, which sends
their arguments to the environment and returns its answer. Other
non-unit concurrency outcomes are refused along with their callers.

Recognised version 1 memory outcomes call the library's
`read_memory` and `write_memory`. Model-declared outcomes using those names,
model-declared request types, and unexpected memory outcome signatures are
refused instead of acquiring memory semantics by name. A read request, a record of Sail's `Mem_read_request`,
is built as a `memory_access`; a write request, of `Mem_write_request`, is
the pair of its access and the `maybe` word it writes. Sail's `result`, the
type of the outcomes' answers, is the library's sum, with `Ok` and `Err`
its injections `Inl` and `Inr`, and Sail's access kinds are the library's
own types of `Language.Sail.Memory`.

The represented write request does not retain an allocation tag's value, so
constructing a write request whose tag may be present is refused. Direct field
reads and updates of either Sail request type are also refused: the translated
representations are not the original Sail record types.

Version 2 requests use `memory_request_v2`, which carries the address,
address space, access kind, and byte and tag counts. With decreasing-index
vectors, a checked outcome signature that requires zero capability tags
uses `read_memory_v2` or `write_memory_v2`. These operations exchange bytes
in address order with the environment and use decreasing-index order for
Sail vectors. An address announcement carries the same request as an event.

## Surveying the Arm model

The pinned model is the `arm-v9.4-a` directory of a sail-arm checkout at
commit `7d058164`, which `make sail-arm-sources` clones into
`_build/sail-arm/sail-arm` (`SAIL_ARM` names another checkout). Its
files, in the order Sail checks them, are:

```
src/prelude.sail src/decode_start.sail src/builtins.sail src/v8_base.sail
src/stubs.sail src/interrupts.sail src/interface.sail src/devices.sail
src/impdefs.sail src/mem.sail src/sysregs_autogen.sail src/sysregs.sail
src/reset.sail src/instrs32.sail src/instrs64.sail src/instrs64_sve.sail
src/instrs64_sme.sail src/decode_end.sail src/fetch.sail
src/map_clauses.sail src/event_clauses.sail
```

The driver appends `arm/termination_measures_repaired.sail` in place of
the model’s `src/termination_measures.sail`. Two local versions are available.
The first, `arm/termination_measures.sail`, adds the Graded target to
`$iftarget coq` so Sail reads the termination measures for `while` and
`until` loops. `test/measures_test` checks it against the pinned digest.

The second, `arm/termination_measures_repaired.sail`, also corrects the
measure of `FloorPow2`. The pinned `x - pow2(n)` is negative at `x = 1`
and allows no iterations at `x = 2`. The generated finite-fuel
loop therefore faults in both cases, although the source loop returns 1 and 2.
The repaired measure is zero when the loop condition is false and otherwise
`x - pow2(n) + 1`; it is positive while an iteration runs and decreases as
`n` increases. The repaired profile changes the behaviour of the upstream Coq
measure and must be identified as such in generated-model provenance; it is
not the pinned profile. `test/corrected_measures_test` checks that this is the
only profile difference and exercises the finite-fuel boundary and descent on
bounded inputs. Supply only one of the two files in a run.

Generated theories note when a tracked source has the same MD5 digest as the
pinned or repaired measure file, which the profile `arm/profile.tsv` records,
and write the same notice to
`measure_provenance.txt`. The `--graded-measure-source FILE` option also
records the digest of a declared measure input; the file must be a tracked
source of the checked model or saved snapshot. These digests are fingerprints,
not collision-resistant attestations. This records input
provenance, not proof that its declarations were active or unique: the
inventory deliberately includes inactive `$include` files. An output without
a notice has unverified measure provenance. In particular, supplying the
repaired profile is an explicit choice and does not establish equivalence to
the pinned measure or to every execution of the original model.

The published Arm profile translates the whole pinned Armv9.4-A model with
register initialisation and the `ocaml-rational` square-root profile. The
driver divides its functions into theories using `arm/shards.tsv`,
`arm/whole-shards.tsv` and `arm/initialization-shards.tsv`. It keeps the
complete register file in direct fields and subsystem records. The layout
combines `arm/register_groups.tsv` with the subgroup overlay in
`arm/state-register-groups.tsv`. The driver translates the pinned
debug functions into named environment choices. The register theory retains
the source definitions for `ignore_data_dependency` and
`ignore_dependency_edge` in the sequential execution profile. The load and
store theory includes the 40 memory copy and set (MOPS) decoder entries and the execution
bodies they call, including the tagged set forms. The Advanced SIMD theory
includes the eleven scalar shift decoder entries and their four execution
bodies. The SVE theory includes the five quadword and five predicated scalar
reduction decoders and their measured reduction. The AArch32 theory includes
both `VMOVL` decoders and the execution functions specialised at the widths in Sail.
The commands below
regenerate `Language.AArch64.Specification` and compare it with the
committed theories beneath `AARCH64_LIBRARY`, the root of the `aarch64`
[library](../../docs/libraries.md) that holds them, by default
`src/libraries/aarch64`.

```
make sail-arm-sources   # clone sail-arm at the pinned commit into SAIL_ARM
make sail-arm-model     # translate it into _build/sail-arm/out
make sail-arm-check     # diff that against the committed specification in AARCH64_LIBRARY
make sail-arm-record    # after the check, record the translator and theories it agreed on
make sail-arm-bench     # time and peak memory of the roots and the strict initialised model
```

To change the specification, update the translator or its inputs and
regenerate the theories. After `sail-arm-check` confirms that the translation
matches the library, `make sail-arm-record` writes
`bin/sail_to_graded/arm/specification.tsv`. It records MD5 digests of the
translator sources, build files, tables, drivers and generated theories.

The optional check `opam exec -- dune build @tests/sail-specification`
compares the current files with that record. It runs separately from
`dune test` and fails if the record is absent. A fresh checkout does not
include the record. Use `make sail-arm-check` to compare the translation
directly with the library.

`sail-arm-model` runs `survey.sh` with the published profile and enables
the Arm State shards. This selects the subgroup overlay for timers and
interrupt-interface registers. In the default complete-model function
layout, it also places the two MPAM initialisation constants in
`Functions.System.Partitioning`. Set `SAIL_STATE_SHARDS=true` when
invoking `survey.sh` directly to enable the same State layout. The driver
uses an explicit `SAIL_SHARDS` table as supplied.

For a focused survey, invoke `survey.sh` directly through the toolchain. Its default roots
are in `arm/roots.tsv`, and its options also select alternate roots, alternate
subject tables, a name plan, or rewritten Sail for chosen functions. The run
saves the checked and rewritten model as `_build/sail-arm/model-COMMIT-DIGEST.saved`, keyed by the
sail-arm commit and the digest of the plugin's front end (see
`--graded-save-ast`), and a later run with the same key translates the saved model
instead. To limit peak memory, one process checks and saves the model,
then a second process loads and translates it. Sail otherwise retains the
checked model while rewriting a copy. The first process logs diagnostics
to `_build/sail-arm/check.err`. The second writes `translate.err` in the
same directory, listing omitted declarations and the numbers of translated
types, registers, constants and functions. To group omissions by reason, run

```
grep "left out:" _build/sail-arm/translate.err | sed 's/^[^:]*: [^ ]* left out: //' |
  sort | uniq -c | sort -rn
```

For a direct `survey.sh` run using the published profile, set `SAIL_ROOTS=all`,
`SAIL_REGISTER_INITIALIZERS=true`,
`SAIL_STATE_SHARDS=true`, `SAIL_SQRT_PROFILE=ocaml-rational` and
`SAIL_INTEGER_SLICES=lem-word`. Leave `SAIL_SHARDS` unset to use the
published routing tables.
When using the default output directory, the driver stages the new output
until generation succeeds. A failed run preserves the previous output and
prints the location of any coverage reports it produced.
On supported filesystems the helper built by `make sail-to-graded` exchanges
the two directory names atomically. The driver can also replace the tree
using a recoverable rename sequence.
Set `SAIL_COLD=1 SAIL_SAVE_SNAPSHOT=false` to translate directly from the
source without serialising the rewritten model, in one process holding both
models. This retains any existing snapshot for a separate replay.

The target for the translation phase of a complete run is under four
minutes. Report Sail's checking and rewrites separately. Translation timing
includes model loading, analysis, name planning, generation, output and any
further SMT queries requested by the translator. A saved-model replay measures this
work without repeating Sail's front end; it must not reuse generated output.
The Arm benchmark reports the front end and back end times separately. Its whole
model run requires every declaration and register initialiser to translate,
using the OCaml rational square-root profile by default. Set `SAIL_COLD=1` to
also measure that complete model directly from Sail source with snapshot
serialisation disabled. The benchmark reports serialisation when a run saves
a snapshot and peak resident memory when the host exposes it.
Report coverage alongside timings: a fast run that refuses declarations does
not establish that the complete model meets the target.

## RISC-V integration

The initial RISC-V integration target is `riscv/sail-riscv` revision
`76f1ce3c184797178864b9869963e8b44465889e`. Its
`cmake/sail_required_version.txt` requires Sail 0.20.3, matching this plugin.
The input is `model/riscv.sail_project` with `--all-modules`,
`--strict-var`, `--strict-bitvector` and `--strict-exponentials`.
Do not substitute a reduced instruction list for this project when measuring
whole-model coverage.

The upstream `config/CMakeLists.txt` defines a 16-member configuration matrix:
XLEN in {32, 64}, ELEN in {32, 64}, and VLEN in {64, 128, 256, 512}.
Its generated names are `rv{XLEN}d_v{VLEN}_e{ELEN}.json`. Generate those
configurations from upstream's template and rules; do not maintain hand-edited
copies or assume that a successful RV64 scalar translation covers RV32 or
vectors. Each concrete configuration is a separate coverage target over the
complete project. An unrestricted run is currently rejected by Sail because
abstract widths such as `xlen` require compile-time instantiation for this
target, as they do for upstream's theorem-prover builds. Additional configurations remain possible;
this matrix is the pinned upstream test matrix, not a restriction on the
translator's input language.

The checked slices cover physical memory protection and attributes,
extension availability, reads and writes to control and status registers,
physical memory reads and writes including misaligned and memory-mapped
device accesses, extraction of physical page numbers from both page-table
entry formats, and the scalar AES instruction bodies for each register width.
Both slices include instruction fetch and supervisor and two-stage address
translation, with bare-mode paths, TLB hits and misses, and page walks
specialised to the numeric address-width domain of Sail's walk. Both slices
include encoding and decoding of 16-bit compressed and 32-bit instructions,
the decoder entry points used by the hart, and the exception-context
transformation. The virtual memory path includes integer and floating-point
loads and stores, load-reserved and store-conditional instructions,
cache-block zeroing, page-boundary splitting, and memory triggers. The
platform receives reservation events and answers reservation queries for
store-conditional and waiting harts. The waiting-hart transition handles
interrupt wakeups, invalid reservations and exits requested by the caller.
Both profiles generate the canonical ISA string and the platform device tree.
The slices also include scalar floating-point comparisons and classification
for binary16, binary32 and binary64, reciprocal and reciprocal square root
estimate helpers for those formats, vector mask logic, mask and per-element
population counts, first-set-bit search, and selected integer vector
instructions for arithmetic,
comparison, reduction, bit reversal, masked merge, narrowing, rotations,
widening shifts and carry-less multiplication. Segmented vector loads and
stores include unit-stride, strided and indexed forms, and fault-only-first
loads. The RV64 slice also includes
`FMV.D.X`, the full-width transfer from an integer register to a floating-point
register.
The execution dispatcher, single-step driver and stand-alone emulator for
both profiles are generated from Sail. The emulator's `main` in
`Functions.Emulator` calls Sail's `init_model` and runs the
unbounded `loop`, with the end of each cycle reported as a platform event.

The comparison instructions call checked definitions in
`Language.RISCV.FloatingPoint` for their SoftFloat externals. They return
false for unordered inputs and distinguish the invalid-operation flag for
quiet and signalling comparisons. The library table gives each
correspondence as a Sail name, Lem symbol, expanded monomorphic signature
and Graded function. The translator checks all three Sail properties and
requires a pure external declaration. An index from Sail's singleton Boolean
type can be erased when it affects only Boolean types. The correspondence to
the external implementation remains a translation assumption.
[Berkeley SoftFloat library interface](https://www.jhauser.us/arithmetic/SoftFloat-3/doc/SoftFloat.html)

Classification and the estimate helpers retain the checked definitions they
call from Sail's floating-point library. The finite-width profile specialises
classification, decomposition and widening at the widths declared in Sail.
The two generated `fp_widen` instances produce binary32 from binary16 or
binary64 from binary32 and accrue the exception flags from the shared
`Language.RISCV.FloatingPoint` definitions.
Both profiles also generate the scalar conversions from binary16, binary32
and binary64 to signed and unsigned integers. The shared conversion rounds
the exact operand value before checking the integer range and returns the
saturated result and invalid flag for out-of-range inputs.
The reverse conversions use the shared `Data.Float.Quantisation` definitions
to turn signed and unsigned integer values into rounded floating-point
encodings and RISC-V exception flags.
The scalar square-root and format-conversion instructions use exact rational
comparisons to round results in binary16, binary32 and binary64.
Both profiles generate `FROUND` and `FROUNDNX` for those formats. The two
instructions differ in whether rounding a fractional operand sets inexact.
Vector narrowing includes the round-to-odd instruction and the integer
conversion variants.
The scalar and vector bfloat16 conversions cover widening to binary32 and
narrowing back. Narrowing uses `Data.BFloat.Narrowing` with the RISC-V
canonical NaN and exception flags.
Scalar addition, subtraction, multiplication, division and fused multiply-add
use the shared Graded rounding routine in all three IEEE formats. Fused
multiply-add forms the exact product and sum before rounding once.
Vector unary floating-point instructions cover square root, reciprocal
estimates, reciprocal-square-root estimates and classification. The
vector arithmetic instructions also cover comparisons, reductions,
widening operations and bfloat16 widening multiply-accumulate. The
profile specialises their scalar extraction and arithmetic helpers at the
finite element widths declared in Sail.

The generated assembly formatter retains Sail's instruction mapping and its
register names, whitespace, and immediate-formatting helpers. The entry
point is `instruction_to_str` in each profile's `Functions.Assembly` theory.
The `Functions.Stepping` theory exposes the instruction dispatcher
`execute`, the active-hart step `run_hart_active`, and the driver `try_step`
that handles both active and waiting harts.

| Configuration | Generated theory prefix |
| --- | --- |
| `rv32d_v128_e32` | `Language.RISCV.Configurations.RV32D128E32` |
| `rv64d_v256_e64` | `Language.RISCV.Specification` |

Generate all 16 configurations directly from the pinned upstream rules, using
CMake 3.20 or later, without building its emulators:

```
cmake -S bin/sail_to_graded/riscv -B _build/sail-riscv/config-build \
  -DSAIL_RISCV_SOURCE=/path/to/sail-riscv
```

The source checkout must be clean and at the pinned revision. The JSON files
are written under `_build/sail-riscv/config-build/config/`. Reconfigure after
changing the source checkout; do not edit the generated configurations.

Generate all 16 complete models with register initialisation by running
`bin/sail_to_graded/toolchain.sh exec bash bin/sail_to_graded/riscv-matrix.sh`.
Pass configuration names such as `rv32d_v64_e64` to run a subset. Each
configuration has its own output, snapshot and coverage reports under
`_build/sail-riscv/matrix/`. Each run stages the theories and replaces its
previous output only after generation succeeds. The driver reports time from
Sail's completed rewrites through the back end's output.

The default shard table gives each page-walk width its own theories and
places shared translation helpers before the width-specific code. The two
reverse instruction decoders check independent groups of alternatives. Their
dispatchers try the groups in Sail order and stop at the first success.
Register initialisation imports its reset helpers directly.

The library publishes both reference specifications in full. Regenerate
them with `rv32d_v128_e32` and `rv64d_v256_e64` as the matrix arguments.
Each configuration's theory files appear under its `out` directory in
`_build/sail-riscv/matrix/`. The following command compares both with the
library byte for byte.

```
bin/sail_to_graded/toolchain.sh exec bash bin/sail_to_graded/riscv-matrix.sh --check rv32d_v128_e32 rv64d_v256_e64
```

The check generates into a fresh directory and returns a nonzero status if
the theory trees differ. It compares them with the theories beneath
`RISCV_LIBRARY`, the root of the `riscv` library that holds
`Language/RISCV`, by default `src/libraries/riscv`. `make sail-riscv-sources` clones the pinned checkout,
`make sail-riscv-configurations` runs the CMake step above, and
`make sail-riscv-model` and `make sail-riscv-check` run the matrix for the
two published configurations, generating or checking them.

With a shard table, the optional `SAIL_DECODER_PARTS` list selects exact
rewritten Sail function names for independent first-success pieces. Each
selected decoder must own a distinct subject in the table. That subject
becomes a directory with its helpers in `Basic`, independent siblings under
`Parts`, and the original entry point in `Dispatch`. A piece returns an
optional result. The dispatcher tries the next piece only on a normal miss,
using the state after that miss. An error or transfer does not try another
piece. `SAIL_DECODER_PART_SIZE` sets the minimum alternatives per piece
(16 by default). A later cut may be needed if a subsequent alternative still
uses a local binder. The translator refuses an explicitly selected decoder
whose optional chain cannot be separated into independent pieces. Without
this selection the existing generated output is unchanged.

Run the pinned project survey with:

```
SAIL_CONFIG=_build/sail-riscv/config-build/config/rv64d_v256_e64.json \
  bin/sail_to_graded/toolchain.sh exec bash bin/sail_to_graded/riscv-survey.sh
```

To generate a slice of either reference configuration, use the corresponding
configuration and theory prefix from the table. Select the guest-stage functions that Sail
produces when it breaks the mutual recursion in address translation. Both
profiles also expose the two page-walk entry points, one that starts with
the global bit clear and one that takes the accumulated bit as an argument.

```
. bin/sail_to_graded/riscv/profile.sh
common_roots="write_CSR,phys_access_check,currentlyEnabled,read_CSR,mmio_read,checked_mem_read,checked_mem_write,PPN_of_PTE,${guest_walk},translate_g_stage,fetch,translateAddr,execute_LOAD,execute_LOADRES,execute_STORE,execute_STORECON,execute_LOAD_FP,execute_STORE_FP,run_hart_waiting,generate_canonical_isa_string,generate_dts,execute_ZICBOZ"
encoding_roots="encdec_forwards,encdec_backwards,transform_exception_context,encdec_compressed_forwards,ext_decode,ext_decode_compressed"
shards=bin/sail_to_graded/riscv/shards.tsv
vector_roots=$(awk -F '\t' '$1 == "Vector" { print $2 }' "$shards" | paste -sd , -)
floating_roots=$(awk -F '\t' '$1 == "FloatingPoint" && $2 !~ /[*]$/ { print $2 }' "$shards" | paste -sd , -)
```

Use those settings with the RV32 configuration, including the instruction
mapping in both directions, the exception-context transformation and the
emulator.

```
aes_roots=execute_AES32ESI,execute_AES32ESMI,execute_AES32DSI,execute_AES32DSMI
SAIL_CONFIG=_build/sail-riscv/config-build/config/rv32d_v128_e32.json \
SAIL_THEORY_PREFIX=Language.RISCV.Configurations.RV32D128E32 \
SAIL_OUT=_build/sail-riscv/rv32d-v128-e32/out \
SAIL_ROOTS="${common_roots},${aes_roots},${encoding_roots},${vector_roots},${floating_roots},instruction_to_str,execute,run_hart_active,try_step,main" \
SAIL_HEX_INPUT=ocaml \
SAIL_ENUM_DISPATCH=currentlyEnabled,hartSupports \
SAIL_FINITE_WIDTHS="${memory_widths},${float_widths}" \
SAIL_LEM_DIAGNOSTICS=true SAIL_EXPERIMENTAL_EXTENSIONS=false \
SAIL_EXTERNAL_EVENTS=plat_term_write,load_reservation,cancel_reservation,sail_end_cycle \
SAIL_EXTERNAL_QUERIES=match_reservation,valid_reservation \
SAIL_SHARDS="$shards" \
  bin/sail_to_graded/toolchain.sh exec bash bin/sail_to_graded/riscv-survey.sh
```

For RV64 the driver uses the default `Language.RISCV.Specification` prefix.

```
aes_roots=execute_AES64KS1I,execute_AES64KS2,execute_AES64IM,execute_AES64ESM,execute_AES64ES,execute_AES64DSM,execute_AES64DS
SAIL_CONFIG=_build/sail-riscv/config-build/config/rv64d_v256_e64.json \
SAIL_OUT=_build/sail-riscv/rv64d-v256-e64/out \
SAIL_ROOTS="${common_roots},${aes_roots},${encoding_roots},${vector_roots},${floating_roots},execute_F_UN_F_TYPE_D,instruction_to_str,execute,run_hart_active,try_step,main" \
SAIL_HEX_INPUT=ocaml \
SAIL_ENUM_DISPATCH=currentlyEnabled,hartSupports \
SAIL_FINITE_WIDTHS="${memory_widths},${float_widths}" \
SAIL_LEM_DIAGNOSTICS=true SAIL_EXPERIMENTAL_EXTENSIONS=false \
SAIL_EXTERNAL_EVENTS=plat_term_write,load_reservation,cancel_reservation,sail_end_cycle \
SAIL_EXTERNAL_QUERIES=match_reservation,valid_reservation \
SAIL_SHARDS="$shards" \
  bin/sail_to_graded/toolchain.sh exec bash bin/sail_to_graded/riscv-survey.sh
```

Both slices select the OCaml runtime parser for the register-name mapping.

`SAIL_RISCV` selects the clean pinned checkout (default
`_build/sail-riscv/source`); `SAIL_SCRATCH` selects the logs and snapshots;
`SAIL_OUT` selects generated output. `SAIL_CONFIG` supplies an upstream JSON
configuration and is required. `SAIL_THEORY_PREFIX` defaults to
`Language.RISCV.Specification`. Snapshots are separated
by model revision, front end implementation and configuration content, and
checked by the compiler's source manifest on
reload. `SAIL_COLD=1` forces a fresh front end run. Concurrent surveys must use
distinct scratch and output directories. This driver is a survey, not a
publication or checking command. The driver uses the pinned checkout as
the root for relative `__FILE__` values. `SAIL_ROOTS` optionally selects a
comma-separated slice, and `SAIL_ALLOW_PARTIAL=true` writes theories for an
incomplete selection, which is otherwise rejected before any is written.

The driver passes `riscv/names.tsv` through `--graded-names`. This input
distinguishes semantic enumerations from their bit encodings, configuration
policies from register-field accessors, and signed from unsigned comparison
operators. Changes to naming regenerate the theories without editing them.

## Naming

`Naming` converts definitions, types and variables to lower snake case.
For example, `AddWithCarry` becomes `add_with_carry` and `EL2Enabled` becomes
`el2_enabled`. It usually drops an initial `AArch64_` and keeps single-letter
operands. It treats `AArch64`, `AArch32` and `SError` as single words.
Version numbers start new words in `GICv3` and `Debugv8p9` (`gic_v3` and
`debug_v8p9`). Ordinary words such as `rev16` and `prev2` stay whole.

Enumeration and union constructors use upper camel case. The stem is the
Graded type name without a final `type` or `op`. The suffix is the curated
constructor name or the words left after removing the shared prefix.
The translator avoids repeating the stem. For example, `MoveWideOp_N`
becomes `MoveWideN`, `ExtendType_SXTB` becomes `ExtendSxtb` and
`BranchType_RET`, curated as `Return`, becomes `BranchReturn`.
Generated event constructors lose only their common prefix.

For overloaded functions, the translator keeps the base name and replaces
Sail’s numerical suffixes with descriptive names.

- A curated name takes precedence. For example, `SCTLR_read__1` becomes
  `read_current_sctlr`.
- Added or removed parameters supply a suffix such as `_with_fpexc` in
  `fp_add_with_fpexc` or `_without_el` in `elr_read_without_el`. The
  translator ignores an `_in` suffix on a parameter.
- Other variants use parameter types without a final `_type`, as in
  `is_async_abort_fault_record`. A different result type can resolve a
  remaining ambiguity.
- If the base function is absent and only one variant exists, it takes
  the base name. For example, `FPDot__1` becomes `fp_dot`.

The translator rejects unresolved collisions.

The decoders and executions of AArch64 instructions,
`decode_ENC_aarch64_instrs_CLASS` for the encoding `ENC` of the
instruction class `CLASS` and `execute_aarch64_instrs_CLASS`, are named by
one rule from the encoding and class names and the abbreviation table
`arm/words.tsv` (`--graded-words`), which expands abbreviations such as
`imm`, `shiftedreg` and `add_sub` and drops the class words, such as
`addsub` and `gen`, that an encoding's name repeats. An execution is named
after the shortest end of its class's name that no other class's name
ends with (`execute_move_wide`, `execute_add_subtract_immediate`,
`execute_conditional_select`). A decoder is named after its encoding's
mnemonic and the expansions of the encoding's other words
(`decode_movk`, `decode_add_immediate`, `decode_add_shifted_register`);
decoders that this names alike are told apart by the shortest ends of
their classes' names that differ (`decode_ldr_immediate_post_index` beside
`decode_ldr_immediate_unsigned`). A function the rule cannot name apart
from another, and two constructors with stems that would share a name,
are refused, never numbered.

Top-level names are planned over the whole model before it is sliced, so
that a slice is named exactly as the whole model is. A function whose name
only its `AArch64_` prefix tells apart from another's keeps the prefix
(`aarch64_addr_top` beside `addr_top`); two types or two terms that would
still share a name are refused until one has a curated entry. When a
constructor of `event` would have the name
of another type's constructor or of a library constructor (`True`,
`Zero`, `Just`, the requests of `Language.Sail.Basic` and the others the
binding table lists), or would begin with a digit, every constructor of
its type is preceded by the words of the type's Graded name. A
record's fields and their `with_` updaters are functions of the whole
theory, so a field whose name another record's field, a definition, a type
or one of the library names the table lists has, or that is a keyword,
is preceded by its record's name (`fault_record_write` beside
`access_descriptor_write`, `tlb_record_context`).
Sail's `option` is the library's `maybe`, with `Just` and `Nothing`, and
its `string` is the library's `string` when the binding table has a
`string` row: a literal is written in double quotes with `\"`, `\\`, `\n`
and `\t` escapes, and one with any other control character is refused.
Two strings are compared by the library's decidable equality of strings.

Generated definitions, accessors and lenses are recorded. A parameter,
variable or unnamed result keeps its own name unless a use of a definition
or library declaration of that name lies in its scope, which the local
would hide; it is then that name followed by `_value`, as `level_value`
beside a use of the constant `level`, or `edscr_value` for the value of
`EDSCR` read before a write through the lens `edscr`. The result of a
register accessor is named after the register (`EDSCR_read()` gives
`edscr`). A local variable that would be a Graded keyword, or one of the
library's lower-case names that a pattern reads as a constructor (the
`reserved locals` of the binding table: the prelude's pairing `pair`), is
followed by `_value` too (`data_value`, `pair_value`); a local whose two names are both used in its
scope is refused, never numbered. Any other name that would be a keyword
needs a curated entry; the keyword list in `naming.ml` is copied from
`src/language/keywords.ml` and must be kept in step with it.

## Translation

For a record indexed by numeric Sail parameters, each distinct dependent
word width becomes a dimension parameter of the Graded structure. A
concrete record type supplies the field widths computed from its Sail
indices. For example, a paging mode can select a 32-bit entry and a
22-bit page number together. Numeric field refinements use the same
integer carriers as other record fields.

Function bodies are translated after the rewrites of the Lem back end,
without its monomorphisation and register-state rewrites. A function that
Sail's effect inference finds pure becomes a pure definition; any other
becomes a computation of `machine`, written with `let x ← m in`, `≫`,
`when` and `pure`, with registers read and written through their lenses.
A Sail register reference in a function is the lens into the generated
state, including the enclosing lens for a grouped register.
A pure function whose body returns early, as `HighestSetBit` does from
its loop, stays pure: its body is a value of a sum, `Inl x` once it has
returned `x` and `Inr y` when it goes on with `y`, sequenced with
`let y ← s in t` under `context includes Data.Sum.Basic.SequencingNotation`. A loop
whose steps may return is a `fold_early`, which ends at the first return,
and `pure_body` gives the function's result.
A computation that returns early, as `SecurityStateAtEL` does, is a
`function_body` of `Language.Sail.Return`, whose abrupt endings are
returns and exceptions: each return is `return_early x`, and each largest
part that does not return keeps the function's exceptions and is lifted
into the body by `lift_exceptions`. The boundary gives the value returned
and throws the exceptions on, so a caller calls the function as any
other computation. A return within an argument is refused. Loop behaviour is described below.
A one-digit field of a record or a bitfield is a `bool`, and Sail's
comparisons of such digits with literals become Boolean tests. A word
literal is written as Sail writes it (`0b00`, `0x0`), so that the literals
compared with one word have one form, except that a one-digit word is
the word ring's `0` or `1`. Each enumeration, union and record ends with
`deriving eq` when every type it holds has an equality: a library type
whose binding table row `T equal` (or `sail type NAME equal`) names the
theory of its instance, which the output imports, or a type of the model
whose equality is derived in turn. For enumerations and unions
without payloads, equality compares constructor indices using the
`enumeration equal` entry. A type containing a field without equality,
such as a memory request, cannot derive it.

Each enumeration implements `unspecified`. For an UNKNOWN value,
`choice digits = choose_from C₀ [C₀; …; Cₙ] digits` selects a constructor
by index. For each constructor, the proof computes its position with
`T.index` and applies `nth_member_bound`, then uses `choose_from_listed`.
This avoids a separate search through the list for each constructor.

For a record `R`, Sail’s type checker generates `undefined_R`, which
constructs the record from an UNKNOWN value for each field. The translator
processes that function with the rest of the model.
For an UNKNOWN string, the environment supplies Boolean digits encoding
21-bit Unicode code points. Any string can be selected by this encoding.
Integers are naturals where Sail's constraints prove them non-negative,
and a function's integer result is made an integer where it returns a
natural. A shift of an integer by a natural amount is a product or a
floored quotient by a power of two (`8 << n` is `8 ⋅ 2 ^ n`), and one by
an amount that may be negative tests its sign to choose between them. A
shift of a word by an amount that may be negative shifts by its
`natural_part`, and so by nothing when it is negative. This follows Sail's
Lem machine-word back end, which converts the amount with `nat_of_int`. Its
Lem bit-list back end instead reverses the shift direction for a negative
amount. For example, an eight-bit left shift of 2 by -1 gives 2 with the
machine-word interpretation and 1 with the bit-list interpretation. The Arm
shifted-register ADD/SUB and logical decoders obtain their shift amounts from
unsigned instruction fields, so those paths do not encounter this back end
difference. This translation does not claim bit-list correspondence for
negative word shifts. Sail's floored division is `div` and `mod` of naturals
and `floored_quotient` and `floored_remainder` of integers. Its Euclidean
division, `ediv_int` and `emod_int`, is `div` and `mod` of naturals, and of
an integer by a divisor that Sail proves positive the floored quotient and
the floored remainder, which then agree with it; by any other divisor the
function is left out. The translator maps `slice`, `replicate_bits` and
`get_slice_int` to the library's `slice`, `repeat_digits` and `of_int`,
respectively.
A `slice` from a position that Sail does not show non-negative, such as
`Slice(entry, index * 4, 4)` in DecodeGPTGranules, starts at the
`natural_part` of the position, zero when it is negative, as Sail's Lem
library reads it: `slice v lo len` is `subrange_vec_dec v (lo + len - 1)
lo`, Lem's `word_extract (nat_of_int lo) (nat_of_int (lo + len - 1)) v`,
which its Isabelle library makes `Word.slice (nat_of_int lo) v`, the
digits of `v` from that position up. Sail's Coq library differs at a
negative position: its `slice` for the Arm model is then zero. The
translation follows Lem, the library of Sail's Isabelle back end.
A referenced Sail-library function with a checked literal-unit body is also
retained as its actual function, with its full source parameter pattern and
normal argument evaluation. A library declaration with no definition is not
retained by this rule; for example, symbolic external branch announcements
remain unsupported. Snapshot inputs include the original library source.
Some Sail library functions that the model calls are written at each
call as Lem defines them: `reverse_endianness` is `reverse_bytes`,
`is_some` a case on the option, `set_slice_bits(n, m, out, start, v)`
the update `out[start + m - 1 : start := v]` at a natural `start`, and
the mono-rewrites' `is_zero_subrange(x, hi, lo)` and
`is_ones_subrange(x, hi, lo)` the tests `x AND m == 0` and `NOT x AND m
== 0` of the mask `m = mask (hi + 1 - lo) << lo` that `slice_mask(lo, hi
- lo + 1)` gives, with the natural parts of the length and position
where they are not known to be natural. Model-defined functions are translated
from their own bodies, even when their names match an intrinsic. Under `--graded-integer-slices source`, integer slicing requires a provably
non-negative starting position. The `lem-word` option handles negative starts. When a
pure, nonrecursive model-defined function cannot be translated as a whole,
a call may instead use its own body with that call's arguments substituted
and rechecked by Sail in the caller's environment. This fallback accepts only
binder-free bodies with explicit type variables instantiated numerically
and no free source variables. Other type instantiations are rechecked from
the substituted arguments, and cannot occur in explicit type syntax. It refuses
effectful arguments and duplication of a computed argument. A checked,
model-unshadowed unsigned word conversion of an already evaluated value is
total and can be duplicated. Nested model calls retain the normal
source and external checks, and an active inlining cannot recur. It never
replaces a model-defined body with an intrinsic selected by its name.
Sail's runtime reals are the rationals `ℚ`. The translator maps `to_real`,
`floor` and `ceil` to `of_int`, `floor` and `ceiling`. A real literal is a
numeral or a fraction in lowest terms, such as `1 / 2` for `0.5`.
The optional OCaml square-root correspondence implements the back end's
rational approximation with a checked termination measure.
Width variables become type variables of the dimension class, and an
integer parameter that only gives a width is dropped: its value is
`width w` for a word parameter or, once one is bound, a word variable `w`
of that width, and otherwise `dimension_of (univ : set α)`. A width that is a
sum or product of widths is the sum or product of their types, whose
instances of the dimension class have that size: `bits(2 * 'esize)` is
`word (2 × α)` and `bits('m + 'n)` is `word (α + β)`. Since `word 16` and
`word (2 × 8)` are different types of the same size, a word is resized,
which changes no digit, wherever Sail's checker equates two widths that
are written otherwise: at a call, an argument or result whose width in
the callee's signature is such a sum or product (`low (resize h : word (2
× 8))`, `resize (double b)`), a concatenation whose parts' widths do not
add up to its width as written (`resize (x ∥ x)` at `2 * 'n`), and the
body of a pure function. A call whose effectful result would need the
resize is refused. A signature whose widths are differences or quotients
gets a change of variables, which solves each such width for one of its
variables and writes every width in a new variable that stands for it,
but only where Sail's constraints on the signature show it sound: a
width with a variable of coefficient 1 or -1 that they show is not
negative, and `div('N, k)` where they show that `k` divides `'N`.
`bits('N)` with `bits('N - 1)` is then `word (α + 1)` with `word α`,
`bits(div('N, 2))` with `bits('N)` is `word α` with `word (2 × α)`, and
`bits('msb - 'lsb + 1)` is `word α`, with `msb` computed from the width
and `lsb`. The widths of a body over the signature's variables take part
in its change of variables too: CountLeadingSignBits, whose signature
writes only `bits('N)`, takes a `word (α + 1)`, and the words of its body
at `'N - 1` are words `α`. A word of a body whose width cannot be written
is refused, never left to Graded's inference nor resized to another
width. A variable solved for is not a parameter. As every width, the
new variable stands for a positive size. If a call instantiates a
dimension at zero, the translator tries rechecking a small pure body at
the call site. This can erase a checked empty operand of concatenation,
as in full-width floating-point NaN boxing. A zero width that survives
translation is refused. For other differences and quotients the translator
can substitute a width from the signature if Sail proves equality at each
use. For example, `DecodeBitMasks` repeats a pattern of width `'esize`
exactly `div('M, 'esize)` times. The assertion that the product is `'M`
lets the translator represent the result as a word of width `'M`.

Some local widths are known only at run time. For example, `ExtendReg`
uses `bits('len)` where `let 'len = Min(len, N - shift)`. If direct
translation fails, the translator looks for a width that Sail can prove
large enough at every use. It tries signature widths, fixed register widths,
then fixed word widths in the checked body. Within the last two groups it
tries the narrowest first. As a fallback it estimates a capacity from
numeric constraints, including expressions such as `8 * 2 ^ 'exponent`
with a bounded natural exponent. Sail checks the estimate at every use.

For example, `is_VL` bounds the SVE vector length `'VL` by 2048. The
translator uses the width `MAX_VL` of the vector registers `_Z` and
`MAX_PL` of `_P` for predicates. In `DecodeBitMasks` the bounds are 6
for `'len` and 64 for `'esize`.

For the default pure integer-shift primitives,
the translator may supply the equation between a non-negative left shift and
multiplication by a power of two to Sail's bound prover. It uses that equation
only when the result and its dependencies have unambiguous binders in scope;
model-defined overrides, user-declared externals, shadowing and unrecognised
binding forms do not supply it. Thus `'esize = 1 << len` can be bounded by 64
where `'len` is at most 6, without assigning the primitive's behaviour to an
override or another scope. When a width names
variables held at different widths, they are all held at the first
width that bounds them all. Each such word is held in a word of that width
with its digits from its own width up clear, and its width, a natural
number, comes from the variable or parameter that gives it. Only the
operations that keep those digits clear are translated for such words:
the bitwise conjunctions, comparisons, shifts right, and the reads and
updates of digits below the width as they stand; negation, addition,
subtraction, shifts left, `Ones`, `slice` and the digits of an integer
with their digits from the width up cleared by `mask`; extension by
`resize` and by `sign_extend_from`, which reads the word's sign at its
own width; replication by `repeat_digits_from`, which repeats the word's
digits below its own width; and a concatenation by shifts and
disjunctions. Any other operation on such a
word is refused. An UNKNOWN word at a bounded width is `unknown_prefix n`
for its width `n`: the same single request that `unknown` makes, read for the
low `n` digits of the answer and held in the word of the bound with the rest
clear (`unknown_prefix_resize` shows it is the choice at width `n`, resized).
When the bounded translation of a local word fails, the translator can
retain its width as a number using `Data.Word.Bitvector.Basic.bitvector`.
This covers construction from zero or one bits, unspecified values, size
and integer conversion, equality, slice reads and updates, zero extension,
concatenation, repetition, byte reversal and the version 1 memory outcomes.
A call at a value-level width can request
a bitvector instance of a model-defined function. The instance takes the
selected widths explicitly and can request further instances for its calls.
The translator rejects recursive bitvector instances and instances whose
operations cannot use the runtime representation.
A call that passes or returns one can use a bounded instance when a size
variable determines a single width throughout the callee's signature.
The instance takes the effective size as an explicit parameter and uses a
dimension for the holding word. For example, with `bits(8 * 'size)` the
instance takes the byte count and the dimension denotes the entire word
carrier. This also applies to words held in products or sums. An unchanged
body and carrier can reuse the ordinary definition. Otherwise the instance
is emitted after it, as `extend_bounded` is after `extend`. When the bounded
instance is refused, the call can instead select among a small number of
sizes proved by Sail, with the words resized at each size. A call that
instantiates the callee at a width that no type of the dimension class names, as the size
`div('N, 8)` of a memory access of `'N` digits, or at a width that only the
body names, as the `'dbytes` of `let 'dbytes = DIV(datasize, 8)`, is split
likewise, and the
words of a tuple that the call returns are each resized to the caller's
width.

The `bounded.tsv` report lists the affected functions, explains refusals
and records how each callee is invoked. A run with no entries removes the
old report.

### Branches and local bindings

For an existential width such as
`let 'datasize = if sf == 0b1 then 64 else 32`, the translator generates a
branch for each value. It keeps independent bindings outside the split and
uses each branch’s assumptions to simplify tests. When an integer parameter
determines a width, the function’s constraints can similarly supply the
values to test. If the retained arguments do not determine the result width,
the translator adds a type annotation. For example, `X_read(n, datasize)`
can become `(read_x n : machine (word 32))`.

The translator chooses short names for temporary Boolean results. For
example, `ConditionHolds` can yield `holds`, and `SPESampleInFlight` can
yield `in_flight`. Where no suitable suffix is free, it tries `condition`
and then `test`. It can reuse a name once the previous binding leaves scope.

The translator inlines a constant or let-bound variable used once and
drops unused bindings of pure values. It writes `Bit(b)` as the one-digit
word `b`, and a test that selects a Boolean digit as the test itself. An
UNKNOWN choice is observable, so the translator still requests it even
when every path overwrites its result
(`let selected ← (unknown : machine colour) in pure ColourRed`). It
combines two reads of a register when no write intervenes. It also combines
consecutive field updates into `modify_register lens (with_f a ∘ with_g b)`,
even when the register was read before some of them. A register's value is named after its record type
or its register without the exception level (`scr` for `SCR_EL3`), never
after its lens. A temporary of Sail's own such as `__HCR_EL2_TGE`, as
the system register accessors name the fields they read, is a variable
`hcr_el2_tge` when its value reads a variable, and otherwise stands for
its value. No name stands for two variables at once. Of two variables of
a function that only case tells apart, the upper-case one is named with
`_field` (the encoding's `N` beside `n = UInt(Rn)` is `n_field`). Other
normalisation collisions receive primes: `rs1` and `_rs1` become `rs1`
and `rs1'`. These names are allocated deterministically and avoid existing
locals and globals; an occupied `n_field` similarly gives `n_field'`. A
temporary whose name a variable still in use has is named after the
variable it is computed from when there is one, as are the others of its
kind in scope (`operand3_int`, `operand1_int` and `operand2_int` for
`Int(operand3, unsigned) + Int(operand1, unsigned) * Int(operand2,
unsigned)`, Sail's `asl_` dropped), and otherwise `other_`, `third_` and so
on after it (`other_rot_cell_value`, `other_hcr`), followed by numbered names
when these are all in use. A use of a variable that
a later binder of a name its term uses would hide is refused, and no
binder is written where a binder in between would capture one of its
names. A wildcard function parameter remains an argument: it receives a fresh name
that does not collide with the function's other variables. An irrefutable
parameter alias gives both names to the same argument. A union's constructor
applied to its payload is that constructor of the translated data
type. Nonrecursive unions with more than 32 members use nested datatype
groups in source order. Each group holds at most 32 alternatives. The
translation uses the same enclosing constructors for construction and
pattern matching, and preserves the payload type and the original
constructor name within its group. Tests of an enumeration's constructors, one
or several, become a `case`, which matches the constructors rather than
calling the equality test.
A trailing wildcard after one unguarded arm for every member of a checked
enumeration is unreachable and omitted. With or-patterns, arms with the same
body are merged; a match on a word with an arm for each of its values has its
last arm as its otherwise branch rather than the UNKNOWN value the rewrites
add, alternatives share their common conjuncts, and
`if c then f True else f False` is `f c`. Two or more tests of one variable
against distinct string, integer or word literals, as the rewrites leave a
match on a string, an integer or a word, become a case by literals, `case
name of "x0" ⇒ 0 | "sp" ⇒ 31 | _ ⇒ 32`, matched by the equality test of the
variable's type, whose theories the output imports; arms with one body are
merged into alternatives, as `("x0" | "x1") ⇒ 16`. A test of a call or a
register read is made at each test and stays a conditional, as does a chain
of a computation whose last branch does nothing, which is written with
`when`.

A Sail condition that calls a function is split: the call is bound first, as
`let condition ← m in`, or named after what it computes, and the test then
reads its result, so that Sail's lazy `&` and `|` keep their order of effects;
an assertion of a conjunction becomes one assertion per conjunct. A register
read used in a test is named before that test, and stays after any preceding
assertion or call. A failed assertion stops the computation, so nothing
after `assert (false)` is translated (it is written `assert False ≫ fail ()`),
and an assertion that the branch being translated falsifies is written
`fail ()`.

A function whose integer parameters are widths that only its body's types name
is translated once for each of their values, in a branch that tests the
parameter; the assertions of its constraints, such as
`'datasize - 'elsize == 32`, are decided by the values of that branch (a
comparison, `&`, `|` and `not` of numbers that the branch fixes), so that the
code after one that the values falsify, which they could not give types, does
not stop the translation. A conjunction or disjunction is decided by its
second operand only when its first, which Sail evaluates before it, has no
effect, so that an exception the first throws is not lost. An assertion that
the values satisfy, or that they do not decide, is kept.

A `foreach` loop runs over its indices: an interval of naturals such as
`[0 ..< width x]`, reversed when it counts down, when it steps by one between
natural bounds, and `range_by start stop step` otherwise. A pure loop folds
its carried variables with `foldl`, and an effectful one runs with `for_each`.
A return inside an effectful loop propagates out of the loop and the function;
exceptions from its other steps propagate to the caller.

A `while` or `until` loop without a termination measure uses
`Computability.Imperative.Partial`. Its functions and their transitive
callers have the generated `partial_machine` result type. The translation
lifts ordinary computations at the boundaries where they meet unbounded
control flow. Each continuing iteration takes an internal step, including
iterations that make no external requests. Early returns and exceptions
keep their function and handler boundaries.

A vector of entries other than digits is a list, with literals
keeping their written order: an entry
that a statement of a computation reads is read before the statement
with `vector_access`, which faults out of range, as
`let counters_n ← vector_access counters n in`, and an update is
`vector_update`. An in-range pure read of a word looks up the index
in the reversed list, using zero as the padding value. This value is
unreachable for a list of the source vector's length. The list type does
not enforce Sail's vector length. A correspondence with Sail states
therefore requires the expected length as an explicit invariant; an arbitrary
generated state can also contain lists of other lengths. When vector register types, including type aliases, have concrete sizes, `State.vector_lengths` names those length
conditions; its name gains a numerical suffix if a register already uses it.
This predicate covers neither nested vectors, symbolic sizes nor register
initialisation.
A `try` handles exceptions in source order and rethrows any that its arms do
not catch; Sail rewrites guarded arms into ordinary tests before translation.
An early return inside a `try` bypasses its exception handlers and leaves the
enclosing function. Sail's `exit()` is `fail ()`. A declared
function without a translated implementation is rejected even when Sail marks
it pure and its result is `unit`; purity does not establish termination or
authorise replacing an external implementation. Model-defined pure unit
functions are translated and called as other functions. A register layout's
maker `Mk_T` is its word
itself, and its field updater `_update_T_F` is the word with the field's
digits replaced, `tcr[15 : 14 := granule]`. A tuple that the rewrites name
`__tup_0` and take apart at once is a pattern binding of the call that
makes it, `let (high, _) = halves x in`. Each theory imports the theories
that own the types, operations and notation it uses, as recorded during
translation. A construct the translator cannot write idiomatically is
reported and its function left out, as is a caller that cannot use the
source-body fallback above: constants and functions
are translated again until the set of omitted declarations stabilises. The emitted
declarations follow Sail's dependency order. A closed top-level initialiser
with an assertion can be reduced to a literal by bounded evaluation of its
local computation. Evaluation uses a restricted set of pure primitives and
must finish with every executed assertion satisfied. An initialiser that
fails a check or requires an unsupported operation is reported as refused.

A self-recursive function with Sail's explicit integer recursion limit and fixed word widths becomes a
well-founded Graded `fun`. Its leading limit assertion becomes a conditional
that faults for a negative limit, preserving the assertion's behaviour. The
generated termination proof uses `Language.Sail.Loop.measured_decrease`;
recursive calls decrease the limit by one. The source function's wrapper
initialises that limit with its declared measure. This represents the
measure-asserting Sail semantics, not an unbounded execution that ignores
the source measure. Unmeasured recursion, mutual recursion and recursive
functions with variable word widths remain refused, together with their
dependent callers.
Partially measured mutually recursive groups retain their original calls and
measure annotations during front end preparation. Sail 0.20.3's standard
explicit-measure rewrite would otherwise call nonexistent recursion-limit
helpers for their unmeasured members. These groups are reported as refused;
preserving them does not establish termination or translate their recursion.

## Structure

- `library.ml`: the binding table of the library interface.
- `naming.ml`: identifier translation and the curated name table.
- `documentation.ml`: the curated docstring table.
- `types.ml`: Sail types and type definitions as Graded types, data types,
  structures, aliases and bitfield accessors.
- `graded.ml`: a syntax tree of Graded terms and its layout at 100 columns,
  which brackets an operand that is an operation of another precedence-equal
  operator, or any operation under a bitwise operator, `(x >> m) OR (x << n)`.
- `terms.ml`: Sail expressions as pure terms and computations.
- `context.ml`: the context of a function body's translation: its variables
  in scope, numeric kinds, width sizes and planned variable names.
- `control_flow.ml`: loops and early returns.
- `simplify.ml`: the simplification of the translated terms.
- `library_terms.ml`: the library terms that translations print, and the
  theories they use.
- `functions.ml`: function signatures, definitions and top-level constants.
- `machine.ml`: the state structure, the `machine` alias and the register
  lenses.
- `saved_model.ml`: the front end (see `--graded-save-ast`): the rewrite
  pipeline, the capture of the rewritten model and its layouts, the source
  manifest, saving and loading.
- `progress.ml`: the opt-in phase markers.
- `sail_plugin_graded.ml`: the plugin registration, the options, the
  translation of a loaded or captured model, and output.
- `test/`: the golden fragment tests and `naming_test.ml`, which checks the
  word splitter on Arm's acronyms, versions and words that only look like
  versions.
