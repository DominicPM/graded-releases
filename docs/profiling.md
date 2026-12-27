# Investigate a slow proof

A trace shows where a proof spends its time and search steps. Start with
the exact goal, imports and facts used by the slow proof. Use MCP for
repository investigations. The CLI examples below apply to independent
projects and implementation tests.

## Start from what the server reports

Every check times its commands and the method calls inside their proofs.
A `graded_commit` receipt lists, as `slow`, each declaration of the edited
file that took at least 5 s, with its slowest method call, the search steps
that call used against its budget, and the remedy the measurements support;
`performance.slow_proof` and `performance.slow_theory` hints say the same at
the declaration and the theory. The editor shows them for the document in
view. See [slow declarations and theories](mcp.md#slow-declarations-and-theories)
for the fields and the advice codes.

The usual remedies, by advice code:

- `closing_call`: one call, often `auto`, `blast`, `iprover` or `simp` with a
  long fact list, took nearly all the time. Split the goal with `consider`,
  `obtain` or `have`; cite the facts each step needs; or prove helper
  lemmas. Confirm the diagnosis with a traced experiment, below.
- `spread`: extract the slowest steps into helper lemmas.
- `outside_methods`: the statement, a definition package or reconstruction
  is the cost; state less in each declaration.
- `split_theory`: split the theory along its sections into a subject
  directory with an umbrella theory.

The limits are read from `GRADED_SLOW_PROOF_WARN_SECONDS`,
`GRADED_SLOW_PROOF_STRONG_SECONDS`, `GRADED_SLOW_THEORY_SECONDS` and
`GRADED_SLOW_THEORY_DECLARATIONS`.

## Begin with a bounded experiment

Reopen the smallest faithful context, repeat the exact method and request
`trace: true` in MCP. A result includes the bounded events and a `profile` with
a readable `summary` and structured `data`. Record whether the attempt
succeeded, left goals, refused the method, was cancelled or exhausted
its budget.

Start with coarse spans. If one conversion or search phase dominates, collect
its detailed events. Avoid simultaneous duplicate loads that turn contention
into an apparent algorithmic regression.

## Time an import closure

For a timing survey across an import closure, submit a named
`graded_context` job with `theoryProfile: true` and leave `trace` disabled.
These are arguments to two successive `graded_manage` calls.

```json
{"action":"submit","tool":"graded_context","arguments":{"theory":"Standard","seconds":3600},"theoryProfile":true}
```

```json
{"action":"profile","handle":"<job handle>","offset":0,"limit":100}
```

Follow `nextOffset` until it is null. Rows keep their positions while the job
runs and remain available after it finishes, until the job handle is released.
`closureComplete` distinguishes a finished traversal from a partial profile.
Failed and blocked theories have separate outcomes.

Each row reports the checking route and its elapsed times. Warm entries and
whole images can bypass document execution. Document execution may still reuse
proof certificates. `documentSteps` counts the work units the theory's
commands charged, zero when none ran. Unlike the times it does not depend on
the machine or its load, so it compares one theory's checking cost across two
builds, as the [canary runner](contributing.md#prover-changes) does.
`documentUnchargedSteps` counts beside it the work units the commands did
within sections that charge no proof, such as computing a deferred value or
a theory's cached tables. Which theory computes a shared value first
depends on what was checked before it, so this count moves with the order
of a closure's checks, but a markedly larger count across builds shows work
that `documentSteps` leaves out.
A work unit is charged by the kernel's inferences and by elaboration as
well as by proof search, so this count is larger than the search steps a
trace reports for the same declarations: those are the automation's own
count, which its step limits bound. `graded_cli check --profile` prints the
theory's work units above its search steps. `slowCommands` lists up to five commands in descending
elapsed time, with their zero-based source lines and outcomes. A command's
time leaves out the full collections and compactions that stopped every
domain while it ran ([slow declarations](mcp.md#slow-declarations-and-theories)). This includes
rejected or interrupted commands. `slowestCommand` gives the first entry, or
null when the check collected no command timings.
`methods` names, sorted, the proof methods the command's proofs called and
the automation engines they entered, as theory images record them
([What proofs used](checking.md#trusted-theory-images)), including calls that
failed; it is empty for an interrupted command.
For a successful command, `sourceChecked` is false if a stored
certificate supplied any of its proofs. The field is null when the
command failed or was interrupted. For lemmas and interpretations, `phaseSeconds`
reports elapsed time spent preparing the proof context, running the proof,
and transporting and registering the result. Lemma preparation separates building
the syntax context (`statement-syntax`), parsing and elaboration (`statement`),
resolving locale labels (`label-aliases`), and building the tactic that introduces
assumptions and local facts (`prelude`). Their times are included in `preparation`.
The prelude timing includes loading local theorem values (`local-values`),
admitting them at the lemma's grade (`local-grade-filter`), and building the
label tactics (`local-label-tactics`).
Under `local-values`, the transport timings exclude any nested transport
already timed in another stage. `phaseCounts` reports attempted deferred
computations, published results and races lost by the checking domain.
Failed or interrupted commands report the phases they entered. The command's
total also includes surrounding work such as diagnostics. Worker waits, waits
for another check, and document times have separate fields. Times from parallel
theories overlap, so use the job elapsed time for a whole-closure wall-clock
measurement.

## Read the report in layers

| Evidence | Question to ask |
| --- | --- |
| Declaration/method/engine spans | Which part consumed the request? |
| Deterministic search steps | Did the proof explore more alternatives? |
| Engine work | Did rewriting or reconstruction become larger? |
| Wall time | Was the process waiting, compiling or contending? |
| Rule attempts and matches | Is search repeatedly trying irrelevant rules? |
| Side-condition failures | Is a conditional rewrite spending work on an unprovable premise? |
| Growth and cycles | Do rewrites loop or repeatedly enlarge a term? |

A typical looping report names a cycle such as `f x = g x`, `g x = h x`,
`h x = f x`, with repeated rewrites at the same redex. Choose a consistent normal form or restrict the rules to stop the cycle.
If a single call needs a rule in the opposite direction, use `flip:` to
replace its original orientation for that call.

Premise order can affect search. The simplifier rewrites each premise
using those before it. Methods receive facts supplied by `using` before
those chained by `then`, `from` or `with`. To test whether this matters,
compare `then show ?thesis using f by (auto simp: …)` with
`show ?thesis using this f by (auto simp: …)`. The second form supplies
the chained fact first. Compare step counts and check the result of each
attempt.

Rule names identify their source facts where known. On exhaustion, the report
retains the active span path, the rules it tried most often and any
detected cycles. A cancellation snapshot shows where the attempt stopped.

## Keep measurement and semantics separate

Tracing observes existing decision points. It does not charge search steps,
poll cancellation or choose another tactic branch. Disabled hooks cost a small
atomic check; enabled tracing can still consume reporting time and memory.

By default the CLI records up to 20,000 spans and events per declaration.
Other callers can set their own limits. Rule statistics have a separate
limit and record up to sixteen failure categories per rule. Reports mark
truncation and count omitted events and rules. The total step count still
covers the entire attempt.

## Select CLI evidence precisely

For an independent source root:

```sh
graded_cli check --root my-theories --profile Example
graded_cli check --root my-theories --trace=spans --lemma Example.target Example
```

| Option | Selection or output |
| --- | --- |
| `--profile` | Coarse profiles for declarations of the named roots, not all imports |
| `--trace`, `--trace=spans`, `--trace=events` | Record the span tree. The default and `events` include detailed rewrite and search events |
| `--lemma NAME` | One fully qualified declaration |
| `--lemma-basename NAME` | Matching final name in the requested theories |
| `--at THEORY:LINE` | The declaration covering a source line |
| `--trace-json FILE` | Machine-readable report array |
| `--trace-nodes N` | Recording bound per declaration |
| `--live SECONDS` | Periodic snapshot of active spans and hot rules |
| `--timeout SECONDS` | Snapshot and cancel after the wall limit |

Declaration selectors imply profiling and are mutually exclusive. `SIGUSR1`
requests an immediate source/activity snapshot. Use source locations from the
actual run rather than copying a line number from another revision.

## Profile HTML checking

Set `GRADED_HTML_THEORY_PROFILE` to a path that does not exist before
running `make html`. The checking process writes a JSON record per line.
The header records the source inventory and build identities. Theory
records give the timings for queueing, checking and handing the result
to the publisher. With a verification session, they also record whether
the whole theory was installed and, for document checks with proof
counts, how many obligations used authored proofs or certificates.
Periodic `gc` records show heap size and the latest live-data sample.
When checking returns a closure report, the file also records its
verdicts and the direct imports of passing theories.

Times ending in `Us` in theory records are in microseconds from the
profile's start. Compare profiles from the same source inventory and
with the same cache settings. A theory's recorded checking interval can
overlap work on other theories. The import edges and completion order
help distinguish waiting on a dependency from a pause affecting several
checks.

## Observe garbage collection during HTML checking

Give the HTML checker a private directory for its OCaml runtime event data.
The `e=19` setting allows 524,288 words of event history per domain.

```sh
events=$(mktemp -d "${TMPDIR:-/tmp}/graded-html-events.XXXXXX")
OCAMLRUNPARAM="${OCAMLRUNPARAM:+$OCAMLRUNPARAM,}e=19" \
GRADED_HTML_RUNTIME_EVENTS_DIR="$events" make html
```

The command prints the checking process ID and preserves its `<pid>.events`
file. Read the ring during the build to retain the timing of explicit major
collections and compaction. Treat ranges with overwritten words as incomplete.
When unrelated workers pause together, compare those intervals with the
collector timings and host paging before selecting a proof to rewrite.

## Make a repair that survives review

Remove any local `(trace)` modifiers when you finish investigating. From
OCaml, use `Proof_trace.record` to collect a computation's trace and
`Proof_profile.text` or `Proof_profile.json` to render it.

After a change, reproduce the original outcome and compare deterministic work
on the same source/import context. Check that the proof still reconstructs, that resource limits and
failures behave as intended, and that the public rules still apply.
Extract a useful intermediate lemma when the argument calls for one.
Fix engine defects at their source. The [library style guide](library/style.md#review-the-entire-public-interface)
explains why unexplained budget increases and permanent low-level workarounds
are not repairs.
