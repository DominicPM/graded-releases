# Research proofs with agents

The Model Context Protocol (MCP) lets an agent try proofs on private
branches and apply checked edits. Ask the server for `tools/list` to see
the arguments and results that its current build supports.

Before using it, understand a [first proof](first-theory.md) and
[theory imports](language/theories.md). For repository work, the
[checked mathematics workflow](../AGENTS.md#checked-mathematics-workflow) is
normative.

## Start one research session

Configure the client to start `graded_mcp --root /absolute/path/to/theories`.
The server reads and writes MCP messages on standard input and output.
It sends diagnostics to standard error and identifies its build during
initialisation. The server accepts `2024-11-05`, `2025-03-26`, `2025-06-18` and
`2025-11-25`, and offers the latest of those versions if the requested
one is unsupported. From `2025-06-18`, a tool result carries
`structuredContent` alongside the JSON text, and each tool declares its
`outputSchema`. Earlier versions receive only the text.

When a language server serves that root, the connection attaches to it and
shares its checked theory authority. Otherwise it tries a shared headless
authority, then runs standalone if neither is available. The bridge only
relays MCP messages by their top-level `id` and `method`. The handshake
compares bridge protocol versions, so the two builds may differ. After
listing the tools, a session that moves to another authority or to a
standalone service receives `notifications/tools/list_changed`. List the
tools again when you receive it.
An attached client uses the authority's settings. Bridge flags such as
`--jobs`, `--memory-limit` and worker settings apply to standalone execution.
`--standalone` opts out of attachment.

The transport is a Unix-domain socket in `/tmp/graded-<uid>/`, a directory
that must be owned by the current user and closed to everyone else, with the
socket itself readable and writable by its owner only. Only that user's
processes can attach.

For several headless agents, start one foreground authority for their common
physical source root:

```sh
graded_mcp --serve --root /absolute/path/to/theories --jobs 4 --memory-limit 4096
```

Configure each agent to launch
`graded_mcp --require-shared --root /absolute/path/to/theories`. The bridge
refuses to create an independent service if an authority is missing, full,
disconnected or speaks another bridge protocol. The bridge reconnects when an
authority returns, but its old handles must be reopened. Stop the foreground server
with SIGINT or SIGTERM, or manage it with the operating system's supervisor.
Agent disconnection does not stop it. With `--idle-seconds SECONDS`, the server
stops after the specified interval without a connected agent, an open
editor window on the root, or a running or queued operation or job.
`--detach` starts a separate session so the launching process can exit.

The default bridge discovers an editor first, then this headless authority,
and retains its standalone fallback unless `--require-shared` is given.
`graded_status.engine` reports `shared-headless`, and `processId` names the
process owning the authority, rather than the lightweight stdio bridge.
Clients share one cache, checking pool and memory allowance, while their
handles and cancellation remain private. Server flags apply to that authority;
bridge overrides do not change its budget.

The editor and headless server use separate sockets. Opening an editor
does not move existing headless connections. When a context or edit starts,
a headless or standalone server asks open editors for their buffers. It
falls back to disk if an editor does not reply within ten seconds. Applying
an edit has stricter [editor safeguards](#what-guards-application).

Allow for each server's memory use when running several together.
Each standalone process has its own caches and budget.

Use `graded_status` to inspect `engine`, `build`, `ocamlVersion`, `theoryJobs`, operations,
connections and load before starting expensive work. `build`, `engine` and
`processId` describe the authority actually serving the session, which may be
of another build than the bridge. When research runs in a standalone service,
`fallback` says why: no authority serves the root, the one there refused or
could not take the session, or the attached one went away. It is `null` for a
shared authority.

Use `graded_status.theoryPool` to see how the server divides work.

| Fields | Meaning |
| --- | --- |
| `checking`, `discovering` | Workers checking theories or reading and parsing imports |
| `queued`, `queuedAwaited` | All waiting tasks and the subset that an operation awaits |
| `oldestQueuedSeconds` | Age of the oldest waiting task |
| `blocked` | Workers waiting for another check or an image write, without holding a core |
| `workers`, `cores`, `admitting` | Workers created, cores shared and number of checks allowed at once |

The pool normally admits one check per core. Under
[memory pressure](#control-memory-and-retained-state) it admits one in total.
Discovery normally takes priority over checking. With only one place,
discovery runs when no check is waiting.

A research call awaits every load it starts. The editor awaits the document
in view and checks other documents speculatively. If another document is
being checked, it yields to the visible one and resumes later, retaining
results already published to the cache. Awaited tasks take priority.
Within each priority, loads take turns, each offering its most urgent task.

`theoryLoads` lists active loads and marks each as `awaited` or speculative.
`theoryChecks` identifies the load responsible for each shared check (`by`),
its priority (`awaited`), the number of other loads waiting for it
(`awaitedBy`) and the number of commands checked (`commands`). When a
command is in progress, `line` gives its zero-based starting line and
`command` shows a short excerpt. A tool result's `load` includes
`theoriesChecking` and `theoriesDiscovering`.

During discovery, `activity` is `discovering`. The `discovery` object gives
the number of theories `found` and `read` and identifies the `latest` read.
After discovery, compare `checkedTheories` with `closureTheories` for
progress. `failedTheories` names the theories that failed their own checks.

### Upgrades, restarts and reconnection

Restart the authority to run new engine code. Until then, any new bridge
still attaches to the running authority. Existing bridges reconnect when
the new authority starts. Only a change of
bridge protocol requires restarting both, and the bridge then reports the
refusal rather than retrying it.

While an editor is open on the root, its language server is the authority:
`graded_status.engine` reports `editor`, and `processId` names the language
server. Reconnecting the MCP client then attaches to the same language
server again, so a fix to the prover reaches research only once the editor's
language server is restarted, for instance by reloading the editor window.
Compare `build` before and after the restart to confirm the new engine serves
the session.

When a language server stops, it first stops accepting agents and releases the
root, and only then lets its attached sessions wind down. A new language
server for the same root retries every second until the root is free, so a
restarted editor's server takes over agent attachment as soon as its
predecessor lets go, even if it started before the predecessor had exited.

A bridge treats an authority that is momentarily unable to take the session
(full, or not answering the handshake in time) as transient, asking again after
a delay that doubles from a quarter of a second to ten seconds. A slow
authority is never taken for a departed one: only a closed connection ends an
attachment. Likewise a client that reads its output slowly only delays its own
replies; a shared authority queues them, and disconnects a client only if it
leaves more than 64 MiB unread.

When the attached authority goes away, a tool call it had not answered is
answered with an error saying its outcome is unknown and why the connection
ended; other unanswered requests are served again by the standalone service,
or refused in shared-only mode. Before creating a standalone service, a bridge
whose session has had an authority waits up to five seconds for one to accept
it again, so an editor restart normally keeps the session on the shared
engine. `initialize`, `ping` and notifications never create a standalone
service. A request that a standalone service cannot serve, for instance
because it cannot be started, is answered with a JSON-RPC error and the
session carries on.

## Reuse checked imports

By default, the MCP server, editor and HTML publisher share
`_build/cache/graded/proofs/images`. The server can install an eligible
import as a whole when the key and front-end identity match. This skips
elaboration as well as proof tactics. Otherwise it can elaborate the
commands and try stored theorems against the new obligations. Missing or
rejected proofs run from source. Both forms of reuse depend on the
original check and the integrity of the store.

For a headless authority, launch from the repository root with:

```sh
graded_mcp --serve --root "$PWD/src/mathematics" --jobs 4 --memory-limit 4096
```

Add `--artefacts off` to read and write no theory images, `--artefacts verify`
to read none and check every proof from source, or `--artefact-cache DIRECTORY`
to choose another store.

The `--require-shared` client command stays the same. When clients attach to an
editor instead, configure `graded.artefacts` and `graded.artefactCache` in VS Code
and restart that language server; flags on the stdio bridge do not override the
owning editor or headless authority. The [editor guide](editor.md#configure-the-language-server-and-editor)
shows the matching settings. Use `graded_status.artefacts` to confirm that the
actual authority reports `mode` `cache`, rather than assuming a client flag took
effect. Look at `installed` for whole theories, `fromImage` for theories
checked using stored proofs throughout, `partial` for mixed checks and
`fromSource` for source checks. `sourceProofsExecuted` becomes false after
any whole installation or accepted stored proof.

Edited targets, their checked importers and private proposals use source
proofs. To check the proofs of their imports from source too, start the
server with `--artefacts verify`. See
[trusted theory images](checking.md#trusted-theory-images) for the trust
assumptions, cache keys and full counters.

## Explore without changing source

A normal proof session follows this progression:

| Step | Tool | What it establishes |
| --- | --- | --- |
| Choose assumptions/imports | `graded_context` | A pinned lexical context |
| State the target | `graded_formulate` | A private branch with its obligations |
| Try a method or structured command | `graded_experiment` | A new branch; the input remains available |
| Inspect a difficulty | `graded_inspect` | Goals, context, method help or retrieved facts |
| Reuse a proved helper | `graded_compose` | Reconstructed evidence in the destination context |
| Compare strategies | `graded_compare` | Their actual outcomes and measured usage |
| Obtain publishable source | `graded_materialize` | Source for a proved branch, not a file write |

For example, a context opened with no theory/imports supplies `Foundation`.
Formulate `lemma identity: shows p ⇒ p`, then experiment with `intro; assumption`.
The result must say `status: "proved"` after kernel reconstruction. An empty
goal list alone is not a proof receipt.

Contexts can instead name a theory, import several owners or resume a checked
source position. Keep imports narrow enough to reveal the interfaces the proof
actually needs. A broad scratch context can hide a missing direct import in the
published theory.

### Handle ownership

Context, branch, edit, batch and job handles belong to the connection that created
them. Another connection cannot use them. Each experiment creates a new branch
rather than mutating the old one; alternate attempts can therefore share their
input safely.

Release unused handles with `graded_manage`, explicitly naming yours or keeping
a chosen `allExcept` set. Agents sharing a connection should each tag their
calls with `client`, a name of up to 64 characters. A tagged call can use, list and release
only handles created under that client name. An untagged call sees all
handles on the connection. A release with
`allExcept` takes only the calling client's handles, and an untagged one is
refused as `handle.shared` while several clients hold handles. Without tags,
track the handles you created and release them individually. To release
a running job, first cancel it or wait for it to finish. Batches retain their child
edit tokens together. Connection closure cancels its work and releases its
handles; a checkpoint is the portable way to resume later.

A scoped claim owns the branch it was opened from, even after that branch's
handle is released. Its retained-payload allowance includes every ancestor's
proof text and command entries. Live claims and checkpoints permit at most 128
nested scoped claims; `branch.claim_limit` refuses a deeper fork before checking
it and preserves existing handles. Finish or compose a claim before nesting
further. These bounds cover replay payloads; kernel proof graphs are also subject
to the shared memory guard.

## Publish a checked edit

Private proof success and source publication are separate steps:

1. Send the exact proposed source to `graded_commit`.
2. Review the preparation receipt: diagnostics, `importable`,
   `dependantsChecked`, source/dependency digests and any move/delete results.
   Fix warnings before publication. A documentation warning can prevent
   preparation. Other warnings, such as `statement.excess_grade`, appear
   in `warnings` and fail library validation even if you receive a token.
3. Apply the returned token with `graded_apply` and a stable `idempotencyKey`.
4. Inspect the per-file application receipt. A Git commit and final integration
   validation are later repository gates.

The preparation and application receipts identify the serving `build`,
the kernel (`trustedIdentity`) and the front end (`frontendIdentity`).
Compare them with `graded_status` if the server has since restarted.

Receipts list up to 20 hints per file in `hints`. Batch receipts divide a
total allowance of 160 detailed hints among their files. `hintCounts` gives
the full totals by code and `hintsTruncated` marks omitted detail. To read
all hints for one file, call `graded_commit` with `action: "hints"` and its
file edit token. Pass the returned `nextHintOffset` as `hintOffset` until it
is null. Hints do not prevent an edit. A suggested fix includes a title
and edits giving the `uri` or `argument`, `range` and exact `newText`.

| Hint | What to review |
| --- | --- |
| `notation.available` | A constant, partial notation or lambda could use fuller notation or an operator section |
| `name.shorter` | A shorter name resolves to the same constant |
| `syntax.redundant_parentheses` | Removing grouping leaves the meaning unchanged |
| `proof.unreached_method` | The first alternative always succeeded, so the second never ran |
| `statement.unused_premise` | The proof never used a premise |
| `style.advice` | A long line, fact list, method script or proof, or deeply nested reasoning |

Style advice covers lines over 120 characters, steps citing more than eight
facts, methods given more than ten facts, scripts of four or more methods,
three levels of `[OF]`, proofs longer than 150 lines and six levels of
structured blocks.

Nothing except `graded_apply` writes the `.grd` source. Proposals accept complete
text, a validated temporary `textFile`, or sequential replacements whose `old`
text must occur exactly once. A `textFile` must be an owned regular file under
the system temporary directory, outside the theory root; application verifies
that its content still matches preparation. An edit can also specify a guarded `moveFrom` or
an explicit deletion. Move sources and destinations must not overlap or form
chains; replacing an existing destination requires its base digest.
Each proposed source is limited to 8 MiB. The original and proposed sources
in a batch, including any move sources, are limited to 64 MiB in total by
default. Start a dedicated authority with `GRADED_COMMIT_SOURCE_LIMIT_MB` set
to an integer from 64 to 96 for a larger coherent batch. The connection and
server memory limits also apply.

For a library with the implicit prelude `Prelude.Prelude`, preparation checks
the edited headers and their directory umbrellas. Each umbrella publicly
imports every sibling theory and subdirectory umbrella in alphabetical order
and declares nothing else. Only umbrellas import publicly. The root umbrella
here is `Standard`. Update the relevant umbrellas in the same batch when you
add, remove or move theories or directories.

Preparation rejects new structural violations as `commit.structure` before
proof checking. Examples include a family of filenames sharing a subject
prefix in a flat directory, an ordinary theory importing an umbrella, or a
new name using an abbreviated operation (`mul` for `multiply`) or American
spelling.

Preparation rejects new [style](library/style.md) findings as `commit.style`.
For a line-specific finding, it compares the message and the line's text
with the original file. If you change a line, fix its findings too.
For a file-wide finding, such as a repeated qualifier, the comparison
uses the message and the measured count. An existing finding blocks
the edit only if the count increases.

Each entry in `errors` gives the theory, URI, status, findings and
replacements. Each finding gives a line, message and `corrected` flag.
Apply the suggested replacements to the proposed text to address findings
marked `corrected`. Review the remaining findings individually.

Preparation checks the proposed files together. `checkDependants: true`
(the default for a new edit) also checks importers. During staged work,
`checkDependants: false` defers those checks. Inspect `dependantsChecked`
and `dependants` in the receipt. For an importer containing only imports,
the server may combine available results without loading every dependency.
`unjoinedImports` lists any omissions.

No single exposed MCP operation currently checks the entire source
inventory, documentation, warnings and statement round trips together.
An importer receipt cannot establish whole-library validation. See the
[contributor guide](contributing.md#testing).

The same shortcut applies to an edited file containing only imports,
headings and documentation. Preparation checks imports edited or created
in the batch. It uses current cached results for other imports where
available. The receipt's `joined` field is `null` for a full check.
Otherwise it gives `status: "imports only"`, `unjoinedImports` and
`uncheckedReferences`.

A failed import or a conflict between available imports blocks preparation.
Graded checks documentation against the imports it could combine, including
reference kinds, ambiguities, TeX and links to theories. If some imports
are missing, an unresolved declaration may belong to one of them. Graded
lists these references in `uncheckedReferences`. With every import present,
an unresolved reference causes `commit.documentation`.

### What guards application

The token retains each dependency's content digest and file stamp.
Files consulted only to suggest imports in diagnostics do not count as
dependencies. Application refuses changed destinations or move sources.
It checks dependencies before waiting for the workspace lock and checks
again under the lock, rereading files whose stamps changed. The call's
deadline and cancellation apply while it waits.

An unsaved destination or move source in any editor window on the root
blocks application. Each language server answers buffer queries through
its own socket on a dedicated domain, even when another window serves
agents. Graded ignores servers whose process has ended. If a live server
fails to reply within ten seconds, application returns `commit.editor`.
Retry after a short wait. Restart that language server if the error persists.

A token does not imply `importable: true`. You may be able to apply
an edit to a file with an unchanged failure even though another theory
cannot import it.

To inspect multiple failures, request `everyError`. After the load,
preparation examines independent commands beyond each failure. It reports
failed commands, unavailable declarations and blocked imports without
issuing a token. It skips extension commands after an unavailable prefix.
Each failed file has its own allowance. During this phase, `activity` is
`surveying` and the progress report gives the number of commands examined
after the first failure, the current line and the command in progress.

Application is atomic for each file. If a later file fails, earlier
files may already have changed. The call then returns `commit.refused`.
Its `errors` gives each file's receipt, with status `applied`, `refused`
or `prepared`. The error text names the files already changed. Inspect
each receipt before retrying. Applying the same token again guards only
the files it still changes. The idempotency key binds the recorded
application and replays its result. Use a new key for different work.
Records are retained for thirty days.

### Stale tokens

A token becomes stale when a dependency or an importer that preparation
checked or joined changes. `graded_apply` rechecks the proposal and any
previously checked importers before taking the workspace lock. If the
inputs change again, it repeats the check under the lock. A successful
refresh keeps the token and idempotency key and reports `refreshed: true`,
`dependantsChecked` and `dependants`. A failed recheck returns preparation
diagnostics, leaves the token stale and changes no files.

The server rechecks every dependency change. An added declaration,
notation, instance or simplification rule can change how the proposed
source elaborates. `commit.dependency_changed` remains only for a file another writer
changes outside the lock while it is held.

To inspect new hints or importer results before applying, call
`graded_commit` with `action: "refresh"` and the stale token. Success
releases that token and returns a new one without changing the files.

Applications to a workspace from one server take the commit lock in the
order they began to wait for it. A recheck holding the lock delays
other applications. Preparation, experiments and reads can continue.
An application spends its `seconds` allowance while it waits for
capacity as well as during the recheck. Allow enough time for both or
submit the application as a job with `graded_manage submit`.

## Run work that takes time

Synchronous calls default to 60 seconds and one million search steps. Their
maximums are 600 seconds and ten million steps. A background job can take up to
3600 seconds. Theory loading has its own per-theory step allowances; a call's
wall limit includes queueing and loading as well as its search.

For long operations, call `graded_manage` with `action: "submit"`, the
target tool and its arguments. Poll the returned job with `waitSeconds`.
A job can wait indefinitely for a place. Its time allowance starts when
the server admits it.

- `status` is `running` until the job is `completed`, `failed` or `cancelled`.
- While the job is active, `state` distinguishes `queued`, `running`,
  `stopping` and `abandoned`. Check `waitingFor` for other delays.
- Times are relative to submission. `elapsedSeconds` includes
  `queuedSeconds`. After admission, `deadlineSeconds` equals
  `admittedSeconds` plus `limitSeconds`.

Cancel unwanted jobs. Cancelling a finished job leaves its result unchanged.
Dedicated workers handle polls, cancellations, releases and `graded_status`.
If all are busy, the server returns a retryable `capacity` error immediately.

Read the `load` report before starting more work. The levels `low`,
`moderate`, `high` and `saturated` reflect the queue and the number of busy
domains relative to the core count. `busyDomains` includes running and
abandoned operations and theory checks. Even without a memory budget, a
footprint of 45% of host memory raises pressure to at least `moderate`
and 70% raises it to at least `high`.

If the estimated wait and run time together exceed a queued call's limit,
the server can return `capacity.saturated`. Wait for `retryAfterSeconds`,
submit a job or reduce concurrency. The estimate uses recent timings for
each tool under `.graded/scheduler` and conservative defaults for new tools.

A cancelled or timed-out attempt preserves its input handles and discards newly
created ones. The grace period is the configured one, two seconds by default,
and a hundredth of the attempt's limit, at most thirty seconds in all. Work that
still ignores cancellation can become abandoned; its results are discarded, and
its domain holds an operation place until it ends. Cancellation relies on the running code checking for it. A stopped
application may already have changed files. An abandoned application may
still change them, so the failure reports that its outcome is
indeterminate. Apply the token again with the same idempotency key to
wait for the abandoned application, then replay its success, resume it or
retry its refusal.

## Control memory and retained state

Use `graded_status` to compare live data after garbage collection with
the allocated major heap. Check `budgetBytes` and `budgetSource`
(`explicit` or `disabled`). Compare `footprintBytes` with `physicalBytes`
and `availableBytes` for the host. Unavailable measurements are `null`.
Only a full collection confirming that live data has reached the threshold
sets `memory.pressure`. A large footprint alone cannot set it.

To take a fresh sample, call `graded_manage` with `action: "collect"`.
It tries to trim caches before compacting the heap, even without a budget.
The `cacheTrim` result reports `status` (`trimmed` or `busy`) and counts
for removed `hot`, `proposals` and `failures` roots. It clears cached fact
renderings even when the server is busy and reports the count in
`renderings`. Live handles keep their proof graphs and declaration
identities. Compare samples with the same handles open.

| Allowance | Policy |
| --- | --- |
| Estimated occupied major data | `--memory-limit`, else `GRADED_MEMORY_LIMIT_MB`, else no budget; `0` sets none; editor setting `graded.memoryLimit` controls an attached authority |
| Admission pressure | At 75% of the configured budget the pool allows one theory check and one image encoder at a time. After confirmation by a full collection, new bounded research calls are refused. Running work checks the full budget cooperatively |
| Process footprint | At 45% of physical memory, calls trim caches, lower the GC space overhead to 40 and may compact the heap. If the host has at least 20% of its memory available and the last live heap alone exceeded the 85% backstop, automatic compaction is skipped. At 85% footprint, the pool admits one check at a time |
| Host pressure | The pool also admits one check at a time when available host memory falls below 20%, or when a full collection confirms that live data plus the runtime's free space allowance would occupy 70% of physical memory |
| Retained source and payloads | 128 MiB per connection, 512 MiB per authority. Shared snapshots and shared theory contexts count once. Each branch pays for its text, trace, profile and proof state |
| Handles | At most 2048 per connection, of which at most 128 contexts, independently of bytes |
| Completed job result | At most 1 MiB encoded; resident JSON constructors, strings and lists are separately charged before publication, beyond the job's initial 1 MiB reservation |
| Proposed source/batch text | 8 MiB per source; 64 MiB for original/proposed/move-source texts in one batch |
| Queued protocol payloads | Count limits; independent 64 MiB allowances for encoded requests and decoded JSON plus copied request IDs |

These are cooperative guards, not an operating-system limit. The live-data
budget excludes minor heaps and native allocations; the footprint (macOS
physical footprint, Linux resident set) includes them but not subprocesses.
Status, release, cancellation and job polling remain usable under pressure.
Releasing unused branches and edit tokens is part of a long-running session's
workflow.

`memory.estimatedLiveBytes` adds observed major allocations to the runtime's
live-data sample, rebasing after a completed major collection. Owned worker
domains seed their allocation counters before running work, and reseed when
they first observe a new collection epoch. Allocation around that boundary
can remain unseen until another runtime collection sample; sampling and
intervals between polls allow overshoot. Crossing the budget requests
a rate-limited full collection before hard refusal, so temporary garbage alone
does not exhaust the allowance. That collection is throttled to once every
5 s, or 2 s per GiB of live data when longer; a confirmed refusal stands until
a later completed collection finds live data below the threshold. Allocated
capacity (`majorHeapBytes`) can remain high after garbage collection because
scattered survivors keep reusable pools allocated; that capacity alone does not
refuse productive work against the live-data budget, but its footprint counts
against physical memory until compaction releases it.

Status, handle release, job cancellation/polling and collection bypass only the
memory-exhaustion check so recovery remains possible above the budget. Their
deadlines and cancellation still apply. Source checking, applying edits and
submitting new jobs receive no such exemption.

A small JSON encoding can occupy much more memory as lists of values. A job's
completed result is charged for that storage before it becomes available to
poll. If the connection or shared allowance is full, the job instead reports a
compact `handle.memory_limit` failure; the rejected result is not retained.
Context and proof graphs still use the shared cooperative guard rather than
this JSON-storage reservation.

## Resume with a checkpoint

A checkpoint saves a branch's replay recipe under `.graded/checkpoints` and
returns its path. It records commands and source digests, not copied sources or
serialised kernel theorems. Restore replays it against the current workspace;
a changed or missing source causes `checkpoint.source_changed`.

Files do not expire automatically. Use `pruneCheckpoints` with
`olderThanDays` to delete generated checkpoints that you own and that exceed
the specified age.

## Interpret a refusal

A failed tool result gives a stable `code`, error text in `error`, usage
and load. It can also give a located `diagnostic` or several `errors`.
Use `code` to decide how to handle a failure. The `retryable` flag
indicates whether a later attempt may succeed.

| Family | Typical action |
| --- | --- |
| `argument.invalid`, `handle.kind` | Correct the request |
| `handle.unknown`, `context.stale`, `source.version` | Reopen state against the current session/source |
| `branch.open`, `proof.failed` | Inspect and complete the mathematical proof |
| `commit.destination_changed`, `commit.dependency_changed` | Reconcile source and reprepare |
| `commit.unsaved`, `commit.editor` | Resolve the editor/source guard |
| `commit.breaks`, `commit.errors`, `commit.importers`, `commit.links` | Repair the coherent changed/importer set, with every link to a removed theory |
| `commit.structure` | Add, remove or reorder the directory owners' public imports the message lists, in the same batch, or follow the placement and naming convention it names |
| `commit.documentation` | Correct the documentation reference or prose each warning locates |
| `commit.style` | Apply the refusal's replacements after the edit's own, and correct the findings they leave |
| `handle.memory_limit`, `commit.source_limit`, `response.unencodable` | Release state or request a smaller batch/result |
| `research.timeout`, `request.resource_limit` | Inspect the trace/workload before changing a budget |
| `internal.exception` | Report a prover defect with its reproducing request |

New embedded OCaml is refused in private/proposed source. Loading existing trusted
project sources can still execute their existing `ML` blocks in isolated
workers with your privileges; select the source root accordingly.
