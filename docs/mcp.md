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
compares bridge protocol versions, so the two builds may differ. An authority
of another build than the bridge serves the session by its own rules, and the
style, structure and proof checks of a commit and apply are its; the bridge
says so on standard error and, once the client has initialized, in an MCP
`notifications/message` of level `warning`. An editor of another build beside a
headless authority of the bridge's own build yields to that authority.
`--require-build-match` refuses an authority of another build for good, as one
of another bridge protocol is refused, so that the session uses another
authority or, unless `--require-shared` is given, a standalone service. After
listing the tools, a session that moves to another authority or to a
standalone service receives `notifications/tools/list_changed`. List the
tools again when you receive it.
An attached client uses the authority's settings. Bridge flags such as
`--jobs`, `--memory-limit` and worker settings apply to standalone execution.
`--standalone` opts out of attachment.

The transport is a Unix-domain socket in `graded-<uid>/` beneath
`$XDG_RUNTIME_DIR`, else `$TMPDIR`, else `/tmp`. The first of these is used
only if the socket names fit beneath it within the operating system's limit of
about 100 bytes for a socket path (a macOS `TMPDIR` usually does not, so that
`/tmp` serves). The directory must be owned by the current user and closed to
everyone else, with the socket itself readable and writable by its owner only.
Only that user's processes can attach. The editor, the headless authority and
the bridge find each other only if they see the same environment, so start them
from one session.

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
The first signal begins an orderly stop, which cancels every call and job and waits
for each connection for up to 45 seconds (a call that has not stopped then is
reported and left to end on its own); a second signal, or an orderly stop that
takes longer than 120 seconds, exits at once. A language server's shutdown
likewise waits at most 30 seconds for its cancelled checks.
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

Use `graded_status` to see, under `typicalSeconds`, how long each tool's
recent operations took. A `graded_commit` that typically takes long is
preparing theories with slow declarations; the `slow` list of its receipts
names them and says what to do (see
[slow declarations and theories](#slow-declarations-and-theories)).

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

A bridge never waits for its client to read: it queues its output, up to 64 MiB,
and writes it from a domain of its own, so that a client slow to read cannot make
the shared authority drop the connection. A client that stops reading altogether
ends its own session, visibly. When the shared authority is lost and the session
carries on in a standalone service, the bridge also sends the client an MCP
`notifications/message` of level `warning` saying that the handles the authority
issued are gone and must be reopened.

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
source position. For the last, give `uri`, `line` and `character`; the schema
states that the position is required with `uri`. `version` is optional and by
default the current version, as the editor numbers it, which is 0 for a file
no editor has open. A `version` that is not the current one, older or newer,
refuses the capture as `source.version`, naming the current version. Keep imports narrow enough to reveal the interfaces the proof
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
and `files`, each naming once the `uri` or `argument` it edits, with `edits`
giving the `range` and exact `newText` of each change there.

A failed proof's `goals` show at most 50 variables and 50 assumptions each,
those introduced last, with `omittedVariables` or `omittedAssumptions` counting
the rest; `graded_inspect` on the branch lists them all. A result beyond the
transport's limit of about 5 MiB is sent with its longest strings cut to 64, 8
or 1 KiB and its longest arrays cut to 2000, 200 or 20 elements, whichever is
the least cutting that fits, and a `truncated` array naming each cut field and
how much of it was omitted. Only a result no cutting can fit is replaced by a
`response.unencodable` failure; for `graded_apply` that failure says the files
were applied, and applying the same token with the same idempotency key replays
the record of the application. A job's result is cut the same way to fit its
1 MiB allowance.

| Hint | What to review |
| --- | --- |
| `notation.available` | A constant, partial notation or lambda could use fuller notation or an operator section |
| `name.shorter` | A shorter name resolves to the same constant |
| `syntax.redundant_parentheses` | Removing grouping leaves the meaning unchanged |
| `proof.unreached_method` | The first alternative always succeeded, so the second never ran |
| `statement.unused_premise` | The proof never used a premise |
| `style.advice` | A long line, fact list, method script or proof, or deeply nested reasoning |
| `performance.slow_proof` | A declaration took at least 5 s to check; the hint says where the time went and what to do |
| `performance.slow_theory` | The theory takes a minute or has five slow declarations; the hint lists its sections with their seconds |

Style advice covers lines over 120 characters, steps citing more than eight
facts, methods given more than ten facts, scripts of four or more methods,
three levels of `[OF]`, proofs longer than 150 lines and six levels of
structured blocks.

### Slow declarations and theories

Checking times every command and the method calls inside its proofs. A
prepare reports what that measured as slow, as advice that never refuses an
edit and costs no further measurement.

Each file's receipt, each member of a batch and the top level of a batch
carry `slow`, a compact list, so that the advice is seen without paging the
hints. A `performance.slow_proof` hint, at the declaration's first line,
accompanies each declaration entry, and a `performance.slow_theory` hint, at
the theory's first line, accompanies a theory entry. They are listed before
other hints, so the listing's bound never drops them, and `hintCounts`
counts them. A declaration is `slow` from 5 s and `verySlow` from 30 s,
shown as information and as a warning. The theory is reported when its
declarations take 60 s together, or five of them are slow.

| Entry field | Meaning |
| --- | --- |
| `theory`, `uri`, `kind` | The file, and `declaration` or `theory` |
| `line`, `declaration` | The first line, from one, and its text; null for the theory |
| `seconds`, `share`, `severity` | Time taken, its share of the theory's total, and `slow` or `verySlow` |
| `advice` | The remedy chosen from the measurements, below |
| `method`, `methodLine`, `methodSeconds`, `steps`, `stepBudget` | The slowest method call of a declaration, its time, and the search steps it charged against its budget; `method` is null when no call was measured |
| `slowDeclarations`, `sections` | For a theory, how many declarations were slow, and each section as `{title, firstLine, lastLine, seconds}` |

| `advice` | Evidence | What to do |
| --- | --- | --- |
| `closing_call` | One method call took at least 70% of the declaration's time | Split the goal around that call with `consider`, `obtain` or `have`, so each step searches a small space; cite the facts a step needs rather than leaving the method to search; or prove helper lemmas. Repeat the step in `graded_experiment` with `trace: true` to see where the search goes |
| `spread` | No call dominates, and method calls account for over 30% | Extract the slowest steps, named with their lines, into helper lemmas |
| `outside_methods` | Method calls account for under 30% | The time went into reading the statement, a definition package or reconstruction: state less per declaration |
| `split_theory` | The theory takes 60 s, or has five slow declarations | Split along the listed sections into theories of a subject directory with an umbrella theory, as the [library style guide](library/style.md) requires; a theory without headings first needs `section` headings |

A call that used half of its step budget says so, with the steps used and the
budget. Raising the limit does not repair that: the next larger goal fails
with `proof.resource`, whose message points to a traced experiment. A call
that reaches the call's `seconds` fails with `research.timeout`, and for
`graded_commit`, `graded_apply` and `graded_context` the failure advises
submitting a job with more seconds and reading `slow`.

The limits are read from the process environment each time a check is
reported: `GRADED_SLOW_PROOF_WARN_SECONDS`, `GRADED_SLOW_PROOF_STRONG_SECONDS`,
`GRADED_SLOW_THEORY_SECONDS` and `GRADED_SLOW_THEORY_DECLARATIONS`. A value
that is not a positive number is ignored. A declaration of the file's
unchanged prefix, which a check reuses rather than runs, is reported with
the time of the check that ran it; a command a theory image supplied has no
measurement and says nothing. The editor shows the same hints for the
document in view.

Nothing except `graded_apply` writes the `.grd` source. Proposals accept complete
text, a validated temporary `textFile`, or sequential replacements whose `old`
text must occur exactly once. A `textFile` must be an owned regular file under
the system temporary directory, outside the theory root; application verifies
that its content still matches preparation, and refuses with
`commit.text_file_changed` once it does not. An edit can also specify a guarded `moveFrom` or
an explicit deletion. Move sources and destinations must not overlap or form
chains; replacing an existing destination requires its base digest.
A symbolic link to a theory file is written through, so that its target
takes the text and the link remains, but it is never deleted or moved through
its theory: a `delete` or `moveFrom` naming the link is refused as
`argument.invalid`, and names the file it links to instead.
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
A record an interrupted server left `in_progress` may describe a partly
finished application. Replaying its key returns the retryable failure
`commit.indeterminate`, listing the files, rather than a success: read the
files, prepare the intended edit again and apply it under a new key.
Application creates missing directories beneath the theory root, and a move
or deletion synchronises the directory it changed.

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
target tool and its arguments. Poll the returned job with `waitSeconds`, which
waits up to that many seconds (at most 600) for the job to finish, however
the poll's own `seconds` is set: a poll is not a bounded operation, and only the
client's cancellation ends its wait early.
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
| Queued protocol output | 64 MiB per connection (and per stdio bridge) for a client that has stopped reading, and 256 MiB across the process's connections; a connection that passes either is shut down, its outstanding responses dropped, and one line on standard error says why |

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
| `commit.indeterminate` | An application of this token ended without a recorded outcome, as when the server stopped during it: read the listed files, prepare the intended edit again and apply it under a new key |
| `commit.unsaved`, `commit.editor` | Resolve the editor/source guard |
| `commit.breaks`, `commit.errors`, `commit.importers`, `commit.links` | Repair the coherent changed/importer set, with every link to a removed theory |
| `commit.structure` | Add, remove or reorder the directory owners' public imports the message lists, in the same batch, or follow the placement and naming convention it names |
| `commit.documentation` | Correct the documentation reference or prose each warning locates |
| `commit.style` | Apply the refusal's replacements after the edit's own, and correct the findings they leave |
| `handle.memory_limit`, `commit.source_limit`, `response.unencodable` | Release state or request a smaller batch/result |
| `research.timeout`, `request.resource_limit` | Inspect the trace/workload before changing a budget |
| `internal.exception` | Report a prover defect with its reproducing request |
| `handle.in_use`, `handle.limit`, `job.running` | Release the containing batch, or other handles, or cancel and poll the running job first |
| `branch.proved`, `branch.foreign` | Formulate another goal in the result context, or use a helper whose declarations the destination sees |
| `source.unavailable`, `source.context_unavailable` | Make the named source readable, or open the context where it is |
| `commit.key_conflict`, `commit.applied`, `commit.batch` | Use a new idempotency key for different work; a token applied in whole or part is replayed, not refreshed; apply a batch by its own token |
| `commit.source_changed`, `commit.text_file`, `commit.replacement`, `commit.source_encoding` | Reprepare with the file's current content, a text file that satisfies the rules above, replacements whose `old` text occurs exactly once, or valid UTF-8 |
| `commit.embedded_ml`, `commit.import_index`, `commit.record_too_large` | Remove new embedded OCaml, retry once the file the import index read is stable, or apply fewer files in one call |
| `checkpoint.format`, `checkpoint.unresumable` | Take a new checkpoint with this server |
| `job.limit`, `job.no_profile`, `capacity`, `capacity.saturated` | Wait for jobs to finish, submit with `theoryProfile`, or retry after `retryAfterSeconds` |
| `research.unavailable`, `research.aborted`, `research.cancelled` | The operation did not run to an end: retry, or ask again when the server is ready |
| `resource.memory_exhausted`, `resource.memory_pressure`, `resource.stack_exhausted` | Retry once other work has finished, or ask for less in one call |
| `operation.failed`, `workspace.io` | Read the error text: a refusal no other code describes, or a file-system fault |

Each `code` is the text of one `Tool_failure.Code` constructor, or the
code of a source diagnostic, such as `parse.input`, that a located failure
carries.

New embedded OCaml is refused in private/proposed source. Loading existing trusted
project sources can still execute their existing `ML` blocks in isolated
workers with your privileges; select the source root accordingly.
