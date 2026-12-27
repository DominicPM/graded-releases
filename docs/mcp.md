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
When the root is a [library](libraries.md) built on others, also give
`--library-path` where its requirements are, unless they lie beside it, were
[fetched](libraries.md#fetch-the-libraries-yours-requires) into it or are on
`GRADED_LIBRARY_PATH`. The session then reads the required libraries'
theories from their roots and changes only its own library's. To move
theories between libraries, start a standalone server
(`--standalone`) with `--writable-library NAME` for each other library the
work changes or creates; see
[Move theories between libraries](#move-theories-between-libraries).
The server reads and writes MCP messages on standard input and output.
It sends diagnostics to standard error and identifies its build during
initialisation. The server accepts `2024-11-05`, `2025-06-18` and
`2025-11-25`, and offers the latest of those versions if the requested
one is unsupported, as `2025-03-26` is, since it requires JSON-RPC batches.
The server's warnings arrive as `notifications/message`; `logging/setLevel`
with a level above `warning` silences them. From `2025-06-18`, a tool result carries
`structuredContent` alongside the JSON text, and each tool declares its
`outputSchema`. Earlier versions receive only the text.

When a language server serves that root, the connection attaches to it and
shares its checked theory authority. Otherwise it tries a shared headless
authority, then runs standalone if neither is available. The bridge only
relays MCP messages by their top-level `id` and `method`. The handshake
compares bridge protocol versions, so the two builds may differ. An authority
of another build than the bridge serves the session's research, but the style,
structure and proof checks of a commit and apply would be its own, so it
refuses `graded_commit` preparations and refreshes and `graded_apply` with
`commit.build_mismatch`. Restart the authority from the agent's build, or start
the bridge with `--allow-build-mismatch` to accept the authority's rules; each
receipt then has `buildMismatch: true` and the bridge's `clientBuild`. The
bridge says which applies on standard error and, once the client has
initialized, in an MCP `notifications/message` of level `warning`. An editor of
another build beside a headless authority of the bridge's own build yields to
that authority.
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
waits at most one second for its cancelled checks, since an editor's language
client kills a server that has not exited soon after it was told to.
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
| `draining` | Whether the pool is draining to compact the heap, starting no check meanwhile |

The pool normally admits one check per core. Under
[memory pressure](#control-memory-and-retained-state) it admits one in total.
When the pressure is a footprint that retains the free space of a passed
peak, which one check at a time never returns, the pool drains instead: it
starts no check until those under way finish, then compacts the heap once no
request is computing, and admits again. A drain that finds some request
computing for ten seconds after its checks finished is given up, and either
way the next waits for the same rest as automatic compaction. The load's
`theoriesDraining` and its advice say when the server is draining.
Discovery normally takes priority over checking. With only one place,
discovery runs when no check is waiting.

A research call awaits every load it starts. The editor awaits the document
in view and checks other documents speculatively. If another document is
being checked, it yields to the visible one and resumes later, retaining
results already published to the cache. Awaited tasks take priority.
Within each priority, loads take turns, each offering its most urgent task.
Turns alone would serve a load with many checks waiting one check a round,
behind every load that arrived meanwhile, so every waiting check also ages:
once as many checks queued after it as the pool admits at once have gone
first, it goes next, the oldest first. So a check waits for the work queued
before it and for no more later tasks than the pool has cores, or than one
under memory pressure.

`theoryLoads` lists active loads and marks each as `awaited` or speculative.
`theoryChecks` identifies the load responsible for each shared check (`by`),
its priority (`awaited`), the number of other loads waiting for it
(`awaitedBy`) and the number of commands checked (`commands`). When a
command is in progress, `line` gives its zero-based starting line and
`command` shows a short excerpt. A job's `progress` lists, for each theory
checking or surveying, the `warnings` its check has given so far. A
`term.hidden_constant` warning, a name read as a variable where a constant
that no import makes visible was meant, comes first. Such a statement is
more general than intended, so its proof can search for minutes before it
fails, and the warning is reported as soon as the name is read. A call
stopped by its limit or cancelled lists the same warnings in its error.
A tool result's `load` includes `theoriesChecking` and `theoriesDiscovering`.

During discovery, `activity` is `discovering`. The `discovery` object gives
the number of theories `found` and `read` and identifies the `latest` read.
After discovery, compare `checkedTheories` with `closureTheories` for
progress. `failedTheories` names the theories that failed their own checks.

### Upgrades, restarts and reconnection

A bridge never waits for its client to read: it queues its output, up to 64 MiB,
and writes it from a domain of its own, so that a client slow to read cannot make
the shared authority drop the connection. A client that stops reading altogether
ends its own session, visibly. When the shared authority is lost, the bridge sends
the client an MCP `notifications/message` of level `warning` saying that the
handles the authority issued are gone and must be reopened. Whatever serves the
session next, another language server or a standalone service, a later call
naming one of those handles is refused by the bridge with `handle.lost`, naming
the lost handles it gave and why the authority was lost, rather than relayed to
a server that never issued them. An authority's accepting handshake says what
text its handles contain, which is how the bridge recognises them.

When an authority accepts a session that carried on in a standalone service,
the standalone service's handles stay usable, served where they were issued.
They keep that service, and its memory, alive: the bridge says so on standard
error and in a `warning` message. Save a branch you want to keep with
`graded_manage checkpoint`, restore it on the authority, and release the
standalone handles with `graded_manage release`. Once it holds no handles and
runs no call, the standalone service is closed before the bridge routes the
next message.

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
answered with a `research.authority_lost` failure saying its outcome is unknown
and why the connection ended; an authority that stops in an orderly way, as a
language server does when the editor restarts it, answers the calls it cancels
with the same code; other unanswered requests are served again by the standalone service,
or refused in shared-only mode. Before creating a standalone service, a bridge
whose session has had an authority waits up to five seconds for one to accept
it again, so an editor restart normally keeps the session on the shared
engine. `initialize`, `ping` and notifications never create a standalone
service. A request that a standalone service cannot serve, for instance
because it cannot be started, is answered with its failure and the session
carries on. Every request the bridge refuses itself has the stable `code` and
`retryable` of a tool's failure: a tool call receives a failed tool result, and
any other request a JSON-RPC error whose `data` holds the failure. Shared-only
mode without an authority refuses with `research.unavailable` and a full
attachment queue with `capacity`, both retryable. These failures carry no
`load`, since no authority measured one.

## Reuse checked imports

By default, the MCP server, editor and HTML publisher share
`_build/cache/graded/proofs/images`. The server can install an eligible
import as a whole when the key and front-end identity match. This skips
elaboration as well as proof tactics. Otherwise it can elaborate the
commands and try stored theorems against the new obligations. Missing or
rejected proofs run from source. Both forms of reuse depend on the
original check and the integrity of the store. A theory whose import
changed its interface misses its own image, and is offered the stored
theorems of the latest image of the same source instead, each certified
against its obligation again ([proof pointers](checking.md#trusted-theory-images)).

For a headless authority, launch from the repository root with:

```sh
graded_mcp --serve --root "$PWD/src/mathematics" --jobs 4 --memory-limit 4096
```

Add `--artefacts off` to read and write no theory images, `--artefacts verify`
to read none and check every proof from source, or `--artefact-cache DIRECTORY`
to choose another store.

A server whose root holds a library can start from the signed packs of the
libraries it requires: give `--remote-cache URL`, or set
`GRADED_REMOTE_CACHE` in its environment, with the builder's key trusted
as for shared stores. The server fetches those packs once, when it starts,
before it answers, and reads them like its own; the root's own library,
which you edit, is never fetched. No server reads a remote cache unless
one is configured. `graded_status.artefacts.remote` lists what each fetch
came to ([remote caches](checking.md#remote-caches)).

The `--require-shared` client command stays the same. When clients attach to an
editor instead, configure `graded.artefacts` and `graded.artefactCache` in VS Code
and restart that language server; flags on the stdio bridge do not override the
owning editor or headless authority. The [editor guide](editor.md#configure-the-language-server-and-editor)
shows the matching settings. Use `graded_status.artefacts` to confirm that the
actual authority reports `mode` `cache`, rather than assuming a client flag took
effect. Look at `installed` for whole theories, `fromImage` for theories
checked using stored proofs throughout, `partial` for mixed checks and
`fromSource` for source checks. `sourceProofsExecuted` becomes false after
any whole installation or accepted stored proof. Each entry of `packs` names
a library whose [pack](checking.md#packs) the server read, with the
library's [interface digest](checking.md#a-librarys-interface-digest) under
`interface`.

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

### Tell a verdict from an unfinished search

Every research call checks what it was asked to before it answers, one
step after another, and every result it returns is final: nothing it
started is still running when it answers, and a later call never changes
an earlier result. Research checks never fork proofs across domains, as
`graded_cli check --fork-proofs` and the language server's checks of open
documents do ([concurrency](checking.md#understand-reuse-and-concurrency)),
so no result stands for a proof still running. A theory the editor checked
with forked proofs, and research then reads, is the theory an ordered check
gives. A branch's `status` is `proved` once kernel
reconstruction and finalisation succeeded, or `open` when the step ran to
its end and left `goalCount` goals. A call that does not succeed fails with
a `code` and an `outcome`, which says whether the failure is a verdict:

| `outcome` | Meaning | Typical codes |
| --- | --- | --- |
| `failed` | Checking ran to its end and decided that the input fails: a verdict | `proof.failed`, a source diagnostic, `commit.breaks`, `commit.errors` |
| `exhausted` | A step, work, size, stack or memory budget ran out before checking decided: no verdict | `proof.resource`, `declaration.resource`, `request.resource_limit`, `resource.memory_exhausted` |
| `timeout` | The call's `seconds` ran out, while it ran or waited for a place: no verdict | `research.timeout` |
| `cancelled` | The call was cancelled, or its server stopped or was lost, before it ended: no verdict | `research.cancelled`, `research.authority_lost` |
| `defect` | A fault of Graded, not of the input | `internal.exception` |
| `refused` | The call did not run as asked; the work it names was not attempted | `argument.invalid`, `handle.unknown`, `capacity.saturated` |

So a method that does not prove its goal fails as `proof.failed`, `failed`;
one that spends its `maxSteps` as `proof.resource`, `exhausted`; and one that
does not terminate as `research.timeout`, `timeout`, whose error names what
was running when the limit stopped it. It also says how long the call waited
for a place, how long its theories were queued for a free processor, with the
theory that queued longest, how long other work (the theory lock, another
load's check) blocked it, and what it was still waiting for. A diagnostic of a budget that ran out
also carries `exhausted: true`, among an edit's `errors` too, where an
importer that runs out of its step allowance under the edit breaks it as
surely as one that fails. In each case the input branch is unchanged and
remains available. A submitted job is `running` until it is `completed`,
`failed` or `cancelled`, and its `state` says whether it is still `queued`;
a finished job's `failure` carries the same `outcome`.

Contexts can instead name a theory, import several owners or resume a checked
source position, one of these at a time: the schema states that at most one
of `theory`, `imports`, `context` and `uri` is given, and a call naming two is
refused for the conflict before anything else. For a source position, give
`uri`, `line` and `character`; the schema states that the position is
required with `uri`. `version` is optional and by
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
3. Apply the returned token with `graded_apply` and a stable `idempotencyKey`
   unique to this piece of work (see [Idempotency keys](#idempotency-keys)).
4. Inspect the per-file application receipt. A Git commit and final integration
   validation are later repository gates.

The preparation and application receipts identify the serving `build`,
the kernel (`trustedIdentity`) and the front end (`frontendIdentity`).
Compare them with `graded_status` if the server has since restarted.
`buildMismatch` is true only when an attached bridge of another build
accepted the authority's rules, as described under
[Start one research session](#start-one-research-session), and `clientBuild`
then names the bridge's build.

Receipts list up to 20 hints per file in `hints`. Batch receipts divide a
total allowance of 160 detailed hints among their files. By default, with
`hints: "changed"`, a receipt from `graded_commit` or `graded_apply` leaves
out of that list the advice that lies wholly on lines the edit carried over
unchanged, as a line comparison of the file before and after the edit finds
them, and counts it by code in `preexistingHintCounts`, so that a small edit
to a file with much earlier advice reports only what it touched. Every hint
on a line the edit added or rewrote, every `performance.slow_proof` and
`performance.slow_theory` hint and all `style.advice`, which is only ever
what the edit introduces, are still listed, and so is every hint of a new
file. Diagnostics, `warnings` and `slow` are always reported in full. Pass
`hints: "all"` to list every hint, up to the same bound. `hintCounts` gives
the full totals by code and `hintsTruncated` marks omitted detail. To read
all hints for one file, call `graded_commit` with `action: "hints"` and its
file edit token. Pass the returned `nextHintOffset` as `hintOffset` until it
is null; `hintLimit` raises a page to at most 500 hints. To correct every
hint of one kind at once, pass its code as `hintCode`: the reply lists only
those hints, and `fixEdits` holds the first suggested fix of every one of
them, not only those on the page, as one set of `range` and `newText` edits
per file, ordered by position. A fix is taken whole, so `fixesSkipped` counts
the fixes left out for overlapping an earlier one; apply the set and prepare
again for those. Hints do not prevent an edit. A suggested fix includes a title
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
| `name.shorter` | A shorter name resolves to the same constant or cites the same fact |
| `import.unused_alias` | Nothing uses an import's alias, or nothing would once the names written with it are written at their shortest |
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
edit and costs no further measurement. A full collection or compaction of
the heap stops every domain of the process until it ends, and takes seconds
for a large heap, whatever started it, such as another load in the same
server: the time it took is left out of every command and call it
interrupted, so that it is not reported as a slow declaration.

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
| `methods` | For a declaration, the proof methods its proofs called and the engines they entered, sorted, as [theory images](checking.md#trusted-theory-images) record them |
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
Once all of an application's files are written and removed, each directory
that removing a move source or deleted file left without any entry is removed
too, walking upwards to the first directory that still holds something,
dotfiles included. A walk never removes the theory root or any
library's root, anything above the root of the written
library that holds the file, or anything in a library that is read but not
written here; the receipt lists the removed directories' URIs in
`removedDirectories`.
A symbolic link to a theory file is written through, so that its target
takes the text and the link remains, but it is never deleted or moved through
its theory: a `delete` or `moveFrom` naming the link is refused as
`argument.invalid`, and names the file it links to instead. A theory read
through a link, to a file or to a directory, is the same file under another
name: an edit to the file rechecks the theories loaded from it under each of
its names and the importers of every one of them.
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

### Move theories between libraries

A session started with `--standalone --writable-library NAME`, once for
each library besides the root's own, reads every library on the library
path and writes the root's library and those named. A named library need
not exist yet: a batch may create it beneath a directory of the library
path. Only the process serving research takes the option, so give
`--standalone` (or `--serve` for a shared authority).

Such a batch combines three kinds of member, which its receipt names in
each member's `kind`:

- `manifest`: the text of a library's `library.json`, changed or created,
  with no `moveFrom`. The batch's manifests are resolved together, as the
  library path would resolve them, before any theory is read: a manifest
  of a library the session does not write, a new library outside a
  directory of the library path, a missing requirement, a cycle or a
  namespace owned twice refuses the batch as `commit.structure`.
- `relocation`: a theory moved unchanged, given by its destination `uri`
  and `moveFrom` alone, with no `text`, `textFile` or `replacements`. Its
  name stays the same, and its destination is the file that name gives
  beneath the root of the library owning it once the manifests apply.
- `theory`: an ordinary edit, such as a directory umbrella that stops
  exporting the moved theories.

The batch is refused as `commit.structure` unless it leaves the libraries
consistent: every theory whose library changes is relocated in the same
batch; every import of a relocated or edited theory, of an unchanged
theory importing a relocated one, and of every theory of a library whose
manifest changes, the implicit prelude among them, is one its library
admits; every library a manifest creates or changes passes the whole
structural audit of [library wiring](libraries.md#keep-the-manifest-in-step-with-the-sources); and
each touched theory keeps its directory owners complete in the library that
owns it before and after the batch. The message lists each defect, up to
60 of them.

A relocated theory is not checked again: a theory's check, and its image,
depend on its name, its text and its imports, never its path, so moving it
unchanged keeps both. Its receipt is `importable` with no dependants
checked, and its text does not count against the batch's 64 MiB source
allowance, since only its digest is sent and compared. Its importers are
checked as usual when the batch edits them, and the batch's ordinary edits
are checked from source. Preparation loads theories under the libraries as
they stand: an ordinary edit that imports a theory only admitted once the
batch's manifests apply is refused, and lands in a later batch.

Applying the batch writes the manifests, installs each relocated theory in
its new root, creating the root and its directories, and removes each move
source, leaving any directory it empties. While it applies, the session
takes the libraries the batch proposed; afterwards it reads them again from
disk, so that later preparations, contexts and checks see the new layout.
An application refused part-way leaves the files it has written and resumes
under the same idempotency key, as any batch does.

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
A failure that a file has at several commands with one message appears
once, with `count` and the other places in `alsoAt`; the files blocked
beneath one failed import share one entry, with `count` and `alsoTheories`.
Documentation warnings with one message in several theories are told alike.
A `commit.errors` or `commit.documentation` failure carries each diagnostic
once, in `errors`, and has no `diagnostic` repeating the first.

Application is atomic for each file. If a later file fails, earlier
files may already have changed. The call then returns `commit.refused`.
Its `errors` gives each file's receipt, with status `applied`, `refused`
or `prepared`. The error text names the files already changed. Inspect
each receipt before retrying. Applying the same token again guards only
the files it still changes. Application creates missing directories beneath
the theory root, and a move or deletion synchronises the directory it changed.

### Idempotency keys

An idempotency key names one application for the whole workspace, not for a
connection or a session. Its record lives in the root's `.graded/commits`
directory, which every authority, bridge, process and connection serving that
root shares, and it outlives the server. Two agents sharing a root therefore
share one space of keys: build each key from something unique to the work,
such as the agent's name and the change it makes, and never reuse one for
different work. A key is any non-empty string.

A key is bound to a token when the application records its intent, just
before it changes the first file. An attempt that changes nothing, such as
one refused before writing, leaves the key free. Once bound:

- the same token under the same key replays the recorded outcome, from any
  connection to the root, even after the token's handle was released or the
  server restarted; while the token is live, a partial application resumes
  and a refusal is retried;
- another token under the same key is refused with `commit.key_conflict`;
- the same live token under another key is refused with
  `commit.key_conflict` once it has been applied.

A record is kept for thirty days after the application last wrote it, and a
key older than that is answered as one never used. A replay returns the
recorded files and whether each is unchanged since; it neither rechecks nor
writes source, so read the files again before building on a replay.

Before changing any file, an application records its intent: the digest
of each file's text before and after, or that it is absent. A server
stopped during the application leaves that intent `in_progress`, and
replaying its key reads the files to learn how far it went. If every file
holds its intended text, the application is recorded and replayed as
`applied`; if some do and the rest still hold their old text, as `partial`,
listing each file's status, `applied` or `not_applied`; and if none
changed, the key is free and the token is unknown, as for an application
that changed nothing. A file holding neither text, because something else
changed it since or because it is not a regular file, is `unknown`, and the
replay fails with `commit.indeterminate`, listing the files. Applying again
cannot settle that: read the files, prepare the intended edit again and
apply it under a new key.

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
created ones. The grace period is the configured one, set by
`--research-grace SECONDS` of `graded_mcp` or `graded_lsp` and two seconds by default,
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
(`explicit` or `disabled`; there is no budget unless one is asked for). Compare `footprintBytes` with `physicalBytes`
and `availableBytes` for the host. Unavailable measurements are `null`.
Only a full collection confirming that live data has reached the threshold
sets `memory.pressure`. A large footprint alone cannot set it.

To take a fresh sample, call `graded_manage` with `action: "collect"`.
It tries to trim caches before compacting the heap, even without a budget.
Its `compaction` is `compacted` when the heap was compacted, `draining` when
other work was computing and the footprint retains a passed peak, so that the
heap is compacted at the first moment no request computes, the theory pool
draining for it if checks are queued, and `busy` otherwise.
The `cacheTrim` result reports `status` (`trimmed` or `busy`) and counts
for removed `hot`, `proposals` and `failures` roots. It clears cached fact
renderings even when the server is busy and reports the count in
`renderings`. Live handles keep their proof graphs and declaration
identities. Compare samples with the same handles open.

`theoryCache.withResults` counts the warm theories that keep their commands'
results: at most the 16 most recently asked about, such as a captured
position or an editor's document. Every other warm theory, including each
import of a check and the theory a context opens, keeps only what importers
read of it. Asking about such a theory's commands checks that one theory
again, under the identity its importers hold. That check starts from the
join of the theory's imports that the importers' theory was checked over,
so the two hold apart only the theory's own declarations, which the
importers need and the check's results reach afresh. A warm theory checked over an
import that has since changed is dropped, since no load can take it again.

| Allowance | Policy |
| --- | --- |
| Estimated occupied major data | `--memory-limit`, else `GRADED_MEMORY_LIMIT_MB`, else none; a budget asked for stops work when reached, as it does at a footprint of twice the budget or 80% of physical memory; `0` sets none; editor setting `graded.memoryLimit` controls an attached authority |
| Admission pressure | At 75% of the configured budget the pool allows one theory check and one image encoder at a time. After confirmation by a full collection, new bounded research calls are refused. Running work checks the full budget cooperatively |
| Between calls | About every ten seconds, whether or not anyone calls, the language server, a shared headless authority or a bridge serving research alone looks after its memory. While the host has less than 20% of its memory available, its swap use grows by 64 MiB, or under the pressures below, it drops rendered proof states and a quarter of the warm theories at most once a minute, compacting the heap when the host is short. After five minutes with no work it compacts the heap once, keeping the warm theories |
| Process footprint | At 45% of physical memory, calls trim caches, lower the GC space overhead to 40 and may compact the heap. If the host has at least 20% of its memory available and the last live heap alone exceeded the 85% backstop, automatic compaction is skipped. At 85% footprint, the pool admits one check at a time, or drains and compacts if the footprint retains a passed peak |
| Retained free space | The runtime keeps the pools that collections release, and those a few survivors keep, mapped until a compaction; `majorHeapBytes` leaves the released ones out. Whatever the host's share, a footprint of three times the live data the latest major collection found, and 512 MiB more, is compacted at the next call or round of looking after memory, with the same rest as above, so that the footprint returns near the live data soon after the check or load that needed a peak |
| Host pressure | The pool also admits one check at a time when available host memory falls below 20%, or when a full collection confirms that live data plus the runtime's free space allowance would occupy 70% of physical memory. When a full collection confirms that live data has reached that limit, every warm theory is dropped at once, leaving only what handles and running work hold |
| Load admission | Once a load has found its closure, and before it checks any theory, it estimates what checking the theories it cannot take warm will hold, at 64 bytes for each byte of their source. It starts only while live data can grow by that much without reaching the host or budget pressure above, or once no load started before it is still running, so that the oldest load always goes on and the others queue |
| Warm theories | Up to 40% of physical memory by their estimates (32 bytes for each byte of source in importer form, 64 with command results), and at most 65,536 theories; beyond either, the least recently used that no warm theory imports goes |
| Retained source and payloads | 128 MiB per connection, 512 MiB per authority. Shared snapshots and shared theory contexts count once. Each branch pays for its text, trace, profile and proof state |
| Handles | At most 2048 per connection, of which at most 128 contexts, independently of bytes |
| Completed job result | At most 1 MiB encoded; resident JSON constructors, strings and lists are separately charged before publication, beyond the job's initial 1 MiB reservation |
| Proposed source/batch text | 8 MiB per source; 64 MiB for original/proposed/move-source texts in one batch, not counting theories relocated unchanged to another library |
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
against physical memory until compaction releases it. `graded_manage collect` reports the
`footprintBytes` after its compaction beside the heap and live data.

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

A failed tool result gives a stable `code`, its `outcome` (see
[Tell a verdict from an unfinished search](#tell-a-verdict-from-an-unfinished-search)),
error text in `error`, usage and load. It can also give a located
`diagnostic` or several `errors`. Use `outcome` to tell a verdict from work
that did not finish, and `code` to decide how to handle a failure. The `retryable` flag
indicates whether a later attempt may succeed.

| Family | Typical action |
| --- | --- |
| `argument.invalid`, `handle.kind` | Correct the request: an unknown argument's error lists the tool's accepted arguments and suggests those spelt nearest it, and a job's arguments are checked when it is submitted, their errors located under `arguments` |
| `handle.unknown`, `context.stale`, `source.version` | Reopen state against the current session/source |
| `handle.lost` | The shared authority that issued the named handles was lost, as when the editor restarted its language server: reopen them, restore a checkpoint or submit the job again; not retryable |
| `branch.open`, `proof.failed` | Inspect and complete the mathematical proof |
| `commit.destination_changed`, `commit.dependency_changed` | Reconcile source and reprepare |
| `commit.indeterminate` | An application of this token ended without a recorded outcome, as when the server stopped during it, and a listed file holds neither its old nor its intended text: read the files marked `unknown`, prepare the intended edit again and apply it under a new key; not retryable |
| `commit.unsaved`, `commit.editor` | Resolve the editor/source guard |
| `commit.read_only` | Change a required library's theory from a session whose root is that library, or one that names it with `--writable-library`, or name a new theory in a namespace your library owns |
| `commit.build_mismatch` | Restart the authority from the agent's build, or start the bridge with `--allow-build-mismatch` to accept the authority's rules |
| `commit.breaks`, `commit.errors`, `commit.importers`, `commit.links` | Repair the coherent changed/importer set, with every link to a removed theory |
| `commit.structure` | Add, remove or reorder the directory owners' public imports the message lists, in the same batch, or follow the placement and naming convention it names; for a batch changing libraries, relocate every theory the message lists, or correct the manifests or imports it names |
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
| `research.authority_lost` | The shared authority went away or stopped before answering: its handles are gone; check what the call would have changed, and apply a token again with the same idempotency key, which replays or resumes it |
| `resource.memory_exhausted`, `resource.memory_pressure`, `resource.stack_exhausted` | Retry once other work has finished, or ask for less in one call |
| `operation.failed`, `workspace.io` | Read the error text: a refusal no other code describes, or a file-system fault |

Each `code` is the text of one `Tool_failure.Code` constructor, or the
code of a source diagnostic, such as `parse.input`, that a located failure
carries.

New embedded OCaml is refused in private/proposed source. Loading existing trusted
project sources can still execute their existing `ML` blocks in isolated
workers with your privileges; select the source root accordingly.
