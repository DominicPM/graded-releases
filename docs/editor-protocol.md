# Integrate an editor

The language server uses LSP over standard input and output, with UTF-16
positions and incremental synchronisation. For editor use, see the
[VS Code guide](editor.md).

## Negotiate before presenting proof evidence

The initialisation response advertises `experimental.gradedProofProtocol: 13`.
Check that version before sending Graded-specific requests. Standard LSP
capabilities include diagnostics, Markdown hover, definition, completion and
resolution, document and workspace symbols, folding, semantic tokens and code
actions.

The executable sets `serverInfo.version` to its build stamp. It also supplies
optional `experimental.gradedRuntime` metadata with its `frontendIdentity`
and `proofCache`. The `proofCache` field gives the active cache root and
is `null` when no cache is open. The server omits the field if the path
contains invalid UTF-8.

Use the server session, URI, source version, generation, proof range and
observation number together to identify a proof snapshot.

## Observe checking progress

| Notification | Payload and interpretation |
| --- | --- |
| `graded/status` | `uri`, `version`, session-wide `generation` and `state` (`pending`, `checking`, `checked`, `failed` or `paused`). Optional fields are `reason`, `queuedBehind`, `discovery` and `imports`. |
| `graded/progress` | `uri`, `version`, `generation` and ordered `commands` entries with `range` and `state`. |
| `graded/theories` | `generation` and changed `theories` entries with `uri`, `state` and the `imports` used in checking. |
| `graded/checks` | `done` and `total` for the current closed-theory queue. |

The `reason` object records special failures. A `kind` of `held` means the
server left the document open without checking it. A `kind` of `crashed`
means an internal error or resource exhaustion stopped the check. The
`message` gives the explanation. A pending document
can give the URI of the document it is waiting for in `queuedBehind`.
The server updates this field when another check starts.

During discovery the server reads and parses imports in parallel. The
`discovery` object reports its progress.

| Field | Meaning |
| --- | --- |
| `discovery.read` | number of theories read, including the current document |
| `discovery.found` | number of theories discovered so far, including those still to read |
| `discovery.latest` | the theory read most recently |

After discovery, `imports` replaces `discovery`. Each status update carries
the latest counts until the check finishes. Once `checked` reaches `total`,
the server can check the document's own commands.

| Field | Meaning |
| --- | --- |
| `imports.checked` | number of imports checked or retrieved from the cache |
| `imports.total` | number of direct and indirect imports |
| `imports.current` | up to three active imports in order of start time, including checks shared with other requests |
| `imports.more` | how many further theories are being checked but not named |

A `checking` document reports its own counts. If an edit preserves the imports,
an earlier check may finish loading them. A `pending` document without
`queuedBehind` can display that check's counts in the meantime.

Command ranges include documentation. The server sends progress updates
for commands, discovery and imports at intervals of at least 100 ms, with
a final update when checking ends. An import failure may appear as a single failed range.

A theory can also be `unchecked` or `outdated`. An outdated theory retains
its previous `verdict` (checked or failed) and, where relevant, the import
that `changed` it. A cached result remains current only while the source is
unchanged and the import results remain compatible. Notifications can
concern closed theories or changes published by other clients.

## Query proof state and mathematical objects

| Request | Purpose |
| --- | --- |
| `graded/goals` | Takes `textDocument` and `position`, with optional `observation`, `generation` and `background`. Returns observations, scope, context and goals. |
| `graded/search` | Finds up to 100 visible facts matching words in `query` or a conclusion `pattern`. Set `compatibleOnly` to filter by the goal's grade allowance, or `namesOnly` to skip statement search. |
| `graded/definition` | Finds locations for a canonical entity `kind` and `name` in a document context. |
| `graded/documentation` | Returns a Markdown signature and documentation, with parsed inline-code spans subject to the limits below. |
| `graded/syntax` | Returns notation, syntax productions, patterns and case analysis active at a position. |

An observation includes `range`, `proofRange`, `phase`, `focused`, `goals` and
structured `context`. The reply records the theorem's final grade in
`theoremGrade` after the proof finishes.

Name search covers all visible names. Statement search stops at a fixed work
limit and reports `complete: false` if it reaches that limit. Check the
hypotheses and grade before applying a result.

The server parses and elaborates terms in inline code spans. The `codeSpans`
array has one entry for each span, with `null` for spans the server cannot
parse or skips. The server considers only the first 64 spans and skips empty
spans, spans longer than 512 bytes and spans that would exceed the total
budget of 4096 bytes.

### Render terms without losing identities

A displayed term/type is `{text, spans}`. Each span has UTF-16 `start`/`end`, a
semantic `token`, and where appropriate a canonical `entity` (`kind`, `name`)
or variable `type`. Spans are ordered and non-overlapping.

A printed type-alias span also carries its substituted `expansion`. Its
entity still names the alias declaration. Navigate by entity because a
printed name can resolve to different declarations in different scopes.

## Handle edits and stale requests

Hover, definition, completion and syntax may use the last checked snapshot while
an edit is in flight. Goals return document state immediately and are empty
until the current version is checked, except for the valid prefix before a failed
command. A request for an older generation fails with `-32801`.

The server waits for a pause of about 300 ms before checking edited text.
Existing diagnostics remain visible until the next result. If the imports
are unchanged, the next check can reuse those loaded by its predecessor.

Some requests replay a proof within a step limit to recover observations.
Cancellation returns `-32800`. A separate OCaml domain handles hover,
definition, completion, code actions, `graded/syntax`, `graded/search` and
`graded/goals` in sequence. Each request uses the document snapshot taken
on arrival. Other requests can finish first, so match replies by request ID.

For search, use the `generation` and `textDocument.version` of the checked
snapshot used to obtain goals. On `-32801`, obtain fresh goals before retrying. Report imported-theory
failures at the import declaration that brought them into the current document.

A document that cannot be checked stays open with an explanatory first-line
diagnostic. Codes include `workspace.name`, `document.size` (over 8 MiB),
`document.encoding`, `document.sync` and `document.open`.

## Control a checking queue

For an open document, send `graded/checking` with its `textDocument` and
`action` set to `pause`, `resume` or `recheck`. The response is `null`. The new state arrives in
`graded/status`.

For closed theories, send `graded/check` with a list of theory `names`.
The response lists the `name` and `message` for each entry in `refused`.
Accepted theories appear as `pending` in `graded/theories` and contribute to
`graded/checks`. If a document is already open, the server uses its current
text and excludes it from the count.

When no open document is waiting, the server starts up to 16 closed theories
in request order. A batch already running can share import checks with
open documents. If an import is missing, the server retries the theories
individually so that one unreadable theory need not prevent the others
from completing.

`graded/checkCancel` returns `null`, withdraws queued checks and stops
the active batch. The server restores the previous states and keeps
successfully checked imports in the cache. After cancellation,
`graded/checks` reports 0/0. A new queue starts a fresh count.

## Interpret hovers and failures

Hover text encodes mathematics as image targets of the form
`graded-math:inline,TEX` or `graded-math:display,TEX`. Declaration links
use `graded:KIND/NAME`. Recognise only these forms when rewriting links.
Never execute arbitrary HTML or commands supplied in hover text.

The server limits messages to 16 MiB in each direction. Parse errors and
invalid requests use the standard JSON-RPC codes.

| Code | Meaning |
| --- | --- |
| `-32002` | The client has yet to initialise the server. |
| `-32801` | The source or proof state has changed. |
| `-32800` | The client cancelled a search or proof query. |
| `-32603` | An internal error occurred. The session remains open. |

Source diagnostics include `fact.unknown`, `proof.unknown_method`,
`locale.unknown`, `proof.missing_qed`, `theory.missing_end`, `extension.warning`,
`internal.exception` and the `documentation.*` and `statement.*` families.

Code actions offer fixes for diagnostics that intersect the requested range.
A failed document can offer a fix for its failure. A checked document can
offer fixes for warnings and hints.

| Diagnostic | Suggested edit |
| --- | --- |
| `statement.excess_grade` | Lower the bound to the grade of the proof. |
| `statement.redundant_grade` | Remove the explicit default bound. |
| `notation.available` | Use the notation in scope. |
| `name.shorter` | Drop unnecessary qualification. |
| `syntax.redundant_parentheses` | Remove parentheses that do not affect parsing. |

The last three diagnostics are hints. After applying a fix, wait for the
server to check the edited document.
