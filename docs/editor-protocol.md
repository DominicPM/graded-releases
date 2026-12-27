# Integrate an editor

The language server uses LSP over standard input and output, with UTF-16
positions and incremental synchronisation. For editor use, see the
[VS Code guide](editor.md).

## Negotiate before presenting proof evidence

The initialisation response advertises `experimental.gradedProofProtocol: 13`.
Check that version before sending Graded-specific requests. Standard LSP
capabilities include diagnostics, Markdown hover, definition, references,
document highlights, rename, completion and resolution, document and
workspace symbols, folding, semantic tokens and code actions.

`graded/ping` takes no parameters and returns `null`. The protocol loop
answers it at once, whatever checks and queries are running, so a client
can send it to tell that the server still answers.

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
| `graded/progress` | `uri`, `version`, `generation` and ordered `commands` entries with `range` and `state` (`pending`, `checking`, `ahead`, `checked` or `failed`). |
| `graded/theories` | `generation` and changed `theories` entries with `uri`, `state` and the `imports` used in checking. |
| `graded/checks` | `done` and `total` for the current closed-theory queue. |

The schema
[`editors/vscode/media/protocol.json`](../editors/vscode/media/protocol.json)
gives the exact shape of each of these payloads and of the `graded/goals`
reply, and lists every checking state. The server's state names are
generated from it, and the tests of the server and of the extension check
their payloads against it.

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

A command is `ahead` while the server checks its proof on another core
before its ordered check reaches it: the server runs the proofs of later
lemmas that cannot depend on the lemmas before them on cores its check
leaves idle. An `ahead` command is no verdict. It becomes `checked` or
`failed` only when the ordered check reaches it, and a proof ahead that
fails leaves its command `pending` until then, so a failure is reported
only by the ordered check. Every diagnostic and result is that of a check
in order. The research server never checks proofs ahead.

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

### Find and rename uses of a declaration

`textDocument/references`, `textDocument/documentHighlight` and
`textDocument/rename` use the occurrences recorded when a theory was checked,
the same data as the published "Used by" lists. They do not match spellings.
Resolved documentation links count as uses. A use written with notation
belongs to the notation, so ask at its literal. A position on a variable
gives an empty reply.

References cover the open documents that have been checked, together with the
declaration itself when `includeDeclaration` is set. The server does not
retain the occurrences of closed theories and so omits their uses. A highlight
has kind 3 (write) at the declaration and 2 (read) elsewhere.

`textDocument/prepareRename` returns the `range` of the name's last component
and its `placeholder`. A rename returns versioned `documentChanges` for the
open documents. It covers constants, types, classes and facts, and rewrites
members of the declaration such as `twice.def`. Prose and unlinked code spans
stay as they are. The server refuses a rename that could change what a theory
means and gives the reason with code `-32803`. In particular, every theory
that imports the declaring one, directly or not, must be open and checked
without errors, unless its file contains none of the names involved.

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
definition, references, highlights, rename, completion, code actions, `graded/syntax`, `graded/search` and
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
| `-32803` | The server cannot carry out a valid request. The message gives the reason. |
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
| `import.unused_alias` | Remove the alias, writing at their shortest the names that used it. |

The last four diagnostics are hints. After applying a fix, wait for the
server to check the edited document.

A checked document also carries `performance.slow_proof` at each declaration
that took at least 5 s to check, and `performance.slow_theory` at the first
line of a theory that is slow as a whole. They are information, or a warning
from 30 s for a declaration, and have no fix: the message says where the time
went, which methods the declaration's proofs called and which automation
engines they entered, and what to do, and a related location marks the
slowest method call.
See [slow declarations and theories](mcp.md#slow-declarations-and-theories).

The server advertises the kinds `quickfix` and `source.fixAll` in
`codeActionProvider.codeActionKinds`. A request whose `context.only` names
other kinds receives no action of the kind it did not name. For a checked
document, `source.fixAll` is a single action whose edit applies the first
suggestion of every warning and hint of the file, so that an editor can run
it on save. A fix that edits another document, or whose edit overlaps that of
a fix already chosen, is left to the individual quick fixes. The server offers
no references, rename or document-highlight requests, because it keeps no index
of where each declaration is used; `textDocument/definition` and `graded/definition`
resolve one name at a time.
