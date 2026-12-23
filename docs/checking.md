# Check and audit a theory

The command-line interface (CLI) checks a theory and its imports. It reports
which theories passed, which failed and which depended on a failed theory.
This chapter explains how to interpret those results and when Graded can
reuse earlier checks. Repository proof work uses the [MCP workflow](../AGENTS.md#checked-mathematics-workflow);
the commands here also serve independent projects and tool integration.

## Check a named source closure

```sh
graded_cli check --root my-theories Example
```

`Example` names `my-theories/Example.grd`. If you name several theories,
Graded loads their common imports once. Use `graded_cli COMMAND --help` to
list a command's options.

| Option | Meaning |
| --- | --- |
| `--root DIR` | Theory source root; defaults to the current directory |
| `--jobs N` | Maximum number of theories checked at once. The default is the core count, capped by a positive `GRADED_CORES` setting |
| `--require-documentation` | Fail on undocumented declarations not covered by a permitted generated-source exemption |
| `--format text\|json` | Print the result as text (default) or as one JSON document; see below |
| `--memory-limit MIB` | Limit live data in the major heap. Defaults to `GRADED_MEMORY_LIMIT_MB` if set. Zero disables the limit |
| `--ml-sdk DIR` | SDK build directory for existing embedded-OCaml declarations |
| `--ocamlc PROGRAM` | Worker compiler override; normally the SDK records it |
| `--ml-timeout SECONDS` | Compilation and worker-call deadline, default 30 seconds |

Installed tools need an explicit SDK path for embedded OCaml; local builds find
`_build/default/src` beside the executable. Existing `ML` initialisers run with
your privileges. The [OCaml chapter](embedding.md) explains isolation and what
the host kernel checks.

## Read the result as a dependency report

A failed theory blocks its importers, while independent theories continue. The
summary distinguishes checked theories, their theorem results, independent
failures and blocked theories. Diagnostics refer to the source version that Graded checked.

| Exit status | Interpretation |
| --- | --- |
|0|The requested check succeeded|
|1|Source failure, required-documentation failure or another ordinary command refusal|
|2|Invalid command usage|
|3|An internal checking defect; report the diagnostic and reproduction|
|4|A resource was exhausted: a search budget, the stack or memory; the message names it|
|130|The run was interrupted or cancelled|

CLI source diagnostics include root-relative frames. A `NO_COLOR` set to any
non-empty value disables terminal colour, and `CLICOLOR_FORCE=1` enables it for
redirected output. A `NO_COLOR` set to the empty string has no effect.

For a program to read, run `graded_cli check --format json`. Standard output
then holds one JSON document and nothing else; progress lines stay on standard
error. The document has `format` (currently 1), the `theories` asked for, the
command's `exitStatus` (the table above), the number of theories `checked`, a
list of `diagnostics` and a list `notChecked`. Each diagnostic is the one the
[language server publishes](editor-protocol.md), with the `file` it lies in
added: `range` (zero-based lines and UTF-16 columns), `severity` (1 error, 2
warning, 3 information, 4 hint), `code`, `message` and, where the diagnostic has
them, `relatedInformation`. Each entry of `notChecked` names a `file` that was
not checked and the `importFailed` that kept it from being checked. The option
cannot be combined with the tracing and profiling options, which print reports of
their own.

## Understand reuse and concurrency

The loader checks prerequisites before their importers. Independent theories
can run concurrently, but commands within each theory run in order. Requests
to a shared server can wait for a check already in progress. The loader
publishes results in dependency order and compares the identities of the
declarations they use. Two declarations with the same printed signature can
have different identities.

The server can reuse a check while the source and its dependencies remain
unchanged. It keeps proposed edits in a private cache until publication.
Theories that run embedded OCaml need fresh worker state on replay.

Cancelling a request removes queued tasks and waits for running tasks to stop
cooperatively. The request sets a deadline for the load. Each theory retains
its own proof step allowance, whichever other theories the request names.

Active workers use 16 MiB minor heaps. Idle workers shrink these heaps and
clear local caches they can rebuild. The server also limits the number of
recent theories, proposals and failures it retains. See the
[MCP resource guide](mcp.md#control-memory-and-retained-state).

## Audit the statement, not only its proof

A proof may need fewer assumptions than its statement lists. Use an audit
to test whether the existing proof survives a weaker statement.

| Audit | Question it asks |
| --- | --- |
| `audit premises` | Does the proof still work when an assumption is replaced by truth? |
| `audit context` | Does a weaker directly extended class suffice? |
| `audit imports` | Does the theory still check when an import that is not re-exported is deleted? |
| `audit tags` | Do declared external theorem-list tags match their registry and source evidence? |

Use `graded_cli audit COMMAND --help` for its current arguments. In repository
work, perform proof exploration/auditing through MCP as required by `AGENTS.md`.
An audit tells you whether a particular weakening passed. Choosing a public
statement still requires mathematical judgement.

Graded compares each explicit grade bound with the least grade the
declaration requires. It takes the join of the proof's recorded grade and
the support of the statement and any other terms subject to the bound.
For instance, an interpretation can have arguments that do not occur in
its proof obligation. Their support still counts.

- `statement.excess_grade` suggests the least sufficient grade. Remove the
  annotation if that grade is `I`.
- `statement.redundant_grade` flags an explicit `(at grade I)`, the default.

These checks cover statements (including `obtains` and locale statements),
interpretations, sublocales, instances, quotients, specifications, termination
and productivity. They use the grade recorded on the theorem, including
theorems admitted from an image. Both diagnostics are warnings. They fail
library validation, although `graded_commit` can still issue a token.

The editor's unused-premise warning records which presented premises a proof
touched. A method may simplify a premise without needing it, so this warning and
a premise-removal audit answer different questions. Removing an assumption also
requires migrating callers and any obsolete intermediate facts.

## Trusted theory images

A theory image records the kernel theorem for each proof obligation and
usually the whole checked theory. Long-running servers and `make html` use
images by default. Batch commands such as `graded_cli check` require an
explicit option. For an eligible import with a matching key, the loader can
reuse work in two ways.

1. **Install the whole theory.** If the record matches the current front end,
   the loader can install it without elaborating any commands.
2. **Reuse individual theorems.** If the whole record is unavailable or
   incompatible, the loader elaborates the source again. It tries the stored
   theorem for each new obligation and runs the original proof if that
   theorem is missing or fails certification. It can then write a new record.

Use the counters below to see which route a cache hit took and how many
proofs ran.

**What image loading trusts.** A theorem admitted from an image is not
re-derived. It rests on the source check that wrote it and on the integrity of
the owned store. This is the one way a kernel theorem can arise other than by
derivation, and it is explicit:

- `Kernel.Image.theorem` admits stored theorems and counts each one
  (`graded_status.artefacts.kernelAdmitted`). It needs a capability a process
  can claim only once. The image store claims it when the first store is created and lends
  it only to the reader of a sealed image. The capability limits which code
  admits theorems, not which theorems: any image sealed with your secret is
  admitted. `--artefacts off`, `verify` and `--cold`, and an
  engine whose default store is unavailable, disable it for the whole process
  before any theory loads.
- The kernel rebuilds every type and term against the current signature. It
  refuses a theorem when any declaration the theorem used has a different
  meaning from the one it had when written. The theorem records each such
  declaration with a structural fingerprint: its kind, name, generic type,
  support and defining theorem. These are the constants and type constructors
  in its statement, those its proof used and that the statement no longer
  mentions, and every axiom it depends on. Fingerprints are independent of
  the process and of the order of declaration.
- The kernel checks that the stored grade is at least the join of the
  supports of those declarations, of the hypotheses, context and conclusion.
  The admitted theorem's axiom dependencies are at least the stored ones,
  joined with the receiving declarations' own. Images hide no classical
  reasoning, choice principle or axiom.
- When commands run from source, the document accepts a stored theorem only
  if it certifies the obligation the current source states, elaborated afresh:
  the same context, hypotheses, conclusion and grade bound. Such an image can
  therefore only discharge statements the current source makes. A theorem that
  does not certify is refused, the authored proof runs, and the image is
  written again.
  A stored theorem that replaces a proof also replays the names the proof
  read when it ran, so a documentation page links and lists the uses in a
  proof body whether or not the proof ran.
- A theory installed whole certifies nothing afresh. That its record is what
  the source means rests on the key, which binds the exact sources, and on the
  record naming the front end that wrote it, which must be this one.

Image provenance is explicit. A command whose proof came from an image has
`source_checked = false`, and so does its theory's checked document.
Requested roots, edited editor buffers, MCP formulate, prepare, commit and
apply targets and their importers, private proposals, traced checks, and
theories with embedded OCaml or proof-method declarations always run their
authored proofs.

**Keys.** A theory's image is read only at its exact key. The key is the
BLAKE2b-256 digest of:

- the image file format and `Kernel.Image.format`;
- `Trusted_identity.digest`, the digest of the kernel sources in
  `src/trusted`;
- the name of the built-in base;
- the theory's name and the digest of its exact source text;
- the sorted names and keys of its effective imports, computed the same way,
  so a change to any transitive import's source invalidates every importer.

The elaborator, packages, automation and the executable's build identity are
deliberately not in the key, so a rebuild keeps the stored theorems. They are
bound instead to the whole record, which names `Frontend_identity.digest`, the
digest of the OCaml sources that decide what a theory's text elaborates to and
how a checked theory is recorded. A record from another front end is not
installed: each goal is elaborated afresh and must be certified, and every
declaration must keep its fingerprint. A change that alters a statement or a
definition refuses the affected theorems, whose proofs then run, and a change
that alters neither costs one reload of re-elaboration. Theories whose
identity cannot be keyed portably, such as those importing an
extension-backed theory, are checked from source and counted as `declined`.

**Store.** The store's `images` directory belongs to the current user
and must prevent other users from writing to it. Graded creates the directory
with mode `0700`. It writes each image to a temporary file with mode `0600`
and renames it atomically to its key. Concurrent writers therefore leave
a complete file.

Graded reads only regular, singly linked files owned by the current user
and within the size limit. Each image names its key and theory and ends
with a keyed BLAKE2b-256 digest. The secret lives outside the project in
`graded/theory-image-secret` under `XDG_STATE_HOME` or, by default,
`~/.local/state`. It has mode `0600`. An image created with another
secret fails verification. Code running under your account can read the
secret and forge an image.

When an image is missing, damaged or incompatible, Graded can check the
theory from source and write a replacement. Encoding normally runs in
the background. If the queue fills, encoding can run alongside the check.
Cancelling a later stage of the load need not discard images already
scheduled for writing. Housekeeping removes abandoned temporary files
and the oldest images first when the store reaches its limits.

In cache and verify modes, `graded_status.artefacts` reports the following
counters for the store.

| Fields | Interpretation |
| --- | --- |
| `store`, `theories`, `declined` | Store path, sessions opened and theories without a portable key |
| `hits`, `misses`, `unusable` | Images read, absent or rejected |
| `installed`, `installFailures`, `fallbacks` | Whole theories installed, failed installations and reasons for falling back to checking |
| `fromImage`, `partial`, `fromSource` | Theories checked command by command with all, some or no proofs supplied by images |
| `obligations`, `kernelAdmitted` | Stored theorems accepted, refused or missing for individual obligations, and kernel admissions |
| `writes`, `writeFailures`, `encoding`, `queued` | Successful and failed writes, theories awaiting or undergoing encoding, and images awaiting writing |
| `installSeconds`, `imageSeconds`, `sourceSeconds` | Time spent on whole installations, checks using only stored proofs and other checks |
| `bytesRead`, `bytesWritten`, `refusals` | Transfer totals and recent refusals by theory and reason |

`sourceProofsExecuted` becomes false after **any** whole installation or
accepted stored proof. Other proofs may still have run.
`sourceCommandsExecuted` indicates whether any theory in these counts went
through command checking. Neither flag describes a particular theory.

## Choose an image mode

Choose a mode and, optionally, a private store directory:

| Setting | Behaviour |
| --- | --- |
| `--artefacts cache` | Load imported theories from [trusted theory images](#trusted-theory-images) without their authored tactics, and write images for eligible theories checked from source; the default for the language server and MCP engines |
| `--artefacts verify` | Read no image and disable `Kernel.Image.theorem`, so every authored proof runs from source; still refresh the store for eligible theories |
| `--artefacts off` | Read and write no images; the default for batch commands |

`--artefact-cache DIRECTORY` defaults to `_build/cache/graded/proofs` in the
nearest directory containing the root, itself included, with a `dune-project`;
elsewhere it is `graded/proofs` in `XDG_CACHE_HOME`, else in `~/.cache`. When
the default store cannot be opened, a long-lived engine reports why on stderr
and starts with images off; an explicitly requested store that cannot be
opened is an error.

For an independent project, the first cached check writes images for later
checks to reuse. A verified check reruns every proof.

```sh
graded_cli check --root my-theories --artefacts cache --artefact-cache .graded-cache Example
graded_cli check --root my-theories --artefacts verify --artefact-cache .graded-cache Example
```

The CLI, language server and standalone MCP service accept these settings. An
attached bridge uses the settings of the server handling its requests.
In cache mode, a whole record can supply declarations, registrations,
occurrences, documentation and warnings as well as theorems.

For independent CLI source verification, `--cold` overrides the image
setting regardless of option order. Graded leaves the store unopened and
reads or writes no images. Long-lived LSP and MCP servers reject this
switch because live contexts rely on stable declaration identities. Use
MCP for repository proof checks.

## Choose the appropriate gate

- A private branch demonstrates reconstructed proof evidence in its context.
- A prepared edit checks an exact proposed source/dependency set.
- An applied token changes guarded files and reports per-file outcomes.
- Importer checks establish a specified dependent closure.
- Whole-library validation checks source coverage, warnings, documentation and statement round trips. Checking the importers of an edit covers only its dependants.

Do not substitute one for another. Mechanical style checks supplement
mathematical review; they do not judge abstraction, notation or exposition.
The [contributor guide](contributing.md#testing) defines implementation-test policy.
