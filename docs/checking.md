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
Graded loads their common imports once. When the root holds a
`library.json`, it is a [library](libraries.md): theories of the libraries
it requires are read from their own roots, found on `--library-path`, and
an import outside its requirements is refused. A check of a library also
writes its [lock file](libraries.md#record-the-build-in-a-lock-file). `graded_cli help` lists the commands,
and `graded_cli help COMMAND`, or `graded_cli COMMAND --help`, a command's
options.

| Option | Meaning |
| --- | --- |
| `--root DIR` | Theory source root; defaults to the current directory |
| `--library-path DIR` | Where to find the [libraries](libraries.md) the root's library requires; may be repeated |
| `--jobs N` | Maximum number of theories checked at once. The default is the core count, capped by a positive `GRADED_CORES` setting |
| `--require-documentation` | Fail on undocumented declarations not covered by a permitted generated-source exemption |
| `--workers N` | Check the closure in up to N worker processes at once, then the theories named in this one; needs `--artefacts cache`. See [several processes](#check-in-several-processes) |
| `--worker-memory MIB` | The memory the workers' estimates may fill at once; with `--workers` only |
| `--fork-proofs` | Check the proofs of a theory's independent lemmas at once on idle cores; see [concurrency](#understand-reuse-and-concurrency) |
| `--locked` | Refuse to check unless the library's `library.lock` records this prover and the libraries found, and leave the lock unchanged; see [lock files](libraries.md#record-the-build-in-a-lock-file) |
| `--remote-cache URL` | With `--artefacts cache`, fetch the signed packs of the libraries the root's library requires from this [remote cache](#remote-caches); defaults to `GRADED_REMOTE_CACHE` |
| `--format text\|json` | Print the result as text (default) or as one JSON document; see below |
| `--memory-limit MIB` | Limit live data in the major heap. Defaults to `GRADED_MEMORY_LIMIT_MB` if set, otherwise there is none. `check`, `audit` and `html` also stop at a footprint of twice the limit or 80% of physical memory. Zero disables both |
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

CLI source diagnostics include root-relative frames. A finding that has no
frame, as from `style` or `audit`, is one line `FILE:LINE: SEVERITY: MESSAGE`,
the form compilers write, which an editor's problem matcher or a CI log can
follow to the source; `SEVERITY` is `error`, `warning` or `note`. A `NO_COLOR` set to any
non-empty value disables terminal colour, and `CLICOLOR_FORCE=1` enables it for
redirected output. A `NO_COLOR` set to the empty string has no effect.

For a program to read, run `graded_cli check --format json`. Standard output
then holds one JSON document and nothing else; progress lines stay on standard
error. The document has `format` (currently 1), the `theories` asked for, the
command's `exitStatus` (the table above), the number of theories `checked`, a
list of `diagnostics` and a list `notChecked`. With `--fork-proofs` it also has
`forked`, the number of lemmas whose proofs ran ahead and were adopted. Each diagnostic is the one the
[language server publishes](editor-protocol.md), with the `file` it lies in
added: `range` (zero-based lines and UTF-16 columns), `severity` (1 error, 2
warning, 3 information, 4 hint), `code`, `message` and, where the diagnostic has
them, `relatedInformation`. Each entry of `notChecked` names a `file` that was
not checked and the `importFailed` that kept it from being checked. A check that
stops before it has a result, because it was refused, interrupted, exhausted a
resource or met an internal defect, still prints a document: nothing `checked`,
no diagnostics, its `exitStatus`, and a `failure` saying why, which standard
error also states. The option cannot be combined with the tracing and profiling
options, which print reports of their own.

## Understand reuse and concurrency

The loader checks prerequisites before their importers. Independent theories
can run concurrently, but commands within each theory run in order. Requests
to a shared server can wait for a check already in progress.

With `--fork-proofs`, `graded_cli check` also runs ahead, on idle cores, the
proofs of later lemmas in a theory that cannot read the lemmas before them:
outside a locale, past lemmas without attributes, a lemma that writes none of
their names, cites no fact by its statement, traces no method and neither
splits `cases` nor calls a method script. The commands are still elaborated
and published in order, on one domain, and a theorem proved ahead stands for
its lemma's proof only once the kernel certifies it for the statement as
elaborated there. Nothing is published before its proof has succeeded, and a
proof ahead that fails, runs out of its budget or is stopped is checked again
in order, so the theories, theorems, diagnostics and interface digests are
those of a check without the option. Helpers use only the places of `--jobs`
that the theories ready to check leave idle, so with `--jobs 1` nothing is
forked, and a theory ready to check takes back a place as soon as its
helper finishes its current proof. Forking is off in a traced or profiled
check, in a check reusing an earlier one, and when a theory reuses theory
images. The language server forks the proofs of the documents it checks in
the same way and shows those [running ahead](editor.md#understand-checking-progress)
apart from checked and failed ones. Research checks never fork proofs: every
result they report is final. The loader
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

## Check in several processes

`graded_cli check --workers N` spreads a check over worker processes on
one machine. The workers hand each other what they have checked through
the [store of theory images](#trusted-theory-images), so the option needs
`--artefacts cache`, and it cannot be combined with `--cold` or with the
tracing, profiling, `--live` and `--timeout` options, which observe one
process.

```sh
graded_cli check --root my-library --artefacts cache --workers 4 --jobs 8 My.Library.Library
```

**It is currently slower than one process.** On a calibrated synthetic
library of 4,000 theories checked cold on a busy ten-core machine, one
process with `--jobs 4` took a median 22 s with a peak footprint of 2.75 GB,
while `--workers 4 --jobs 4` took a median 92 s, its own process peaking at
1.4 GB and its workers at 1.0 GB together. At 16,000 theories one process
took 60 s and peaked at 3.5 GB; four workers took 780 s, and the check after
them peaked at 4.9 GB. Each worker reads and installs the whole ancestry of
its unit again, a worker with one place gets less of a busy processor than
one process with four, and the check after the workers reads every import's
whole recorded document. Use the option to bound what each process holds,
not to check faster.

The check first reads the headers of the named theories' closure. It
leaves aside the named theories that no theory of the closure imports; a
named theory that others import, such as a subject's umbrella or the
prelude, is checked by the workers like any other. Whenever a worker is
free, it forms a *unit* of theories ready to check: each theory of a unit imports
only theories already checked or in the same unit, so a unit never waits
for another once it has started.

- A [library](libraries.md) of the closure that weighs at most the
  closure's weight shared among twice the workers is one unit, formed once
  everything it imports from other libraries has been checked.
- A heavier library is checked in chunks of at most that weight. A chunk
  starts from the ready theory with the heaviest chain of theories above
  it, and grows by the theories of the library that import only theories
  checked or in the chunk, the heaviest chain first, then by the next
  ready theory.
- A theory weighs the seconds its latest check took, as the store records
  them, or else the size of its source.
- A theory with an image of its exact source in the store, all of whose
  imports are such, is current and goes to no worker.

Each unit runs in a fresh `graded_cli worker` process with the same options
and `--jobs` divided among the workers. A worker reports its unit done
only after its images are in the store, and then exits, so that all its
memory returns to the host. Once no unit is left, the command checks the
named theories in its own process, as a check reusing images does, reading
each import's recorded results so that it reports their warnings: it
installs every theory a worker checked and checks from source anything
else, such as a theory whose unit failed, whose worker crashed, or that has
no image of its own. The report, diagnostics, exit status and images are
those of a check in one process. A worker that fails or crashes costs time,
not results. Progress lines come from the workers as they check, and a
line at the end says how many units ran, how many at once, and the most
memory the workers held together.

**Memory.** Each unit has an estimate: a fixed cost for the process, and
for each theory of the unit and its ancestry, a multiple of the size of the
latest image the store wrote for its exact source, which its
[proof pointer](#trusted-theory-images) names, or of its source's size when
there is none. A unit starts only while the running units' memory, each
taken as the larger of its estimate and the footprint its worker last
reported, plus the unit's estimate and a margin of 256 MiB or a sixteenth of
the budget, fits within the budget, and the host has the unit's estimate
and the margin available. With no unit running, the first ready unit
always starts, and its own [memory limits](#check-a-named-source-closure)
apply. While the host has less than the margin available, because other
processes grow, no unit starts until it has more; the command says so once,
and running workers are left to finish. The budget is the lesser of 60% of
physical memory and 80% of what the host has available when the check
starts, or `--worker-memory MIB`.

**Protocol.** A worker speaks Content-Length framed JSON on its standard
input and output. It sends `hello` with the protocol version, its build,
kernel and process; it is sent one `check` naming a unit and its theories;
it sends `progress` for each theory it begins or checks and `memory` with
its footprint twice a second, then `done` with the theories checked and
failed, its time and its peak footprint, once its images are in the store;
and it exits when it is sent `exit`. Messages name theories, never files or
checked objects. A worker on another machine would need the same build, the
libraries' sources by their digests and the images of the units before it,
through a [signed shared store](#trusted-theory-images) or a
[remote cache](#remote-caches) rather than the local store.

## Audit the statement, not only its proof

A proof may need fewer assumptions than its statement lists. Use an audit
to test whether the existing proof survives a weaker statement.

| Audit | Question it asks |
| --- | --- |
| `audit premises` | Does the proof still work when an assumption is replaced by truth? |
| `audit context` | Does a weaker directly extended class suffice? |
| `audit imports` | Does the theory still check when an import that is not re-exported is deleted? |
| `audit tags` | Do declared external theorem-list tags match their registry and source evidence? |

Each finding is printed on standard output and the audit then exits with
status 1, as `style` and `check` do; it exits with 0 only when it found
nothing. A finding the watchdog left inconclusive is a `note` and does not
change the status. Use `graded_cli help audit` for its current arguments. In repository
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
   the loader can install it without elaborating any commands. The kernel
   admits each fact's theorems from the image when something first reads
   the fact, not as the theory is installed, since most facts an import
   brings are never read; a search for the theorems concluding a predicate
   reads only the facts the image files under it. A fact the image records
   by its transport along an interpretation is filed by the conclusions the
   writer derived for it, so such a search, as a case split makes for a
   decision, derives no other transported fact. A fact the kernel refuses
   then is refused where it is read. A [pack](#packs) also says of each
   member whether the theory's own declarations read from its image without
   its imports are exactly those the check declared: a theory that defines a
   proof method, records a fact by its transport, or registers a rule its
   imports already have is not read so. A batch check installs an import
   from a member that reads so, and that only its importers read, over what
   its own imports declare themselves, without joining their facts and rules
   into it; its importers then join the same declarations from it. The
   record keeps how the theory's own documentation resolved, which such an
   import cannot resolve again.
2. **Reuse individual theorems.** If the whole record is unavailable or
   incompatible, or the image was found by its theory's proof pointer
   (below), the loader elaborates the source again. It tries the stored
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
authored proofs. Such a run of a theory installed from its image, with an
unchanged interface digest, keeps the theory and identity its importers hold:
the digest records every theorem's grade, so they observe no change and stay
warm.

**Keys.** A theory's image is read only at its exact key. The key is the
BLAKE2b-256 digest of:

- the image file format and `Kernel.Image.format`;
- `Trusted_identity.digest`, the digest of the kernel sources in
  `src/trusted`;
- the name of the built-in base;
- the theory's name and the digest of its exact source text;
- the sorted names and keys of its effective imports. An import's key binds
  the same constants, its name, its interface digest and the keys of its own
  imports. The interface digest covers everything an importer can observe of
  the import: its scope and exports, its registrations in order, its facts,
  definitions, locales and documentation, and through the kernel each
  theorem it records, with its statement, grade and the fingerprints of what
  it used, and each declaration it makes. A change to an import's statements,
  registrations or declarations therefore invalidates every importer. An edit
  inside a proof, or one that only moves commands, leaves the interface
  digest, and so the importers' images, as they were. An import with no
  interface digest, such as one ending inside a locale, is keyed by its
  exact source text instead.

**Proof pointers.** A change to an import's interface gives every importer a
new key, but an importer's stored theorems need not be lost with it. When an
image is written, a *proof pointer* is written after it. The pointer's file
name is the digest of the formats, the kernel, the base, the theory's name and
the digest of its exact source, and the file names the key of the latest image
written for that source. A theory with no image at its key follows its
pointer, if there is one, and is offered that image's obligations. It is never
offered the image's whole record, which was made over other imports. Each
stored theorem is admitted as from any image: the kernel refuses one that used
a declaration whose meaning has changed, and the document refuses one that
does not certify the obligation the current source states, elaborated afresh
over the current imports. Such a theorem's proof runs. So an edit to an
import's statements, or a front-end change to what a theory's record holds,
reruns only the proofs it affects, not every proof of every importer. The
pointer has the suffix `.gpt`, is sealed with the same secret as the images,
and only chooses an image, whose own seal and theory are checked. A pointer
that is altered, or that names an image no longer in the store, is a miss.
Housekeeping removes pointers over an hour old that name no image left.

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
scheduled for writing. Housekeeping removes abandoned temporary files, and
timings files over an hour old whose image is gone.
When the store exceeds 262,144 images or 32 GiB, it removes images until
the store is a tenth below the limit. It removes unreadable files first,
then superseded images of a theory, then the images used least recently.
Reading an image counts as a use. The limits count images only: each image
also has its timings file (see below) of at most 1 MiB, removed with it.

**Signed images from a builder.** A machine can also install images that
another machine, a *builder*, checked and signed with an SSH key. A signed
image is admitted under the same rules as your own, and in addition only if

- a key listed in this machine's trust configuration signed an index naming
  the image's exact bytes;
- the index names the same kernel, `Trusted_identity.digest`, as this
  executable;
- the image's key, which binds the sources and imports, is the one being
  loaded, and it is installed whole only when it names this front end.

No builder is trusted by default. List each trusted key, one a line, in
`graded/trusted-builders` under `XDG_CONFIG_HOME`, by default `~/.config`, or
name a file of them with `--trusted-builder FILE`, which may be repeated. A
line is either a public key as `ssh-keygen` writes it, such as `ssh-ed25519
AAAA… ci@farm`, whose comment names the builder, or an OpenSSH
allowed-signers line, `ci@farm ssh-ed25519 AAAA…`, which may restrict the key
with `namespaces="graded-image-index"` to image indexes, or
`namespaces="graded-pack-index"` to [packs](#signed-packs), and takes no other
option. Blank lines
and lines starting with `#` are ignored. A key listed in
`graded/revoked-builders` is refused whatever lists it. Each of these files
must be a regular file you own that no other user can write.

Images are shared through a *shared store*: a directory several machines can
read, on a local or network file system. It holds a marker file
`graded-shared-images`, each published image under the file name a local store
gives it, and in `indexes` one index per publication. An index is a text
file named by the BLAKE2b-256 digest of its text. It lists the kernel that
checked its images and, for each image, its file name, the digest of its bytes
and its theory, and ends with an OpenSSH signature in the namespace
`graded-image-index`. No file is changed once written, so the directory can
also be served by an HTTP cache.

A builder publishes with `graded_cli share`, which checks the named theories
and their imports from source, unless given `--artefacts cache`, then
publishes their images from its own store:

```sh
graded_cli share --root my-theories --to /shared/graded-images --signing-key ~/.ssh/builder_ed25519 Example
```

Images a builder copied from another builder are not republished under its
key. A machine reads the shared stores named with `--shared-images
DIRECTORY`, which may be repeated, and in `graded/shared-images` under the
configuration directory, one a line.

When a theory's image is not in the machine's own store, Graded looks for it
in the shared stores. It verifies each index once a process, the first time
an image is looked for there, by running `ssh-keygen -Y verify`, and then
admits an image when the digest of its bytes is the digest that a verified
index gives it. Only one `ssh-keygen` process runs for each index, not one
for each image. The image is copied into the machine's own store, sealed with
your secret, and the copy names the builder and key that signed it. Each
later use of the copy checks that the key is still listed and not revoked:
revoking a key withdraws its images at the next load. A missing
`ssh-keygen`, an error, or one taking longer than 60 seconds refuses the index,
and its images are checked from source.

Each use of a signed image is reported. `graded_status.artefacts` lists the
configured `trustedBuilders` and `sharedStores`, counts the images `copied`
from shared stores, and lists under `trusted` each builder, by name, key
fingerprint and public key, with the number of theories whose theorems its
images supplied. `graded_cli check` prints the same, for example:

```text
graded: theory images: 1000 theories trusted from builder ci@farm (ED25519 key SHA256:gRhq…, ssh-ed25519 AAAA…)
```

`--artefacts verify` and `--cold` read no image, your own or signed. To test a
builder's images, `--verify-images` checks every proof from source, compares
the image this check writes for each theory with the signed image of the same
key, and reports each difference as a defect that fails the check:

```text
graded: theory images: 2 signed images compared with fresh checks, 1 differ
graded: defect: the image of Example signed by ci@farm (ED25519 key SHA256:…) differs from a fresh check: its theorems differ from those a fresh check proves
```

Theorems are always compared. What the records say about the theory is
compared only when the builder used the same front end.

To keep every signed image out of a process while still reading your own,
set `GRADED_SIGNED_IMAGES=off` in its environment. The process then trusts
no builder and reads no shared store, whatever the configuration directory
lists, and refuses the copies of signed images and signed packs already in
your store, which are checked from source and written again as your own. With the variable
set, `--trusted-builder`, `--shared-images` and `--verify-images` are usage
errors, as is any value other than `off`. Being an environment variable, it
reaches every tool a script or test suite starts; `make release-check` sets
it for every command it runs ([release procedure](../releases/README.md)).

**What proofs used.** Each image also records, for every obligation, the
methods its proof called and the engines they entered. A built-in method is
recorded by its name, such as `simp` or `omega`, and a method macro or
extension by its qualified name. Every call counts, including one in a
macro's body or in an alternative that failed. An engine is recorded by one
of the names below whenever any method enters it, so a proof by `auto` that
rewrites records `auto`, `reasoner` and `simplifier`, but not `simp`. No
engine has the name of a built-in method.

| Engine | Entered by, among others |
| --- | --- |
| `simplifier` | `simp`, `auto`, `clarsimp`, `force`, `fastforce`, `sep`, and evaluation that tidies its results |
| `reasoner` | `safe`, `clarify`, `clarsimp`, `fast`, `best`, `force`, `fastforce`, `auto` |
| `tableau` | `blast`, and `force` |
| `intuitionistic_search` | `iprover`, `auto`, `force`, and the proofs of definitional packages |
| `superposition` | `resolution` |
| `backchaining` | `backchain` |
| `linear_arithmetic` | `arith`, `auto` and `force` on arithmetic, and the arithmetic of `smt` |
| `omega_test` | `omega`, `arith` on integers, and the pure conditions of `sep` |
| `ring_normaliser` | `ring`, `field`, `arith`, `omega` |
| `field_normaliser` | `field` |
| `boolean_ring` | `bitwise`, and the word route of `sat` |
| `numeral_evaluation` | `evaluate`, and the simplifier's procedures on numerals |
| `computation` | `compute`, `certify` |
| `certified_search` | `certify` |
| `native_search` | `certify` through a registered native provider |
| `smt_engine` | `smt` |
| `sat_engine` | `sat` |
| `bitvector_compilation` | the word route of `sat` |
| `separation` | `sep` |
| `weakest_precondition` | `sep` with `wp:` rules |

Beside the theory's name, the image also records the methods and engines of
all its obligations. How long each proof took differs from one check to the
next, so it is not in the image, whose bytes depend only on the sources and
the build that checked them: a text file beside the image, with the image's
name and the suffix `.grt`, records each proof's milliseconds and their
total, or only the total for a theory whose obligations would take the file
beyond 1 MiB. It is not sealed, is written just before its image and is removed
with it, and timings that are missing or unreadable count as no time. A
theorem taken from an image, or kept from a previous check, carries the
methods and the time recorded when its proof ran, so the record survives
every way of loading a theory. The record is not part of the interface
digest, so a proof that changes only the methods it calls leaves its
importers' images in place. It admits nothing.
`graded_cli users NAME...` reads the record without loading any theory. It
lists the theories whose proofs called the methods or entered the engines
named, longest proofs first, with the seconds their proofs took and their
latest check's duration. It reads the store of `--artefact-cache`, by default
the one for `--root`, and with `--root` lists only that root's theories.
Without a name, it lists every method and engine recorded. A regression run for a prover change uses it to choose
the theories to check ([Prover changes](contributing.md#prover-changes)).

In cache and verify modes, `graded_status.artefacts` reports the following
counters for the store.

| Fields | Interpretation |
| --- | --- |
| `store`, `theories`, `declined` | Store path, sessions opened and theories without a portable key |
| `hits`, `misses`, `unusable` | Images read, absent or rejected |
| `pointed` | Theories missing their image whose obligations a [proof pointer](#trusted-theory-images) offered from an image of the same source |
| `installed`, `installFailures`, `fallbacks` | Whole theories installed, failed installations and reasons for falling back to checking |
| `fromImage`, `partial`, `fromSource` | Theories checked command by command with all, some or no proofs supplied by images |
| `obligations`, `kernelAdmitted` | Stored theorems accepted, refused or missing for individual obligations, and kernel admissions |
| `writes`, `writeFailures`, `encoding`, `queued` | Successful and failed writes, theories awaiting or undergoing encoding, and images awaiting writing |
| `installSeconds`, `imageSeconds`, `sourceSeconds` | Time spent on whole installations, checks using only stored proofs and other checks |
| `bytesRead`, `bytesWritten`, `refusals` | Transfer totals and recent refusals by theory and reason |
| `trustedBuilders`, `sharedStores`, `copied`, `trusted` | Builder keys trusted, shared stores read, signed images copied from them, and the theories each builder's images supplied |
| `packed`, `packs` | Images read from [packs](#packs), also counted as hits, and each pack read: its library, identity, index, the members read, the library's [interface digest](#a-librarys-interface-digest) (`interface`, with its `view` and `digest`, or null) and, for a copied [signed pack](#signed-packs), its `builder` |
| `remote` | Each fetch from a [remote cache](#remote-caches): its cache, library and outcome, with the pack's identity, builder and bytes, or the reason |
| `verification` | With `--verify-images`: signed images compared with fresh checks, and each difference |

`sourceProofsExecuted` becomes false after **any** whole installation or
accepted stored proof. Other proofs may still have run.
`sourceCommandsExecuted` indicates whether any theory in these counts went
through command checking. Neither flag describes a particular theory.

## Packs

A library's images can also be held in a *pack*: one index file and a few
segment files in the store's `packs` directory, which a load reads without
opening a file for each image. Build one with `graded_cli pack`:

```sh
graded_cli pack --root my-library --artefact-cache .graded-cache
```

`pack` checks every theory of the [library](libraries.md) at `--root`, which
must hold a `library.json`, reusing current images unless given
`--artefacts verify`, and then packs the images that check made current, at
the keys it computed. It reads each image installed back over what the
theory's imports declare themselves, to record whether the theory reads
alike so; when the check wrote images rather than installing them, `pack`
loads the library once more from those images to measure them, after the
check has finished, so that no check pays for the measurement. If a theory
has no current image, because its check
failed or its image could not be written, nothing is packed and the theory
is named. Theories that never have an image, such as those with embedded
OCaml, are counted, and every load checks them from source. Pack each library
on its own: the libraries yours requires, and your own library whenever it
suits you. A pack never changes what a load checks, only where it reads an
image from.

The store reads the latest pack of each library that this front end, image
format and kernel recorded, and looks there before it looks for a loose image.
A theory you have edited has another key, finds no member, and falls back to
its loose image or its source. A long-lived server reads a new pack within 30
seconds of its being written.

Each member also records the digest of the source its image was checked from
and, where the check that built the pack took it, the theory's interface
digest: every theory another theory of the library imports has one. A
command-line check uses both. For an import whose exact source a member of a
pack this front end recorded was checked from, it reads only the header, the
theory's name, documentation and imports, rather than parsing every command,
since its importers need nothing more of a theory installed whole from its
image; it reads the rest only if the image turns out not to be current, or an
extension host needs the theory's document. It names a theory installed from
a member by the interface digest the member records, rather than computing
that digest again from the installed theory. The theories named on the
command line are always read whole, and so is every theory of a check with
`--require-documentation`, which reads each theory's declarations, and every
theory an editor, an MCP session or a documentation build loads.

A pack holds exactly the bytes of the loose images it stands for and trusts
nothing more:

- The index's *canonical part* names the image and kernel image formats,
  `Trusted_identity.digest`, the front end that recorded the members, the
  library's name and the digest of its sources, as its
  [lock file](libraries.md#record-the-build-in-a-lock-file) gives it, and the
  segments. It lists the members sorted by theory, each with the file name of
  the loose image it stands for, its segment, place and length, the
  BLAKE2b-256 digest of its bytes, the theories it imports directly, the
  digest of its source, its interface digest where known, the interface
  digest the check that built the pack took of it, and whether its image
  reads alike over what its imports declare themselves, and the library's
  [interface digest](#a-librarys-interface-digest). The canonical
  part depends only on the images, those digests and those flags, so packing the same
  images twice, on any machine, gives the same pack. Its identity, which names the
  index file, is the Merkle root of the canonical part's 16 KiB blocks.
- The rest of the index says where this store keeps the segments, who
  vouches for each member (you, or a builder whose signed image you copied)
  and how long each member's proofs took. This *local part* and the preamble
  holding the root are sealed with your secret.
- Segments are named by the BLAKE2b-256 digest of their contents and are
  mapped into memory from your own store.
- A member is read only at its image's exact key. Its bytes are copied out of
  the segment and their digest checked before anything reads them, and it is
  then admitted exactly as the loose image would be. Each block of the
  canonical part is checked against its digest the first time it is read.

A pack whose seal does not match, a block that does not match its digest, a
segment that is missing or altered, or a member whose builder is no longer
trusted is refused and listed under `refusals`, and the loose image or the
source is read instead. Housekeeping keeps the latest pack of each library,
and the one before it for an hour after the latest was written, and removes
the other packs and any segment no kept pack names. Packs count against the
store's limits on images and bytes, but only loose images are removed to keep
within them.

`graded_status.artefacts` counts the images read from packs (`packed`) and
lists each pack read (`packs`). `graded_cli check` prints each, for example:

```text
graded: theory images: 812 images read from the pack of library mathematics (3f9c…), interface 9a41… over its theories
```

### A library's interface digest

A pack records one digest of what the libraries built on its library can
observe of it: the BLAKE2b-256 digest, under the tag
`graded-library-interface 1`, of a *view*, the library's name and, sorted by
theory, each theory's name, its [interface digest](#trusted-theory-images) and the
theories it imports directly. The view is `theories` today, since every
theory of a library is importable: the digest is taken over every theory's
interface digest. `graded_cli pack` prints it:

```text
Library base has the interface digest 5be0… over its theories.
```

`pack` takes the interface digest of every theory it checks or installs,
including theories no other theory imports, and records it beside each
member apart from the digest a load reads: no load reads it, so recording it
changes nothing a load installs. A theory installed from a pack member is
named by the digest the member records. A pack has no library interface
digest if any member lacks such a digest, and `pack` then names those
theories. An edit inside a proof, or any
other edit that leaves every theory's interface digest and imports as they
were, leaves the library's digest unchanged; adding, removing or restating a
declaration changes it. An importer's key already names each import by its
interface digest and the keys of the import's own imports, so a library
rebuilt with an unchanged digest re-keys nothing in the libraries built on
it, and their images and packs stay current; a change to one theory's
interface re-keys only the theories that reach it. The view is recorded beside the digest, so that a
later view over another input set, such as each theory's public
declarations once declarations can be private, takes its place without a
change of format.

### Signed packs

A builder can publish the pack of a library into a shared store, signed with
its key, for machines that trust the key to read in place of its signed
images:

```sh
graded_cli share --pack --root my-library --to /shared/graded-images --signing-key ~/.ssh/builder_ed25519
```

`share --pack` checks every theory of the library at `--root` from source,
unless given `--artefacts cache`, reading each image back as it is written
to record whether it reads alike over what its imports declare, then
publishes the pack of their images in
the shared store's `packs` directory: the segments, readable by everyone, and
an index with the same canonical part as a local pack's, ending, in place of
the local part and seal, with an OpenSSH signature in the namespace
`graded-pack-index`. The signed text is

```text
graded-pack-index 1
prover <Trusted_identity.digest>
pack <identity>
```

so the signature covers the kernel and, through the root, every byte of the
index's listing and, through their digests, of every member. A builder
packs only the images it checked itself: if a theory has only an image
another builder signed, nothing is published and the theory is named.

[`graded_cli fetch`](libraries.md#fetch-the-libraries-yours-requires) copies
the published pack of exactly the sources of each library it fetches, under
the same rules. A machine reading the shared store copies the latest published pack of each
library into its own store, unless it holds a pack of the same identity. It
verifies the signature once a process, under the same rules as a signed
image's index: the key must be trusted, not revoked and, if its line restricts
its namespaces, allowed `graded-pack-index`, and the pack must name this
kernel. It then copies each segment, checking it against its digest, and
writes a local index sealed with your secret that names the builder as the
origin of every member. Each file is written under a temporary name and
renamed into place, the index last, while the store's other lookups go on
reading the packs it already holds; only the first copy a process makes is
waited for, since a check starting then reads what it copies. Nothing is
mapped from a shared store. The copy is then read like a pack of your own,
whichever front end the builder ran, each member looked up by the file name of
its image. A member is admitted only while its builder's key is still trusted
and not revoked, so revoking the key, or `GRADED_SIGNED_IMAGES=off`, refuses
the copy's members, and their theories are checked from source or read from
your own images. `--verify-images` compares the members of copied packs with
fresh checks, as it compares signed images. Each pack read names its builder:

```text
graded: theory images: 812 images read from the pack of library mathematics (3f9c…), signed by builder ci@farm
```

### Remote caches

A *remote cache* serves the signed packs of libraries by the exact inputs
they were checked from, so that a fresh checkout reads its dependencies'
images instead of checking them. It is either a directory, such as a mounted
share, or an HTTP(S) server that answers `GET` and `HEAD`, and `PUT` for
the builder that publishes. Name it with `--remote-cache URL`, an `http://`
or `https://` URL, a `file://` URL or a directory, or in the environment
variable `GRADED_REMOTE_CACHE` when the command line names none:

```sh
graded_cli check --root knots --library-path ~/graded/src/mathematics \
  --artefacts cache --remote-cache https://cache.example.org/graded Knots.Invariants.Jones
```

A builder publishes a library's pack with `share --remote`, normally in CI:

```sh
graded_cli share --remote --root src/mathematics --remote-cache https://cache.example.org/graded \
  --signing-key ~/.ssh/builder_ed25519
```

`share --remote` checks every theory of the library at `--root` from source,
unless given `--artefacts cache`, signs the pack of their images as
[`share --pack`](#signed-packs) does, and writes into the cache each segment
and the index it does not already hold, then a *key entry* naming the pack.
Publishing is never implicit: nothing else writes into a remote cache.

The cache holds every file under a name fixed by its contents or its inputs:

| Path | Holds |
| --- | --- |
| `packs/IDENTITY.grp` | A published pack's index, named by its identity |
| `packs/DIGEST.grs` | A segment, named by the BLAKE2b-256 digest of its contents |
| `keys/KEY` | The text `graded-remote-key 1` and a line `pack IDENTITY` |

The key is the BLAKE2b-256 digest of what decides every image a load of the
library would read: the library's name and the digest of its sources, as its
[lock file](libraries.md#record-the-build-in-a-lock-file) gives it; the
identity of the build, which `graded_cli --version` prints; the image, kernel
image and pack formats, the kernel and the front end, which includes the
parse allowance; and each library it requires, directly or not, by name and
the digest of its sources. A key therefore names a pack only for exactly
these inputs, and a hit is always an exact match. A library has no interface
digest of its own yet, so its requirements are named by their sources: a
change to a required library that leaves its interface alone still changes
the key of every library above it.

A check whose store reads images, or `--verify-images`, fetches from the
cache, before it checks anything, the pack of each library the root's
library requires, requirements first. The root's own library is not fetched,
since its sources are what you are working on. For each library it computes
the key, reads the key entry, and, unless the store already holds that pack,
fetches the index and verifies it as it verifies a signed pack in a shared
store: the signature must be in the namespace `graded-pack-index` by a key
this machine trusts and has not revoked, and the pack must name this kernel.
The pack must also be of the library, and the sources, it was fetched for. It
then fetches the segments the store lacks, at most 4 at once, each streamed
into a private staging directory of the store and checked against the length
and digest the signed index gives it, and copies the pack into the store's
`packs` directory, sealed with your secret and naming its builder. A key
entry, index or segment that is malformed or does not match is fetched once
more before it is refused, since a transfer may have broken it. Nothing is
held in memory but the index; nothing is read from the cache in place.

Each outcome is said on standard error:

```text
graded: remote cache https://cache.example.org/graded: fetched the pack of library mathematics (3f9c…), signed by builder ci@farm, 512483211 bytes
graded: remote cache https://cache.example.org/graded: no pack of library sail for these sources and this build
graded: remote cache https://cache.example.org/graded: refused for library sail: the pack 9a1e…: the signing key ssh-ed25519 AAAA… is not a trusted builder's; it is checked here
graded: remote cache https://cache.example.org/graded is unreachable (Failed to connect to cache.example.org port 443 after 3 ms: Couldn't connect to server); the libraries it would supply are checked here
```

A library the cache cannot supply is read from your own images or packs, or
checked from source, exactly as without a cache; once the cache is
unreachable, it is not asked for the remaining libraries. Over HTTP, the
transfers are made by `curl`, found in an absolute directory of `PATH`, which
reads any credentials from your `~/.netrc`. A transfer gives up when it
cannot connect within 10 seconds, or moves fewer than 1 KiB a second for 30
seconds. `graded_status.artefacts` lists each fetch under `remote`, with its
cache, library and outcome: `fetched`, with the pack's identity, builder and
bytes; `held`; `absent`; `unreachable` or `refused`, with the reason.

`--cold` and `--artefacts verify` read nothing from a remote cache. With
`GRADED_SIGNED_IMAGES=off`, as `make release-check` sets it,
`GRADED_REMOTE_CACHE` is ignored and `--remote-cache` is a usage error. The
language server and the MCP server take `--remote-cache` and
`GRADED_REMOTE_CACHE` too, and fetch when they start; neither reads a remote
cache unless one is configured.

`graded_cli fetch` reads the remote cache too, for the packs of the libraries
it fetches that no library store offers, and reads a library store served
over HTTP as a remote cache: `share --remote` can publish into a store's
directory, beside its sources ([fetch](libraries.md#fetch-the-libraries-yours-requires)).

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
reads or writes no images, sealed or [signed](#trusted-theory-images).
`--verify-images` also checks every proof from source, and compares the
result with the signed images of the configured builders. Long-lived LSP and MCP servers reject this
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
