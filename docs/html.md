# Publish documentation

Graded builds the handbook and the mathematics site. See the
[installation guide](installation.md) for the tools you need and the
[library style guide](library/style.md#documentation) for writing rules.

## Choose the publication

| Publication | Inputs | Command | Default output |
| --- | --- | --- | --- |
| This handbook | Markdown chapters and `docs/book.json` | `make book` | `_build/book` |
| Mathematics site | Checked theories, their documentation, the theorem catalogue and figures | `make html` | `_build/html` |

The handbook renders examples as text. Publishing it does not check theories.
The mathematics site uses checked theories and can reuse earlier results
from [theory images](checking.md#trusted-theory-images). Neither command
runs the separate whole-library validator by default.

## Publish the handbook

Run `opam exec -- make book` from the repository root. Make installs the
editor's npm dependencies if MathJax is missing. Set `BOOK=another/output`
to change the destination. The entries in [book.json](book.json) give
each chapter a title, a file and optional child chapters in reading order.
Each `README.md` becomes the `index.html` of its directory. Other chapters
keep their names with the extension `.html`.

To render a handbook with a custom hosting layout, run

```sh
graded_cli book --root docs --output _build/book-raw \
  --repository-root . \
  --repository-url https://github.com/DominicPM/graded-releases/blob/main \
  --repository-directory-url https://github.com/DominicPM/graded-releases/tree/main
```

| Option | Meaning |
| --- | --- |
| `--root DIR` | The directory holding `book.json` and the chapters |
| `--output DIR` | Where the rendered book is written |
| `--publication-output DIR` | The book's final place, when `--output` is a stage that is typeset before it is published; it is validated before anything is rendered |
| `--asset-root DIR` | Where interactive figures' scripts and SVG files are found; defaults to `--root` |
| `--repository-root DIR` | Links to files outside the book must lead beneath `DIR` |
| `--repository-url URL` | Web address that such file links are given, which `--repository-root` requires |
| `--repository-directory-url URL` | Web address for directory links; defaults to `--repository-url` |
| `--repository-anchor-style graded\|github` | How the host names heading fragments; defaults to `github` for a `https://github.com/` address |

The rendering command leaves placeholders for equations. `make book`
typesets them with MathJax and publishes the site. If you run the stages
yourself, pass the rendered directory to `src/presentation/typeset-site.js`,
then run `graded_cli publish --stage _build/book-raw --output _build/book`.

Chapter links remain local. The renderer checks links to files outside the
book against `--repository-root` and uses the configured web addresses for
those links. Opening them needs a network connection. The handbook's pages,
fonts and figures work offline. The renderer supplies the table of contents
and previous and next links.

## Publish checked theories

To publish a theory and its imports, run

```sh
graded_cli html --root my-theories --output _build/example-site Example
```

| Option | Meaning |
| --- | --- |
| `--output DIR` | Where the site is written; required |
| `--publication-output DIR` | The site's final place, when `--output` is a stage that is typeset before it is published, as `make html` does; it is validated before any theory is checked |
| `--jobs N` | Concurrent theory checks, as for `check` |
| `--render-jobs N` | Concurrent page writers in the rendering process, which holds no checked theory; default 1 |
| `--tikz-jobs N` | Concurrent TeX and Poppler jobs drawing TikZ figures; default 1 |
| `--require-documentation` | Fail on undocumented declarations, as for `check` |
| `--validate-library` | Check the whole library, treating warnings as errors; see [Check publication diagnostics](#check-publication-diagnostics) |
| `--documentation-url LIBRARY=ADDRESS` | Link a required library's declarations to its own site at `ADDRESS` instead of publishing its pages; see [Link to a required library's own site](#link-to-a-required-librarys-own-site) |

`--root`, `--library-path`, `--memory-limit`, `--artefacts` and the other
checking options are those of `check`. Every rendered theory gets a declaration page and a linked source page. The
site also provides subject navigation, search, declaration pop-ups and a guide
to grades. Umbrella theories introduce their subjects and link to the original
declarations.

Source links land on numbered lines and highlight their commands. Declaration
links point to the facts resolved during checking, including facts inherited
through locale interpretations. Search loads a small index first and fetches
statements and documentation as needed. If a file fails to load, search reports
the failure.

### Publish several libraries in one site

When the root holds a [library](libraries.md), the site spans it and every
library on the library path, with the libraries each requires: the
directories given with `--library-path`, the libraries
[fetched](libraries.md#fetch-the-libraries-yours-requires) into the root, those
of `GRADED_LIBRARY_PATH`, and the directory holding the root. The theories named may belong to any of
them. Each theory is read from the root of the library that owns it, and its
imports are admitted as that library's own check admits them, so a theory
has the verdict its library gives it. One site keeps one search, one library
tree and one catalogue, and links across the libraries, without publishing
a required library's pages again for each library built on it.

Without a theory named, the site documents the root's library and each
library that a `--library-path` entry offers, whole: it documents the
theories from which the
[wiring audit](libraries.md#keep-the-manifest-in-step-with-the-sources)
requires every theory of the library to be reachable, the library's owner or
its namespaces' owners. A subset site names its theories and still reads
every library, so that a catalogue fact of a library it does not show is
found where it belongs and omitted, not reported as missing.

```sh
graded_cli html --root src/mathematics --library-path src/libraries \
  --output _build/site
```

The documentation metadata comes from the root's library. A catalogue fact
is found in the theory of the library that owns it, and a `Subject:` may be
a directory beneath any of the libraries' roots.

A theory's interactive figures are read from `assets/diagrams` beneath the
root of the library that owns the theory, so each library keeps its own
figures. The site publishes the figures of every library it spans in one
`assets/diagrams` directory, each at the path its documentation names, and
pages refer to them by that path. Two libraries may therefore hold a file at
the same path only if its contents are identical, when the site publishes
it once. A file that differs from another library's at the same path stops
publication with a `documentation.asset` error at the figure, naming both
roots: give one of the figures a path of its own, such as a subdirectory
named after its subject. Namespacing the published paths by library would
instead tie every figure's address, and every cached page referring to it,
to the library that holds it.

### Link to a required library's own site

A library published on its own site links the declarations of the libraries
it requires to their sites, rather than publishing their pages again. A
required library gives the address of its site in the `documentation` field
of its [manifest](libraries.md#describe-the-library-in-a-manifest), and
`--documentation-url LIBRARY=ADDRESS` gives or replaces it for one build:

```sh
graded_cli html --root knots \
  --documentation-url mathematics=https://example.org/graded/ --output _build/knots-site
```

The theories of such a library are checked, as the root's imports need
them, but have no page, card or search row in this site. A link to one of
their declarations or theories leads to the page of the same name beneath
the address, `https://example.org/graded/Algebra.Group.Basic.html#…`, as
the site of that library's release lays its pages out; it opens no popup,
whose card is not in this site. A required library with no address, and
every library of the repository, which it publishes in one site, keeps its
pages here. `--documentation-url` names a library the site reads; the
root's own library is always documented here.

### Reuse theory images

Run `make html` to publish the library. The default target checks the
mathematics library, from its owner `Standard`, every library beneath
`src/libraries` (`HTML_LIBRARIES`), and their imports. For a smaller site,
try `make html HTML_THEORIES=Prelude.Unit`.

| Make variable | Default | Purpose |
| --- | --- | --- |
| `HTML` | `_build/html` | Output directory |
| `HTML_LIBRARIES` | `src/libraries` | Directory of the libraries built on the mathematics library that the site spans |
| `HTML_THEORIES` | none | Theories documented with their imports, in place of every library |
| `HTML_ARTEFACTS` | `cache` | Theory image policy |
| `HTML_ARTEFACT_CACHE` | `_build/cache/graded/proofs` | Store shared with the editor and MCP server |
| `HTML_CHECK_JOBS` | 4 | Concurrent theory checks, with half as many additional domains preparing pages |
| `HTML_RENDER_JOBS` | 4 | Concurrent page writers |
| `HTML_TIKZ_JOBS` | 2 | Concurrent TeX and Poppler jobs |
| `HTML_MATHJAX_JOBS` | 4 | Concurrent formula typesetting jobs |
| `HTML_MEMORY_LIMIT_MB` | none | Live-data budget in MiB for checking. Zero disables the budget and the footprint stop |

The lower-level command defaults to images off. To opt into caching, run

```sh
graded_cli html --root my-theories --output _build/example-site \
  --artefacts cache --artefact-cache .graded-cache Example
```

In `cache` mode, Graded can install an entire theory from a matching record,
including the requested theory. The record includes the documentation and
references that the renderer uses. If the record cannot be installed, Graded
elaborates the source and tries stored theorems against the new obligations.
It runs the original proofs where necessary. During checking, the build prints
cache totals every 15 seconds, including whole installs, certificate reuse,
source checks and the common reasons for falling back.

`make html` builds the CLI and language server together. The HTML checker
prints its build, frontend identity and active proof-cache root before checking.
Compare these with **Graded: Show Setup Diagnostics** in VS Code. If the editor
is running an older server, use **Graded: Restart Server** to load the new
executable. Images bearing an older frontend fingerprint can still supply
individual proof certificates when their keys match.
[Trusted theory images](checking.md#trusted-theory-images) explains what
each route trusts and how to read the counters.

Choose `HTML_ARTEFACTS=verify` or `--artefacts verify` to run all proofs
from source and refresh eligible images. Choose `off` to skip both reads
and writes. The CLI option `--cold` also bypasses the separate page cache.

### Profile a publication check

Set `GRADED_HTML_THEORY_PROFILE` to a new file path to record the checker’s
per-theory timings, import edges and image outcomes in JSON Lines. For example,
run `GRADED_HTML_THEORY_PROFILE=/tmp/graded-check.jsonl make html`.

Times are in microseconds from the start of the profile. Garbage collection
samples give the number of completed collections. A finished profile has an
`end` record with outcome `passed` or `failed`. The profile covers checking
and preparation of the data used to render theory pages.

### How publication uses memory and disk

As each theory passes, the checker prepares its pages, declaration cards
and search entries. It releases the checked document and keeps the data
that later theories need to import it. At the end it records which
declarations use each result, finishes the snapshot and writes any pending
theory images. A separate process renders the snapshot without loading the
proof graphs.

The checker dispatches theories in the order a depth-first walk down from
the theories nothing imports finishes them, and drops a theory's checked
entry once every theory importing it has begun. What it holds is the
theories a running theory still imports, which grows with the fan-out of
the library's umbrella theories and not with its size. A theory whose
imports run embedded OCaml keeps its ancestors' documents, and the
ancestors that run OCaml whole, for the extension host that starts
beside it.

The checker reads every theory of the closure at the start to learn its
imports, but keeps the syntax of none it has yet to check: it parses a
theory again, from its source, when it is dispatched.

The declaration cards of a transported declaration are printed in the
theory where its copy was made, so the site keeps that theory's printing
scope. It keeps those of the prelude, of theories importing no other
indexed theory, of theories that declare an interpretation, and of theories
that make a copy no import already has, and no others. Each keeps only the
facts an interpretation transported. Scopes are the one part of this that
grows with the size of the library.

The snapshot and its files can take several gigabytes. Leave space beside
the destination directory. A subsequent run at the same destination removes
abandoned staging and snapshot directories after an interrupted run.

The checker limits concurrent page preparation to 4 MiB of source at a
time. The renderer limits concurrent writes to 64 MiB of page bodies.
It handles an item larger than the corresponding limit on its own.
Large scripts are split into parts of at most 16 MiB under `assets/parts/`,
and the page loads the parts together. This holds for the library tree
(`assets/library-tree.js`), the search entries (`assets/search/entries.js`) and
every shard of the search's terms and text, so no asset of the site has a
fixed ceiling on the size of the library it indexes. The rest of the search
index, `assets/search-index.js`, holds the vocabulary of the library (its
words, theory names and shard keys) in one file of at most 16 MiB; a library
whose vocabulary exceeds that stops publication with a message rather than
writing a truncated index.

Each phase reports live data after collection, heap size, process footprint,
peak sizes, host swap usage and the budget in force. The checker prints
progress regularly. Send `SIGUSR1` to the `graded_cli html` process to
request an immediate report, which includes the same memory figures; it
passes the request to the phase that is running. A checking phase whose
`graded_cli html` process has gone, as when that process was killed
outright, stops within a few seconds.

At 45% of physical memory, the checker collects garbage more often and
compacts the heap at most once a minute. Checking, page preparation and
page writing each reduce concurrency to one under any of these conditions.

- Live data reaches three quarters of the configured budget.
- A full collection confirms that live data plus the runtime's free space
  allowance would occupy 70% of physical memory.
- The process footprint reaches 85% of physical memory.
- The host reports less than 20% of memory available.

The checker prints a line when memory begins to hold work back, saying
which condition holds, and another when it no longer does.

When checking is held back for memory, a server also drops the warm theories
it retains, a quarter at a time, at most once a second, since running fewer
tasks frees none of them.

Without `--memory-limit`, `GRADED_MEMORY_LIMIT_MB` or `HTML_MEMORY_LIMIT_MB`
there is no budget. Under one, checking stops with exit status 4 if confirmed
live data reaches the full budget, or if the process footprint reaches twice the
budget or 80% of physical memory, whichever is less, and stays there after
a compaction. The message says how many theories of the closure were
checked. Their images are written before the process exits, so a second
run with the same proof cache takes them from their images and checks only
the rest. `HTML_MEMORY_LIMIT_MB` (or `--memory-limit`) sets the budget,
and 0 removes both limits. The budget does not cover the memory used by
other processes. `graded_cli check` and `graded_cli audit` have the same
default budget and footprint stop.

### Reuse rendered pages

Graded caches theory and source pages, cards, search rows and tagged
entries under `graded/pages` in `XDG_CACHE_HOME` (`_build/cache` for
`make html`). The key covers the source and its location, transitive
imports, tag registry, presentation and printing code, front end, kernel,
compiler and text library versions.

Each run regenerates information that depends on other theories, including
lists of uses, breadcrumbs, cards without a theory owner and library-wide
pages. It also regenerates root pages and pages for theories that run or
import embedded OCaml. Graded reports and replaces entries with unsafe
ownership or permissions, invalid digests or damaged contents. It removes
entries unused for a month and evicts the least recently used entries
when the cache exceeds 4 GiB.

### Check publication diagnostics

Ordinary publication reports source warnings. Broken anchors, failed
figures and inconsistent catalogue names or grades prevent publication.
`--require-documentation` also rejects declarations that lack required
documentation. `--validate-library` checks the whole library and treats
warnings as errors.
See the [contributor guide](contributing.md#testing) for repository policy.

A whole-library site reports `notation.unused` at each notation declaration
that no theory reads. A subset cannot establish this and omits the warning.

### Select catalogue and tag metadata

A theory root can use `documentation.json` to select its metadata source.

```json
{ "version": 1, "catalogue": "../../docs/library/catalogue.md" }
```

The path is relative to the theory root. This repository uses the handbook
[catalogue](library/catalogue.md) for both notable-result tables and the tag
registry, while source and figure assets stay under `src/mathematics`.
Without this configuration, Graded looks for a root `README.md`. If the
configuration names missing or invalid metadata, publication fails.

Keep `Subject:` names relative to the theory root, or to the root of a
library the site spans. Catalogue fact names and
listed grades must match declarations in the checked closure. A subset site can
omit known owners outside its closure, but misspellings and broken references
inside the closure remain failures. Add theorem-list badges only when the
statement proves the named result. See the
[catalogue coverage notes](library/catalogue.md#catalogue-coverage) for the
criteria.

## Author prose and mathematical figures

Open each declaration's documentation with a sentence that makes sense on
its own. Graded resolves declaration references in the theory where they
appear. In the handbook, use ordinary Markdown links.

Write inline mathematics in `$…$` and displayed mathematics in `$$…$$`.
MathJax typesets the formulas, provides MathML and shares glyphs within a
page. A macro defined in one formula is local to that formula. The handbook
and mathematics site share a private cache of typeset formulas. The cache
removes formulas unused for a month, then evicts the least recently used
entries if it exceeds `--cache-limit` MiB (1024 by default).

| Figure | Author supplies | Publication behaviour |
| --- | --- | --- |
| TikZ | One supported TikZ environment and a caption | TeX and Poppler produce SVG. A rendering error stops publication. |
| Mermaid | A supported diagram type and a caption | The browser draws the diagram and readers can view its source. |
| Interactive | Caption, reviewed local JavaScript path and matching SVG | The SVG is used for print and if the interactive figure fails. The script can use the bundled JSXGraph and Anime.js libraries. |

A figure should explain a mathematical point. Use the shared palette and
styles, and make distinctions visible without relying on colour alone.
Check labels, clipping, light and dark themes, print and reduced motion. The
[figure authoring guide](../src/mathematics/assets/diagrams/README.md) describes the
interactive API and validation rules. Rendered numerical output is not a proof.

TeX can read files even with `-no-shell-escape`. To prevent a drawing from
including private data, Graded runs `pdflatex` under Seatbelt via
`sandbox-exec` on macOS or Bubblewrap (`bwrap`) on Linux. TikZ rendering
requires the appropriate sandbox. TeX has no network access and can write
only in the drawing's working directory. It can read that directory, system
libraries and programs, and the TeX trees and configuration directories
that `kpsewhich` finds through `$TEXMF` and `$TEXMFCNF`. Install any required
package in a TeX tree.

The sandbox is the boundary; the source check is not. Before a drawing is
compiled, Graded refuses control sequences that read or write files, run code,
load packages or build other control sequences, so that a mistake fails early
with a message at the figure. That list cannot make TeX safe, because TeX
can spell the same operation in many ways, and no drawing relies on it: a
drawing is compiled only inside Seatbelt or Bubblewrap, and Graded refuses to
compile one where neither is available. Apple has deprecated `sandbox-exec`,
though it still enforces profiles; if a macOS release removes it, TikZ
rendering stops rather than runs unconfined.

To show figure syntax in a how-to chapter, quote the entire fence as code with
a longer outer fence. An unquoted `tikz`, `mermaid` or `interactive` fence is a
real figure and must have valid assets and a meaningful caption.

## How a build replaces the site

Choose an empty output directory or an existing Graded site. Graded renders
into a temporary directory and replaces the site only after validation. It
records each rename so a later run can finish or undo an interrupted
replacement. The snapshot records fingerprints of the sources and metadata.
Graded checks them before rendering and again before accepting the rendered
site. A mismatch stops publication. MathJax reads only the generated files,
so `graded_cli publish` can install the typeset site without reading the
sources again.

The renderer and `graded_cli publish` use the same procedure to replace
the site. A failed build should leave the old site readable. Keep source
and output directories separate.

Pages support keyboard navigation, visible focus, responsive layouts and
accessible mathematical text. Pages use bundled fonts and scripts. Read the
finished site and check the link and source diagnostics.
