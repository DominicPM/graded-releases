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

Every rendered theory gets a declaration page and a linked source page. The
site also provides subject navigation, search, declaration pop-ups and a guide
to grades. Umbrella theories introduce their subjects and link to the original
declarations.

Source links land on numbered lines and highlight their commands. Declaration
links point to the facts resolved during checking, including facts inherited
through locale interpretations. Search loads a small index first and fetches
statements and documentation as needed. If a file fails to load, search reports
the failure.

### Reuse theory images

Run `make html` to publish the library. The default target checks `Standard`
and its imports. For a smaller site, try `make html HTML_THEORIES=Prelude.Unit`.

| Make variable | Default | Purpose |
| --- | --- | --- |
| `HTML` | `_build/html` | Output directory |
| `HTML_ARTEFACTS` | `cache` | Theory image policy |
| `HTML_ARTEFACT_CACHE` | `_build/cache/graded/proofs` | Store shared with the editor and MCP server |
| `HTML_CHECK_JOBS` | 4 | Concurrent theory checks, with half as many additional domains preparing pages |
| `HTML_RENDER_JOBS` | 4 | Concurrent page writers |
| `HTML_TIKZ_JOBS` | 2 | Concurrent TeX and Poppler jobs |
| `HTML_MATHJAX_JOBS` | 4 | Concurrent formula typesetting jobs |
| `HTML_MEMORY_LIMIT_MB` | 14000 | Live-data budget in MiB for checking. Zero disables the budget |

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
peak sizes and host swap usage. The checker prints progress regularly.
Send `SIGUSR1` to request an immediate report.

At 45% of physical memory, the checker collects garbage more often and
compacts the heap at most once a minute. Checking, page preparation and
page writing each reduce concurrency to one under any of these conditions.

- Live data reaches three quarters of the configured budget.
- A full collection confirms that live data plus the runtime's free space
  allowance would occupy 70% of physical memory.
- The process footprint reaches 85% of physical memory.
- The host reports less than 20% of memory available.

When checking is held back for memory, a server also drops the warm theories
it retains, a quarter at a time, at most once a second, since running fewer
tasks frees none of them.

Checking stops if confirmed live data reaches the full budget. This budget
does not cover every allocation or the memory used by other processes.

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

Keep `Subject:` names relative to the theory root. Catalogue fact names and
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
