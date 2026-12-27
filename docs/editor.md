# Work in VS Code

The Goals view shows what remains to prove at the cursor. You can step
through a proof, look up a lemma and insert its name without leaving the editor.

## Install the extension

[Build Graded](installation.md) first. You need VS Code 1.100 or later,
the `code` command on your `PATH` and Node.js 22.
Packaging runs the extension's unit tests.
From the repository root, run

```sh
npm ci --prefix editors/vscode
npm --prefix editors/vscode run package
code --install-extension editors/vscode/graded-theories.vsix
```

Open the repository folder in VS Code. To work on the mathematics library,
add the following setting to the workspace configuration.

```json
{ "graded.theoryRoot": "src/mathematics" }
```

Theory names are relative to this root. For example, `Order/Bounds.grd`
declares `Order.Bounds`. Files outside the root have no theory name in this workspace.
When the root is a [library](libraries.md) built on others, the files of the
libraries it requires have their theory names too, and you can check and step
through them, but research edits change only your library's theories. Set
`graded.libraryPath` when those libraries are neither beside the root,
[fetched](libraries.md#fetch-the-libraries-yours-requires) into it, nor on
`GRADED_LIBRARY_PATH`.

The extension activates when the workspace holds a `.grd` file and starts
`graded_lsp` for a folder when you open one of its theories. It looks for
a build in the workspace or its nearest enclosing Dune project before looking
for an installed command on `PATH`. **Graded: Show Setup Diagnostics** shows
the launch settings and, when available, the running server's build identifier,
front-end identity and active proof cache. The extension notices when the
server executable is rebuilt and offers **Graded: Restart Server**, or does it
for you with `graded.autoRestartOnRebuild`; the status bar turns yellow while
the running server is out of date, and red when it has stopped. Use the command
after changing server settings. Trust the workspace only if you trust
its source, since checking existing `ML` declarations can run code with your
privileges.

## Follow one proof

1. Place the cursor at the statement or proof step and open **Goals**.
2. Read the goal's grade allowance, fixed variables and available facts.
3. Write a method or structured step, then inspect what changed.
4. When the proof finishes, check the recorded theorem grade.

The goal before a local claim and the obligations inside it are separate
steps. Move one step back to see the state before `have`, `show`, `obtain`
or `consider`. A failed step shows its message alongside the remaining goal.
A failed command publishes no declaration. You can still inspect the earlier
successful steps.

Use the toolbar or proof-step strip to move between steps without moving the
editor cursor. In the Goals view, press `[` or `]` to step through a proof,
or Escape to return to the editor. Freeze an earlier state for comparison or
pin up to eight source locations. The view marks pins as stale when they no
longer match the checked source.

## Find and insert what a proof needs

For a method with the `(trace)` modifier, expand **Proof Traces** in the
Goals panel. Each report gives its source file and line, the trace limits
and whether the trace was truncated. Use the arrow keys to browse events
and press Enter on a report to open the method.

| View or action | Use it for |
| --- | --- |
| **Library** | Search visible facts by name, words in the statement or conclusion pattern. You can filter by the goal's grade allowance. |
| **Symbols** | Find a mathematical character by name, abbreviation or code point, including notation active at the cursor |
| Hover | Read a variable's type or a declaration's signature and documentation |
| Go to Definition (Ctrl+click or Cmd+click) | Reach the canonical declaration behind a constant, type or notation |
| Find All References (Shift+F12) | List the uses of a declaration in the theories you have open |
| Go to Symbol in Workspace (Ctrl+T or Cmd+T) | Find a declaration by name in the theories you have open and checked; closed theories are not searched |
| Rename Symbol (F2) | Rename a constant, type or fact, its derived facts and the documentation links to it |
| Completion | Discover facts, methods, bundles and local abbreviations |
| Quick fixes | Correct unknown names and insert missing `qed`/`end` where offered |
| Fix all | Apply the fix of every warning and hint in the file at once (`source.fixAll`, which can run on save) |

The server reads a conclusion pattern as a proposition in scope at the
cursor. Free names outside the goal's variables match any term, so `r ⇒ r`
finds a fact concluding `q ⇒ q`. Abbreviations in scope, such as `?thesis`,
stand for their terms. If the pattern leaves a name's type undetermined,
annotate it as in `(x : nat) + 0 = x`.

Before using a match, check its variables, hypotheses and grade.

References and highlighting follow the declaration that checking resolved, so
a variable of the same name is not a use. Closed theories are not searched.
A rename needs every theory it could affect to be open and checked. If one is
closed, or a name cannot be changed safely, the editor explains why and
changes nothing.

You can navigate goal and fact rows, linked names and collapsed sections
with the keyboard. Press Enter to insert a focused fact's name or follow
a declaration link. The views announce changes to the checking state and
result counts to assistive technology.

## Understand checking progress

The gutter and explorer distinguish pending, checking, checked, paused, failed,
blocked, stopped and outdated source. An edit invalidates affected later
commands. Use the tooltip to distinguish an earlier result from the current
server’s verdict.

While a theory is checked in order, idle cores check the proofs of later
lemmas that do not depend on the lemmas before them. Such a lemma is marked
as running ahead, with a dashed bar in the gutter, until the ordered check
reaches it. Running ahead is not a verdict: a lemma becomes checked or failed
only when the ordered check decides it, and a proof ahead that fails leaves its
lemma pending until then. The diagnostics are those of a check in order.
A check that reuses an earlier one after an edit runs every proof in order.

**Pause Checking**, **Resume Checking** and **Recheck Theory** control the
active document, from the keyboard, the editor's title menu or the command
palette. One key pauses and resumes (see the [key table](../editors/vscode/README.md#commands)).
A pause mark in the status bar shows that edits to a theory already checked
will wait. **Check Theories in Folder** queues closed theories. The
server starts them when no open document is waiting. **Stop Checking Theories**
cancels the queue, after asking if more than 500 theories remain. The server can reuse imports that checked successfully
before cancellation. A folder of more than 500 theories asks for confirmation
before it is queued.

## Configure the language server and editor

| Setting | When to change it |
| --- | --- |
| `graded.serverPath` | Select a local build or an installed language server |
| `graded.autoRestartOnRebuild` | Restart a server by itself when its executable is rebuilt |
| `graded.theoryRoot` | Align theory names with source paths |
| `graded.libraryPath` | Say where the libraries a [library](libraries.md) root requires are, when they are neither beside it nor on `GRADED_LIBRARY_PATH` |
| `graded.jobs` | Limit the number of theories checked at once |
| `graded.memoryLimit` | Limit live data in the major heap (MiB). A value of `null` uses `GRADED_MEMORY_LIMIT_MB` if set, otherwise there is no limit. Use `0` for no limit. |
| `graded.artefacts`, `graded.artefactCache` | Choose the artefact mode, `cache` (trusted theory images) by default, and override the shared store |
| `graded.ocamlc`, `graded.mlSdk` | Override embedded-OCaml compiler/SDK discovery |
| `graded.abbreviations` | Enable LaTeX-like Unicode input such as `\forall` → `∀` |
| `graded.revealGoals` | Control automatic opening of the Goals view |
| `graded.trace.server` | Log the messages exchanged with the server |
| `graded.views.termFont` | Choose mathematical or editor-font term display |

The [extension settings reference](../editors/vscode/README.md#settings) lists
the defaults and explains how to set paths. Server settings take effect
on restart. The [MCP guide](mcp.md) explains how agents attach to the same
authority and how to check its load before starting several long checks.

## Reuse checked imports

In the default `cache` mode, the server shares a private store with
`make html` under `_build/cache/graded/proofs` in the Dune project.
Attached MCP clients use the server's settings.

For an unchanged import, the server can install a whole theory from a
compatible image without elaborating its commands. If only the stored
proofs are usable, the server elaborates the commands again and checks each
stored theorem against its obligation. If that check fails or a stored
theorem is missing, the server runs the proof script. Edited theories and theories that depend on edited
buffers run their own proofs.

To run every proof from source, set `graded.artefacts` to `verify` and
restart the server. This still writes images. Choose `off` to disable both
reading and writing. See [trusted theory images](checking.md#trusted-theory-images)
for the trust assumptions and the meaning of the counts in
`graded_status.artefacts`.

To start a library's language server from a build machine's packs of the
libraries it requires, set `GRADED_REMOTE_CACHE` to the [remote
cache](checking.md#remote-caches) in the environment VS Code starts the
server in, and trust the builder's key in `~/.config/graded/trusted-builders`.
The server fetches the packs once, when it starts. Without the variable it
reads no remote cache.
