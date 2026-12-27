# Graded Theories for VS Code

The extension shows proof goals at the cursor, tracks checking progress
and lets you search the library and insert mathematical symbols. See the
[VS Code guide](https://github.com/DominicPM/graded-releases/blob/HEAD/docs/editor.md)
for a tour of the views.

## Install

[Build Graded](https://github.com/DominicPM/graded-releases/blob/HEAD/docs/installation.md)
and install VS Code 1.100 or later and Node.js 22.
Make sure the `code` command is on your `PATH`. From the repository root, run

```sh
npm ci --prefix editors/vscode
npm --prefix editors/vscode run package
code --install-extension editors/vscode/graded-theories.vsix
```

To check this repository's library, open the checkout as the workspace and set
`"graded.theoryRoot": "src/mathematics"`. The root is the directory containing
the top-level theory directories.

The extension activates when the workspace holds a `.grd` file, so the
commands, the Explorer's folder menu and its checking marks are there before
you open a theory. It starts a language server for a workspace folder when you
open one of its theories. It looks for `_build/default/bin/graded_lsp.exe` in
the workspace or its nearest enclosing Dune project, then for `graded_lsp` on
your `PATH`. If it cannot start the server, the message names the build command,
`opam exec -- make build`, run in the Graded checkout.
The extension is disabled in untrusted workspaces because checking `ML` blocks
runs their OCaml code with your privileges.

## Settings

| Setting | Default | Meaning |
| --- | --- | --- |
| `graded.theoryRoot` | `.` | Theory directory, relative to the workspace. The theory `Demo.Example` is `Demo/Example.grd` beneath it. Use `src/mathematics` for this repository's library. |
| `graded.libraryPath` | `[]` | Where to find the libraries a library root requires, searched in order before `GRADED_LIBRARY_PATH` and the directory holding the root: each a library's root or a directory of library roots, relative to the workspace. |
| `graded.serverPath` | empty | Language server executable. Leave empty to discover the executable as described above. |
| `graded.jobs` | `0` | Theories checked at once. Use `0` for the available CPU domains or `1` to check one at a time. |
| `graded.memoryLimit` | `null` | Limit on live data in the major heap (MiB) for the server and attached agents. `null` uses `GRADED_MEMORY_LIMIT_MB` if set. `0` disables the limit. The server checks the limit cooperatively and cannot interrupt native code. |
| `graded.artefacts` | `cache` | `cache` reuses trusted images of unchanged imports and writes new images after source checks. `verify` writes images but never reads them. `off` disables both operations. |
| `graded.artefactCache` | empty | Private theory image directory. Relative paths resolve against the workspace. Leave empty to share the default store with `make html` at `_build/cache/graded/proofs` in the Dune project containing the theory root. |
| `graded.ocamlc` | empty | OCaml compiler for `ML` blocks. Leave empty to use the compiler that built the worker SDK. |
| `graded.mlSdk` | empty | Dune `src` build directory holding the worker SDK. Leave empty to use the SDK beside the server. |
| `graded.abbreviations` | `true` | Replace a LaTeX-like abbreviation such as `\forall` by its symbol as you type. |
| `graded.revealGoals` | `true` | Show the Goals view the first time a theory becomes active in a window. |
| `graded.autoRestartOnRebuild` | `false` | Restart a folder's server by itself, with a notice, when its executable is rebuilt. Otherwise Graded offers the restart. |
| `graded.trace.server` | `off` | Log messages in the Graded output channel. Use `messages` for names only or `verbose` for contents as well. |
| `graded.views.termFont` | `mathematical` | Typeset terms in STIX Two with italic variables. Use `editor` to display terms in the editor's font. |

Use `${workspaceFolder}` in paths to refer to the workspace directory.
The language server reads its settings when it starts. VS Code offers to
restart the server when you change a server setting. **Graded: Show Setup
Diagnostics** reports the effective configuration.

For unchanged imports the server can restore a complete theory from a
compatible image without elaborating the source. If only the stored proofs
are usable, it elaborates the source and checks each stored theorem against
the corresponding obligation. It runs the proof script if reuse fails.
Edited theories and publication targets run their proofs from source.
Attached MCP clients use the editor server’s settings. See
[trusted theory images](https://github.com/DominicPM/graded-releases/blob/HEAD/docs/checking.md#trusted-theory-images).

## Checking and inspecting proofs

The Goals view follows the cursor through checked proof states. Stop following
to inspect a step, freeze a state to retain a snapshot, or pin a source location
to compare it with the state at the cursor. If a command fails, you can
still inspect the states from the earlier successful commands.

Hover a declaration for its statement and documentation. Printed type aliases
in proof states show their instantiated expansion on hover. Go to Definition
opens the alias declaration. Find All References (Shift+F12) lists the uses
of a declaration in the open theories, and Rename Symbol (F2) changes its
name wherever checking resolved it, or explains why it cannot. Semantic highlighting uses the checked context,
while the TextMate grammar supplies highlighting before checking completes.

The status bar shows each stage of checking, and turns red when a folder's
server has stopped or could not start, and yellow when it has not answered
for half a minute or its executable has been rebuilt since it started. Click it
to restart the server.

- During discovery, `Graded: finding imports (523 of 1200 read) — Sets.ZFC.Pairs.Basic`
  names the last theory read. The total grows as the server finds more imports.
- During loading, `Graded: loading imports (81 of 11288) — Data.Tree.Rose +2`
  means that the server is checking three theories. The tooltip names them all.
- Once the imports are ready, the count tracks commands in the active theory.

Use **Pause Checking**, **Resume Checking** or **Recheck Theory** for the
active file. To check a folder under the theory root, choose **Check Theories
in Folder** in the Explorer or the command palette. The server starts queued
checks when no open document is waiting. The Explorer shows individual
results. Click the count in the status bar to stop the remaining checks.
Checking a folder of more than 500 theories, such as the whole library, or
stopping with as many still to check, asks for confirmation first.

Hover mathematics is typeset on a thread of its own, so that loading the
typesetter never stalls other extensions, and each formula keeps its TeX as
alternative text for screen readers. The server also offers a **Fix all** code
action of kind `source.fixAll`, which applies the fix of every warning and hint
in the file at once. To run it when saving, set
`"editor.codeActionsOnSave": { "source.fixAll": "explicit" }`.

Checking states are kept between windows in the workspace's storage directory,
written without blocking the editor at least once a minute during a long check
and when the window closes, so that a window that VS Code kills loses little.

## Rebuilding and agent access

The extension looks at each running server's executable. When a rebuild
replaces it with another build, it offers **Restart Server** in a notification
and marks the status bar; with `graded.autoRestartOnRebuild` it restarts the
server itself and says so. A server that failed to start is started again as
soon as its executable appears. Otherwise, restart the language server after
rebuilding the native tools. MCP servers
reattach automatically if the new server supports their bridge protocol.
Otherwise they run independently and report the reason on standard error
and in `graded_status.fallback`. Private proof handles belong to one
connection. You can restore saved checkpoints by replaying their proofs if
the sources they name are unchanged.

MCP proof exploration runs in private branches. To publish a source edit,
prepare it with `graded_commit` and write it to disk with `graded_apply`. The server refuses destinations with unsaved
editor changes. Use Git to commit the resulting files. See
[Proving with agents](https://github.com/DominicPM/graded-releases/blob/HEAD/docs/mcp.md) for
validation receipts, batch recovery and checkpoint details.

## Commands

| Command | Keys |
| --- | --- |
| Graded: Show Goals | Ctrl/Cmd+Alt+G (Shift+Alt+G on Windows) |
| Graded: Previous Proof Step, Next Proof Step | Alt+, and Alt+. (Ctrl+Cmd+, and Ctrl+Cmd+. on a Mac) |
| Graded: Choose Proof Step, Freeze Proof State, Pin Proof Location, Copy Proof State, Go to Proof State Source | Goals title menu |
| Graded: Follow the Cursor, Stop Following the Cursor | Goals toolbar |
| Graded: Search Theorems | Ctrl/Cmd+Alt+L (Shift+Alt+L on Windows and Linux, where Ctrl+Alt+L locks the screen) |
| Graded: Clear Search | Library toolbar |
| Graded: Refresh Notation in Scope | Symbols view |
| Graded: Insert Symbol | Command Palette, choosing a symbol by its name or abbreviation, or the Symbols view |
| Graded: Pause Checking, Resume Checking | Ctrl/Cmd+Alt+P for whichever applies (Shift+Alt+P on Windows), or the editor's title menu |
| Graded: Recheck Theory | Ctrl/Cmd+Alt+U (Shift+Alt+U on Windows), or the editor's title menu |
| Graded: Check Theories in Folder | Explorer folder menu |
| Graded: Stop Checking Theories | Ctrl/Cmd+Alt+X (Shift+Alt+X on Windows) while theories are being checked, or the status bar's theory count |
| Graded: Restart Server, Show Setup Diagnostics | |

## Development

In `editors/vscode`, run `npm run test:unit` to build the extension, check its
scripts and run the unit tests. `npm test` also runs the layout tests in
`test/layout`, which need Chromium: install it with
`node_modules/.bin/playwright install chromium`. The tests are all in `test`,
where a bare `node --test` finds them; the scripts that need a build, a
package or VS Code itself are in `scripts`. From the repository root, `make editor-host-test` runs
VS Code against the local language server. Set `GRADED_LSP` or
`VSCODE_EXECUTABLE` to select a different server or editor. To pass arguments
to VS Code, run `npm run test:host -- ARGUMENTS` in `editors/vscode`.

The extension's keys keep clear of VS Code's own defaults, which
`test/vscode-keybindings.json` lists for each platform. After a VS Code
release, `node scripts/vscode-keybindings.js` rewrites it from the installed
VS Code, and `test/keybindings.test.js` checks the keys against it.
