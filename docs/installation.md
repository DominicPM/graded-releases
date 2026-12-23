# Install Graded

You need a Unix-like development environment, Git and [opam](https://opam.ocaml.org/).
For the editor, tests and documentation builds, see [optional tools](#optional-tools).

## 1. Get the source

```sh
git clone https://github.com/DominicPM/graded-releases.git graded
cd graded
```

Run the remaining commands from this directory. The prover's dependencies
are listed in [dune-project](../dune-project).

## 2. Select an OCaml compiler

The prover requires OCaml 5.5.1 or later. Use **5.5.1** for development and
local release checks. The
[CMT translator](../bin/cmt_to_graded/README.md) checks the compiler version
and the interface digest of `Stdlib`. Its tests run as part of `make test`.

If you have never used opam, run `opam init` first. To create a switch for
Graded, run

```sh
opam switch create graded ocaml-base-compiler.5.5.1
eval "$(opam env --switch=graded --set-switch)"
ocamlc -version
```

The last command should print `5.5.1`. In a new shell, select the switch
again with `eval "$(opam env --switch=graded --set-switch)"`. If you already
have a suitable switch, use its name in place of `graded`.

## 3. Install the prover dependencies

```sh
opam install dune cmarkit mtime uucp zarith
```

| Package | Minimum version | Used for |
| --- | --- | --- |
| Dune | 3.0 | Building and installing the OCaml programs |
| cmarkit | 0.4.0 | Reading Markdown documentation |
| mtime | 2.0 | Monotonic time and deadlines |
| uucp | 18.0.0 | Unicode properties, including documentation search |
| Zarith | 1.14 | Exact arithmetic for generated OCaml solver execution and checked reconstruction |

For the pinned development dependencies, use Dune 3.24.2,
cmarkit 0.4.0, mtime 2.2.0, uucp 18.0.0 and Zarith 1.14.

## 4. Build and verify the executable

```sh
opam exec -- make build
opam exec -- dune exec graded_cli -- --version
```

The version command should print the build identifier and exit successfully
without loading the mathematics library. The build puts the checker, language
server and MCP endpoint in `_build/default/bin/`.

The [first theory tutorial](first-theory.md) uses installed commands. If you
are contributing to the repository, read the
[checked editing workflow](../AGENTS.md#checked-mathematics-workflow) before
changing a `.grd` file.

## 5. Install the commands

Install the commands if you want to run them by name outside the checkout.

```sh
opam exec -- dune install
graded_cli --version
```

This installs `graded_cli`, `graded_lsp` and `graded_mcp` into the active opam
switch. During development you can instead use `opam exec -- dune exec NAME --`
where a guide writes `NAME`.

To load theories with `ML` blocks using an installed executable, pass
`--ml-sdk /absolute/path/to/graded/_build/default/src` to locate the SDK
in the build directory. You can check the mathematics library without this
option. See [OCaml proof methods](embedding.md#proof-methods-in-ocaml) for
details of how Graded runs and checks embedded code.

## Optional tools

| What you want to do | Additional setup | Guide |
| --- | --- | --- |
| Run the implementation tests | OCaml 5.5.1, `opam install ocamlfind ocamlformat`, Python 3, Rust 1.92 with Cargo, Clippy and rustfmt, Node.js and the diagram tools below | [Contributor guide](contributing.md#testing) |
| Build the VS Code extension | VS Code 1.100 or later, Node.js 22 and npm | [Editor setup](editor.md) |
| Publish the handbook | Node.js and npm. The Make target installs the MathJax dependencies if needed. | [Book publication](html.md#publish-the-handbook) |
| Publish diagrams | Node.js, npm, `pdflatex` with TikZ, `pdftocairo` and either Bubblewrap on Linux or `sandbox-exec` on macOS | [Theory site](html.md) |
| Translate the Sail Arm model | Install OCaml 5.4.1 separately and make Z3 available. Run `make sail-toolchain` to set up Sail 0.20.3 in `graded-sail`. | [Sail translator](../bin/sail_to_graded/README.md) |
| Run the AARCHMRS generator | `opam install yojson` in the main switch | [AARCHMRS generator](../bin/arm_to_graded/aarchmrs/README.md) |
| Regenerate the OCaml parser theories | `opam install menhir.20260209 menhirSdk.20260209` | [Menhir generator](../bin/menhir_to_graded/README.md) |

The isolated OCaml worker uses the compiler recorded in its SDK. Use
`--ocamlc` if you need to select another compiler.

## Build target reference

For the prover alone, use `opam exec -- make build`. The default target
also runs the implementation and integration tests, tests the Sail and
AARCHMRS generators and the editor, and publishes the mathematics site.
Menhir has a separate test target.

| Target | Result or purpose |
| --- | --- |
| `make build` | Build the prover and its tools |
| `make test` | Run implementation tests incrementally. The target needs Node.js, `pdflatex` and `pdftocairo`. It installs the editor's npm packages and Playwright's Chromium if needed. |
| `make test-integration` | Run library style and wiring checks and the longer implementation tests described in the contributor guide. |
| `make test-seeds` | Repeat the randomised tests under each seed in `SEEDS`. |
| `make test-cold` | Run a few library tests with their imports checked from source. |
| `make editor-test` | Run the extension tests. Install the npm packages and Chromium first. |
| `make editor-host-test` | Run an extension host in VS Code against the language server |
| `make editor-package` | Install npm dependencies, run the unit tests and package the extension. |
| `make book` | Publish and typeset this handbook in `_build/book` |
| `make html` | Publish and typeset the mathematics site in `_build/html` |
| `make bench` | Run the scaling benchmarks |
| `make bench-checking` | Compare checking with cold and warm caches using `JOBS`, `WORKLOAD` and `THEORY` |
| `make repl` | Open the OCaml toplevel with Graded and its printers |
| `make sail-toolchain` | Create and check the Sail toolchain |
| `make sail-to-graded`, `make sail-to-graded-test` | Build and test the Sail translator |
| `make sail-arm-sources`, `make sail-arm-model` | Fetch the pinned Arm model and translate it |
| `make sail-arm-check`, `make sail-arm-bench` | Check translation correspondence or measure translation |
| `make arm-to-graded`, `make arm-to-graded-test` | Build and test the AARCHMRS generator |
| `make menhir-to-graded`, `make menhir-to-graded-test` | Build and test the Menhir generator |
| `make ocaml-parser-model`, `make ocaml-parser-check` | Translate the pinned OCaml parser, or compare the translation with the library |
| `make`, `make all` | Build the prover, run the implementation and integration tests, test the Sail and AARCHMRS generators and the editor, and publish the mathematics site |

Use `opam exec --` with Make/Dune commands so they run in the selected switch.
Testing policy and the distinction between an implementation test, a checked
edit and whole-library validation are explained in the
[contributor guide](contributing.md#testing).

## When setup fails

- If `ocamlc -version` names a different compiler, select the intended opam
  switch and refresh the shell environment before rebuilding.
- If a command is absent from `PATH`, use its Dune invocation or install it into
  the selected switch.
- If the Sail translator reports a missing toolchain, follow its setup
  instructions. You can build the prover by itself with `make build`.
- If an editor starts an older server, inspect its resolved executable path and
  restart it after rebuilding. The [editor guide](editor.md) describes setup
  diagnostics.
