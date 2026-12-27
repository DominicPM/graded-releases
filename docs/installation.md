# Install Graded

You need a Unix-like development environment, Git and [opam](https://opam.ocaml.org/).
For the editor, tests and documentation builds, see [optional tools](#optional-tools).

## 1. Get the source

```sh
git clone https://github.com/DominicPM/graded-releases.git graded
cd graded
```

Run the remaining commands from this directory. The prover's dependencies
are listed in [dune-project](../dune-project), from which Dune generates
[graded.opam](../graded.opam).
[graded.opam.locked](../graded.opam.locked) pins every package they need,
directly or indirectly, at the version development uses.

## 2. Select an OCaml compiler

The prover requires OCaml 5.5.1 or later. Use **5.5.1 with flambda** for
development and local release checks: the build then optimises at `-O3`, and
checks theories with about a tenth fewer instructions than an ordinary
compiler's build. An ordinary compiler builds the same prover without that
optimisation. The
[CMT translator](../bin/cmt_to_graded/README.md) checks the compiler version
and the interface digest of `Stdlib`. Its tests run as part of `make test`.

If you have never used opam, run `opam init` first. To create a switch for
Graded, run

```sh
opam switch create graded ocaml-variants.5.5.1+options ocaml-option-flambda
eval "$(opam env --switch=graded --set-switch)"
ocamlc -version
ocamlopt -config-var flambda
```

The last two commands should print `5.5.1` and `true`. In a new shell, select
the switch again with `eval "$(opam env --switch=graded --set-switch)"`. If
you already have a suitable switch, use its name in place of `graded`.

## 3. Install the prover dependencies

```sh
opam install . --deps-only --locked
```

This installs the versions in `graded.opam.locked`, which development and
release checks use, in the flambda switch of step 2. Add `--with-test` to install the OCaml tools the
implementation tests also need. To take the newest versions your opam
repository offers instead, run
`opam install dune cmarkit mtime uucp zarith`. The prover needs at least
these versions:

| Package | Minimum version | Used for |
| --- | --- | --- |
| Dune | 3.0 | Building and installing the OCaml programs |
| cmarkit | 0.4.0 | Reading Markdown documentation |
| mtime | 2.0 | Monotonic time and deadlines |
| uucp | 18.0.0 | Unicode properties, including documentation search |
| Zarith | 1.14 | Exact arithmetic for generated OCaml solver execution and checked reconstruction |

To change a dependency, edit `dune-project` and run
`opam exec -- dune build graded.opam`. Install the new versions in the
development switch, run `opam lock ./graded.opam` there to regenerate
`graded.opam.locked`, and commit both files with the change.

## 4. Build and verify the executable

```sh
opam exec -- make build
opam exec -- dune exec graded_cli -- --version
```

The version command should print the release, such as `2026-12-27`, and
the build identifier, and exit successfully without loading the mathematics
library. A checkout of a commit other than a release's prints a
development version, the release being prepared followed by `-dev`, such as
`2026-12-27-dev`. The prover and every library in the repository share that
release number. The build puts the checker, language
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

## 6. Make the mathematics library available

Your own theories form a [library](libraries.md) that builds on the
mathematics library in `src/mathematics`. Graded finds it through
`GRADED_LIBRARY_PATH`, so add the checkout's library directories to that
variable in your shell profile:

```sh
export GRADED_LIBRARY_PATH="$PWD/src/mathematics:$PWD/src/libraries"
```

Run this from the checkout, or write the absolute path. `src/libraries`
holds the libraries built on the mathematics library, such as the Sail
language and the Arm model. A library of your own that names
`mathematics` among its requirements then finds it from any directory.
The [first theory tutorial](first-theory.md) sets one up.

To give a library a fixed copy of the mathematics library instead, one that
later edits to the checkout leave unchanged, publish it into a
[library store](libraries.md#fetch-the-libraries-yours-requires) and name
the store in your configuration:

```sh
graded_cli library publish --root src/mathematics --to ~/graded-libraries
mkdir -p "${XDG_CONFIG_HOME:-$HOME/.config}/graded"
echo ~/graded-libraries >>"${XDG_CONFIG_HOME:-$HOME/.config}/graded/library-stores"
```

The store keeps each source file once, by its digest, however many releases
name it. `graded_cli fetch --cold` in a library of your own then copies the
mathematics library into it, as the
[first theory tutorial](first-theory.md#a-library-a-statement-and-a-proof)
shows, and that library needs no `GRADED_LIBRARY_PATH`.

## Optional tools

| What you want to do | Additional setup | Guide |
| --- | --- | --- |
| Run the implementation tests | OCaml 5.5.1, `opam install . --deps-only --locked --with-test`, Python 3, Rust 1.92 with Cargo, Clippy and rustfmt, Node.js and the diagram tools below | [Contributor guide](contributing.md#testing) |
| Build the VS Code extension | VS Code 1.100 or later, Node.js 22 and npm | [Editor setup](editor.md) |
| Publish the handbook | Node.js and npm. The Make target installs the MathJax dependencies if needed. | [Book publication](html.md#publish-the-handbook) |
| Publish diagrams | Node.js, npm, `pdflatex` with TikZ, `pdftocairo` and either Bubblewrap on Linux or `sandbox-exec` on macOS | [Theory site](html.md) |
| Translate the Sail Arm model | Install OCaml 5.4.1 separately and make Z3 available. Run `make sail-toolchain` to set up Sail 0.20.3 in `graded-sail`. | [Sail translator](../bin/sail_to_graded/README.md) |
| Install theory images that another machine checked and signed, or publish them | OpenSSH 8.2 or later, whose `ssh-keygen` is on `PATH`, and a list of trusted builder keys in `~/.config/graded/trusted-builders` | [Signed images](checking.md#trusted-theory-images) |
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
| `make switch` | Create the development switch, `graded` or the one `SWITCH` names, with flambda and the locked dependencies and test tools |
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
| `make bench-synthetic` | Measure checking cost against library size on a synthetic library of `THEORIES` theories |
| `make repl` | Open the OCaml toplevel with Graded and its printers |
| `make sail-toolchain` | Create and check the Sail toolchain |
| `make sail-to-graded`, `make sail-to-graded-test` | Build and test the Sail translator |
| `make sail-arm-sources`, `make sail-arm-model` | Fetch the pinned Arm model and translate it |
| `make sail-arm-check`, `make sail-arm-bench` | Check translation correspondence or measure translation |
| `make sail-riscv-sources`, `make sail-riscv-check` | Fetch the pinned RISC-V model, translate its published configurations and check them |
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
