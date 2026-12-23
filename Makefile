.PHONY: all build test test-integration test-seeds test-cold regenerate-exports editor-test editor-host-test editor-package html book bench bench-checking repl clean \
        sail-toolchain sail-to-graded sail-to-graded-test sail-arm-sources sail-arm-model sail-arm-check sail-arm-record sail-arm-bench \
        arm-to-graded arm-to-graded-test \
        menhir-to-graded menhir-to-graded-test ocaml-parser-sources ocaml-parser-model ocaml-parser-check

# Dune manages its own workers. Concurrent Make recipes would compete for
# the same build-directory lock, including when invoked with make -j.
.NOTPARALLEL:

# Every dune command names this directory as its root. A checkout nested
# inside another, such as a git worktree under .claude/worktrees, would
# otherwise be built by the enclosing project's dune, in its _build.

# html renders documentation from the checked load produced by the generator.
# Library validation and wiring are separate test targets. The Sail translator
# and the AARCHMRS generator are built and tested too: the translator needs the
# graded-sail switch (make sail-toolchain creates it), and without it make
# stops with the toolchain's message naming the fix. The Menhir generator,
# which needs Menhir and MenhirSdk beyond the package's dependencies, is tested
# by make menhir-to-graded-test alone.
all: build test test-integration sail-to-graded-test arm-to-graded-test editor-test html

build:
	opam exec -- dune build --root . @all

# Dune reruns tests when their declared inputs change. Tests that depend on the
# library source tree can rerun after any theory edit.  dune test --force
# reruns everything.  The generated-site suites need the editor's npm project
# and Playwright's Chromium; installing them is a no-op when they are present.
TEST_ENV = GRADED_CORES="$${GRADED_CORES-2}" GRADED_TEST_IMAGES="$${GRADED_TEST_IMAGES-$(CURDIR)/_build/cache/graded/proofs/images}"

test:
	@{ test -d editors/vscode/node_modules/@mathjax/src \
	  && test -x editors/vscode/node_modules/.bin/playwright; } \
	  || npm --prefix editors/vscode ci \
	  || { echo "make test: could not install the editor's npm packages; run npm --prefix editors/vscode ci" >&2; exit 1; }
	@editors/vscode/node_modules/.bin/playwright install chromium \
	  || { echo "make test: could not install Chromium; run editors/vscode/node_modules/.bin/playwright install chromium" >&2; exit 1; }
	$(TEST_ENV) \
	opam exec -- dune test --root .

test-integration:
	$(TEST_ENV) \
	opam exec -- dune build --root . @tests/integration

# The randomised tests under each of SEEDS, where make test uses one fixed
# seed. A failure prints the seed that repeats it.
SEEDS ?= 1 2 3 4 5
test-seeds:
	@for seed in $(SEEDS); do \
	  echo "GRADED_TEST_SEED=$$seed"; \
	  GRADED_TEST_SEED=$$seed $(TEST_ENV) opam exec -- dune build --root . @tests/randomised || exit 1; done

# Tests over small library fixtures, checking the library from source where
# the other targets read its trusted images.
test-cold:
	GRADED_CORES="$${GRADED_CORES-2}" GRADED_TEST_IMAGES= opam exec -- dune build --root . @tests/cold-library

# Regenerates the checked-in solver exports of src/automation/solvers from the
# library: every profiled export and the integer search, or only the one named
# by EXPORT (a profile name without .toml, or integers). Each takes minutes.
# Dune then rebuilds the prover, whose theory images the new exports invalidate.
# An export is stale when the prover refuses a search naming it, or when
# dune build @tests/solver-exports fails.
EXPORT ?=
regenerate-exports:
	opam exec -- dune build --root . ./tests/test_solver_exports.exe ./tests/test_integer_solver_codegen.exe
	@cd tests && if [ "$(EXPORT)" != integers ]; then \
	  GRADED_UPDATE_EXPECTED=1 ../_build/default/tests/test_solver_exports.exe $(EXPORT); fi
	@cd tests && if [ -z "$(EXPORT)" ] || [ "$(EXPORT)" = integers ]; then \
	  GRADED_UPDATE_EXPECTED=1 ../_build/default/tests/test_integer_solver_codegen.exe; fi

editor-test:
	npm --prefix editors/vscode test

# Needs VS Code and a server built for this checkout; GRADED_LSP names another.
editor-host-test:
	npm --prefix editors/vscode run test:host

editor-package:
	npm --prefix editors/vscode ci
	npm --prefix editors/vscode run package

HTML ?= _build/html
HTML_THEORIES ?= Standard
HTML_ARTEFACTS ?= cache
HTML_ARTEFACT_CACHE ?= $(CURDIR)/_build/cache/graded/proofs
# Checking (with the documentation snapshot it freezes beside the checked
# library), page writing, external figure rendering and MathJax have
# different working sets, so each has its own concurrency. The run has a
# live-data budget in MiB: from three quarters of it new work is held back,
# and reaching it stops checking with a message rather than leaving the
# operating system to kill it. 0 sets none.
HTML_CHECK_JOBS ?= 4
HTML_RENDER_JOBS ?= 4
HTML_MEMORY_LIMIT_MB ?= 14000
HTML_TIKZ_JOBS ?= 2
HTML_MATHJAX_JOBS ?= 4

# Build both executables together so they can share whole theory images.
html:
	test -d editors/vscode/node_modules/@mathjax/src || npm --prefix editors/vscode ci
	opam exec -- dune build --root . bin/graded_cli.exe bin/graded_lsp.exe
	@set -e; \
	html_parent=$$(dirname "$(HTML)"); mkdir -p "$$html_parent"; \
	html_stage=$$(mktemp -d "$$html_parent/.graded-html-stage.XXXXXX"); \
	trap 'rm -rf "$$html_stage"' 0; \
	trap 'exit 129' HUP; trap 'exit 130' INT; trap 'exit 143' TERM; \
	XDG_CACHE_HOME="$(CURDIR)/_build/cache" \
	opam exec -- dune exec --root . --no-build graded_cli -- html --memory-limit $(HTML_MEMORY_LIMIT_MB) \
		--jobs $(HTML_CHECK_JOBS) --render-jobs $(HTML_RENDER_JOBS) \
		--tikz-jobs $(HTML_TIKZ_JOBS) --artefacts $(HTML_ARTEFACTS) \
		--artefact-cache "$(HTML_ARTEFACT_CACHE)" --root src/mathematics --output "$$html_stage" \
		--publication-output "$(HTML)" $(HTML_THEORIES); \
	node src/presentation/typeset-site.js "$$html_stage" --jobs $(HTML_MATHJAX_JOBS) \
		--cache "$(CURDIR)/_build/cache/graded/formulas"; \
	opam exec -- dune exec --root . --no-build graded_cli -- publish --stage "$$html_stage" --output "$(HTML)"

# A prose book uses the same renderer, local assets and MathJax pass, with no
# theory checking or implicit library validation.
BOOK ?= _build/book
REPOSITORY_URL ?= https://github.com/DominicPM/graded-releases/blob/main
REPOSITORY_DIRECTORY_URL ?= https://github.com/DominicPM/graded-releases/tree/main

book:
	test -d editors/vscode/node_modules/@mathjax/src || npm --prefix editors/vscode ci
	@set -e; \
	book_parent=$$(dirname "$(BOOK)"); mkdir -p "$$book_parent"; \
	book_stage=$$(mktemp -d "$$book_parent/.graded-book-stage.XXXXXX"); \
	trap 'rm -rf "$$book_stage"' 0; \
	trap 'exit 129' HUP; trap 'exit 130' INT; trap 'exit 143' TERM; \
	XDG_CACHE_HOME="$(CURDIR)/_build/cache" opam exec -- dune exec --root . graded_cli -- book --root docs --output "$$book_stage" --publication-output "$(BOOK)" \
		--repository-root . --repository-url "$(REPOSITORY_URL)" --repository-directory-url "$(REPOSITORY_DIRECTORY_URL)"; \
	node src/presentation/typeset-site.js "$$book_stage" --jobs $(HTML_MATHJAX_JOBS) \
		--cache "$(CURDIR)/_build/cache/graded/formulas"; \
	opam exec -- dune exec --root . graded_cli -- publish --stage "$$book_stage" --output "$(BOOK)"

bench:
	opam exec -- dune exec --root . bench/scaling.exe

# Cold and warm loads: WORKLOAD is standard (the whole library), chain or ml;
# artefacts splits a cold check of THEORY's closure between proofs,
# elaboration and the rest of each theory's check.
JOBS ?= 4
WORKLOAD ?= standard
THEORY ?= Algebra.BigOperators.BigOperators

bench-checking:
	opam exec -- dune exec --root . bench/checking.exe -- "$(JOBS)" "$(WORKLOAD)" src/mathematics "$(THEORY)"

repl: build
	opam exec -- dune ocaml top --root . > _build/repl.ml
	printf '%s\n' '#install_printer Graded.Prelude.pp_type;;' '#install_printer Graded.Prelude.pp_term;;' \
	  '#install_printer Graded.Prelude.pp_thm;;' 'open Graded.Prelude;;' >> _build/repl.ml
	opam exec -- ocaml -init _build/repl.ml

# The Sail translator and the Arm generators are offline generators with their
# own dune projects, left out of the Graded build (bin/dune). The translator
# runs in the graded-sail opam switch, which bin/sail_to_graded/toolchain.sh
# selects and checks itself: a missing or wrong switch, Sail or z3 stops the
# target with the command that fixes it (`toolchain.sh setup` creates the
# switch). See bin/sail_to_graded/README.md.
SAIL_TOOLCHAIN = bin/sail_to_graded/toolchain.sh

# Create the graded-sail switch and install Sail in it (once).
sail-toolchain:
	$(SAIL_TOOLCHAIN) setup

# Build the Sail plugin and the driver's atomic output exchange helper.
sail-to-graded:
	$(SAIL_TOOLCHAIN) exec dune build --root bin/sail_to_graded ./sail_plugin_graded.cmxs ./exchange_output.exe

# The golden tests of the translator, and its unit tests.
sail-to-graded-test: sail-to-graded
	$(SAIL_TOOLCHAIN) exec dune test --root bin/sail_to_graded

# The pinned Arm model: SAIL_SCRATCH is the directory of the saved model, the
# translation and its logs (by default in the build tree), and SAIL_ARM the
# sail-arm checkout, which sail-arm-sources clones at the pinned commit; by
# default it is kept in SAIL_SCRATCH, and another checkout may be named.
SAIL_SCRATCH ?= $(CURDIR)/_build/sail-arm
SAIL_ARM ?= $(SAIL_SCRATCH)/sail-arm
SAIL_ARM_COMMIT = 7d058164

sail-arm-sources:
	test -e "$(SAIL_ARM)/.git" \
	  || { mkdir -p "$$(dirname "$(SAIL_ARM)")" && git clone https://github.com/rems-project/sail-arm "$(SAIL_ARM)"; }
	git -C "$(SAIL_ARM)" checkout --quiet --detach "$(SAIL_ARM_COMMIT)"

# Translate the complete initialized Arm model using the published profile.
# The driver saves the checked Sail model in SAIL_SCRATCH for subsequent runs.
sail-arm-model: sail-to-graded
	env -u SAIL_OUT -u SAIL_SHARDS -u SAIL_FINITE_WIDTHS -u SAIL_IMPLEMENTATION_INTEGERS \
	  -u SAIL_DECODER_PARTS -u SAIL_DECODER_PART_SIZE \
	  SAIL_SCRATCH="$(SAIL_SCRATCH)" SAIL_ARM="$(SAIL_ARM)" \
	  SAIL_ROOTS=all SAIL_REGISTER_INITIALIZERS=true \
	  SAIL_STATE_SHARDS=true SAIL_SQRT_PROFILE=ocaml-rational SAIL_INTEGER_SLICES=lem-word \
	  $(SAIL_TOOLCHAIN) exec bin/sail_to_graded/survey.sh

# Compare the generated theories. The generator also writes TSV coverage and
# naming reports and records the selected Sail source profile and measures.
sail-arm-check: sail-arm-model
	diff -r -x '*.tsv' -x measure_provenance.txt \
	  -x profile_provenance.txt "$(SAIL_SCRATCH)/out" src/mathematics/Language/AArch64/Specification

# Once the generated theories are the translation, record the digests of the
# translator's files and of the theories in bin/sail_to_graded/arm/
# specification.tsv, which dune build @tests/sail-specification checks the
# repository against: a later edit of a theory, or a translator change that
# no full translation has been checked against, then fails that check.
sail-arm-record: sail-arm-check
	opam exec -- dune exec --root . tests/record_sail_specification.exe

# The wall time and peak memory of translating the survey roots and the
# complete initialized model (SAIL_COLD=1 also measures it from Sail source).
sail-arm-bench: sail-to-graded
	SAIL_SCRATCH="$(SAIL_SCRATCH)" SAIL_ARM="$(SAIL_ARM)" $(SAIL_TOOLCHAIN) exec bin/sail_to_graded/bench.sh

# The AARCHMRS-to-Graded generator, in the default switch.
arm-to-graded:
	opam exec -- dune build --root bin/arm_to_graded/aarchmrs

arm-to-graded-test:
	opam exec -- dune test --root bin/arm_to_graded/aarchmrs

# The Menhir-to-Graded generator, in the default switch with Menhir and
# MenhirSdk, and the pinned OCaml parser it translates into
# Language.OCaml.Source: OCAML_PARSER_SCRATCH holds the fetched parser.mly,
# Menhir's .cmly and the generated theories (see
# bin/menhir_to_graded/README.md).
OCAML_PARSER = bin/menhir_to_graded/ocaml-parser.sh
OCAML_PARSER_SCRATCH ?= $(CURDIR)/_build/ocaml-parser

menhir-to-graded:
	opam exec -- dune build --root bin/menhir_to_graded

menhir-to-graded-test:
	opam exec -- dune test --root bin/menhir_to_graded

ocaml-parser-sources:
	$(OCAML_PARSER) sources "$(OCAML_PARSER_SCRATCH)"

ocaml-parser-model: menhir-to-graded
	opam exec -- $(OCAML_PARSER) generate "$(OCAML_PARSER_SCRATCH)"

# Compare the generated theories with the library's.
ocaml-parser-check: menhir-to-graded
	opam exec -- $(OCAML_PARSER) check "$(OCAML_PARSER_SCRATCH)"

clean:
	opam exec -- dune clean --root .
