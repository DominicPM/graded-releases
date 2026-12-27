.PHONY: all switch build test test-integration test-seeds test-cold test-soak canary check-libraries release-check release-check-cold regenerate-exports editor-test editor-host-test editor-package html book bench bench-checking bench-synthetic repl clean \
        sail-toolchain sail-to-graded sail-to-graded-test sail-arm-sources sail-arm-model sail-arm-check sail-arm-record sail-arm-bench \
        sail-riscv-sources sail-riscv-configurations sail-riscv-model sail-riscv-check \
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

# The development switch: OCaml 5.5.1 with flambda, which the build optimises
# at -O3, and the locked versions of the dependencies and test tools.
SWITCH ?= graded
switch:
	opam switch create $(SWITCH) ocaml-variants.5.5.1+options ocaml-option-flambda --no-switch --yes
	opam install --switch=$(SWITCH) . --deps-only --locked --with-test --yes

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

# Fourteen agents and an editor sharing one research authority, editing and
# checking for 200 rounds each, with the authority's memory sampled between
# rounds. Run it after changing the research server's scheduling, handles or
# memory management; tests/mcp/soak.py describes longer runs.
test-soak:
	opam exec -- dune build --root . @tests/mcp/soak

# The canary theories of tests/canary/theories.txt and the theories the change
# may affect, checked with the unchanged prover, whose _build directory
# BASELINE names, and with this checkout's, and compared: a theory that only
# the baseline checks, or one that has become half as dear again, fails. The
# change is read from the sources the two builds were built from, or is what
# this checkout changes since the revision SINCE names; SELECTED_ONLY=1 checks
# the theories it selects without the list. CANARY_FLAGS passes options such
# as --only THEORY, --users-of METHOD, --plan or --baseline-results; see
# docs/contributing.md.
CANARY_FLAGS ?=
SINCE ?=
SELECTED_ONLY ?=
canary:
	@test -n "$(BASELINE)" || { echo "make canary: set BASELINE to the _build directory of the unchanged prover" >&2; exit 2; }
	opam exec -- dune build --root . bin/graded_mcp.exe bin/graded_cli.exe
	python3 tests/canary/canary.py --baseline "$(BASELINE)" --candidate _build \
	  $(if $(SINCE),--changed-since "$(SINCE)") $(if $(SELECTED_ONLY),--selected-only) $(CANARY_FLAGS)

# Every theory of every library of the repository: src/mathematics, then each
# library of src/libraries after the libraries it requires, as their
# library.json manifests say, each checked from its own root through the
# umbrella of every namespace it owns. The checks share the artefact store,
# so a library reads the images of those it requires. LIBRARY_JOBS sets the
# theories checked at once, LIBRARY_WORKERS the worker processes each check
# spreads them over (docs/checking.md, none by default), LIBRARIES names a
# subset (its requirements are read, not rechecked, when their images are
# current) and LIBRARY_CHECK_FLAGS passes further graded_cli check options,
# such as --cold or --require-documentation.
LIBRARY_JOBS ?= 4
LIBRARY_WORKERS ?=
LIBRARIES ?=
LIBRARY_CHECK_FLAGS ?=
check-libraries:
	opam exec -- dune build --root . bin/graded_cli.exe
	python3 tests/check_libraries.py --jobs "$(LIBRARY_JOBS)" $(if $(LIBRARY_WORKERS),--workers "$(LIBRARY_WORKERS)") \
	  $(foreach library,$(LIBRARIES),--only $(library)) \
	  $(if $(strip $(LIBRARY_CHECK_FLAGS)),-- $(LIBRARY_CHECK_FLAGS))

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
# The site spans the mathematics library and those beneath HTML_LIBRARIES.
# It documents them all unless HTML_THEORIES names theories (docs/html.md).
HTML_LIBRARIES ?= src/libraries
HTML_THEORIES ?=
HTML_ARTEFACTS ?= cache
HTML_ARTEFACT_CACHE ?= $(CURDIR)/_build/cache/graded/proofs
# Checking (with the documentation snapshot it freezes beside the checked
# library), page writing, external figure rendering and MathJax have
# different working sets, so each has its own concurrency. A live-data
# budget in MiB, none by default, can be set: from three quarters of it new
# work is held back, and reaching it, or a footprint of twice it or 80% of
# physical memory, stops checking with a message rather than leaving the
# host to page or kill it.
HTML_CHECK_JOBS ?= 4
HTML_RENDER_JOBS ?= 4
HTML_MEMORY_LIMIT_MB ?=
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
	opam exec -- dune exec --root . --no-build graded_cli -- html $(if $(HTML_MEMORY_LIMIT_MB),--memory-limit $(HTML_MEMORY_LIMIT_MB)) \
		--jobs $(HTML_CHECK_JOBS) --render-jobs $(HTML_RENDER_JOBS) \
		--tikz-jobs $(HTML_TIKZ_JOBS) --artefacts $(HTML_ARTEFACTS) \
		--artefact-cache "$(HTML_ARTEFACT_CACHE)" --root src/mathematics --library-path "$(HTML_LIBRARIES)" --output "$$html_stage" \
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

# The local checks of the release procedure (releases/README.md) on a commit
# without changes to tracked files. When they pass on a commit that did not
# change meanwhile, that commit is recorded in _build/release-gate, which
# bin/release.sh requires before it publishes the commit. Every command they
# run has GRADED_SIGNED_IMAGES=off, so that no image a builder signed is
# admitted, whatever the configuration directory lists, nor any copy of one
# already in a store; this user's own sealed images are still read. Make
# runs a line that invokes $(MAKE) even under make -n, so a dry run is
# stopped before it could record a gate it did not earn.
define release_gate
@test -z "$$(git status --porcelain --untracked-files=no)" \
  || { echo "make $@: commit or set aside the changes to tracked files first" >&2; exit 1; }
@commit=$$(git rev-parse --verify 'HEAD^{commit}') \
  && $(if $(findstring n,$(firstword -$(MAKEFLAGS))),{ echo "make $@: a dry run checks nothing and records no gate" >&2; false; },:) \
  && rm -f _build/release-gate \
  && GRADED_SIGNED_IMAGES=off $(1) \
  && test "$$(git rev-parse --verify 'HEAD^{commit}')" = "$$commit" \
  && test -z "$$(git status --porcelain --untracked-files=no)" \
  && printf '%s\n' "$$commit" > _build/release-gate \
  && echo "make $@: $$commit may be released"
endef

# The gate runs every target of all except html, and the book. The site
# checks and publishes every library in one process, whose memory grows with
# the whole library beyond what a release machine can be assumed to have, so
# it is built separately with make html and does not gate a release.
RELEASE_TARGETS = build test test-integration sail-to-graded-test arm-to-graded-test editor-test book

release-check:
	$(call release_gate,$(MAKE) $(RELEASE_TARGETS))

# The release checks reading no theory image at all, the user's own included:
# the tests' library fixtures check their imports from source. They record the
# same gate.
release-check-cold:
	$(call release_gate,GRADED_TEST_IMAGES= $(MAKE) $(RELEASE_TARGETS))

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

# Checking cost against library size, on an in-memory library shaped like
# the real one: THEORIES theories each importing about IMPORTS others.
THEORIES ?= 2000
IMPORTS ?= 20

bench-synthetic:
	opam exec -- dune exec --root . bench/synthetic.exe -- "$(THEORIES)" "$(IMPORTS)" 4 "$(JOBS)"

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

# The roots of the libraries that hold the generated models, beneath which
# each model's theories lie at the paths their names give (docs/libraries.md).
AARCH64_LIBRARY ?= src/libraries/aarch64
RISCV_LIBRARY ?= src/libraries/riscv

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
	  -x profile_provenance.txt "$(SAIL_SCRATCH)/out" "$(AARCH64_LIBRARY)/Language/AArch64/Specification"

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

# The pinned RISC-V model: SAIL_RISCV is a clean sail-riscv checkout at the
# pinned revision, which sail-riscv-sources clones into the build tree, and
# SAIL_RISCV_CONFIGURATIONS the build directory in which CMake writes the
# upstream configuration matrix. sail-riscv-model translates the two
# published configurations into _build/sail-riscv/matrix, and sail-riscv-check
# translates them afresh and compares the theories with RISCV_LIBRARY's (see
# bin/sail_to_graded/README.md#risc-v-integration).
SAIL_RISCV ?= $(CURDIR)/_build/sail-riscv/source
SAIL_RISCV_COMMIT = 76f1ce3c184797178864b9869963e8b44465889e
SAIL_RISCV_CONFIGURATIONS ?= $(CURDIR)/_build/sail-riscv/config-build
SAIL_RISCV_PUBLISHED = rv32d_v128_e32 rv64d_v256_e64
SAIL_RISCV_MATRIX = env SAIL_RISCV="$(SAIL_RISCV)" SAIL_CONFIG_DIR="$(SAIL_RISCV_CONFIGURATIONS)/config" \
	  RISCV_LIBRARY="$(abspath $(RISCV_LIBRARY))" $(SAIL_TOOLCHAIN) exec bash bin/sail_to_graded/riscv-matrix.sh

sail-riscv-sources:
	test -e "$(SAIL_RISCV)/.git" \
	  || { mkdir -p "$$(dirname "$(SAIL_RISCV)")" && git clone https://github.com/riscv/sail-riscv "$(SAIL_RISCV)"; }
	git -C "$(SAIL_RISCV)" checkout --quiet --detach "$(SAIL_RISCV_COMMIT)"

sail-riscv-configurations:
	cmake -S bin/sail_to_graded/riscv -B "$(SAIL_RISCV_CONFIGURATIONS)" -DSAIL_RISCV_SOURCE="$(SAIL_RISCV)"

sail-riscv-model: sail-to-graded sail-riscv-configurations
	$(SAIL_RISCV_MATRIX) $(SAIL_RISCV_PUBLISHED)

sail-riscv-check: sail-to-graded sail-riscv-configurations
	$(SAIL_RISCV_MATRIX) --check $(SAIL_RISCV_PUBLISHED)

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
