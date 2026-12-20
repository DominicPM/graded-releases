# Differential testing of the AArch64 model at EL0 (plan stage S5).
#
#   make            build the hardware runner, the generator and the comparer
#   make check      run the seed corpus on this machine and compare it with the
#                   committed expectations; also on the Sail emulator if built
#   make sail       build the Sail C emulator from the pinned model (slow)
#   make corpus     regenerate the two corpora and their expectations
#   make encodings  cross-check the corpus encodings against AARCHMRS and LLVM
#
# There are two corpora: seed, over every generated family including memory
# accesses and faults, and scalar, over the families of the Graded leg,
# without memory accesses or faults (generate --families scalar; see README.md).
#
# The Sail emulator is built in SAIL_BUILD (default _build/sail here) with the
# Sail of the graded-sail opam switch, from the pinned model SAIL_ARM: by
# default the sail-arm checkout that the repository's `make sail-arm-sources`
# clones into its _build/sail-arm. AARCHMRS, which corpus, check and encodings
# need, names an unpacked AARCHMRS release (2026-09, build 868); it has no
# default.

SAIL_ARM ?= $(abspath $(CURDIR)/../../_build/sail-arm/sail-arm)/arm-v9.4-a
SAIL_BUILD ?= $(CURDIR)/$(BUILD)/sail
OPAM_SWITCH ?= graded-sail
SAIL ?= opam exec --switch=$(OPAM_SWITCH) -- sail
SAIL_SHARE ?= $(HOME)/.opam/$(OPAM_SWITCH)/share/sail
HOMEBREW ?= /opt/homebrew

CC = clang
CFLAGS = -std=c11 -O2 -Wall -Wextra -Werror
BUILD = _build

SAIL_SOURCES = prelude decode_start builtins v8_base stubs interrupts interface \
  devices impdefs mem sysregs_autogen sysregs reset instrs32 instrs64 \
  instrs64_sve instrs64_sme decode_end fetch map_clauses event_clauses
SAIL_FILES = $(addprefix $(SAIL_ARM)/src/,$(addsuffix .sail,$(SAIL_SOURCES)))

COMMON = src/state.c
TOOLS = $(BUILD)/run_hardware $(BUILD)/generate $(BUILD)/compare

.PHONY: all check sail corpus encodings clean aarchmrs

all: $(TOOLS)

$(BUILD):
	mkdir -p $@

$(BUILD)/run_hardware: src/run_hardware.c $(COMMON) src/state.h | $(BUILD)
	$(CC) $(CFLAGS) -o $@ src/run_hardware.c $(COMMON)

$(BUILD)/generate: src/generate.c $(COMMON) src/state.h | $(BUILD)
	$(CC) $(CFLAGS) -o $@ src/generate.c $(COMMON)

$(BUILD)/compare: src/compare.c $(COMMON) src/state.h | $(BUILD)
	$(CC) $(CFLAGS) -o $@ src/compare.c $(COMMON)

# The generated model is large: generating and compiling it takes many minutes,
# so both steps run at low priority and only when the model or this entry
# point changes. The C glue is linked separately and rebuilds in seconds.
$(SAIL_BUILD)/armv9.c: sail/difftest.sail $(SAIL_FILES)
	mkdir -p $(SAIL_BUILD)
	cd $(SAIL_BUILD) && nice -n 19 $(SAIL) --memo-z3-path $(SAIL_BUILD)/sail_smt_cache \
	  -c -O --Oconstant-fold --c-no-main --c-generate-header \
	  $(SAIL_FILES) $(CURDIR)/sail/difftest.sail -o $(SAIL_BUILD)/armv9

$(SAIL_BUILD)/armv9.o: $(SAIL_BUILD)/armv9.c
	nice -n 19 $(CC) -O1 -w -DHAVE_SETCONFIG -I $(SAIL_SHARE)/lib -I $(HOMEBREW)/include \
	  -c $< -o $@

$(SAIL_BUILD)/runtime.a: | $(SAIL_BUILD)/armv9.c
	mkdir -p $(SAIL_BUILD)/runtime
	cd $(SAIL_BUILD)/runtime && $(CC) -O2 -w -DHAVE_SETCONFIG -I $(SAIL_SHARE)/lib \
	  -I $(HOMEBREW)/include -c $(SAIL_SHARE)/lib/*.c
	ar rcs $@ $(SAIL_BUILD)/runtime/*.o

$(BUILD)/run_sail: src/run_sail.c $(COMMON) src/state.h $(SAIL_BUILD)/armv9.o $(SAIL_BUILD)/runtime.a | $(BUILD)
	$(CC) -std=c11 -O2 -Wall -Wextra -I $(SAIL_SHARE)/lib -I $(HOMEBREW)/include -o $@ \
	  src/run_sail.c $(COMMON) $(SAIL_BUILD)/armv9.o $(SAIL_BUILD)/runtime.a \
	  -L $(HOMEBREW)/lib -lgmp -lz

sail: $(BUILD)/run_sail

aarchmrs:
	@test -n "$(AARCHMRS)" || { echo "Set AARCHMRS to an unpacked AARCHMRS release (2026-09, build 868)." >&2; exit 1; }

SEED = 20261022
COUNT = 256
SCALAR_COUNT = 64
CORPORA = seed scalar

# Regenerate the seed corpus and its expectations from this machine. Review
# the difference before committing: a changed expectation is a changed
# generator, toolchain, AARCHMRS release or processor, never noise.
corpus: $(TOOLS) aarchmrs
	$(BUILD)/generate --seed $(SEED) --count $(COUNT) > corpus/seed.cases
	$(BUILD)/generate --seed $(SEED) --count $(SCALAR_COUNT) --families scalar > corpus/scalar.cases
	for corpus in $(CORPORA); do \
	  $(BUILD)/run_hardware < corpus/$$corpus.cases > corpus/$$corpus.results && \
	  python3 check_encodings.py $(AARCHMRS) corpus/$$corpus.cases corpus/$$corpus.encodings --update \
	  || exit 1; \
	done

check: $(TOOLS) aarchmrs
	AARCHMRS=$(AARCHMRS) ./check.sh

encodings: aarchmrs
	for corpus in $(CORPORA); do \
	  python3 check_encodings.py $(AARCHMRS) corpus/$$corpus.cases corpus/$$corpus.encodings || exit 1; \
	done

clean:
	rm -rf $(BUILD)
