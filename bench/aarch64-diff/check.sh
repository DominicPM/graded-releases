#!/bin/sh
# The regression test: run each corpus on this machine's processor and, if it
# is built, on the Sail emulator, and compare both with the committed
# expectations; then cross-check the corpus encodings. Any difference fails.
set -eu
cd "$(dirname "$0")"
: "${AARCHMRS:?set AARCHMRS to an unpacked AARCHMRS release (2026-09, build 868)}"

status=0
[ -x _build/run_sail ] || echo "check: the Sail emulator is not built (make sail); hardware only"
for corpus in seed scalar; do
  ./_build/run_hardware < corpus/$corpus.cases > _build/$corpus.hardware
  ./_build/compare corpus/$corpus.results _build/$corpus.hardware || status=1
  if [ -x _build/run_sail ]; then
    ./_build/run_sail < corpus/$corpus.cases > _build/$corpus.sail
    ./_build/compare --hardware corpus/$corpus.results _build/$corpus.sail || status=1
  fi
  python3 check_encodings.py "$AARCHMRS" corpus/$corpus.cases corpus/$corpus.encodings || status=1
done
exit $status
