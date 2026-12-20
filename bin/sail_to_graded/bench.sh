#!/bin/bash
# Measure the translation of the pinned Arm model: the wall time and peak
# resident memory of a translation of the survey roots and of the complete
# model with register initialization, each from the saved model. Without a
# snapshot, the roots run checks and saves it. Run it through the toolchain, as
# `make sail-arm-bench` does:
#
#   toolchain.sh exec bench.sh
#
# SAIL_COLD=1 also measures the complete model directly from Sail source,
# with snapshot serialization disabled. Outputs go to $SAIL_SCRATCH/bench
# (default _build/sail-arm/bench), apart from
# the regenerated specification, and the measurements to its file
# measurements.txt, with separate frontend, backend and serialization times.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
scratch=${SAIL_SCRATCH:-$root/_build/sail-arm}
mkdir -p "$scratch"
scratch=$(cd "$scratch" && pwd)
bench=$scratch/bench
mkdir -p "$bench"
measurements=$bench/measurements.txt
: > "$measurements"

case $(uname) in
  Darwin)
    # Darwin's detailed timing can fail inside a sandbox after the measured
    # command succeeds. Probe it before running a Sail job.
    if /usr/bin/time -l /usr/bin/true >/dev/null 2>&1; then
      timing=(/usr/bin/time -l)
    else
      timing=(/usr/bin/time -p)
    fi ;;
  *) timing=(/usr/bin/time -v) ;;
esac

# Run survey.sh with the given variables, and record its wall time and peak
# resident memory under a name.
measure() {
  local name=$1; shift
  echo "bench.sh: $name" >&2
  if ! env "$@" SAIL_SCRATCH="$scratch" SAIL_OUT="$bench/$name" \
    "${timing[@]}" "$here/survey.sh" 2> "$bench/$name.time" > "$bench/$name.summary"; then
    echo "bench.sh: $name failed; the end of $bench/$name.time:" >&2
    tail -n 8 "$bench/$name.time" >&2
    exit 1
  fi
  {
    echo "$name"
    grep -E "real|maximum resident|Elapsed|Maximum resident" "$bench/$name.time"
    grep -E "^(Sail frontend|Graded backend|Snapshot serialization):" "$bench/$name.summary"
  } >> "$measurements"
}

whole=(SAIL_ROOTS=all SAIL_REQUIRE_COMPLETE=true SAIL_REGISTER_INITIALIZERS=true
       SAIL_SQRT_PROFILE="${SAIL_SQRT_PROFILE:-ocaml-rational}")
measure roots SAIL_COLD= SAIL_ROOTS=
measure whole SAIL_COLD= "${whole[@]}"
if [ -n "${SAIL_COLD:-}" ]; then
  measure whole-cold SAIL_COLD=1 SAIL_SAVE_SNAPSHOT=false "${whole[@]}"
fi
cat "$measurements"
