#!/bin/bash
# Run through toolchain.sh exec. Survey the pinned complete RISC-V project;
# SAIL_CONFIG supplies the compile-time upstream JSON configuration.
# SAIL_ROOTS optionally selects a comma-separated slice of functions.
# SAIL_ALLOW_PARTIAL=true writes theories for incomplete roots; otherwise they are refused.
# SAIL_ENUM_DISPATCH optionally names enum dispatchers to split.
# SAIL_SHARDS optionally supplies the function theories and their roots.
# SAIL_DECODER_PARTS optionally selects exact rewritten Sail names for sharding.
# SAIL_THEORY_PREFIX chooses the namespace for the generated theories.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
scratch=${SAIL_SCRATCH:-$root/_build/sail-riscv}
source=${SAIL_RISCV:-$scratch/source}
pinned=76f1ce3c184797178864b9869963e8b44465889e
plugin=$here/_build/default/sail_plugin_graded.cmxs
digest_source=$here/_build/default/front_digest.ml
exchange_output=$here/_build/default/exchange_output.exe
. "$here/survey-output.sh"

if [ ! -f "$source/model/riscv.sail_project" ]; then
  echo "riscv-survey.sh: missing model; clone https://github.com/riscv/sail-riscv into $source and checkout $pinned." >&2
  exit 1
fi
source=$(cd "$source" && pwd)
if [ "$(git -C "$source" rev-parse HEAD)" != "$pinned" ]; then
  echo "riscv-survey.sh: model revision differs from $pinned." >&2
  exit 1
fi
if [ -n "$(git -C "$source" status --porcelain --untracked-files=normal)" ]; then
  echo "riscv-survey.sh: model checkout has local changes; use the unmodified pinned input." >&2
  exit 1
fi
if [ ! -f "$plugin" ] || [ ! -f "$digest_source" ]; then
  echo "riscv-survey.sh: build the plugin with make sail-to-graded." >&2
  exit 1
fi
if [ -z "${SAIL_CONFIG:-}" ] || [ ! -f "$SAIL_CONFIG" ]; then
  echo "riscv-survey.sh: set SAIL_CONFIG to an upstream JSON configuration; formal targets require concrete widths." >&2
  exit 1
fi
configuration=(--config "$SAIL_CONFIG")
selection=()
if [ -n "${SAIL_ROOTS:-}" ]; then selection+=(--graded-slice "$SAIL_ROOTS"); fi
if [ -n "${SAIL_ENUM_DISPATCH:-}" ]; then selection+=(--graded-enum-dispatch "$SAIL_ENUM_DISPATCH"); fi
if [ -n "${SAIL_FINITE_WIDTHS:-}" ]; then selection+=(--graded-finite-widths "$SAIL_FINITE_WIDTHS"); fi
if [ -n "${SAIL_SHARDS:-}" ]; then selection+=(--graded-shards "$SAIL_SHARDS"); fi
if [ -n "${SAIL_DECODER_PARTS:-}" ]; then
  selection+=(--graded-decoder-parts "$SAIL_DECODER_PARTS")
  if [ -n "${SAIL_DECODER_PART_SIZE:-}" ]; then
    selection+=(--graded-decoder-part-size "$SAIL_DECODER_PART_SIZE")
  fi
fi
case "${SAIL_REGISTER_INITIALIZERS:-false}" in
  true) selection+=(--graded-register-initializers) ;;
  false) ;;
  *) echo "riscv-survey.sh: SAIL_REGISTER_INITIALIZERS must be true or false." >&2; exit 1 ;;
esac
case "${SAIL_ALLOW_PARTIAL:-false}" in
  true) selection+=(--graded-allow-partial) ;;
  false) ;;
  *) echo "riscv-survey.sh: SAIL_ALLOW_PARTIAL must be true or false." >&2; exit 1 ;;
esac
platform=(--graded-experimental-extensions "${SAIL_EXPERIMENTAL_EXTENSIONS:-source}"
          --graded-hex-input "${SAIL_HEX_INPUT:-source}")
if [ -n "${SAIL_EXTERNAL_EVENTS:-}" ]; then platform+=(--graded-external-events "$SAIL_EXTERNAL_EVENTS"); fi
if [ -n "${SAIL_EXTERNAL_QUERIES:-}" ]; then platform+=(--graded-external-queries "$SAIL_EXTERNAL_QUERIES"); fi
case "${SAIL_LEM_DIAGNOSTICS:-false}" in
  true) platform+=(--graded-lem-diagnostics) ;;
  false) ;;
  *) echo "riscv-survey.sh: SAIL_LEM_DIAGNOSTICS must be true or false." >&2; exit 1 ;;
esac
configuration_key=$(shasum -a 256 "$SAIL_CONFIG" | awk '{print $1}')
frontend_key=$(sed -n 's/^let value = "\([0-9a-f]*\)"$/\1/p' "$digest_source")
if [ -z "$frontend_key" ]; then
  echo "riscv-survey.sh: missing frontend digest; rebuild the plugin." >&2
  exit 1
fi
mkdir -p "$scratch"
scratch=$(cd "$scratch" && pwd)
trap survey_output_cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
survey_output_begin "$scratch" "${SAIL_OUT:-}"
# The compiler validates every recorded snapshot input before reusing it.
# Use separate scratch directories for concurrently surveyed configurations.
snapshot=$scratch/model-$pinned-$frontend_key-$configuration_key.saved
model=(--graded-save-ast "$snapshot" --all-modules "$source/model/riscv.sail_project")
if [ -f "$snapshot" ] && [ -z "${SAIL_COLD:-}" ]; then
  model=(--graded-load-ast "$snapshot")
fi
sail --plugin "$plugin" --graded --graded-progress \
  --memo-z3 --memo-z3-path "$scratch/sail_smt_cache" \
  --graded-theory-prefix "${SAIL_THEORY_PREFIX:-Language.RISCV.Specification}" \
  --graded-source-root "$source" \
  --graded-library "$here/library.tsv" \
  --graded-names "$here/riscv/names.tsv" \
  --graded-output-dir "$destination" \
  --strict-var --strict-bitvector --strict-exponentials --require-version 0.20.3 \
  "${platform[@]}" ${selection[@]+"${selection[@]}"} "${configuration[@]}" "${model[@]}" \
  > "$scratch/translate.log" 2>&1 || {
    status=$?
    tail -n 20 "$scratch/translate.log" >&2
    survey_output_report_incomplete
    exit "$status"
  }
survey_output_install "$exchange_output"
echo "riscv-survey.sh: wrote $out; diagnostics in $scratch/translate.log"
