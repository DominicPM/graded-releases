#!/bin/bash
# Run through toolchain.sh exec. Translate the full pinned RISC-V project
# for each upstream configuration, or for the configuration names given.
# With --check, compare the regenerated theories with the published ones,
# beneath the library root RISCV_LIBRARY, by default src/libraries/riscv.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
scratch=${SAIL_MATRIX_ROOT:-$root/_build/sail-riscv/matrix}
configurations=${SAIL_CONFIG_DIR:-$root/_build/sail-riscv/config-build/config}
export SAIL_RISCV=${SAIL_RISCV:-$root/_build/sail-riscv/source}

check=false
if [ "${1:-}" = --check ]; then
  check=true
  shift
fi

if [ "$#" -eq 0 ]; then
  for xlen in 32 64; do
    for vlen in 64 128 256 512; do
      for elen in 32 64; do
        set -- "$@" "rv${xlen}d_v${vlen}_e${elen}"
      done
    done
  done
fi
configuration_name='^rv(32|64)d_v(64|128|256|512)_e(32|64)$'
theory_prefix() {
  if [ "$1" = rv64d_v256_e64 ]; then
    printf '%s\n' Language.RISCV.Specification
  else
    [[ $1 =~ $configuration_name ]]
    printf 'Language.RISCV.Configurations.RV%sD%sE%s\n' "${BASH_REMATCH[1]}" "${BASH_REMATCH[2]}" "${BASH_REMATCH[3]}"
  fi
}

library=${RISCV_LIBRARY:-$root/src/libraries/riscv}
library_directory() {
  printf '%s/%s\n' "$library" "$(printf '%s' "$1" | tr . /)"
}

for config in "$@"; do
  if ! [[ $config =~ $configuration_name ]] || [ ! -f "$configurations/$config.json" ]; then
    printf 'riscv-matrix.sh: missing upstream configuration %s in %s\n' "$config" "$configurations" >&2
    exit 1
  fi
  if "$check" && [ ! -d "$(library_directory "$(theory_prefix "$config")")" ]; then
    printf 'riscv-matrix.sh: no published theory directory for %s\n' "$config" >&2
    exit 1
  fi
done

mkdir -p "$scratch"
scratch=$(cd "$scratch" && pwd)
configurations=$(cd "$configurations" && pwd)
if [ -z "${SAIL_SHARDS:-}" ]; then
  SAIL_SHARDS=$here/riscv/shards.tsv
  : "${SAIL_DECODER_PARTS=encdec_backwards,encdec_backwards_matches}"
fi
export SAIL_SHARDS SAIL_DECODER_PARTS
if "$check"; then
  regenerated=$(mktemp -d "$scratch/check.XXXXXXXX")
  trap 'rm -rf "$regenerated"' EXIT
fi

. "$here/riscv/profile.sh"

export SAIL_ROOTS= SAIL_REGISTER_INITIALIZERS=true
export SAIL_HEX_INPUT=ocaml SAIL_ENUM_DISPATCH=currentlyEnabled,hartSupports
export SAIL_FINITE_WIDTHS="${memory_widths},${float_widths}" SAIL_LEM_DIAGNOSTICS=true SAIL_EXPERIMENTAL_EXTENSIONS=false
export SAIL_EXTERNAL_EVENTS=plat_term_write,load_reservation,cancel_reservation,sail_end_cycle
export SAIL_EXTERNAL_QUERIES=match_reservation,valid_reservation

status=0
for config in "$@"; do
  prefix=$(theory_prefix "$config")
  export SAIL_THEORY_PREFIX=$prefix
  export SAIL_CONFIG="$configurations/$config.json"
  export SAIL_SCRATCH="$scratch/$config"
  destination=
  if "$check"; then destination="$regenerated/$config"; fi
  if SAIL_OUT="$destination" bash "$here/riscv-survey.sh"; then
    awk '
      /after rewrites; entering target/ { started = $3 + 0 }
      /after translation and output/ { printf "Translation and output took %.1f seconds.\n", $3 - started }
      /translated [0-9]+ of/ { print }
    ' "$SAIL_SCRATCH/translate.log"
    if "$check"; then
      if diff -qr -x '*.tsv' -x measure_provenance.txt -x profile_provenance.txt \
        "$(library_directory "$prefix")" "$destination"; then
        printf '%s matches the library theories.\n' "$config"
      else
        status=1
      fi
    fi
  else
    status=1
  fi
done
exit "$status"
