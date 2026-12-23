#!/bin/bash
# Translate the pinned Arm model into Language.AArch64.Specification. Run it
# through the toolchain, as the Makefile's sail-arm targets do:
#
#   toolchain.sh exec survey.sh
#
# The translation starts at the functions listed in arm/roots.tsv and is
# divided into subject theories by arm/shards.tsv. Its state keeps direct
# fields and subsystem records according to arm/register_groups.tsv.
# The driver uses arm/profile.tsv, the pinned model's own sources and the
# repaired termination measures arm/termination_measures_repaired.sail
# (see README.md). The model's print_endline and prerr_bits externals are
# translated under the explicit --graded-lem-diagnostics selection, since
# otherwise ImpDef* functions that print poison about 250 functions.
#
# SAIL_SCRATCH is the directory of the saved model, the z3 memo and the logs
# (default _build/sail-arm of this repository), SAIL_ARM a checkout of sail-arm
# at the pinned commit (default $SAIL_SCRATCH/sail-arm, which `make
# sail-arm-sources` clones), and SAIL_OUT the directory of the output (default
# $SAIL_SCRATCH/out).
#
# Sail's checking and rewriting can take much longer than translation.
# The rewritten model is saved as $SAIL_SCRATCH/model-COMMIT-DIGEST.saved, keyed by the
# sail-arm commit and the digest of the plugin's front end, and a later run
# with the same key translates the saved model instead, in minutes: a change
# to the translator's back end, its tables or the library's bindings needs no
# new check. SAIL_COLD=1 checks the model again all the same.
# A run that checks the model saves it and ends, and a second process
# translates it, so that translation never holds the heap the check left.
# SAIL_SAVE_SNAPSHOT=false skips saving on runs that check the model, which
# then check and translate in one process.
#
# SAIL_ROOTS (a comma-separated list of Sail function names, or @FILE with one
# name a line) translates other roots, and SAIL_ROOTS=all the whole model;
# Whole-model runs add the subjects in arm/whole-shards.tsv. SAIL_SHARDS
# names another table, and SAIL_SHARDS=none writes one Functions theory.
# SAIL_ALLOW_PARTIAL=true writes theories for a partial translation, leaving
# out refused declarations; without it they are rejected.
# SAIL_REGISTER_INITIALIZERS=true generates the source initialization.
# SAIL_STATE_SHARDS=true enables State theory shards and the Arm subgroup
# overlay. The default whole-model shard table then also places the MPAM
# initialization constants in System.Partitioning. Explicit function shard
# selections are used as supplied.
# SAIL_PLAN=1 also writes $SAIL_SCRATCH/plan.tsv, the Graded
# name planned for every type and term of the model (--graded-plan). SAIL_SHOW
# prints the rewritten Sail of the comma-separated functions to the log
# (--graded-show). SAIL_SQRT_PROFILE selects the square-root correspondence
# (source by default or ocaml-rational). SAIL_INTEGER_SLICES selects the
# signed integer slice correspondence (lem-word by default, or source).
# SAIL_FINITE_WIDTHS selects comma-separated functions with finite width
# domains, which are rechecked at each allowed width. By default this
# specialises the AArch32 VMOVL execution function. Set it to an empty
# string to disable specialization.
# SAIL_IMPLEMENTATION_INTEGERS names nullary functions returning an
# unspecified integer to make their choices identifiable. It defaults to
# the three debug resource counts. Set it to an empty string to name none.
# Sail's answers from z3 are memoized
# in $SAIL_SCRATCH/sail_smt_cache. Count the declarations left out, by reason, with
#
#   grep "left out:" $SAIL_SCRATCH/translate.err | sed 's/^[^:]*: [^ ]* left out: //' |
#     sort | uniq -c | sort -rn
set -eu

pinned=7d058164
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
scratch=${SAIL_SCRATCH:-$root/_build/sail-arm}
arm=${SAIL_ARM:-$scratch/sail-arm}
plugin=$here/_build/default/sail_plugin_graded.cmxs
digest_source=$here/_build/default/front_digest.ml
exchange_output=$here/_build/default/exchange_output.exe
. "$here/survey-output.sh"

[ -d "$arm/arm-v9.4-a/src" ] || {
  echo "survey.sh: no sail-arm checkout at $arm (set SAIL_ARM, or run make sail-arm-sources)." >&2
  exit 1
}
commit=$(git -C "$arm" rev-parse HEAD 2>/dev/null || echo unknown)
case $commit in
  $pinned*) ;;
  *) echo "survey.sh: sail-arm is at $commit, not the pinned $pinned." >&2; exit 1 ;;
esac
[ -f "$plugin" ] && [ -f "$digest_source" ] ||
  { echo "survey.sh: build the plugin first (make sail-to-graded)." >&2; exit 1; }
front=$(sed -n 's/^let value = "\([0-9a-f]*\)"$/\1/p' "$digest_source")

mkdir -p "$scratch"
scratch=$(cd "$scratch" && pwd)
saved=$scratch/model-$pinned-$front.saved
temporary_shard_table=
temporary_register_table=

cleanup() {
  if [ -n "$temporary_shard_table" ]; then rm -f "$temporary_shard_table"; fi
  if [ -n "$temporary_register_table" ]; then rm -f "$temporary_register_table"; fi
  survey_output_cleanup
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

save=()
case "${SAIL_SAVE_SNAPSHOT:-true}" in
  true) save=(--graded-save-ast "$saved") ;;
  false) ;;
  *) echo "survey.sh: SAIL_SAVE_SNAPSHOT must be true or false." >&2; exit 1 ;;
esac
selection=()
case "${SAIL_ALLOW_PARTIAL:-false}" in
  true) selection+=(--graded-allow-partial) ;;
  false) ;;
  *) echo "survey.sh: SAIL_ALLOW_PARTIAL must be true or false." >&2; exit 1 ;;
esac
case "${SAIL_REGISTER_INITIALIZERS:-false}" in
  true) selection+=(--graded-register-initializers) ;;
  false) ;;
  *) echo "survey.sh: SAIL_REGISTER_INITIALIZERS must be true or false." >&2; exit 1 ;;
esac

state_shards=()
register_table=$here/arm/register_groups.tsv
case ${SAIL_STATE_SHARDS:-false} in
  false) ;;
  true)
    state_shards=(--graded-state-shards
      --graded-library-aliases Data.Word.Bitvector.Basic=Bitvector)
    temporary_register_table=$(mktemp "$scratch/arm-state-registers.XXXXXXXX")
    awk -f "$here/arm/state-register-groups.awk" \
      "$here/arm/state-register-groups.tsv" "$register_table" > "$temporary_register_table"
    register_table=$temporary_register_table
    ;;
  *) echo "survey.sh: SAIL_STATE_SHARDS must be true or false." >&2; exit 1 ;;
esac

# A table of names, one to a line with # comments, as a comma-separated list.
names() { grep -v '^#' "$1" | grep -v '^$' | paste -sd, -; }

cd "$arm/arm-v9.4-a"
if [ -f "$saved" ] && [ -z "${SAIL_COLD:-}" ]; then
  model=(--graded-load-ast "$saved")
  log=$scratch/translate.err
  model_snapshot=$saved
else
  sources=(src/prelude.sail src/decode_start.sail src/builtins.sail src/v8_base.sail
    src/stubs.sail src/interrupts.sail src/interface.sail src/devices.sail
    src/impdefs.sail src/mem.sail src/sysregs_autogen.sail src/sysregs.sail
    src/reset.sail src/instrs32.sail src/instrs64.sail src/instrs64_sve.sail
    src/instrs64_sme.sail src/decode_end.sail src/fetch.sail
    src/map_clauses.sail src/event_clauses.sail "$here/arm/termination_measures_repaired.sail")
  if [ ${#save[@]} -gt 0 ]; then
    # Checking and rewriting leave a heap several times the rewritten
    # model's size, and Sail keeps the model as checked alongside the
    # rewritten one, so a process of their own saves the model and ends,
    # and a fresh one translates the model it saved.
    status=0
    sail --memo-z3 --memo-z3-path "$scratch/sail_smt_cache" --plugin "$plugin" \
      --graded --graded-progress "${save[@]}" "${sources[@]}" 2> "$scratch/check.err" || status=$?
    if [ "$status" -ne 0 ] || [ ! -f "$saved" ]; then
      echo "survey.sh: checking the model failed with status $status; the end of $scratch/check.err:" >&2
      tail -n 5 "$scratch/check.err" >&2
      exit "$(( status == 0 ? 1 : status ))"
    fi
    model=(--graded-load-ast "$saved")
    log=$scratch/translate.err
    model_snapshot=$saved
  else
    model=("${sources[@]}")
    log=$scratch/check.err
    model_snapshot=
  fi
fi
slice=()
roots=${SAIL_ROOTS:-@$here/arm/roots.tsv}
case $roots in
  all) ;;
  @*) slice=(--graded-slice "$(names "${roots#@}")") ;;
  *) slice=(--graded-slice "$roots") ;;
esac
shards=()
shard_table=${SAIL_SHARDS:-$here/arm/shards.tsv}
if [ "$roots" = all ] && [ -z "${SAIL_SHARDS:-}" ]; then
  temporary_shard_table=$(mktemp "$scratch/arm-shards.XXXXXXXX")
  shard_table=$temporary_shard_table
  cat "$here/arm/shards.tsv" "$here/arm/whole-shards.tsv" > "$shard_table"
  if [ "${SAIL_STATE_SHARDS:-false}" = true ]; then
    cat "$here/arm/initialization-shards.tsv" >> "$shard_table"
  fi
fi
case $shard_table in
  none) ;;
  *) shards=(--graded-shards "$shard_table") ;;
esac
show=()
if [ -n "${SAIL_SHOW:-}" ]; then show=(--graded-show "$SAIL_SHOW"); fi
widths=()
finite_widths=${SAIL_FINITE_WIDTHS-execute_aarch32_instrs_VMOVL_Op_A_txt}
if [ -n "$finite_widths" ]; then widths=(--graded-finite-widths "$finite_widths"); fi
choices=()
implementation_integers=${SAIL_IMPLEMENTATION_INTEGERS-getNumBreakpoints,getNumCtxBreakpoints,getNumWatchpoints}
if [ -n "$implementation_integers" ]; then
  choices=(--graded-implementation-integers "$implementation_integers")
fi
plan=()
if [ -n "${SAIL_PLAN:-}" ]; then plan=(--graded-plan "$scratch/plan.tsv"); fi
survey_output_begin "$scratch" "${SAIL_OUT:-}"
status=0
sail --memo-z3 --memo-z3-path "$scratch/sail_smt_cache" --plugin "$plugin" \
  --graded --graded-lem-diagnostics --graded-progress \
  --graded-square-root "${SAIL_SQRT_PROFILE:-source}" \
  --graded-integer-slices "${SAIL_INTEGER_SLICES:-lem-word}" \
  --graded-output-dir "$destination" \
  --graded-theory-prefix Language.AArch64.Specification \
  --graded-model-profile "$here/arm/profile.tsv" \
  --graded-library "$here/library.tsv" --graded-names "$here/arm/names.tsv" \
  --graded-words "$here/arm/words.tsv" --graded-docs "$here/arm/docs.tsv" \
  --graded-register-groups "$register_table" \
  ${state_shards[@]+"${state_shards[@]}"} \
  --graded-features "$root/bin/arm_to_graded/aarchmrs/features.tsv" \
  --graded-keep-registers ${slice[@]+"${slice[@]}"} ${shards[@]+"${shards[@]}"} ${show[@]+"${show[@]}"} ${plan[@]+"${plan[@]}"} \
  ${choices[@]+"${choices[@]}"} ${widths[@]+"${widths[@]}"} ${selection[@]+"${selection[@]}"} \
  "${model[@]}" \
  2> "$log" || status=$?
if [ "$status" -ne 0 ]; then
  echo "survey.sh: the translation failed with status $status; the end of $log:" >&2
  tail -n 5 "$log" >&2
  if grep -q "^sail_to_graded: the saved model .* is refused" "$log"; then
    echo "survey.sh: SAIL_COLD=1 checks the model again and saves it afresh." >&2
  fi
  survey_output_report_incomplete
  exit "$status"
fi
survey_output_install "$exchange_output"
if [ -n "$model_snapshot" ]; then
  echo "survey.sh: wrote $out and $log, from $model_snapshot"
else
  echo "survey.sh: wrote $out and $log"
fi
awk '
  /after rewrites; entering target/ { frontend = $3 + 0; entered = 1 }
  /before snapshot save/ { start_save = $3 + 0 }
  /after snapshot save/ { save = $3 - start_save }
  /after translation and output/ { total = $3 + 0; finished = 1 }
  END {
    if (entered && finished) {
      printf "Sail frontend: %.1f seconds\n", frontend
      printf "Graded backend: %.1f seconds\n", total - frontend
      if (save > 0) printf "Snapshot serialization: %.1f seconds\n", save
    }
  }
' "$log"
