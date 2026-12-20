#!/bin/bash
set -eu

lifecycle=$1
exchange=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/sail-output-publication.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/scratch" "$work/scratch/out"
printf 'old\n' > "$work/scratch/out/obsolete"

run_survey() (
  . "$lifecycle"
  trap survey_output_cleanup EXIT
  survey_output_begin "$work/scratch" ""
  printf 'new\n' > "$destination/model"
  case "$1" in
    incomplete)
      touch "$destination/functions.tsv"
      survey_output_report_incomplete
      exit 10 ;;
    rename_failure)
      mv() {
        if [ "$1" = "$destination" ]; then return 11; fi
        command mv "$@"
      }
      survey_output_install "$work/no-exchange" ;;
    success) survey_output_install "$exchange" ;;
  esac
)

status=0
run_survey incomplete 2> "$work/diagnostic" || status=$?
test "$status" -eq 10
test -f "$work/scratch/out/obsolete"
reported=$(sed -n 's/^.* coverage reports are in //p' "$work/diagnostic")
test -f "$reported/functions.tsv"

status=0
run_survey rename_failure || status=$?
test "$status" -eq 11
test -f "$work/scratch/out/obsolete"
test ! -e "$work/scratch/out/model"

run_survey success
test "$(cat "$work/scratch/out/model")" = new
test ! -e "$work/scratch/out/obsolete"
