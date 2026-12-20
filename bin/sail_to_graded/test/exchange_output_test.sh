#!/bin/bash
set -eu

exchange=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/sail-output-exchange.XXXXXXXX")
trap 'rm -rf "$work"' EXIT

mkdir "$work/staged" "$work/output"
printf 'new\n' > "$work/staged/model"
printf 'previous\n' > "$work/output/model"

status=0
"$exchange" "$work/staged" "$work/output" || status=$?
case "$status" in
  0)
    test "$(cat "$work/output/model")" = new
    test "$(cat "$work/staged/model")" = previous ;;
  3)
    test "$(cat "$work/output/model")" = previous
    test "$(cat "$work/staged/model")" = new
    exit 0 ;;
  *) exit "$status" ;;
esac

if "$exchange" "$work/missing" "$work/output" 2>"$work/error"; then exit 1; fi
test "$(cat "$work/output/model")" = new
