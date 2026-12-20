# Shared output lifecycle for the Sail survey drivers. The caller installs
# survey_output_cleanup in its EXIT trap before calling survey_output_begin.
output_stage=
output_installed=false
output_keep_stage=false

survey_output_begin() {
  local scratch=$1
  out=${2:-$scratch/out}
  destination=$out
  if [ -z "$2" ]; then
    output_stage=$(mktemp -d "$scratch/sail-output.XXXXXXXX") || return
    destination=$output_stage/generated
  fi
  mkdir -p "$destination"
}

survey_output_report_incomplete() {
  if [ -n "$output_stage" ] && [ -f "$destination/functions.tsv" ]; then
    output_keep_stage=true
    printf '%s: incomplete output and coverage reports are in %s\n' "${0##*/}" "$destination" >&2
  fi
}

survey_output_install() {
  if [ -z "$output_stage" ]; then return; fi
  local exchange=$1 exchange_status=3
  if { [ -e "$out" ] || [ -L "$out" ]; } && [ -x "$exchange" ]; then
    exchange_status=0
    "$exchange" "$destination" "$out" || exchange_status=$?
  fi
  case "$exchange_status" in
    0) ;;
    3)
      if [ -e "$out" ] || [ -L "$out" ]; then mv "$out" "$output_stage/previous" || return; fi
      mv "$destination" "$out" || return ;;
    *) return "$exchange_status" ;;
  esac
  output_installed=true
}

survey_output_cleanup() {
  if [ -z "$output_stage" ]; then return; fi
  if ! "$output_installed" && { [ -e "$output_stage/previous" ] || [ -L "$output_stage/previous" ]; }; then
    if [ -e "$out" ] || [ -L "$out" ] || ! mv "$output_stage/previous" "$out"; then
      printf '%s: previous output retained in %s\n' "${0##*/}" "$output_stage/previous" >&2
      return
    fi
  fi
  if ! "$output_keep_stage"; then rm -rf "$output_stage"; fi
}
