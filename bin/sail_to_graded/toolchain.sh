#!/bin/sh
# The toolchain of the Sail translator: one place that selects it, checks it
# and runs commands in it. The Makefile targets sail-to-graded,
# sail-to-graded-test and sail-arm-model go through `toolchain.sh exec`;
# nothing else needs the opam switch or the PATH arranged by hand.
#
#   toolchain.sh check          check the toolchain and say what is wrong
#   toolchain.sh exec CMD...    check it, then run CMD inside it
#   toolchain.sh setup          create the opam switch and install Sail in it
#
# The toolchain is the opam switch graded-sail (override the name with
# GRADED_SAIL_SWITCH): the system OCaml compiler of the opam root's default
# switch, version 5.4.1, with sail and libsail 0.20.3 installed, and z3 on
# the PATH. The switch uses the system compiler (the package ocaml-system)
# because a compiler freshly built by opam on some macOS releases crashes the
# programs that spawn processes, which includes ocamlbuild and so lem.
# GRADED_SAIL_OCAML_BIN names the directory of the compiler to use when it is
# not the default switch's.
set -eu

switch=${GRADED_SAIL_SWITCH:-graded-sail}
want_ocaml=5.4.1
want_sail=0.20.3
self=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")

fail() {
  printf 'sail_to_graded toolchain: %s\n' "$1" >&2
  shift
  for line in "$@"; do printf '  %s\n' "$line" >&2; done
  exit 1
}

need_opam() {
  command -v opam >/dev/null 2>&1 ||
    fail "opam is not installed or not on the PATH." \
      "Install opam (https://opam.ocaml.org), then run: $self setup"
}

# The directory of an OCaml compiler of the wanted version that is not inside
# the switch: GRADED_SAIL_OCAML_BIN, the default switch, or the PATH.
compiler_bin() {
  candidates=
  if [ -n "${GRADED_SAIL_OCAML_BIN:-}" ]; then
    candidates=$GRADED_SAIL_OCAML_BIN
  fi
  default_bin=$(opam var --switch=default bin 2>/dev/null || true)
  path_bin=$(dirname "$(command -v ocamlc 2>/dev/null || echo /nonexistent/ocamlc)")
  for dir in "$candidates" "$default_bin" "$path_bin"; do
    if [ -n "$dir" ] && [ -x "$dir/ocamlc" ] && [ "$("$dir/ocamlc" -vnum 2>/dev/null)" = "$want_ocaml" ]; then
      printf '%s\n' "$dir"
      return 0
    fi
  done
  return 1
}

# The PATH is split at its colons alone, in a subshell, so that a directory
# whose name holds a space is one directory.
z3_bin() (
  IFS=:
  for dir in $PATH /opt/homebrew/bin /usr/local/bin; do
    if [ -n "$dir" ] && [ -x "$dir/z3" ]; then printf '%s\n' "$dir"; return 0; fi
  done
  return 1
)

# Sets ocaml_dir and z3_dir, or fails with an actionable message.
preflight() {
  need_opam
  opam switch list --short 2>/dev/null | grep -qx "$switch" ||
    fail "the opam switch $switch does not exist." "Create it with: $self setup"
  ocaml_dir=$(compiler_bin) ||
    fail "no OCaml $want_ocaml compiler found for the switch $switch." \
      "The switch uses the system OCaml of the opam default switch, and that is not $want_ocaml." \
      "Install it there (opam install ocaml.$want_ocaml in the default switch) or set GRADED_SAIL_OCAML_BIN to the directory of an OCaml $want_ocaml compiler."
  z3_dir=$(z3_bin) ||
    fail "z3 is not installed; Sail needs it." "On macOS: brew install z3"
  sail_version=$(PATH="$PATH:$ocaml_dir" opam exec --switch="$switch" -- sail --version 2>/dev/null || true)
  case $sail_version in
    *"$want_sail"*) ;;
    *) fail "the switch $switch has no Sail $want_sail (found: ${sail_version:-nothing})." \
         "Install it with: $self setup" ;;
  esac
}

run() {
  preflight
  # The compiler and z3 go last, so that the switch's own tools win.
  exec opam exec --switch="$switch" -- sh -c 'PATH="$PATH:$1"; shift; exec "$@"' sh \
    "$ocaml_dir:$z3_dir" "$@"
}

setup() {
  need_opam
  ocaml_dir=$(compiler_bin) ||
    fail "no OCaml $want_ocaml compiler found to use as the system compiler." \
      "Install OCaml $want_ocaml in the opam default switch, or set GRADED_SAIL_OCAML_BIN."
  z3_dir=$(z3_bin) || fail "z3 is not installed; Sail needs it." "On macOS: brew install z3"
  # opam only accepts a system compiler that is on the PATH outside every
  # switch, so present the compiler's tools through a temporary directory.
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' 0
  mkdir "$tmp/bin"
  for tool in "$ocaml_dir"/ocaml*; do ln -s "$tool" "$tmp/bin/$(basename "$tool")"; done
  export PATH="$tmp/bin:$PATH"
  if ! opam switch list --short | grep -qx "$switch"; then
    opam switch create "$switch" "ocaml-system.$want_ocaml" --no-switch -y
  fi
  opam install --switch="$switch" -y "sail.$want_sail" "libsail.$want_sail"
  printf 'sail_to_graded toolchain: the switch %s is ready.\n' "$switch"
}

command=${1:-}
[ $# -gt 0 ] && shift
case $command in
  check) preflight; printf 'sail_to_graded toolchain: OCaml %s (%s), Sail %s, z3 (%s), switch %s: ready.\n' \
           "$want_ocaml" "$ocaml_dir" "$want_sail" "$z3_dir" "$switch" ;;
  exec) [ $# -gt 0 ] || fail "exec needs a command."; run "$@" ;;
  setup) setup ;;
  *) fail "usage: toolchain.sh check | exec COMMAND... | setup" ;;
esac
