#!/usr/bin/env bash
# The pinned OCaml parser and the regeneration of its Graded theories.
#
#   ocaml-parser.sh sources SCRATCH   fetch parser.mly into SCRATCH and verify it
#   ocaml-parser.sh generate SCRATCH  run Menhir and the generator into SCRATCH/out
#   ocaml-parser.sh check SCRATCH     generate, then compare with the library
#
# Run it in the opam switch that has Menhir and MenhirSdk (opam exec --), after
# building the generator (make menhir-to-graded). See README.md.
set -euo pipefail

# The grammar: parsing/parser.mly of OCaml 5.5.1. The commit is the one the
# tag 5.5.1 names; the digest is that of the file at that commit.
OCAML_TAG=5.5.1
OCAML_COMMIT=46e1c324fb9e9f21f52c9cc3399020f7ef8b9b91
PARSER_SHA256=a913c20b0acc0c9a5abb19794daf770ff755ef8586ce5c34e0b01ca97b9a1085
PARSER_URL="https://raw.githubusercontent.com/ocaml/ocaml/$OCAML_COMMIT/parsing/parser.mly"

# The Menhir that builds the automaton. OCaml 5.5.1's own boot parser was
# built by Menhir 20250912; README.md explains why the automaton's parse
# function does not depend on the version.
MENHIR_VERSION=20260209

# OCaml's MENHIRBASICFLAGS (Makefile.menhir at the commit above), which fix
# the analysis of the grammar and the construction of the automaton. OCaml's
# remaining flags (--infer, --ocamlc, --fixed-exception, --table, --strategy
# simplified) choose type inference, the back end and the runtime's error
# strategy; here no code is generated, and Menhir writes the .cmly instead.
MENHIR_FLAGS=(
  --lalr --explain --dump --require-aliases --strict -lg 1 -la 1
  --unused-token COMMENT --unused-token DOCSTRING --unused-token EOL --unused-token GREATERRBRACKET
)

# The generated theories, with the directory of the automaton's theories, and
# where the library keeps them.
THEORY_PREFIX=Language.OCaml.Source
LIBRARY_DIRECTORY=src/libraries/ocaml/Language/OCaml/Source
GENERATED=(Tokens.grd Grammar.grd Decoding.grd Automaton)

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
generator="$here/_build/default/menhir_to_graded.exe"

usage() {
  echo "usage: $0 {sources|generate|check} SCRATCH" >&2
  exit 2
}

digest() {
  if command -v sha256sum > /dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

sources() {
  local scratch="$1"
  mkdir -p "$scratch"
  if [ ! -f "$scratch/parser.mly" ] || [ "$(digest "$scratch/parser.mly")" != "$PARSER_SHA256" ]; then
    curl --fail --silent --show-error --location --output "$scratch/parser.mly.part" "$PARSER_URL"
    mv "$scratch/parser.mly.part" "$scratch/parser.mly"
  fi
  local found
  found="$(digest "$scratch/parser.mly")"
  if [ "$found" != "$PARSER_SHA256" ]; then
    echo "$0: parser.mly of OCaml $OCAML_TAG has SHA-256 $found, not $PARSER_SHA256" >&2
    exit 1
  fi
}

generate() {
  local scratch="$1"
  sources "$scratch"
  local version
  version="$(menhir --version | sed -n 's/^menhir, version //p')"
  if [ "$version" != "$MENHIR_VERSION" ]; then
    echo "$0: Menhir $MENHIR_VERSION is required, but menhir is version ${version:-unknown}" >&2
    echo "$0: install it with: opam install menhir.$MENHIR_VERSION menhirSdk.$MENHIR_VERSION" >&2
    exit 1
  fi
  if [ ! -x "$generator" ]; then
    echo "$0: build the generator first: make menhir-to-graded" >&2
    exit 1
  fi
  menhir "${MENHIR_FLAGS[@]}" --no-code-generation --cmly --base "$scratch/parser" "$scratch/parser.mly" > "$scratch/menhir.log"
  rm -rf "$scratch/out"
  "$generator" --cmly "$scratch/parser.cmly" \
    --token-table "$here/ocaml/tokens.tsv" --type-table "$here/ocaml/types.tsv" \
    --nonterminal-table "$here/ocaml/nonterminals.tsv" \
    --library "$here/library.tsv" --library "$here/ocaml/library.tsv" \
    --output-directory "$scratch/out" --theory-prefix "$THEORY_PREFIX" \
    --source "parsing/parser.mly of OCaml $OCAML_TAG"
}

check() {
  local scratch="$1"
  generate "$scratch"
  local status=0
  for file in "${GENERATED[@]}"; do
    if ! diff -u -r "$root/$LIBRARY_DIRECTORY/$file" "$scratch/out/$file"; then status=1; fi
  done
  if [ "$status" -ne 0 ]; then
    echo "$0: the library's generated theories differ from a regeneration" >&2
  fi
  exit "$status"
}

[ $# -eq 2 ] || usage
case "$1" in
  sources) sources "$2" ;;
  generate) generate "$2" ;;
  check) check "$2" ;;
  *) usage ;;
esac
