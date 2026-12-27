#!/usr/bin/env bash
set -euo pipefail

# Write releases/CHANGES-RELEASE.md: for each library of the repository,
# the exported theories and declarations it removed or restated since the
# previous release, as graded_cli library changes lists them.

fail() {
  printf 'release_changes: %s\n' "$*" >&2
  exit 1
}

if [[ $# != 1 || $1 == -* ]]; then
  printf 'Usage: %s YYYY-MM-DD[-N]\n' "${0##*/}" >&2
  exit 2
fi
release_id=$1
source_root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
cd "$source_root"

# The previous release is the latest NEWS file before this release's, and
# its commit the one that added that file.
previous_id=
for news in releases/NEWS-*.md; do
  id=${news#releases/NEWS-}
  id=${id%.md}
  [[ $id == "$release_id" ]] && continue
  if [[ -z $previous_id || $(printf '%s\n%s\n' "$previous_id" "$id" | sort -V | tail -n 1) == "$id" ]]; then
    previous_id=$id
  fi
done
[[ -n $previous_id ]] || fail "no earlier release has a NEWS file in releases"
previous_commit=$(git log -1 --format=%H --diff-filter=A -- "releases/NEWS-$previous_id.md")
[[ -n $previous_commit ]] || fail "no commit added releases/NEWS-$previous_id.md"

scratch=$(mktemp -d "${TMPDIR:-/tmp}/graded-release-changes.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
paths=()
for path in src/mathematics src/libraries; do
  git cat-file -e "$previous_commit:$path" 2>/dev/null && paths+=("$path")
done
git archive "$previous_commit" "${paths[@]}" | tar -x -C "$scratch"
# Before libraries had manifests, src/mathematics was the one library, and
# owned every subject beneath it.
earlier_mathematics=$scratch/src/mathematics
if [[ -d $earlier_mathematics && ! -f $earlier_mathematics/library.json ]]; then
  namespaces=$(for entry in "$earlier_mathematics"/*; do
    name=${entry##*/}
    name=${name%.grd}
    [[ $name =~ ^[A-Z][A-Za-z0-9_]*$ ]] && printf '"%s"\n' "$name"
  done | sort -u | paste -sd, -)
  printf '{"name": "mathematics", "namespaces": [%s]}\n' "$namespaces" >"$earlier_mathematics/library.json"
fi

opam exec -- dune build --root . bin/graded_cli.exe
cli=$source_root/_build/default/bin/graded_cli.exe

# Each library's root, by the name its manifest gives.
library_name() {
  sed -n 's/.*"name"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' "$1/library.json" | head -n 1
}
roots() {
  local prefix=${1:+$1/}
  for manifest in "$prefix"src/mathematics/library.json "$prefix"src/libraries/*/library.json; do
    [[ -f $manifest ]] && dirname "$manifest"
  done
}
earlier_root() {
  local root
  while IFS= read -r root; do
    if [[ $(library_name "$root") == "$1" ]]; then
      printf '%s\n' "$root"
      return
    fi
  done < <(roots "$scratch")
}

output=releases/CHANGES-$release_id.md
{
  printf '# Exports changed in release %s\n\n' "$release_id"
  printf 'What each library removed or restated of the theories and declarations it exported in release %s.\n' "$previous_id"
  while IFS= read -r root; do
    name=$(library_name "$root")
    earlier=$(earlier_root "$name")
    printf '\n'
    if [[ -z $earlier ]]; then
      printf '## Library %s\n\nNew in this release.\n' "$name"
    else
      "$cli" library changes "$earlier" "$root" | sed "s|$scratch/||g"
    fi
  done < <(roots "")
} >"$output"
printf 'release_changes: wrote %s, compared with release %s (%s)\n' "$output" "$previous_id" "$previous_commit"
