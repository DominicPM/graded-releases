#!/usr/bin/env bash
set -euo pipefail

fail() {
  printf 'release: %s\n' "$*" >&2
  exit 1
}

usage() {
  printf 'Usage: %s [--dry-run] YYYY-MM-DD[-N]\n' "${0##*/}"
}

dry_run=false
case "${1-}" in
  --help|-h) usage; exit 0 ;;
  --dry-run) dry_run=true; shift ;;
esac
if [[ $# != 1 ]]; then
  usage >&2
  exit 2
fi

release_id=$1
release_pattern='^([0-9]{4})-([0-9]{2})-([0-9]{2})(-([2-9]|[1-9][0-9]+))?$'
[[ $release_id =~ $release_pattern ]] || fail "expected YYYY-MM-DD or YYYY-MM-DD-N with N at least 2"
year=$((10#${BASH_REMATCH[1]}))
month=$((10#${BASH_REMATCH[2]}))
day=$((10#${BASH_REMATCH[3]}))
case "$month" in
  1|3|5|7|8|10|12) days=31 ;;
  4|6|9|11) days=30 ;;
  2)
    days=28
    if (( year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) )); then
      days=29
    fi
    ;;
  *) fail "invalid release date: $release_id" ;;
esac
(( year > 0 && day > 0 && day <= days )) || fail "invalid release date: $release_id"

tag="graded-$release_id"
branch_ref=refs/heads/main
tag_ref="refs/tags/$tag"
release_repository=https://github.com/DominicPM/graded-releases.git
source_root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
source_commit=$(git -C "$source_root" rev-parse --verify 'HEAD^{commit}')
source_tree=$(git -C "$source_root" rev-parse "$source_commit^{tree}")
news="releases/NEWS-$release_id.md"

# make release-check records the commit on which the release checks passed.
gate="$source_root/_build/release-gate"
if [[ ! -f $gate || $(<"$gate") != "$source_commit" ]]; then
  if $dry_run; then
    printf 'release: warning: the release checks have not passed on %s; run make release-check\n' "$source_commit" >&2
  else
    fail "the release checks have not passed on $source_commit; run make release-check"
  fi
fi

scratch=$(mktemp -d "${TMPDIR:-/tmp}/graded-release.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

git -C "$source_root" cat-file blob "$source_commit:$news" >"$scratch/news" 2>/dev/null ||
  fail "commit $news before releasing"
git -C "$source_root" cat-file -e "$source_commit:releases/CHANGES-$release_id.md" 2>/dev/null ||
  fail "commit releases/CHANGES-$release_id.md, which bin/release_changes.sh $release_id writes, before releasing"
# The prover and every library of the repository carry the release's
# identifier, the version in dune-project, which only the release's own
# commit gives without the development suffix; the opam files agree.
version=$(git -C "$source_root" cat-file blob "$source_commit:dune-project" | sed -n 's/^(version \(.*\))$/\1/p')
if [[ $version == *-dev ]]; then
  fail "dune-project gives the development version $version; set (version $release_id) in the release commit"
fi
[[ $version == "$release_id" ]] ||
  fail "dune-project gives the version ${version:-(none)}, not $release_id; set (version $release_id) before releasing"
for opam in graded.opam graded.opam.locked; do
  opam_version=$(git -C "$source_root" cat-file blob "$source_commit:$opam" | sed -n 's/^version: "\(.*\)"$/\1/p')
  [[ $opam_version == "$release_id" ]] ||
    fail "$opam gives the version ${opam_version:-(none)}, not $release_id; set version: \"$release_id\" before releasing"
done
if ! grep -q '[^[:space:]]' "$scratch/news"; then
  fail "$news is empty in the source commit"
fi
{
  printf '%s\n\n' "$tag"
  cat "$scratch/news"
} >"$scratch/message"

previous=
remote_refs=$(git ls-remote --refs "$release_repository")
while IFS=$'\t' read -r oid ref; do
  case "$ref" in
    "$branch_ref") previous=$oid ;;
    "$tag_ref") fail "release $tag already exists" ;;
  esac
done <<<"$remote_refs"
if [[ -z $previous && -n $remote_refs ]]; then
  fail "the release repository has refs but no main branch"
fi

release_git="$scratch/git"
object_format=$(git -C "$source_root" rev-parse --show-object-format)
git init --bare --quiet --object-format="$object_format" "$release_git"
set --
if [[ -n $previous ]]; then
  git --git-dir="$release_git" fetch --quiet --no-tags "$release_repository" "$branch_ref"
  fetched=$(git --git-dir="$release_git" rev-parse --verify FETCH_HEAD)
  [[ $fetched == "$previous" ]] || fail "the public branch changed during preparation; try again"
  set -- -p "$previous"
fi

# Pack the source tree and its blobs without putting any private commit in
# the scratch repository. Keep path names, file modes and links verbatim.
printf '%s\n' "$source_tree" |
  git -C "$source_root" pack-objects --stdout --revs |
  git --git-dir="$release_git" index-pack --stdin >/dev/null

# Use the source checkout's Git identity and signing settings. Write the
# commit solely to the scratch object store.
release_commit=$(GIT_OBJECT_DIRECTORY="$release_git/objects" git -C "$source_root" \
  commit-tree "$source_tree" "$@" -F "$scratch/message")
printf '%s from %s\n' "$tag" "$source_commit"
printf 'Public commit %s\n' "$release_commit"

push_options=(--atomic --force-with-lease="$branch_ref:$previous" --force-with-lease="$tag_ref:")
if $dry_run; then
  push_options+=(--dry-run)
fi
git --git-dir="$release_git" push "${push_options[@]}" "$release_repository" \
  "$release_commit:$branch_ref" "$release_commit:$tag_ref"
