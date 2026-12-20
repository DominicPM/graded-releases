# Release Graded

Use [`bin/release.sh`](../bin/release.sh) to publish each release to
[graded-releases](https://github.com/DominicPM/graded-releases). Development
stays in the private repository, which keeps its full Git history.

1. Choose the release date in UTC. For `graded-2026-12-19`, write and commit
   `releases/NEWS-2026-12-19.md`. Summarise the changes since the preceding
   release. For a second release on the same day, use `2026-12-19-2` for
   both the date argument and the NEWS file suffix.
2. Run the local checks on the commit you intend to release. With the tools
   in the [installation guide](../docs/installation.md) installed, run
   `opam exec -- make all` and `opam exec -- make book`. Also run the
   [OCaml parser regeneration check](../bin/menhir_to_graded/README.md#running)
   and the [Sail model checks](../bin/sail_to_graded/README.md#risc-v-integration)
   when the respective inputs, generator or model changed.
3. Preview the release with `bin/release.sh --dry-run 2026-12-19`. Check the
   source commit shown in the output. To publish it, run
   `bin/release.sh 2026-12-19` with Git credentials that can push to the
   public repository.

The script takes the committed tree at `HEAD`. Its public commit message
starts with the tag name and uses the committed NEWS text as the body.
The first release is a root commit. Each later release has the previous
public `main` commit as its sole parent. The branch and tag are pushed
together, and the script refuses a duplicate tag or a concurrent ref change.
The dry run contacts the public repository and previews the push. The script
leaves the existing remotes, local branches and tags in place.
