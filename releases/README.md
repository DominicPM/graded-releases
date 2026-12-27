# Release Graded

Use [`bin/release.sh`](../bin/release.sh) to publish each release to
[graded-releases](https://github.com/DominicPM/graded-releases). Development
stays in the private repository, which keeps its full Git history.

1. Choose the release date in UTC. For `graded-2026-12-19`, write and commit
   `releases/NEWS-2026-12-19.md`. Summarise the changes since the preceding
   release. For a second release on the same day, use `2026-12-19-2` for
   both the date argument and the NEWS file suffix. Between releases the
   tree carries a development version, the identifier of the release being
   prepared followed by `-dev`, such as `(version 2026-12-19-dev)` in
   `dune-project`. In the commit that adds the NEWS file, drop the suffix:
   set `(version 2026-12-19)` in `dune-project` and the `version:` line of
   `graded.opam.locked`, and let the build regenerate `graded.opam`. This
   is the one version of the prover, which `--version` prints, and of every
   library of the repository. Run `bin/release_changes.sh 2026-12-19`, which
   writes `releases/CHANGES-2026-12-19.md`: for each library of the
   repository, the exported theories and declarations it removed or
   restated since the previous release
   ([libraries](../docs/libraries.md#list-what-a-new-version-changes-for-its-dependants)).
   Read it, mention the changes that matter in the NEWS file, and commit it
   with the NEWS file. Only builds of this commit carry the bare
   identifier, so only they satisfy a library that pins the prover
   ([libraries](../docs/libraries.md#pin-the-prover-release)); the release
   script refuses a development version.
2. Run the local checks on the commit you intend to release. With the tools
   in the [installation guide](../docs/installation.md) installed, run
   `opam exec -- make release-check`, which runs every target of `make all`
   except `html`, and `make book`, and records the commit when they pass; the
   release script refuses a commit without that record. The documentation
   site does not gate a release: checking and publishing every library in one
   process needs more memory than a release machine can be assumed to have,
   so build it separately with `make html` where memory allows. It reads your own sealed theory images but
   never one a builder signed, whatever your configuration lists
   ([signed images](../docs/checking.md#trusted-theory-images)): it sets
   `GRADED_SIGNED_IMAGES=off` for every command it runs. Occasionally, before
   a major release or after a change to the kernel, the loader or theory
   images, run `opam exec -- make release-check-cold` instead. It records the
   same gate but reads no image at all, so that every proof of the library and
   of the tests' fixtures runs from source. It takes hours. Also run the
   [OCaml parser regeneration check](../bin/menhir_to_graded/README.md#running)
   and the [Arm specification check](../bin/sail_to_graded/README.md#surveying-the-arm-model)
   when the respective inputs, generator or model changed.
3. Preview the release with `bin/release.sh --dry-run 2026-12-19`. Check the
   source commit shown in the output. To publish it, run
   `bin/release.sh 2026-12-19` with Git credentials that can push to the
   public repository.
4. Once the release is published, commit the development version of the
   next release, such as `2027-01-09-dev`, in the same three files. Name the
   release planned next; if its date moves, its release commit sets the
   actual identifier.

The script takes the committed tree at `HEAD`, once `make release-check`
has passed on that commit; a dry run only warns when it has not. Its public
commit message starts with the tag name and uses the committed NEWS text as
the body.
The first release is a root commit. Each later release has the previous
public `main` commit as its sole parent. The branch and tag are pushed
together, and the script refuses a duplicate tag or a concurrent ref change.
The dry run contacts the public repository and previews the push. The script
leaves the existing remotes, local branches and tags in place.
