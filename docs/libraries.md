# Build a library on the mathematics library

A library is a directory of theories with a name, the libraries it builds on
and the namespaces it owns. The mathematics library in `src/mathematics` is
one. Your own theories can form another that builds on it, without copying it
or placing your files inside it. This chapter shows how to set one up and how
Graded decides which theories each library may import.

## Describe the library in a manifest

Put a `library.json` in the library's root directory:

```json
{
  "name": "knots",
  "requires": ["mathematics"],
  "namespaces": ["Knots"]
}
```

- `name` is lower-case words joined by hyphens, such as `knots` or
  `aarch64-logic`.
- `requires` lists the libraries whose theories this library's theories
  import.
- `namespaces` lists the qualified-name prefixes this library owns. Its
  theories are named under them and stored at the paths their names give.
  `Knots.Invariants.Jones` belongs at `Knots/Invariants/Jones.grd` beneath
  this root.
- `documentation`, optional, is the address of the library's own
  documentation site. The documentation of a library built on it links
  there instead of publishing its pages again
  ([HTML](html.md#link-to-a-required-librarys-own-site)).

The mathematics library's own manifest, `src/mathematics/library.json`,
names it `mathematics` and lists each of its top-level subjects. It requires
nothing.

## Pin the prover release

Graded has one version: the release, such as `2026-12-27`, which the prover
and every library of the repository share. `graded_cli --version` prints it
with the build:

```text
graded_cli 2026-12-27, build 3f9c…
```

Only a released build has the bare release identifier. A build of any
other commit of the repository is a development build, whose version is
the release being prepared followed by `-dev`, such as `2026-12-27-dev`.

A library may require exactly one release by naming it in its manifest:

```json
{
  "name": "knots",
  "requires": ["mathematics"],
  "namespaces": ["Knots"],
  "prover": "2026-12-27"
}
```

A prover of any other release refuses the library before it checks a
theory. The refusal names both releases:

```text
graded_cli: the library knots requires Graded release 2026-12-27, but this prover is release 2027-01-15: use release 2026-12-27, or change the "prover" field of its library.json
```

`graded_cli` exits with status 2. The language server and the MCP server
refuse to start, with the same message. A pin binds every library that
requires the pinned one as well, since checking it needs the pinned
prover.

A development build satisfies no pin, not even one naming the release it
is being prepared as, and its refusal says so. A pin cannot name a
development version: `"prover": "2026-12-27-dev"` makes the manifest
malformed, since such a version names every build between two releases and
so pins nothing that could be reproduced. To work on a pinned library with
a development build, remove the pin while you do.

The pin names a release rather than a build. A library's author can name a
release before any user has built it, and every build of that release's
commit satisfies it. To record the exact build that checked a library, use its
[lock file](#record-the-build-in-a-lock-file). The libraries of this repository carry no pin, since they change
with the prover.

## Record the build in a lock file

When `graded_cli check` checks a theory of a library, or `graded_cli fetch`
fetches its requirements, it writes `library.lock` beside the library's
`library.json`. The lock records the
prover and each required library that was used:

```json
{
  "library": "knots",
  "prover": {
    "release": "2026-12-27",
    "kernel": "cea40642…",
    "build": "5dc8ec9d…"
  },
  "libraries": [
    {
      "name": "mathematics",
      "root": "../graded/src/mathematics",
      "digest": "f9620348…",
      "commit": "298bd612…"
    }
  ]
}
```

- `prover` gives the release, or a development build's version, the
  identity of the trusted kernel, and the identity of the whole build,
  which changes whenever any of the prover's sources does.
- `libraries` lists every library the library requires, directly or
  indirectly, with each library listed after the libraries it requires.
  For each it gives the name, the root where it was found, and a digest of
  its sources.
- The root is written relative to your library's root, unless the two
  paths share no directory below `/`.
- The digest covers the library's `library.json` and each theory file
  under its namespaces. Entries whose names begin with a dot, such as
  research state in `.graded`, are skipped.
- `commit` gives the checked-out Git commit when the library lies in a
  Git checkout that tracks its manifest, and nothing beneath its root
  differs from that commit.
- Your own library is named but not digested, since its sources are what
  you are building.

The same prover and the same libraries give the same bytes, and `check`
rewrites the file only when its text changes. The file contains no
timestamp. Commit it with your library, so that anyone checking out your
library can see exactly what it was last checked with.

To insist on that, check with `--locked`:

```sh
graded_cli check --root knots --library-path ~/graded/src/mathematics --locked Knots.Invariants.Jones
```

A locked check refuses to start in these cases, and exits with status 2:

- the lock file is missing or malformed;
- the prover's release, kernel or build differs from the lock;
- a library has been added to or removed from the requirements;
- a required library's sources no longer match their digest.

The message names the first difference it finds and both values. A
locked check compares names and digests, not roots or commits, so the same
sources found in another place still pass. A locked check never writes the
lock.

To update the lock after changing a requirement, upgrading Graded or
updating a required library, check once without `--locked` and commit the
new `library.lock`. The libraries of this repository change with the
prover, so the repository ignores their lock files rather than committing
them.

## Check a theory of the library

Name the library's root with `--root`, as for any theory root:

```sh
graded_cli check --root knots --library-path ~/graded/src/mathematics Knots.Invariants.Jones
```

Graded finds each required library by its name. It looks first in each
`--library-path` directory you give, in order, then among the libraries
[fetched](#fetch-the-libraries-yours-requires) for your library into its
`.graded/libraries`, then in the directories of the colon-separated
`GRADED_LIBRARY_PATH`, and last in the directory that holds the root, so
libraries kept side by side find each other without options. An
entry is either a library's root or a directory whose subdirectories are
library roots. The first library found under a name is used. Two libraries
of the same name in one entry are an error, because the choice between them
would be arbitrary.

The prelude comes from the library that owns `Prelude`, normally
`mathematics`. A theory outside `Prelude` imports it implicitly, as it would
in a single root, so that import also needs the owning library among its
library's requirements.

`check`, `audit`, `evidence`, `export`, `html`, `pack` and `smtlib` all accept
`--library-path`. A root without a `library.json` behaves as before: every
theory is read beneath it and every import is allowed.

A library's images can be packed, so that later loads read them without
opening a file for each: `graded_cli pack --root knots` checks every theory of
the library, reusing current images, and packs their images, under the
library's name and the digest of its sources ([packs](checking.md#packs)).
The pack records the library's interface digest, one digest of every
theory's interface, which `pack` prints
([interface digest](checking.md#a-librarys-interface-digest)). Pack each
required library from its own root.

A builder can publish a library's pack into a remote cache with `graded_cli
share --remote`, under a key that digests the library's sources, the
sources of every library it requires and the build that checked it. A
machine naming the cache with `--remote-cache URL` or `GRADED_REMOTE_CACHE`
then fetches the packs of the libraries its root's library requires, as
long as their sources and its build are exactly those, and reads them only
if a builder it trusts signed them ([remote caches](checking.md#remote-caches)).
A fresh checkout of a library built on the mathematics library can so start
from its requirements' images rather than check them.

The repository holds libraries of its own beneath `src/libraries`, built on
the mathematics library in this way:

| Library | Namespaces | Requires |
| --- | --- | --- |
| `sail` | `Language.Sail` | `mathematics` |
| `aarch64` | `Language.AArch64.Configuration`, `Language.AArch64.Specification` | `mathematics`, `sail` |
| `riscv` | `Language.RISCV` | `mathematics`, `sail` |
| `aarch64-logic` | `Language.AArch64` | `aarch64`, `mathematics`, `sail` |
| `aarch64-cryptography` | `Cryptography.AES.Implementation`, `Cryptography.OneTimePad.Implementation` | `aarch64`, `aarch64-logic`, `cryptography`, `mathematics`, `sail` |
| `complexity` | `Complexity` | `mathematics` |
| `cryptography` | `Cryptography` | `mathematics` |
| `economics` | `Economics`, `Finance`, `GameTheory`, `SocialChoice` | `mathematics` |
| `machine-learning` | `MachineLearning` | `mathematics` |
| `ocaml` | `Language.OCaml`, `Logic.Graded.Implementation` | `mathematics` |
| `parsing` | `Language.Parser` | `mathematics` |
| `physics` | `Physics` | `mathematics` |
| `programming-languages` | `Language.Lambda`, `Language.PiCalculus`, `Language.TypeSystems` | `mathematics` |
| `privacy` | `Language.SQL.Privacy`, `Privacy` | `mathematics`, `sql` |
| `sql` | `Language.SQL` | `mathematics` |

From a checkout, check one of their theories from its library's root, naming
the mathematics library with `--library-path`; the other libraries are found
beside it:

```sh
graded_cli check --root src/libraries/sail --library-path src/mathematics Language.Sail.Bitvector
```

## Fetch the libraries yours requires

A *library store* holds published releases of libraries: their sources and
the packs of their checked theories. `graded_cli fetch` fetches every library
yours requires, directly or not, from the stores you name:

```sh
graded_cli fetch --root knots --store /shared/graded-libraries
```

```text
Fetched mathematics (sources f9620348a1c2) into .graded/libraries/mathematics; its pack 3f9c0d17b2e4, signed by builder ci@farm (ED25519 key SHA256:gRhq…), is copied into the store.
```

Name a store with `--store STORE`, which may be repeated, or list stores
one a line in `graded/library-stores` under your configuration directory
(`XDG_CONFIG_HOME`, by default `~/.config`). Stores are searched in that
order. A store is a directory, or an `http://` or `https://` URL of a server
serving one ([served stores](#serve-a-store-over-http)).

Fetch chooses each library's sources as follows:

- If `library.lock` lists the library, fetch takes the sources of the
  digest the lock records, so that everyone checking out your library gets
  exactly the sources it was last checked with.
- Otherwise, or with `--update`, fetch takes the sources that the store
  records for a release. The release is the one your manifest
  [pins](#pin-the-prover-release), or else the release of the prover
  running. The libraries of this repository are versioned together with
  the prover, so release `2026-12-27` of `mathematics` is the one that
  prover release checks.

A lock written by another prover release is refused, since its libraries
belong to that release: use that release, or fetch with `--update` to move
to the current release's libraries.

Before anything is written, fetch verifies each library:

- By default, fetch copies the library's pack into your store of theory
  images, as a [signed pack](checking.md#signed-packs) is copied: a builder
  you trust must have signed a pack of exactly those sources, checked by
  this prover's kernel. Trust the builder with `--trusted-builder FILE` or
  in `graded/trusted-builders`. Later checks read the copied pack only while
  they still trust its builder, so list the builder's key in
  `graded/trusted-builders` rather than giving it to each command.
- The pack is sought in the store that holds the library's sources, then in
  the other stores, then in the [remote cache](checking.md#remote-caches)
  that `--remote-cache URL` or `GRADED_REMOTE_CACHE` names. A store in a
  directory offers the packs `share --pack` published in it; a served store
  and the remote cache offer the pack published under the library's key,
  which digests its sources, the sources of every library it requires and
  this build. A source that cannot be reached is not asked again.
- With `--cold`, fetch reads no pack. The theories of the libraries fetched
  are then checked from source, as each check needs them, and their images
  written to your own store. To check a whole library at once, run
  `graded_cli pack --root .graded/libraries/NAME --artefacts verify`.

Fetch then writes each library's sources into `.graded/libraries/NAME`
beneath your library's root. Each file is checked against the digest the
store lists for it, and the whole against the library's digest, before it is
moved into place. A library already present with the same digest is kept. A
library fetched before that your library no longer requires is removed.
Last, fetch writes `library.lock`, recording the libraries it fetched.

Fetch refuses, exiting with status 1 and writing nothing, when:

- no store records the release, or holds the sources the lock pins: the
  message names the library, the release or digest, and the stores searched;
- a store's listing or file does not match the digest that names it;
- a library's manifest pins another prover release;
- no builder is trusted, or no pack of the library's sources signed by a
  trusted builder and checked by this kernel is published. The message
  names the library and, for each place searched, why it offered no pack:
  none published, a signature refused, or the server unreachable. It
  suggests `--trusted-builder` or `--cold`.

A served store that cannot be reached when it is opened is a usage error,
exiting with status 2.

`GRADED_SIGNED_IMAGES=off` reads no signed pack, so fetch then needs
`--cold`.

## Publish a library into a store

`graded_cli library publish` publishes the sources of the library at
`--root` into a library store, creating it if it does not exist:

```sh
graded_cli library publish --root src/mathematics --to /shared/graded-libraries
graded_cli share --pack --root src/mathematics --to /shared/graded-libraries --signing-key ~/.ssh/builder_ed25519
```

The first command records the sources as the library's release for the
release it pins, or else for the prover's. The second checks the library
and publishes its signed pack in the same store, which fetch verifies. A
release's record is never changed: publishing other sources under a
release already recorded is refused. A development version's record, such
as `2026-12-27-dev`, is replaced by each publication.

A store is a directory that can be shared on a network file system or
served as it is, since no file is changed once it is written, except a
development version's record:

| Path | Contents |
| --- | --- |
| `graded-library-store` | The marker of a store of this format |
| `objects/ab/ab12…` | Each source file, named by the BLAKE2b-256 digest of its content |
| `libraries/NAME/DIGEST.sources` | A library's sources: each file's path and digest, as its digest is computed |
| `libraries/NAME/releases/RELEASE` | The digest of the sources published for a release |
| `packs/` | Signed packs, as `share --pack` publishes them |
| `keys/KEY` | The pack published under a key, as `share --remote` publishes it |

Nothing in a store is trusted: the listing of a library's sources is the
text whose digest names it, and each file is checked against the digest the
listing gives it.

### Serve a store over HTTP

Any web server that serves a store's directory as static files serves the
store: fetch reads it with `GET` alone. Publish into the directory, with
`library publish` for the sources and with `share --remote` for each
library's pack, which the served store then offers under the library's key:

```sh
graded_cli library publish --root src/mathematics --to /srv/graded-libraries
graded_cli share --remote --root src/mathematics --remote-cache /srv/graded-libraries --signing-key ~/.ssh/builder_ed25519
graded_cli fetch --root knots --store https://graded.example.org/libraries
```

Fetch speaks HTTP through `curl`, with the timeouts and credentials of a
[remote cache](checking.md#remote-caches). It fetches each file into a
private directory that it removes when it exits, a library's sources four
at a time. A listing or source file that does not match its digest is
fetched once more before fetch refuses it, so that a transfer damaged on
its way does not stop the fetch. `library publish --to` takes only a
directory.

## List what a new version changes for its dependants

`graded_cli library changes` lists what a later version of a library removed
or restated of what an earlier one exports, so that the authors of the
libraries built on it know what may break:

```sh
graded_cli library changes old/knots knots
graded_cli library changes --store /shared/graded-libraries mathematics@2026-12-23 mathematics@2026-12-27
```

Each version is a library's root, or `NAME@RELEASE` or `NAME@DIGEST` in a
library store named with `--store` or in `graded/library-stores`. Every
theory of a library may be imported, so every theory is part of what it
exports. The list, in Markdown, gives:

- the theories removed, including those moved to another library;
- for each theory kept, the declarations removed and those restated, each
  with its statement as it was and as it is, and the theories it no longer
  re-exports with `import … public`;
- how many theories were added, and how many were edited without changing
  a statement.

The two versions are compared from their sources, without checking them, so
the comparison takes seconds even for the mathematics library. A
declaration is known by the names its command declares, and stated by the
text of the command up to its proofs, compared with runs of white space
collapsed. A statement laid out anew, or a changed proof or documentation, is
no change. A command that declares no name, such as an instance or a
notation, is compared by its text alone. A statement whose text is unchanged
but whose meaning changed with what it imports is not listed.

Each release of the repository lists these changes for each of its libraries
in `releases/CHANGES-RELEASE.md`, beside the release notes
([release procedure](../releases/README.md)).

## Work on a library in the editor and with agents

The language server `graded_lsp` and the MCP server `graded_mcp` take
`--root` and `--library-path` too, and find a library's requirements in the
same places. Give either your library's root:

```sh
graded_mcp --root ~/graded/knots --library-path ~/graded/src/mathematics
```

- Each theory is read from the root of the library that owns it. An import
  outside your library's requirements is refused with `import.boundary`, in
  the editor and in research checks alike.
- A file in the root of a required library is named as in that root, so you
  can open the mathematics library's `Order/Bounds.grd` beside your own
  theories, check it and step through its proofs. A file is named only by the
  library that owns its name: a file beneath your root whose namespace your
  manifest does not list has no theory name until you add the namespace.
- The required libraries are read-only. `graded_commit` refuses an edit, move
  or deletion of a theory your library does not own with `commit.read_only`.
  To change a required library, work in a session whose root is that library.
  Research keeps its state, such as checkpoints and commit records, in
  `.graded` beneath your library's root.
- To split a library, or move theories from one library to another, start a
  standalone research server that names the other libraries writable:

  ```sh
  graded_mcp --standalone --root ~/graded/src/mathematics \
    --library-path ~/graded/src/libraries --writable-library knots
  ```

  The session reads every library on the library path and writes the root's
  library and `knots`, which a batch may create. One batch gives the new
  `library.json`, moves each theory unchanged with `moveFrom` alone, and edits
  the umbrellas that stop exporting what moved; it is checked with every
  affected library together, and a moved theory keeps its checked image. See
  [Move theories between libraries](mcp.md#move-theories-between-libraries).

In VS Code, set `graded.theoryRoot` to your library's root and, unless its
requirements lie beside it or on `GRADED_LIBRARY_PATH`, list where they are in
`graded.libraryPath`. An MCP bridge that attaches to the language server for
the same root uses that server's libraries, as it uses its other settings.

## What a theory may import

A theory belongs to the library whose namespaces include the longest prefix
of its name. One library may therefore own a namespace nested inside another
library's namespace, such as `Language.Sail` inside `Language`. Graded
applies three rules when it discovers an import:

- A theory may import theories of its own library and of the libraries its
  library requires.
- Requirements are not transitive, just as imports are not. A library that
  imports from `mathematics` and from a library built on it lists both.
- The requirements form no cycle, and no namespace is owned twice.

An import that breaks a rule is reported where it is written, with the code
`import.boundary`:

```text
error[import.boundary]: no library owns the theory Function.Basic
  --> Knots/Basic.grd:4:13
```

A requirement that cannot be found, a cycle of requirements, or a namespace
owned twice stops the command before any theory is checked.

These rules mean a library never sees the libraries built on it. A library
can therefore be checked, cached and distributed above its requirements:
changing a library cannot invalidate the libraries it requires.

## Keep the manifest in step with the sources

The library wiring audit (`dune build @tests/library-wiring` in this
repository) audits each of the repository's libraries with its requirements.
It reports a theory beneath a library's root that no namespace of its
manifest owns, or that another library owns, a namespace that owns no
theory, and an import that the library may not make. When you add a
top-level subject to the mathematics library, add its namespace to
`src/mathematics/library.json` in the same change.

Every directory at or below one of a library's namespaces has an owner
theory named after it, which publicly re-exports the directory's theories
and its subdirectories' owners. The directories above the namespaces have
none: the `knots` root's `Knots/` directory has the owner `Knots.Knots`, and
in a library owning `Language.Sail`, `Language/` has no owner. A directory
holds what every library resolved with it holds there, so the owner of a
namespace re-exports the subtrees within it that a required library owns.
Each theory is reachable from the owners of its library's namespaces. Only
the library that supplies the prelude holds `Prelude`, and its root is
owned by its one theory outside the prelude, as `Standard` owns the
mathematics library's.
