#!/usr/bin/env python3
"""Check every library of the repository, each after the libraries it requires.

The libraries are src/mathematics and each directory of src/libraries holding
a library.json. Each is checked with graded_cli check from its own root, with
the other libraries on the library path, naming the umbrella theory of each
namespace its manifest owns: an umbrella re-exports everything beneath it, so
this checks every theory the library wires in. All the checks share one
artefact store, so a library reads the images of the libraries it requires
rather than checking them again.

Libraries are found from their manifests, never listed here, so a subject
moved into a library of its own is checked without editing this script.
"""

import argparse
import json
import os
import shlex
import subprocess
import sys

CHECKOUT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Refused(Exception):
    """The libraries cannot be ordered or checked as their manifests say."""


def manifests(checkout):
    """Each library's name mapped to its root and manifest."""
    roots = [os.path.join(checkout, "src", "mathematics")]
    libraries = os.path.join(checkout, "src", "libraries")
    if os.path.isdir(libraries):
        roots += [os.path.join(libraries, entry) for entry in sorted(os.listdir(libraries))
                  if os.path.isfile(os.path.join(libraries, entry, "library.json"))]
    found = {}
    for root in roots:
        with open(os.path.join(root, "library.json"), encoding="utf-8") as handle:
            manifest = json.load(handle)
        if manifest["name"] in found:
            raise Refused(f"two libraries are named {manifest['name']}: {found[manifest['name']][0]} and {root}")
        found[manifest["name"]] = (root, manifest)
    return found


def ordered(found):
    """The library names, each after every library it requires, ties by name."""
    order, done = [], set()
    pending = sorted(found)
    while pending:
        ready = [name for name in pending if set(found[name][1].get("requires", [])) <= done]
        if not ready:
            missing = {name: sorted(set(found[name][1].get("requires", [])) - done) for name in pending}
            raise Refused(f"the libraries' requirements cannot be ordered (unknown or cyclic): {missing}")
        order += ready
        done |= set(ready)
        pending = [name for name in pending if name not in done]
    return order


def umbrellas(root, manifest):
    """The umbrella theory of each namespace the manifest owns: Name.Space.Space
    in Name/Space/Space.grd, or a root theory Name in Name.grd."""
    theories = []
    for namespace in manifest["namespaces"]:
        path = namespace.replace(".", os.sep)
        last = namespace.split(".")[-1]
        if os.path.isfile(os.path.join(root, path, last + ".grd")):
            theories.append(f"{namespace}.{last}")
        elif os.path.isfile(os.path.join(root, path + ".grd")):
            theories.append(namespace)
        else:
            raise Refused(f"library {manifest['name']}: namespace {namespace} has no umbrella theory "
                          f"({os.path.join(path, last + '.grd')})")
    return theories


def commands(checkout, cli, jobs, extra, workers=None):
    """The check of each library, in order: its name and its command."""
    found = manifests(checkout)
    others = os.path.join(checkout, "src", "libraries")
    core = os.path.join(checkout, "src", "mathematics")
    planned = []
    for name in ordered(found):
        root, manifest = found[name]
        path = [argument for entry in (core, others) if os.path.abspath(entry) != os.path.abspath(root)
                for argument in ("--library-path", entry)]
        planned.append((name, [*cli, "check", "--root", root, *path, "--artefacts", "cache",
                               "--jobs", str(jobs), *(["--workers", str(workers)] if workers else []),
                               *extra, *umbrellas(root, manifest)]))
    return planned


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--cli", default="opam exec -- dune exec --root . --no-build graded_cli --",
                        help="the graded_cli command, split as a shell would (default: the checkout's build)")
    parser.add_argument("--jobs", type=int, default=4, help="theories each check runs at once (default 4)")
    parser.add_argument("--workers", type=int, help="worker processes each check spreads its theories over (default none)")
    parser.add_argument("--only", action="append", metavar="LIBRARY",
                        help="check only this library, after reading what it requires (repeatable)")
    parser.add_argument("--dry-run", action="store_true", help="print the commands instead of running them")
    parser.add_argument("extra", nargs="*", help="further graded_cli check options, after --")
    options = parser.parse_args()
    try:
        planned = commands(CHECKOUT, shlex.split(options.cli), options.jobs, options.extra, options.workers)
    except Refused as refusal:
        print(f"check-libraries: {refusal}", file=sys.stderr)
        return 2
    if options.only:
        unknown = sorted(set(options.only) - {name for name, _ in planned})
        if unknown:
            print(f"check-libraries: no library is named {', '.join(unknown)}", file=sys.stderr)
            return 2
        planned = [(name, command) for name, command in planned if name in options.only]
    failed = []
    for name, command in planned:
        print(f"check-libraries: {name}: {shlex.join(command)}", flush=True)
        if options.dry_run:
            continue
        if subprocess.run(command, cwd=CHECKOUT).returncode != 0:
            failed.append(name)
    if failed:
        print(f"check-libraries: failed: {', '.join(failed)}", file=sys.stderr)
        return 1
    if not options.dry_run:
        print(f"check-libraries: {len(planned)} libraries checked")
    return 0


if __name__ == "__main__":
    sys.exit(main())
