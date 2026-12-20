"""Summarise translator coverage and rank refused dependencies of entry points.

Dependency reachability is not a claim that a particular refusal caused a
caller's failure. The original diagnostic remains the evidence for refusal.
"""

import argparse
import collections
import csv
import sys
from pathlib import Path


def rows(path, header):
    with path.open(encoding="utf-8", newline="") as source:
        reader = csv.reader(source, delimiter="\t")
        if next(reader, None) != header:
            raise ValueError(f"{path}: unexpected report header")
        for number, row in enumerate(reader, 2):
            if len(row) != len(header):
                raise ValueError(f"{path}:{number}: malformed report row")
            yield row


def report(directory, roots):
    outcomes = {}
    for kind, filename in [("function", "functions.tsv"), ("constant", "constants.tsv"),
                           ("type", "types.tsv"), ("register", "registers.tsv")]:
        for name, status, detail in rows(directory / filename, ["# sail", "status", "detail"]):
            if status not in {"translated", "inline", "refused", "not_selected"} and (
                kind != "function" or status != "specialized"
            ):
                raise ValueError(f"{filename}: unknown status {status}")
            key = kind, name
            if key in outcomes:
                raise ValueError(f"{filename}: duplicate declaration {name}")
            outcomes[key] = status, detail
    reverse = collections.defaultdict(set)
    nodes = set(outcomes)
    for kind, name, dependency_kind, dependency in rows(
            directory / "dependencies.tsv", ["# kind", "sail", "dependency_kind", "dependency"]):
        caller, callee = (kind, name), (dependency_kind, dependency)
        reverse[callee].add(caller)
        nodes.update((caller, callee))
    requested = {("function", name) for name in roots}
    missing = requested - nodes
    if missing:
        raise ValueError("unknown roots: " + ", ".join(sorted(name for _, name in missing)))
    if not requested:
        requested = {key for key, (status, _) in outcomes.items()
                     if key[0] == "function" and status != "not_selected"}
    counts = collections.Counter((kind, status) for (kind, _), (status, _) in outcomes.items())
    ranking = []
    for key, (status, detail) in outcomes.items():
        if status != "refused":
            continue
        visited, pending = {key}, [key]
        while pending:
            for caller in reverse[pending.pop()]:
                if caller not in visited:
                    visited.add(caller)
                    pending.append(caller)
        affected = sorted(name for kind, name in requested & visited)
        if affected:
            ranking.append((len(affected), key, detail, affected))
    ranking.sort(key=lambda row: (-row[0], row[1]))
    return counts, ranking


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--root", action="append", default=[], help="Sail function entry point; repeatable")
    args = parser.parse_args()
    try:
        counts, ranking = report(args.directory, args.root)
    except (OSError, ValueError) as error:
        parser.exit(2, f"coverage: {error}\n")
    print("kind\tstatus\tcount")
    for (kind, status), count in sorted(counts.items()):
        print(f"{kind}\t{status}\t{count}")
    print("\nRefused dependencies ranked by reachable entry points (not proven causes):")
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["entry_points", "kind", "sail", "diagnostic", "reachable_roots"])
    for count, (kind, name), detail, affected in ranking:
        writer.writerow([count, kind, name, detail, ",".join(affected)])


if __name__ == "__main__":
    main()
