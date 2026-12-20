"""Select a stratified SAT Competition subset from the GBD metadata database.

Usage: python3 -I bench/gbd.py META_DB OUTPUT_MANIFEST [--per-track N] [--max-bytes B] TRACK ...

META_DB is GBD's meta.db (https://benchmark-database.de/getdatabase/meta.db),
downloaded by the caller into a fresh directory: it is untrusted data and is
only opened read-only. For each track (for example main_2023), the instances
with a known result are taken round-robin across their families, each family
in hash order, skipping those whose compressed size (an HTTP HEAD request)
exceeds B bytes, until N are chosen. The output is a corpus manifest for
bench/fetch.py with one single-file xz archive per instance, named by its GBD
hash, whose family is its track. SHA-256 digests are recorded by the first
`fetch.py --pin`.
"""

import json
import sqlite3
import sys
import urllib.request


def compressed_size(hash_):
    request = urllib.request.Request(f"https://benchmark-database.de/file/{hash_}", method="HEAD")
    with urllib.request.urlopen(request, timeout=60) as response:
        return int(response.headers.get("Content-Length", "0"))


def select(database, track, per_track, max_bytes):
    rows = database.execute(
        "select f.hash, f.family, f.result from features f join track t on t.hash = f.hash "
        "where t.value = ? and f.result in ('sat', 'unsat') order by f.family, f.hash", (track,)).fetchall()
    families = {}
    for hash_, family, result in rows:
        families.setdefault(family, []).append((hash_, result))
    queues = [families[family] for family in sorted(families)]
    names = sorted(families)
    chosen = []
    while len(chosen) < per_track and any(queues):
        for family, queue in zip(names, queues):
            if len(chosen) >= per_track:
                break
            while queue:
                hash_, result = queue.pop(0)
                size = compressed_size(hash_)
                if size <= max_bytes:
                    chosen.append({"name": hash_, "family": track, "source_family": family, "status": result,
                                   "format": "xz", "bytes": size,
                                   "url": f"https://benchmark-database.de/file/{hash_}", "sha256": None})
                    break
    return chosen


def main(arguments):
    per_track, max_bytes, positional = 100, 20_000_000, []
    while arguments:
        argument = arguments.pop(0)
        if argument == "--per-track":
            per_track = int(arguments.pop(0))
        elif argument == "--max-bytes":
            max_bytes = int(arguments.pop(0))
        else:
            positional.append(argument)
    if len(positional) < 3:
        sys.exit(__doc__)
    meta, output, tracks = positional[0], positional[1], positional[2:]
    database = sqlite3.connect(f"file:{meta}?mode=ro", uri=True)
    archives = []
    for track in tracks:
        selected = select(database, track, per_track, max_bytes)
        print(f"{track}: {len(selected)} instances", file=sys.stderr)
        archives.extend(selected)
    manifest = {
        "corpus": "satcomp-main",
        "description": (f"Stratified subset of the SAT Competition main tracks {', '.join(tracks)} from GBD "
                        f"(benchmark-database.de): at most {per_track} instances with a known result per track, "
                        f"round-robin across families in hash order, compressed size at most {max_bytes} bytes."),
        "language": "dimacs",
        "archives": archives,
    }
    with open(output, "w") as stream:
        stream.write(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])
