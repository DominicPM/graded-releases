"""Fetch benchmark corpora by hash into a cache outside the repository.

Usage: python3 -I bench/fetch.py MANIFEST [ARCHIVE ...] [--pin]

An archive is a tar file (gzip or zstd compressed); with "format": "xz" a
single xz-compressed instance, unpacked to the entry's "file" (by default
NAME.cnf); with "format": "gzip" a single gzip-compressed file, unpacked to
its "file"; or with "format": "plain" a single uncompressed file, saved as
its "file". An entry with a "member" downloads only that member of the zip
archive at its URL, which must be stored uncompressed in the archive, by
HTTP range requests; the hashes are then those of the member, and its
"format" says how to unpack it.

Each archive of the manifest (bench/corpora/*.json) is downloaded into a new,
empty directory below the cache (GRADED_BENCH_CACHE, default
~/.cache/graded-bench), its SHA-256 (and MD5, when the manifest records one)
is verified, and it is unpacked with bsdtar into a second new, empty
directory. Downloaded files are untrusted data: nothing in them is executed,
symbolic links and special files are removed, and entries may not leave the
extraction directory. The finished directory is
CACHE/CORPUS/NAME-SHA256PREFIX/files and its path is printed. An archive
whose hash is not yet recorded is refused unless --pin is given, which
records the hash of the downloaded file in the manifest.
"""

import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import urllib.parse
import urllib.request


def digests(path):
    sha256, md5 = hashlib.sha256(), hashlib.md5()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            sha256.update(block)
            md5.update(block)
    return sha256.hexdigest(), md5.hexdigest()


def ranged(url, start, end):
    """The bytes START to END, inclusive, of the resource at URL."""
    request = urllib.request.Request(url, headers={"Range": f"bytes={start}-{end}"})
    with urllib.request.urlopen(request, timeout=120) as response:
        if response.status != 206:
            raise RuntimeError(url + ": the server does not serve byte ranges")
        data = response.read()
    if len(data) != end - start + 1:
        raise RuntimeError(url + ": short range response")
    return data


def zip_member(url, member, output):
    """Copy the member named MEMBER of the zip archive at URL, stored without
    compression, to the file OUTPUT, reading the central directory (in its
    64-bit form where present) and then only that member."""
    request = urllib.request.Request(url, method="HEAD")
    with urllib.request.urlopen(request, timeout=120) as response:
        size = int(response.headers["Content-Length"])
    tail_start = max(0, size - 65558)
    tail = ranged(url, tail_start, size - 1)
    end = tail.rfind(b"PK\x05\x06")
    if end < 0:
        raise RuntimeError(url + ": no end of the central directory")
    count, directory_size, directory_offset = struct.unpack("<HII", tail[end + 10:end + 20])
    locator = tail.rfind(b"PK\x06\x07", 0, end)
    if locator >= 0:
        (record,) = struct.unpack("<Q", tail[locator + 8:locator + 16])
        directory_size, directory_offset = struct.unpack("<QQ", ranged(url, record + 40, record + 55))
    directory = ranged(url, directory_offset, directory_offset + directory_size - 1)
    offset = 0
    while offset + 46 <= len(directory):
        if directory[offset:offset + 4] != b"PK\x01\x02":
            raise RuntimeError(url + ": malformed central directory")
        method, = struct.unpack("<H", directory[offset + 10:offset + 12])
        compressed, = struct.unpack("<I", directory[offset + 20:offset + 24])
        name_length, extra_length, comment_length = struct.unpack("<HHH", directory[offset + 28:offset + 34])
        local, = struct.unpack("<I", directory[offset + 42:offset + 46])
        name = directory[offset + 46:offset + 46 + name_length].decode("utf-8", "replace")
        extra = directory[offset + 46 + name_length:offset + 46 + name_length + extra_length]
        if name == member:
            if 0xFFFFFFFF in (compressed, local):
                cursor = 0
                while cursor + 4 <= len(extra):
                    tag, length = struct.unpack("<HH", extra[cursor:cursor + 4])
                    if tag == 1:
                        values = list(struct.unpack("<" + "Q" * (length // 8), extra[cursor + 4:cursor + 4 + length]))
                        uncompressed, = struct.unpack("<I", directory[offset + 24:offset + 28])
                        if uncompressed == 0xFFFFFFFF:
                            values.pop(0)
                        if compressed == 0xFFFFFFFF:
                            compressed = values.pop(0)
                        if local == 0xFFFFFFFF:
                            local = values.pop(0)
                    cursor += 4 + length
            if method != 0:
                raise RuntimeError(f"{url}: member {member} is compressed in the archive")
            header = ranged(url, local, local + 29)
            local_name, local_extra = struct.unpack("<HH", header[26:30])
            start = local + 30 + local_name + local_extra
            with open(output, "wb") as stream:
                stream.write(ranged(url, start, start + compressed - 1) if compressed else b"")
            return
        offset += 46 + name_length + extra_length + comment_length
    raise RuntimeError(f"{url}: no member {member}")


def unpack(archive, entry, target):
    """Unpack ARCHIVE into the empty directory TARGET: a single xz-compressed
    instance (format "xz") becomes TARGET/FILE, by default TARGET/NAME.cnf,
    a single gzip-compressed or plain file (format "gzip" or "plain")
    becomes TARGET/FILE, and a tar archive is extracted with bsdtar, which
    refuses absolute paths and '..' entries by default."""
    url = entry["url"]
    if entry.get("format") == "xz":
        name = entry.get("file", entry["name"] + ".cnf")
        if os.path.basename(name) != name or name in ("", ".", ".."):
            raise RuntimeError("file name must be a plain name: " + name)
        with open(os.path.join(target, name), "wb") as output:
            subprocess.run(["xz", "-dc", archive], stdout=output, check=True)
        return
    if entry.get("format") in ("gzip", "plain"):
        name = entry["file"]
        if os.path.basename(name) != name or name in ("", ".", ".."):
            raise RuntimeError("file name must be a plain name: " + name)
        with open(os.path.join(target, name), "wb") as output:
            if entry["format"] == "gzip":
                subprocess.run(["gzip", "-dc", archive], stdout=output, check=True)
            else:
                with open(archive, "rb") as source:
                    shutil.copyfileobj(source, output)
        return
    command = ["bsdtar", "-x", "--no-same-owner", "--no-same-permissions", "-C", target]
    if urllib.parse.urlsplit(url).path.endswith(".zst"):
        decompress = subprocess.Popen(["zstd", "-dc", archive], stdout=subprocess.PIPE)
        subprocess.run(command + ["-f", "-"], stdin=decompress.stdout, check=True)
        decompress.stdout.close()
        if decompress.wait() != 0:
            raise RuntimeError("zstd failed on " + archive)
    else:
        subprocess.run(command + ["-f", archive], check=True)
    root = os.path.realpath(target)
    for directory, subdirectories, files in os.walk(target):
        for name in subdirectories + files:
            path = os.path.join(directory, name)
            if os.path.islink(path) or not (os.path.isdir(path) or os.path.isfile(path)):
                os.remove(path)
            elif not os.path.realpath(path).startswith(root + os.sep):
                raise RuntimeError("archive entry escapes its directory: " + path)


def fetch(cache, corpus, entry, pin):
    pinned = entry.get("sha256")
    if pinned:
        final = os.path.join(cache, corpus, entry["name"] + "-" + pinned[:16])
        if os.path.exists(os.path.join(final, "complete")):
            return os.path.join(final, "files")
    os.makedirs(os.path.join(cache, corpus), exist_ok=True)
    staging = tempfile.mkdtemp(prefix=entry["name"] + ".", dir=os.path.join(cache, corpus))
    try:
        download = os.path.join(staging, "download")
        os.mkdir(download)
        archive = os.path.join(download, "archive")
        if entry.get("member"):
            zip_member(entry["url"], entry["member"], archive)
        else:
            with urllib.request.urlopen(entry["url"], timeout=120) as response, open(archive, "wb") as output:
                shutil.copyfileobj(response, output)
        sha256, md5 = digests(archive)
        if entry.get("md5") and entry["md5"] != md5:
            raise RuntimeError(f"{entry['name']}: MD5 {md5} differs from the recorded {entry['md5']}")
        if pinned and pinned != sha256:
            raise RuntimeError(f"{entry['name']}: SHA-256 {sha256} differs from the recorded {pinned}")
        if not pinned:
            if not pin:
                raise RuntimeError(f"{entry['name']}: no recorded SHA-256; rerun with --pin to record {sha256}")
            entry["sha256"] = sha256
        files = os.path.join(staging, "files")
        os.mkdir(files)
        unpack(archive, entry, files)
        os.remove(archive)
        os.rmdir(download)
        with open(os.path.join(staging, "complete"), "w") as marker:
            marker.write(sha256 + "\n")
        final = os.path.join(cache, corpus, entry["name"] + "-" + sha256[:16])
        if os.path.exists(final):
            shutil.rmtree(staging)
        else:
            os.rename(staging, final)
        return os.path.join(final, "files")
    except BaseException:
        shutil.rmtree(staging, ignore_errors=True)
        raise


def main(arguments):
    pin = "--pin" in arguments
    arguments = [argument for argument in arguments if argument != "--pin"]
    if not arguments:
        sys.exit(__doc__)
    manifest_path, wanted = arguments[0], set(arguments[1:])
    with open(manifest_path) as stream:
        manifest = json.load(stream)
    cache = os.environ.get("GRADED_BENCH_CACHE", os.path.expanduser("~/.cache/graded-bench"))
    changed = False
    for entry in manifest["archives"]:
        if wanted and entry["name"] not in wanted:
            continue
        had = entry.get("sha256")
        print(fetch(cache, manifest["corpus"], entry, pin), flush=True)
        changed = changed or entry.get("sha256") != had
    if changed:
        with open(manifest_path, "w") as stream:
            stream.write(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])
