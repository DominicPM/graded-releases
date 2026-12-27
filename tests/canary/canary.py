#!/usr/bin/env python3
"""Check the canary theories with two builds of the prover and compare them.

A prover change must not break or markedly slow a library theory that
depends on it.  This runner checks every theory named in theories.txt, with
its whole import closure, through a standalone graded_mcp of each build: the
unchanged baseline first, then the candidate.  Each build gets a fresh private
image store, so every theory of the closures is first checked from its source
by that build's own automation, and a runtime directory of its own, so neither
server attaches to an editor's or another agent's shared authority.

For every theory checked it records the verdict and the work its commands
charged (documentSteps of the theory profile) in its first check, which does
not depend on the machine or its load, nor on the canaries checked before it,
the work they did uncharged (documentUnchargedSteps), such as computing
shared and cached values, which does depend on what was checked before, and
the elapsed time, which depends on the machine too.  It prints a table of
the canary theories, before and after, and exits 1 when the candidate fails a
theory that the baseline checks, or charges more than SLACK times what the
baseline charged for one (at least FLOOR, so that a small theory may grow by a
small amount), or does more than SLACK times the uncharged work (at least
UNCHARGED_FLOOR, which absorbs the shared work that moves between theories).
Exit status 2 means the comparison could not be made.

Besides the theories of theories.txt, which stay the floor, the run selects
the theories the change may affect. It finds the OCaml modules changed, by
comparing the sources the two builds were built from, or this checkout with
--changed-since REV, and maps each to the engines and methods it implements
by mechanisms.txt, refusing a changed module beneath a gated directory that
has no row. It then checks the theories whose proofs used any of them, or
the methods and engines --users-of names, as the theory images of an
artefact store record it, read by the baseline build's graded_cli users,
and a deterministic sample of the other theories. A selection too large for
--users-limit theories or --users-seconds of recorded checking is chosen by
cost: in turn for each name, the user whose proofs took longest for the
checking its closure adds, then the sample within what remains. The table
and selection.json give each theory's reason, and --selected-only leaves
out the list.

The table ends with each library's verdict: the theories of its own checked
by both builds, the regressions among them, and its growth in counted work.

Each theory is checked in the library that owns it: the server of a library
has that library's root as its root, and finds the libraries it requires on
the library path, the mathematics library and --library-path.

Both builds check one snapshot of the libraries, taken when the run starts,
so that a commit landing in the checkout meanwhile cannot change the source
between the phases: a library in git is archived at the commit its checkout
has, which the results record, with the paths beneath it that have
uncommitted changes, which the run excludes and names; one outside git is
copied, and the results record a digest of its files. Saved baseline
results are reused only for the same snapshot.

One run at a time holds the machine-wide slot directory (--slot), and checks
one canary theory at a time.  See docs/contributing.md, "Prover changes".
"""

import argparse
import hashlib
import json
import os
import queue
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKOUT = os.path.dirname(os.path.dirname(HERE))

# The uncharged work below which growth is measured from this floor: shared
# and cached values are computed uncharged by whichever theory first wants
# them, so a theory's count moves with what was checked before it.  A
# regression the charged steps missed, a case split forcing every
# transported fact of its theory's ancestry, cost a declaration 121 s.
UNCHARGED_FLOOR = 20_000_000

# Recorded seconds of checking that a selection beyond the list may add, by
# default: the closures of the theories selected, less what the list's
# closures check anyway, each theory costing its latest recorded check.
SELECTION_SECONDS = 3600

# How many of each name's users, those whose proofs took longest, a
# selection too large to take whole weighs against their cost.
SELECTION_POOL = 60

# The job limit of the MCP server, and the poll interval within it.
MAX_JOB_SECONDS = 3600
POLL_SECONDS = 30


class Unavailable(Exception):
    """The comparison cannot be made; the message says why."""


def executable(build, name="graded_mcp"):
    """The graded_mcp, or the program [name], of a _build directory or of a
    checkout containing one."""
    for candidate in (os.path.join(build, "default", "bin", name + ".exe"),
                      os.path.join(build, "_build", "default", "bin", name + ".exe")):
        if os.access(candidate, os.X_OK):
            return os.path.abspath(candidate)
    raise Unavailable(f"no {name}.exe under {build}; build it with "
                      f"opam exec -- dune build --root . bin/{name}.exe")


def cli_executable(build):
    """The graded_cli of a build."""
    return executable(build, "graded_cli")


class Libraries:
    """The libraries a run checks: the library at [primary], normally the
    mathematics library, and those the entries of [path] offer, each entry a
    library's root or a directory of library roots, the first library of
    each name winning, as graded reads a library path (docs/libraries.md).
    A theory belongs to the library owning the longest prefix of its name.
    A primary root without a manifest is a lone root owning every theory."""

    MANIFEST = "library.json"

    def __init__(self, primary, path):
        self.primary, self.path = primary, path
        self.namespaces = []
        self.names = {primary: os.path.basename(os.path.normpath(primary))}
        if not os.path.isfile(os.path.join(primary, self.MANIFEST)):
            return
        names = set()
        for root in [primary] + [root for entry in path for root in self.offered(entry)]:
            manifest = self.manifest(root)
            if manifest["name"] not in names:
                names.add(manifest["name"])
                self.names[root] = manifest["name"]
                self.namespaces += [(namespace, root) for namespace in manifest.get("namespaces", [])]

    def offered(self, entry):
        if os.path.isfile(os.path.join(entry, self.MANIFEST)):
            return [entry]
        if not os.path.isdir(entry):
            return []
        return [os.path.join(entry, name) for name in sorted(os.listdir(entry))
                if os.path.isfile(os.path.join(entry, name, self.MANIFEST))]

    def manifest(self, root):
        try:
            with open(os.path.join(root, self.MANIFEST), encoding="utf-8") as manifest:
                return json.load(manifest)
        except (OSError, ValueError) as error:
            raise Unavailable(f"the library manifest of {root} cannot be read: {error}") from error

    def root(self, theory):
        """The root of the library owning [theory], if any owns it."""
        if not self.namespaces:
            return self.primary
        owners = [(namespace, root) for namespace, root in self.namespaces
                  if theory == namespace or theory.startswith(namespace + ".")]
        return max(owners, key=lambda owner: owner[0].count("."))[1] if owners else None

    def name(self, theory):
        """The name of the library owning [theory], or None."""
        root = self.root(theory)
        return None if root is None else self.names.get(root)

    def source(self, theory):
        """The source file of [theory] in the library owning it, if any."""
        root = self.root(theory)
        return None if root is None else os.path.join(root, *theory.split(".")) + ".grd"

    def holds(self, theory):
        """Whether the library owning [theory] holds its source."""
        source = self.source(theory)
        return source is not None and os.path.isfile(source)

    def search(self):
        """The --library-path arguments of a server of any of the libraries."""
        return [argument for entry in [self.primary] + self.path for argument in ("--library-path", entry)]


def git_output(directory, *arguments):
    """The output of git [arguments] run in [directory], or None where it fails."""
    run = subprocess.run(["git", "-C", directory, *arguments], capture_output=True, text=True)
    return run.stdout.rstrip("\n") if run.returncode == 0 else None


def tree_digest(directory):
    """A digest of the relative paths and contents of the files beneath [directory]."""
    digest = hashlib.sha256()
    for parent, directories, files in os.walk(directory):
        directories.sort()
        for name in sorted(files):
            path = os.path.join(parent, name)
            digest.update(os.path.relpath(path, directory).encode() + b"\0")
            with open(path, "rb") as contents:
                digest.update(hashlib.sha256(contents.read()).digest())
    return digest.hexdigest()


def snapshot(directories, destination):
    """Copies of the library directories [directories] beneath [destination],
    in their order, and the identity of each source: the commit of a
    directory in git, which is archived at that commit, with the paths of
    its uncommitted and untracked changes, which the copy excludes, or the
    digest of a copied directory outside git. A directory that does not
    exist is passed through, without identity."""
    copies, sources, commits = [], [], {}
    for number, directory in enumerate(directories):
        if not os.path.isdir(directory):
            copies.append(directory)
            continue
        target = os.path.join(destination, str(number))
        top = git_output(directory, "rev-parse", "--show-toplevel")
        if top is None:
            shutil.copytree(directory, target, symlinks=True)
            copies.append(target)
            sources.append({"directory": directory, "digest": tree_digest(target)})
            continue
        relative = os.path.relpath(os.path.realpath(directory), os.path.realpath(top))
        commit = commits.setdefault(top, git_output(top, "rev-parse", "HEAD"))
        changes = git_output(top, "status", "--porcelain", "--untracked-files=all", "--", relative)
        if commit is None or changes is None:
            raise Unavailable(f"the git checkout of {directory} cannot be read")
        excluded = [line[3:] for line in changes.splitlines()]
        if excluded:
            shown = ", ".join(excluded[:10]) + (f" and {len(excluded) - 10} more" if len(excluded) > 10 else "")
            print(f"canary: checking {directory} at {commit[:10]}, excluding its uncommitted changes to {shown}",
                  file=sys.stderr, flush=True)
        os.makedirs(target)
        archive = subprocess.Popen(["git", "-C", top, "archive", "--format=tar", commit, "--", relative],
                                   stdout=subprocess.PIPE)
        extract = subprocess.run(["tar", "-x", "-C", target], stdin=archive.stdout, capture_output=True, text=True)
        archive.stdout.close()
        if archive.wait() != 0 or extract.returncode != 0:
            raise Unavailable(f"{directory} cannot be archived at {commit}: {extract.stderr.strip()[:2000]}")
        copies.append(os.path.normpath(os.path.join(target, relative)))
        sources.append({"directory": directory, "commit": commit, "excluded": excluded})
    return copies, sources


def snapshot_identity(sources):
    """What makes two snapshots the same: each directory's commit or digest,
    whatever uncommitted changes were excluded from it."""
    return [{key: value for key, value in source.items() if key != "excluded"} for source in sources]


class Mechanisms:
    """The table of mechanisms.txt: the names, engines and built-in methods,
    that each prover module implements, and the gated directories, beneath
    which every module needs a row."""

    EVERY, NONE = "*", "-"

    def __init__(self, path):
        self.path, self.gates, self.rows = path, [], {}
        try:
            with open(path, encoding="utf-8") as table:
                lines = table.readlines()
        except OSError as error:
            raise Unavailable(f"the mechanism table {path} cannot be read: {error}") from error
        for number, line in enumerate(lines, 1):
            words = line.split("#", 1)[0].split()
            if not words:
                continue
            if words[0] == "gate" and len(words) == 2:
                self.gates.append(words[1].rstrip("/") + "/")
            elif len(words) >= 2 and words[0] not in self.rows \
                    and (words[1:] in ([self.EVERY], [self.NONE]) or not {self.EVERY, self.NONE} & set(words[1:])):
                self.rows[words[0]] = words[1:]
            else:
                raise Unavailable(f"{path}:{number}: not a gate, nor a module's first row with names, *, or -: "
                                  f"{line.strip()}")

    def gated(self, module):
        return any(module.startswith(gate) for gate in self.gates)

    def classify(self, files):
        """What the changed [files], paths below the checkout, select: a
        dict of the names by the modules changed that implement each, the
        modules that select every theory, those that select nothing by
        their rows, those outside the gates without a row, and the files
        that are no OCaml module. A gated module without a row is refused,
        naming the table."""
        names, every, quiet, outside, unmapped = {}, [], [], [], []
        other = sorted(path for path in set(files) if module_of(path) is None)
        for module in sorted({module_of(path) for path in files} - {None}):
            if module in self.rows:
                row = self.rows[module]
                if row == [self.EVERY]:
                    every.append(module)
                elif row == [self.NONE]:
                    quiet.append(module)
                else:
                    for name in row:
                        names.setdefault(name, []).append(module)
            elif self.gated(module):
                unmapped.append(module)
            else:
                outside.append(module)
        if unmapped:
            raise Unavailable(f"no row of {self.path} maps the changed automation module"
                              f"{'s' if len(unmapped) > 1 else ''} {', '.join(unmapped)}: add a row naming "
                              "the engines and methods each implements, * for shared machinery or - for none")
        return {"names": names, "every": every, "quiet": quiet, "outside": outside, "other": other}


def module_of(path):
    """The module of an OCaml source [path] below the checkout, its path
    without .ml or .mli, or None for any other file."""
    stem, extension = os.path.splitext(path)
    return stem if extension in (".ml", ".mli") and path.startswith("src/") else None


def changed_since(checkout, revision):
    """The files below src/ that [checkout] changes since [revision], with
    its uncommitted and untracked changes."""
    changed = git_output(checkout, "diff", "--name-only", revision, "--", "src")
    untracked = git_output(checkout, "ls-files", "--others", "--exclude-standard", "--", "src")
    if changed is None or untracked is None:
        raise Unavailable(f"git cannot compare {checkout} with {revision}")
    return sorted(set(changed.splitlines()) | set(untracked.splitlines()))


def build_sources(build):
    """The copy of src/ a _build directory, or a checkout containing one,
    was built from, if it holds one."""
    for candidate in (os.path.join(build, "default", "src"), os.path.join(build, "_build", "default", "src")):
        if os.path.isdir(candidate):
            return candidate
    return None


def ocaml_sources(directory):
    """The OCaml sources beneath the src/ directory [directory], as paths
    below the checkout, leaving out the libraries' theories."""
    found = set()
    for parent, directories, files in os.walk(directory):
        directories[:] = [name for name in directories
                          if os.path.relpath(os.path.join(parent, name), directory) not in ("mathematics", "libraries")]
        for name in files:
            if name.endswith((".ml", ".mli")):
                found.add("src/" + os.path.relpath(os.path.join(parent, name), directory).replace(os.sep, "/"))
    return found


def changed_between(before, after, checkout):
    """The OCaml sources that differ between the copies of src/ [before] and
    [after] two builds were built from, among those [checkout] holds and
    those only [before] has, which the change deleted: files a build
    generated are in neither."""
    old, new = ocaml_sources(before), ocaml_sources(after)

    def contents(directory, path):
        try:
            with open(os.path.join(directory, path[len("src/"):]), "rb") as source:
                return source.read()
        except OSError:
            return None

    considered = {path for path in old | new if os.path.isfile(os.path.join(checkout, path))} | (old - new)
    return sorted(path for path in considered if contents(before, path) != contents(after, path))


def store_records(program, store):
    """What graded_cli users, the [program], reads in the artefact store
    [store]: the number of theory images it reads, and a record of each
    theory whose proofs used a method or an engine: its theory, the
    seconds its proofs took, its latest check's seconds where the store
    records them, and the names it used."""
    listing = store_users(program, store, [])
    names = [entry["method"] for entry in listing.get("methods", [])]
    return int(listing["theories"]), (store_users(program, store, names)["theories"] if names else [])


def store_users(program, store, names):
    """What graded_cli users, the [program], prints as JSON for [names] in
    the artefact store [store]: without a name, how many theory images it
    reads and the names they record."""
    run = subprocess.run([program, "users", "--artefact-cache", store, "--format", "json", *names],
                         capture_output=True, text=True)
    if run.returncode != 0:
        raise Unavailable(f"graded_cli users failed: {run.stderr.strip()[:2000]}")
    return json.loads(run.stdout)


def selection_records(baseline, candidate, store, libraries):
    """[store_records] as the [baseline] graded_cli reads [store], of the
    theories whose source the [libraries] hold: the unchanged build reads
    the images of the format it writes, which a store written before the
    change holds, and a candidate that changes the format reads none of
    them. A store yielding none is refused, naming why; the [candidate]
    graded_cli, if any, tells whether the store is of its format."""
    if not os.path.isdir(os.path.join(store, "images")):
        raise Unavailable(f"the store {store} holds no theory images; "
                          "pass --users-store a store that an engine of the baseline build wrote")
    read, records = store_records(baseline, store)
    if read == 0:
        by_candidate = int(store_users(candidate, store, [])["theories"]) if candidate else 0
        cause = (f"the candidate build reads {by_candidate} of them, so they are of the candidate's image format: "
                 "pass --users-store a store that an engine of the baseline build wrote") if by_candidate else \
            "it is empty, or its images are of another image format or were written by a build that records no methods"
        raise Unavailable(f"the baseline build reads no theory image in {store}: {cause}")
    held = [record for record in records if libraries.holds(record["theory"])]
    if records and not held:
        raise Unavailable(f"{len(records)} theories of {store} record what their proofs used, but no library checked "
                          f"holds the source of any of them, such as {records[0]['theory']}")
    return read, held


class Imports:
    """The import closures of the theories of [libraries], read from the
    import lines that follow each theory's header."""

    LINE = re.compile(r"\s*(?:open\s+)?import\s+([A-Z][\w.']*)")

    def __init__(self, libraries):
        self.libraries, self.direct, self.closures = libraries, {}, {}

    def imports(self, theory):
        if theory not in self.direct:
            found, header = [], False
            source = self.libraries.source(theory)
            if source is not None and os.path.isfile(source):
                with open(source, encoding="utf-8", errors="replace") as text:
                    for line in text:
                        stripped = line.strip()
                        if not header:
                            header = stripped.startswith("theory ")
                        elif stripped and not stripped.startswith("//"):
                            match = self.LINE.match(line)
                            if match is None:
                                break
                            found.append(match.group(1))
            self.direct[theory] = found
        return self.direct[theory]

    def closure(self, theory):
        """[theory] and every theory it imports, directly or not."""
        if theory not in self.closures:
            seen, pending = {theory}, [theory]
            while pending:
                for imported in self.imports(pending.pop()):
                    if imported not in seen:
                        seen.add(imported)
                        pending.append(imported)
            self.closures[theory] = frozenset(seen)
        return self.closures[theory]


def choose(records, floor, wanted, every, closure, limit, sample, budget, seed):
    """The theories to check besides [floor], from the [records] of a store:
    the users, theories whose proofs used a name of [wanted], or every
    theory recorded when [every], and [sample] more drawn from all the
    others by a generator seeded with [seed], so that the same store and
    options select the same theories.

    A theory costs the seconds of its latest recorded check, and adding one
    costs its closure ([closure] of a theory) less the closures of [floor]
    and of the theories already chosen. The users are taken whole when
    there are at most [limit] of them and they cost at most their share of
    [budget], the share of the sample being sample / (limit + sample).
    Otherwise they are chosen in turn for each name, and for every theory
    when [every], among its users whose proofs took longest, by the seconds
    their proofs took for what they cost, while they fit; the sample takes theories in its drawn order
    while they fit what remains. Returns the theories chosen, each a dict
    of its theory, the names of [wanted] it used, whether it was sampled,
    its proofs' seconds and the seconds it adds, and a summary."""
    recorded = {record["theory"]: record for record in records}
    cost = {theory: float(record.get("checkSeconds", record.get("proofSeconds", 0.0)))
            for theory, record in recorded.items()}
    covered = set().union(*(closure(theory) for theory in floor)) if floor else set()
    floor_seconds = sum(cost.get(theory, 0.0) for theory in covered)

    def proofs(theory):
        return float(recorded[theory].get("proofSeconds", 0.0))

    def adds(theory):
        return sum(cost.get(member, 0.0) for member in closure(theory) - covered)

    users = {theory: sorted(set(record["methods"]) & wanted) for theory, record in recorded.items()
             if theory not in floor and (every or set(record["methods"]) & wanted)}
    share = budget * limit / (limit + sample) if limit + sample else 0.0
    chosen, spent = [], 0.0

    def take(theory, sampled):
        nonlocal spent
        added = adds(theory)
        chosen.append({"theory": theory, "names": users.get(theory, []) if not sampled else [],
                       "sampled": sampled, "proofSeconds": round(proofs(theory), 3), "addedSeconds": round(added, 3)})
        covered.update(closure(theory))
        spent += added

    whole = set().union(*(closure(theory) for theory in users)) if users else set()
    if len(users) <= limit and sum(cost.get(member, 0.0) for member in whole - covered) <= share:
        for theory in sorted(users, key=lambda theory: (-proofs(theory), theory)):
            take(theory, False)
    else:
        queues = {}
        for theory in users:
            for name in users[theory] + ([Mechanisms.EVERY] if every else []):
                queues.setdefault(name, []).append(theory)
        for name, queue in queues.items():
            queues[name] = sorted(queue, key=lambda theory: (-proofs(theory), theory))[:max(SELECTION_POOL, limit)]
        taken = set()
        while len(chosen) < limit:
            progressed = False
            for name in sorted(queues):
                if len(chosen) >= limit:
                    break
                best = None
                for theory in queues[name]:
                    if theory in taken:
                        continue
                    added = adds(theory)
                    if spent + added > share:
                        continue
                    value = ((proofs(theory) + 0.1) / (added + 0.1), theory)
                    best = value if best is None or value > best else best
                if best is not None:
                    take(best[1], False)
                    taken.add(best[1])
                    progressed = True
            if not progressed:
                break
    picked = {entry["theory"] for entry in chosen}
    rest = sorted(theory for theory in recorded if theory not in floor and theory not in picked)
    random.Random(seed).shuffle(rest)
    drawn = 0
    for theory in rest[:max(20 * sample, sample)]:
        if drawn == sample:
            break
        if spent + adds(theory) <= budget:
            take(theory, True)
            drawn += 1
    summary = {"users": len(users), "usersChosen": len(chosen) - drawn, "sampled": drawn,
               "addedSeconds": round(spent, 1), "budgetSeconds": budget, "listSeconds": round(floor_seconds, 1)}
    return chosen, summary


def selection_lines(selection):
    """What a selection saved as selection.json says, for the table."""
    lines = [f"selection: {selection['changes']}"]
    for module, names in selection.get("modules", []):
        lines.append(f"  {module}: {names}")
    summary = selection["summary"]
    lines.append(f"selection: {summary['users']} theories used them; checking {summary['usersChosen']} of them "
                 f"and {summary['sampled']} sampled, adding {summary['addedSeconds']} s of recorded checking "
                 f"(at most {summary['budgetSeconds']} s) to the list's {summary['listSeconds']} s")
    lines += [f"  {entry['theory']}: {entry['reason']}" for entry in selection["selected"]]
    return lines


def build_identity(program):
    output = subprocess.run([program, "--version"], capture_output=True, text=True, check=True).stdout
    return output.strip().rsplit(" ", 1)[-1]


def read_theories(path):
    with open(path, encoding="utf-8") as listing:
        return [line.strip() for line in listing if line.strip() and not line.lstrip().startswith("#")]


def resident_kib(pid):
    try:
        return int(subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True).stdout.strip() or 0)
    except (OSError, ValueError):
        return 0


class Slot:
    """A machine-wide mutual exclusion directory naming its holder's process."""

    def __init__(self, path, wait):
        self.path, self.wait, self.held = path, wait, False

    def holder(self):
        try:
            with open(os.path.join(self.path, "pid"), encoding="utf-8") as owner:
                pid = int(owner.read().strip())
            os.kill(pid, 0)
            return pid
        except (OSError, ValueError):
            return None

    def __enter__(self):
        while True:
            try:
                os.mkdir(self.path)
                break
            except FileExistsError:
                pid = self.holder()
                if pid is None and os.path.exists(self.path):
                    # The holder has ended without releasing the slot, or is
                    # still writing its name: give it a moment, then take over.
                    time.sleep(2)
                    if self.holder() is None:
                        shutil.rmtree(self.path, ignore_errors=True)
                        continue
                if not self.wait:
                    raise Unavailable(f"the canary slot {self.path} is held by process {pid}; "
                                      "wait for it, or pass --wait")
                time.sleep(30)
        self.held = True
        with open(os.path.join(self.path, "pid"), "w", encoding="utf-8") as owner:
            owner.write(f"{os.getpid()}\n")
        return self

    def __exit__(self, *_):
        if self.held:
            shutil.rmtree(self.path, ignore_errors=True)


class Server:
    """A standalone graded_mcp over JSON-RPC on its standard streams."""

    def __init__(self, program, library, search, store, runtime, jobs, memory_limit, log):
        env = dict(os.environ, XDG_RUNTIME_DIR=runtime)
        command = [program, "--standalone", "--root", library, *search, "--jobs", str(jobs),
                   "--artefact-cache", store, "--memory-limit", str(memory_limit)]
        self.log = log
        self.process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.PIPE, env=env, cwd=library)
        self.replies = queue.Queue()
        self.serial = 0
        self.peak_kib = 0
        self.running = True
        threading.Thread(target=self.read_replies, daemon=True).start()
        threading.Thread(target=self.read_errors, daemon=True).start()
        threading.Thread(target=self.sample_memory, daemon=True).start()

    def read_replies(self):
        for line in self.process.stdout:
            try:
                self.replies.put(json.loads(line))
            except ValueError:
                self.log.write("unparsed: " + line.decode(errors="replace"))
        self.replies.put(None)

    def read_errors(self):
        for line in self.process.stderr:
            self.log.write(line.decode(errors="replace"))
            self.log.flush()

    def sample_memory(self):
        while self.running and self.process.poll() is None:
            self.peak_kib = max(self.peak_kib, resident_kib(self.process.pid))
            time.sleep(2)

    def send(self, method, params=None, request=True):
        message = {"jsonrpc": "2.0", "method": method, "params": params or {}}
        if request:
            self.serial += 1
            message["id"] = self.serial
        try:
            self.process.stdin.write(json.dumps(message).encode() + b"\n")
            self.process.stdin.flush()
        except OSError as error:
            raise Unavailable(f"graded_mcp stopped: {error}") from error
        return self.serial

    def await_reply(self, serial, timeout):
        deadline = time.monotonic() + timeout
        while True:
            try:
                reply = self.replies.get(timeout=max(0.01, deadline - time.monotonic()))
            except queue.Empty as error:
                raise Unavailable(f"graded_mcp gave no reply within {timeout} s") from error
            if reply is None:
                raise Unavailable(f"graded_mcp exited with status {self.process.wait()}")
            if reply.get("id") == serial:
                return reply

    def call(self, name, timeout=POLL_SECONDS + 120, **arguments):
        reply = self.await_reply(self.send("tools/call", {"name": name, "arguments": arguments}), timeout)
        if "error" in reply:
            raise Unavailable(f"{name} refused: {reply['error']}")
        result = reply["result"]
        return result.get("structuredContent", result)

    def start(self):
        serial = self.send("initialize", {"protocolVersion": "2025-11-25", "capabilities": {},
                                          "clientInfo": {"name": "canary", "version": "1"}})
        self.await_reply(serial, 120)
        self.send("notifications/initialized", request=False)

    def stop(self):
        self.running = False
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def profile_rows(server, job):
    rows, offset = [], 0
    while offset is not None:
        page = server.call("graded_manage", action="profile", handle=job, offset=offset, limit=200)["theoryProfile"]
        rows.extend(page.get("rows", []))
        offset = page.get("nextOffset")
    return rows


def failure_text(failure):
    """A job failure's error and diagnostic, briefly."""
    text = failure.get("error") or ""
    if failure.get("diagnostic") is not None:
        text += " " + json.dumps(failure["diagnostic"], ensure_ascii=False)
    return text[:2000]


def check_one(server, theory, seconds, theories):
    """Check [theory] and its closure; merge every row into [theories]."""
    started = time.monotonic()
    job = server.call("graded_manage", action="submit", tool="graded_context", theoryProfile=True,
                      arguments={"theory": theory, "seconds": seconds})["job"]
    status = {"status": "running"}
    while status.get("status") == "running":
        status = server.call("graded_manage", action="poll", handle=job, waitSeconds=POLL_SECONDS)
    elapsed = time.monotonic() - started
    rows = profile_rows(server, job)
    for row in rows:
        timing = row.get("timing") or {}
        name = row["theory"]
        entry = theories.setdefault(name, {"status": None, "steps": None, "uncharged": None, "seconds": None})
        verdict = row.get("status")
        # A theory that failed in any closure stays failed, and one that
        # checked in an earlier closure is not blocked or interrupted later.
        if verdict == "failed" or (verdict == "checked" and entry["status"] != "failed") \
                or (verdict in ("blocked", "interrupted") and entry["status"] is None):
            entry["status"] = verdict
        # A theory's first check of the run is from its source, the store
        # being fresh; a later closure may check it again with the proofs
        # recorded in the images the run has written since, which a theory
        # not recorded whole, such as one declaring a reflection, takes
        # through the document route too, charging the elaboration alone.
        # Only the first check measures its proofs, and does so whatever
        # canaries came before it.
        if timing.get("route") == "document" and entry["steps"] is None:
            entry["steps"] = timing.get("documentSteps")
            entry["uncharged"] = timing.get("documentUnchargedSteps")
            entry["seconds"] = float(timing.get("documentSeconds", 0.0))
    failure = status.get("failure") or {}
    handles = [job] + [handle for handle in [(status.get("result") or {}).get("context")] if handle]
    server.call("graded_manage", action="release", handles=handles)
    server.call("graded_manage", action="collect")
    own = theories.get(theory, {})
    return {"status": status.get("status"), "failure": failure.get("code"),
            "message": failure_text(failure), "elapsedSeconds": round(elapsed, 1),
            "closure": len(rows), "steps": own.get("steps"), "uncharged": own.get("uncharged"),
            "documentSeconds": own.get("seconds"),
            "failed": [row["theory"] for row in rows if row.get("status") == "failed"]}


def by_library(libraries, names):
    """[names] grouped by the root of the library owning each, the libraries
    in the order of their first canary and each group in the list's order."""
    groups = {}
    for theory in names:
        root = libraries.root(theory)
        if root is None:
            raise Unavailable(f"no library owns the canary theory {theory}")
        groups.setdefault(root, []).append(theory)
    return list(groups.items())


def run_build(label, build, libraries, sources, names, options, output):
    program = executable(build)
    identity = build_identity(program)
    groups = by_library(libraries, names)
    # One store for the build's servers, so that a library's server finds
    # the images of the libraries it requires that an earlier one recorded.
    store = tempfile.mkdtemp(prefix=f"graded-canary-{label}-")
    runtime = tempfile.mkdtemp(prefix="gc", dir="/tmp")  # short, mode 700, for sockets
    log_path = os.path.join(output, f"{label}.log")
    canaries, theories = {}, {}
    started = time.monotonic()
    peak_kib, number = 0, 0
    with open(log_path, "w", encoding="utf-8") as log:
        try:
            for root, group in groups:
                server = Server(program, root, libraries.search(), store, runtime, options.jobs, options.memory_limit, log)
                try:
                    server.start()
                    for theory in group:
                        number += 1
                        print(f"[{label} {number}/{len(names)}] {theory}", file=sys.stderr, flush=True)
                        canaries[theory] = dict(check_one(server, theory, options.seconds, theories), root=root)
                        result = canaries[theory]
                        print(f"    {result['status']} in {result['elapsedSeconds']} s, {result['steps']} steps, "
                              f"{result['uncharged']} uncharged, closure {result['closure']}", file=sys.stderr, flush=True)
                        if result["failure"]:
                            print(f"    {result['failure']}: {result['message'].splitlines()[0] if result['message'] else ''}; "
                                  f"failed: {', '.join(result['failed']) or 'none'}", file=sys.stderr, flush=True)
                finally:
                    server.stop()
                    peak_kib = max(peak_kib, server.peak_kib)
        finally:
            shutil.rmtree(store, ignore_errors=True)
            shutil.rmtree(runtime, ignore_errors=True)
    results = {"label": label, "build": identity, "program": program, "library": sources[0]["directory"],
               "sources": sources, "elapsedSeconds": round(time.monotonic() - started, 1),
               "peakResidentMiB": peak_kib // 1024, "canaries": canaries, "theories": theories}
    with open(os.path.join(output, f"{label}.json"), "w", encoding="utf-8") as saved:
        json.dump(results, saved, indent=1, sort_keys=True)
    return results


def passes(entry):
    return entry is not None and entry.get("status") in ("completed", "checked")


def merge_results(earlier, rerun):
    """[earlier]'s results with the canaries [rerun] checked again in place
    of their rows. A theory of their closures keeps its earlier row when that
    row checked it and counted its steps, which a first check from source
    does whatever came before it; otherwise it takes the rerun's. A count of
    nothing is taken again: the closure of a canary that ran out of time
    has been seen to report theories it checked as costing no steps."""
    merged = dict(earlier)
    merged["canaries"] = {**earlier["canaries"], **rerun["canaries"]}
    theories = dict(earlier["theories"])
    for theory, entry in rerun["theories"].items():
        old = theories.get(theory)
        if not (old is not None and old.get("status") == "checked"
                and isinstance(old.get("steps"), int) and old["steps"] > 0):
            theories[theory] = entry
    merged["theories"] = theories
    merged["elapsedSeconds"] = round(earlier["elapsedSeconds"] + rerun["elapsedSeconds"], 1)
    merged["peakResidentMiB"] = max(earlier["peakResidentMiB"], rerun["peakResidentMiB"])
    merged["rerun"] = sorted(set(earlier.get("rerun", [])) | set(rerun["canaries"]))
    return merged


def load_baseline(path, program, sources, names):
    """The baseline results saved at [path], refused unless they are of
    [program]'s build, on the snapshot of the libraries [sources] identify,
    and name every canary of [names]."""
    with open(path, encoding="utf-8") as saved:
        baseline = json.load(saved)
    if baseline["build"] != build_identity(program):
        raise Unavailable(f"{path} records build {baseline['build'][:12]}, not that of {program}")
    if snapshot_identity(baseline.get("sources") or []) != snapshot_identity(sources) or any(name not in baseline["canaries"] for name in names):
        raise Unavailable(f"{path} checked another library, another commit of it, or other theories")
    return baseline


def dearer(before, after, slack, floor):
    """Whether [after] exceeds [slack] times [before], measured from at
    least [floor]; a count missing on either side is not compared."""
    return (isinstance(before, int) and isinstance(after, int)
            and after > slack * max(before, floor))


def counted(entry, key):
    """[entry]'s count [key], or "-" where it was not counted."""
    value = (entry or {}).get(key)
    return str(value) if isinstance(value, int) else "-"


def totals(baseline, candidate, key):
    """The theories both builds counted [key] for, and the sums before and after."""
    common = [theory for theory, old in baseline["theories"].items()
              if isinstance(old.get(key), int) and isinstance(candidate["theories"].get(theory, {}).get(key), int)]
    return (common, sum(baseline["theories"][theory][key] for theory in common),
            sum(candidate["theories"][theory][key] for theory in common))


def by_owner(baseline, candidate, regressed, owner):
    """Each library's verdict: of the theories it owns that the baseline
    checked, how many the candidate checked too, which of them regressed
    ([regressed], theories by name), and their counted work before and
    after, as [totals] counts it. Libraries in the order of their names,
    as [owner] names the library of a theory, None last."""
    libraries = {}
    for theory, old in baseline["theories"].items():
        libraries.setdefault(owner(theory), []).append(theory)
    verdicts = []
    for library in sorted(libraries, key=lambda name: (name is None, name or "")):
        theories = set(libraries[library])
        own = {key: {theory: results["theories"][theory] for theory in theories if theory in results["theories"]}
               for key, results in [("baseline", baseline), ("candidate", candidate)]}
        verdict = {"library": library, "theories": len(theories),
                   "checkedAfter": sum(1 for entry in own["candidate"].values() if entry.get("status") == "checked"),
                   "regressions": sorted(theories & regressed)}
        for key in ("steps", "uncharged"):
            common, before, after = totals({"theories": own["baseline"]}, {"theories": own["candidate"]}, key)
            verdict[key] = {"theories": len(common), "before": before, "after": after,
                            "ratio": round(after / before, 3) if before else None}
        verdicts.append(verdict)
    return verdicts


def owner_lines(verdicts):
    """The table's lines for each library's verdict."""
    header = (f"{'library':<28} {'verdict':>8} {'theories':>9} {'regressed':>10} {'steps before':>14} "
              f"{'steps after':>14} {'ratio':>6} {'uncharged before':>16} {'uncharged after':>16} {'ratio':>6}")
    lines = ["", header, "-" * len(header)]
    for verdict in verdicts:
        steps, uncharged = verdict["steps"], verdict["uncharged"]
        lines.append(f"{str(verdict['library']):<28} {'FAILED' if verdict['regressions'] else 'passed':>8} "
                     f"{verdict['theories']:>9} {len(verdict['regressions']):>10} {steps['before']:>14} {steps['after']:>14} "
                     f"{steps['ratio'] if steps['ratio'] is not None else '-':>6} {uncharged['before']:>16} "
                     f"{uncharged['after']:>16} {uncharged['ratio'] if uncharged['ratio'] is not None else '-':>6}")
    return lines


def compare(baseline, candidate, names, options, owner=None):
    """The table lines, the regressions found, notes, the canaries the
    baseline fails, and, given [owner], which names the library owning a
    theory, each library's verdict ([by_owner]), whose lines end the table."""
    lines, found, notes, broken = [], [], [], []
    header = (f"{'theory':<60} {'before':>10} {'after':>10} {'steps before':>14} {'steps after':>14} {'ratio':>6} "
              f"{'uncharged before':>16} {'uncharged after':>16} {'s before':>9} {'s after':>9}")
    lines.append(header)
    lines.append("-" * len(header))
    for theory in names:
        old, new = baseline["canaries"].get(theory), candidate["canaries"].get(theory)
        old_steps, new_steps = (old or {}).get("steps"), (new or {}).get("steps")
        ratio = f"{new_steps / old_steps:.2f}" if old_steps and new_steps is not None else "-"
        lines.append(f"{theory:<60} {str((old or {}).get('status')):>10} {str((new or {}).get('status')):>10} "
                     f"{str(old_steps):>14} {str(new_steps):>14} {ratio:>6} "
                     f"{counted(old, 'uncharged'):>16} {counted(new, 'uncharged'):>16} "
                     f"{str((old or {}).get('elapsedSeconds')):>9} {str((new or {}).get('elapsedSeconds')):>9}")
        if passes(old) and not passes(new):
            found.append((theory, f"{theory} checks before the change and not after: "
                                  f"{(new or {}).get('failure')} {(new or {}).get('message', '')[:300]}"))
        if not passes(old):
            broken.append(f"{theory} fails before the change ({(old or {}).get('failure')}"
                          + (", and checks after" if passes(new) else "")
                          + f"): {(old or {}).get('message', '')[:300]}")
    for theory, old in sorted(baseline["theories"].items()):
        new = candidate["theories"].get(theory)
        if old.get("status") == "checked" and new is not None and new.get("status") in ("failed", "blocked", "interrupted"):
            found.append((theory, f"{theory} (imported by a canary) checks before the change and is {new['status']} after"))
        if new is not None and dearer(old.get("steps"), new.get("steps"), options.slack, options.floor):
            found.append((theory, f"{theory} charges {new['steps']} steps after the change, {old['steps']} before, "
                                  f"more than {options.slack} times max(before, {options.floor})"))
        if new is not None and dearer(old.get("uncharged"), new.get("uncharged"), options.slack, options.uncharged_floor):
            found.append((theory, f"{theory} does {new['uncharged']} uncharged work units after the change, "
                                  f"{old['uncharged']} before, more than {options.slack} times "
                                  f"max(before, {options.uncharged_floor})"))
    for key, field, what in [("steps", "documentSteps", "work counts"),
                             ("uncharged", "documentUnchargedSteps", "uncharged work counts")]:
        for label, results in [("baseline", baseline), ("candidate", candidate)]:
            if not any(isinstance(entry.get(key), int) for entry in results["theories"].values()):
                notes.append(f"the {label} build reports no {what} ({field}), so they were not compared"
                             + (" (- in the table)" if key == "uncharged" else ""))
    common, total_old, total_new = totals(baseline, candidate, "steps")
    lines.append("")
    lines.append(f"{len(common)} theories checked from source by both builds: {total_old} steps before, {total_new} after"
                 + (f" (ratio {total_new / total_old:.3f})" if total_old else ""))
    common, total_old, total_new = totals(baseline, candidate, "uncharged")
    lines.append(f"{len(common)} theories counted uncharged work in both builds: {total_old} units before, {total_new} after"
                 + (f" (ratio {total_new / total_old:.3f})" if total_old else ""))
    lines.append(f"elapsed {baseline['elapsedSeconds']} s before, {candidate['elapsedSeconds']} s after; "
                 f"peak resident {baseline['peakResidentMiB']} MiB before, {candidate['peakResidentMiB']} MiB after")
    lines.append(f"baseline build {baseline['build'][:12]}, candidate build {candidate['build'][:12]}")
    verdicts = by_owner(baseline, candidate, {theory for theory, _ in found}, owner) if owner else []
    if verdicts:
        lines += owner_lines(verdicts)
    return lines, [message for _, message in found], notes, broken, verdicts


def report_merge(merged, rerun, output):
    """Save the merged baseline in [output] and print the canaries checked
    again: status 3 while any canary of it fails with the baseline build."""
    with open(os.path.join(output, "baseline.json"), "w", encoding="utf-8") as saved:
        json.dump(merged, saved, indent=1, sort_keys=True)
    failing = sorted(theory for theory, entry in merged["canaries"].items() if not passes(entry))
    print("\n".join([f"{theory}: {entry['status']} in {entry['elapsedSeconds']} s, {entry['steps']} steps, "
                     f"{entry.get('uncharged')} uncharged"
                     for theory, entry in sorted(rerun["canaries"].items())]
                    + [f"BASELINE: {theory} fails with the unchanged build" for theory in failing]
                    + [f"canary: merged baseline {'BROKEN' if failing else 'passes every canary'}; "
                       f"{os.path.join(output, 'baseline.json')}"]))
    return 3 if failing else 0


def free_memory_percent():
    if not shutil.which("memory_pressure"):
        return None
    output = subprocess.run(["memory_pressure"], capture_output=True, text=True).stdout
    for line in output.splitlines():
        if "free percentage" in line:
            return int(line.rsplit(":", 1)[1].strip().rstrip("%"))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--baseline", required=True,
                        help="_build directory, or checkout containing one, of the unchanged prover")
    parser.add_argument("--candidate", default=os.path.join(CHECKOUT, "_build"),
                        help="_build directory, or checkout containing one, of the changed prover (default: this checkout's)")
    parser.add_argument("--baseline-results", metavar="JSON",
                        help="reuse the baseline.json of an earlier run of the same baseline build instead of checking again")
    parser.add_argument("--merge-baseline", metavar="JSON",
                        help="check the canaries named by --only, which JSON may lack, with the baseline build alone, "
                             "and write to --output a baseline.json that is JSON's with their rows replaced or added")
    parser.add_argument("--library", default=os.path.join(CHECKOUT, "src", "mathematics"),
                        help="root of the mathematics library both builds check (default: this checkout's)")
    parser.add_argument("--library-path", action="append", metavar="DIRECTORY",
                        help="a library's root, or a directory of library roots, holding the libraries built on it "
                             "that own canaries (repeatable; default: this checkout's src/libraries, and then "
                             "GRADED_LIBRARY_PATH)")
    parser.add_argument("--theories", default=os.path.join(HERE, "theories.txt"))
    parser.add_argument("--select", choices=["auto", "on", "off"], default="auto",
                        help="select the theories the change may affect besides the list: auto (the default) selects "
                             "when the changes can be found, from the sources both builds were built from or "
                             "--changed-since, and the store holds images; on refuses to run otherwise; off checks the "
                             "list and --users-of alone")
    parser.add_argument("--changed-since", metavar="REVISION",
                        help="find the changes as what this checkout changes beneath src/ since REVISION, uncommitted "
                             "and untracked changes included, rather than from the builds' sources (implies --select on)")
    parser.add_argument("--mechanisms", default=os.path.join(HERE, "mechanisms.txt"),
                        help="table of the engines and methods each prover module implements (default: mechanisms.txt)")
    parser.add_argument("--selected-only", action="store_true",
                        help="check the theories selected alone, leaving out the list")
    parser.add_argument("--plan", action="store_true",
                        help="print what the run would check, with the selection's reasons, and stop")
    parser.add_argument("--users-of", action="append", default=[], metavar="NAME",
                        help="also check the theories whose proofs called this method, a built-in by its name or a macro "
                             "or extension by its qualified name, or entered this engine, such as simplifier, "
                             "as --users-store records it (repeatable)")
    parser.add_argument("--users-store", metavar="DIRECTORY",
                        default=os.path.join(CHECKOUT, "_build", "cache", "graded", "proofs"),
                        help="artefact store whose theory images record the methods proofs called and engines they entered "
                             "(default: this checkout's, which the editor and MCP engines write)")
    parser.add_argument("--users-limit", type=int, default=20, metavar="N",
                        help="check at most this many of the users selected (default 20)")
    parser.add_argument("--users-sample", type=int, default=5, metavar="N",
                        help="and this many more of the other theories, drawn deterministically (default 5)")
    parser.add_argument("--users-seconds", type=float, default=SELECTION_SECONDS, metavar="SECONDS",
                        help="recorded seconds of checking that the theories selected may add to the list's "
                             f"(default {SELECTION_SECONDS})")
    parser.add_argument("--users-seed", metavar="TEXT",
                        help="seed of the draw (default: the names selected, so that a run is repeatable)")
    parser.add_argument("--only", action="append", metavar="THEORY", help="check only this canary (repeatable)")
    parser.add_argument("--output", help="directory for the results, the table and the servers' logs (default: a new temporary one)")
    parser.add_argument("--jobs", type=int, default=2, help="theories each server checks at once (default 2)")
    parser.add_argument("--memory-limit", type=int, default=6000, metavar="MIB",
                        help="major heap at which a server stops a check (default 6000)")
    parser.add_argument("--seconds", type=int, default=MAX_JOB_SECONDS,
                        help=f"time limit for each canary with its closure (default and most {MAX_JOB_SECONDS})")
    parser.add_argument("--slack", type=float, default=1.5, help="allowed growth of a theory's steps (default 1.5)")
    parser.add_argument("--floor", type=int, default=200_000,
                        help="steps below which growth is measured from this floor (default 200000)")
    parser.add_argument("--uncharged-floor", type=int, default=UNCHARGED_FLOOR,
                        help="uncharged work units below which growth is measured from this floor "
                             f"(default {UNCHARGED_FLOOR})")
    parser.add_argument("--slot", default=os.environ.get("GRADED_CANARY_SLOT", "/tmp/graded-canary.slot"),
                        help="machine-wide lock directory (default GRADED_CANARY_SLOT, else /tmp/graded-canary.slot)")
    parser.add_argument("--wait", action="store_true", help="wait for the slot instead of refusing")
    parser.add_argument("--min-free", type=int, default=35, metavar="PERCENT",
                        help="refuse to start while the system reports less free memory than this (default 35; 0 skips)")
    options = parser.parse_args()
    frozen = tempfile.mkdtemp(prefix="graded-canary-library-")
    try:
        return run(options, frozen)
    finally:
        shutil.rmtree(frozen, ignore_errors=True)


def find_changes(options):
    """What the change is, as a description and the files it changes below
    the checkout: this checkout's changes since --changed-since, or the
    difference between the sources the two builds were built from; None
    where neither can be read."""
    if options.changed_since:
        return (f"this checkout's changes since {options.changed_since}",
                changed_since(CHECKOUT, options.changed_since))
    before, after = build_sources(options.baseline), build_sources(options.candidate)
    if before is None or after is None:
        return None
    # The checkout the candidate was built in tells its own sources from
    # those its build generated.
    checkout = os.path.dirname(os.path.dirname(os.path.dirname(after)))
    return ("the sources the builds were built from", changed_between(before, after, checkout))


def select(options, libraries, floor):
    """The theories selected besides [floor], the selection as
    selection.json records it, and notes; no theory and no selection when
    the run selects nothing."""
    notes = []
    mode = "off" if options.merge_baseline else "on" if options.changed_since else options.select
    found = find_changes(options) if mode != "off" else None
    if found is None and mode == "on":
        raise Unavailable("the changes cannot be found: the baseline or the candidate build holds no copy of the "
                          "sources it was built from; pass --changed-since REVISION")
    if found is None and mode == "auto":
        notes.append("nothing selected for the change: a build holds no copy of the sources it was built from, "
                     "so the changes cannot be found; pass --changed-since REVISION to select")
    classified = Mechanisms(options.mechanisms).classify(found[1]) if found else None
    if classified is None and not options.users_of:
        return [], None, notes
    wanted = {name: list(modules) for name, modules in (classified or {"names": {}})["names"].items()}
    for name in options.users_of:
        wanted.setdefault(name, []).append("--users-of")
    every = classified["every"] if classified else []
    store = os.path.abspath(options.users_store)
    try:
        candidate_cli = cli_executable(options.candidate)
    except Unavailable:
        candidate_cli = None
    try:
        read, records = selection_records(cli_executable(options.baseline), candidate_cli, store, libraries)
    except Unavailable as error:
        if mode == "auto" and not options.users_of:
            notes.append(f"nothing selected for the change: {error}")
            return [], None, notes
        raise
    for name in options.users_of:
        if not any(name in record["methods"] for record in records):
            raise Unavailable(f"--users-of {name}: none of the {read} theories whose images the baseline build reads "
                              f"in {store} calls it; check the name with graded_cli users --artefact-cache {store}")
    seed = options.users_seed if options.users_seed is not None else " ".join(sorted(wanted) + (["*"] if every else []))
    chosen, summary = choose(records, set(floor), set(wanted), bool(every), Imports(libraries).closure,
                             options.users_limit, options.users_sample, options.users_seconds, seed)
    for entry in chosen:
        entry["reason"] = ("sampled" if entry["sampled"]
                           else "uses " + ", ".join(entry["names"]) if entry["names"]
                           else "may use the shared machinery changed")
    modules = {}
    for name, sources in sorted(wanted.items()):
        for module in sources:
            modules.setdefault(module, []).append(name)
    rows = ([[module, " ".join(names)] for module, names in sorted(modules.items())]
            + [[module, "* (every theory)"] for module in every]
            + [[module, "- (no mechanism)"] for module in classified["quiet"]] if classified else [])
    rows += [[module, "no row (no automation)"] for module in (classified or {}).get("outside", [])]
    selection = {"changes": (f"{len(found[1])} file{'' if len(found[1]) == 1 else 's'} changed, as {found[0]} say" if found
                             else "--users-of " + ", ".join(options.users_of)),
                 "files": found[1] if found else [], "modules": rows, "names": wanted, "every": every,
                 "store": store, "imagesRead": read, "seed": seed, "limit": options.users_limit,
                 "sample": options.users_sample, "summary": summary, "selected": chosen}
    return [entry["theory"] for entry in chosen], selection, notes


def run(options, frozen):
    """The run [main] parsed [options] for, on a snapshot of the libraries
    taken in the directory [frozen]."""
    try:
        names = read_theories(options.theories)
        library = os.path.abspath(options.library)
        if not os.path.isdir(library):
            raise Unavailable(f"no library source tree at {library}")
        environment = [entry for entry in os.environ.get("GRADED_LIBRARY_PATH", "").split(":") if entry]
        path = [os.path.abspath(entry) for entry in
                (options.library_path or [os.path.join(CHECKOUT, "src", "libraries")]) + environment]
        copies, sources = snapshot([library] + path, frozen)
        libraries = Libraries(copies[0], copies[1:])
        floor = [] if options.selected_only else names
        selected, selection, notes = select(options, libraries, floor)
        if options.selected_only and selection is None:
            raise Unavailable("--selected-only needs a selection: " + (notes[0] if notes else "pass --changed-since"))
        for note in notes:
            print(f"canary: note: {note}", file=sys.stderr, flush=True)
        if selection is not None:
            print("\n".join(f"canary: {line}" for line in selection_lines(selection)), file=sys.stderr, flush=True)
        names = floor + [name for name in selected if name not in floor]
        if options.only:
            unknown = [name for name in options.only if name not in names]
            if unknown:
                raise Unavailable(f"not canary theories, of the list or the users selected: {', '.join(unknown)}")
            names = [name for name in names if name in options.only]
        options.seconds = max(1, min(options.seconds, MAX_JOB_SECONDS))
        output = options.output or (None if options.plan else tempfile.mkdtemp(prefix="graded-canary-"))
        if output is not None:
            os.makedirs(output, exist_ok=True)
        if selection is not None and output is not None:
            with open(os.path.join(output, "selection.json"), "w", encoding="utf-8") as saved:
                json.dump(selection, saved, indent=1, sort_keys=True)
        if options.plan:
            print("\n".join(names))
            return 0
        baseline_program = executable(options.baseline)
        if options.merge_baseline:
            if options.baseline_results:
                raise Unavailable("--merge-baseline and --baseline-results exclude each other")
            if not options.only:
                raise Unavailable("--merge-baseline checks again only the canaries named by --only")
            # A canary named by --only may be new to the list, and so
            # absent from the earlier results; every other must be there.
            kept = [name for name in read_theories(options.theories) if name not in options.only]
            earlier = load_baseline(options.merge_baseline, baseline_program, sources, kept)
        else:
            executable(options.candidate)
        with Slot(options.slot, options.wait):
            free = free_memory_percent()
            if options.min_free and free is not None and free < options.min_free:
                raise Unavailable(f"only {free}% of memory is free, below --min-free {options.min_free}")
            if options.merge_baseline:
                rerun = run_build("rerun", options.baseline, libraries, sources, names, options, output)
            elif options.baseline_results:
                # The users selected may be new to the saved results: the
                # baseline build checks those, and they join the results.
                floor = [name for name in names if name not in selected]
                baseline = load_baseline(options.baseline_results, baseline_program, sources, floor)
                missing = [name for name in selected if name not in baseline["canaries"]]
                if missing:
                    baseline = merge_results(baseline, run_build("baseline-users", options.baseline, libraries, sources, missing,
                                                                 options, output))
            else:
                baseline = run_build("baseline", options.baseline, libraries, sources, names, options, output)
            if not options.merge_baseline:
                candidate = run_build("candidate", options.candidate, libraries, sources, names, options, output)
    except Unavailable as error:
        print(f"canary: {error}", file=sys.stderr)
        return 2
    if options.merge_baseline:
        return report_merge(merge_results(earlier, rerun), rerun, output)
    lines, regressions, comparison, broken, verdicts = compare(baseline, candidate, names, options, libraries.name)
    gated = len(names) - len(broken)
    verdict = ("FAILED" if regressions else "passed") + (f" on {gated} of {len(names)} canaries" if broken else "")
    with open(os.path.join(output, "libraries.json"), "w", encoding="utf-8") as saved:
        json.dump(verdicts, saved, indent=1, sort_keys=True)
    report = "\n".join(lines + ([""] + selection_lines(selection) if selection is not None else [])
                       + [""] + [f"note: {note}" for note in notes + comparison]
                       + [f"UNGATED: {failure}" for failure in broken]
                       + [f"REGRESSION: {regression}" for regression in regressions]
                       + (["", f"{len(broken)} canaries fail with the unchanged build, so the run cannot show whether "
                           "the change is safe for them: fix the library so that they check"] if broken else [])
                       + ["", f"canary: {verdict}; results in {output}"])
    with open(os.path.join(output, "table.txt"), "w", encoding="utf-8") as table:
        table.write(report + "\n")
    print(report)
    return 1 if regressions else 0


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(2))
    sys.exit(main())
