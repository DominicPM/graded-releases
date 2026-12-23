"""Every tests/**/test_*.ml is named by a stanza of tests/dune, and every test
that reads the library's sources depends on them.

Dune links a module that no stanza names as a test into every test of its
stanza, where it never runs; this check turns that silence into a failure.

A test reads the library when it, or a test-support module it uses, loads
library theories: a non-empty Fixture.Make, a library fixture, or a path into
src/mathematics. Its stanza must then depend on those sources, directly or
through the test_inputs alias, or an edited theory would leave the test's
cached result standing.

A test whose only use of the library is a Fixture.Make with its theories
written out reads those theories and what they import, some hundred of many
thousands. Its stanza may depend on the fixture_library alias instead, a file
that this script writes when run with --fixture-library: the digest of every
theory such tests reach. An edit to any other theory leaves the file, and so
the tests' results, as they were.
"""
import hashlib
import pathlib
import re
import sys

here = pathlib.Path(".")
dune = (here / "dune").read_text()
problems = []


def stanzas(text):
    """The top-level S-expressions of a dune file, comments removed."""
    text = re.sub(r";[^\n]*", "", text)
    depth, start = 0, None
    for index, char in enumerate(text):
        if char == "(":
            if depth == 0:
                start = index
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                yield text[start:index + 1]


named = {}
for stanza in stanzas(dune):
    names = []
    for field in re.finditer(r"\(names\s+([^()]*)\)", stanza):
        names += field.group(1).split()
    # Singular test stanzas and opt-in executables each name one test module.
    for field in re.finditer(r"^\((?:test|executable)\s+\(name\s+(test_\w+)\)", stanza):
        names.append(field.group(1))
    for name in names:
        named[name] = stanza

files = {path.stem: path for path in here.rglob("test_*.ml")}
for name in sorted(set(files) - set(named)):
    problems.append(f"tests/dune: {name}.ml is named by no stanza")
for name in sorted(set(named) - set(files)):
    problems.append(f"tests/dune: {name} is named, but there is no {name}.ml")

# A non-empty Fixture.Make, whose theories are loaded from the sources.
fixture = re.compile(r"Fixture\.Make\s*\(\s*struct\s+let\s+theories\s*=\s*(?=\S)(?!\[\s*\])")
direct = re.compile(r"\bLibrary_fixture\.|src/mathematics")


def module_name(path):
    return path.stem[0].upper() + path.stem[1:]


sources = {path: path.read_text() for path in here.rglob("*.ml") if "_build" not in path.parts}
reads = {path for path, text in sources.items() if fixture.search(text) or direct.search(text)}
# Close over the support modules (those not themselves tests) a module uses.
# The fixtures themselves read the library only when asked to, which the
# patterns above recognise in their callers.
support = {module_name(path): path for path in sources
           if not path.stem.startswith("test_") and path.stem not in ("fixture", "library_fixture")}
changed = True
while changed:
    changed = False
    for path, text in sources.items():
        if path in reads:
            continue
        if any(support[name] in reads for name in re.findall(r"\b([A-Z]\w*)\.", text) if name in support):
            reads.add(path)
            changed = True

# The theories each test names that reads the library through written-out
# fixtures alone.
literal = re.compile(r"Fixture\.Make\s*\(\s*struct\s+let\s+theories\s*=\s*\[([^\]]*)\]\s*end\s*\)")
fixture_only = {}
for name, path in files.items():
    text = sources[path]
    lists = literal.findall(text)
    if (path in reads and not direct.search(text) and len(lists) == len(re.findall(r"\bFixture\.(?:Make|Over)\b", text))
            and all(re.fullmatch(r'(?:\s*"[\w.]+"\s*;?)*\s*', names) for names in lists)
            and not any(support[used] in reads for used in re.findall(r"\b([A-Z]\w*)\.", text) if used in support)):
        fixture_only[name] = {theory for names in lists for theory in re.findall(r'"([\w.]+)"', names)}

if sys.argv[1:] == ["--fixture-library"]:
    # Every fixture loads the prelude besides. An import is any theory name
    # after the word, comments included: at worst a theory too many.
    library = here / ".." / "src" / "mathematics"
    reached, pending = {}, sorted({"Prelude.Prelude"}.union(*fixture_only.values()))
    while pending:
        theory = pending.pop()
        if theory not in reached:
            path = library.joinpath(*theory.split(".")).with_suffix(".grd")
            text = path.read_bytes() if path.exists() else b""
            reached[theory] = hashlib.sha256(text).hexdigest() if path.exists() else "missing"
            pending += re.findall(r"\bimport\s+([A-Z][\w.]*\w)", text.decode())
    for theory in sorted(reached):
        print(theory, reached[theory])
    sys.exit(0)

# The aliases of this file that bring in the library's sources, directly or
# through another such alias.
sources_tree = re.compile(r"\(source_tree\s+\.\./src(?:/mathematics)?\)")
aliases = {}
for stanza in stanzas(dune):
    alias = re.match(r"\(alias\s+\(name\s+(\w+)\)", stanza)
    if alias:
        aliases[alias.group(1)] = stanza
library_aliases = set()
changed = True
while changed:
    changed = False
    for alias, stanza in aliases.items():
        if alias not in library_aliases and (sources_tree.search(stanza) or any(
                used in library_aliases for used in re.findall(r"\(alias\s+(\w+)\)", stanza))):
            library_aliases.add(alias)
            changed = True


def depends_on_library(stanza):
    return sources_tree.search(stanza) or any(
        used in library_aliases for used in re.findall(r"\(alias\s+(\w+)\)", stanza))


for name, path in sorted(files.items()):
    stanza = named.get(name)
    # An opt-in executable is run by a rule that declares its own inputs.
    if (path in reads and stanza is not None and not stanza.startswith("(executable") and not depends_on_library(stanza)
            and not (name in fixture_only and "(alias fixture_library)" in stanza)):
        problems.append(f"tests/dune: {name} reads the library's sources, but its stanza does not depend on them")

# make test-seeds repeats the randomised tests through one alias.
swept = set(re.findall(r"\(alias\s+runtest-(\w+)\)", aliases["randomised"]))
drawing = {path.stem for path, text in sources.items() if path.stem.startswith("test_") and "random_state" in text}
for name in sorted(drawing - swept):
    problems.append(f"tests/dune: {name} draws random cases, but the randomised alias does not run it")
for name in sorted(swept - drawing):
    problems.append(f"tests/dune: the randomised alias runs {name}, which draws no random cases")

for problem in problems:
    print(problem)
sys.exit(1 if problems else 0)
