"""Every tests/**/test_*.ml is named by a stanza of tests/dune, and every test
that reads the library's sources depends on them.

Dune links a module that no stanza names as a test into every test of its
stanza, where it never runs; this check turns that silence into a failure.
Test modules that share one executable are the modules of a library linked
whole (with -linkall), which exactly one test stanza links and names nothing
else: each runs as the executable starts, under the test stanza's inputs.

A test reads the library when it, or a test-support module it uses, loads
library theories: a non-empty Fixture.Make, a library fixture, the
repository's libraries, or a path into src/mathematics or src/libraries. Its
stanza must then depend on those sources, directly or through the
test_inputs alias, or an edited theory would leave the test's cached result
standing. A test that loads theories by name reads them from whichever of
the repository's libraries owns each (tests/repository_libraries.ml), so it
depends on src/libraries as well as src/mathematics.

An opt-in executable, which is no test of dune's, runs only through the rules
of tests/dune that name it: one that no rule runs is reported, and each rule
that runs one reading the library must depend on those sources, or on every
directory of them that the test names when it loads no theory.

A test whose only use of the library is a Fixture.Make with its theories
written out reads those theories and what they import, some hundred of many
thousands. Its stanza may depend on the fixture_library alias instead, a file
that this script writes when run with --fixture-library: the digest of every
theory such tests reach. An edit to any other theory leaves the file, and so
the tests' results, as they were.
"""
import hashlib
import json
import pathlib
import re
import sys

# The tests directory, wherever the check is started from.
here = pathlib.Path(__file__).parent
dune = (here / "dune").read_text()
problems = []


def test_sources(pattern):
    """The OCaml sources beneath the tests directory matching the pattern,
    without the copies in a build directory inside it. Only the path below
    the tests directory is examined: when dune runs the check, the tests
    directory is itself inside _build."""
    return (path for path in here.rglob(pattern) if "_build" not in path.relative_to(here).parts)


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
# The executable, and so the runtest alias, that runs each test module.
runner = {}
for stanza in stanzas(dune):
    names = []
    for field in re.finditer(r"\(names\s+([^()]*)\)", stanza):
        names += field.group(1).split()
    # Singular test stanzas and opt-in executables each name one test module.
    for field in re.finditer(r"^\((?:test|executable)\s+\(name\s+(test_\w+)\)", stanza):
        names.append(field.group(1))
    for name in names:
        named[name] = stanza
        runner[name] = name

for stanza in stanzas(dune):
    library = re.match(r"\(library\s+\(name\s+(\w+)\)", stanza)
    if not library or "-linkall" not in stanza:
        continue
    name = library.group(1)
    modules = re.search(r"\(modules\s+([^()]*)\)", stanza).group(1).split()
    linking = [other for other in stanzas(dune) if re.match(r"\(tests?\b", other)
               and re.search(r"\(libraries\s+[^()]*(?<![\w-])" + name + r"(?![\w-])", other)]
    if len(linking) != 1 or not re.search(r"\(name\s+" + name + r"\)", linking[0]):
        problems.append(f"tests/dune: the test library {name} is linked by {len(linking)} test stanzas, "
                        f"not by one test of its name")
        if not linking:
            continue
    for module in modules:
        if module.startswith("test_"):
            named[module] = linking[0]
            runner[module] = name
            # Each module's verdict is closed by its own Check.finish: one
            # that omits it lends its assertions to the module after it.
            source = next(test_sources(module + ".ml"), None)
            if source and not re.search(r"(?<![\w.])(?:Check\.)?finish \(\)", source.read_text()):
                problems.append(f"tests/dune: {module} shares the executable {name} but never calls Check.finish")

files = {path.stem: path for path in test_sources("test_*.ml")}
for name in sorted(set(files) - set(named)):
    problems.append(f"tests/dune: {name}.ml is named by no stanza")
for name in sorted(set(named) - set(files)):
    problems.append(f"tests/dune: {name} is named, but there is no {name}.ml")

# A non-empty Fixture.Make, whose theories are loaded from the sources.
fixture = re.compile(r"Fixture\.Make\s*\(\s*struct\s+let\s+theories\s*=\s*(?=\S)(?!\[\s*\])")
direct = re.compile(r"\bLibrary_fixture\.|\bRepository_libraries\.|src/(?:mathematics|libraries)")
# Loading theories by name, from whichever repository library owns each.
by_name = re.compile(r"\bLibrary_fixture\.|\bRepository_libraries\.|src/libraries")


def module_name(path):
    return path.stem[0].upper() + path.stem[1:]


sources = {path: path.read_text() for path in test_sources("*.ml")}
reads = {path for path, text in sources.items() if fixture.search(text) or direct.search(text)}
# Close over the support modules (those not themselves tests) a module uses.
# The fixtures themselves read the library only when asked to, which the
# patterns above recognise in their callers.
support = {module_name(path): path for path in sources
           if not path.stem.startswith("test_") and path.stem not in ("fixture", "library_fixture")}
loads = {path for path, text in sources.items() if fixture.search(text) or by_name.search(text)}
for found in (reads, loads):
    changed = True
    while changed:
        changed = False
        for path, text in sources.items():
            if path in found:
                continue
            if any(support[name] in found for name in re.findall(r"\b([A-Z]\w*)\.", text) if name in support):
                found.add(path)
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

def library_roots():
    """Each namespace of the repository's libraries with its library's root:
    the mathematics library and every library root beneath src/libraries."""
    roots = [here / ".." / "src" / "mathematics"]
    shelf = here / ".." / "src" / "libraries"
    if shelf.is_dir():
        roots += sorted(entry for entry in shelf.iterdir() if (entry / "library.json").is_file())
    return [(namespace, root) for root in roots
            for namespace in json.loads((root / "library.json").read_text()).get("namespaces", [])]


def theory_path(namespaces, theory):
    """A theory's file beneath the root of the library owning the longest
    prefix of its name, as tests/repository_libraries.ml finds it."""
    owners = [(namespace, root) for namespace, root in namespaces
              if theory == namespace or theory.startswith(namespace + ".")]
    root = max(owners, key=lambda owner: owner[0].count("."))[1] if owners else namespaces[0][1]
    return root.joinpath(*theory.split(".")).with_suffix(".grd")


if sys.argv[1:] == ["--fixture-library"]:
    # Every fixture loads the prelude besides. An import is any theory name
    # after the word, comments included: at worst a theory too many.
    namespaces = library_roots()
    reached, pending = {}, sorted({"Prelude.Prelude"}.union(*fixture_only.values()))
    while pending:
        theory = pending.pop()
        if theory not in reached:
            path = theory_path(namespaces, theory)
            text = path.read_bytes() if path.exists() else b""
            reached[theory] = hashlib.sha256(text).hexdigest() if path.exists() else "missing"
            pending += re.findall(r"\bimport\s+([A-Z][\w.]*\w)", text.decode())
    for theory in sorted(reached):
        print(theory, reached[theory])
    sys.exit(0)

# The aliases of this file that bring in the library's sources, directly or
# through another such alias.
# The mathematics library's sources, and those of the libraries beneath
# src/libraries; the whole of src holds both.
sources_tree = {"mathematics": re.compile(r"\(source_tree\s+\.\./src(?:/mathematics)?\)"),
                "libraries": re.compile(r"\(source_tree\s+\.\./src(?:/libraries)?\)")}
aliases = {}
for stanza in stanzas(dune):
    alias = re.match(r"\(alias\s+\(name\s+(\w+)\)", stanza)
    if alias:
        aliases[alias.group(1)] = stanza
library_aliases = {}
for tree, pattern in sources_tree.items():
    found = set()
    changed = True
    while changed:
        changed = False
        for alias, stanza in aliases.items():
            if alias not in found and (pattern.search(stanza) or any(
                    used in found for used in re.findall(r"\(alias\s+(\w+)\)", stanza))):
                found.add(alias)
                changed = True
    library_aliases[tree] = found


def depends_on(tree, stanza):
    return sources_tree[tree].search(stanza) or any(
        used in library_aliases[tree] for used in re.findall(r"\(alias\s+(\w+)\)", stanza))


def depends_on_library(stanza, path):
    """Whether the stanza depends on the sources the test at path reads:
    those of every repository library when it loads theories by name."""
    return depends_on("mathematics", stanza) and (path not in loads or depends_on("libraries", stanza))


def used_sources(path):
    """The module at path and the support modules it uses, transitively."""
    seen, pending = set(), [path]
    while pending:
        current = pending.pop()
        if current not in seen:
            seen.add(current)
            pending += [support[name] for name in re.findall(r"\b([A-Z]\w*)\.", sources[current]) if name in support]
    return seen


def covers(rule, path):
    """Whether the rule depends on every directory of the library that the
    test at path names, when it reads only named directories and loads no
    theory through a fixture."""
    texts = [sources[used] for used in used_sources(path)]
    if any(fixture.search(text) or "Library_fixture." in text for text in texts):
        return False
    directories = {match for text in texts for match in re.findall(r"src/mathematics((?:/\w+)*)", text)}
    trees = re.findall(r"\(source_tree\s+\.\./src/mathematics((?:/\w+)+)\)", rule)
    return all(any(directory == tree or directory.startswith(tree + "/") for tree in trees) for directory in directories)


rules = [stanza for stanza in stanzas(dune) if stanza.startswith("(rule")]

for name, path in sorted(files.items()):
    stanza = named.get(name)
    if stanza is None:
        continue
    if stanza.startswith("(executable"):
        # An opt-in executable runs only through the rules that name it, so
        # their inputs are its inputs, and one that no rule runs is a gate
        # that never closes.
        running = [rule for rule in rules if f"%{{exe:{name}.exe}}" in rule]
        if not running:
            problems.append(f"tests/dune: {name} is an opt-in executable that no rule runs")
        elif path in reads and not all(depends_on_library(rule, path) or covers(rule, path) for rule in running):
            problems.append(f"tests/dune: {name} reads the library's sources, but a rule that runs it does not depend on them")
    elif (path in reads and not depends_on_library(stanza, path)
          and not (name in fixture_only and "(alias fixture_library)" in stanza)):
        problems.append(f"tests/dune: {name} reads the library's sources, but its stanza does not depend on them")

# make test-seeds repeats the randomised tests through one alias.
swept = set(re.findall(r"\(alias\s+runtest-(\w+)\)", aliases["randomised"]))
drawing = {path.stem for path, text in sources.items() if path.stem.startswith("test_") and "random_state" in text}
for name in sorted(drawing):
    if name in runner and runner[name] not in swept:
        problems.append(f"tests/dune: {name} draws random cases, but the randomised alias does not run {runner[name]}")
for name in sorted(swept - {runner[module] for module in drawing if module in runner}):
    problems.append(f"tests/dune: the randomised alias runs {name}, which draws no random cases")

for problem in problems:
    print(problem)
sys.exit(1 if problems else 0)
