#!/usr/bin/env python3
"""The canary runner merges a baseline checked again into the earlier one,
selects the theories a change may affect from the modules it changes and
the images of a store, checks each theory in the library that owns it,
checks a snapshot of the libraries, and reports each library's verdict."""

import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import canary  # noqa: E402


SOURCES = [{"directory": "/library", "commit": "c0ffee"}]


def results(canaries, theories, elapsed=100.0, peak=1000):
    return {"label": "baseline", "build": "abc123", "program": "graded_mcp.exe", "library": "/library",
            "sources": SOURCES, "elapsedSeconds": elapsed, "peakResidentMiB": peak, "canaries": canaries, "theories": theories}


def shelf(directory):
    """A mathematics root and, beneath a directory of libraries, a model
    library owning a namespace nested in one of mathematics', and a logic
    library owning the namespace around the model's."""
    roots = {"mathematics": os.path.join(directory, "mathematics"),
             "model": os.path.join(directory, "libraries", "model"),
             "logic": os.path.join(directory, "libraries", "logic")}
    namespaces = {"mathematics": ["Language", "Order"], "model": ["Language.Model.Spec"], "logic": ["Language.Model"]}
    for name, root in roots.items():
        os.makedirs(root)
        with open(os.path.join(root, "library.json"), "w", encoding="utf-8") as manifest:
            json.dump({"name": name, "namespaces": namespaces[name]}, manifest)
    for root, theory in [("mathematics", "Order/Basic"), ("logic", "Language/Model/Proof"),
                         ("model", "Language/Model/Spec/Spec")]:
        os.makedirs(os.path.dirname(os.path.join(roots[root], theory)), exist_ok=True)
        open(os.path.join(roots[root], theory + ".grd"), "w", encoding="utf-8").close()
    return roots


def canary_row(status, steps):
    return {"status": status, "failure": None if status == "completed" else "research.timeout",
            "message": "", "elapsedSeconds": 1.0, "closure": 2, "steps": steps, "documentSeconds": 1.0, "failed": []}


class Merge(unittest.TestCase):
    def setUp(self):
        self.earlier = results(
            {"A": canary_row("completed", 10), "Slow": canary_row("failed", None)},
            {"A": {"status": "checked", "steps": 10, "seconds": 1.0},
             "Shared": {"status": "checked", "steps": 5, "seconds": 1.0},
             "Slow": {"status": "interrupted", "steps": None, "seconds": None},
             "Unreached": {"status": None, "steps": None, "seconds": None}})
        self.rerun = results(
            {"Slow": canary_row("completed", 40)},
            {"Shared": {"status": "checked", "steps": 6, "seconds": 2.0},
             "Slow": {"status": "checked", "steps": 40, "seconds": 9.0},
             "Unreached": {"status": "checked", "steps": 3, "seconds": 1.0}}, elapsed=50.0, peak=1500)

    def test_rerun_canaries_replace_their_rows(self):
        merged = canary.merge_results(self.earlier, self.rerun)
        self.assertEqual(merged["canaries"]["Slow"]["status"], "completed")
        self.assertEqual(merged["canaries"]["A"], self.earlier["canaries"]["A"])
        self.assertTrue(all(canary.passes(entry) for entry in merged["canaries"].values()))

    def test_a_counted_first_check_is_kept_and_others_are_filled(self):
        merged = canary.merge_results(self.earlier, self.rerun)
        self.assertEqual(merged["theories"]["Shared"]["steps"], 5)
        self.assertEqual(merged["theories"]["Slow"]["steps"], 40)
        self.assertEqual(merged["theories"]["Unreached"]["steps"], 3)
        self.assertEqual(merged["theories"]["A"], self.earlier["theories"]["A"])

    def test_the_merge_records_what_was_checked_again_and_leaves_its_inputs(self):
        before = json.dumps(self.earlier, sort_keys=True)
        merged = canary.merge_results(self.earlier, self.rerun)
        self.assertEqual(merged["rerun"], ["Slow"])
        self.assertEqual((merged["elapsedSeconds"], merged["peakResidentMiB"]), (150.0, 1500))
        self.assertEqual((merged["build"], merged["library"]), ("abc123", "/library"))
        self.assertEqual(json.dumps(self.earlier, sort_keys=True), before)

    def test_a_count_of_nothing_is_taken_again(self):
        self.earlier["theories"]["Shared"]["steps"] = 0
        merged = canary.merge_results(self.earlier, self.rerun)
        self.assertEqual(merged["theories"]["Shared"]["steps"], 6)

    def test_a_canary_new_to_the_list_is_added(self):
        self.rerun["canaries"]["New"] = canary_row("completed", 7)
        self.rerun["theories"]["New"] = {"status": "checked", "steps": 7, "seconds": 1.0}
        merged = canary.merge_results(self.earlier, self.rerun)
        self.assertEqual(sorted(merged["canaries"]), ["A", "New", "Slow"])
        self.assertEqual(merged["theories"]["New"]["steps"], 7)
        self.assertEqual(merged["rerun"], ["New", "Slow"])

    def test_a_saved_baseline_is_refused_for_another_build_library_or_canaries(self):
        with tempfile.TemporaryDirectory() as directory:
            program = os.path.join(directory, "graded_mcp.exe")
            with open(program, "w", encoding="utf-8") as script:
                script.write("#!/bin/sh\necho graded_mcp abc123\n")
            os.chmod(program, stat.S_IRWXU)
            path = os.path.join(directory, "baseline.json")
            with open(path, "w", encoding="utf-8") as saved:
                json.dump(self.earlier, saved)
            self.assertEqual(canary.load_baseline(path, program, SOURCES, ["A", "Slow"])["build"], "abc123")
            for sources, names in [([{"directory": "/other", "commit": "c0ffee"}], ["A"]),
                                   ([{"directory": "/library", "commit": "decade"}], ["A"]),
                                   (SOURCES, ["A", "Missing"])]:
                with self.assertRaises(canary.Unavailable):
                    canary.load_baseline(path, program, sources, names)
            with open(program, "w", encoding="utf-8") as script:
                script.write("#!/bin/sh\necho graded_mcp def456\n")
            with self.assertRaises(canary.Unavailable):
                canary.load_baseline(path, program, SOURCES, ["A"])



class Snapshot(unittest.TestCase):
    """Both builds check one copy of the libraries, so that the checkout
    may move while they run."""

    @staticmethod
    def git(directory, *arguments):
        return subprocess.run(["git", "-C", directory, "-c", "user.name=canary", "-c", "user.email=canary@localhost",
                               "-c", "commit.gpgsign=false", *arguments],
                              capture_output=True, text=True, check=True).stdout.strip()

    def test_a_library_in_git_is_archived_at_its_commit(self):
        with tempfile.TemporaryDirectory() as directory:
            checkout = os.path.join(directory, "checkout")
            roots = shelf(os.path.join(checkout, "src"))
            self.git(directory, "init", "-q", checkout)
            self.git(checkout, "add", ".")
            self.git(checkout, "commit", "-q", "-m", "Library")
            commit = self.git(checkout, "rev-parse", "HEAD")
            missing = os.path.join(directory, "missing")
            frozen = os.path.join(directory, "frozen")
            copies, sources = canary.snapshot([roots["mathematics"], os.path.join(checkout, "src", "libraries"),
                                               missing], frozen)
            self.assertEqual(sources, [{"directory": roots["mathematics"], "commit": commit, "excluded": []},
                                       {"directory": os.path.join(checkout, "src", "libraries"), "commit": commit,
                                        "excluded": []}])
            self.assertEqual(copies[2], missing)
            # A commit landing after the snapshot does not reach it.
            with open(os.path.join(roots["mathematics"], "Order", "Basic.grd"), "w", encoding="utf-8") as theory:
                theory.write("theory Order.Basic where\n")
            self.git(checkout, "commit", "-q", "-am", "Change")
            self.assertEqual(os.path.getsize(os.path.join(copies[0], "Order", "Basic.grd")), 0)
            libraries = canary.Libraries(copies[0], copies[1:2])
            self.assertEqual(libraries.root("Language.Model.Proof"), os.path.join(copies[1], "logic"))

    def test_uncommitted_changes_are_excluded_and_named(self):
        with tempfile.TemporaryDirectory() as directory:
            checkout = os.path.join(directory, "checkout")
            roots = shelf(checkout)
            self.git(directory, "init", "-q", checkout)
            self.git(checkout, "add", ".")
            self.git(checkout, "commit", "-q", "-m", "Library")
            open(os.path.join(roots["mathematics"], "Order", "New.grd"), "w", encoding="utf-8").close()
            with open(os.path.join(roots["mathematics"], "Order", "Basic.grd"), "w", encoding="utf-8") as theory:
                theory.write("draft\n")
            copies, [source, model] = canary.snapshot([roots["mathematics"], roots["model"]],
                                                      os.path.join(directory, "frozen"))
            self.assertEqual(sorted(source["excluded"]), ["mathematics/Order/Basic.grd", "mathematics/Order/New.grd"])
            self.assertEqual(os.path.getsize(os.path.join(copies[0], "Order", "Basic.grd")), 0)
            self.assertFalse(os.path.exists(os.path.join(copies[0], "Order", "New.grd")))
            # Changes elsewhere in the repository do not concern another library.
            self.assertEqual(model["excluded"], [])
            # Nor do they tell apart snapshots of one commit.
            self.assertEqual(canary.snapshot_identity([source]),
                             [{"directory": roots["mathematics"], "commit": source["commit"]}])

    def test_a_library_outside_git_is_copied_with_a_digest(self):
        with tempfile.TemporaryDirectory() as directory:
            roots = shelf(os.path.join(directory, "plain"))
            first, [source] = canary.snapshot([roots["mathematics"]], os.path.join(directory, "one"))
            self.assertEqual(source["directory"], roots["mathematics"])
            self.assertEqual(canary.tree_digest(first[0]), source["digest"])
            with open(os.path.join(roots["mathematics"], "Order", "Basic.grd"), "w", encoding="utf-8") as theory:
                theory.write("changed\n")
            _, [changed] = canary.snapshot([roots["mathematics"]], os.path.join(directory, "two"))
            self.assertNotEqual(changed["digest"], source["digest"])


class Comparison(unittest.TestCase):
    """Uncharged work is gated as charged work is, from its own floor, and
    is not compared where a build did not count it."""

    options = type("Options", (), {"slack": 1.5, "floor": 100, "uncharged_floor": 1000})()

    def run_pair(self, before, after):
        def side(uncharged):
            row = dict(canary_row("completed", 50), uncharged=uncharged)
            theory = {"status": "checked", "steps": 50, "seconds": 1.0}
            if uncharged is not None:
                theory["uncharged"] = uncharged
            return results({"A": row}, {"A": theory})
        return canary.compare(side(before), side(after), ["A"], self.options)

    def test_uncharged_growth_beyond_its_floor_is_a_regression(self):
        lines, regressions, notes, _, _ = self.run_pair(2000, 3100)
        self.assertEqual(len(regressions), 1)
        self.assertIn("3100 uncharged work units after the change, 2000 before", regressions[0])
        self.assertEqual(notes, [])
        self.assertIn("1 theories counted uncharged work in both builds: 2000 units before, 3100 after", lines[-3])

    def test_growth_within_the_floor_passes(self):
        self.assertEqual(self.run_pair(10, 1400)[1], [])
        self.assertEqual(self.run_pair(2000, 3000)[1], [])

    def test_a_baseline_without_the_count_is_not_compared_and_says_so(self):
        lines, regressions, notes, _, _ = self.run_pair(None, 10 ** 9)
        self.assertEqual(regressions, [])
        self.assertEqual(notes, ["the baseline build reports no uncharged work counts (documentUnchargedSteps), "
                                 "so they were not compared (- in the table)"])
        self.assertRegex(lines[2], r"^A +completed +completed +50 +50 +1\.00 +- +1000000000 ")

    def test_each_library_has_its_verdict(self):
        def side(steps, status="checked"):
            theories = {"Order.Basic": {"status": "checked", "steps": 100, "uncharged": 10},
                        "Language.Model.Proof": {"status": status, "steps": steps, "uncharged": 10}}
            return results({"Language.Model.Proof": dict(canary_row("completed", steps), uncharged=10)}, theories)
        owner = {"Order.Basic": "mathematics", "Language.Model.Proof": "logic"}.get
        lines, regressions, _, _, verdicts = canary.compare(side(1000), side(2000), ["Language.Model.Proof"],
                                                            self.options, owner)
        self.assertEqual([(verdict["library"], verdict["regressions"]) for verdict in verdicts],
                         [("logic", ["Language.Model.Proof"]), ("mathematics", [])])
        self.assertEqual(verdicts[0]["steps"], {"theories": 1, "before": 1000, "after": 2000, "ratio": 2.0})
        self.assertRegex(lines[-2], r"^logic +FAILED +1 +1 +1000 +2000 +2\.0 ")
        self.assertRegex(lines[-1], r"^mathematics +passed +1 +0 +100 +100 +1\.0 ")
        self.assertEqual(len(regressions), 1)
        # A theory the candidate fails counts against its own library alone.
        _, _, _, _, verdicts = canary.compare(side(1000), side(1000, "failed"), [], self.options, owner)
        self.assertEqual([verdict["regressions"] for verdict in verdicts], [["Language.Model.Proof"], []])
        self.assertEqual(verdicts[0]["checkedAfter"], 0)


TABLE = """
gate src/automation/
src/automation/simplifier/simp    simplifier
src/automation/ring/ring          ring_normaliser
src/derived/rewrite               *
src/automation/trace/printing     -
"""


def table(directory, text=TABLE):
    path = os.path.join(directory, "mechanisms.txt")
    with open(path, "w", encoding="utf-8") as written:
        written.write(text)
    return canary.Mechanisms(path)


class Mechanisms(unittest.TestCase):
    """Changed modules select by the rows of the table, and a gated module
    without one stops the selection."""

    def test_changed_modules_select_their_names(self):
        with tempfile.TemporaryDirectory() as directory:
            classified = table(directory).classify(
                ["src/automation/simplifier/simp.ml", "src/automation/simplifier/simp.mli", "src/derived/rewrite.ml",
                 "src/automation/ring/ring.ml", "src/automation/trace/printing.ml", "src/frontend/loader.ml",
                 "src/automation/solvers/lra.equations", "docs/contributing.md"])
            self.assertEqual(classified["names"], {"simplifier": ["src/automation/simplifier/simp"],
                                                   "ring_normaliser": ["src/automation/ring/ring"]})
            self.assertEqual(classified["every"], ["src/derived/rewrite"])
            self.assertEqual(classified["quiet"], ["src/automation/trace/printing"])
            self.assertEqual(classified["outside"], ["src/frontend/loader"])
            self.assertEqual(classified["other"], ["docs/contributing.md", "src/automation/solvers/lra.equations"])

    def test_a_gated_module_without_a_row_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(canary.Unavailable) as raised:
                table(directory).classify(["src/automation/simplifier/simp.ml", "src/automation/omega/new_search.ml"])
            self.assertIn("maps the changed automation module src/automation/omega/new_search: add a row",
                          str(raised.exception))

    def test_a_malformed_row_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            for text in ["src/automation/ring/ring\n", "src/a/b simp\nsrc/a/b ring\n", "src/a/b simp *\n", "gate\n"]:
                with self.assertRaises(canary.Unavailable):
                    table(directory, text)


def vocabulary(checkout):
    """The engines a recording names, from Mechanism_usage, and the
    built-in methods, from Proof_method's table of them."""
    with open(os.path.join(checkout, "src", "control", "mechanism_usage.mli"), encoding="utf-8") as interface:
        text = interface.read()
    declaration = text[text.index("type engine ="):text.index("val engines")]
    engines = {name.lower() for name in re.findall(r"^\s*\|\s*([A-Z]\w*)", declaration, re.MULTILINE)}
    with open(os.path.join(checkout, "src", "proof", "proof_method.ml"), encoding="utf-8") as implementation:
        text = implementation.read()
    listed = text[text.index("\nlet methods = ["):]
    listed = listed[:listed.index("\n]")]
    methods = set()
    for line in listed.splitlines():
        if re.match(r"\s*(?:nullary|parsed|searched)\b", line):
            # The method's name is the first string outside the labelled
            # arguments' parentheses, such as a refinement's case names.
            while re.search(r"\([^()]*\)", line):
                line = re.sub(r"\([^()]*\)", "", line)
            methods.update(re.findall(r'"([a-z_]+)"', line)[:1])
    return engines, methods


class Table(unittest.TestCase):
    """mechanisms.txt maps every module beneath its gates, names no module
    that does not exist, and names only engines and built-in methods."""

    CHECKOUT = canary.CHECKOUT

    def modules(self):
        found = set()
        for parent, _, files in os.walk(os.path.join(self.CHECKOUT, "src")):
            for name in files:
                module = canary.module_of(os.path.relpath(os.path.join(parent, name), self.CHECKOUT).replace(os.sep, "/"))
                if module is not None:
                    found.add(module)
        return found

    def test_the_table_maps_every_gated_module_and_no_other(self):
        mechanisms = canary.Mechanisms(os.path.join(canary.HERE, "mechanisms.txt"))
        modules = self.modules()
        self.assertTrue(mechanisms.gates)
        missing = sorted(module for module in modules if mechanisms.gated(module) and module not in mechanisms.rows)
        self.assertEqual(missing, [], "add a row to tests/canary/mechanisms.txt for each")
        self.assertEqual(sorted(set(mechanisms.rows) - modules), [], "remove the rows of modules that are gone")

    def test_the_table_names_engines_and_built_in_methods(self):
        engines, methods = vocabulary(self.CHECKOUT)
        self.assertIn("simplifier", engines)
        self.assertIn("induct", methods)
        mechanisms = canary.Mechanisms(os.path.join(canary.HERE, "mechanisms.txt"))
        unknown = sorted({name for names in mechanisms.rows.values() for name in names}
                         - engines - methods - {canary.Mechanisms.EVERY, canary.Mechanisms.NONE})
        self.assertEqual(unknown, [])


class Changes(unittest.TestCase):
    """A change is read from git, or from the sources two builds copied."""

    def test_the_changes_since_a_revision_include_uncommitted_ones(self):
        with tempfile.TemporaryDirectory() as directory:
            for path in ["src/automation/simplifier/simp.ml", "src/automation/ring/ring.ml", "docs/guide.md"]:
                os.makedirs(os.path.dirname(os.path.join(directory, path)), exist_ok=True)
                with open(os.path.join(directory, path), "w", encoding="utf-8") as source:
                    source.write("first\n")
            Snapshot.git(directory, "init", "-q")
            Snapshot.git(directory, "add", ".")
            Snapshot.git(directory, "commit", "-q", "-m", "First")
            with open(os.path.join(directory, "src/automation/ring/ring.ml"), "w", encoding="utf-8") as source:
                source.write("second\n")
            Snapshot.git(directory, "commit", "-q", "-am", "Second")
            with open(os.path.join(directory, "src/automation/simplifier/simp.ml"), "w", encoding="utf-8") as source:
                source.write("draft\n")
            with open(os.path.join(directory, "src/new.ml"), "w", encoding="utf-8") as source:
                source.write("new\n")
            with open(os.path.join(directory, "docs/guide.md"), "w", encoding="utf-8") as source:
                source.write("draft\n")
            self.assertEqual(canary.changed_since(directory, "HEAD~1"),
                             ["src/automation/ring/ring.ml", "src/automation/simplifier/simp.ml", "src/new.ml"])
            self.assertEqual(canary.changed_since(directory, "HEAD"), ["src/automation/simplifier/simp.ml", "src/new.ml"])
            with self.assertRaises(canary.Unavailable):
                canary.changed_since(directory, "no-such-revision")

    def test_two_builds_differ_in_the_sources_they_copied(self):
        with tempfile.TemporaryDirectory() as directory:
            def write(root, path, text):
                os.makedirs(os.path.dirname(os.path.join(root, path)), exist_ok=True)
                with open(os.path.join(root, path), "w", encoding="utf-8") as source:
                    source.write(text)
            checkout = os.path.join(directory, "checkout")
            before = os.path.join(directory, "before", "_build")
            after = os.path.join(checkout, "_build")
            for root, simp, extra in [(before, "old", "gone.ml"), (after, "new", None), (checkout, "new", None)]:
                source = root if root == checkout else os.path.join(root, "default")
                write(source, "src/automation/simplifier/simp.ml", simp)
                write(source, "src/automation/ring/ring.ml", "same")
                write(source, "src/mathematics/Order/Basic.ml", simp)
                if root != checkout:
                    # What a build generates differs between builds.
                    write(source, "src/trusted_identity.ml", root)
                if extra:
                    write(source, "src/automation/" + extra, "deleted")
            self.assertEqual(canary.build_sources(checkout), os.path.join(after, "default", "src"))
            self.assertIsNone(canary.build_sources(directory))
            self.assertEqual(canary.changed_between(canary.build_sources(before), canary.build_sources(after), checkout),
                             ["src/automation/gone.ml", "src/automation/simplifier/simp.ml"])


class Selection(unittest.TestCase):
    """The users of the names changed, bounded by count and by recorded
    cost, and a repeatable sample of the rest."""

    @staticmethod
    def record(theory, proofs, check, *methods):
        return {"theory": theory, "proofSeconds": proofs, "checkSeconds": check, "methods": list(methods)}

    # Each theory imports Base; Heavy imports Big, which costs much to check.
    imports = {"Base": [], "Big": ["Base"], "Heavy": ["Big"], "Floor": ["Base"]}

    def closure(self, theory):
        seen, pending = {theory}, [theory]
        while pending:
            for imported in self.imports.get(pending.pop(), ["Base"]):
                if imported not in seen:
                    seen.add(imported)
                    pending.append(imported)
        return frozenset(seen)

    def records(self):
        return ([self.record("Base", 0.0, 1.0), self.record("Big", 0.0, 500.0), self.record("Floor", 9.0, 2.0, "simplifier"),
                 self.record("Heavy", 50.0, 10.0, "simplifier"), self.record("Ringed", 3.0, 2.0, "ring_normaliser")]
                + [self.record(f"Simp{index}", float(index), 1.0, "simplifier") for index in range(10)]
                + [self.record(f"Other{index}", 1.0, 1.0, "rule") for index in range(10)])

    def choose(self, wanted, limit=20, sample=0, budget=10_000.0, every=False, seed="seed"):
        return canary.choose(self.records(), {"Floor"}, set(wanted), every, self.closure, limit, sample, budget, seed)

    def test_a_selection_within_its_bounds_is_taken_whole(self):
        chosen, summary = self.choose(["simplifier", "ring_normaliser"])
        self.assertEqual([entry["theory"] for entry in chosen][:2], ["Heavy", "Simp9"])
        self.assertEqual(len(chosen), 12)
        self.assertNotIn("Floor", [entry["theory"] for entry in chosen])
        self.assertEqual(chosen[0], {"theory": "Heavy", "names": ["simplifier"], "sampled": False,
                                     "proofSeconds": 50.0, "addedSeconds": 510.0})
        self.assertEqual(summary["users"], 12)
        self.assertEqual(summary["listSeconds"], 3.0)
        self.assertEqual(summary["addedSeconds"], 510.0 + 10 + 2)

    def test_a_large_selection_is_chosen_by_cost_and_covers_each_name(self):
        chosen, summary = self.choose(["simplifier", "ring_normaliser"], limit=3, budget=100.0)
        names = [entry["theory"] for entry in chosen]
        # Heavy's proofs are longest, but its closure costs more than the budget.
        self.assertNotIn("Heavy", names)
        self.assertIn("Ringed", names)
        self.assertEqual(names, ["Ringed", "Simp9", "Simp8"])
        self.assertEqual((summary["users"], summary["usersChosen"]), (12, 3))
        self.assertLessEqual(summary["addedSeconds"], 100.0)

    def test_the_sample_is_repeatable_and_within_the_budget(self):
        first, summary = self.choose(["ring_normaliser"], sample=4, budget=100.0)
        self.assertEqual([entry["theory"] for entry in first if not entry["sampled"]], ["Ringed"])
        sampled = [entry["theory"] for entry in first if entry["sampled"]]
        self.assertEqual(len(sampled), 4)
        self.assertNotIn("Big", sampled)
        self.assertNotIn("Heavy", sampled)
        self.assertNotIn("Floor", sampled)
        self.assertEqual(summary["sampled"], 4)
        self.assertEqual(self.choose(["ring_normaliser"], sample=4, budget=100.0)[0], first)
        self.assertNotEqual([entry["theory"] for entry in self.choose(["ring_normaliser"], sample=4, budget=100.0,
                                                                         seed="other")[0]], [entry["theory"] for entry in first])

    def test_shared_machinery_selects_from_every_theory(self):
        chosen, summary = self.choose([], limit=2, budget=100.0, every=True)
        self.assertEqual(summary["users"], len(self.records()) - 1)
        self.assertEqual([entry["names"] for entry in chosen], [[], []])
        self.assertEqual([entry["theory"] for entry in chosen], ["Simp9", "Simp8"])
        # A name changed besides keeps its turn.
        chosen, _ = self.choose(["ring_normaliser"], limit=2, budget=100.0, every=True)
        self.assertEqual([(entry["theory"], entry["names"]) for entry in chosen],
                         [("Simp9", []), ("Ringed", ["ring_normaliser"])])

    def test_imports_are_read_after_the_header(self):
        with tempfile.TemporaryDirectory() as directory:
            def theory(name, text):
                with open(os.path.join(directory, name + ".grd"), "w", encoding="utf-8") as source:
                    source.write(text)
            theory("Base", "/// Below.\ntheory Base where\n/// A fact.\nlemma base: shows ⊤ by truth\n")
            theory("Middle", "/// Between.\n/// import Nothing\ntheory Middle where\n\nopen import Base as B\n"
                             "// A comment.\nimport Base public\n/// A fact.\nlemma middle: shows ⊤ by truth\nimport Late\n")
            theory("Top", "/// Above.\ntheory Top where\nimport Middle\nimport Elsewhere\n")
            imports = canary.Imports(canary.Libraries(directory, []))
            self.assertEqual(imports.imports("Middle"), ["Base", "Base"])
            self.assertEqual(imports.closure("Top"), {"Top", "Middle", "Base", "Elsewhere"})
            self.assertEqual(imports.imports("Elsewhere"), [])


def reader(directory, name, images, users):
    # A graded_cli that reads [images] theory images, of which [users]
    # record calling simp and entering the simplifier.
    program = os.path.join(directory, name)
    listed = json.dumps({"theories": [{"theory": theory, "proofSeconds": 1.0, "methods": ["simp", "simplifier"]}
                                      for theory in users]})
    methods = json.dumps({"theories": images, "methods": [{"method": "simp"}, {"method": "simplifier"}] if users else []})
    with open(program, "w", encoding="utf-8") as script:
        script.write("#!/bin/sh\n"
                     f"if [ \"$#\" -gt 5 ]; then echo '{listed}'; else echo '{methods}'; fi\n")
    os.chmod(program, stat.S_IRWXU)
    return program


class Records(unittest.TestCase):
    """The baseline build reads the store; a store yielding no record names its cause."""

    def refusal(self, *arguments):
        with self.assertRaises(canary.Unavailable) as raised:
            canary.selection_records(*arguments)
        return str(raised.exception)

    def test_the_records_are_read_with_every_name_recorded(self):
        with tempfile.TemporaryDirectory() as directory:
            program = os.path.join(directory, "graded_cli.exe")
            arguments = os.path.join(directory, "arguments")
            with open(program, "w", encoding="utf-8") as script:
                script.write(f"#!/bin/sh\necho \"$@\" >> {arguments}\n"
                             "if [ \"$#\" -gt 5 ]; then echo '{\"theories\": [{\"theory\": \"Long\", \"proofSeconds\": 9.0, "
                             "\"methods\": [\"simp\"]}]}'; else echo '{\"theories\": 3, \"methods\": [{\"method\": \"simp\"}, "
                             "{\"method\": \"auto\"}]}'; fi\n")
            os.chmod(program, stat.S_IRWXU)
            self.assertEqual(canary.store_records(program, "/store")[0], 3)
            with open(arguments, encoding="utf-8") as recorded:
                self.assertEqual([line.split() for line in recorded],
                                 [["users", "--artefact-cache", "/store", "--format", "json"],
                                  ["users", "--artefact-cache", "/store", "--format", "json", "simp", "auto"]])
            with open(program, "w", encoding="utf-8") as script:
                script.write("#!/bin/sh\necho refused >&2\nexit 2\n")
            with self.assertRaises(canary.Unavailable):
                canary.store_records(program, "/store")

    def test_the_records_are_those_the_libraries_hold(self):
        with tempfile.TemporaryDirectory() as directory:
            roots = shelf(directory)
            libraries = canary.Libraries(roots["mathematics"], [os.path.join(directory, "libraries")])
            store = os.path.join(directory, "store")
            os.makedirs(os.path.join(store, "images"))
            program = reader(directory, "baseline", 5, ["Order.Basic", "Language.Model.Proof", "Language.Model.Spec.Spec",
                                                        "Language.Model.Spec.Gone", "Fixture.Theory"])
            read, held = canary.selection_records(program, None, store, libraries)
            self.assertEqual((read, [record["theory"] for record in held]),
                             (5, ["Order.Basic", "Language.Model.Proof", "Language.Model.Spec.Spec"]))
            self.assertEqual(libraries.name("Language.Model.Spec.Basic"), "model")

    def test_a_store_yielding_nothing_names_its_cause(self):
        with tempfile.TemporaryDirectory() as directory:
            store = os.path.join(directory, "store")
            os.makedirs(os.path.join(store, "images"))
            open(os.path.join(directory, "Long.grd"), "w", encoding="utf-8").close()
            lone = canary.Libraries(directory, [])
            baseline = reader(directory, "baseline", 3, ["Long"])
            candidate = reader(directory, "candidate", 0, [])
            self.assertEqual(canary.selection_records(baseline, candidate, store, lone)[1][0]["theory"], "Long")
            message = self.refusal(candidate, baseline, store, lone)
            self.assertIn("reads no theory image", message)
            self.assertIn("the candidate build reads 3 of them", message)
            self.assertIn("reads no theory image", self.refusal(candidate, None, store, lone))
            self.assertIn("no library checked holds", self.refusal(reader(directory, "away", 3, ["Gone"]), None, store, lone))
            self.assertIn("holds no theory images", self.refusal(baseline, None, os.path.join(directory, "missing"), lone))


class Select(unittest.TestCase):
    """A run selects from the sources its two builds copied, and says why
    it selects nothing."""

    def builds(self, directory, simp, users):
        """A baseline and a candidate build whose sources differ in the
        simplifier when [simp], and whose graded_cli reads [users]."""
        checkout = os.path.join(directory, "checkout")
        builds = {"baseline": os.path.join(directory, "baseline", "_build"), "candidate": os.path.join(checkout, "_build")}
        for label, build in builds.items():
            binaries = os.path.join(build, "default", "bin")
            os.makedirs(binaries)
            open(os.path.join(binaries, "graded_mcp.exe"), "w", encoding="utf-8").close()
            os.chmod(os.path.join(binaries, "graded_mcp.exe"), stat.S_IRWXU)
            os.rename(reader(directory, label + "-cli", len(users), users), os.path.join(binaries, "graded_cli.exe"))
            for root in [os.path.join(build, "default")] + ([checkout] if label == "candidate" else []):
                source = os.path.join(root, "src", "automation", "simplifier", "simp.ml")
                os.makedirs(os.path.dirname(source), exist_ok=True)
                with open(source, "w", encoding="utf-8") as written:
                    written.write(label if simp else "same")
        return builds

    def options(self, directory, builds, **given):
        defaults = {"merge_baseline": None, "changed_since": None, "select": "auto", "users_of": [],
                    "mechanisms": table(directory).path, "users_store": os.path.join(directory, "store"),
                    "users_limit": 20, "users_sample": 0, "users_seconds": 3600.0, "users_seed": None,
                    "baseline": builds["baseline"], "candidate": builds["candidate"]}
        return type("Options", (), dict(defaults, **given))()

    def test_the_builds_sources_select_the_users_of_the_change(self):
        with tempfile.TemporaryDirectory() as directory:
            os.makedirs(os.path.join(directory, "store", "images"))
            lone = canary.Libraries(directory, [])
            for name in ["Long", "Short"]:
                open(os.path.join(directory, name + ".grd"), "w", encoding="utf-8").close()
            builds = self.builds(directory, True, ["Long", "Short"])
            selected, selection, notes = canary.select(self.options(directory, builds), lone, ["Short"])
            self.assertEqual((selected, notes), (["Long"], []))
            self.assertEqual(selection["files"], ["src/automation/simplifier/simp.ml"])
            self.assertEqual(selection["modules"], [["src/automation/simplifier/simp", "simplifier"]])
            self.assertEqual(selection["selected"][0]["reason"], "uses simplifier")
            self.assertTrue(canary.selection_lines(selection)[0].startswith("selection: 1 file changed"))
            # Off, or when the merged baseline is checked, nothing is selected.
            self.assertEqual(canary.select(self.options(directory, builds, select="off"), lone, ["Short"])[:2], ([], None))
            self.assertEqual(canary.select(self.options(directory, builds, merge_baseline="saved.json"), lone, [])[:2],
                             ([], None))

    def test_nothing_is_selected_where_the_change_cannot_be_found_unless_asked(self):
        with tempfile.TemporaryDirectory() as directory:
            builds = self.builds(directory, False, ["Long"])
            shutil.rmtree(os.path.join(builds["baseline"], "default", "src"))
            lone = canary.Libraries(directory, [])
            selected, selection, notes = canary.select(self.options(directory, builds), lone, [])
            self.assertEqual((selected, selection), ([], None))
            self.assertIn("pass --changed-since REVISION", notes[0])
            with self.assertRaises(canary.Unavailable):
                canary.select(self.options(directory, builds, select="on"), lone, [])

    def test_a_store_without_images_stops_only_a_selection_asked_for(self):
        with tempfile.TemporaryDirectory() as directory:
            builds = self.builds(directory, True, ["Long"])
            lone = canary.Libraries(directory, [])
            selected, selection, notes = canary.select(self.options(directory, builds), lone, [])
            self.assertEqual((selected, selection), ([], None))
            self.assertIn("holds no theory images", notes[0])
            for given in [{"select": "on"}, {"users_of": ["simp"]}]:
                with self.assertRaises(canary.Unavailable):
                    canary.select(self.options(directory, builds, **given), lone, [])

    def test_a_name_no_theory_used_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            os.makedirs(os.path.join(directory, "store", "images"))
            open(os.path.join(directory, "Long.grd"), "w", encoding="utf-8").close()
            builds = self.builds(directory, False, ["Long"])
            lone = canary.Libraries(directory, [])
            selected, selection, _ = canary.select(self.options(directory, builds, users_of=["simp"]), lone, [])
            self.assertEqual((selected, selection["names"]), (["Long"], {"simp": ["--users-of"]}))
            with self.assertRaises(canary.Unavailable) as raised:
                canary.select(self.options(directory, builds, users_of=["omega"]), lone, [])
            self.assertIn("none of the 1 theories", str(raised.exception))


CLI = os.path.abspath(os.environ["GRADED_CANARY_CLI"]) if os.environ.get("GRADED_CANARY_CLI") else None


@unittest.skipUnless(CLI, "GRADED_CANARY_CLI names no graded_cli")
class FixtureImages(unittest.TestCase):
    """The selection read from the images a real check of a fixture writes."""

    def test_a_changed_module_selects_the_users_of_its_mechanism(self):
        with tempfile.TemporaryDirectory(prefix="graded-canary-") as directory:
            root = os.path.join(directory, "library")
            os.makedirs(root)
            for name, text in [
                    ("Base", "/// Below.\ntheory Base where\n/// Identity is reflexive.\n"
                             "lemma identity: shows (λx:prop. x) = (λx:prop. x) by refl\n"),
                    ("Middle", "/// Between.\ntheory Middle where\nimport Base\n/// Identity again.\n"
                               "lemma again: shows (λx:prop. x) = (λx:prop. x) by (rule Base.identity)\n"),
                    ("Top", "/// Above.\ntheory Top where\nimport Middle\n/// Truth.\nlemma top: shows ⊤ by truth\n")]:
                with open(os.path.join(root, name + ".grd"), "w", encoding="utf-8") as source:
                    source.write(text)
            store = os.path.join(directory, "store")
            environment = {name: value for name, value in os.environ.items() if name not in ("CLICOLOR_FORCE", "NO_COLOR")}
            check = subprocess.run([CLI, "check", "--root", root, "--jobs", "1", "--artefacts", "cache",
                                    "--artefact-cache", store, "Top"], capture_output=True, text=True, timeout=600,
                                   env=environment)
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
            libraries = canary.Libraries(root, [])
            read, records = canary.selection_records(CLI, None, store, libraries)
            self.assertEqual(read, 3)
            self.assertEqual(sorted((record["theory"], record["methods"]) for record in records),
                             [("Base", ["refl"]), ("Middle", ["rule"]), ("Top", ["truth"])])
            mechanisms = table(directory, "gate src/backwards/\nsrc/backwards/proof_refine rule\n"
                                          "src/backwards/reflexivity refl\n")
            classified = mechanisms.classify(["src/backwards/proof_refine.ml"])
            imports = canary.Imports(libraries)
            self.assertEqual(imports.closure("Top"), {"Top", "Middle", "Base"})
            chosen, summary = canary.choose(records, {"Base"}, set(classified["names"]), False, imports.closure,
                                            20, 1, 3600.0, "rule")
            self.assertEqual([(entry["theory"], entry["names"], entry["sampled"]) for entry in chosen],
                             [("Middle", ["rule"], False), ("Top", [], True)])
            self.assertEqual(summary["users"], 1)
            # Middle adds itself alone: Base is in the list's closure.
            middle = next(record for record in records if record["theory"] == "Middle")
            self.assertEqual(chosen[0]["addedSeconds"], round(float(middle.get("checkSeconds", middle["proofSeconds"])), 3))


class Ownership(unittest.TestCase):
    def test_each_theory_is_checked_in_the_library_owning_the_longest_prefix(self):
        with tempfile.TemporaryDirectory() as directory:
            roots = shelf(directory)
            libraries = canary.Libraries(roots["mathematics"], [os.path.join(directory, "libraries")])
            self.assertEqual(libraries.root("Language.Model.Spec.Basic"), roots["model"])
            self.assertEqual(libraries.root("Language.Model.Proof"), roots["logic"])
            self.assertEqual(libraries.root("Language.Basic"), roots["mathematics"])
            self.assertIsNone(libraries.root("Topology.Basic"))
            self.assertEqual(canary.by_library(libraries, ["Order.Basic", "Language.Model.Proof", "Language.Basic"]),
                             [(roots["mathematics"], ["Order.Basic", "Language.Basic"]),
                              (roots["logic"], ["Language.Model.Proof"])])
            with self.assertRaises(canary.Unavailable):
                canary.by_library(libraries, ["Topology.Basic"])
            self.assertEqual(libraries.search(), ["--library-path", roots["mathematics"],
                                                  "--library-path", os.path.join(directory, "libraries")])

    def test_the_first_library_of_a_name_on_the_path_wins(self):
        with tempfile.TemporaryDirectory() as directory:
            roots = shelf(directory)
            other = os.path.join(directory, "other", "model")
            os.makedirs(other)
            with open(os.path.join(other, "library.json"), "w", encoding="utf-8") as manifest:
                json.dump({"name": "model", "namespaces": ["Language.Model.Other"]}, manifest)
            libraries = canary.Libraries(roots["mathematics"], [os.path.join(directory, "libraries"),
                                                                os.path.join(directory, "other")])
            self.assertEqual(libraries.root("Language.Model.Other.Basic"), roots["logic"])

if __name__ == "__main__":
    unittest.main()
