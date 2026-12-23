"""The command-line tool end to end: what it reports, and its exit statuses."""
import collections
import os
import hashlib
import json
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest

import corpus_values

CLI = str(pathlib.Path(sys.argv.pop(1)).resolve())
# The same error boundary as the tools', with faults injected.
PROBE = str(pathlib.Path(sys.argv.pop(1)).resolve())

# The caller's environment without the variables that override colour detection.
PLAIN = {name: value for name, value in os.environ.items() if name not in ("CLICOLOR_FORCE", "NO_COLOR")}
# A compiler override also leads the search path, so validating a whole
# package, which resolves every target's compiler by name, probes it as well.
PLAIN["PATH"] = os.pathsep.join([os.path.dirname(os.path.abspath(os.environ[variable]))
                                 for variable in ("GRADED_OCAMLC", "GRADED_RUSTC") if variable in os.environ]
                                + [PLAIN.get("PATH", "")])

# Bounds only a hung run: no machine load delays a correct one this long.
PATIENCE = 600


def watched(arguments, silence, **options):
    # A run bounded by its progress rather than its duration: it is stopped
    # only when it has printed nothing for silence seconds, so that load
    # slows a correct run without failing it while a hung one is still
    # caught. A stopped run raises TimeoutExpired with what it printed.
    # The pipes are closed when the run ends, either way.
    with subprocess.Popen(arguments, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                          start_new_session=True, **options) as process:
        printed, progressed = {"stdout": [], "stderr": []}, [time.monotonic()]

        def read(name):
            for line in getattr(process, name):
                printed[name].append(line)
                progressed[0] = time.monotonic()
        readers = [threading.Thread(target=read, args=(name,), daemon=True) for name in printed]
        for reader in readers:
            reader.start()
        while True:
            try:
                process.wait(timeout=1)
                break
            except subprocess.TimeoutExpired:
                if time.monotonic() - progressed[0] > silence:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                    for reader in readers:
                        reader.join()
                    raise subprocess.TimeoutExpired(arguments, silence, "".join(printed["stdout"]),
                                                    "".join(printed["stderr"]))
        for reader in readers:
            reader.join()
        return subprocess.CompletedProcess(arguments, process.returncode, "".join(printed["stdout"]),
                                           "".join(printed["stderr"]))


class Fixture(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="graded-cli-")
        self.root = pathlib.Path(self.temp.name).resolve()

    def tearDown(self):
        self.temp.cleanup()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def run_cli(self, *arguments, cwd=None):
        # The assertions read plain text, so the tool must choose its colouring
        # from the piped stderr alone; CI runners export CLICOLOR_FORCE=1.
        return subprocess.run([CLI, *arguments], capture_output=True, text=True, timeout=PATIENCE, env=PLAIN, cwd=cwd)

    def copy_library_theories(self, *names):
        library = pathlib.Path(__file__).resolve().parents[2] / "src" / "mathematics"
        copied = set()

        def copy_theory(name):
            if name in copied:
                return
            copied.add(name)
            relative = pathlib.Path(*name.split(".")).with_suffix(".grd")
            text = (library / relative).read_text()
            self.write(str(relative), text)
            for imported in re.findall(r"(?m)^\s*(?:open\s+)?import\s+([\w.]+)", text):
                copy_theory(imported)

        for name in ("Prelude.Prelude", *names):
            copy_theory(name)

    def native_compiler(self, target):
        # Native clients use the compiler that the target's compatibility
        # profile accepts, so a host compiler below its minimum fails here.
        profile = self.write("native-compilers.toml", "version = 1\ntheories = ['Unused']\nroots = ['Unused.root']\n"
                             "[targets.ml]\nprofile = 'ocaml-5.5-v1'\n[targets.rs]\nprofile = 'rust-2024-v1'\n")
        report = self.root / f"native-compiler-{target}.json"
        variable = {"ml": "GRADED_OCAMLC", "rs": "GRADED_RUSTC"}[target]
        override = ["--compiler", os.environ[variable]] if variable in os.environ else []
        run = self.run_cli("export", "toolchain", "--profile", str(profile), "--target", target,
                           *override, "--json", str(report))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        probe = json.loads(report.read_text())["toolchains"][0]["observation"]
        self.assertTrue(probe["probeUsable"], probe)
        return probe["invocation"]


class StyleTests(Fixture):
    def test_library_theory_must_be_exported_by_its_directory_owner(self):
        self.write("Prelude/Prelude.grd", "/// The prelude.\ntheory Prelude.Prelude where\n")
        self.write("Standard.grd", "/// The library.\ntheory Standard where\n\nimport A.A public\n")
        owner = "/// A directory.\ntheory A.A where\n\nimport A.Leaf public\n"
        self.write("A/A.grd", owner)
        self.write("A/Leaf.grd", "/// A theory.\ntheory A.Leaf where\n")
        other = self.write("A/Other.grd", "/// Another theory.\ntheory A.Other where\n")
        run = self.run_cli("style", str(other))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn(f"{self.root}: A.A: missing public import A.Other", run.stderr)
        self.write("A/A.grd", owner + "import A.Other public\n")
        run = self.run_cli("style", str(other))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_fix_rewrites_layout_and_reports_what_needs_judgement(self):
        source = self.write("Fixed.grd", """/// A theory.
theory Fixed where
/// A fact.
lemma value:
  fixes p : prop
    assumes p
    shows p
  using assms by auto
lemma other: shows ⊤ by truth
""")
        run = self.run_cli("style", "--fix", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual(source.read_text(), """/// A theory.
theory Fixed where

/// A fact.
lemma value:
    fixes p : prop
  assumes p
    shows p
  using assms by auto

lemma other: shows ⊤ by truth
""")
        self.assertEqual(run.stderr.strip().splitlines(),
                         [f"{source}:11: the declaration is missing documentation"])

    def test_qed_with_finishing_method_alignment(self):
        source = self.write("QedMethods.grd", """/// A theory.
theory QedMethods where

/// A fact.
lemma value:
  shows ⊤
proof -
qed truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace("qed truth", "qed\n  truth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace("qed truth", "  qed\n  truth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("qed is not aligned with its proof", run.stderr)
        source.write_text(original.replace("qed truth", "qed\ntruth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)
        source.write_text("""/// A theory.
theory QedMethods where

/// A fact.
lemma value:
  shows ⊤
proof -
  have ⊤
  proof -
  qed
    truth
  then show ?thesis
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        nested = source.read_text()
        source.write_text(nested.replace("  qed\n    truth", "  qed truth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(nested)
        source.write_text(source.read_text().replace("  qed\n    truth", "    qed\n    truth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("qed is not aligned with its proof", run.stderr)

    def test_method_and_fact_group_header_continuations(self):
        source = self.write("NamedHeaders.grd", """/// A theory.
theory NamedHeaders where

/// A method.
method
  finish = truth

/// A fact.
lemma helper: shows ⊤ by finish

/// A collection.
lemmas
  collection = helper
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for before, after in [
            ("method\n  finish", "method\nfinish"),
            ("lemmas\n  collection", "lemmas\ncollection"),
        ]:
            source.write_text(original.replace(before, after))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("a continuation is not indented", run.stderr)

    def test_interpretation_header_continuations(self):
        source = self.write("InterpretationHeaders.grd", """/// A theory.
theory InterpretationHeaders where

/// A locale.
locale Local =
    fixes p : prop
  assumes p

/// An interpretation.
interpretation
  I: Local (⊤)
by truth

/// An outer locale.
locale Outer =
    fixes p : prop
  assumes h: p
where
  /// A sublocale.
  sublocale
    Inner: Local p
  using h by assumption
end
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for before, after in [
            ("interpretation\n  I:", "interpretation\nI:"),
            ("  sublocale\n    Inner:", "  sublocale\n  Inner:"),
        ]:
            source.write_text(original.replace(before, after))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("a continuation is not indented", run.stderr)

    def test_locale_clause_right_alignment(self):
        source = self.write("LocaleAlignment.grd", """/// A theory.
theory LocaleAlignment where

/// A locale.
locale Local =
    fixes x : prop
      and y : bool
  assumes x
      and y = y
where
end
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace("    fixes x", "  fixes x"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a locale clause is not right-aligned", run.stderr)
        source.write_text(original.replace("      and y = y", "    and y = y"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a locale clause is not right-aligned", run.stderr)

    def test_locale_clause_groups_and_assumptions(self):
        source = self.write("LocaleGroups.grd", """/// A theory.
theory LocaleGroups where

/// A locale.
locale Local =
    fixes x y : prop
  assumes x
      and y
where
end
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace("fixes x y : prop", "fixes x : prop and y : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("fixed groups share a clause line", run.stderr)
        self.assertIn("consecutive fixed groups have the same type", run.stderr)
        source.write_text(original.replace("assumes x\n      and y", "assumes x and y"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("assumptions share a clause line", run.stderr)
        source.write_text(original.replace("assumes x\n      and y", "assumes x and\n          y"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("assumptions share a clause line", run.stderr)

    def test_scope_header_continuations(self):
        source = self.write("ScopeHeaders.grd", """/// A theory.
theory ScopeHeaders where

/// A locale.
locale
  Local =
  fixes x : prop
where
end

context
  Local where
end
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for before, after in [
            ("locale\n  Local", "locale\nLocal"),
            ("context\n  Local", "context\nLocal"),
        ]:
            source.write_text(original.replace(before, after))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("a continuation is not indented", run.stderr)
        source.write_text("""/// A theory.
theory ScopeHeaders where

/// A fact.
lemma helper: shows ⊤ by truth

/// A bundle.
bundle Useful where
  declare helper [intro]
end

context includes
  Useful where
end

namespace
  Nested where
end
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for before, after in [
            ("includes\n  Useful", "includes\nUseful"),
            ("namespace\n  Nested", "namespace\nNested"),
        ]:
            source.write_text(original.replace(before, after))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("a continuation is not indented", run.stderr)

    def test_multiline_lemma_header_indentation(self):
        source = self.write("HeaderLines.grd", """/// A theory.
theory HeaderLines where

/// A fact.
lemma
  value:
  shows ⊤
by truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  value:", "value:"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)

    def test_theorem_obtained_facts_are_separate(self):
        source = self.write("ObtainedFacts.grd", """/// A theory.
theory ObtainedFacts where

/// A witness.
lemma witness:
  obtains x where x = ⊤
      and x = ⊤
using that by blast
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("x = ⊤\n      and x", "x = ⊤ and x"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("obtained facts share a clause line", run.stderr)
        source.write_text("""/// A theory.
theory ObtainedFacts where

/// A witness.
lemma witness:
  obtains x y : prop where x = ⊤
using that by blast
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("x y : prop", "x : prop and y : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("fixed groups share a clause line", run.stderr)
        self.assertIn("consecutive fixed groups have the same type", run.stderr)

    def test_obtains_alternatives_with_bar_notation(self):
        source = self.write("BarAlternatives.grd", '''/// A theory.
theory BarAlternatives where

/// An identity used to exercise paired bar notation.
def boxed : prop → prop where boxed p = p

/// Paired bars.
notation boxed_bars : "|" p:0 "|" at 1001 = boxed p

/// Choose a branch and witnesses.
lemma witness:
  assumes either: p ∨ q
  obtains (first) where |p|
        | (second) y z : prop where q
using either first second by (auto simp: boxed.def)
''')
        original = source.read_text()
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace("y z : prop", "y : prop\n      and z : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive fixed groups have the same type", run.stderr)
        source.write_text(original.replace("where q", "where q and q"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("obtained facts share a clause line", run.stderr)
        source.write_text(original.replace("where q", "where q and\n          q"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("obtained facts share a clause line", run.stderr)
        source.write_text(original.replace("y z : prop", "y : prop and z : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("fixed groups share a clause line", run.stderr)
        self.assertIn("consecutive fixed groups have the same type", run.stderr)
        source.write_text(original.replace("where |p|", "where |p| and |p|"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("obtained facts share a clause line", run.stderr)
        source.write_text(original.replace("y z : prop", "y : prop\n      and z : prop → prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace("using either first second by (auto simp: boxed.def)", "by truth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("proof.failed", run.stderr)

    def test_inferred_local_parameter_groups_are_separate(self):
        source = self.write("InferredGroups.grd", """/// A theory.
theory InferredGroups where

/// A fact.
lemma value:
  shows ⊤
proof -
  obtain x
     and y : prop where x = ⊤
    by auto
  have p ⇒ p for p
             and q : bool
    by iprover
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for before, after in [
            ("obtain x\n     and y", "obtain x and y"),
            ("for p\n             and q", "for p and q"),
        ]:
            source.write_text(original.replace(before, after))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("local fixed groups share a clause line", run.stderr)

    def test_wrapped_statement_clauses_remain_separate(self):
        source = self.write("WrappedClauses.grd", """/// A theory.
theory WrappedClauses where

/// A fact.
lemma value:
  assumes p ∧
    q
      and r
    shows p
using assms by iprover
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("    q\n      and r", "    q and r"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("assumptions share a clause line", run.stderr)
        source.write_text("""/// A theory.
theory WrappedClauses where

/// A fact.
lemma value:
  fixes f : prop →
    prop
    and q : bool
  shows f ⊤ = f ⊤
by simp
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("    prop\n    and q", "    prop and q"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("fixed groups share a clause line", run.stderr)

    def test_wrapped_fixed_types_still_need_grouping(self):
        source = self.write("WrappedTypes.grd", """/// A theory.
theory WrappedTypes where

/// A fact.
lemma value:
  fixes p :
    prop
    and q :
      bool
  shows p = p
by simp
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("      bool", "      prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive fixed groups have the same type", run.stderr)
        source.write_text(source.read_text().replace("p :\n    prop\n    and q :\n      prop", "p q :\n    prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_obtained_facts_and_local_parameter_groups(self):
        source = self.write("LocalClaims.grd", """/// A theory.
theory LocalClaims where

/// A fact.
lemma value:
  shows ⊤
proof -
  obtain x where x = ⊤
             and x = ⊤
    by auto
  have p ⇒ p for p : prop
             and q : bool
    by iprover
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace("x = ⊤\n             and x", "x = ⊤ and x"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local obtained facts share a clause line", run.stderr)
        source.write_text(original.replace("x = ⊤\n             and x", "x = ⊤ and\n                 x"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local obtained facts share a clause line", run.stderr)
        source.write_text(original.replace("p : prop\n             and q : bool", "p : prop and q : bool"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local fixed groups share a clause line", run.stderr)
        source.write_text(original.replace("and q : bool", "and q : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive local fixed groups have the same type", run.stderr)
        source.write_text(original.replace("have p ⇒ p", "have p ⊤ ⇒ p ⊤")
                          .replace("p : prop\n             and q : bool", "p : prop → prop\n             and q : prop  → prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive local fixed groups have the same type", run.stderr)
        source.write_text(source.read_text().replace("prop  → prop", "prop /* same type */ → prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive local fixed groups have the same type", run.stderr)
        source.write_text(original.replace("p : prop\n             and q : bool", "p q : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text("""/// A theory.
theory LocalClaims where

/// A fact.
lemma value:
  shows ⊤
proof -
  obtain x y : prop where x = ⊤
    by auto
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("x y : prop", "x : prop and y : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local fixed groups share a clause line", run.stderr)
        self.assertIn("consecutive local fixed groups have the same type", run.stderr)

    def test_public_imports_belong_to_directory_umbrellas(self):
        self.write("Alpha.grd", "/// A theory.\ntheory Alpha where\n")
        ordinary = self.write("Subject/Sample.grd", """/// A theory.
theory Subject.Sample where

import Alpha
""")
        run = self.run_cli("style", "--root", str(self.root), str(ordinary))
        self.assertEqual(run.returncode, 0, run.stderr)
        ordinary.write_text(ordinary.read_text().replace("import Alpha", "import Alpha public"))
        run = self.run_cli("style", "--root", str(self.root), str(ordinary))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a public import occurs outside a directory umbrella", run.stderr)
        # From its text alone a root-level theory may be the root's umbrella or
        # a standalone theory, so style judges neither; the library wiring
        # audit checks the library root.
        root_level = self.write("Root.grd", """/// A theory.
theory Root where

import Alpha public
""")
        run = self.run_cli("style", "--root", str(self.root), str(root_level))
        self.assertEqual(run.returncode, 0, run.stderr)
        root_level.write_text(root_level.read_text().replace(" public", ""))
        run = self.run_cli("style", "--root", str(self.root), str(root_level))
        self.assertEqual(run.returncode, 0, run.stderr)
        owner = self.write("Subject/Subject.grd", """/// A subject umbrella.
theory Subject.Subject where

import Alpha public
""")
        run = self.run_cli("style", "--root", str(self.root), str(owner))
        self.assertEqual(run.returncode, 0, run.stderr)
        owner.write_text(owner.read_text().replace(" public", ""))
        run = self.run_cli("style", "--root", str(self.root), str(owner))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a directory umbrella has a private import", run.stderr)
        owner.write_text(owner.read_text().replace("import Alpha", "import Alpha public") +
                         "\n/// An additional fact.\nlemma value: shows ⊤ by truth\n")
        run = self.run_cli("style", "--root", str(self.root), str(owner))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a directory umbrella contains a non-import command", run.stderr)

    def test_instance_definitions_have_blank_separation(self):
        source = self.write("InstanceSpacing.grd", """/// A theory.
theory InstanceSpacing where

#[allow(missing_documentation)]
class double α where
  first : α → α,
  second : α → α

#[allow(missing_documentation)]
instance double prop where
  def first : prop → prop where
    first p = p

  def second : prop → prop where
    second p = p
by truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("    first p = p\n\n", "    first p = p\n"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("not separated from the preceding element by a blank line", run.stderr)

    def test_prelude_import_requires_an_alias(self):
        self.write("Prelude/Unit.grd", "/// The unit theory.\ntheory Prelude.Unit where\n")
        source = self.write("Sample.grd", """/// A theory.
theory Sample where

import Prelude.Unit as U
""")
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace(" as U", ""))
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a prelude theory is imported without an alias", run.stderr)
        source.write_text("""/// A theory.
theory Sample where

import Prelude.Unit
import Prelude.Unit as U
""")
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("duplicate import Prelude.Unit", run.stderr)
        internal = self.write("Prelude/Other.grd", """/// Another prelude theory.
theory Prelude.Other where

import Prelude.Unit
""")
        run = self.run_cli("style", "--root", str(self.root), str(internal))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_single_method_proof_wrapper(self):
        source = self.write("ShortProof.grd", """/// A theory.
theory ShortProof where

/// A fact.
lemma value:
  shows ⊤
by truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text("""/// A theory.
theory ShortProof where

/// A single colour, of any intensity.
data colour =
  /// Its sole colour.
  Red nat

/// A fact.
lemma value:
  fixes b : colour
  shows b = b
proof (cases b)
  show ?thesis
    by simp
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original)
        source.write_text(source.read_text().replace("by truth\n", "proof -\n  show ?thesis\n    by truth\nqed\n"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a one-method proof is wrapped in a redundant proof block", run.stderr)
        source.write_text(source.read_text().replace("  show ?thesis\n    by truth",
                                                   "  have h: ⊤\n    by truth\n  show ?thesis\n    using h by assumption"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)

        source.write_text("""/// A theory.
theory ShortProof where

/// A fact.
lemma value:
  shows ⊤
proof -
  have h: ⊤
  proof -
    show ?thesis
      by truth
  qed
  then show ?thesis
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a one-method proof is wrapped in a redundant proof block", run.stderr)

    def test_field_separator_finishes_the_preceding_line(self):
        source = self.write("FieldCommas.grd", """/// A theory.
theory FieldCommas where

/// A pair.
structure pair =
  /// First field.
  x : prop,
  /// Second field.
  y : prop
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("x : prop,", "x : prop\n  ,"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a field separator comma does not finish the preceding field line", run.stderr)
        source.write_text("""/// A theory.
theory FieldCommas where

#[allow(missing_documentation)]
structure pair =
  x : prop, y : prop
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a field separator comma does not finish the preceding field line", run.stderr)
        source.write_text("""/// A theory.
theory FieldCommas where

/// An infinite stream.
codata stream α where
  /// The current entry.
  head : α,
  /// The remaining entries.
  tail : stream α
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("head : α,", "head : α\n  ,"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a field separator comma does not finish the preceding field line", run.stderr)

    def test_apply_step_indentation(self):
        source = self.write("ApplyLines.grd", """/// A theory.
theory ApplyLines where

/// A fact.
lemma value:
  shows ⊤
proof -
  have ⊤
    by truth
  apply truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  apply truth", "apply truth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a proof step is not indented", run.stderr)

    def test_case_name_continuation_indentation(self):
        source = self.write("CaseLines.grd", """/// A theory.
theory CaseLines where

/// A colour.
data colour =
  /// The first colour.
  Red |
  /// The second colour, of any intensity.
  Blue nat

/// A fact.
lemma value:
  fixes b : colour
  shows b = b
proof (cases b)
  case
    Red
  then show ?case
    by simp
next
  case Blue
  then show ?case
    by (simp add: Blue)
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("    Red\n", "Red\n"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)
        source.write_text(source.read_text().replace("Red\n  then", "    Red\n  then")
                          .replace("proof (cases b)", "proof\n  (cases b)"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  (cases b)", "(cases b)"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)

    def test_documentation_exemption_occupies_its_own_line(self):
        source = self.write("PragmaLines.grd", """#[allow(missing_documentation)]
theory PragmaLines where

#[allow(missing_documentation)]
data colour =
  #[allow(missing_documentation)]
  Red nat

#[allow(missing_documentation)]
lemma value: shows ⊤ by truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace(
            "  #[allow(missing_documentation)]\n  Red",
            "  #[allow(missing_documentation)] /* outer /* nested */ comment */\n  Red"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace(
            "  #[allow(missing_documentation)]\n  Red",
            "  /* comment */ #[allow(missing_documentation)]\n  Red"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace(
            "  #[allow(missing_documentation)]\n  Red",
            "  /* comment begins\n   */ #[allow(missing_documentation)]\n  Red"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace(
            "  #[allow(missing_documentation)]\n  Red",
            "  Red | /* comment */ #[allow(missing_documentation)] Blue"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a documentation exemption is not on its own line", run.stderr)
        source.write_text(original.replace(
            "  #[allow(missing_documentation)]\n  Red",
            "  #[allow(missing_documentation)] /* comment */ Red"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a documentation exemption is not on its own line", run.stderr)
        for before, after in [
            ("#[allow(missing_documentation)]\ntheory", "#[allow(missing_documentation)] theory"),
            ("#[allow(missing_documentation)]\nlemma", "#[allow(missing_documentation)] lemma"),
            ("  #[allow(missing_documentation)]\n  Red", "  #[allow(missing_documentation)] Red"),
        ]:
            source.write_text(original.replace(before, after))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("a documentation exemption is not on its own line", run.stderr)

    def test_multiline_theory_header_spacing(self):
        self.write("Alpha.grd", "/// A theory.\ntheory Alpha where\n")
        source = self.write("Sample.grd", """/// A theory.
theory
  Sample where

import Alpha
""")
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace("theory\n  Sample where", "theory Sample\nwhere"))
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace("  Sample where", "Sample where"))
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)
        source.write_text(original)
        source.write_text(source.read_text().replace("Sample where\n\n", "Sample where\n"))
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("the theory header is not followed by a blank line", run.stderr)
        source.write_text("/// A theory.\ntheory Sample where import Alpha\n\n")
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("the theory header is not followed by a blank line", run.stderr)

    def test_inline_clause_mode_continues_on_following_lines(self):
        source = self.write("InlineGroups.grd", """/// A theory.
theory InlineGroups where

/// A fact.
lemma value: fixes p : prop
    and q : bool
  shows p = p
by simp
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("q : bool", "q : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive fixed groups have the same type", run.stderr)
        source.write_text("""/// A theory.
theory InlineGroups where

/// A fact.
lemma value: assumes p
      and q
      and r
    shows p
using assms by iprover
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("      and q\n      and r", "      and q and r"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("assumptions share a clause line", run.stderr)

    def test_alignment_after_an_inline_first_clause(self):
        source = self.write("InlineAlignment.grd", """/// A theory.
theory InlineAlignment where

/// A fact.
lemma value: assumes p
      and q
    shows p
using assms by iprover
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("      and q\n    shows p", "    and q\n  shows p"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a statement clause is not right-aligned", run.stderr)

    def test_empty_documentation_is_not_useful_documentation(self):
        source = self.write("EmptyDocs.grd", """/// A theory.
theory EmptyDocs where

/// A type.
data colour =
  /// Its only values.
  Red nat

/// A fact.
lemma value: shows ⊤ by truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for documented in ["/// A theory.", "/// A type.", "/// Its only values.", "/// A fact."]:
            source.write_text(original.replace(documented, "///"))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("documentation is empty", run.stderr)
        source.write_text(original.replace("/// A fact.", "/// #100theorems:25"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("documentation is empty", run.stderr)
        source.write_text(original.replace("/// A fact.", "/// # A heading."))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace("/// A fact.", "/// A fact.\n///\n/// #100theorems:25"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(original.replace("/// A fact.", "/// ```text\n/// #100theorems:25\n/// ```"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_let_bindings_belong_in_assumptions_not_conclusions(self):
        source = self.write("LetStyle.grd", """/// A theory.
theory LetStyle where

/// A local definition.
def let_in : α → (α → β) → β where
  let_in value body = body value

/// A local binding.
notation let_binding : "let" binder x over body "=" value:0 "in" body:0 at 0 = let_in value (λx. body)

/// An effectful binding.
notation let_effect : "let" binder x over body "←" value:0 "in" body:0 at 0 = let_in value (λx. body)

/// A fact.
lemma value:
  assumes h: z = (let p = ⊤ in p)
    shows z
using h
by (simp add: let_in.def)
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace(
            "  assumes h: z = (let p = ⊤ in p)\n    shows z\nusing h",
            "  shows (let p = ⊤ in p)"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a theorem conclusion contains a let binding", run.stderr)
        source.write_text(source.read_text().replace("let p = ⊤ in p", "let p ← ⊤ in p"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_imports_are_grouped_on_separate_lines(self):
        self.write("Alpha.grd", "/// A theory.\ntheory Alpha where\n")
        self.write("Beta.grd", "/// A theory.\ntheory Beta where\n")
        self.write("Zulu.grd", "/// A theory.\ntheory Zulu where\n")
        source = self.write("Sample.grd", """/// A theory.
theory Sample where

import Alpha
import Beta
""")
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for replacement, message in [
            ("import Alpha\n\nimport Beta", "imports are separated by a blank line"),
            ("import Alpha import Beta", "imports share a line"),
            ("import Zulu\nimport Alpha", "imports are not alphabetized by theory name"),
            ("import\nAlpha\nimport Beta", "an import spans multiple lines"),
            ("open\nimport Alpha\nimport Beta", "an import spans multiple lines"),
            ("import Alpha as\n  A\nimport Beta", "an import spans multiple lines"),
        ]:
            source.write_text(original.replace("import Alpha\nimport Beta", replacement))
            run = self.run_cli("style", "--root", str(self.root), str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn(message, run.stderr)
        source.write_text("""/// A theory.
theory Sample where

import Alpha

namespace Local where
  /// A local fact.
  lemma value: shows ⊤ by truth
end

open import Sample.Local
""")
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("import Alpha", "import Zulu"))
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_plain_import_is_separated_from_an_exempt_declaration(self):
        self.write("Alpha.grd", "/// A theory.\ntheory Alpha where\n")
        source = self.write("Sample.grd", """/// A theory.
theory Sample where

import Alpha

#[allow(missing_documentation)]
lemma value: shows ⊤ by truth
""")
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("import Alpha\n\n", "import Alpha\n"))
        run = self.run_cli("style", "--root", str(self.root), str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("not separated from the imports by a blank line", run.stderr)

    def test_documentation_and_nested_indentation(self):
        good = self.write("Good.grd", """/// A theory.
 theory Good where
""".replace(" theory", "theory") + """
/// A fact.
lemma value:
  shows ⊤
proof
  have ⊤
    by truth
  then show ?thesis
    by truth
qed
""")
        bad = self.write("Bad.grd", """theory Bad where

lemma value:
  shows ⊤
proof
    show ?thesis
    by truth
qed
""")
        clean = self.run_cli("style", str(good))
        self.assertEqual(clean.returncode, 0, clean.stderr)
        run = self.run_cli("style", str(good), str(bad))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn(f"{bad}:1: the theory is missing documentation", run.stderr)
        self.assertIn(f"{bad}:3: the declaration is missing documentation", run.stderr)
        self.assertIn(f"{bad}:6: a proof step is not indented", run.stderr)
        self.assertIn(f"{bad}:7: a justification is not indented", run.stderr)
        self.assertNotIn(str(good), run.stderr)

    def test_scope_exemption_and_nested_proof(self):
        source = self.write("Scoped.grd", """/// A theory.
theory Scoped where

#[allow(missing_documentation)]
namespace Bounds where
  lemma value:
    shows ⊤
  proof
    have ⊤
    proof
      show ⊤
        by truth
    qed
    then show ?thesis
      by truth
  qed
end
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("      show ⊤", "    show ⊤"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a proof step is not indented", run.stderr)
        text = source.read_text().replace("    show ⊤", "      show ⊤")
        source.write_text(text.replace("  lemma value:", "lemma value:"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a declaration is not indented two spaces inside its scope", run.stderr)

    def test_local_fix_and_assume_alignment(self):
        source = self.write("Alignment.grd", """/// A theory.
theory Alignment where

/// A fact.
lemma value:
  shows ⊤
proof
  {
       fix x : prop
    assume x
    have x
      by assumption
  }
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("       fix", "    fix"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local fix or assumption is not right-aligned", run.stderr)
        text = source.read_text().replace("    fix x : prop", "       fix x : prop\n       fix y : prop")
        source.write_text(text)
        run = self.run_cli("style", str(source))
        self.assertIn("repeat fix in a local parameter or assumption group", run.stderr)
        text = text.replace("       fix y : prop\n", "").replace("    assume x", "    assume x\n    assume x")
        source.write_text(text)
        run = self.run_cli("style", str(source))
        self.assertIn("repeat assume in a local parameter or assumption group", run.stderr)

    def test_local_assumptions_have_separate_lines(self):
        source = self.write("LocalAssumptions.grd", """/// A theory.
theory LocalAssumptions where

/// A fact.
lemma value:
  shows ⊤
proof
  {
       fix x y : prop
    assume first: x
       and second: y
    have x ∧ y
      using first second by iprover
  }
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("assume first: x\n       and second: y", "assume first: x and second: y"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local assumptions share a clause line", run.stderr)
        source.write_text(source.read_text().replace("assume first: x and second: y", "assume first: x and\n           second: y"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local assumptions share a clause line", run.stderr)

    def test_local_fixed_parameters_share_their_type_group(self):
        source = self.write("LocalGroups.grd", """/// A theory.
theory LocalGroups where

/// A fact.
lemma value:
  shows ⊤
proof
  {
    fix x y : prop
    have x ⇒ x
      by iprover
  }
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("    fix x y : prop", "    fix x : prop\n    and y : prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive local fixed groups have the same type", run.stderr)
        source.write_text(source.read_text().replace("and y : prop", "and y : prop → prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("fix x : prop\n    and y : prop → prop", "fix x : prop and y : prop → prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local fixed groups share a clause line", run.stderr)
        source.write_text(source.read_text().replace("and y : prop → prop", "and y :\n      prop → prop"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local fixed groups share a clause line", run.stderr)

    def test_existing_text_rules_are_applied(self):
        cases = {
            "blank": ("/// A theory.\ntheory T where\n\n\n", "more than one blank line"),
            "order": ("/// A theory.\ntheory T where\n\nimport Z\nimport A\n", "imports are not alphabetized"),
            "tactic": ("/// A theory.\ntheory T where\n\n/// A fact.\nlemma a: shows ⊤ by (simp)\n", "argument-less tactic"),
            "clause": ("/// A theory.\ntheory T where\n\n/// A fact.\nlemma a:\n    fixes p : prop\n  shows p ⇒ p\nby simp\n", "statement clause is not right-aligned"),
            "step": ("/// A theory.\ntheory T where\n\n/// A fact.\nlemma a:\n  shows ⊤\nproof\n  show ⊤ by simp\nqed\n", "a step and its justification share a line"),
            "docs": ("/// A theory.\ntheory T where\n\n/// First.\nlemma a: shows ⊤ by simp\n/// Second.\nlemma b: shows ⊤ by simp\n", "documentation is not preceded by a blank line"),
            "header": ("/// A theory.\ntheory T where\n/// A fact.\nlemma a: shows ⊤ by simp\n", "theory header is not followed by a blank line"),
            "heading": ("/// A theory.\ntheory T where\n\nsection \"Title\"\n", "heading is quoted"),
        }
        for name, (text, diagnostic) in cases.items():
            with self.subTest(name=name):
                path = self.write(name + ".grd", text)
                run = self.run_cli("style", str(path))
                self.assertEqual(run.returncode, 1, run.stderr)
                self.assertIn(diagnostic, run.stderr)

    def test_documented_field_named_by_a_keyword_needs_no_blank_line(self):
        path = self.write("Field.grd", "/// A theory.\ntheory Field where\n\n/// A state.\nstructure division = Division\n"
                          "  /// The count.\n  quotient : prop,\n  /// The rest.\n  remainder : prop\n")
        run = self.run_cli("style", str(path))
        self.assertNotIn("documentation is not preceded by a blank line", run.stderr)

    def test_fix_grouping_and_assumption_layout(self):
        source = self.write("Clauses.grd", """/// Clauses.
theory Clauses where

/// The assumptions are sufficient.
lemma value:
    fixes p q : prop
  assumes p
      and q
    shows p
using assms by iprover
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  assumes p\n      and q", "  assumes p and\n          q"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("assumptions share a clause line", run.stderr)
        source.write_text(source.read_text().replace("  assumes p and\n          q", "  assumes p\n      and q"))
        source.write_text(source.read_text().replace("    fixes p q : prop", "    fixes p : prop\n      and q : prop")
                          .replace("  assumes p\n      and q", "  assumes p and q"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("consecutive fixed groups have the same type", run.stderr)
        self.assertIn("assumptions share a clause line", run.stderr)
        source.write_text(source.read_text().replace("    fixes p : prop\n      and q : prop", "    fixes p : prop and q : prop"))
        run = self.run_cli("style", str(source))
        self.assertIn("fixed groups share a clause line", run.stderr)

    def test_inline_statement_clause_layout(self):
        source = self.write("Inline.grd", """/// A theory.
theory Inline where

/// Reflexivity of a conjunction.
lemma value: fixes p q : prop shows (p ∧ q) ⇔ (p ∧ q) by simp
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("fixes p q : prop", "fixes p : prop and q : prop"))
        run = self.run_cli("style", str(source))
        self.assertIn("fixed groups share a clause line", run.stderr)
        self.assertNotIn("assumptions share a clause line", run.stderr)
        source.write_text(source.read_text().replace("fixes p : prop and q : prop shows (p ∧ q) ⇔ (p ∧ q)", "assumes p and q shows p using assms"))
        run = self.run_cli("style", str(source))
        self.assertIn("assumptions share a clause line", run.stderr)
        self.assertNotIn("fixed groups share a clause line", run.stderr)
        source.write_text(source.read_text().replace("assumes p and q shows p using assms", "fixes p q : prop assumes p and q shows p using assms"))
        run = self.run_cli("style", str(source))
        self.assertIn("assumptions share a clause line", run.stderr)
        self.assertNotIn("fixed groups share a clause line", run.stderr)

    def test_tactic_argument_and_finishing_parentheses(self):
        def run_for(proof):
            path = self.write("Tactics.grd", "/// A theory.\ntheory Tactics where\n\n/// A helper.\nlemma helper: shows ⊤ by truth\n\n/// A fact.\nlemma value: shows ⊤ " + proof + "\n")
            return self.run_cli("style", str(path))
        self.assertEqual(run_for("by (iprover add: helper)").returncode, 0)
        self.assertEqual(run_for("by (iprover add: helper; auto)").returncode, 0)
        self.assertIn("tactic with arguments is not parenthesised", run_for("by simp add: truth").stderr)
        self.assertIn("argument-less tactic is parenthesised", run_for("by (induct n) (auto)").stderr)
        self.assertIn("auto is followed by another tactic", run_for("by (auto; simp)").stderr)
        self.assertIn("auto is followed by another tactic", run_for("by ((auto | truth); truth)").stderr)
        self.assertIn("auto is followed by another tactic", run_for("by ((truth | auto); truth)").stderr)
        self.assertEqual(run_for("by (truth | auto)").returncode, 0)
        disjunction = self.write("Disjunction.grd", """/// A theory.
theory Disjunction where

/// A disjunction.
lemma value: shows ⊤ ∨ ⊥ by (left; truth)
""")
        run = self.run_cli("style", str(disjunction))
        self.assertEqual(run.returncode, 0, run.stderr)
        disjunction.write_text(disjunction.read_text().replace("(left; truth)", "((left); truth)"))
        run = self.run_cli("style", str(disjunction))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("an argument-less tactic is parenthesised", run.stderr)
        macro = self.write("MacroStyle.grd", """/// A theory.
theory MacroStyle where

/// A method proving truth.
method finish = truth

/// A fact.
lemma value: shows ⊤ by finish
""")
        run = self.run_cli("style", str(macro))
        self.assertEqual(run.returncode, 0, run.stderr)
        macro.write_text(macro.read_text().replace("by finish", "by (finish)"))
        run = self.run_cli("style", str(macro))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("an argument-less tactic is parenthesised", run.stderr)

    def test_member_documentation_in_checked_context(self):
        source = self.write("Members.grd", """/// Member examples.
theory Members where

/// A data type.
data choice =
  /// The first constructor.
  Left |
  /// The second constructor.
  Right nat

/// A stream.
codata stream α where
  /// The head.
  head : α,
  /// The tail.
  tail : stream α

/// A point.
structure point α =
  /// The first coordinate.
  x : α,
  /// The second coordinate.
  y : α

/// A pointed type.
class pointed α where
  /// The point.
  base : α
satisfying
  /// Reflexivity.
  reflexive: base = base,
  /// Symmetry.
  symmetric: base = base
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        text = source.read_text()
        source.write_text(text.replace("  tail : stream α", "tail : stream α"))
        run = self.run_cli("style", str(source))
        self.assertIn("a continuation is not indented", run.stderr)
        source.write_text(text.replace("  /// The tail.", " /// The tail."))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("documentation is not aligned with its declaration", run.stderr)
        for doc in ["  /// The second constructor.\n", "  /// The tail.\n",
                    "  /// The second coordinate.\n", "  /// Symmetry.\n"]:
            text = text.replace(doc, "")
        source.write_text(text)
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        for name in ["Right", "tail", "y", "symmetric"]:
            self.assertIn(f"the member {name} is missing documentation", run.stderr)
        text = text.replace("  Right", "  #[allow(missing_documentation)]\n  Right")
        source.write_text(text)
        run = self.run_cli("style", str(source))
        self.assertNotIn("the member Right is missing documentation", run.stderr)
        self.assertIn("the member tail is missing documentation", run.stderr)

    def test_instance_definitions_require_documentation(self):
        source = self.write("Instances.grd", """/// An instance example.
theory Instances where

/// An operation.
class identity_operation α where
  /// Its method.
  operation : α → α

/// The operation at propositions.
instance identity_operation prop where
  /// The identity operation.
  def operation : prop → prop where
    operation p = p
by truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace("instance identity_operation prop where",
                                           "instance\n  identity_operation prop where"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  identity_operation prop where",
                                                   "identity_operation prop where"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)
        source.write_text(original.replace("  /// The identity operation.\n  def operation",
                                           "  #[allow(missing_documentation)] def operation"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a documentation exemption is not on its own line", run.stderr)
        source.write_text(original.replace("  /// The identity operation.\n", "  ///\n"))
        run = self.run_cli("style", str(source))
        self.assertIn("documentation is empty", run.stderr)
        source.write_text(original.replace("  /// The identity operation.\n", ""))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("instance definition is missing documentation", run.stderr)
        text = source.read_text().replace("  def operation", "def operation")
        source.write_text(text)
        run = self.run_cli("style", str(source))
        self.assertIn("an instance definition is not indented", run.stderr)
        text = text.replace("def operation", "  def operation").replace("    operation p = p", "  operation p = p")
        source.write_text(text)
        run = self.run_cli("style", str(source))
        self.assertIn("a continuation is not indented", run.stderr)
        text = text.replace("  operation p = p", "    operation p = p")
        text = text.replace("  def operation", "  /// Wrongly aligned.\n  def operation")
        text = text.replace("  /// Wrongly aligned.", "/// Wrongly aligned.")
        source.write_text(text)
        run = self.run_cli("style", str(source))
        self.assertIn("documentation is not aligned with its declaration", run.stderr)

    def test_enclosing_documentation_exemption_stops_at_end(self):
        source = self.write("Exemption.grd", """/// A theory.
theory Exemption where

#[allow(missing_documentation)]
namespace Generated where
  data hidden =
    Hidden nat
end

/// An independent datatype.
data visible =
  Visible nat
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertNotIn("the member Hidden is missing documentation", run.stderr)
        self.assertIn("the member Visible is missing documentation", run.stderr)

    def test_member_parsing_uses_declared_imports(self):
        self.write("Base.grd", """/// A base theory.
theory Base where

/// A colour.
data colour =
  /// Red, of any intensity.
  Red nat
""")
        derived = self.write("Derived.grd", """/// A derived theory.
theory Derived where

open import Base

/// A coloured point.
structure point =
  /// Its colour.
  shade : colour
""")
        other = self.write("Other.grd", derived.read_text().replace("theory Derived", "theory Other"))
        run = self.run_cli("style", "--root", str(self.root), str(derived), str(other))
        self.assertEqual(run.returncode, 0, run.stderr)
        # An inferred root written through ./ and the same absolute root are
        # one workspace; both inputs use the same import closure.
        run = self.run_cli("style", "./Derived.grd", str(other), cwd=self.root)
        self.assertEqual(run.returncode, 0, run.stderr)
        nested = self.write("Nested/Top.grd", derived.read_text().replace("theory Derived", "theory Nested.Top"))
        for arguments in [("Nested/Top.grd",), ("--root", ".", "Nested/Top.grd")]:
            run = self.run_cli("style", *arguments, cwd=self.root)
            self.assertEqual(run.returncode, 0, run.stderr)
        self.assertTrue(nested.is_file())
        derived.write_text(derived.read_text().replace("  /// Its colour.\n", ""))
        run = self.run_cli("style", "--root", str(self.root), str(derived))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("the member shade is missing documentation", run.stderr)
        (self.root / "Base.grd").unlink()
        run = self.run_cli("style", "--root", str(self.root), str(derived))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("Base.grd", run.stderr)

    def test_undocumented_exempt_declarations_still_need_separation(self):
        source = self.write("Separation.grd", """/// A theory.
theory Separation where

#[allow(missing_documentation)]
namespace Exempt where
  lemma first: shows ⊤ by truth
  lemma second: shows ⊤ by truth
end
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("not separated from the preceding element by a blank line", run.stderr)
        source.write_text(source.read_text().replace("  lemma second", "\n  lemma second"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_comment_before_documentation_requires_blank_line(self):
        source = self.write("Documented.grd", """/// A theory.
theory Documented where

/// First fact.
lemma first: shows ⊤ by truth

// A comment about the next declaration.

/// Second fact.
lemma second: shows ⊤ by truth
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("// A comment about the next declaration.\n\n", "// A comment about the next declaration.\n"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("documentation is not preceded by a blank line", run.stderr)
        source.write_text(source.read_text().replace("/// Second fact.\nlemma second", "/// Second fact.\n#[allow(missing_documentation)]\nlemma second"))
        run = self.run_cli("style", str(source))
        self.assertIn("documentation is not preceded by a blank line", run.stderr)

    def test_trailing_whitespace_and_markdown_hard_breaks(self):
        source = self.write("Whitespace.grd", "/// An introduction.  \n/// A second line.\ntheory Whitespace where\n")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text("  /// Misaligned introduction.\ntheory Whitespace where\n")
        run = self.run_cli("style", str(source))
        self.assertIn("documentation is not aligned with its declaration", run.stderr)
        for suffix in [" ", "\t"]:
            source.write_text("/// An introduction." + suffix + "\ntheory Whitespace where\n")
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("trailing whitespace", run.stderr)
        source.write_text("/// An introduction.\ntheory Whitespace where\n\n\t/// A declaration.\n\tlemma a: shows ⊤ by truth\n")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a tab is used in indentation", run.stderr)

    def test_statement_and_proof_continuations(self):
        source = self.write("Continuations.grd", """/// A theory.
theory Continuations where

/// A conjunction.
lemma value:
  shows ⊤ ∧
    ⊤
proof
  have ⊤ ∧
    ⊤
    by iprover
  then show ?thesis
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  shows ⊤ ∧\n    ⊤", "  shows ⊤ ∧\n⊤"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)
        source.write_text("""/// A theory.
theory Continuations where

/// A simple argument.
lemma value:
  shows ⊤
proof
  have fact: ⊤
    by truth
  have ⊤
    using fact by assumption
  then show ?thesis
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("    using fact", "  using fact"))
        run = self.run_cli("style", str(source))
        self.assertIn("a using clause is not indented", run.stderr)

    def test_multiline_using_continuations(self):
        source = self.write("UsingLines.grd", """/// A theory.
theory UsingLines where

/// A fact.
lemma value:
  assumes h: ⊤
    shows ⊤
proof
  show ?thesis
    using
      h
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("      h\n", "h\n"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)

    def test_multiline_local_term_and_fact_continuations(self):
        source = self.write("LocalLines.grd", """/// A theory.
theory LocalLines where

/// A fact.
lemma value:
  shows ⊤
proof
  let ?P =
    ⊤
  have h: ?P
    by truth
  from
    h
  show ?thesis
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for aligned in ["    ⊤\n", "    h\n"]:
            source.write_text(original.replace(aligned, aligned.lstrip()))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("a continuation is not indented", run.stderr)

    def test_first_statement_and_method_continuations(self):
        source = self.write("FirstLines.grd", """/// A theory.
theory FirstLines where

/// A fact.
lemma value:
  shows ⊤
proof
  have
    ⊤
    by
      truth
  then show ?thesis
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for aligned in ["    ⊤\n", "      truth\n"]:
            source.write_text(original.replace(aligned, aligned.lstrip()))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("a continuation is not indented", run.stderr)

    def test_next_is_aligned_with_the_enclosing_proof(self):
        source = self.write("NextAlignment.grd", """/// A theory.
theory NextAlignment where

/// Two colours.
data colour =
  /// The red colour.
  Red |
  /// The blue colour, of any intensity.
  Blue nat

/// A reflexive fact.
lemma value:
  fixes b : colour
  shows b = b
proof (cases b)
  case Red then show ?case
    by simp
next
  case Blue then show ?case
    by (simp add: Blue)
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("\nnext\n", "\n  next\n"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("next is not aligned with its proof", run.stderr)

    def test_anonymous_scope_closing_indentation(self):
        source = self.write("Blocks.grd", """/// A theory.
theory Blocks where

/// A fact.
lemma value:
  shows ⊤
proof
  {
    have ⊤
      by truth
  }
  then show ?thesis
    by assumption
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  }\n", "}\n"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a closing brace is not aligned", run.stderr)

    def test_local_bundle_indentation(self):
        source = self.write("LocalBundle.grd", """/// A theory.
theory LocalBundle where

/// A fact.
lemma value:
  shows ⊤
proof
  have h: ⊤
    by truth
  bundle Rules where
    declare h [intro]
  end
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        for before, after, message in [
            ("    declare", "declare", "a bundle declaration is not indented"),
            ("  end\n", "end\n", "end is not aligned with its bundle"),
        ]:
            source.write_text(original.replace(before, after))
            run = self.run_cli("style", str(source))
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn(message, run.stderr)

    def test_bundle_body_and_tactic_continuations(self):
        source = self.write("BundleExample.grd", """/// A theory.
theory BundleExample where

/// A basic fact.
lemma helper: shows ⊤ by truth

/// A named proposition.
def named : prop where named = ⊤

/// Rules and notation for the fact.
bundle Useful where
  declare helper [intro]
  notation named_marker : "NamedMarker" at 1001 =
    named
end

/// A consequence.
lemma consequence:
  shows ⊤
by (iprover only:
  helper)
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        original = source.read_text()
        source.write_text(original.replace("  declare helper", "declare helper"))
        run = self.run_cli("style", str(source))
        self.assertIn("a bundle declaration is not indented", run.stderr)
        source.write_text(original.replace("    named\nend", "  named\nend"))
        run = self.run_cli("style", str(source))
        self.assertIn("a continuation is not indented", run.stderr)
        source.write_text(original.replace("\nend\n", "\n  end\n"))
        run = self.run_cli("style", str(source))
        self.assertIn("end is not aligned with its bundle", run.stderr)
        source.write_text(original.replace("  helper)", "helper)"))
        run = self.run_cli("style", str(source))
        self.assertIn("a continuation is not indented", run.stderr)

    def test_definition_body_indentation(self):
        source = self.write("Definition.grd", """/// A theory.
theory Definition where

/// Identity on propositions.
def identity : prop → prop where
  identity p = p
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("  identity p", "identity p"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a continuation is not indented", run.stderr)

    def test_multiline_step_justification_is_separate(self):
        source = self.write("Justification.grd", """/// A theory.
theory Justification where

/// A fact.
lemma value:
  shows ⊤
proof
  have
    ⊤
    by truth
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("    ⊤\n    by truth", "    ⊤ by truth"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("a step and its justification share a line", run.stderr)

    def test_local_hypotheses_have_separate_lines(self):
        source = self.write("LocalClaims.grd", """/// Local hypothetical facts.
theory LocalClaims where

/// A fact.
lemma value:
  shows ⊤
proof
  have ⊤ if ⊤
        and ⊤
    by truth
  show ?thesis
    by truth
qed
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        source.write_text(source.read_text().replace("if ⊤\n        and ⊤", "if ⊤ and ⊤"))
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("local assumptions share a clause line", run.stderr)
        source.write_text(source.read_text().replace("if ⊤ and ⊤", "if x and y for x y : prop"))
        run = self.run_cli("style", str(source))
        self.assertIn("local assumptions share a clause line", run.stderr)
        self.assertNotIn("[proof.failed]", run.stderr)

    def test_nested_comment_does_not_contain_proof_steps(self):
        source = self.write("Nested.grd", """/// A theory.
theory Nested where

/* Outer comment
   /* Nested comment


lemma misleading:
  shows ⊤
  have a by (simp)
   */
*/
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_multiline_string_is_not_a_statement(self):
        source = self.write("Quoted.grd", """/// A theory.
theory Quoted where

/// The proposition named by the notation.
def named : prop where named = ⊤

/// A notation with a multiline literal.
notation multiline : "first
lemma false:
shows misleading by (simp)
last" at 1001 = named
""")
        run = self.run_cli("style", str(source))
        # Multiline notation literals are lexically valid but the notation
        # package rejects whitespace; that must not invent style violations.
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("notation.invalid", run.stderr)
        self.assertNotIn("statement clause is not right-aligned", run.stderr)
        self.assertNotIn("step and its justification share a line", run.stderr)
        self.assertNotIn("argument-less tactic is parenthesised", run.stderr)

    def test_import_words_in_comments_do_not_form_imports(self):
        source = self.write("Comments.grd", """/// Comments.
theory Comments where

/*
import Z
import A
*/
""")
        run = self.run_cli("style", str(source))
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertNotIn("imports are not alphabetized", run.stderr)

    def test_invalid_inputs_and_help(self):
        malformed = self.write("Broken.grd", "theory Broken where\nlemma missing:\n")
        run = self.run_cli("style", str(malformed), str(self.root / "Missing.grd"))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("cannot parse theory", run.stderr)
        self.assertIn("Missing.grd", run.stderr)
        invalid = self.root / "Invalid.grd"
        invalid.write_bytes(b"\xff")
        run = self.run_cli("style", str(invalid), str(malformed))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("Invalid.grd", run.stderr)
        self.assertIn("cannot parse theory", run.stderr)
        self.assertEqual(self.run_cli("style").returncode, 2)
        self.assertEqual(self.run_cli("style", "--unknown").returncode, 2)
        help_result = self.run_cli("style", "--help")
        self.assertEqual(help_result.returncode, 0)
        self.assertIn("graded_cli style [--fix] [--root DIRECTORY]", help_result.stdout)

class CheckTests(Fixture):
    def test_a_successful_check_summarises_its_closure(self):
        self.write("Base.grd", "theory Base where\nlemma base: shows ⊤ by (truth)\n")
        self.write("Top.grd", "theory Top where\nimport Base\nlemma top: shows ⊤ by (exact Base.base)\n")
        run = self.run_cli("check", "--root", str(self.root), "Top")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout, "Checked Top: 2 theories checked, with 2 theorem results.\n")
        self.assertIn("checking Base.grd", run.stderr)

    def test_every_independent_failure_is_reported(self):
        self.write("A.grd", "theory A where\nlemma a: shows ⊥ by (truth)\n")
        self.write("B.grd", "theory B where\nlemma b: shows ⊥ by (truth)\n")
        self.write("C.grd", "theory C where\nimport A\n")
        self.write("D.grd", "theory D where\nlemma d: shows ⊤ by (truth)\n")
        self.write("Root.grd", "theory Root where\nimport B\nimport C\nimport D\n")
        run = self.run_cli("check", "--root", str(self.root), "Root")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual(run.stdout, "")
        self.assertIn("--> A.grd:2:", run.stderr)
        self.assertIn("--> B.grd:2:", run.stderr)
        self.assertIn("not checked C.grd, since it imports A.grd, which failed", run.stderr)
        self.assertIn("not checked Root.grd, since it imports A.grd, which failed", run.stderr)
        self.assertIn("graded_cli: 2 theories failed and 2 theories not checked; "
                      "Root: 1 theory checked, with 1 theorem result\n", run.stderr)

    def test_several_theories_are_checked_together(self):
        self.write("Base.grd", "theory Base where\nlemma base: shows ⊤ by (truth)\n")
        self.write("Left.grd", "theory Left where\nimport Base\n")
        self.write("Right.grd", "theory Right where\nimport Base\nlemma right: shows ⊤ by (truth)\n")
        run = self.run_cli("check", "--root", str(self.root), "Left", "Right")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout, "Checked Left, Right: 3 theories checked, with 2 theorem results.\n")
        self.assertEqual(run.stderr.count("checking Base.grd"), 1, run.stderr)
        # The theory the names are loaded through is not shown.
        self.assertNotIn("CommandLineRoots", run.stderr + run.stdout)

    def test_the_root_defaults_to_the_current_directory(self):
        self.write("Here.grd", "theory Here where\nlemma here: shows ⊤ by (truth)\n")
        run = self.run_cli("check", "Here", cwd=self.root)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout, "Checked Here: 1 theory checked, with 1 theorem result.\n")

    def test_a_missing_import_rejects_the_check(self):
        self.write("Root.grd", "theory Root where\nimport Missing\n")
        run = self.run_cli("check", "--root", str(self.root), "Root")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("error[import.source]", run.stderr)

    def test_the_usage_synopsis(self):
        # The one place the synopses are pinned in full; other usage errors
        # check only that one follows their reason. Each is its command's own.
        run = self.run_cli("check", "--root", str(self.root))
        self.assertEqual(run.returncode, 2, run.stderr)
        self.assertEqual(run.stderr.splitlines(), [
            "graded_cli: check requires at least one theory name",
            "usage: graded_cli check [--root DIRECTORY] [--jobs N] [--ml-sdk DIRECTORY] [--ocamlc PROGRAM] "
            "[--ml-timeout SECONDS] [--require-documentation] [--format text|json] [--trace[=spans|events]] [--profile] "
            "[--lemma NAME | --lemma-basename NAME | --at THEORY.NAME:LINE] [--json FILE] [--trace-nodes N] "
            "[--live SECONDS] [--timeout SECONDS] THEORY.NAME..."])
        run = self.run_cli("html", "--root", str(self.root), "Top")
        self.assertEqual(run.stderr.splitlines(), [
            "graded_cli: html requires --output DIRECTORY",
            "usage: graded_cli html [--root DIRECTORY] --output DIRECTORY [--publication-output DIRECTORY] [--jobs N] "
            "[--render-jobs N] [--tikz-jobs N] [--require-documentation] [--validate-library] THEORY.NAME..."])
        run = self.run_cli("audit", "--root", str(self.root))
        self.assertEqual(run.stderr.splitlines()[1],
                         "usage: graded_cli audit premises|context|imports|tags [--root DIRECTORY] [--jobs N] "
                         "[--against LIST.tsv] THEORY.NAME...")
        run = self.run_cli()
        self.assertEqual(run.stderr.splitlines(), [
            "graded_cli: a command is required: check, html, book, publish, audit, style, export, "
            "evidence, sat or smtlib",
            "usage: graded_cli check|html|book|publish|audit|style|export|evidence|sat|smtlib "
            "[OPTION...], "
            "and graded_cli COMMAND --help for a command's options"])

    def test_sat_writes_only_refutations_and_preserves_existing_files(self):
        cnf = self.write("problem.cnf", "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
        proof = self.root / "proof.lrat"
        limited = self.run_cli("sat", "--steps", "1", "--lrat", str(proof), str(cnf))
        self.assertEqual((limited.returncode, limited.stdout), (0, "s UNKNOWN\n"), limited.stderr)
        self.assertFalse(proof.exists())
        solved = self.run_cli("sat", "--lrat", str(proof), str(cnf))
        self.assertEqual((solved.returncode, solved.stdout), (0, "s UNSATISFIABLE\n"), solved.stderr)
        self.assertRegex(proof.read_text(), r"(?m)^\d+ 0 .+ 0$")
        original = cnf.read_bytes()
        refused = self.run_cli("sat", "--lrat", str(cnf), str(cnf))
        self.assertEqual(refused.returncode, 1)
        self.assertEqual(cnf.read_bytes(), original)

    def test_each_command_lists_only_its_own_options(self):
        for command, own, others in [
                ("check", ["--lemma-basename", "--require-documentation", "--format", "--trace[=LEVEL]"], ["--output", "--against"]),
                ("html", ["--output", "--render-jobs", "--tikz-jobs", "--require-documentation", "--validate-library"],
                 ["--trace[=LEVEL]", "--lemma", "--against"]),
                ("audit", ["--against"], ["--output", "--trace[=LEVEL]", "--require-documentation"]),
                ("export", ["--profile", "--json", "--events"], ["--against", "--trace[=LEVEL]", "--require-documentation"]),
                ("evidence", ["--check", "--kernel", "--evaluate", "--steps"], ["--profile", "--against", "--trace[=LEVEL]"])]:
            with self.subTest(command=command):
                run = self.run_cli(command, "--help")
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertTrue(run.stdout.startswith("usage: graded_cli " + command + " "), run.stdout)
                for option in ["--root", "--jobs", "--version"] + own:
                    self.assertIn("  " + option + " ", run.stdout)
                for option in others:
                    self.assertNotIn("  " + option + " ", run.stdout)

    def test_the_version_names_the_build(self):
        run = self.run_cli("--version")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertRegex(run.stdout, r"^graded_cli, build [0-9a-f]+\n$")
        self.assertEqual(self.run_cli("check", "--version").stdout, run.stdout)

    def test_an_invalid_name_states_the_naming_rule(self):
        run = self.run_cli("check", "--root", str(self.root), "demo")
        self.assertEqual(run.returncode, 2, run.stderr)
        self.assertEqual(run.stderr.splitlines()[0],
                         'graded_cli: invalid theory name "demo": a theory name is one or more dot-separated '
                         "components, each beginning with an uppercase letter, such as Example or Example.Theory")
        self.assertTrue(run.stderr.splitlines()[1].startswith("usage: graded_cli "))

    def test_usage_errors_exit_2(self):
        for arguments, reason in [
                (["check", "--root", str(self.root), "--unknown", "A"], "unknown option"),
                (["frobnicate", "--root", str(self.root)], "unknown command"),
                (["chekc", "--profile", "--root", str(self.root), "A"], 'unknown command "chekc"'),
                (["--root", str(self.root), "check", "A"], "the command check comes first"),
                (["audit", "premises", "--root", str(self.root)], "audit takes a mode"),
                (["html", "--root", str(self.root), "--output", str(self.root / "site")], "html requires at least one theory name"),
                (["check", "--root", str(self.root), "--jobs", "0", "A"], "--jobs must be positive")]:
            with self.subTest(arguments=arguments):
                run = self.run_cli(*arguments)
                self.assertEqual(run.returncode, 2, run.stderr)
                self.assertIn(reason, run.stderr)
                self.assertIn("usage: graded_cli", run.stderr)


class ReportTests(Fixture):
    def check(self, *arguments):
        return self.run_cli("check", "--root", str(self.root), *arguments)

    def test_a_failure_is_located_in_its_source(self):
        self.write("C.grd", "theory C where\nlemma x: shows ⊥ by truth\n\n")
        run = self.check("C")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("checking C.grd\n", run.stderr)
        self.assertIn("--> C.grd:2:21", run.stderr)
        self.assertIn("2 | lemma x: shows ⊥ by truth", run.stderr)
        self.assertIn("^", run.stderr)
        self.assertIn("error[proof.failed]: truth: the goal is not ⊤", run.stderr)

    def test_a_machine_readable_report_lists_every_diagnostic_and_what_was_not_checked(self):
        self.write("A.grd", "theory A where\nlemma a: shows ⊥ by (truth)\n")
        self.write("B.grd", "theory B where\nimport A\n")
        self.write("D.grd", "theory D where\ndef plus : prop → prop → prop where plus p q = (p ∨ q)\n")
        run = self.check("--format", "json", "B")
        self.assertEqual(run.returncode, 1, run.stderr)
        report = json.loads(run.stdout)
        self.assertEqual(report["format"], 1)
        self.assertEqual((report["theories"], report["exitStatus"], report["checked"]), (["B"], 1, 0))
        [failure] = report["diagnostics"]
        self.assertEqual((failure["file"], failure["code"], failure["severity"]), ("A.grd", "proof.failed", 1))
        self.assertEqual(failure["range"]["start"], {"line": 1, "character": 20})
        self.assertEqual(report["notChecked"], [{"file": "B.grd", "importFailed": "A.grd"}])
        # Nothing but the document is on standard output, and no text report is on standard error.
        self.assertNotIn("-->", run.stderr)
        run = self.check("--format", "json", "D")
        self.assertEqual(run.returncode, 0, run.stderr)
        report = json.loads(run.stdout)
        self.assertEqual((report["checked"], report["exitStatus"], report["notChecked"]), (1, 0, []))
        [hint] = report["diagnostics"]
        self.assertEqual((hint["file"], hint["code"], hint["severity"]), ("D.grd", "syntax.redundant_parentheses", 4))
        run = self.check("--format", "json", "--require-documentation", "D")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual(json.loads(run.stdout)["exitStatus"], 1)
        self.assertIn("documentation.missing", {each["code"] for each in json.loads(run.stdout)["diagnostics"]})

    def test_a_format_is_one_of_those_offered_and_leaves_the_traces_their_own_reports(self):
        self.write("A.grd", "theory A where\n")
        run = self.check("--format", "yaml", "A")
        self.assertEqual(run.returncode, 2, run.stderr)
        self.assertIn('--format takes text or json, not "yaml"', run.stderr)
        run = self.check("--format", "json", "--profile", "A")
        self.assertEqual(run.returncode, 2, run.stderr)
        self.assertIn("--format json cannot be combined with --trace", run.stderr)
        self.assertEqual(self.check("--format", "text", "A").stdout, "Checked A: 1 theory checked.\n")

    def test_no_color_disables_colour_only_when_it_is_not_empty(self):
        self.write("C.grd", "theory C where\nlemma x: shows ⊥ by truth\n\n")
        def check(**environment):
            return subprocess.run([CLI, "check", "--root", str(self.root), "C"], capture_output=True, text=True, timeout=PATIENCE,
                                  env={**PLAIN, **environment})
        self.assertIn("\x1b[", check(CLICOLOR_FORCE="1").stderr)
        self.assertNotIn("\x1b[", check(CLICOLOR_FORCE="1", NO_COLOR="1").stderr)
        # A variable set to nothing is not set.
        self.assertIn("\x1b[", check(CLICOLOR_FORCE="1", NO_COLOR="").stderr)

    def test_documentation_is_required_only_on_request(self):
        self.write("B.grd", "theory B where\nlemma x: shows ⊤ by truth\n\n")
        run = self.check("--require-documentation", "B")
        self.assertEqual(run.returncode, 1, run.stderr)
        # The theory and its lemma are both named.
        self.assertEqual(run.stderr.count("[documentation.missing]"), 2, run.stderr)
        self.assertEqual(self.check("B").returncode, 0)
        self.write("B.grd", "/// B.\ntheory B where\n/// X.\nlemma x: shows ⊤ by truth\n\n")
        run = self.check("--require-documentation", "B")
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_invalid_utf8_names_the_file_and_byte(self):
        (self.root / "B.grd").write_bytes("theory B where\nlemma x: shows ⊤ by truth ".encode() + b"\xff\n\n")
        run = self.check("B")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("B.grd: invalid UTF-8 at byte 43 (line 2, byte column 29)", run.stderr)
        self.assertIn("error[import.source]:", run.stderr)
        self.assertIn("--> theory:///B:1:1", run.stderr)

    def test_a_lone_failure_says_nothing_of_counts_of_nothing(self):
        self.write("Lone.grd", "theory Lone where\nlemma lone: shows ⊥ by (truth)\n")
        run = self.check("Lone")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertTrue(run.stderr.endswith("\ngraded_cli: 1 theory failed\n"), run.stderr)
        self.write("Plain.grd", "theory Plain where\n")
        run = self.check("Plain")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout, "Checked Plain: 1 theory checked.\n")

    def test_embedded_ocaml_without_its_sdk_names_the_option(self):
        self.write("Tiny.grd", "theory Tiny where\nML Tiny : { val answer : int } = { let answer = 42 }\n")
        missing = self.root / "no-sdk"
        run = self.check("--ml-sdk", str(missing), "Tiny")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("error[extension.compile]: the embedded-OCaml SDK is missing: " + str(missing), run.stderr)
        self.assertIn("--ml-sdk _build/default/src", run.stderr)

    def test_an_extension_closing_its_standard_input_leaves_the_protocol_intact(self):
        # A worker's protocol has private descriptors and its standard input
        # is /dev/null, so closing it costs the method nothing: the check
        # fails only by the method's own failure.
        self.write("D.grd", """theory D where import Foundation
ML Closing : { val close : Extension.method_ } = {
  let close connection _goal =
    Unix.close Unix.stdin;
    ignore (Kernel.make_type_variable connection "a");
    failwith "unreachable"
}
method closing = Closing.close
lemma x: shows ⊤ by closing

""")
        run = self.check("D")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("error[proof.failed]: unreachable\n  --> D.grd:9:21\n", run.stderr)
        self.assertNotIn("[extension.execution]", run.stderr)


class FlagTests(Fixture):
    def test_theory_images_record_a_miss_then_load_an_unchanged_import(self):
        self.write("Recorded.grd", "/// A recording fixture.\ntheory Recorded where\n/// Identity is reflexive.\nlemma identity: shows (λx:prop. x) = (λx:prop. x) by refl\n")
        self.write("Consumer.grd", "/// An importer.\ntheory Consumer where\nimport Recorded\n/// Identity again.\nlemma again: shows (λx:prop. x) = (λx:prop. x) by (rule Recorded.identity)\n")
        directory = self.root / "recorded-cache"
        run = self.run_cli("check", "--root", str(self.root), "--jobs", "1", "--artefacts", "cache",
                           "--artefact-cache", str(directory), "Consumer")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("theory images: 0 theories installed whole (0 failed), 0 with proofs from images, 0 partly, 2 from source; 0 hits, 2 misses", run.stderr)
        self.assertIn("2 images written", run.stderr)
        self.assertEqual(len(list((directory / "images").glob("*.gri"))), 2)
        run = self.run_cli("check", "--root", str(self.root), "--jobs", "1", "--artefacts", "cache",
                           "--artefact-cache", str(directory), "Consumer")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        # The import is installed from its image; the requested root runs its own proofs.
        self.assertIn("theory images: 1 theories installed whole (0 failed), 0 with proofs from images, 0 partly, 1 from source; 2 hits, 0 misses", run.stderr)
        self.assertIn("0 obligations from images, 0 refused, 0 missing; 0 images written", run.stderr)
        run = self.run_cli("check", "--root", str(self.root), "--artefacts", "verify",
                           "--artefact-cache", str(directory), "Consumer")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        # Verification reads no image: both theories run their authored proofs.
        self.assertIn("theory images (verify: none read): 0 theories installed whole (0 failed), 0 with proofs from images, 0 partly, 2 from source", run.stderr)
        self.assertIn("0 obligations from images", run.stderr)
        verified = self.root / "verified-cache"
        run = self.run_cli("check", "--root", str(self.root), "--artefacts", "verify",
                           "--artefact-cache", str(verified), "Consumer")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("2 images written", run.stderr)
        self.assertEqual(len(list((verified / "images").glob("*.gri"))), 2)
        unopened = self.root / "cold-record-cache"
        run = self.run_cli("check", "--root", str(self.root), "--artefacts", "cache", "--cold",
                           "--artefact-cache", str(unopened), "Consumer")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertNotIn("theory images", run.stderr)
        self.assertFalse(unopened.exists())

    def test_a_changed_import_is_checked_from_source_and_its_image_rewritten(self):
        self.write("Recorded.grd", "/// A recording fixture.\ntheory Recorded where\n/// Identity is reflexive.\nlemma identity: shows (λx:prop. x) = (λx:prop. x) by refl\n")
        self.write("Consumer.grd", "/// An importer.\ntheory Consumer where\nimport Recorded\n")
        directory = self.root / "cache"
        arguments = ("check", "--root", str(self.root), "--jobs", "1", "--artefacts", "cache",
                     "--artefact-cache", str(directory), "Consumer")
        self.assertEqual(self.run_cli(*arguments).returncode, 0)
        self.write("Recorded.grd", "/// A recording fixture.\ntheory Recorded where\n/// Identity is reflexive.\nlemma identity: shows (λx:prop. x) = (λx:prop. x) by refl\n/// Truth.\nlemma truthful: shows ⊤ by truth\n")
        run = self.run_cli(*arguments)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("0 theories installed whole (0 failed), 0 with proofs from images, 0 partly, 2 from source; 0 hits, 2 misses", run.stderr)
        self.assertIn("2 images written", run.stderr)
        self.write("Recorded.grd", "/// A recording fixture.\ntheory Recorded where\n/// False.\nlemma identity: shows ⊥ by truth\n")
        run = self.run_cli(*arguments)
        # No image of the old text can rescue the failing proof.
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertNotIn("1 obligations from images", run.stderr)

    def test_optional_artefacts_and_forced_cold_reporting(self):
        self.write("Cached.grd", "/// A source fixture.\ntheory Cached where\n/// A primitive result.\nlemma identity: shows (λx:prop. x) = (λx:prop. x) by refl\n")
        directory = self.root / "cache"
        run = self.run_cli("check", "--root", str(self.root), "--jobs", "1", "--artefacts", "cache",
                           "--artefact-cache", str(directory), "Cached")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("1 images written", run.stderr)
        self.assertEqual((directory / "images").stat().st_mode & 0o777, 0o700)
        unopened = self.root / "unopened"
        for mode in ("verify", "off"):
            run = self.run_cli("check", "--root", str(self.root), "--cold", "--artefacts", mode,
                               "--artefact-cache", str(unopened), "Cached")
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertNotIn("theory images", run.stderr)
            self.assertFalse(unopened.exists())

    def test_options_of_another_command_are_usage_errors(self):
        self.write("Small.grd", "theory Small where\n")
        output = str(self.root / "site")
        for arguments, reason in [
                (["check", "--output", output, "Small"], "--output applies only to html"),
                (["check", "--render-jobs", "1", "Small"], "--render-jobs applies only to html"),
                (["audit", "premises", "--tikz-jobs", "1", "Small"], "--tikz-jobs applies only to html"),
                (["html", "--output", output, "--trace", "Small"], "--trace applies only to check"),
                (["html", "--output", output, "--timeout", "5", "Small"], "--timeout applies only to check"),
                (["audit", "premises", "--require-documentation", "Small"], "--require-documentation applies only to check and html"),
                (["html", "--output", output, "--lemma", "Small.x", "Small"], "--lemma applies only to check"),
                (["html", "--output", output, "--lemma-basename", "x", "Small"], "--lemma-basename applies only to check"),
                (["audit", "premises", "--profile", "Small"], "--profile applies only to check"),
                (["audit", "imports", "--output", output, "Small"], "--output applies only to html"),
                (["audit", "premises", "--against", "List.tsv", "Small"], "--against applies only to audit tags"),
                (["check", "--against", "List.tsv", "Small"], "--against applies only to audit tags")]:
            with self.subTest(arguments=arguments):
                run = self.run_cli(arguments[0], "--root", str(self.root), *arguments[1:])
                self.assertEqual(run.returncode, 2, run.stderr)
                self.assertIn(reason, run.stderr)


class AuditTests(Fixture):
    def test_premises_imports_and_context(self):
        self.write("Helper.grd", "theory Helper where\nlemma helper: shows ⊤ by (truth)\n")
        self.write("Audited.grd", "theory Audited where\nimport Helper\n"
                   "lemma unused: fixes a : prop assumes h: a shows ⊤ by (truth)\n")
        for mode, finding in [("premises", "Audited:3: unused: assumption h is not needed\n"),
                              ("imports", "Audited:2: import Helper is not needed\n"),
                              ("context", "")]:
            with self.subTest(mode=mode):
                run = self.run_cli("audit", mode, "--root", str(self.root), "Audited")
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout, finding)
        run = self.run_cli("audit", "assumptions", "--root", str(self.root), "Audited")
        self.assertEqual(run.returncode, 2, run.stderr)

    def test_a_prelude_import_is_questioned_like_any_other(self):
        self.write("Prelude/Prelude.grd", "theory Prelude.Prelude where\nimport Prelude.Basic public\n"
                   "import Prelude.Other public\n")
        self.write("Prelude/Basic.grd", "theory Prelude.Basic where\nlemma basic: shows ⊤ by (truth)\n")
        self.write("Prelude/Other.grd", "theory Prelude.Other where\nlemma other: shows ⊤ by (truth)\n")
        self.write("Audited.grd", "theory Audited where\nimport Prelude.Basic\nimport Prelude.Other as O\n"
                   "lemma again: shows ⊤ by (rule O.other)\n")
        run = self.run_cli("audit", "imports", "--root", str(self.root), "Audited")
        self.assertEqual(run.returncode, 0, run.stderr)
        # The prelude already supplies the plain import; the alias is used.
        self.assertEqual(run.stdout, "Audited:2: import Prelude.Basic is not needed\n")

    def test_an_audit_installs_the_imports_it_does_not_audit(self):
        self.write("Helper.grd", "theory Helper where\nlemma helper: shows ⊤ by (truth)\n")
        self.write("Shown.grd", "theory Shown where\nimport Helper\nlemma shown: fixes a : prop assumes h: a shows ⊤ by (truth)\n")
        self.write("Audited.grd", "theory Audited where\nimport Shown public\n"
                   "lemma unused: fixes a : prop assumes h: a shows ⊤ by (truth)\n")
        arguments = ("audit", "premises", "--root", str(self.root), "--jobs", "1", "--artefacts", "cache",
                     "--artefact-cache", str(self.root / "cache"), "Audited")
        self.assertEqual(self.run_cli(*arguments).returncode, 0)
        run = self.run_cli(*arguments)
        self.assertEqual(run.returncode, 0, run.stderr)
        # Helper is only context; the re-exported Shown is audited command by command.
        self.assertIn("1 theories installed whole (0 failed), 1 with proofs from images", run.stderr)
        self.assertEqual(run.stdout, "Audited:3: unused: assumption h is not needed\n"
                                     "Shown:3: shown: assumption h is not needed\n")

    def test_a_constraint_stronger_than_its_proof_needs_is_found(self):
        self.write("Weakened.grd", "\n".join([
            "theory Weakened where",
            "class combination α where",
            "  combine : α → α → α",
            "class combination α ⇒ associative α where",
            "  satisfying",
            "    assoc: combine (combine x y) z = combine x (combine y z)",
            "class associative α ⇒ commutative α where",
            "  satisfying",
            "    comm: combine x y = combine y x",
            "lemma regrouped:",
            "  fixes α : {commutative}",
            "    and x y z : α",
            "  shows combine (combine x y) z = combine x (combine y z)",
            "by (simp add: associative.assoc)",
            "lemma swapped:",
            "  fixes α : {commutative}",
            "    and x y : α",
            "  shows combine x y = combine y x",
            "by (simp add: commutative.comm)",
            ""]))
        run = self.run_cli("audit", "context", "--root", str(self.root), "Weakened")
        self.assertEqual(run.returncode, 0, run.stderr)
        # The commutative law is needed by the second lemma only.
        self.assertEqual(run.stdout, "Weakened:10: regrouped: constraint commutative could be associative\n")

    def test_lemmas_in_locale_and_context_blocks_are_audited(self):
        self.write("Located.grd", "\n".join([
            "theory Located where",
            "class combination α where",
            "  combine : α → α → α",
            "class combination α ⇒ associative α where",
            "  satisfying",
            "    assoc: combine (combine x y) z = combine x (combine y z)",
            "class associative α ⇒ commutative α where",
            "  satisfying",
            "    comm: combine x y = combine y x",
            "locale Pointed =",
            "    fixes p : prop",
            "  assumes held: p",
            "where",
            "  lemma inside:",
            "    fixes α : {commutative}",
            "      and x y z : α",
            "    assumes extra: p",
            "    shows combine (combine x y) z = combine x (combine y z)",
            "  by (simp add: associative.assoc)",
            "end",
            "context Pointed where",
            "  lemma again:",
            "    fixes α : {commutative}",
            "      and x y z : α",
            "    assumes extra: p",
            "    shows combine (combine x y) z = combine x (combine y z)",
            "  by (simp add: associative.assoc)",
            "end",
            ""]))
        for mode, finding in [("premises", "assumption extra is not needed"),
                              ("context", "constraint commutative could be associative")]:
            run = self.run_cli("audit", mode, "--root", str(self.root), "Located")
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout, f"Located:14: inside: {finding}\nLocated:22: again: {finding}\n", mode)


class TagAuditTests(Fixture):
    REGISTRY = ("## Tags\n\n| Tag | List | Title | Key | Link |\n| --- | --- | --- | --- | --- |\n"
                "| `1000theorems` | 1000+ | 1000+ theorems | wikidata | https://example.org/all |\n")

    def theory(self, *tags):
        lemmas = "".join("\n/// Lemma {0}.\n///\n/// #{1}\nlemma l{0}: shows ⊤ by (truth)\n".format(index, tag)
                         for index, tag in enumerate(tags))
        self.write("README.md", self.REGISTRY)
        self.write("Tagged.grd", "theory Tagged where\n" + lemmas)

    def audit(self, *arguments):
        return self.run_cli("audit", "tags", "--root", str(self.root), *arguments, "Tagged")

    def test_a_tag_of_an_unregistered_set_fails(self):
        self.theory("1000theorems:Q1", "nolist:3")
        run = self.audit()
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("1 declarations tagged 1000theorems\n", run.stdout)
        self.assertIn("Tagged:8: fact Tagged.l1: #nolist:3 is of a set the documentation registry does not register\n", run.stdout)

    def test_a_key_the_list_lacks_fails_and_a_coverage_gap_does_not(self):
        listing = self.write("List.tsv", "Q1\t03\tLogic\tOne\nQ2\t05\tCombinatorics\tTwo\n")
        self.theory("1000theorems:Q1", "1000theorems:Q99")
        run = self.audit("--against", str(listing))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("#1000theorems:Q99 is not an entry of the list\n", run.stdout)
        self.assertIn("Combinatorics: 1 of 1 entries untagged\n  Q2 05 Two\n", run.stdout)
        self.assertIn("1 of 2 entries tagged\n", run.stdout)
        self.theory("1000theorems:Q1")
        run = self.audit("--against", str(listing))
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("1 of 2 entries tagged\n", run.stdout)

    def test_a_malformed_row_of_the_list_is_refused(self):
        listing = self.write("List.tsv", "Q1\t03\tLogic\tOne\nQ2 and nothing more\n")
        self.theory("1000theorems:Q1")
        run = self.audit("--against", str(listing))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("List.tsv:2: a row of the list has", run.stderr)


class TracingTests(Fixture):
    def test_each_tracing_option_runs(self):
        self.write("Traced.grd", "theory Traced where\nlemma traced: shows p ∧ q ⇒ q ∧ p by (auto)\n")
        report = self.root / "trace.json"
        for options in [["--profile"], ["--trace"], ["--trace=spans"], ["--trace=events"],
                        ["--lemma", "Traced.traced"], ["--lemma-basename", "traced"], ["--at", "Traced:2"],
                        ["--json", str(report)],
                        ["--profile", "--trace-nodes", "50"], ["--live", "600"], ["--timeout", "600"]]:
            with self.subTest(options=options):
                run = self.run_cli("check", "--root", str(self.root), *options, "Traced")
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertIn("Checked Traced", run.stdout)
        self.assertTrue(report.read_text().startswith("["))
        for options, reason in [(["--trace=all"], "--trace takes spans or events"),
                                (["--at", "Traced"], "--at takes THEORY.NAME:LINE"),
                                (["--trace-nodes", "0"], "--trace-nodes must be positive"),
                                (["--timeout", "0"], "--timeout must be positive and finite"),
                                (["--lemma", "Traced.traced", "--at", "Traced:2"], "give only one"),
                                (["--lemma", "Traced.traced", "--lemma-basename", "traced"], "give only one")]:
            with self.subTest(options=options):
                run = self.run_cli("check", "--root", str(self.root), *options, "Traced")
                self.assertEqual(run.returncode, 2, run.stderr)
                self.assertIn(reason, run.stderr)


    def traced(self, *options):
        run = self.run_cli("check", "--root", str(self.root), "--trace=spans", *options, "Left", "Right")
        traced = sorted(line.split(":")[0] for line in run.stdout.splitlines() if line.startswith("declaration "))
        # A selection that matches nothing fails the run, saying so.
        if traced:
            self.assertEqual(run.returncode, 0, run.stderr)
        else:
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertIn("graded_cli: no declaration matched the trace selection\n", run.stderr)
        return traced

    def test_a_lemma_is_selected_by_its_full_name_or_its_basename(self):
        self.write("Left.grd", "theory Left where\nlemma same: shows p ∧ q ⇒ q ∧ p by (auto)\n"
                   "lemma other: shows p ∨ q ⇒ q ∨ p by (auto)\n")
        self.write("Right.grd", "theory Right where\nlemma same: shows p ⇒ p ∨ q by (auto)\n")
        self.assertEqual(self.traced("--lemma", "Left.same"), ["declaration same (Left"])
        self.assertEqual(self.traced("--lemma", "Right.same"), ["declaration same (Right"])
        self.assertEqual(self.traced("--lemma", "Left.other"), ["declaration other (Left"])
        # A basename is not a full name, and selects in every theory named.
        self.assertEqual(self.traced("--lemma", "same"), [])
        self.assertEqual(self.traced("--lemma-basename", "same"),
                         ["declaration same (Left", "declaration same (Right"])
        self.assertEqual(self.traced("--lemma-basename", "Left.same"), [])


class BookTests(Fixture):
    def book(self, text="# Book\n"):
        self.write("book.json", json.dumps({"title": "Book", "chapters": [{"title": "Home", "file": "README.md"}]}))
        self.write("README.md", text)
        return self.root / "output"

    def test_book_renders_prose_without_theory_loading(self):
        output = self.book()
        self.write("Broken.grd", "this is deliberately not a theory")
        result = self.run_cli("book", "--root", str(self.root), "--output", str(output))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("rendered 1 book page", result.stderr)
        self.assertNotIn("checking", result.stderr)
        self.assertTrue((output / "index.html").is_file())

    def test_book_rejects_inert_theory_options(self):
        result = self.run_cli("book", "--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        for option in ("--jobs", "--ml-sdk", "--ocamlc", "--ml-timeout"):
            self.assertNotIn(option, result.stdout)
            refused = self.run_cli("book", option, "2")
            self.assertEqual(refused.returncode, 2, refused.stderr)
        self.assertIn("--memory-limit", result.stdout)

    def test_book_respects_its_memory_budget(self):
        output = self.book("# Book\n" + "word " * 200000)
        result = self.run_cli("book", "--root", str(self.root), "--output", str(output), "--memory-limit", "1")
        self.assertEqual(result.returncode, 4, result.stderr)
        self.assertIn("live heap data is", result.stderr)
        self.assertNotIn("internal error", result.stderr)
        self.assertFalse(output.exists())

    def test_book_reports_invalid_manifest_and_missing_figures_as_input_errors(self):
        output = self.book()
        self.write("book.json", "{broken")
        invalid = self.run_cli("book", "--root", str(self.root), "--output", str(output))
        self.assertEqual(invalid.returncode, 1, invalid.stderr)
        self.assertNotIn("internal error", invalid.stderr)
        self.book("# Book\n\n```interactive A board\nassets/diagrams/missing.js\n```\n")
        missing = self.run_cli("book", "--root", str(self.root), "--output", str(output))
        self.assertEqual(missing.returncode, 1, missing.stderr)
        self.assertIn("documentation.asset", missing.stderr)
        self.assertNotIn("internal error", missing.stderr)


class SiteFixture(Fixture):
    def run_cli(self, *arguments, cwd=None):
        # A site's pages are kept in the user's cache, which each test keeps to itself.
        return subprocess.run([CLI, *arguments], capture_output=True, text=True, timeout=PATIENCE,
                              env=dict(PLAIN, XDG_CACHE_HOME=str(self.root / "user-cache")), cwd=cwd)


class SiteTests(SiteFixture):
    def test_html_reuses_the_pages_of_unchanged_theories_unless_cold(self):
        self.write("Lower.grd", "/// Below.\ntheory Lower where\n/// A fact.\nlemma lower: shows ⊤ by truth\n")
        self.write("Upper.grd", "/// Above.\ntheory Upper where\nimport Lower\n/// Another.\n"
                   "lemma upper: shows ⊤ by (rule Lower.lower)\n")
        def site(name, *options):
            output = self.root / name
            run = self.run_cli("html", "--root", str(self.root), "--output", str(output), *options, "Upper")
            self.assertEqual(run.returncode, 0, run.stderr)
            return run.stderr, {str(path.relative_to(output)): path.read_bytes() for path in output.rglob("*") if path.is_file()}
        first, written = site("first")
        self.assertIn("reused the pages of 0 theories and wrote those of 2", first)
        second, reused = site("second")
        self.assertIn("reused the pages of 2 theories and wrote those of 0", second)
        self.assertEqual(reused, written)
        cache = self.root / "user-cache" / "graded" / "pages"
        self.assertEqual(oct(cache.stat().st_mode & 0o777), oct(0o700))
        self.assertEqual(len(list(cache.glob("*.page"))), 2)
        cold, _ = site("cold", "--cold")
        self.assertNotIn("reused the pages", cold)
        # A changed import is written again with its importer.
        self.write("Lower.grd", "/// Below, anew.\ntheory Lower where\n/// A fact.\nlemma lower: shows ⊤ by truth\n")
        changed, _ = site("changed")
        self.assertIn("reused the pages of 0 theories and wrote those of 2", changed)
        # A cache that others may write is refused before anything is checked.
        cache.chmod(0o777)
        output = self.root / "refused"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Upper")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn(str(cache) + ": the cache of written pages is writable by other users", run.stderr)
        self.assertNotIn("checking ", run.stderr)
        self.assertFalse(output.exists())

    def test_html_reuses_root_and_import_images_without_changing_the_published_site(self):
        text = ("/// Actual source and documentation remain authoritative.\ntheory Recorded where\n"
                "/// Reflexive identity.\nlemma identity: shows (λx:prop. x) = (λx:prop. x) by refl\n"
                "/// An authored structured proof retains its actual local fact link.\n"
                "lemma chain: shows (λx:prop. x) = (λx:prop. x)\nproof -\n"
                "  have earlier: (λx:prop. x) = (λx:prop. x) by (rule identity)\n"
                "  show ?thesis by (exact earlier)\nqed\n")
        # The published root imports a theory that later installs from its
        # image, with documentation references, a locale reopened, a
        # definition and occurrences of each, all shown on its page.
        self.write("Base.grd", "/// A base theory.\ntheory Base where\n/// Truth holds.\nlemma truthful: shows ⊤ by truth\n"
                   "/// A guarded proposition.\nlocale Guarded = fixes p : prop assumes holds: p where\n"
                   "  /// What it guards, as [truthful] is true.\n  lemma guarded: shows p by (exact holds)\nend\n"
                   "context Guarded where\n  /// Again, inside the reopened locale.\n"
                   "  lemma again: shows p by (rule guarded)\nend\n"
                   "/// The identity on propositions, as [same] names it.\ndef same : prop → prop where same x = x\n"
                   "/// It computes.\nlemma same_truth: shows same ⊤ = ⊤ by (simp add: same.def)\n")
        text = text.replace("theory Recorded where\n", "theory Recorded where\nimport Base\n", 1)
        self.write("Recorded.grd", text)
        cache = self.root / "proof-cache"
        outputs = {}
        reports = {}
        for mode in ("cache", "off", "cache", "cache"):
            output = self.root / ("site-" + str(len(outputs)))
            result = self.run_cli("html", "--root", str(self.root), "--jobs", "2", "--output", str(output),
                                  "--artefacts", mode, "--artefact-cache", str(cache), "Recorded")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("theory search steps", result.stderr)
            self.assertNotIn("validating library", result.stderr)
            outputs[str(output)] = {str(path.relative_to(output)): path.read_bytes()
                                    for path in output.rglob("*") if path.is_file()}
            reports[mode] = result.stderr
        sites = list(outputs.values())
        self.assertTrue(sites[0])
        for site in sites[1:]:
            self.assertEqual(set(site), set(sites[0]))
            for name in site:
                self.assertEqual(site[name], sites[0][name], name)
        # The requested root and its import both install whole on a warm run.
        self.assertRegex(reports["cache"], r"theory images: 2 theories installed whole \(0 failed\), .*\b0 from source;")
        self.assertIn("with 0 theory search steps", reports["cache"])
        self.assertIn("0 obligations from images, 0 refused, 0 missing", reports["cache"])
        self.assertNotIn("theory images", reports["off"])
        # A changed, invalid authored statement cannot be rescued by the old cache.
        self.write("Recorded.grd", text + "/// Invalid.\nlemma false_statement: shows ⊥ by truth\n")
        output = self.root / "preserved"
        output.mkdir()
        (output / "sentinel").write_text("previous publication")
        refused = self.run_cli("html", "--root", str(self.root), "--output", str(output),
                               "--artefacts", "cache", "--artefact-cache", str(cache), "Recorded")
        self.assertEqual(refused.returncode, 1, refused.stderr)
        self.assertEqual((output / "sentinel").read_text(), "previous publication")
        self.assertNotIn("rendered", refused.stderr)

    def test_html_writes_a_site_for_a_small_root(self):
        self.write("Base.grd", "/// The base.\ntheory Base where\n/// A fact.\nlemma fact: shows ⊤ by (truth)\n")
        self.write("Top.grd", "/// The top.\ntheory Top where\nimport Base\n/// Another.\nlemma other: shows ⊤ by (exact Base.fact)\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--jobs", "2", "--render-jobs", "1",
                           "--tikz-jobs", "1", "--output", str(output), "Top")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("checking Base.grd", run.stderr)
        self.assertIn("checked Base.grd", run.stderr)
        self.assertIn("rendered", run.stderr)
        self.assertTrue((output / "index.html").exists())
        self.assertGreaterEqual(len(list(output.rglob("*.html"))), 3)

    def test_html_reports_every_failure_and_writes_nothing(self):
        self.write("Bad.grd", "theory Bad where\nlemma bad: shows ⊥ by (truth)\n")
        self.write("Worse.grd", "theory Worse where\nlemma worse: shows ⊥ by (truth)\n")
        self.write("Above.grd", "theory Above where\nimport Bad\n")
        self.write("Fine.grd", "/// Fine.\ntheory Fine where\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Above", "Worse", "Fine")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("--> Bad.grd:2:", run.stderr)
        self.assertIn("--> Worse.grd:2:", run.stderr)
        self.assertIn("not checked Above.grd, since it imports Bad.grd, which failed", run.stderr)
        self.assertIn("graded_cli: 2 theories failed and 1 theory not checked; no site was written\n", run.stderr)
        self.assertNotIn("CommandLineRoots", run.stderr)
        self.assertFalse(output.exists())

    def test_html_stops_with_a_diagnostic_at_its_memory_budget(self):
        self.write("Tight.grd", "/// Tight.\ntheory Tight where\n/// A fact.\nlemma fact: shows ⊤ by auto\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--memory-limit", "1", "--output", str(output), "Tight")
        self.assertEqual(run.returncode, 4, run.stderr)
        self.assertIn("memory budget was reached", run.stderr)
        self.assertNotIn("Fatal error", run.stderr)
        self.assertNotIn("research objects", run.stderr)
        self.assertFalse(output.exists())

    def test_html_reports_a_warning_and_validation_rejects_it(self):
        self.write("Warned.grd", "/// See [`fact@Warned.absent`].\ntheory Warned where\n/// A fact.\nlemma fact: shows ⊤ by (truth)\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Warned")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("[documentation.link]", run.stderr)
        self.assertIn("graded_cli: 1 warning\n", run.stderr)
        self.assertNotIn("validating library", run.stderr)
        self.assertTrue((output / "index.html").exists())
        strict = self.root / "strict-site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(strict),
                           "--validate-library", "Warned")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("validating library", run.stderr)
        self.assertIn("library validation:", run.stderr)
        self.assertIn("1 warnings", run.stderr)
        self.assertFalse(strict.exists())

    def test_html_names_a_missing_figure_asset_where_the_figure_is(self):
        self.write("Figure.grd", "/// A figure.\ntheory Figure where\n/// A constant with a figure.\n///\n"
                   "/// ```interactive A missing interactive figure\n/// assets/diagrams/missing.js\n/// ```\n"
                   "def pictured : prop where\n  pictured = ⊤\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Figure")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("error[documentation.asset]", run.stderr)
        self.assertIn("--> Figure.grd:5:5", run.stderr)
        self.assertNotIn("file://", run.stderr)
        self.assertFalse(output.exists())

    def test_html_needs_the_tex_toolchain_only_for_pictures_and_says_so_before_checking(self):
        # A search path with Poppler's converter and TeX's file finder, and no TeX compiler.
        tools = self.root / "tools"
        tools.mkdir()
        for program in ("pdftocairo", "kpsewhich"):
            stub = tools / program
            stub.write_text("#!/bin/sh\nexit 0\n")
            stub.chmod(0o755)
        environment = dict(PLAIN, PATH=str(tools), XDG_CACHE_HOME=str(self.root / "user-cache"))
        self.write("Plain.grd", "/// No pictures.\ntheory Plain where\n/// A fact.\nlemma fact: shows ⊤ by (truth)\n")
        self.write("Pictured.grd", "/// A picture.\ntheory Pictured where\nimport Plain\n/// A constant with a picture.\n///\n"
                   "/// ```tikz A single point\n/// \\begin{tikzpicture}\\fill (0,0) circle (1pt);\\end{tikzpicture}\n/// ```\n"
                   "def pictured : prop where\n  pictured = ⊤\n")
        output = self.root / "site"
        run = subprocess.run([CLI, "html", "--root", str(self.root), "--output", str(output), "Pictured"],
                             capture_output=True, text=True, timeout=PATIENCE, env=environment)
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("graded_cli html: Pictured.grd draws TikZ pictures, but pdflatex is not on the PATH; "
                      "no theory was checked", run.stderr)
        self.assertNotIn("checking ", run.stderr)
        self.assertFalse(output.exists())
        run = subprocess.run([CLI, "html", "--root", str(self.root), "--output", str(output), "Plain"],
                             capture_output=True, text=True, timeout=PATIENCE, env=environment)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertTrue((output / "index.html").exists())

    def test_html_requires_documentation_on_request(self):
        self.write("Plain.grd", "theory Plain where\nlemma plain: shows ⊤ by (truth)\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Plain")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertNotIn("[documentation.missing]", run.stderr)
        page = (output / "Plain.html").read_text()
        self.write("Plain.grd", "theory Plain where\nlemma plain: shows ⊤ by (truth)\nlemma again: shows ⊤ by (truth)\n")
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "--require-documentation", "Plain")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual(run.stderr.count("[documentation.missing]"), 3, run.stderr)
        self.assertIn("graded_cli: 3 declarations without documentation\n", run.stderr)
        self.assertIn(f"graded_cli html: {output} was left as it was\n", run.stderr)
        # The failed run leaves the previous site, and nothing beside it.
        self.assertEqual((output / "Plain.html").read_text(), page)
        self.assertEqual(sorted(path.name for path in self.root.iterdir() if path.name.startswith("site")), ["site"])

    def test_html_requires_each_subject_of_the_catalogue_to_be_a_directory(self):
        self.write("Shapes/Basic.grd", "/// Points.\ntheory Shapes.Basic where\n\n/// A point.\nlemma point: shows ⊤ by (truth)\n")
        self.write("Library.grd", "/// Shapes.\ntheory Library where\n\nimport Shapes.Basic public\n")
        self.write("README.md", "# Library\n\n## Shapes\n\nSubject: Shape\n\n"
                   "| Result | Fact | Grade |\n| --- | --- | --- |\n| Points | `Shapes.Basic.point` | I |\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Library")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn(f"{self.root / 'README.md'}: the area Shapes names the subject Shape, which is no directory under the theory root {self.root}\n",
                      run.stderr)
        self.assertFalse(output.exists())
        self.write("README.md", (self.root / "README.md").read_text().replace("Subject: Shape\n", "Subject: Shapes\n"))
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Library")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn('<p class="subject">Theories: <a href="subjects/Shapes.html">Shapes</a></p>',
                      (output / "index.html").read_text())

    def test_html_uses_external_catalogue_and_tag_metadata(self):
        theories = self.root / "theories"
        self.write("theories/Shapes/Basic.grd", "/// Points.\ntheory Shapes.Basic where\n\n/// A point.\n///\n/// #results:1\nlemma point: shows ⊤ by truth\n")
        self.write("theories/Library.grd", "/// Shapes.\ntheory Library where\n\nimport Shapes.Basic public\n")
        self.write("theories/README.md", "# A short library overview\n")
        metadata_text = ("# Catalogue\n\n## Shapes\n\nSubject: Shapes\n\n"
                         "| Result | Fact | Grade |\n| --- | --- | --- |\n| Points | `Shapes.Basic.point` | I |\n\n"
                         "## Tags\n\n| Tag | List | Title | Key | Link |\n| --- | --- | --- | --- | --- |\n"
                         "| `results` | Results | Notable results | ordinal | https://example.test/results |\n")
        metadata = self.write("book/catalogue.md", metadata_text)
        config = self.write("theories/documentation.json", json.dumps({"version": 1, "catalogue": "../book/catalogue.md"}))
        output = self.root / "site"
        def publish():
            return self.run_cli("html", "--root", str(theories), "--output", str(output), "Library")
        result = publish()
        self.assertEqual(result.returncode, 0, result.stderr)
        previous = (output / "index.html").read_text()
        self.assertIn('subjects/Shapes.html', previous)
        self.assertIn('Shapes.Basic.point', previous)
        self.assertTrue((output / "tags/results.html").is_file())
        self.assertIn('Shapes.Basic.point', (output / "tags/results.html").read_text())
        audited = self.run_cli("audit", "tags", "--root", str(theories), "Library")
        self.assertEqual(audited.returncode, 0, audited.stderr)
        self.assertIn("1 declarations tagged results", audited.stdout)
        metadata.write_text(metadata_text.replace(" | I |", " | C |"))
        misgraded = publish()
        self.assertEqual(misgraded.returncode, 1, misgraded.stderr)
        self.assertIn(str(metadata), misgraded.stderr)
        self.assertEqual((output / "index.html").read_text(), previous)
        metadata.write_text(metadata_text.replace("Shapes.Basic.point`", "Shapes.Basic.missing`"))
        missing_fact = publish()
        self.assertEqual(missing_fact.returncode, 1, missing_fact.stderr)
        self.assertIn("Shapes.Basic.missing", missing_fact.stderr)
        self.assertEqual((output / "index.html").read_text(), previous)
        config.write_text(json.dumps({"version": 1, "catalogue": "../book/absent.md"}))
        missing_metadata = publish()
        self.assertEqual(missing_metadata.returncode, 1, missing_metadata.stderr)
        self.assertIn("configured documentation metadata is missing", missing_metadata.stderr)
        self.assertEqual((output / "index.html").read_text(), previous)

    def test_html_counts_a_single_theory_in_the_singular(self):
        self.write("Single.grd", "/// One theory.\ntheory Single where\n\n/// A fact.\nlemma fact: shows ⊤ by (truth)\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Single")
        self.assertEqual(run.returncode, 0, run.stderr)
        front = (output / "index.html").read_text()
        self.assertIn('<p class="totals">1 theory · 1 checked result · ', front)


class SiteSearchTermsTests(SiteFixture):
    def test_html_search_terms_are_the_browsers_tokens(self):
        # The site lists each entry's terms as the OCaml tokenizer cuts them,
        # and the browser looks queries up there with site.js's own: they
        # must agree on every character, the library sources' among them.
        node = shutil.which("node")
        self.assertIsNotNone(node, "node is not on the PATH: install Node.js, as docs/installation.md says")
        library = pathlib.Path(__file__).resolve().parents[2] / "src" / "mathematics"
        used = set()
        for source in library.rglob("*.grd"):
            used.update(source.read_text(encoding="utf-8"))
        tricky = "İstanbul ΣΑΣ Σ aΣ Σa ΣΑΣ. ẞ ß ǅ ǈ ﬁ ﬀ K Ω Å ½ ⁿ ₁ x₁ 𝔽 𝕜 ℕℤℚℝℂ Ⅻ ⅻ ٣ ０ Ａ ﹏ ‿ ˈ ’ ' _     　 ́ é é ǰ ΐ"
        characters = sorted(character for character in used | set(tricky)
                            if character.isprintable() and character not in "`\\" and not character.isspace())
        lines = [" ".join(characters[start:start + 40]) for start in range(0, len(characters), 40)]
        joined = ["".join(characters[start:start + 40]) for start in range(0, len(characters), 40)]
        body = "\n".join("/// " + line for line in ["```text"] + lines + joined + ["```", "", tricky])
        self.write("Characters.grd", f"/// Every character the library writes.\ntheory Characters where\n\n/// The characters.\n///\n{body}\n"
                   "def characters : prop where\n  characters = ⊤\n")
        output = self.root / "site"
        run = self.run_cli("html", "--root", str(self.root), "--output", str(output), "Characters")
        self.assertEqual(run.returncode, 0, run.stderr)
        check = subprocess.run([node, str(pathlib.Path(__file__).resolve().parents[1] / "presentation" / "search_terms_check.cjs"), str(output)],
                               capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stderr)
        searched = set("".join((output / "assets" / "search" / "text" / "0.js").read_text(encoding="utf-8")))
        self.assertEqual([character for character in characters if character not in searched], [])


class CorpusValueTests(unittest.TestCase):
    # The corpus's differential test reads binding types from the export
    # report and writes each generated value three ways.
    def test_report_types_parse_and_print_back(self):
        for text in ("nat", "fun(nat, fun(Data.List.Basic.list(α), Data.List.Basic.list(α)))",
                     "Prelude.Product.product(α, Data.List.Basic.list(Data.Boolean.Basic.bool))"):
            self.assertEqual(str(corpus_values.parse_type(text)), text)
        for text in ("", "list(", "fun(nat nat)", "nat)"):
            with self.assertRaises(ValueError, msg=text):
                corpus_values.parse_type(text)

    def test_first_order_signatures_instantiate_variables_at_naturals(self):
        arguments, result = corpus_values.Universe().testability("fun(nat, fun(Data.List.Basic.list(α), Data.List.Basic.list(α)))")
        natural = corpus_values.Type("nat")
        self.assertEqual(arguments, [natural, corpus_values.Type("Data.List.Basic.list", (natural,))])
        self.assertEqual(result, corpus_values.Type("Data.List.Basic.list", (natural,)))
        self.assertEqual(corpus_values.Universe().testability("Data.Boolean.Basic.bool"), ([], corpus_values.Type("Data.Boolean.Basic.bool")))

    def test_untestable_signatures_say_why(self):
        for text, reason in (("fun(fun(fun(α, β), β), fun(α, β))", "argument higher-order callback"),
                             ("fun(Foundations.DecidableEquality.eq(α), fun(α, Data.Boolean.Basic.bool))",
                              "argument type Foundations.DecidableEquality.eq"),
                             ("fun(nat, Codata.Stream.Basic.stream(nat))", "result type Codata.Stream.Basic.stream"),
                             ("fun(nat, fun(nat, nat))", None)):
            outcome = corpus_values.Universe().testability(text)
            self.assertEqual(outcome if isinstance(outcome, str) else None, reason, text)

    def test_cases_are_deterministic_per_constant(self):
        types = corpus_values.Universe().testability("fun(Data.List.Basic.list(Data.List.Basic.list(α)), nat)")[0]
        first = corpus_values.Universe().cases("Data.List.Basic.concat", types, 6)
        self.assertEqual(first, corpus_values.Universe().cases("Data.List.Basic.concat", types, 6))
        self.assertEqual(len(first), 6)
        self.assertTrue(all(isinstance(item, int) for case in first for inner in case[0] for item in inner))
        self.assertEqual(corpus_values.Universe().cases("Example.constant", [], 6), [[]])

    def test_values_are_written_in_each_notation(self):
        natural = corpus_values.Type("nat")
        lists = corpus_values.Type("Data.List.Basic.list", (corpus_values.Type("Data.List.Basic.list", (natural,)),))
        boolean = corpus_values.Type("Data.Boolean.Basic.bool")
        value = [[1, 2], []]
        self.assertEqual(corpus_values.Universe().graded(value, lists), "[[1; 2]; []]")
        self.assertEqual(corpus_values.Universe().graded_type(lists), "(list (list ℕ))")
        self.assertEqual(corpus_values.Universe().ocaml(value, lists), "[[(Graded_rational.natural_of_small 1); "
                                                           "(Graded_rational.natural_of_small 2)]; []]")
        # An empty Rust collection names its element type, which nothing else would fix.
        self.assertEqual(corpus_values.Universe().rust(value, lists),
                         "VecDeque::<VecDeque<Natural>>::from([VecDeque::<Natural>::from([natural_of_small(1), "
                         "natural_of_small(2)]), VecDeque::<Natural>::from([])])")
        self.assertEqual((corpus_values.Universe().graded(False, boolean), corpus_values.Universe().ocaml(False, boolean),
                          corpus_values.Universe().rust(True, boolean)), ("False", "false", "true"))
        self.assertEqual(corpus_values.Universe().ocaml_show(lists), "(show_list (show_list show_natural))")
        self.assertEqual(corpus_values.Universe().rust_show(lists), "&|value: &VecDeque<VecDeque<Natural>>| "
                         "show_list(value, &|value: &VecDeque<Natural>| show_list(value, &show_natural))")

    def test_options_pairs_and_characters_are_written_in_each_notation(self):
        natural, character = corpus_values.Type("nat"), corpus_values.Type("Data.Char.Basic.char")
        pairs = corpus_values.Type("Data.Maybe.Basic.maybe", (corpus_values.Type("Prelude.Product.product",
                                                                                  (natural, character)),))
        self.assertEqual(corpus_values.Universe().testability(f"fun({pairs}, {pairs})"), ([pairs], pairs))
        self.assertEqual([corpus_values.Universe().graded(value, pairs) for value in (None, ((2, 97),))],
                         ["Nothing", "(Just (2, (char_of 97)))"])
        self.assertEqual(corpus_values.Universe().graded_type(pairs), "(maybe (ℕ × char))")
        self.assertEqual(corpus_values.Universe().ocaml(((2, 97),), pairs), "(Some ((Graded_rational.natural_of_small 2), "
                                                                 "(Graded_rational.natural_of_small 97)))")
        # A Rust None names its element type, which nothing else would fix.
        self.assertEqual([corpus_values.Universe().rust(value, pairs) for value in (None, ((2, 97),))],
                         ["None::<(Natural, Natural)>", "Some((natural_of_small(2), natural_of_small(97)))"])
        self.assertEqual(corpus_values.Universe().ocaml_show(pairs), "(show_maybe (show_product show_natural show_character))")
        generated = corpus_values.Universe().cases("Example.pairs", [pairs], 20)
        self.assertTrue(all(value is None or chr(value[0][1]) in corpus_values.CHARACTERS for [value] in generated))
        self.assertTrue(any(value is None for [value] in generated) and any(value for [value] in generated))

    def test_dictionary_arguments_are_given_the_published_instance(self):
        equality = "Foundations.DecidableEquality.eq"
        universe = corpus_values.Universe(instances={f"{equality}(nat)": "Data.Nat.Equality.eq_nat"})
        text = f"fun({equality}(α), fun(α, fun(Data.List.Basic.list(α), Data.Boolean.Basic.bool)))"
        arguments, _ = universe.testability(text)
        self.assertEqual([universe.instance(argument) for argument in arguments], [True, False, False])
        self.assertTrue(all(case[0] == "Data.Nat.Equality.eq_nat" for case in universe.cases("Example.member", arguments, 6)))
        # Only an argument is given an instance; a dictionary is never printed.
        self.assertEqual(universe.testability(f"fun(nat, {equality}(nat))"), f"result type {equality}")
        self.assertEqual(corpus_values.Universe().testability(text), f"argument type {equality}")

    def test_function_arguments_are_drawn_from_a_fixed_family(self):
        universe = corpus_values.Universe()
        predicate, folding = universe.testability(
            "fun(fun(α, Data.Boolean.Basic.bool), fun(fun(β, fun(α, β)), fun(β, fun(Data.List.Basic.list(α), β))))")[0][:2]
        self.assertEqual(universe.functions(predicate), [("constant", None), ("zero", 0)])
        self.assertEqual(universe.functions(folding), [("constant", None), ("parameter", 0), ("successor", 0),
                                                        ("parameter", 1), ("successor", 1)])
        zero, successor, constant = ("zero", 0), ("successor", 1), ("constant", None, True)
        self.assertEqual(universe.graded(zero, predicate), "(λx0 : ℕ. (case x0 of Zero ⇒ True | Suc _ ⇒ False))")
        self.assertEqual(universe.graded(successor, folding), "(λx0 : ℕ. λx1 : ℕ. (Suc x1))")
        self.assertEqual(universe.ocaml(successor, folding), "(fun _x0 x1 -> (Graded_rational.successor_natural x1))")
        self.assertEqual(universe.ocaml(constant, predicate), "(fun _x0 -> true)")
        # Rust callbacks are uncurried closures taking their arguments by value.
        self.assertEqual(universe.rust(successor, folding),
                         "move |_x0: Natural, x1: Natural| -> Natural { graded_rational::successor_natural(x1) }")
        self.assertEqual(universe.rust(zero, predicate), "move |x0: Natural| -> bool { graded_rational::equal_natural("
                                                         "&x0, &graded_rational::zero_natural()) }")
        # A Rust call borrows what its function takes by reference, and applies
        # the closure a function returns to the arguments beyond its parameters.
        parameters = corpus_values.rust_parameters(
            "pub mod data {\n    pub mod pair {\n        pub fn map<T, U, F: Fn(T) -> U>(f: &F, mut g: F)"
            " -> impl Fn((T, T)) -> (U, U) {\n            move |(x, y)| (f(x), g(y))\n        }\n    }\n}\n")
        self.assertEqual(parameters, {"data::pair::map": [["&F: Fn(T) -> U", "F: Fn(T) -> U"], ["(T, T)"]]})
        self.assertEqual(corpus_values.Universe(parameters=parameters).rust_call("data::pair::map", ["f", "g", "p"]),
                         "data::pair::map(&(f), g)(p)")
        # A callback lent an argument takes it by reference and copies it.
        lending = corpus_values.Universe(parameters=corpus_values.rust_parameters(
            "pub mod list {\n    pub fn fold<T, U, F: Fn(T, &U) -> T + Clone>(f: &F, e: T, xs: VecDeque<U>) -> T {\n"
            "        e\n    }\n}\n"))
        self.assertEqual(lending.lent("list::fold", 0), (1,))
        self.assertEqual(lending.lent("list::fold", 1), ())
        self.assertEqual(universe.rust(successor, folding, lending.lent("list::fold", 0)),
                         "move |_x0: Natural, x1: &Natural| -> Natural { let x1 = x1.clone(); "
                         "graded_rational::successor_natural(x1) }")
        # A returned closure of several parameters takes them in one call.
        parameters = corpus_values.rust_parameters(
            "pub mod bag {\n    pub fn equal<T: Clone>(eq: Eq<T>) -> impl Fn(Bag<T>, Bag<T>) -> bool {\n"
            "        move |x, y| eq.equal(x, y)\n    }\n}\n")
        self.assertEqual(parameters, {"bag::equal": [["Eq<T>"], ["Bag<T>", "Bag<T>"]]})
        self.assertEqual(corpus_values.Universe(parameters=parameters).rust_call("bag::equal", ["e", "x", "y"]),
                         "bag::equal(e)(x, y)")
        generated = {case[0][0] for case in universe.cases("Example.fold", [folding], 40)}
        self.assertEqual(generated, {"constant", "parameter", "successor"})

    def test_other_types_are_built_by_published_functions(self):
        stream, natural = corpus_values.parse_type("Example.stream(nat)"), corpus_values.Type("nat")
        bindings = {"Example.repeat": "fun(α, Example.stream(α))",
                    "Example.prepend": "fun(α, fun(Example.stream(α), Example.stream(α)))",
                    "Example.head": "fun(Example.stream(α), α)", "Example.eq_nat": "Example.eq(nat)"}
        natives = {"ml": {constant: "Graded." + constant for constant in bindings},
                   "rs": {constant: constant.replace("Example.", "example::") for constant in bindings}}
        universe = corpus_values.Universe().with_builders(bindings, natives, {"Example.eq"})
        # A class's instances are not builders, and nor is a function of a built type.
        self.assertEqual(universe.builders, {str(stream): [("Example.prepend", [natural, stream]),
                                                           ("Example.repeat", [natural])]})
        self.assertEqual(universe.testability(bindings["Example.head"]), ([stream], natural))
        value = ("Example.prepend", (1, ("Example.repeat", (2,))))
        self.assertEqual(universe.graded_type(stream), "(Example.stream ℕ)")
        self.assertEqual(universe.graded(value, stream), "(Example.prepend 1 (Example.repeat 2))")
        self.assertEqual(universe.ocaml(value, stream), "(Graded.Example.prepend (Graded_rational.natural_of_small 1)"
                                                        " (Graded.Example.repeat (Graded_rational.natural_of_small 2)))")
        self.assertEqual(universe.rust(value, stream),
                         "example::prepend(natural_of_small(1), example::repeat(natural_of_small(2)))")
        # A built value builds on values of its type only at its outermost application.
        for (constant, values), in universe.cases("Example.head", [stream], 20):
            self.assertTrue(constant == "Example.repeat" or values[1][0] == "Example.repeat")

    def test_words_are_instantiated_at_numeral_widths(self):
        universe = corpus_values.Universe()
        arguments, result = universe.testability(
            "fun(Sets.Finite.Dimension.dimension(α), fun(Sets.Finite.Dimension.dimension(β), "
            "fun(Data.Word.Type.word(α), fun(γ, Data.Word.Type.word(β)))))")
        self.assertEqual(list(map(str, arguments)), ["Sets.Finite.Dimension.dimension(8)",
                                                     "Sets.Finite.Dimension.dimension(16)", "Data.Word.Type.word(8)", "nat"])
        self.assertEqual(str(result), "Data.Word.Type.word(16)")
        # A dimension is its width natively, and left to instance resolution in Graded.
        self.assertEqual([universe.implicit(argument) for argument in arguments], [True, True, False, False])
        cases = universe.cases("Example.resize", arguments, 30)
        self.assertTrue(all(case[:2] == [8, 16] and 0 <= case[2] < 256 for case in cases))
        self.assertTrue({0, 255} <= {case[2] for case in cases})
        self.assertEqual((universe.graded(200, arguments[2]), universe.graded_type(arguments[2]),
                          universe.rust(16, arguments[1])), ("200", "(Data.Word.Type.word 8)", "natural_of_small(16)"))
        # A word at a width that is a type, not a numeral, is built by the
        # functions published for it, and written as their applications.
        bit = corpus_values.parse_type("Data.Word.Type.word(Prelude.Unit.unit)")
        universe = universe.with_builders({"Example.boolean_word": "fun(Data.Boolean.Basic.bool, " + str(bit) + ")"},
                                          {"ml": {"Example.boolean_word": "Graded.Example.boolean_word"},
                                           "rs": {"Example.boolean_word": "example::boolean_word"}})
        value = ("Example.boolean_word", (True,))
        self.assertEqual((universe.graded_type(bit), universe.graded(value, bit), universe.ocaml(value, bit),
                          universe.rust(value, bit)),
                         ("(Data.Word.Type.word Prelude.Unit.unit)", "(Example.boolean_word True)",
                          "(Graded.Example.boolean_word true)", "example::boolean_word(true)"))

    def test_datatypes_are_found_by_their_constructors_in_each_target(self):
        # A recursive datatype in a module of its own in OCaml and linked in
        # Rust, beside a datatype whose constructors no declaration matches.
        # The OCaml module first includes a sibling's signature, as the
        # generated interface does when a module name is shared.
        ocaml = ("module Data : sig\n  module Tree : sig\n    include module type of struct\n      include Tree1\n"
                 "    end\n\n    type 'a tree =\n      | Leaf  (** Empty. *)\n"
                 "      | Node of 'a tree * 'a * 'a tree\n\n    val size : 'a tree -> int\n  end\nend\n"
                 "type 'a other = Leaf of 'a | Fork of 'a other * 'a other\n")
        # The link module has a fresh name, and a field may name its type
        # through the module or, as a module importing it does, alone.
        rust = ("/// Trees.\n#[derive(Clone)]\npub enum Tree<T> {\n    /// Empty.\n    Leaf,\n"
                "    Node(link1::Link<Tree<T>>, T, Link<Tree<T>>),\n}\n\npub enum Other<T> {\n    Leaf(T),\n"
                "    Fork(Link<Other<T>>, Link<Other<T>>),\n}\n\n/// Links.\npub mod link1 {\n"
                "    pub trait Linked {}\n\n    pub struct Link<T: Linked>(Option<Box<T>>);\n}\n")
        universe, missing = corpus_values.Universe.of_export(
            [("Data.Tree.Leaf", "Data.Tree.tree(α)"),
             ("Data.Tree.Node", "fun(Data.Tree.tree(α), fun(α, fun(Data.Tree.tree(α), Data.Tree.tree(α))))"),
             ("Data.Other.Leaf", "fun(α, Data.Other.other(α))")], ocaml, rust)
        self.assertEqual(sorted(universe.datatypes), ["Data.Tree.tree"])
        self.assertEqual(list(missing), ["Data.Other.other"])
        tree = corpus_values.Type("Data.Tree.tree", (corpus_values.Type("nat"),))
        self.assertEqual(universe.testability("fun(Data.Tree.tree(α), nat)"), ([tree], corpus_values.Type("nat")))
        value = (1, ((0, ()), 2, (0, ())))
        self.assertEqual(universe.graded(value, tree), "(Data.Tree.Node Data.Tree.Leaf 2 Data.Tree.Leaf)")
        self.assertEqual(universe.graded_type(tree), "(Data.Tree.tree ℕ)")
        self.assertEqual(universe.ocaml(value, tree), "(Graded.Data.Tree.Node (Graded.Data.Tree.Leaf, "
                                                      "(Graded_rational.natural_of_small 2), Graded.Data.Tree.Leaf))")
        self.assertEqual(universe.rust(value, tree), "Tree::<Natural>::Node(link1::Link::new(Tree::<Natural>::Leaf), "
                                                     "natural_of_small(2), link1::Link::new(Tree::<Natural>::Leaf))")
        self.assertIn('Tree::Node(x0, x1, x2) => format!("(Data.Tree.Node {} {} {})", '
                      "(&|value: &Tree<T0>| show_datatype_0(value, s0))(&**x0), (s0)(x1)", universe.rust_printers())
        self.assertIn('| Graded.Data.Tree.Node (x0, x1, x2) -> "(Data.Tree.Node" ^ " " ^ (show_datatype_0 s0) x0',
                      universe.ocaml_printers())
        # Below the depth bound every value ends in leaves.
        for [generated] in universe.cases("Example.trees", [tree], 20):
            self.assertIn(universe.graded(generated, tree).count("Leaf"), range(1, 2 ** (corpus_values.DEPTH + 1) + 1))

    def test_a_constructor_nested_through_an_empty_container_is_a_base(self):
        # A prefix tree's one constructor holds its subtrees in a list, so
        # the node with no entry and no branches is a value: the datatype is
        # testable, and at the depth bound a node has no branches. A
        # constructor holding the datatype directly, or in a pair, is no
        # base.
        def datatype(head, constructors):
            return corpus_values.Datatype(head, ("τ0", "τ1"), constructors, (), (), "", ())
        parse = corpus_values.parse_type
        prefix = "Data.Tree.Prefix.prefix_tree"
        node = ("Data.Tree.Prefix.PrefixNode",
                (parse("Data.Maybe.Basic.maybe(τ1)"),
                 parse(f"Data.List.Basic.list(Prelude.Product.product(τ0, {prefix}(τ0, τ1)))")))
        stream = ("Example.Stream.Cons", (parse("τ0"), parse("Example.Stream.stream(τ0, τ1)")))
        pairs = ("Example.Pairs.Fork", (parse("Prelude.Product.product(Example.Pairs.pairs(τ0, τ1), τ1)"),))
        universe = corpus_values.Universe([datatype(prefix, (node,)),
                                           datatype("Example.Stream.stream", (stream,)),
                                           datatype("Example.Pairs.pairs", (pairs,))])
        arguments, _ = universe.testability(f"fun({prefix}(nat, nat), nat)")
        self.assertEqual(universe.testability("fun(Example.Stream.stream(nat, nat), nat)"),
                         "argument no base constructor of Example.Stream.stream")
        self.assertEqual(universe.testability("fun(Example.Pairs.pairs(nat, nat), nat)"),
                         "argument no base constructor of Example.Pairs.pairs")
        def depth(value):
            _, (_, branches) = value
            return 1 + max((depth(subtree) for _, subtree in branches), default=0)
        written = []
        for [generated] in universe.cases("Data.Tree.Prefix.size", arguments, 40):
            self.assertLessEqual(depth(generated), corpus_values.DEPTH + 1)
            written.append(universe.graded(generated, arguments[0]))
        self.assertTrue(any("(Data.Tree.Prefix.PrefixNode Nothing [])" in text for text in written))

    def test_datatypes_with_unprintable_fields_are_left_out(self):
        # Every datatype kept has a printer: one holding a function, or a
        # type that no declaration presents, is left out, and so is one
        # holding that one in turn.
        ocaml = ("type 'a wrap = Wrap of 'a absent\ntype 'a hold = Hold of 'a wrap\n"
                 "type policy = Policy of (Graded_rational.natural -> Graded_rational.natural)\n"
                 "type 'a plain = Plain of 'a hold option | Bare of 'a\n")
        rust = ("pub enum Wrap<T> {\n    Wrap(Absent<T>),\n}\n\npub enum Hold<T> {\n    Hold(Wrap<T>),\n}\n\n"
                "pub enum Policy {\n    Policy(Callback),\n}\n\n"
                "pub enum Plain<T> {\n    Plain(Option<Hold<T>>),\n    Bare(T),\n}\n")
        universe, missing = corpus_values.Universe.of_export(
            [("Data.Wrap.Wrap", "fun(Data.Absent.absent(α), Data.Wrap.wrap(α))"),
             ("Data.Hold.Hold", "fun(Data.Wrap.wrap(α), Data.Hold.hold(α))"),
             ("Data.Policy.Policy", "fun(fun(nat, nat), Data.Policy.policy)"),
             ("Data.Plain.Plain", "fun(Data.Maybe.Basic.maybe(Data.Hold.hold(α)), Data.Plain.plain(α))"),
             ("Data.Plain.Bare", "fun(α, Data.Plain.plain(α))")], ocaml, rust)
        self.assertEqual(sorted(universe.datatypes), [])
        self.assertEqual(missing, {"Data.Wrap.wrap": "its field type Data.Absent.absent has no printer",
                                   "Data.Policy.policy": "its field type fun has no printer",
                                   "Data.Hold.hold": "its field type Data.Wrap.wrap has no printer",
                                   "Data.Plain.plain": "its field type Data.Hold.hold has no printer"})
        self.assertEqual(universe.ocaml_printers(), corpus_values.OCAML_PRINTERS)

    def test_records_are_found_by_their_type_and_fields_in_each_target(self):
        # A datatype of one constructor is a record in both targets, named
        # after its type and with a field for each of the constructor's. A
        # Rust struct with a field private to its crate, or with a field the
        # source does not have, is left out.
        ocaml = ("module Data : sig\n  module Vector : sig\n    type 'a vector = {\n"
                 "      storage : 'a list;  (** The storage. *)\n      size : Graded_rational.natural;\n    }\n\n"
                 "    val empty : Stdlib.Unit.t -> 'a vector\n    val size : 'a vector -> Graded_rational.natural\n"
                 "  end\nend\ntype hidden = { secret : bool }\ntype 'a float = { encoding : 'a }\n")
        rust = ("pub mod data {\n    pub mod vector {\n        /// Vectors.\n        pub struct Vector<T> {\n"
                "            /// The storage.\n            pub storage: VecDeque<T>,\n            pub size: Natural,\n"
                "        }\n    }\n}\n\npub struct Hidden {\n    pub(crate) secret: bool,\n}\n\n"
                "pub struct Float<T> {\n    pub encoding: T,\n    pub phantom: PhantomData<T>,\n}\n")
        universe, missing = corpus_values.Universe.of_export(
            [("Data.Vector.Vector", "fun(Data.List.Basic.list(α), fun(nat, Data.Vector.vector(α)))"),
             ("Data.Hidden.Hidden", "fun(Data.Boolean.Basic.bool, Data.Hidden.hidden)"),
             ("Data.Float.Float", "fun(α, Data.Float.float(α))")], ocaml, rust)
        self.assertEqual(sorted(universe.datatypes), ["Data.Vector.vector"])
        self.assertEqual(sorted(missing), ["Data.Float.float", "Data.Hidden.hidden"])
        vector = corpus_values.Type("Data.Vector.vector", (corpus_values.Type(corpus_values.BOOLEAN),))
        value = (0, ([True], 1))
        self.assertEqual(universe.graded(value, vector), "(Data.Vector.Vector [True] 1)")
        self.assertEqual(universe.ocaml(value, vector), "{ Graded.Data.Vector.storage = [true]; "
                                                        "size = (Graded_rational.natural_of_small 1) }")
        self.assertEqual(universe.rust(value, vector), "data::vector::Vector::<bool> { storage: "
                                                       "VecDeque::<bool>::from([true]), size: natural_of_small(1) }")
        self.assertIn("| { Graded.Data.Vector.storage = x0; size = x1 } ->", universe.ocaml_printers())
        self.assertIn("data::vector::Vector { storage: x0, size: x1 } =>", universe.rust_printers())
        # A computed constant takes the unit in OCaml, and a function does not.
        self.assertEqual((universe.ocaml_call("Graded.Data.Vector.empty", []),
                          universe.ocaml_call("Graded.Data.Vector.size", ["v"])),
                         ("(Graded.Data.Vector.empty ())", "(Graded.Data.Vector.size v)"))


class EvidenceTests(Fixture):
    def run_evidence(self, *arguments):
        return self.run_cli("evidence", "--root", str(self.root), "--jobs", "1",
                            "--artefacts", "cache", *arguments)

    # A problem theory beside the library: every top-level directory of the
    # library is linked into the fixture's root, which holds the problem.
    def test_a_native_certificate_is_printed_and_checked(self):
        library = pathlib.Path(__file__).resolve().parents[2] / "src/mathematics"
        for directory in library.iterdir():
            (self.root / directory.name).symlink_to(directory)
        self.write("Problems.grd", """theory Problems where
open import Arithmetic.Integer.Basic
open import Arithmetic.Integer.Equality
open import Arithmetic.Integer.Order
open import Arithmetic.Natural.Addition
open import Data.List.Basic
open import Data.Nat.Equality
open import Optimisation.Basic
open import Optimisation.Network.Basic
open import Optimisation.Network.Examples.Basic
import Optimisation.Network.Reflection.MaxFlow

/// The maximum flow problem of the classic network, with its optimum.
def classic_problem : network ℕ ℤ × ℕ × ℕ × claim (ℕ → ℕ → ℤ) ℤ where
  classic_problem = (classic_network, 0, 5, Attains 23)
""")
        run = self.run_evidence("--check", "--kernel", "Problems",
                                "Optimisation.Network.Reflection.MaxFlow.integer_max_flows", "Problems.classic_problem")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith("(([("), run.stdout)
        self.assertRegex(run.stderr, r"native search: [0-9.]+ s; certificate: [0-9]+ term nodes")
        self.assertRegex(run.stderr, r"kernel check: [0-9.]+ s, accepted")
        self.assertRegex(run.stderr, r"kernel search: [0-9.]+ s, the same certificate")

    def test_a_native_value_is_printed_and_compared(self):
        library = pathlib.Path(__file__).resolve().parents[2] / "src/mathematics"
        for directory in library.iterdir():
            (self.root / directory.name).symlink_to(directory)
        self.write("Towns.grd", """theory Towns where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Decision
open import Data.List.Basic
open import Optimisation.Routing.Construction
open import Optimisation.Routing.LocalSearch
open import Optimisation.Routing.Model

/// The distances between four towns.
def towns : ℕ → ℕ → ℕ where
  towns = table_distance [[0; 3; 4; 2]; [3; 0; 4; 6]; [4; 4; 0; 5]; [2; 6; 5; 0]]
""")
        run = self.run_evidence("--kernel", "--evaluate", "Towns",
                                "improve_tour 10 towns (nearest_neighbour 4 towns)")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith("([0; "), run.stdout)
        self.assertRegex(run.stderr, r"native evaluation: [0-9.]+ s; value: [0-9]+ term nodes")
        self.assertRegex(run.stderr, r"kernel evaluation: [0-9.]+ s, the same value")
        refused = self.run_evidence("--check", "--evaluate", "Towns", "nearest_neighbour 4 towns")
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("--check", refused.stderr)
        # A computation that exhausts --steps is reported, not a crash.
        limited = self.run_evidence("--kernel", "--steps", "1",
                                    "--evaluate", "Towns", "improve_tour 10 towns (nearest_neighbour 4 towns)")
        self.assertEqual((limited.returncode, limited.stdout), (1, ""), limited.stderr)
        self.assertTrue(limited.stderr.endswith("no native value: search step budget exhausted\n"), limited.stderr)


class SmtlibFixture(Fixture):
    LIBRARY = pathlib.Path(__file__).resolve().parents[2] / "src/mathematics"
    # The library theory whose imports a statement is read in.
    VOCABULARY = ("--vocabulary", "Logic.SMT.SMTLIB.Statement")
    REFUTED = ("(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n"
               "(assert (< x y))\n(assert (< y x))\n(check-sat)\n")

    def run_with_vocabulary(self, *arguments):
        # Reuse checked imports. Each command still checks its own statement
        # or certificate when the fixture asks for one.
        return self.run_cli("smtlib", "--root", str(self.LIBRARY), *self.VOCABULARY,
                            "--jobs", "2", "--artefacts", "cache", *arguments)


class SmtlibProtocolTests(SmtlibFixture):
    def test_answers_and_refusals_have_distinct_statuses(self):
        satisfiable = self.write("sat.smt2", "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< x 3))\n(check-sat)\n")
        run = self.run_cli("smtlib", str(satisfiable))
        self.assertEqual((run.returncode, run.stdout), (0, "sat\n"), run.stderr)
        refused = self.write("refused.smt2", "(set-logic QF_LIA)\n(declare-const x Int)\n(assert x)\n(check-sat)\n")
        run = self.run_cli("smtlib", str(refused))
        self.assertEqual((run.returncode, run.stdout), (1, "unsupported\n"), run.stderr)
        self.assertIn("the front end refuses the script", run.stderr)
        run = self.run_cli("smtlib", str(self.root / "missing.smt2"))
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        run = self.run_cli("smtlib", "--work", "5", str(satisfiable))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("--work needs --certify", run.stderr)
        run = self.run_cli("smtlib", "--print-statement", str(satisfiable))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("--print-statement and --certify need --vocabulary", run.stderr)
        run = self.run_cli("smtlib", *self.VOCABULARY, str(satisfiable))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("--vocabulary needs --print-statement or --certify", run.stderr)
        run = self.run_cli("smtlib", "--validate-bytes", "5", str(satisfiable))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("--validate-bytes needs --certify", run.stderr)

    def test_a_malformed_script_is_refused_where_it_goes_wrong(self):
        malformed = self.write("malformed.smt2", "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< x\n")
        run = self.run_cli("smtlib", str(malformed))
        self.assertEqual((run.returncode, run.stdout, run.stderr),
                         (1, "unsupported\n", "smtlib: the front end refuses the script: "
                          "(error \"line 3 column 9: the parenthesis is never closed\")\n"))

    def test_an_exhausted_step_budget_answers_unknown_and_says_so(self):
        script = self.write("refuted.smt2", self.REFUTED)
        run = self.run_cli("smtlib", "--steps", "1", str(script))
        # Unknown is an answer, not a failure of the command.
        self.assertEqual((run.returncode, run.stdout, run.stderr),
                         (0, "unknown\n", "smtlib: the engine leaves the query undecided: budget 1\n"))
        run = self.run_cli("smtlib", "--steps", "0", str(script))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("--steps must be positive", run.stderr)


class SmtlibTests(SmtlibFixture):
    def test_a_statement_is_printed_only_when_it_reads_back(self):
        # Every construct of the translation at once, each clause of which
        # must read back in the vocabulary as the term the statement denotes.
        script = self.write("constructs.smt2", "\n".join([
            "(set-logic QF_UFLIRA)", "(declare-sort U 0)", "(declare-fun f (Int Bool) Int)",
            "(declare-fun g (Bool) Bool)", "(declare-const p Bool)", "(declare-const q Bool)",
            "(declare-const x Int)", "(declare-const y Int)", "(declare-const r Real)", "(declare-const a U)",
            "(declare-const b U)", "(declare-const |a b| Int)",
            "(assert (and p (not q) (or (=> p q) false true) (xor p q) (distinct p q) (distinct x y |a b|)))",
            "(assert (ite p q (= (f x (g (= x 1))) (div x 3))))",
            "(assert (= (ite (and p (or (<= x y) (> x 2) (>= y 1)) (=> p (= x y)) (= p (< y x))"
            " (xor p (distinct x y))) x y) (mod x (- 2))))",
            "(assert (> (ite (< r 1.5) r (/ r (- 4.0))) (ite (= a b) (- 2.5) (/ 1.0 3.0))))",
            "(assert (g (ite p q (not q))))",
            "(assert (let ((s (+ x y y x x y y x 1000000))) (and (< s 0) (> s 10))))",
            "(check-sat)", ""]))
        run = self.run_with_vocabulary("--print-statement", str(script))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("open import Arithmetic.Integer.Order\n", run.stdout)
        self.assertIn("// α is the declared sort U\n// s_a_b is the declared symbol a b\n\nlemma (at grade C) script:\n",
                      run.stdout)
        self.assertTrue(run.stdout.endswith("    shows ⊥\n"), run.stdout)
        # SMT-LIB leaves division by zero unspecified, while Graded's gives zero.
        division = self.write("division.smt2", "(set-logic QF_NIA)\n(declare-const x Int)\n(declare-const y Int)\n"
                              "(assert (= (div x y) 1))\n(assert (= y 0))\n(check-sat)\n")
        run = self.run_with_vocabulary("--print-statement", str(division))
        self.assertEqual((run.returncode, run.stdout), (1, "unknown (not certified: division by a non-numeral)\n"),
                         run.stderr)

    def test_an_unsat_answer_has_a_checked_certificate(self):
        # The theorem is about the script's text, which the kernel reads and
        # gives its meaning; the proposer's lemma is only its route.
        script = self.write("refuted.smt2", self.REFUTED)
        run = self.run_with_vocabulary("--certify", str(script))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith("unsat\nopen import "), run.stdout)
        self.assertIn("using assms\nby (smt (work ", run.stdout)
        self.assertIn("theorem script_unsatisfiable:\n    fixes o : Values.oracle δ\n"
                      "    shows Validation.unsatisfiable_text o script_text\n", run.stdout)
        self.assertIn("// The kernel proves this theorem at grade I.\n// Hypotheses: none.\n", run.stdout)
        # The default allowance is smt's own default at least.
        self.assertNotIn("(work 1)", run.stdout)


class SmtlibCertificateTests(SmtlibFixture):
    def test_an_unsat_certificate_reports_the_limits_on_validation(self):
        script = self.write("refuted.smt2", self.REFUTED)
        run = self.run_with_vocabulary("--certify", "--work", "1", str(script))
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith("unknown (not certified: the proof is refused: "), run.stdout)
        # A script longer than the kernel reads keeps the lemma alone, and
        # its answer says that the translation is trusted.
        run = self.run_with_vocabulary("--certify", "--validate-bytes", "10", str(script))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith(
            f"unsat (translation trusted: the script's {len(self.REFUTED)} bytes exceed the 10 that are read "
            "in the kernel)\nopen import "), run.stdout)
        self.assertNotIn("script_unsatisfiable", run.stdout)
        self.assertIn("// The kernel proves this theorem at grade I.\n// Hypotheses: none.\n", run.stdout)

    def test_a_sat_answer_is_certified_by_the_kernel_or_labelled(self):
        # The engine's model is written as tables, and the theorem that the
        # script's text is satisfiable is proved by computing its meaning there.
        script = self.write("satisfied.smt2", "(set-logic QF_UFLIA)\n(declare-fun f (Int) Int)\n"
                            "(declare-const x Int)\n(assert (> (f x) (+ x 2)))\n(check-sat)\n")
        run = self.run_with_vocabulary("--certify", str(script))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith("sat\nopen import "), run.stdout)
        self.assertIn("def script_model : Values.model ℕ where\n", run.stdout)
        self.assertIn("theorem script_satisfiable:\n    fixes o : Values.oracle ℕ\n"
                      "    shows Validation.satisfiable_text o script_text\n", run.stdout)
        self.assertIn("// The kernel proves this theorem at grade I.\n// Hypotheses: none.\n", run.stdout)
        # A model the kernel does not read is labelled with the reason.
        run = self.run_with_vocabulary("--certify", "--validate-bytes", "10", str(script))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith("sat (model untrusted: the script's "), run.stdout)

    def test_a_bit_vector_unsat_answer_is_certified_over_words(self):
        # A bit-vector is a word of its width: the lemma is about words, and
        # the theorem about the script's text is proved at grade I.
        script = self.write("words.smt2", "(set-logic QF_BV)\n(declare-const x (_ BitVec 4))\n"
                            "(declare-const y (_ BitVec 4))\n(assert (= (bvand x #x3) (bvxor y y)))\n"
                            "(assert (not (= (bvurem x #x4) #x0)))\n(check-sat)\n")
        run = self.run_with_vocabulary("--certify", str(script))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(run.stdout.startswith("unsat\nopen import "), run.stdout)
        self.assertIn("    fixes s_x s_y : word 4\n", run.stdout)
        self.assertIn("theorem script_unsatisfiable:\n", run.stdout)
        self.assertIn("// The kernel proves this theorem at grade I.\n// Hypotheses: none.\n", run.stdout)

    def test_a_certified_proof_cites_the_laws_the_vocabulary_registers(self):
        # A decided comparison is read by its law, which the proof cites by
        # the name the vocabulary's register declaration gives it.
        script = self.write("decided.smt2", "(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n"
                            "(assert (= (ite (< x y) x y) 5))\n(assert (> x 5))\n(assert (> y 5))\n(check-sat)\n")
        run = self.run_with_vocabulary("--certify", str(script))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn("    shows ⊥\nusing assms compare_less_true\nby (smt (work ", run.stdout)
        self.assertIn("// The kernel proves this theorem at grade I.\n// Hypotheses: none.\n", run.stdout)


class ExportFixture(Fixture):
    def run_native_clients(self, package, ocaml, rust):
        # Compile copies so compiler products cannot alter the published package.
        # A Rust client includes lib.rs at its own crate root, where the
        # library's crate-relative paths and crate-visible items resolve.
        for target, filenames, client, program, arguments in (
                ("ml", ("graded.mli", "graded.ml"), ocaml, self.native_compiler("ml"),
                 ["graded.mli", "graded.ml", "client.ml", "-o", "client"]),
                ("rs", ("lib.rs",), rust, self.native_compiler("rs"),
                 ["--edition=2024", "client.rs", "-o", "client"])):
            relative = pathlib.Path("clients") / package.name / target
            for filename in filenames:
                self.write(relative / filename, (package / target / filename).read_text())
            self.write(relative / ("client.ml" if target == "ml" else "client.rs"), client)
            directory = self.root / relative
            compiled = subprocess.run([program, *arguments], cwd=directory, capture_output=True, text=True, timeout=PATIENCE, env=PLAIN)
            self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            executed = subprocess.run([str(directory / "client")], capture_output=True, text=True, timeout=PATIENCE, env=PLAIN)
            self.assertEqual(executed.returncode, 0, executed.stdout + executed.stderr)

    @staticmethod
    def without_digest(text):
        # Each generated file's header records the digest of the checked
        # definitions and laws it implements, which changes whenever they do;
        # expected files hold a placeholder in its place.
        return re.sub(r"(?m)^(// |   )[0-9a-f]{64}$", r"\1<digest of the checked definitions and laws>", text, count=1)

    # The corpus gate: every exportable root of every theory under Data/ and
    # Codata/, with every library mapping selected, in one export under partial
    # publication. The files in codegen-corpus hold what the export must
    # produce: the generated code, the ledger of refused roots by diagnostic
    # code, and the outcome of every native check, differential comparison and
    # stress workload. A change to the generator or to those theories changes
    # these files with it; GRADED_UPDATE_EXPECTED=1 rewrites them instead of
    # comparing, but a root that is newly refused or a native check that newly
    # fails is recorded only with GRADED_ACCEPT_REFUSALS=1 as well, since the
    # size of the generated files would hide it in review. Timings are
    # printed, never compared.
    CORPUS = pathlib.Path(__file__).resolve().parent / "codegen-corpus"
    CORPUS_MAPPINGS = ["Boolean.boolean", "List.list", "Maybe.option", "Natural.natural", "Product.tuple",
                       "UnsignedWord.word_view"]
    CORPUS_NATURAL = {"ml": ("Graded_rational", "natural", "Zarith naturals"),
                      "rs": ("graded_rational", "Natural", "BigUint naturals")}
    # The targets whose naturals are hybrid, and the generated files recorded.
    CORPUS_HYBRID = ()
    CORPUS_FILES = ("ml/graded.ml", "ml/graded.mli", "rs/lib.rs")

    def corpus_profile(self):
        library = pathlib.Path(__file__).resolve().parents[2] / "src" / "mathematics"
        theories = sorted(".".join(path.relative_to(library).with_suffix("").parts)
                          for top in ("Data", "Codata") for path in (library / top).rglob("*.grd"))
        mappings = json.dumps([f"Language.Extraction.Mappings.{name}" for name in self.CORPUS_MAPPINGS])
        text = ("version = 1\ntheories = ['Data.Data', 'Codata.Codata', 'Language.Extraction.Extraction']\n"
                f"roots = {json.dumps([theory + '.*' for theory in theories])}\n"
                f"world = 'I'\npartial = true\nmax_steps = 1000000000\nmappings = {mappings}\n")
        for target, profile in (("ml", "ocaml-5.5-v1"), ("rs", "rust-2024-v1")):
            module, name, description = self.CORPUS_NATURAL[target]
            text += f"[targets.{target}]\nprofile = '{profile}'\n[targets.{target}.natural]\n"
            text += f"type = ['{module}', '{name}']\n"
            for role, function in (("literal", "natural_literal"), ("small_literal", "natural_of_small"),
                                   ("successor", "successor_natural"),
                                   ("predecessor", "predecessor_natural"), ("add", "add_natural"),
                                   ("subtract", "subtract_natural"), ("multiply", "multiply_natural"),
                                   ("equal", "equal_natural"), ("compare", "less_equal_natural"),
                                   ("divrem", "divide_remainder_natural")):
                text += f"{role} = ['{module}', '{function}']\n"
            if target in self.CORPUS_HYBRID:
                text += f"is_small = ['{module}', 'natural_is_small']\nto_small = ['{module}', 'natural_to_small']\n"
                text += "representation = 'hybrid'\n"
            text += (f"contract = '{description} implement exact nonnegative arithmetic; subtraction and "
                     "predecessor saturate at zero; division by zero returns quotient zero and the dividend as "
                     "remainder; allocation succeeds.'\n")
        self.copy_library_theories("Data.Data", "Codata.Codata", "Language.Extraction.Extraction")
        return self.write("corpus.toml", text)

    @staticmethod
    def corpus_losses(name, recorded, actual):
        # What the new ledger loses: a refused root, or a native check that
        # does not pass, that the recorded one does not have.
        def losses(text):
            return {line for line in text.splitlines()
                    if (name == "refusals" and "\t" in line)
                    or (name == "outcomes" and line.startswith("native ") and not line.endswith(": pass"))}
        return sorted(losses(actual) - losses(recorded))

    def corpus_expect(self, name, actual, details=""):
        path = self.CORPUS / f"{name}.expected"
        if os.environ.get("GRADED_UPDATE_EXPECTED") == "1":
            losses = self.corpus_losses(name, path.read_text() if path.exists() else "", actual)
            if losses and os.environ.get("GRADED_ACCEPT_REFUSALS") != "1":
                self.fail(f"codegen-corpus/{name}.expected would record new losses; GRADED_ACCEPT_REFUSALS=1 "
                          "with GRADED_UPDATE_EXPECTED=1 accepts them\n" + "\n".join(losses) + f"\n{details}")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(actual)
        self.assertEqual(actual, path.read_text(), f"codegen-corpus/{name}.expected differs; "
                         f"GRADED_UPDATE_EXPECTED=1 records an intended change\n{details}")

    @staticmethod
    def corpus_ledger(targets):
        # Counts per target and code, then one row per refused root: its
        # code, target, root and the symbol responsible.
        rows = sorted([(refusal["problems"][0]["code"], target["name"], refusal["symbol"]["constant"],
                        (refusal["cause"] or {}).get("constant", "-"))
                       for target in targets for refusal in target["refused"]]
                      + [(entry["problems"][0]["code"], target["name"], entry["root"], "-")
                         for target in targets for entry in target["plan"]["unresolved"]])
        counts = collections.Counter((code, target) for code, target, _, _ in rows)
        published = sorted((target["name"], len(target["generation"]["roots"]) if target["generation"] else 0)
                           for target in targets)
        return ("".join(f"published {target} {count}\n" for target, count in published)
                + "".join(f"refused {code} {target} {count}\n" for (code, target), count in sorted(counts.items()))
                + "\n" + "".join("\t".join(row) + "\n" for row in rows))

    @staticmethod
    def corpus_run(arguments, directory, environment=None):
        # pass, fail, a crash by signal, or a timeout; with what it printed.
        try:
            result = subprocess.run(arguments, cwd=directory, capture_output=True, text=True, timeout=PATIENCE,
                                    env=environment or PLAIN)
        except subprocess.TimeoutExpired:
            return "timeout", ""
        except FileNotFoundError as missing:
            return "missing", str(missing)
        if result.returncode == 0:
            return "pass", result.stdout
        if result.returncode < 0:
            return f"crash (signal {-result.returncode})", result.stdout + result.stderr
        return "fail", result.stdout + result.stderr

    def corpus_projects(self, package, clients):
        # An OCaml directory with the exact runtime and the generated unit, and
        # a Cargo package whose library is the generated crate root and whose
        # binaries are the given clients.
        repository = pathlib.Path(__file__).resolve().parents[2]
        work = self.root / "corpus-native"
        ml, rs = work / "ml", work / "rs"
        (rs / "src" / "bin").mkdir(parents=True)
        ml.mkdir(parents=True)
        # The exact runtime and the work control it charges by operand size.
        for name in ("solver_control.mli", "solver_control.ml", "graded_rational.mli", "graded_rational.ml"):
            shutil.copy(repository / "runtimes" / "ocaml" / name, ml / name)
        for name in ("graded.mli", "graded.ml"):
            shutil.copy(package / "ml" / name, ml / name)
        shutil.copy(package / "rs" / "lib.rs", rs / "src" / "lib.rs")
        runtime = repository / "runtimes" / "rust" / "graded-rational"
        (rs / "Cargo.toml").write_text('[package]\nname = "graded-corpus"\nversion = "0.1.0"\nedition = "2024"\n'
                                       f'[dependencies]\ngraded-rational = {{ path = {json.dumps(str(runtime))} }}\n')
        # Not its mode: cargo adds this package to the lockfile, and a build
        # directory's copy is read-only.
        shutil.copyfile(runtime / "Cargo.lock", rs / "Cargo.lock")
        for name, (ocaml, rust) in clients.items():
            (ml / f"{name}.ml").write_text(ocaml)
            (rs / "src" / "bin" / f"{name}.rs").write_text(rust)
        return ml, rs, dict(PLAIN, CARGO_TARGET_DIR=str(work / "target"))

    def corpus_native(self, ml, rs, cargo):
        # The OCaml compiler with every warning an error, clippy with every
        # warning denied, both formatters' fixed points, and the clients built.
        ocamlfind = ["ocamlfind", "ocamlopt", "-package", "zarith"]
        checks = [
            ("ocaml runtime", [*ocamlfind, "-c", "solver_control.mli", "solver_control.ml",
                               "graded_rational.mli", "graded_rational.ml"], ml, None),
            ("ocaml -w +A", [*ocamlfind, "-w", "+A", "-warn-error", "+A", "-c", "graded.mli", "graded.ml"], ml, None),
            # Built again without the warning gate, so the clients can link.
            ("ocaml compile", [*ocamlfind, "-c", "graded.mli", "graded.ml"], ml, None),
            ("ocamlformat graded.mli", ["ocamlformat", "--enable-outside-detected-project", "--profile=default",
                                        "--check", "graded.mli"], ml, None),
            ("ocamlformat graded.ml", ["ocamlformat", "--enable-outside-detected-project", "--profile=default",
                                       "--check", "graded.ml"], ml, None),
            ("rustfmt lib.rs", ["rustfmt", "--edition", "2024", "--check", "src/lib.rs"], rs, None),
            ("clippy -D warnings", ["cargo", "clippy", "--quiet", "--lib", "--", "-D", "warnings"], rs, cargo),
            ("cargo build clients", ["cargo", "build", "--quiet", "--release", "--bins"], rs, cargo),
        ]
        for name in ("differential", "stress"):
            checks.append((f"ocaml {name}", [*ocamlfind, "-linkpkg", "solver_control.cmx", "graded_rational.cmx",
                                             "graded.cmx",
                                             f"{name}.ml", "-o", name], ml, None))
        outcomes, details = [], []
        for label, command, directory, environment in checks:
            outcome, output = self.corpus_run(command, directory, environment)
            outcomes.append(f"native {label}: {outcome}\n")
            if outcome != "pass":
                details.append(f"== {label}\n{output[-4000:]}")
        return "".join(outcomes), details

    # Every published root whose arguments and result are first-order data is
    # run by both native targets on deterministic pseudo-random arguments,
    # each case in a process of its own root. Both clients print each result
    # in Graded notation; the lines must agree, and the kernel then checks
    # each agreed line. Type variables are instantiated at ℕ.
    CORPUS_CASES = 6
    # Bounds each case of a root in one target, a generous multiple of its
    # cost: a client that prints no further case for this long is running a
    # nonterminating or exponential computation, and the root is recorded
    # as a timeout naming the case.
    CORPUS_CASE_SECONDS = 60
    # Bounds the export and the kernel's checks by their progress: each
    # prints a line as each theory is checked and as each symbol moves
    # through the export, so a run silent this long is hung. The slowest
    # theory on the corpus's critical path, Data.Calendar.Days, checks in
    # 166 s on a lightly loaded machine; this allows over five times that.
    CORPUS_SILENCE_SECONDS = 900
    # The roots' theories checked by one kernel run, so that each run's
    # output names few enough roots to read.
    CORPUS_KERNEL_BATCH = 40

    @staticmethod
    def corpus_names(targets):
        # The qualified native path of every published root, per target: below
        # the Graded module in OCaml and the crate root in Rust.
        separator = {"ml": ".", "rs": "::"}
        prefix = {"ml": "Graded.", "rs": ""}
        return {target["name"]: {binding["symbol"]["constant"]:
                                 prefix[target["name"]] + separator[target["name"]].join(binding["modules"] + [binding["name"]])
                                 for binding in target["generation"]["bindings"]
                                 if binding["visibility"] == "public"}
                for target in targets if target["generation"]}

    def corpus_differential(self, targets, names, package):
        # The types the test supports, with the closed datatypes the report's
        # constructors and the generated declarations present alike; the
        # roots to run, with their argument types, result type and cases;
        # and why each other published root is not tested.
        constructors = sorted({(symbol["constant"], symbol["type"]) for target in targets if target["generation"]
                               for symbol in target["generation"]["plan"]["symbols"] if symbol.get("constructor")})
        universe, _ = corpus_values.Universe.of_export(constructors, (package / "ml" / "graded.mli").read_text(),
                                                       (package / "rs" / "lib.rs").read_text())
        # A class is known by its operations record's constructor; each ground
        # class type that exactly one public root of every target is an
        # instance of is passed that instance.
        classes = {symbol["constant"].removesuffix(".mk_operations") for target in targets if target["generation"]
                   for symbol in target["generation"]["plan"]["symbols"]
                   if symbol["constant"].endswith(".mk_operations")}
        offered = collections.defaultdict(set)
        for target in targets:
            for binding in (target["generation"] or {}).get("bindings", []):
                type_ = corpus_values.parse_type(binding["symbol"]["type"])
                if (binding["visibility"] == "public" and type_.head in classes and "(" in str(type_)
                        and corpus_values.instantiate(type_) == type_
                        and all(binding["symbol"]["constant"] in names[name] for name in names)):
                    offered[str(type_)].add(binding["symbol"]["constant"])
        universe = universe.with_instances({type_: constants.pop() for type_, constants in offered.items()
                                            if len(constants) == 1})
        # A root that one target refused is in the refusal ledger; one that
        # a target publishes without a public binding cannot be called.
        types, published = {}, {}
        for target in targets:
            if target["generation"]:
                types.update((binding["symbol"]["constant"], binding["symbol"]["type"])
                             for binding in target["generation"]["bindings"] if binding["visibility"] == "public")
                published[target["name"]] = {root["symbol"]["constant"] for root in target["generation"]["roots"]
                                             if root["state"] == "serialized"}
        # A type no value of which the test can write is given by the
        # published functions building it, such as a codatatype's.
        callable_ = {constant: types[constant] for constant in set.intersection(*published.values())
                     if all(constant in names[target] for target in names)}
        universe = universe.with_builders(callable_, {target: names[target] for target in names}, classes)
        roots, untested = [], {}
        for constant in sorted(set().union(*published.values())):
            refused = [target for target in sorted(published) if constant not in published[target]]
            hidden = [target for target in sorted(names) if target not in refused and constant not in names[target]]
            outcome = (f"refused by {', '.join(refused)}" if refused
                       else f"published without a public binding in {', '.join(hidden)}" if hidden
                       else universe.testability(types[constant]))
            if isinstance(outcome, str):
                untested[constant] = outcome
            else:
                arguments, result = outcome
                roots.append((constant, arguments, result,
                              universe.cases(constant, arguments, self.CORPUS_CASES)))
        return universe, roots, untested

    @staticmethod
    def corpus_differential_clients(universe, names, roots):
        # One function per root, chosen by the program's argument, printing
        # one line per case.
        ml_roots, rs_roots = [], []
        for index, (constant, arguments, result, cases) in enumerate(roots):
            ml_lines = [f"  print_endline ({universe.ocaml_show(result)} "
                        + universe.ocaml_call(names['ml'][constant],
                                              [names['ml'][value] if universe.instance(type_) else universe.ocaml(value, type_)
                                               for value, type_ in zip(values, arguments)])
                        + ")" for values in cases]
            ml_roots.append(f"let root_{index} () =\n" + ";\n".join(ml_lines) + "\n")
            rs_lines = [f"    let result: {universe.rust_type(result)} = "
                        + universe.rust_call(names['rs'][constant],
                                             [f"{names['rs'][value]}()" if universe.instance(type_)
                                              else universe.rust(value, type_, universe.lent(names['rs'][constant], index))
                                              for index, (value, type_) in enumerate(zip(values, arguments))])
                        + f";\n    println!(\"{{}}\", show(&result, {universe.rust_show(result)}));"
                        for values in cases]
            rs_roots.append(f"fn root_{index}() {{\n" + "\n".join(rs_lines) + "\n}\n")
        ml = (universe.ocaml_printers() + "\n" + "\n".join(ml_roots)
              + "\nlet () =\n  match Sys.argv.(1) with\n"
              + "".join(f'  | "{index}" -> root_{index} ()\n' for index in range(len(roots)))
              + '  | root -> failwith ("unknown root " ^ root)\n')
        rs = ("use graded_corpus::*;\nuse graded_rational::{Natural, natural_of_small};\n"
              "use std::collections::VecDeque;\n\n" + universe.rust_printers()
              + "\nfn show<T>(value: &T, show: &dyn Fn(&T) -> String) -> String {\n    show(value)\n}\n\n"
              + "\n".join(rs_roots)
              + "\nfn main() {\n    match std::env::args().nth(1).as_deref() {\n"
              + "".join(f'        Some("{index}") => root_{index}(),\n' for index in range(len(roots)))
              + '        root => panic!("unknown root {root:?}"),\n    }\n}\n')
        return ml, rs

    def corpus_execute(self, roots, programs):
        # Each root's verdict from both targets: the agreed lines, or the
        # outcome that stopped them with its detail.
        verdicts = []
        for index, (constant, _, _, cases) in enumerate(roots):
            runs = {}
            for target, (program, directory) in programs.items():
                try:
                    run = watched([program, str(index)], self.CORPUS_CASE_SECONDS, cwd=directory, env=PLAIN)
                    runs[target] = ("pass" if run.returncode == 0 else "crash", run.stdout.splitlines(),
                                    run.stderr[-2000:])
                except subprocess.TimeoutExpired as stopped:
                    case = len(stopped.output.splitlines())
                    runs[target] = ("timeout", [], f"case {case} of {len(cases)} printed nothing for "
                                                   f"{self.CORPUS_CASE_SECONDS} s")
                except OSError as error:
                    runs[target] = ("crash", [], str(error))
            stopped = [(target, outcome, error) for target, (outcome, _, error) in runs.items() if outcome != "pass"]
            lines = {target: lines for target, (_, lines, _) in runs.items()}
            if stopped:
                outcome = "timeout" if all(outcome == "timeout" for _, outcome, _ in stopped) else "crash"
                verdicts.append((outcome, "; ".join(f"{target} {outcome}: {error.strip()}"
                                                    for target, outcome, error in stopped)))
            elif lines["ml"] != lines["rs"] or len(lines["ml"]) != len(cases):
                verdicts.append(("disagree", " | ".join(f"{target} {lines[target]}" for target in sorted(lines))))
            else:
                verdicts.append(("agree", lines["ml"]))
        return verdicts

    def corpus_kernel(self, universe, roots, verdicts):
        # The kernel's verdict on each agreed root, as one checked theory per
        # root of its concrete equations; a root is checked when every
        # equation is proved by evaluation and simplification within the
        # theory's default search allowance, and unchecked otherwise.
        library = pathlib.Path(__file__).resolve().parents[2] / "src" / "mathematics"
        notation = ("Data.Boolean.Basic", "Data.Char.Basic", "Data.List.Basic", "Data.Maybe.Basic")
        theories = {}
        for index, ((constant, arguments, result, cases), (outcome, lines)) in enumerate(zip(roots, verdicts)):
            if outcome != "agree":
                continue
            # The root's theory and its own imports, so that its rules are
            # visible to the simplifier, the theories of the datatypes its
            # values name, and the notation of the values.
            def owner(name):
                parts = name.split(".")
                return next(".".join(parts[:length]) for length in range(len(parts) - 1, 0, -1)
                            if library.joinpath(*parts[:length]).with_suffix(".grd").exists())
            root = owner(constant)
            text = library.joinpath(*root.split(".")).with_suffix(".grd").read_text()
            imports = {name: "import" for name in re.findall(r"(?m)^\s*(?:open\s+)?import\s+([\w.]+)", text)}
            # Natural arithmetic, order and equality, pairs and the identity
            # function, which generated code reaches through theories the
            # root's own imports need not name, have the simplifier's
            # evaluation rules; the numeral laws let a closed natural be
            # computed on its binary digits, never in successors.
            imports.update({theory: "import" for theory in (
                "Arithmetic.Natural.Addition", "Arithmetic.Natural.Algebra", "Arithmetic.Natural.Basic",
                "Arithmetic.Natural.Decision", "Arithmetic.Natural.Division", "Data.Nat.Equality",
                "Data.Product.Basic", "Function.Basic", "Order.Linear", root)})
            named = set(re.findall(r"[^(), ]+", " ".join(map(str, arguments + [result]))))
            imports.update((owner(head), "import") for head in named & set(universe.datatypes))
            imports.update((owner(builder), "import") for type_ in arguments if universe.built(type_)
                           for builder, _ in universe.builders[str(type_)])
            imports.update((owner(universe.instances[str(type_)]), "import") for type_ in arguments
                           if universe.instance(type_))
            imports.update((name, "open import") for name in notation)
            method = "(try compute; simp)"
            if named & {corpus_values.WORD, corpus_values.DIMENSION}:
                # The numerals naming the widths are types there. Evaluation
                # of a word expression has no work bound and need not end, so
                # the simplifier alone decides it.
                imports["Sets.Finite.Dimension"] = "open import"
                method = "simp"
            lemmas = [f"/// Case {case}.\nlemma case_{case}:\n  shows ({constant}"
                      + "".join(f" ({universe.graded(value, type_)} : {universe.graded_type(type_)})"
                                for value, type_ in zip(values, arguments) if not universe.implicit(type_))
                      + f" : {universe.graded_type(result)}) = {line}\nby {method}\n"
                      for case, (values, line) in enumerate(zip(cases, lines))]
            name = f"Differential.Root{index}"
            theories[index] = name
            self.write(f"Differential/Root{index}.grd",
                       f"/// The computations of {constant} agreed by both native targets.\ntheory {name} where\n\n"
                       + "".join(f"{imports[theory]} {theory}\n" for theory in sorted(imports)) + "\n"
                       + "\n".join(lemmas))
        if not theories:
            return {}, ""
        names = list(theories.values())
        output = ""
        for start in range(0, len(names), self.CORPUS_KERNEL_BATCH):
            try:
                run = watched([CLI, "check", "--root", str(self.root), *names[start:start + self.CORPUS_KERNEL_BATCH]],
                              self.CORPUS_SILENCE_SECONDS, env=PLAIN)
            except subprocess.TimeoutExpired as stopped:
                self.fail(f"the kernel's check printed nothing for {self.CORPUS_SILENCE_SECONDS} s after:\n"
                          + stopped.stderr[-8000:])
            output += run.stdout + run.stderr
        # A root fails by an error or a warning located in its theory; a note,
        # such as one suggesting notation for a term the lemma spells by
        # name, is advice and leaves it checked.
        faulted = set(re.findall(r"(?m)^(?:error|warning)\[[^\]]*\]:.*\n\s*--> (Differential/Root\d+\.grd):", output))
        return ({index: f"checked Differential/Root{index}.grd" in output
                 and f"Differential/Root{index}.grd" not in faulted for index in theories}, output)

    def corpus_differential_ledger(self, roots, untested, verdicts, checked):
        # Counts by outcome for the outcomes ledger, and one row per root.
        rows = [("not-testable", constant, reason) for constant, reason in untested.items()]
        for index, ((constant, _, _, _), (outcome, detail)) in enumerate(zip(roots, verdicts)):
            if outcome == "agree":
                rows.append(("executed-agree-kernel-checked" if checked.get(index) else "executed-agree-unchecked",
                             constant, ""))
            else:
                rows.append((outcome, constant, detail))
        rows.sort(key=lambda row: (row[1], row[0]))
        counts = collections.Counter(outcome for outcome, _, _ in rows)
        reasons = collections.Counter(reason for outcome, _, reason in rows if outcome == "not-testable")
        order = ("executed-agree-kernel-checked", "executed-agree-unchecked", "disagree", "crash", "timeout",
                 "not-testable")
        summary = "".join(f"differential {outcome}: {counts[outcome]}\n" for outcome in order)
        ledger = (summary + "".join(f"not-testable {count}: {reason}\n"
                                    for reason, count in sorted(reasons.items(), key=lambda item: (-item[1], item[0])))
                  + "\n" + "".join(f"{outcome}\t{constant}" + (f"\t{detail}" if outcome == "not-testable" else "") + "\n"
                                   for outcome, constant, detail in rows))
        return summary, ledger, [f"{outcome} {constant}: {detail}" for outcome, constant, detail in rows
                                 if outcome in ("disagree", "crash", "timeout")]

    # Native workloads at a million elements on the default 8 MB main stack:
    # list functions over a million-element list, and the release of a
    # million-deep tree built from the exported constructors. An outcome other
    # than pass is recorded, not failed: the expected file is the ledger of
    # what the generated code cannot yet run.
    def corpus_stress_clients(self, names, link):
        # One program per target taking a workload name; a workload whose
        # functions or types were refused is left out of both. Rust's length
        # only reads its list, so it borrows it, and filter lends its test
        # each entry it keeps. The tree's recursive fields are links of the
        # crate's module `link`.
        ml, rs = names["ml"], names["rs"]
        def published(constant):
            return all(constant in target for target in names.values())
        workloads = {
            "map": (["Data.List.Basic.map", "Data.List.Basic.length"],
                    lambda name: f"ignore ({name['Data.List.Basic.length']} ({name['Data.List.Basic.map']} succ items))",
                    lambda name: f"let _ = {name['Data.List.Basic.length']}(&{name['Data.List.Basic.map']}(&|x: u64| x + 1, items));"),
            "filter": (["Data.List.Basic.filter", "Data.List.Basic.length"],
                       lambda name: f"ignore ({name['Data.List.Basic.length']} "
                                    f"({name['Data.List.Basic.filter']} (fun x -> x mod 2 = 0) items))",
                       lambda name: f"let _ = {name['Data.List.Basic.length']}"
                                    f"(&{name['Data.List.Basic.filter']}(&|x: &u64| x % 2 == 0, items));"),
            "foldl": (["Data.List.Basic.foldl"],
                      lambda name: f"ignore ({name['Data.List.Basic.foldl']} ( + ) 0 items)",
                      lambda name: f"let _ = {name['Data.List.Basic.foldl']}"
                                   "(&|total: u64, x: u64| total.wrapping_add(x), 0, items);"),
            "length": (["Data.List.Basic.length"],
                       lambda name: f"ignore ({name['Data.List.Basic.length']} items)",
                       lambda name: f"let _ = {name['Data.List.Basic.length']}(&items);"),
            # A tree a million levels deep, copied and freed: Rust's links do
            # both a node at a time, where boxes would recurse on the stack.
            "deep": (["Data.Tree.Basic.mirror"],
                     lambda name: (lambda tree: f"ignore (Sys.opaque_identity (List.fold_left (fun tree item -> "
                                                f"{tree}.Node (tree, item, {tree}.Leaf)) {tree}.Leaf items))")(
                         name["Data.Tree.Basic.mirror"].rsplit(".", 1)[0]),
                     lambda name: "let tree = items.iter().fold(BasicTree::Leaf, |tree, item| "
                                  f"BasicTree::Node({link}::Link::new(tree), *item, {link}::Link::new(BasicTree::Leaf)));\n"
                                  "            let copy = tree.clone();\n"
                                  "            drop(tree);\n"
                                  "            drop(copy);"),
        }
        chosen = [workload for workload, (constants, _, _) in workloads.items() if all(map(published, constants))]
        ocaml = ("let items = List.init 1_000_000 Fun.id\n\nlet () =\n  match Sys.argv.(1) with\n"
                 + "".join(f'  | "{workload}" ->\n    {workloads[workload][1](ml)}\n' for workload in chosen)
                 + '  | workload -> failwith ("unknown workload " ^ workload)\n')
        rust = ("use graded_corpus::*;\nuse std::collections::VecDeque;\n\nfn main() {\n"
                "    let items: VecDeque<u64> = (0..1_000_000).collect();\n"
                "    match std::env::args().nth(1).as_deref() {\n"
                + "".join(f'        Some("{workload}") => {{\n            {workloads[workload][2](rs)}\n        }}\n'
                          for workload in chosen)
                + '        workload => panic!("unknown workload {workload:?}"),\n    }\n}\n')
        return chosen, ocaml, rust

class ExportTests(ExportFixture):
    def test_generate_defaults_to_general_typed_pipeline(self):
        self.write("Demo.grd", """theory Demo where
/// Return the supplied value.
def identity : α → α where identity value = value
""")
        profile = self.write("default.toml", """version = 1
theories = ['Demo']
roots = ['Demo.identity']
[targets.ml]
profile = 'ocaml-5.5-v1'
[targets.rs]
profile = 'rust-2024-v1'
""")
        package, report, events = self.root / "default", self.root / "default.json", self.root / "default.jsonl"
        arguments = ["export", "generate", "--root", str(self.root), "--profile", str(profile),
                     "--external-contract", "--output", str(package), "--json", str(report),
                     "--events", str(events), "--jobs", "1"]
        arguments.append("--validate")
        run = self.run_cli(*arguments)
        self.assertEqual(run.returncode, 0, run.stderr)
        summary = json.loads(report.read_text())
        for target in summary["targets"]:
            generation = target["generation"]
            self.assertTrue(generation["successful"])
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["nativeModelChecked"])
            self.assertFalse(generation["serializedBytesChecked"])
            self.assertEqual(len(generation["functional"]["items"]), 1)
            sources = generation["plan"]["inputs"]["sources"]
            self.assertEqual({source["theory"] for source in sources}, {"Demo", "Foundation"})
        for path in ("ml/graded.ml", "ml/graded.mli", "rs/lib.rs"):
            self.assertIn("Return the supplied value.", (package / path).read_text())
        transitions = [json.loads(line)["event"] for line in events.read_text().splitlines()]
        self.assertTrue(any(event.get("kind") == "functional" and event["state"] == "source-certified"
                            for event in transitions))
        self.run_native_clients(package, """open Graded
let () = assert (identity 42 = 42); assert (identity "value" = "value")
""", """include!("lib.rs");
struct NoClone(u32);
fn main() { assert_eq!(identity(NoClone(42)).0, 42); }
""")

    def test_generate_validates_by_default_and_warns_loudly_without_a_compiler(self):
        self.write("Demo.grd", """theory Demo where
/// Return the supplied value.
def identity : α → α where identity value = value
""")
        profile = self.write("validated-by-default.toml", """version = 1
theories = ['Demo']
roots = ['Demo.identity']
[targets.ml]
profile = 'ocaml-5.5-v1'
""")
        def generate(name, *options, path=None):
            package, report = self.root / name, self.root / (name + ".json")
            arguments = ["export", "generate", "--root", str(self.root), "--profile", str(profile),
                         "--external-contract", "--output", str(package), "--json", str(report), "--jobs", "1", *options]
            if path is None:
                run = self.run_cli(*arguments)
            else:
                run = subprocess.run([CLI, *arguments], capture_output=True, text=True, timeout=PATIENCE,
                                     env=dict(PLAIN, PATH=str(path)))
            return run, package, json.loads(report.read_text()) if report.exists() else None
        run, package, report = generate("found")
        self.assertEqual(run.returncode, 0, run.stderr)
        validation = json.loads((package / "graded-manifest.json").read_text())["validation"]
        self.assertTrue(validation["requested"] and validation["validated"], validation)
        self.assertEqual(validation["skipped"], [])
        self.assertTrue(all(row["validation"]["validated"] for row in report["validation"]))
        none = self.root / "no-compilers"
        none.mkdir()
        run, package, report = generate("missing", path=none)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("published WITHOUT being compiled or validated", run.stderr)
        validation = json.loads((package / "graded-manifest.json").read_text())["validation"]
        self.assertFalse(validation["validated"])
        self.assertEqual([entry["target"] for entry in validation["skipped"]], ["ml"])
        self.assertEqual([entry["target"] for entry in report["validationSkipped"]], ["ml"])
        run, package, report = generate("demanded", "--validate", path=none)
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertFalse(package.exists())
        run, package, report = generate("declined", "--no-validate", path=none)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertNotIn("WITHOUT", run.stderr)
        self.assertFalse(json.loads((package / "graded-manifest.json").read_text())["validation"]["requested"])

    def test_functional_whole_case_leaves_use_original_selected_equations(self):
        self.copy_library_theories()
        self.write("CaseClient.grd", """theory CaseClient where
data flag = Off | On
data packet = Single flag | Double flag flag
def flip : flag → flag where flip value = (case value of Off ⇒ On | On ⇒ Off)
def choose : packet → flag where choose value = (case value of Single field ⇒ field |
  Double first second ⇒ (case first of Off ⇒ second | On ⇒ Off))
lemma packet_case_self:
  shows packet.case single double value = packet.case single double value
by simp
""")
        profile = self.write("cases.toml", """version = 1
theories = ['CaseClient']
roots = ['CaseClient.flip', 'CaseClient.choose']
[targets.ml]
profile = 'ocaml-5.5-v1'
[targets.rs]
profile = 'rust-2024-v1'
""")
        package, report = self.root / "cases", self.root / "cases.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(package),
                           "--json", str(report), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        for target in json.loads(report.read_text())["targets"]:
            generation = target["generation"]
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["nativeModelChecked"])
            self.assertFalse(generation["serializedBytesChecked"])
        self.run_native_clients(package, """open Graded
let flag value = if value then On else Off
let () = List.iter (fun first ->
  assert ((flip (flag first) = On) = not first);
  assert ((choose (Single (flag first)) = On) = first);
  List.iter (fun second ->
    assert ((choose (Double (flag first, flag second)) = On) = (not first && second))
  ) [false; true]
) [false; true]
""", """include!("lib.rs");
fn main() {
    let flag = |value| if value { Flag::On } else { Flag::Off };
    for first in [false, true] {
        assert_eq!(matches!(flip(flag(first)), Flag::On), !first);
        assert_eq!(matches!(choose(Packet::Single(flag(first))), Flag::On), first);
        for second in [false, true] {
            assert_eq!(matches!(choose(Packet::Double(flag(first), flag(second))), Flag::On), !first && second);
        }
    }
}
""")
        profile.write_text(profile.read_text().replace("[targets.ml]", """[implementations.self_case]
constant = 'CaseClient.packet.case'
equations = ['CaseClient.packet_case_self']
[targets.ml]
implementations = ['self_case']
""").replace("[targets.rs]", "[targets.rs]\nimplementations = ['self_case']"))
        rejected, rejected_report = self.root / "rejected", self.root / "rejected.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(rejected),
                           "--json", str(rejected_report), "--jobs", "1")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("export.case.coverage", rejected_report.read_text())
        self.assertFalse(rejected.exists())

    def test_default_existing_product_swap_uses_checked_application_eta(self):
        self.copy_library_theories("Data.Product.Basic", "Language.Extraction.Mappings.Product")
        profile = self.write("default-swap.toml", """version = 1
theories = ['Data.Product.Basic', 'Language.Extraction.Mappings.Product']
roots = ['Data.Product.Basic.swap']
world = 'I'
[targets.ml]
profile = 'ocaml-5.5-v1'
mappings = ['Language.Extraction.Mappings.Product.tuple']
[targets.rs]
profile = 'rust-2024-v1'
mappings = ['Language.Extraction.Mappings.Product.tuple']
""")
        package, report = self.root / "default-swap", self.root / "default-swap.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(package),
                           "--json", str(report), "--jobs", "1", "--artefacts", "cache")
        self.assertEqual(run.returncode, 0, run.stderr)
        targets = json.loads(report.read_text())["targets"]
        self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
        for target in targets:
            generation = target["generation"]
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["certified"])
            self.assertEqual(generation["roots"][0]["state"], "serialized")
            node = next(symbol for symbol in generation["plan"]["symbols"] if symbol["constant"] == "Data.Product.Basic.swap")
            self.assertIsNone(node["implementation"])
            self.assertEqual(node["normalisation"]["kind"], "named-function-alias-eta")
            self.assertEqual(node["normalisation"]["originalEquationGroups"], 1)
        self.run_native_clients(package, """open Graded
let () =
  assert (swap ("graded", 37) = (37, "graded"));
  assert (swap (swap ("graded", 37)) = ("graded", 37))
""", """include!("lib.rs");
fn main() {
    let (number, text) = swap(&(String::from("graded"), 37));
    assert_eq!((number, text), (37, String::from("graded")));
    let (text, number) = swap(&swap(&(String::from("graded"), 37)));
    assert_eq!((text, number), (String::from("graded"), 37));
}
""")

    def test_functional_datatype_docs_survive_private_imports(self):
        self.copy_library_theories()
        self.write("Hidden.grd", """theory Hidden where
/// A value declared behind a private import.
data flag
  /// The hidden constructor documentation.
  = Flag
""")
        self.write("Middle.grd", """theory Middle where
import Hidden
/// An exported wrapper around the hidden datatype.
data wrapped = Wrap Hidden.flag
""")
        self.write("Example.grd", """theory Example where
import Middle
/// Preserve the supplied wrapper.
def keep : Middle.wrapped → Middle.wrapped where keep value = value
""")
        profile = self.write("private-docs.toml", """version = 1
theories = ["Example"]
roots = ["Example.keep"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.rs]
profile = "rust-2024-v1"
""")
        output = self.root / "private-docs"
        report = self.root / "inputs.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output),
                           "--json", str(report), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        inventories = [target["generation"]["plan"]["inputs"] for target in json.loads(report.read_text())["targets"]]
        manifest = json.loads((output / "graded-manifest.json").read_text())
        self.assertEqual(inventories, [target["generation"]["plan"]["inputs"] for target in manifest["targets"]])
        prelude = {"Prelude." + path.stem for path in (self.root / "Prelude").glob("*.grd")}
        for inputs in inventories:
            self.assertEqual(inputs["basis"], "checked-loader-snapshots")
            self.assertEqual(inputs["digestAlgorithm"], "BLAKE2b-256")
            sources = {entry["theory"]: entry for entry in inputs["sources"]}
            self.assertEqual(set(sources), {"Foundation", "Example", "Middle", "Hidden"} | prelude)
            self.assertEqual(sources["Foundation"]["kind"], "built-in")
            self.assertIsNone(sources["Foundation"]["snapshot"])
            self.assertCountEqual(sources["Middle"]["imports"], ["Hidden", "Prelude.Prelude"])
            for name in ("Example", "Middle", "Hidden"):
                entry = sources[name]
                source = self.root / (name + ".grd")
                self.assertEqual(entry["kind"], "source")
                self.assertEqual(entry["snapshot"]["digest"], hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest())
                self.assertEqual(entry["snapshot"]["bytes"], len(source.read_bytes()))
                self.assertEqual(entry["snapshot"]["version"], 0)
        for path in (output / "ml" / "graded.ml", output / "ml" / "graded.mli", output / "rs" / "lib.rs"):
            text = path.read_text()
            self.assertIn("A value declared behind a private import.", text)
            self.assertIn("The hidden constructor documentation.", text)
            self.assertIn("An exported wrapper around the hidden datatype.", text)
            self.assertIn("Preserve the supplied wrapper.", text)

    def test_functional_generation_preserves_helpers_types_and_constructor_docs(self):
        self.copy_library_theories()
        self.write("Example.grd", """theory Example where
/// Two native values.
data bit
  /// The lower value.
  = Zero
  /// The upper value.
  | One
/// Exchange the values.
fun flip : bit → bit where flip Zero = One | flip One = Zero
/// Apply the exchange twice.
def twice : bit → bit where twice value = flip (flip value)
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.twice"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.symbols."Example.twice"]
parameters = ["input_flag"]
[targets.ml.symbols."Example.flip"]
parameters = ["matched_flag"]
[targets.ml.datatypes."Example.bit"]
name = "flag"
constructors = [["Example.Zero", "Off"], ["Example.One", "On"]]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.symbols."Example.twice"]
name = "apply_twice"
parameters = ["input_flag"]
[targets.rs.symbols."Example.flip"]
parameters = ["matched_flag"]
[targets.rs.datatypes."Example.bit"]
name = "Flag"
constructors = [["Example.Zero", "Off"], ["Example.One", "On"]]
""")
        output, report, events = (self.root / name for name in ("generated", "generation.json", "events.jsonl"))
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output),
                           "--json", str(report), "--events", str(events), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        ocaml = (output / "ml" / "graded.ml").read_text()
        interface = (output / "ml" / "graded.mli").read_text()
        rust = (output / "rs" / "lib.rs").read_text()
        self.assertIn("type flag", ocaml)
        self.assertIn("let twice input_flag", ocaml)
        self.assertIn("flip (flip input_flag)", ocaml)
        self.assertIn("let flip matched_flag", ocaml)
        self.assertNotIn("val flip", interface)
        self.assertIn("pub enum Flag", rust)
        self.assertIn("pub fn apply_twice", rust)
        self.assertIn("pub fn apply_twice(input_flag: Flag)", rust)
        self.assertIn("fn flip(matched_flag: Flag)", rust)
        self.assertIn("Flag::Off", rust)
        for text in (ocaml, interface, rust):
            self.assertIn("The lower value.", text)
            self.assertIn("Two native values.", text)
        result = json.loads(report.read_text())
        for target in result["targets"]:
            generation = target["generation"]
            self.assertTrue(generation["successful"])
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["nativeModelChecked"])
            self.assertFalse(generation["certified"])
            self.assertEqual(len(generation["functional"]["items"]), 2)
            self.assertEqual(len(generation["nativeStates"]), 4)
            self.assertTrue(all(event["state"] == "serialized" for event in generation["nativeStates"]))
        transitions = [json.loads(line)["event"] for line in events.read_text().splitlines()]
        self.assertTrue(any(event["kind"] == "functional" and event["recovery"] and
                            "sourceClause" in event["recovery"] for event in transitions))
        self.assertTrue(any(event["kind"] == "native-functional" and event["state"] == "lowering"
                            for event in transitions))
        manifest = json.loads((output / "graded-manifest.json").read_text())
        self.assertTrue(manifest["candidateBytesCompared"])
        self.assertFalse(manifest["certified"])

    def test_functional_recursion_uses_a_profile_only_model_context(self):
        self.copy_library_theories("Language.Extraction.Recursion")
        self.write("Example.grd", 'theory Example where\n\n/// A finite recursive record used by generated clients.\ndata spine = Stop | Next spine\n\n/// Preserve every constructor of the supplied record.\nfun copy : spine → spine where\n  copy Stop = Stop |\n  copy (Next rest) = Next (copy rest)\n\n/// Its selected code equations may use a recursive constructor copy.\ndef selected_copy : spine → spine where\n  selected_copy value = value\n\nlemma selected_stop:\n  shows selected_copy Stop = Stop\nby (simp add: selected_copy.def)\n\nlemma selected_next:\n  shows selected_copy (Next rest) = Next (selected_copy rest)\nby (simp add: selected_copy.def)\n\nlemma selected_loop:\n  shows selected_copy value = selected_copy value\nby simp\n\nfun append : spine → spine → spine where\n  append Stop suffix = suffix |\n  append (Next rest) suffix = Next (append rest suffix)\n')
        profile = self.write("recursion.toml", """version = 1
theories = ["Example", "Language.Extraction.Recursion"]
roots = ["Example.copy", "Example.selected_copy", "Example.append"]
[implementations.copy]
constant = "Example.selected_copy"
equations = ["Example.selected_stop", "Example.selected_next"]
[targets.ml]
profile = "ocaml-5.5-v1"
implementations = ["copy"]
[targets.ml.datatypes."Example.spine"]
modules = ["Model"]
[targets.ml.symbols."Example.copy"]
modules = ["Api"]
[targets.ml.symbols."Example.selected_copy"]
modules = ["Api"]
[targets.ml.symbols."Example.append"]
modules = ["Api"]
""")

        def generate(directory):
            output = self.root / directory
            report = self.root / (directory + ".json")
            events = self.root / (directory + ".jsonl")
            run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                               "--external-contract", "--no-validate", "--output", str(output),
                               "--json", str(report), "--events", str(events), "--jobs", "1", "--artefacts", "cache")
            return run, output, json.loads(report.read_text()), events

        run, output, report, events = generate("recursive")
        self.assertEqual(run.returncode, 0, run.stderr)
        implementation = (output / "ml" / "graded.ml").read_text()
        interface = (output / "ml" / "graded.mli").read_text()
        self.assertIn("let[@tail_mod_cons] rec copy", implementation)
        self.assertIn("let[@tail_mod_cons] rec selected_copy", implementation)
        self.assertIn("let[@tail_mod_cons] rec append", implementation)
        self.assertIn("Preserve every constructor", implementation)
        self.assertIn("val copy : Model.spine -> Model.spine", interface)
        self.assertNotIn("computation", implementation)
        generation = report["targets"][0]["generation"]
        inputs = generation["plan"]["inputs"]
        sources = {entry["theory"]: entry for entry in inputs["sources"]}
        model = self.root / "Language/Extraction/Recursion.grd"
        self.assertEqual(sources["Language.Extraction.Recursion"]["snapshot"]["digest"],
                         hashlib.blake2b(model.read_bytes(), digest_size=32).hexdigest())
        self.assertIn("Prelude.Prelude", sources["Example"]["imports"])
        manifest = json.loads((output / "graded-manifest.json").read_text())
        self.assertEqual(inputs, manifest["targets"][0]["generation"]["plan"]["inputs"])
        self.assertTrue(generation["sourceCertified"])
        self.assertFalse(generation["nativeModelChecked"])
        self.assertFalse(generation["serializedBytesChecked"])
        items = generation["functional"]["items"]
        self.assertEqual(len(items), 3)
        self.assertTrue(all(item["recursion"]["state"] == "source-call-model-certified" for item in items))
        transitions = [json.loads(line)["event"] for line in events.read_text().splitlines()]
        self.assertEqual(sum(event.get("state") == "recursion-certified" for event in transitions), 3)
        self.assertTrue(all(event["state"] == "serialized" for event in generation["nativeStates"]))
        native = output / "ml"
        (native / "client.ml").write_text("""open Graded
let rec make = function 0 -> Model.Stop | n -> Model.Next (make (n - 1))
let () = List.iter (fun depth -> let input = make depth in
  assert (Api.copy input = input); assert (Api.selected_copy input = input);
  assert (Api.append input (make 3) = make (depth + 3))) [0; 1; 30]
""")
        compiled = subprocess.run([self.native_compiler("ml"), "graded.mli", "graded.ml", "client.ml", "-o", "client"],
                                  cwd=native, capture_output=True, text=True, timeout=PATIENCE)
        self.assertEqual(compiled.returncode, 0, compiled.stderr)
        executed = subprocess.run([str(native / "client")], capture_output=True, text=True, timeout=PATIENCE)
        self.assertEqual(executed.returncode, 0, executed.stderr)
        profile.write_text(profile.read_text().replace(
            'equations = ["Example.selected_stop", "Example.selected_next"]',
            'equations = ["Example.selected_loop"]'))
        run, output, report, events = generate("rejected")
        self.assertEqual(run.returncode, 1, run.stderr)
        generation = report["targets"][0]["generation"]
        self.assertTrue(generation["sourceCertified"])
        self.assertIn("export.recursion.decrease", json.dumps(generation))
        self.assertIn("export.functional.recursion", json.dumps(generation))
        self.assertFalse((output / "ml" / "graded.ml").exists())
        self.assertTrue(all(event["state"] in ("blocked", "failed") for event in generation["nativeStates"]))

    def test_functional_ocaml_places_multiple_compilation_units(self):
        self.copy_library_theories("Language.Extraction.Recursion")
        self.write("Example.grd", """theory Example where
/// Bits transported across compilation units.
data bit = Zero | One
/// A shared polymorphic container.
data box α = Box α
fun unbox : box α → α where unbox (Box value) = value
/// Exchange a bit.
fun flip : bit → bit where flip Zero = One | flip One = Zero
/// Apply [`flip`] twice.
def twice : bit → bit where twice value = flip (flip value)
data spine = Stop | Next spine
/// Copy a recursive value in its selected compilation unit.
fun copy : spine → spine where copy Stop = Stop | copy (Next rest) = Next (copy rest)
""")
        text = """version = 1
theories = ["Example", "Language.Extraction.Recursion"]
roots = ["Example.twice", "Example.copy", "Example.unbox"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.datatypes."Example.bit"]
file = "types/model.ml"
modules = ["Bits"]
[targets.ml.datatypes."Example.box α"]
file = "types/model.ml"
modules = ["Containers"]
[targets.ml.datatypes."Example.spine"]
file = "types/model.ml"
modules = ["Recursive"]
[targets.ml.symbols."Example.flip"]
file = "ops.ml"
modules = ["Logic"]
visibility = "public"
[targets.ml.symbols."Example.unbox"]
file = "ops.ml"
modules = ["Logic"]
[targets.ml.symbols."Example.copy"]
file = "ops.ml"
modules = ["Logic"]
[targets.ml.symbols."Example.twice"]
file = "api.ml"
modules = ["Public"]
"""
        profile = self.write("units.toml", text)
        compiler = self.native_compiler("ml")

        def generate(directory):
            output = self.root / directory
            report = self.root / (directory + ".json")
            arguments = ["export", "generate", "--root", str(self.root), "--profile", str(profile),
                         "--external-contract", "--output", str(output),
                         "--json", str(report), "--jobs", "1", "--artefacts", "cache"]
            arguments += ["--validate", "--compiler", compiler]
            run = self.run_cli(*arguments)
            return run, output, json.loads(report.read_text())

        run, output, report = generate("units")
        self.assertEqual(run.returncode, 0, run.stderr)
        model = (output / "ml/types/model.ml").read_text()
        ops = (output / "ml/ops.ml").read_text()
        api = (output / "ml/api.ml").read_text()
        interface = (output / "ml/api.mli").read_text()
        self.assertIn("module Bits = struct", model)
        self.assertNotIn("module Model = struct", model)
        self.assertIn("Model.Bits.Zero", ops)
        self.assertIn("let[@tail_mod_cons] rec copy", ops)
        self.assertIn("Ops.Logic.flip (Ops.Logic.flip value)", api)
        self.assertIn("Apply [Ops.Logic.flip] twice.", api)
        self.assertIn("val twice : Model.Bits.bit -> Model.Bits.bit", interface)
        self.assertIn("## Model.Bits.bit", (output / "ml/graded-docs.md").read_text())
        manifest = json.loads((output / "graded-manifest.json").read_text())
        sources = [entry["path"][3:] for entry in manifest["artifacts"] if entry["role"] == "source"]
        self.assertEqual(sources, ["types/model.ml", "ops.ml", "api.ml"])
        directory = output / "ml"
        def command(arguments):
            completed = subprocess.run([compiler, "-I", "types", "-I", ".", *arguments], cwd=directory,
                                       capture_output=True, text=True, timeout=PATIENCE)
            self.assertEqual(completed.returncode, 0, completed.stderr)
        for path in sources:
            command(["-c", str(pathlib.Path(path).with_suffix(".mli"))])
        for path in sources:
            command(["-c", path])
        (directory / "client.ml").write_text("""let rec make = function
  | 0 -> Model.Recursive.Stop | n -> Model.Recursive.Next (make (n - 1))
let () = assert (Api.Public.twice Model.Bits.One = Model.Bits.One);
  assert (Ops.Logic.copy (make 20) = make 20);
  assert (Ops.Logic.unbox (Model.Containers.Box Model.Bits.One) = Model.Bits.One);
  assert (Ops.Logic.unbox (Model.Containers.Box "payload") = "payload")
""")
        command([*(str(pathlib.Path(path).with_suffix(".cmo")) for path in sources), "client.ml", "-o", "client"])
        executed = subprocess.run([str(directory / "client")], capture_output=True, text=True, timeout=PATIENCE)
        self.assertEqual(executed.returncode, 0, executed.stderr)
        profile.write_text(text.replace('visibility = "public"', 'visibility = "private"'))
        run, output, report = generate("private-helper")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("export.functional.visibility", json.dumps(report))
        self.assertIn("Ops.Logic.flip", json.dumps(report))
        self.assertIn("same compilation unit", json.dumps(report))
        self.assertFalse((output / "ml/api.ml").exists())
        profile.write_text(text.replace('file = "types/model.ml"\nmodules = ["Bits"]',
                                        'file = "api.ml"\nmodules = ["Bits"]'))
        run, output, report = generate("cycle")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("export.functional.layout.cycle", json.dumps(report))
        profile.write_text(text.replace('file = "types/model.ml"\nmodules = ["Recursive"]',
                                        'file = "other/model.ml"\nmodules = ["Recursive"]'))
        run, output, report = generate("duplicate-unit")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("export.build.units", json.dumps(report))

    def test_functional_ocaml_shares_polymorphic_datatype_declarations(self):
        self.copy_library_theories()
        self.write("Example.grd", """theory Example where
data bit = Zero | One
data spine = Stop | Next spine
/// Container documentation.
data box α
  /// Constructor documentation.
  = Box α
def bit_box : box bit where bit_box = Box One
def spine_box : box spine where spine_box = Box (Next Stop)
fun unbox : box α → α where unbox (Box value) = value
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.bit_box", "Example.spine_box", "Example.unbox"]
[targets.ml]
profile = "ocaml-5.5-v1"
""")
        output, report = (self.root / name for name in ("generated", "generation.json"))
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output),
                           "--json", str(report), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        implementation = (output / "ml" / "graded.ml").read_text()
        interface = (output / "ml" / "graded.mli").read_text()
        companion = (output / "ml" / "graded-docs.md").read_text()
        self.assertEqual(implementation.count("type 'a box ="), 1)
        self.assertEqual(implementation.count("Box of"), 1)
        self.assertEqual(companion.count("## box\n"), 1)
        self.assertEqual(companion.count("## box.Box\n"), 1)
        self.assertIn("val bit_box : bit box", interface)
        self.assertIn("val spine_box : spine box", interface)
        generation = json.loads(report.read_text())["targets"][0]["generation"]
        self.assertTrue(generation["sourceCertified"])
        self.assertFalse(generation["certified"])
        self.assertTrue(all(event["state"] == "serialized" for event in generation["nativeStates"]))
        profile.write_text(profile.read_text() + """
[targets.ml.datatypes."Example.box Example.bit"]
generic = true
name = "container"
constructors = [["Example.Box", "Pack"]]
""")
        configured = self.root / "configured"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(configured),
                           "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        implementation = (configured / "ml" / "graded.ml").read_text()
        interface = (configured / "ml" / "graded.mli").read_text()
        self.assertEqual(implementation.count(" container ="), 1)
        self.assertEqual(implementation.count("Pack of"), 1)
        self.assertNotIn("Box of", implementation)
        self.assertIn("val bit_box : bit container", interface)
        self.assertIn("val spine_box : spine container", interface)

    def test_functional_ocaml_places_nested_modules_and_breaks_layout_cycles_into_pieces(self):
        self.copy_library_theories()
        self.write("Example.grd", """theory Example where
/// Native bit documentation.
data bit = Zero | One
fun flip : bit → bit where flip Zero = One | flip One = Zero
/// Applies the helper twice.
def twice : bit → bit where twice value = flip (flip value)
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.twice"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.datatypes."Example.bit"]
modules = ["Model", "Bits"]
[targets.ml.symbols."Example.flip"]
modules = ["Operations"]
[targets.ml.symbols."Example.twice"]
modules = ["Api", "Bits"]
""")
        def generate(directory):
            output = self.root / directory
            report = self.root / (directory + ".json")
            run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                               "--external-contract", "--no-validate", "--output", str(output),
                               "--json", str(report), "--jobs", "1")
            return run, output, json.loads(report.read_text())
        run, output, report = generate("modules")
        self.assertEqual(run.returncode, 0, run.stderr)
        implementation = (output / "ml" / "graded.ml").read_text()
        interface = (output / "ml" / "graded.mli").read_text()
        self.assertIn("module Model = struct", implementation)
        self.assertIn("Operations.flip (Operations.flip value)", implementation)
        self.assertLess(implementation.index("module Operations"), implementation.index("module Api"))
        self.assertIn("module Api : sig", interface)
        self.assertIn("val twice : Model.Bits.bit -> Model.Bits.bit", interface)
        self.assertNotIn("module Operations", interface)
        self.assertIn("Native bit documentation.", interface)
        self.assertIn("## Model.Bits.bit\n", (output / "ml" / "graded-docs.md").read_text())
        generation = report["targets"][0]["generation"]
        self.assertTrue(generation["sourceCertified"])
        self.assertFalse(generation["certified"])
        self.assertTrue(all(event["state"] == "serialized" for event in generation["nativeStates"]))
        # Moving the API datatype into Api makes Operations depend on Api,
        # while Api's actual function body still needs Operations. Api is
        # then placed in pieces: the datatype's piece comes before
        # Operations, and the later piece includes it.
        profile.write_text(profile.read_text().replace('modules = ["Model", "Bits"]', 'modules = ["Api"]'))
        run, output, report = generate("cycle")
        self.assertEqual(run.returncode, 0, run.stderr)
        implementation = (output / "ml" / "graded.ml").read_text()
        self.assertLess(implementation.index("type bit = Zero | One"), implementation.index("module Operations"))
        self.assertLess(implementation.index("module Operations"), implementation.index("module Api = struct"))
        self.assertRegex(implementation, r"module Api = struct\n  include Api_part_\d+\n")
        self.assertIn("Operations.flip (Operations.flip value)", implementation)

    def test_functional_ocaml_preserves_separate_type_and_value_namespaces(self):
        self.write("Example.grd", """theory Example where
data box α = Box α
fun unbox : box α → α where unbox (Box value) = value
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.unbox"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.symbols."Example.unbox"]
name = "box"
parameters = ["value"]
""")
        output = self.root / "generated"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output),
                           "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        interface = (output / "ml" / "graded.mli").read_text()
        self.assertIn("'a box =", interface)
        self.assertIn("val box : 'a box -> 'a", interface)
        self.assertNotIn("box_1", interface)

    def generate_rust_library(self, profile, directory):
        output = self.root / directory
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        return (output / "rs" / "lib.rs").read_text()

    def test_functional_rust_single_constructor_data_uses_native_structs(self):
        self.write("Example.grd", """theory Example where
/// Two copies of a value.
data pair α = Pair α α
/// Duplicate the input.
def duplicate : α → pair α where duplicate value = Pair value value
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.duplicate"]
[targets.rs]
profile = "rust-2024-v1"
""")
        rust = self.generate_rust_library(profile, "generated")
        self.assertIn("pub struct Pair<", rust)
        self.assertIn("(pub T, pub T);", rust)
        self.assertIn("Pair(value.clone(), value)", rust)
        self.assertNotIn("Pair::Pair", rust)
        self.assertEqual(rust.count("Two copies of a value."), 1)
        profile.write_text(profile.read_text() + """
[targets.rs.datatypes."Example.pair α"]
name = "Product"
constructors = [["Example.Pair", "Build"]]
""")
        rust = self.generate_rust_library(profile, "renamed")
        self.assertIn("pub enum Product<", rust)
        self.assertIn("Product::Build(value.clone(), value)", rust)

    def test_functional_rust_shares_generic_containers_across_concrete_apis(self):
        # Enumerations use the prelude's numerals to number their constructors.
        self.copy_library_theories()
        self.write("Example.grd", """theory Example where
data bit = Off | On
data spine = End | Next spine
/// A shared container.
data box α = Box α
def bit_box : box bit where bit_box = Box Off
def spine_box : box spine where spine_box = Box (Next End)
fun unwrap : box α → α where unwrap (Box value) = value
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.bit_box", "Example.spine_box", "Example.unwrap"]
[targets.rs]
profile = "rust-2024-v1"
""")

        rust = self.generate_rust_library(profile, "generated")
        self.assertEqual(rust.count("pub struct Box<T>"), 1)
        self.assertEqual(rust.count("A shared container."), 1)
        self.assertIn("fn bit_box() -> Box<Bit>", rust)
        self.assertIn("fn spine_box() -> Box<Spine>", rust)
        profile.write_text(profile.read_text() + """
[targets.rs.datatypes."Example.box Example.bit"]
generic = true
name = "Container"
constructors = [["Example.Box", "Pack"]]
""")
        rust = self.generate_rust_library(profile, "configured")
        self.assertEqual(rust.count("pub enum Container<T>"), 1)
        self.assertNotIn("pub struct Box<", rust)
        self.assertIn("fn bit_box() -> Container<Bit>", rust)
        self.assertIn("fn spine_box() -> Container<Spine>", rust)
        self.assertIn("Container::Pack", rust)
        profile.write_text(profile.read_text() + """
modules = ["model", "boxes"]
[targets.rs.datatypes."Example.bit"]
name = "Value"
modules = ["model", "bits"]
[targets.rs.datatypes."Example.spine"]
name = "Value"
modules = ["model", "spines"]
[targets.rs.symbols."Example.bit_box"]
name = "new"
modules = ["api", "bits"]
[targets.rs.symbols."Example.spine_box"]
name = "new"
modules = ["api", "spines"]
[targets.rs.symbols."Example.unwrap"]
modules = ["api"]
""")
        rust = self.generate_rust_library(profile, "modules")
        self.assertEqual(rust.count("pub enum Value"), 2)
        self.assertEqual(rust.count("pub fn new()"), 2)
        self.assertIn("pub mod api", rust)
        self.assertIn("pub mod model", rust)
        # Items two modules away are imported from the crate root.
        self.assertEqual(rust.count("use crate::model::boxes::Container;"), 2)
        self.assertIn("use crate::model::bits::Value;", rust)
        self.assertIn("use crate::model::spines::Value;", rust)
        self.assertEqual(rust.count("pub fn new() -> Container<Value> {"), 2)

    def test_functional_rust_callbacks_use_native_call_traits_without_cloning(self):
        self.copy_library_theories()
        self.write("Example.grd", """theory Example where
data flag = No | Yes
def apply : (α → β) → α → β where apply operation value = operation value
def repeat : (α → α) → α → α where repeat operation value = operation (operation value)
def forward : (α → α) → α → α where forward operation value = repeat operation value
def inline : α → α where inline value = repeat (λitem : α. item) value
def captured : flag → flag where captured value = repeat (λignored : flag. value) value
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.apply", "Example.repeat", "Example.forward", "Example.inline", "Example.captured"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.symbols."Example.apply"]
parameters = ["callback", "value"]
modules = ["api"]
[targets.rs.symbols."Example.repeat"]
modules = ["api"]
[targets.rs.symbols."Example.forward"]
modules = ["api"]
[targets.rs.symbols."Example.inline"]
modules = ["api"]
[targets.rs.symbols."Example.captured"]
modules = ["api"]
""")
        output = self.root / "callbacks"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output),
                           "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        rust = (output / "rs" / "lib.rs").read_text()
        self.assertIn("pub mod api", rust)
        self.assertIn("fn apply<T, U, F: FnOnce(T) -> U>(callback: F, value: T)", rust)
        self.assertIn("callback(value)", rust)
        self.assertIn("fn repeat<T, F: Fn(T) -> T>", rust)
        self.assertIn("fn forward<T, F: Fn(T) -> T>", rust)
        self.assertIn("repeat(&operation, value)", rust)
        self.assertIn("|item: T| item", rust)
        self.assertIn("move |_ignored: super::Flag| value", rust)
        self.assertNotIn(".clone()", rust)
        self.assertNotIn("Box", rust)

    def test_functional_rust_owned_captures_clone_only_when_retained(self):
        self.write("Example.grd", """theory Example where
def apply : (α → β) → α → β where apply operation value = operation value
def repeat : (α → α) → α → α where repeat operation value = operation (operation value)
def owned : α → β → α where owned value other = apply (λignored : β. value) other
def retained : α → α where retained value = apply (λignored : α. value) value
def repeated : α → α where repeated value = repeat (λignored : α. value) value
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.owned", "Example.retained", "Example.repeated"]
[targets.rs]
profile = "rust-2024-v1"
""")
        output = self.root / "closures"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output),
                           "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        rust = (output / "rs" / "lib.rs").read_text()
        self.assertIn("fn owned<T, U>(value: T, other: U) -> T", rust)
        self.assertIn("fn retained<T: Clone>", rust)
        self.assertIn("fn repeated<T: Clone>", rust)
        self.assertIn("let value = value.clone();\n            move |_ignored: T| value\n", rust)
        self.assertIn("move |_ignored: T| value.clone()", rust)
        self.assertNotIn("Box", rust)

    def test_functional_rust_callback_captures_move_and_borrow(self):
        self.write("Example.grd", """theory Example where
def apply : (α → α) → α → α where apply operation value = operation value
def once : (α → α) → α → α where once operation value = apply (λitem : α. operation item) value
def retained : (α → α) → α → α where
  retained operation value = apply (λitem : α. operation item) (operation value)
""")
        profile = self.write("functional.toml", """version = 1
theories = ["Example"]
roots = ["Example.once", "Example.retained"]
[targets.rs]
profile = "rust-2024-v1"
""")
        output = self.root / "callbacks"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(output),
                           "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        rust = (output / "rs" / "lib.rs").read_text()
        self.assertIn("fn once<T, F: FnOnce(T) -> T>", rust)
        self.assertIn("fn retained<T, F: Fn(T) -> T>", rust)
        self.assertIn("let operation = &operation;\n            move |item: T|", rust)
        self.assertNotIn(".clone()", rust)

    def prepare_boolean(self):
        self.copy_library_theories("Language.Extraction.BooleanOperators", "Language.Extraction.Mappings.Boolean")
        self.write("Example.grd", "theory Example where\nopen import Data.Boolean.Basic\n"
                   "import Language.Extraction.Mappings.Boolean\n"
                   "/// Both inputs hold.\n"
                   "def both : bool → bool → bool where both left right = (if left then right else False)\n")
        return self.write("native.toml", "version = 1\ntheories = ['Example']\nroots = ['Example.both']\n"
                          "[targets.ml]\nprofile = 'ocaml-5.5-v1'\nmappings = ['Language.Extraction.Mappings.Boolean.boolean']\n"
                          "[targets.rs]\nprofile = 'rust-2024-v1'\nmappings = ['Language.Extraction.Mappings.Boolean.boolean']\n"
                          "[targets.rs.symbols.'Example.both']\nname = 'conjunction'\n"
                          "modules = ['logic']\nvisibility = 'crate'\nparameters = ['a', 'b']\n")

    def test_library_boolean_presentation_generates_conditionals_over_another_theory_type(self):
        # The library case combinator is selected at an instance whose type the
        # Boolean theory does not declare, across a join of several theories.
        self.copy_library_theories("Language.Extraction.Mappings.Boolean")
        self.write("Example.grd", "theory Example where\nopen import Data.Boolean.Basic\n"
                   "/// A traffic light.\ndata light = Red | Amber | Green\n"
                   "/// The light that follows.\n"
                   "fun next : light → light where\n  next Red = Amber |\n  next Amber = Green |\n  next Green = Red\n"
                   "/// Keep the light, or move it on.\n"
                   "def hold : bool → light → light where\n"
                   "  hold stay current = (if stay then current else next current)\n")
        presentation = "mappings = ['Language.Extraction.Mappings.Boolean.boolean']\n"
        profile = self.write("hold.toml", "version = 1\n"
                             "theories = ['Example', 'Language.Extraction.Mappings.Boolean']\n"
                             "roots = ['Example.hold']\nworld = 'I'\n"
                             "[targets.ml]\nprofile = 'ocaml-5.5-v1'\n" + presentation +
                             "[targets.rs]\nprofile = 'rust-2024-v1'\n" + presentation)
        package, report = self.root / "hold", self.root / "hold.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--output", str(package), "--external-contract", "--no-validate", "--json", str(report), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        for target in json.loads(report.read_text())["targets"]:
            self.assertTrue(all(root["state"] == "serialized" for root in target["generation"]["roots"]))
        self.assertIn("if stay then", (package / "ml/graded.ml").read_text())
        self.assertIn("if stay {", (package / "rs/lib.rs").read_text())

    def test_native_generation_from_checked_boolean_library_roots(self):
        self.copy_library_theories("Language.Extraction.BooleanOperators")
        roots = ["Data.Boolean.Basic.negate", "Data.Boolean.Basic.conjunction",
                 "Data.Boolean.Basic.disjunction"]
        profile = self.write("library.toml", "version = 1\ntheories = ['Data.Boolean.Basic']\n"
                             f"roots = {json.dumps(roots)}\nworld = 'I'\n"
                             "[targets.ml]\nprofile = 'ocaml-5.5-v1'\n"
                             "[targets.rs]\nprofile = 'rust-2024-v1'\n")
        package, report, events = self.root / "library", self.root / "library.json", self.root / "library.jsonl"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--output", str(package), "--external-contract", "--no-validate", "--json", str(report),
                           "--events", str(events), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        targets = json.loads(report.read_text())["targets"]
        self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
        source = self.root / "Data/Boolean/Basic.grd"
        for target in targets:
            generation = target["generation"]
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["certified"])
            self.assertFalse(generation["nativeModelChecked"])
            self.assertFalse(generation["serializedBytesChecked"])
            self.assertEqual({root["symbol"]["constant"] for root in generation["roots"]}, set(roots))
            self.assertTrue(all(root["state"] == "serialized" for root in generation["roots"]))
            inputs = generation["plan"]["inputs"]
            self.assertEqual(inputs["basis"], "checked-loader-snapshots")
            checked = next(entry for entry in inputs["sources"] if entry["theory"] == "Data.Boolean.Basic")
            self.assertEqual(checked["snapshot"]["digest"], hashlib.blake2b(source.read_bytes(), digest_size=32).hexdigest())
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        for target in targets:
            recovered = {item["symbol"]["constant"] for item in target["generation"]["functional"]["items"]}
            certified = {row["event"]["symbol"]["constant"] for row in transitions
                         if row["target"] == target["name"] and row["event"].get("kind") == "functional"
                         and row["event"].get("state") == "source-certified"}
            self.assertEqual(certified, recovered)
            self.assertTrue(set(roots).issubset(certified))
            # Every use of the eliminator becomes a match, so it is never recovered as a helper.
            self.assertNotIn("Data.Boolean.Basic.bool.case", certified)
        ocaml = (package / "ml/graded.ml").read_text() + (package / "ml/graded.mli").read_text()
        rust = (package / "rs/lib.rs").read_text()
        self.assertIn("let negate b = match b with True -> False | False -> True", ocaml)
        for native in (ocaml, rust):
            self.assertIn("Boolean negation", native)
            self.assertIn("Boolean conjunction", native)
            self.assertIn("Boolean disjunction", native)
        manifest = json.loads((package / "graded-manifest.json").read_text())
        self.assertFalse(manifest["certified"])
        self.assertFalse(manifest["validation"]["validated"])

    def test_native_generation_recovers_constructor_and_guard_clauses(self):
        self.prepare_boolean()
        source = self.root / "Example.grd"
        source.write_text(source.read_text() +
                          "fun invert : bool → bool where invert True = False | invert False = True\n"
                          "fun guarded : bool → bool → bool where guarded flag value when flag = value | guarded flag value = False\n"
                          "def twice : bool → bool where twice flag = invert (invert flag)\n")
        profile = self.write("cases.toml", "version = 1\ntheories = ['Example']\n"
                             "roots = ['Example.invert', 'Example.guarded', 'Example.twice']\n"
                             "[targets.ml]\nprofile = 'ocaml-5.5-v1'\nmappings = ['Language.Extraction.Mappings.Boolean.boolean']\n"
                             "[targets.rs]\nprofile = 'rust-2024-v1'\nmappings = ['Language.Extraction.Mappings.Boolean.boolean']\n")
        package, report, events = self.root / "cases", self.root / "cases.json", self.root / "cases.jsonl"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--output", str(package), "--external-contract", "--no-validate", "--json", str(report),
                           "--events", str(events), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        outputs = json.loads(report.read_text())["targets"]
        for target in outputs:
            generation = target["generation"]
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["certified"])
            self.assertTrue(all(item["sourceCertified"] for item in generation["functional"]["items"]))
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        for target in outputs:
            for constant in ("Example.invert", "Example.guarded"):
                recoveries = [row["event"]["recovery"] for row in transitions
                              if row["target"] == target["name"] and row["event"].get("kind") == "functional"
                              and row["event"]["symbol"]["constant"] == constant
                              and row["event"].get("recovery") is not None]
                clauses = {event["sourceClause"] for event in recoveries if event["stage"] == "proving-leaf"}
                self.assertEqual(clauses, {1, 2})
                self.assertEqual(sum(event["stage"] == "cases-certified" for event in recoveries), 1)
        rust = (package / "rs/lib.rs").read_text()
        self.assertIn("!", rust)
        self.assertIn("&&", rust)

    def test_native_generation_has_exact_layout_docs_and_explicit_obligations(self):
        profile = self.prepare_boolean()
        package, report, events = self.root / "package", self.root / "native.json", self.root / "native.jsonl"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--output", str(package), "--external-contract", "--no-validate", "--json", str(report), "--events", str(events), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertTrue(package.is_symlink())
        self.assertRegex((package / "ml/graded.ml").read_text(), r"let both left right =\s+left && right")
        self.assertIn("val both : bool -> bool -> bool", (package / "ml/graded.mli").read_text())
        rust = (package / "rs/lib.rs").read_text()
        self.assertIn("/// Both inputs hold.", rust)
        self.assertIn("pub type Bool = bool;", rust)
        self.assertIn("pub(crate) fn conjunction(a: bool, b: bool) -> bool", rust)
        self.run_native_clients(package, """open Graded
let () = List.iter (fun left -> List.iter (fun right ->
  assert (both left right = (left && right))) [false; true]) [false; true]
""", """include!("lib.rs");
fn main() {
    for left in [false, true] { for right in [false, true] {
        assert_eq!(logic::conjunction(left, right), left && right);
    }}
}
""")
        manifest = json.loads((package / "graded-manifest.json").read_text())
        self.assertEqual(manifest["mode"], "external-contract")
        self.assertFalse(manifest["certified"])
        self.assertEqual(manifest["digestAlgorithm"], "BLAKE2b-256")
        self.assertFalse(manifest["validation"]["validated"])
        summary = json.loads(report.read_text())
        self.assertEqual(summary["publication"]["path"], str(package))
        self.assertTrue(all(target["generation"]["sourceCertified"] for target in summary["targets"]))
        self.assertTrue(all(not target["generation"]["serializedBytesChecked"] for target in summary["targets"]))
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        self.assertEqual(len([row for row in transitions if row["event"]["state"] == "published"]), 2)
        import hashlib
        for artifact in manifest["artifacts"]:
            self.assertEqual(artifact["digest"], hashlib.blake2b((package / artifact["path"]).read_bytes(), digest_size=32).hexdigest())
        original = (package / "graded-manifest.json").read_bytes()
        again = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                            "--output", str(package), "--external-contract", "--no-validate")
        self.assertEqual(again.returncode, 2)
        self.assertEqual((package / "graded-manifest.json").read_bytes(), original)

    def test_checked_publication_does_not_accept_source_proofs_as_byte_evidence(self):
        # Without --external-contract nothing is loaded, generated or written.
        profile = self.prepare_boolean()
        package, report = self.root / "package", self.root / "refused.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--output", str(package), "--json", str(report), "--jobs", "1")
        self.assertEqual(run.returncode, 2, run.stderr)
        self.assertIn("export generate requires --external-contract", run.stderr)
        self.assertFalse(package.exists())
        self.assertFalse(report.exists())
        self.assertEqual(list(self.root.glob(".graded-generation-*")), [])

    def test_structured_native_mappings_retain_types_and_external_contracts(self):
        profile = self.prepare_boolean()
        profile.write_text(profile.read_text().replace(
            "theories = ['Example']",
            "theories = ['Example', 'Data.Boolean.Basic', 'Language.Extraction.Mappings.Boolean']") +
                           "\n[targets.rs.operations.'Example.both']\n"
                           "path = ['core', 'ops', 'BitAnd', 'bitand']\n"
                           "contract = 'Total pure Boolean conjunction, with the selected Boolean representation'\n"
                           "[targets.rs.types.'Data.Boolean.Basic.bool']\n"
                           "path = ['bool']\n"
                           "to_native = ['core', 'convert', 'identity']\n"
                           "from_native = ['core', 'convert', 'identity']\n"
                           "constant_safe = true\n"
                           "contract = 'Both conversions are total pure inverses on the entire Boolean carrier'\n")
        package, report = self.root / "mapped", self.root / "mapped.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--target", "rs", "--output", str(package), "--external-contract", "--json", str(report),
                           "--jobs", "1", "--validate")
        self.assertEqual(run.returncode, 0, run.stderr)
        mapped = (package / "rs/lib.rs").read_text()
        # A use declaration reaches only its own module, so the placed
        # definition's module opens with the imports its body needs.
        self.assertIn("mod logic {\n    use core::ops::BitAnd;\n", mapped)
        self.assertIn("BitAnd::bitand(a, b)", mapped)
        validation = json.loads(report.read_text())["validation"]
        self.assertTrue(validation and all(row["validation"]["validated"] for row in validation), validation)
        mapping = json.loads(report.read_text())["targets"][0]["generation"]["mappings"]
        self.assertEqual(mapping["operations"][0]["source"], "Example.both")
        self.assertEqual(mapping["operations"][0]["contract"]["evidence"], "external-contract")
        self.assertIsNotNone(mapping["operations"][0]["contract"]["source"])
        self.assertEqual(mapping["representations"][0]["sourceType"]["constructor"], "Data.Boolean.Basic.bool")
        self.assertFalse(json.loads((package / "graded-manifest.json").read_text())["certified"])

    def test_mapping_configuration_is_checked_before_each_target_plan(self):
        self.write("Example.grd", "theory Example where\n"
                   "def identity : α → α where identity value = value\n")
        profile = self.write("mapping.toml", """version = 1
theories = ["Example"]
roots = ["Example.identity"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.operations."Example.missing"]
path = ["core", "convert", "identity"]
contract = "A source-equivalent total pure implementation"
""")
        report, events = self.root / "report.json", self.root / "events.jsonl"
        run = self.run_cli("export", "plan", "--root", str(self.root), "--profile", str(profile),
                           "--json", str(report), "--events", str(events), "--jobs", "1")
        self.assertEqual(run.returncode, 1, run.stderr)
        targets = {target["name"]: target for target in json.loads(report.read_text())["targets"]}
        self.assertTrue(targets["ml"]["plan"]["successful"])
        self.assertIsNone(targets["rs"]["plan"])
        self.assertEqual([problem["code"] for problem in targets["rs"]["problems"]], ["export.mapping.source"])
        self.assertEqual(targets["rs"]["problems"][0]["location"]["uri"], str(profile))
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        failed = [row["event"] for row in transitions if row["target"] == "rs"]
        self.assertEqual([(event["kind"], event["state"]) for event in failed], [("configuration", "failed")])

    def test_checked_source_packages_map_unsigned_identity_and_alias(self):
        self.copy_library_theories("Language.Extraction.Mappings.Word")
        self.write("Mapped.grd", """theory Mapped where
import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension
/// The four-bit words in the natural model, at their proved dimension.
lemma nibble_representation:
  shows natural_representation plus_nat.add powers_of_two (mod) 4
    (unsigned : word 4 → ℕ) (from_natural : ℕ → word 4)
using word_natural_representation[where α = 4]
by simp
/// A checked four-bit source view with separate target storage requests.
native_mapping nibble_view : word 4 where
  unsigned_bitvector 4
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
  certificate nibble_representation
  target rust unsigned 32
  target ocaml unsigned 32
/// Preserve this four-bit value.
def preserve : word 4 → word 4 where preserve value = value
/// Forward to the same checked source identity.
def forward : word 4 → word 4 where forward = preserve
""")
        profile = self.write("mapped.toml", """version = 1
theories = ["Mapped"]
roots = ["Mapped.preserve", "Mapped.forward"]
[targets.ml]
profile = "ocaml-5.5-v1"
mappings = ["Mapped.nibble_view"]
[targets.rs]
profile = "rust-2024-v1"
mappings = ["Mapped.nibble_view"]
""")
        package, report, events = self.root / "mapped", self.root / "mapped.json", self.root / "mapped.jsonl"
        arguments = ["export", "generate", "--root", str(self.root), "--profile", str(profile),
                     "--external-contract", "--output", str(package), "--json", str(report),
                     "--events", str(events), "--jobs", "1"]
        arguments.append("--validate")
        run = self.run_cli(*arguments)
        self.assertEqual(run.returncode, 0, run.stderr)
        summary = json.loads(report.read_text())
        for target in summary["targets"]:
            generation = target["generation"]
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["nativeModelChecked"])
            self.assertFalse(generation["serializedBytesChecked"])
            self.assertEqual(target["plan"]["mappings"], generation["mappings"])
            entry, = generation["mappings"]["entries"]
            self.assertEqual(entry["subject"]["type"]["constructor"], "Data.Word.Type.word")
            self.assertEqual(entry["selection"]["uri"], str(profile))
            self.assertTrue(entry["declaration"]["uri"].endswith("Mapped.grd"))
            self.assertTrue(any("Mapped.nibble_view" in witness["label"] for witness in entry["witnesses"]))
            self.assertTrue(all(witness["world"] for witness in entry["witnesses"]))
            self.assertTrue(all(isinstance(witness["axioms"], list) and all(isinstance(name, str) for name in witness["axioms"])
                                for witness in entry["witnesses"]))
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        for name in ("ml", "rs"):
            certified = [row["event"] for row in transitions if row["target"] == name
                         and row["event"].get("kind") == "functional"
                         and row["event"].get("state") == "source-certified"]
            self.assertEqual({event["symbol"]["constant"] for event in certified}, {"Mapped.preserve", "Mapped.forward"})
            self.assertTrue(all(event["correspondenceWorld"] is not None for event in certified))
        self.assertFalse(summary["publication"]["certified"])
        for path in ("ml/graded.ml", "ml/graded.mli", "rs/lib.rs"):
            text = (package / path).read_text()
            self.assertIn("Preserve this four-bit value.", text)
            self.assertIn("Forward to the same checked source identity.", text)
        self.assertTrue(all(row["validation"]["validated"] for row in summary["validation"]))
        self.run_native_clients(package, """open Graded
let () = List.iter (fun value ->
  let expected = Int32.logand value 15l in
  assert (preserve value = expected); assert (forward value = expected))
  [0l; 15l; 16l; Int32.max_int; Int32.min_int; Int32.minus_one]
""", """include!("lib.rs");
fn main() {
    for value in [0, 15, 16, u32::MAX] {
        assert_eq!(preserve(value), value & 15);
        assert_eq!(forward(value), value & 15);
    }
}
""")

    def test_publication_removes_the_staging_of_dead_processes_and_of_a_terminated_run(self):
        profile = self.prepare_boolean()
        # A process that has ended leaves a pid that no process holds.
        ended = subprocess.Popen(["true"])
        ended.wait()
        stale = self.root / f".graded-generation-pending-{ended.pid}-stale"
        stale.mkdir()
        (stale / "half-written").write_text("left by a killed run")
        running = self.root / f".graded-generation-pending-{os.getpid()}-running"
        running.mkdir()
        unrelated = self.root / ".graded-generation-pending-notapid"
        unrelated.mkdir()
        arguments = ["export", "generate", "--root", str(self.root), "--profile", str(profile), "--target", "rs",
                     "--external-contract", "--jobs", "1"]
        run = self.run_cli(*arguments, "--no-validate", "--output", str(self.root / "first"))
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertFalse(stale.exists(), "the staging of a process that ended is removed")
        self.assertTrue(running.exists(), "the staging of a process that still runs is kept")
        self.assertTrue(unrelated.exists(), "a directory not named for a process is kept")
        # A run that a signal ends while its build is under way removes its stage.
        compiler = self.write("slow compiler", '#!/bin/sh\n'
                              'if [ "$1" = "--version" ]; then\n'
                              '  printf "rustc 1.92.0 (test)\\nrelease: 1.92.0\\nhost: test-host\\n"; exit 0\n'
                              'fi\n'
                              'sleep 5\n')
        compiler.chmod(0o700)
        before = set(self.root.glob(".graded-generation-*"))
        child = subprocess.Popen([CLI, *arguments, "--validate", "--compiler", str(compiler),
                                  "--output", str(self.root / "second")],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, env=PLAIN)
        try:
            deadline = time.monotonic() + 120
            while time.monotonic() < deadline and child.poll() is None and not set(
                    self.root.glob(f".graded-generation-pending-{child.pid}-*")):
                time.sleep(0.05)
            self.assertTrue(set(self.root.glob(f".graded-generation-pending-{child.pid}-*")),
                            "the run staged its output: " + (child.stderr.read() if child.poll() is not None else ""))
            time.sleep(0.5)
            child.send_signal(signal.SIGTERM)
            self.assertEqual(child.wait(timeout=60), -signal.SIGTERM)
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
            child.stderr.close()
        self.assertEqual(set(self.root.glob(".graded-generation-*")), before)
        self.assertFalse((self.root / "second").exists())

    def test_native_validation_records_actual_edition_and_refuses_failed_builds(self):
        profile = self.prepare_boolean()
        compiler = self.write("fake compiler;literal", '#!/bin/sh\n'
                              'if [ "$1" = "--version" ]; then\n'
                              '  printf "rustc 1.92.0 (test)\\nrelease: 1.92.0\\nhost: test-host\\n"; exit 0\n'
                              'fi\n'
                              'test "$1" = "--edition=2024" || exit 8\n'
                              'printf "compiled with requested edition\\n"\n'
                              'printf "\\377"\n')
        compiler.chmod(0o700)
        package, report = self.root / "package", self.root / "validated.json"
        arguments = ("export", "generate", "--root", str(self.root), "--profile", str(profile),
                     "--target", "rs", "--external-contract", "--validate", "--compiler", str(compiler), "--jobs", "1")
        run = self.run_cli(*arguments, "--output", str(package), "--json", str(report))
        self.assertEqual(run.returncode, 0, run.stderr)
        validation = json.loads(report.read_text())["validation"][0]["validation"]
        self.assertTrue(validation["validated"])
        self.assertTrue(validation["editionChecked"])
        self.assertFalse(validation["certified"])
        self.assertIn("--edition=2024", validation["executions"][0]["arguments"])
        execution = validation["executions"][0]
        raw_output = b"compiled with requested edition\n\xff"
        self.assertFalse(execution["outputUtf8Valid"])
        self.assertEqual(bytes.fromhex(execution["outputBytesHex"]), raw_output)
        self.assertEqual(execution["outputByteCount"], len(raw_output))
        self.assertIn("\ufffd", execution["output"])
        compiler.write_text(compiler.read_text().replace('printf "compiled with requested edition\\n"', 'exit 7'))
        failed, failure_report = self.root / "failed", self.root / "failed.json"
        run = self.run_cli(*arguments, "--output", str(failed), "--json", str(failure_report))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertFalse(failed.exists())
        failed_validation = json.loads(failure_report.read_text())["validation"][0]["validation"]
        self.assertFalse(failed_validation["validated"])
        self.assertIn("export.compiler.build", [problem["code"] for problem in failed_validation["problems"]])
        self.assertEqual(len(list(self.root.glob(".graded-generation-*"))), 1)

    def prepare(self, roots='"Example.flip"'):
        self.copy_library_theories()
        self.write("Example.grd", "theory Example where\n"
                   "data bit = Zero | One\n"
                   "fun flip : bit → bit where flip Zero = One | flip One = Zero\n"
                   "lemma (at grade C) excluded: shows ∀p : prop. p ∨ ¬p by blast\n"
                   "specification absent : bit → bit where absent value = value ∧ (∀p : prop. p ∨ ¬p) grade C\n"
                   "  using excluded by (unique; auto; witness (λvalue : bit. value); auto)\n"
                   "def broken : bit → bit where broken value = absent value\n")
        return self.write("export.toml", 'version = 1\ntheories = ["Example"]\n'
                          f'roots = [{roots}]\n'
                          '[targets.ml]\nprofile = "ocaml-5.5-v1"\n'
                          '[targets.rs]\nprofile = "rust-2024-v1"\n')

    def test_typed_events_and_complete_reports_for_each_target(self):
        profile = self.prepare()
        report, events = self.root / "plan.json", self.root / "events.jsonl"
        run = self.run_cli("export", "plan", "--root", str(self.root), "--profile", str(profile),
                           "--json", str(report), "--events", str(events), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stderr)
        targets = json.loads(report.read_text())["targets"]
        self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
        for target in targets:
            self.assertFalse(target["plan"]["certified"])
            self.assertTrue(target["plan"]["successful"])
            self.assertIsNone(target["plan"]["semanticModel"])
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        self.assertEqual({event["target"] for event in transitions}, {"ml", "rs"})
        for target in ("ml", "rs"):
            terminal = [event["event"] for event in transitions
                        if event["target"] == target and event["event"]["state"] == "admitted"]
            self.assertEqual(len(terminal), 3)
            self.assertTrue(all(event["symbol"]["type"] and event["path"] for event in terminal))
        self.assertEqual(list(self.root.glob(".graded-export-*")), [])

    def test_failures_preserve_independent_results_and_inputs(self):
        profile = self.prepare('"Example.broken", "Example.flip", "missing"')
        original = profile.read_bytes()
        run = self.run_cli("export", "plan", "--root", str(self.root), "--profile", str(profile),
                           "--json", str(profile))
        self.assertEqual(run.returncode, 2, run.stderr)
        self.assertEqual(profile.read_bytes(), original)
        report = self.root / "failure.json"
        run = self.run_cli("export", "plan", "--root", str(self.root), "--profile", str(profile),
                           "--json", str(report))
        self.assertEqual(run.returncode, 1, run.stderr)
        for target in json.loads(report.read_text())["targets"]:
            plan = target["plan"]
            self.assertFalse(plan["successful"])
            states = {node["constant"]: node["state"] for node in plan["symbols"]}
            self.assertEqual(states["Example.flip"], "admitted")
            self.assertEqual(states["Example.absent"], "failed")
            self.assertEqual([(entry["root"], [problem["code"] for problem in entry["problems"]])
                              for entry in plan["unresolved"]], [("missing", ["export.root"])])

    def test_an_unknown_whole_theory_root_refuses_only_itself(self):
        # A profile naming a theory that is not loaded refuses that root
        # alone, against its own text; the good root beside it publishes.
        profile = self.prepare('"Example.flip", "Data.Missing.*"')
        profile.write_text(profile.read_text().replace("version = 1\n", "version = 1\npartial = true\n"))
        package, report = self.root / "package", self.root / "unknown.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(package), "--json", str(report), "--jobs", "1")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertTrue(package.exists())
        targets = json.loads(report.read_text())["targets"]
        self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
        for target in targets:
            self.assertEqual(target["refused"], [])
            self.assertEqual(target["plan"]["problems"], [])
            [entry] = target["plan"]["unresolved"]
            self.assertEqual(entry["root"], "Data.Missing.*")
            self.assertEqual([problem["message"] for problem in entry["problems"]],
                             ["unknown theory Data.Missing in the whole-theory root Data.Missing.*"])
            self.assertEqual([root["symbol"]["constant"] for root in target["generation"]["roots"]], ["Example.flip"])
            self.assertIn(f"{target['name']}: refused root Data.Missing.*: ", run.stderr)

    def test_logic_primitive_failures_keep_reports_and_independent_roots(self):
        self.copy_library_theories("Logic.Propositional.Formula")
        satisfaction = "Logic.Propositional.Formula.satisfies"
        independent = ["Logic.Propositional.Formula.negation", "Data.Boolean.Basic.negate"]
        profile = self.write("logic.toml", "version = 1\ntheories = ['Logic.Propositional.Formula']\n"
                             f"roots = {json.dumps([satisfaction, *independent])}\nworld = 'I'\n"
                             "[targets.ml]\nprofile = 'ocaml-5.5-v1'\n"
                             "[targets.rs]\nprofile = 'rust-2024-v1'\n")
        report, events = self.root / "logic.json", self.root / "logic.jsonl"
        run = self.run_cli("export", "plan", "--root", str(self.root), "--profile", str(profile),
                           "--json", str(report), "--events", str(events), "--jobs", "1")
        self.assertEqual(run.returncode, 1, run.stderr)
        targets = json.loads(report.read_text())["targets"]
        self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        for target in targets:
            plan = target["plan"]
            self.assertFalse(plan["successful"])
            symbols = {symbol["constant"]: symbol for symbol in plan["symbols"]}
            for name in independent:
                self.assertEqual(symbols[name]["state"], "admitted")
            refused = symbols[satisfaction]
            self.assertEqual(refused["state"], "failed")
            problem = next(problem for problem in refused["problems"] if problem["code"] == "export.proposition")
            self.assertEqual(problem["location"]["uri"], (self.root / "Logic/Propositional/Formula.grd").as_uri())
            # The first logical primitive the satisfaction relation reaches
            # is refused with its own report and path.
            [(name, primitive)] = [(name, symbol) for name, symbol in symbols.items()
                                   if name != satisfaction and symbol["state"] == "failed"]
            self.assertFalse(primitive["documented"])
            self.assertEqual(primitive["path"], [satisfaction, name])
            self.assertIn("export.implementation", [problem["code"] for problem in primitive["problems"]])
            self.assertTrue(any(row["target"] == target["name"] and row["event"]["state"] == "failed"
                                and row["event"]["symbol"] == {"constant": name, "type": primitive["type"]}
                                and row["event"]["path"] == primitive["path"] for row in transitions))

    def test_compiler_probes_keep_compatibility_and_validation_separate(self):
        profile = self.prepare()
        # A version probe does not load or evaluate Graded source.
        (self.root / "Example.grd").unlink()
        compiler = self.write("compiler with spaces;literal", '#!/bin/sh\n'
                              'test "$1" = "--version" && test "$2" = "--verbose" || exit 9\n'
                              'printf "rustc 1.92.0 (example)\\nrelease: 1.92.0\\nhost: test-host\\n"\n')
        compiler.chmod(0o700)
        report = self.root / "compiler.json"
        run = self.run_cli("export", "toolchain", "--profile", str(profile), "--target", "rs",
                           "--compiler", str(compiler), "--json", str(report))
        self.assertEqual(run.returncode, 0, run.stderr)
        probe = json.loads(report.read_text())["toolchains"][0]["observation"]
        self.assertEqual(probe["version"], "1.92.0")
        self.assertEqual(probe["edition"], "2024")
        self.assertEqual(probe["arguments"], ["--version", "--verbose"])
        self.assertEqual(probe["invocation"], str(compiler))
        self.assertTrue(probe["versionCompatible"])
        for field in ("editionChecked", "buildValidated", "certified"):
            self.assertFalse(probe[field], field)

    def test_named_equations_replace_dependencies_only_for_selected_targets(self):
        profile = self.prepare('"Example.twice"')
        source = self.root / "Example.grd"
        source.write_text(source.read_text() +
                          "def twice : bit → bit where twice value = flip (flip value)\n"
                          "lemma twice_code: shows twice value = value\n"
                          "by (cases value) (simp add: twice.def)\n")
        profile.write_text(profile.read_text().replace('[targets.ml]', '[targets.ml]\nimplementations = ["fast"]') +
                           '\n[implementations.fast]\nconstant = "Example.twice"\n'
                           'equations = ["Example.twice_code"]\n')
        report, events = self.root / "selected.json", self.root / "selected.jsonl"
        run = self.run_cli("export", "plan", "--root", str(self.root), "--profile", str(profile),
                           "--json", str(report), "--events", str(events))
        self.assertEqual(run.returncode, 0, run.stderr)
        plans = {target["name"]: target["plan"] for target in json.loads(report.read_text())["targets"]}
        self.assertEqual([node["constant"] for node in plans["ml"]["symbols"]], ["Example.twice"])
        selected = plans["ml"]["symbols"][0]["implementation"]
        self.assertEqual(selected["bundle"], "fast")
        self.assertEqual(selected["provenance"], "Example.twice_code")
        self.assertIsNotNone(selected["location"])
        self.assertGreater(len(plans["rs"]["symbols"]), 1)
        terminal = [json.loads(line)["event"] for line in events.read_text().splitlines()
                    if json.loads(line)["target"] == "ml" and json.loads(line)["event"]["state"] == "admitted"]
        self.assertEqual(terminal[0]["implementation"], selected)

    def test_equation_selection_failure_preserves_other_target_results(self):
        profile = self.prepare()
        profile.write_text(profile.read_text().replace('[targets.ml]', '[targets.ml]\nimplementations = ["bad"]') +
                           '\n[implementations.bad]\nconstant = "Example.flip"\n'
                           'equations = ["missing_code_fact"]\n')
        report, events = self.root / "selection-failure.json", self.root / "selection-failure.jsonl"
        run = self.run_cli("export", "plan", "--root", str(self.root), "--profile", str(profile),
                           "--json", str(report), "--events", str(events))
        self.assertEqual(run.returncode, 1, run.stderr)
        targets = {target["name"]: target for target in json.loads(report.read_text())["targets"]}
        self.assertIsNone(targets["ml"]["plan"])
        self.assertEqual(targets["ml"]["problems"][0]["code"], "export.equation.fact")
        self.assertEqual(targets["ml"]["problems"][0]["location"]["uri"], str(profile))
        self.assertTrue(targets["rs"]["plan"]["successful"])
        transitions = [json.loads(line) for line in events.read_text().splitlines()]
        self.assertTrue(any(event["target"] == "ml" and event["event"]["kind"] == "configuration"
                            and event["event"]["state"] == "failed" for event in transitions))

    def test_old_and_prerelease_compilers_do_not_pass_silently(self):
        profile = self.prepare()
        compiler = self.write("old-ocaml", '#!/bin/sh\nprintf "5.4.1\\n"\n')
        compiler.chmod(0o700)
        report = self.root / "old.json"
        run = self.run_cli("export", "toolchain", "--profile", str(profile), "--target", "ml",
                           "--compiler", str(compiler), "--json", str(report))
        self.assertEqual(run.returncode, 1, run.stderr)
        probe = json.loads(report.read_text())["toolchains"][0]["observation"]
        self.assertEqual(probe["version"], "5.4.1")
        self.assertFalse(probe["versionCompatible"])
        self.assertEqual(probe["problems"][0]["code"], "export.compiler.minimum")
        compiler.write_text('#!/bin/sh\nprintf "release: 1.93.0-nightly\\n"\n')
        run = self.run_cli("export", "toolchain", "--profile", str(profile), "--target", "rs",
                           "--compiler", str(compiler))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("export.compiler.version", run.stderr)
        compiler.write_text('#!/bin/sh\nprintf "\\377broken"\n')
        bad_report = self.root / "malformed-compiler.json"
        run = self.run_cli("export", "toolchain", "--profile", str(profile), "--target", "ml",
                           "--compiler", str(compiler), "--json", str(bad_report))
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertIn("export.compiler.version", run.stderr)
        self.assertIn("ff62726f6b656e", bad_report.read_text())
        run = self.run_cli("export", "plan", "--profile", str(profile), "--compiler", str(compiler))
        self.assertEqual(run.returncode, 2, run.stderr)


class LibraryExportTests(ExportFixture):
    def test_selected_existing_product_law_removes_higher_order_helpers(self):
        self.copy_library_theories("Data.Product.Basic", "Language.Extraction.Mappings.Product")
        profile = self.write("equation.toml", """version = 1
theories = ['Data.Product.Basic', 'Language.Extraction.Mappings.Product']
roots = ['Data.Product.Basic.swap']
world = 'I'
[implementations.direct_swap]
constant = 'Data.Product.Basic.swap'
equations = ['Data.Product.Basic.swap_pair']
[targets.ml]
profile = 'ocaml-5.5-v1'
implementations = ['direct_swap']
mappings = ['Language.Extraction.Mappings.Product.tuple']
[targets.rs]
profile = 'rust-2024-v1'
implementations = ['direct_swap']
mappings = ['Language.Extraction.Mappings.Product.tuple']
""")
        package, report = self.root / "selected", self.root / "selected.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(package),
                           "--json", str(report), "--jobs", "1", "--artefacts", "cache")
        self.assertEqual(run.returncode, 0, run.stderr)
        targets = json.loads(report.read_text())["targets"]
        self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
        for target in targets:
            generation = target["generation"]
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["certified"])
            symbols = {symbol["constant"]: symbol for symbol in generation["plan"]["symbols"]}
            self.assertEqual(set(symbols), {"Data.Product.Basic.swap", "Prelude.Product.pair"})
            selected = symbols["Data.Product.Basic.swap"]["implementation"]
            self.assertEqual(selected["bundle"], "direct_swap")
            self.assertEqual(selected["provenance"], "Data.Product.Basic.swap_pair")
            self.assertEqual(selected["location"]["uri"], str(profile))
        self.run_native_clients(package, """open Graded
let () = assert (swap ("graded", 37) = (37, "graded"))
""", """include!("lib.rs");
struct Token;
fn main() {
    let (number, _token) = swap((Token, 37));
    assert_eq!(number, 37);
}
""")

    def test_existing_list_recursion_needs_explicit_execution_admission(self):
        self.copy_library_theories("Data.List.Basic", "Language.Extraction.Recursion")
        constant = "Data.List.Basic.append"
        for admitted in (False, True):
            with self.subTest(recursion_model=admitted):
                theories = ["Data.List.Basic"] + (["Language.Extraction.Recursion"] if admitted else [])
                profile = self.write("list.toml", f"version = 1\ntheories = {json.dumps(theories)}\n"
                                     f"roots = ['{constant}']\nworld = 'I'\n"
                                     "[targets.ml]\nprofile = 'ocaml-5.5-v1'\n"
                                     "[targets.rs]\nprofile = 'rust-2024-v1'\n")
                package, report = self.root / f"list-{admitted}", self.root / f"list-{admitted}.json"
                run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                                   "--external-contract", "--no-validate", "--output", str(package),
                                   "--json", str(report), "--jobs", "1", "--artefacts", "cache")
                self.assertEqual(run.returncode, 0 if admitted else 1, run.stderr)
                self.assertEqual(package.exists(), admitted)
                targets = json.loads(report.read_text())["targets"]
                self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
                for target in targets:
                    generation = target["generation"]
                    self.assertTrue(generation["sourceCertified"])
                    self.assertFalse(generation["nativeModelChecked"])
                    self.assertFalse(generation["certified"])
                    self.assertEqual(generation["roots"][0]["state"], "serialized" if admitted else "blocked")
                    item, = generation["functional"]["items"]
                    self.assertEqual(item["symbol"]["constant"], constant)
                    if admitted:
                        # A grade does not name the axioms a theorem rests on, so the report does.
                        axioms = ["eta_ax", "nat_recursion", "unique_choice"]
                        self.assertEqual(item["recursion"], {"state": "source-call-model-certified", "induction": "datatype-structural",
                                                         "inductionFact": None, "world": "I", "axioms": axioms})
                        self.assertEqual(item["correspondenceAxioms"], axioms)
                        self.assertEqual(generation["functional"]["requiresRecursion"], [])
                    else:
                        self.assertIsNone(item["recursion"])
                        self.assertEqual(generation["functional"]["requiresRecursion"], [item["symbol"]])
                        self.assertIn("export.recursion.model", [problem["code"] for problem in generation["problems"]])
                if admitted:
                    self.run_native_clients(package, """open Graded
let () =
  assert (append Nil (Cons (3, Nil)) = Cons (3, Nil));
  assert (append (Cons (1, Cons (2, Nil))) (Cons (3, Nil)) =
          Cons (1, Cons (2, Cons (3, Nil))));
  assert (append Nil Nil = Nil)
""", """include!("lib.rs");
struct Token(u8);
fn values(mut list: List<Token>) -> Vec<u8> {
    let mut result = Vec::new();
    loop {
        match list {
            List::Nil => return result,
            List::Cons(value, tail) => { result.push(value.0); list = tail.into_inner(); }
        }
    }
}
fn main() {
    use List::{Cons, Nil};
    use link::Link;
    let prefix = Cons(Token(1), Link::new(Cons(Token(2), Link::new(Nil))));
    assert_eq!(values(append(prefix, Cons(Token(3), Link::new(Nil)))), vec![1, 2, 3]);
    assert_eq!(values(append(Nil, Cons(Token(3), Link::new(Nil)))), vec![3]);
    assert!(values(append(Nil, Nil)).is_empty());
}
""")

    def test_functional_generation_from_existing_product_function_and_logic_roots(self):
        self.copy_library_theories("Data.Product.Basic", "Language.Extraction.Mappings.Product",
                                   "Logic.Propositional.Formula")
        roots = ["Function.Basic.identity", "Function.Basic.constant", "Function.Basic.compose",
                 "Data.Product.Basic.pairing", "Logic.Propositional.Formula.negation"]
        profile = self.write("corpus.toml", "version = 1\n"
                             "theories = ['Data.Product.Basic', 'Language.Extraction.Mappings.Product', 'Logic.Propositional.Formula']\n"
                             f"roots = {json.dumps(roots)}\nworld = 'I'\n"
                             "[targets.ml]\nprofile = 'ocaml-5.5-v1'\nmappings = ['Language.Extraction.Mappings.Product.tuple']\n"
                             "[targets.rs]\nprofile = 'rust-2024-v1'\nmappings = ['Language.Extraction.Mappings.Product.tuple']\n")
        package, report = self.root / "corpus", self.root / "corpus.json"
        run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(package),
                           "--json", str(report), "--jobs", "1", "--artefacts", "cache")
        self.assertEqual(run.returncode, 0, run.stderr)
        targets = json.loads(report.read_text())["targets"]
        self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
        for target in targets:
            generation = target["generation"]
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["certified"])
            self.assertEqual({root["symbol"]["constant"] for root in generation["roots"]}, set(roots))
            self.assertTrue(all(root["state"] == "serialized" for root in generation["roots"]))
            constants = {item["constant"] for item in generation["plan"]["symbols"]}
            self.assertIn("Prelude.Product.pair", constants)
            self.assertIn("Logic.Propositional.Formula.Implies", constants)
        for path in ("ml/graded.ml", "ml/graded.mli", "rs/lib.rs"):
            native = (package / path).read_text()
            for documentation in ("The identity function", "Composition of functions",
                                  "Pair the results of two functions", "Propositional formulas",
                                  "An atomic formula", "The implication"):
                self.assertIn(documentation, native)
        self.run_native_clients(package, """open Graded
open Function.Basic
open Data.Product.Basic
open Logic.Propositional.Formula
let () =
  assert (identity "graded" = "graded");
  assert (constant 37 () = 37);
  assert (compose (fun x -> x + 1) (fun x -> x * 2) 20 = 41);
  assert (match pairing String.length (fun x -> x ^ "!") "graded" with
          | (6, "graded!") -> true | _ -> false);
  assert (match negation (Atom "p") with
          | Implies (Atom "p", Falsum) -> true | _ -> false)
""", """include!("lib.rs");
use data::product::basic::pairing;
use function::basic::{compose, constant, identity};
use logic::propositional::formula::negation;
fn main() {
    assert_eq!(identity(String::from("graded")), "graded");
    assert_eq!(constant(37, ()), 37);
    assert_eq!(compose(|x: i32| x + 1, |x| x * 2, 20), 41);
    let (length, text) =
        pairing(|x: &String| x.len(), |x: &String| x.clone() + "!", &String::from("graded"));
    assert_eq!((length, text), (6, String::from("graded!")));
    match negation(Formula::Atom("p")) {
        Formula::Implies(left, right) =>
            assert!(matches!((&*left, &*right), (Formula::Atom("p"), Formula::Falsum))),
        _ => panic!("negation did not preserve the formula constructors"),
    }
}
""")

    def test_partial_publication_sets_aside_refused_roots_and_names_their_cause(self):
        # A whole-theory root stands for every value the theory declares. A
        # mutual recursion through a nested datatype, as the translation of an
        # ordered forest into a binary tree is, has no decreasing order the
        # exporter can account for, so it is refused, and a caller of it is
        # refused through it.
        self.copy_library_theories("Data.Tree.Basic", "Data.Tree.Forest", "Language.Extraction.Recursion",
                                   "Language.Extraction.Mappings.Mappings")
        self.write("Example.grd", "/// Callers of the tree library.\ntheory Example where\n\n"
                   "open import Data.List.Basic\nopen import Data.Tree.Basic\nimport Data.Tree.Forest\n\n"
                   "/// The labels of a forest, in the order of its binary translation.\n"
                   "def flattened : Data.Tree.Forest.forest α → list α where\n"
                   "  flattened f = inorder (Data.Tree.Forest.to_binary f)\n\n"
                   "/// The height of a tree.\n"
                   "def depth : tree α → ℕ where depth t = height t\n")
        refused = {"Data.Tree.Forest.to_binary": "Data.Tree.Forest.to_binary", "Example.flattened": "Data.Tree.Forest.to_binary"}
        published = {"Data.Tree.Basic.tree.case", "Data.Tree.Basic.size", "Data.Tree.Basic.height",
                     "Data.Tree.Basic.min_height", "Data.Tree.Basic.inorder", "Data.Tree.Basic.preorder",
                     "Data.Tree.Basic.map", "Data.Tree.Basic.mirror", "Example.depth"}
        for partial in (False, True):
            with self.subTest(partial=partial):
                profile = self.write(f"tree-{partial}.toml", "version = 1\n"
                                     "theories = ['Example', 'Language.Extraction.Recursion', "
                                     "'Language.Extraction.Mappings.Mappings']\n"
                                     f"roots = ['Data.Tree.Basic.*', 'Data.Tree.Forest.to_binary', 'Example.*']\nworld = 'I'\n"
                                     f"partial = {str(partial).lower()}\n"
                                     "mappings = ['Language.Extraction.Mappings.List.list']\n"
                                     "[targets.ml]\nprofile = 'ocaml-5.5-v1'\n[targets.rs]\nprofile = 'rust-2024-v1'\n")
                package, report = self.root / f"tree-{partial}", self.root / f"tree-{partial}.json"
                run = self.run_cli("export", "generate", "--root", str(self.root), "--profile", str(profile),
                                   "--external-contract", "--no-validate", "--output", str(package), "--json", str(report), "--jobs", "1")
                self.assertEqual(run.returncode, 0 if partial else 1, run.stdout + run.stderr)
                self.assertEqual(package.exists(), partial)
                targets = json.loads(report.read_text())["targets"]
                self.assertEqual({target["name"] for target in targets}, {"ml", "rs"})
                for target in targets:
                    roots = {root["constant"] for root in target["plan"]["roots"]}
                    self.assertEqual(roots, set(refused) | published)
                    if not partial:
                        self.assertIsNone(target["refused"])
                        continue
                    self.assertEqual({root["symbol"]["constant"] for root in target["generation"]["roots"]}, published)
                    self.assertTrue(all(root["state"] == "serialized" for root in target["generation"]["roots"]))
                    self.assertEqual({refusal["symbol"]["constant"]: refusal["cause"]["constant"]
                                      for refusal in target["refused"]}, refused)
                    for refusal in target["refused"]:
                        self.assertEqual(refusal["problems"][0]["code"], "export.recursion.decrease")
                        notes = [related["message"] for problem in refusal["problems"] for related in problem["related"]]
                        through = refusal["symbol"]["constant"] != refusal["cause"]["constant"]
                        self.assertEqual(any(note.startswith("refused through Data.Tree.Forest.to_binary")
                                             for note in notes), through)
                    self.assertIn(f"{target['name']}: refused Example.flattened", run.stderr)

    def test_library_naive_bayes_exact_profile(self):
        # Validation compiles both targets against the exact-arithmetic
        # runtime: the OCaml one's interfaces from the SDK, and the Rust crate
        # built once by tests/rust_runtime, named by --include.
        repository = pathlib.Path(__file__).resolve().parents[2]
        profile = repository / "src/codegen/examples/naive_bayes.toml"
        package = self.root / "naive-bayes"
        report = self.root / "naive-bayes.json"
        rust_runtime = pathlib.Path(CLI).parents[1] / "tests" / "rust_runtime"
        run = self.run_cli("export", "generate", "--root", str(repository / "src/mathematics"),
                           "--profile", str(profile), "--output", str(package), "--external-contract",
                           "--validate", "--include", str(rust_runtime), "--compiler-timeout", "60",
                           "--json", str(report), "--jobs", "1", "--artefacts", "cache")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        summary = json.loads(report.read_text())
        self.assertEqual({entry["target"] for entry in summary["validation"]}, {"ocaml", "rust"})
        for entry in summary["validation"]:
            self.assertTrue(entry["validation"]["validated"], entry["validation"]["problems"])
            arguments = [argument for execution in entry["validation"]["executions"] for argument in execution["arguments"]]
            if entry["target"] == "ocaml":
                self.assertIn(str(pathlib.Path(CLI).parents[1] / "src" / "sdk"),
                              [os.path.realpath(argument) for argument in arguments])
            else:
                self.assertIn(f"graded_rational={rust_runtime / 'libgraded_rational.rlib'}", arguments)
        self.assertEqual(len(summary["targets"]), 2)
        self.assertEqual({target["name"] for target in summary["targets"]}, {"ocaml", "rust"})
        expected_runtime = {"ocaml": ("Zarith", ["Graded_rational", "natural"]),
                            "rust": ("BigUint", ["graded_rational", "Natural"])}
        for target in summary["targets"]:
            name = target["name"]
            generation = target["generation"]
            self.assertTrue(generation["successful"])
            self.assertTrue(generation["sourceCertified"])
            self.assertFalse(generation["nativeModelChecked"])
            self.assertFalse(generation["serializedBytesChecked"])
            natural = [entry for entry in generation["mappings"]["entries"]
                       if entry["provider"] == "checked-natural-presentation"]
            self.assertEqual(len(natural), 1)
            metadata = natural[0]["metadata"]
            contract = metadata["model"]["contract"]
            self.assertEqual(metadata["backend"], name)
            self.assertEqual(metadata["model"]["type"], expected_runtime[name][1])
            self.assertEqual(contract["label"], name + "/natural")
            self.assertEqual(contract["evidence"], "external-contract")
            self.assertTrue(contract["statement"].startswith(expected_runtime[name][0] + " naturals"))
            self.assertEqual(contract["source"]["uri"], str(profile))
            source_line = profile.read_text().splitlines()[contract["source"]["range"]["start"]["line"]]
            self.assertIn(contract["statement"], source_line)
            self.assertIn(contract["label"] + ": " + contract["statement"],
                          generation["candidate"]["externalAssumptions"])
        self.assertIn("list_predict", (package / "ocaml/graded.ml").read_text())
        self.assertIn("list_predict", (package / "rust/lib.rs").read_text())

    # Small exports of the Data library, each with only the presentations of
    # Booleans, options and pairs: their layout and formatting are the corpus
    # gate's, so these check what the corpus cannot, the boundary each target
    # names and that no path is qualified where nothing captures its short
    # spelling.
    DATA_EXPORTS = {
        "boolean": ("Data.Boolean.Basic", ["bool.case", "negate", "conjunction", "disjunction"]),
        "list": ("Data.List.Basic", ["append", "reverse", "concat", "head", "tail", "uncons"]),
        "maybe": ("Data.Maybe.Basic", ["maybe.case", "map", "bind", "join", "default"]),
        "sum": ("Data.Sum.Basic", ["sum.case", "map", "swap"]),
        "tree": ("Data.Tree.Basic", ["mirror", "inorder", "preorder"]),
    }

    def test_data_library_exports_name_their_boundary_and_spell_paths_short(self):
        self.copy_library_theories("Language.Extraction.Recursion", "Language.Extraction.Mappings.Mappings",
                                   *(theory for theory, _ in self.DATA_EXPORTS.values()))
        mappings = "mappings = ['Language.Extraction.Mappings.Boolean.boolean', " \
                   "'Language.Extraction.Mappings.Maybe.option', 'Language.Extraction.Mappings.Product.tuple']\n"
        # A path is qualified only where a generated name would capture its
        # short spelling, and none of these exports declares such a name.
        qualified = re.compile(r"\b(?:std|core|alloc)::|\bStdlib\.")
        for name, (theory, roots) in self.DATA_EXPORTS.items():
            with self.subTest(export=name):
                profile = self.write(f"{name}.toml", "version = 1\n"
                                     f"theories = ['{theory}', 'Language.Extraction.Recursion', "
                                     "'Language.Extraction.Mappings.Mappings']\n"
                                     f"roots = {json.dumps([theory + '.' + root for root in roots])}\nworld = 'I'\n"
                                     "[targets.ml]\nprofile = 'ocaml-5.5-v1'\n" + mappings +
                                     "[targets.rs]\nprofile = 'rust-2024-v1'\n" + mappings)
                package, report = self.root / name, self.root / f"{name}.json"
                arguments = ["export", "generate", "--root", str(self.root), "--profile", str(profile),
                             "--external-contract", "--output", str(package), "--json", str(report), "--jobs", "1", "--artefacts", "cache"]
                run = self.run_cli(*arguments, "--validate")
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                # Both backends name the same unchecked boundary beyond the IR.
                for target in json.loads(report.read_text())["targets"]:
                    assumptions = target["generation"]["candidate"]["externalAssumptions"]
                    for named in ("The lowering of the checked functional IR", "Native recursion runs on the target call stack",
                                  "Supplied callbacks implement the source functions"):
                        self.assertTrue(any(text.startswith(named) for text in assumptions), (target["name"], named))
                    # Only Rust frees and copies a recursive value node by node.
                    self.assertEqual(any(text.startswith("Cloning a recursive value copies every node") for text in assumptions),
                                     target["name"] == "rs", target["name"])
                for relative in ("ml/graded.ml", "ml/graded.mli", "rs/lib.rs"):
                    text = (package / relative).read_text()
                    spelt = [line for line in text.splitlines()
                             if not line.lstrip().startswith("use ") and qualified.search(line)]
                    self.assertEqual(spelt, [], f"{name}/{relative}")


class CorpusTests(ExportFixture):
    """The corpus gate, far longer than the rest of this suite: its own alias
    runs it, as @tests/native-codegen, and the default run omits it."""

    def test_codegen_corpus_matches_its_ledger(self):
        profile = self.corpus_profile()
        package, report = self.root / "corpus", self.root / "corpus.json"
        started = time.monotonic()
        try:
            run = watched([CLI, "export", "generate", "--root", str(self.root), "--profile", str(profile),
                           "--external-contract", "--no-validate", "--output", str(package), "--json", str(report)],
                          self.CORPUS_SILENCE_SECONDS, env=PLAIN)
        except subprocess.TimeoutExpired as stopped:
            self.fail(f"the export printed nothing for {self.CORPUS_SILENCE_SECONDS} s after:\n"
                      + stopped.stderr[-8000:])
        exported = time.monotonic() - started
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr[-8000:])
        targets = json.loads(report.read_text())["targets"]
        self.corpus_expect("refusals", self.corpus_ledger(targets))
        for relative in self.CORPUS_FILES:
            self.corpus_expect(pathlib.Path(relative).name, self.without_digest((package / relative).read_text()))
        names = self.corpus_names(targets)
        universe, roots, untested = self.corpus_differential(targets, names, package)
        differential_ml, differential_rs = self.corpus_differential_clients(universe, names, roots)
        workloads, stress_ml, stress_rs = self.corpus_stress_clients(
            names, corpus_values.link_module((package / "rs" / "lib.rs").read_text()))
        ml, rs, cargo = self.corpus_projects(package, {"differential": (differential_ml, differential_rs),
                                                       "stress": (stress_ml, stress_rs)})
        started = time.monotonic()
        outcomes, details = self.corpus_native(ml, rs, cargo)
        built = time.monotonic() - started
        started = time.monotonic()
        verdicts = self.corpus_execute(roots, {"ml": (str(ml / "differential"), ml),
                                               "rs": (str(rs.parent / "target" / "release" / "differential"), rs)})
        checked, kernel = self.corpus_kernel(universe, roots, verdicts)
        summary, ledger, failures = self.corpus_differential_ledger(roots, untested, verdicts, checked)
        differed = time.monotonic() - started
        outcomes += summary
        details += failures
        if any(outcome == "agree" for outcome, _ in verdicts) and not any(checked.values()):
            details.append("== differential kernel\n" + kernel[-4000:])
        started = time.monotonic()
        for workload in workloads:
            for target, program, directory in (("ml", str(ml / "stress"), ml),
                                               ("rs", str(rs.parent / "target" / "release" / "stress"), rs)):
                outcome, _ = self.corpus_run([program, workload], directory)
                outcomes += f"stress {target} {workload} 1000000: {outcome}\n"
        stressed = time.monotonic() - started
        print(f"\ncodegen corpus: export {exported:.0f} s, native checks {built:.0f} s, "
              f"differential {differed:.0f} s, stress {stressed:.0f} s", file=sys.stderr)
        self.corpus_expect("differential", ledger, "\n".join(details))
        self.corpus_expect("outcomes", outcomes, "\n".join(details))


class HybridCorpusTests(CorpusTests):
    """The corpus gate with OCaml's naturals hybrid, computed inline while
    they fit an int, against its own ledger in codegen-corpus-hybrid: its own
    alias runs it, as @tests/native-codegen-hybrid, so that the main gate takes
    no longer. Rust's naturals stay external, so its code is the main gate's
    and is not recorded again."""
    CORPUS = pathlib.Path(__file__).resolve().parent / "codegen-corpus-hybrid"
    CORPUS_HYBRID = ("ml",)
    CORPUS_FILES = ("ml/graded.ml", "ml/graded.mli")


class RuleTests(unittest.TestCase):
    """Each class is run by a rule of its own in the dune file beside this one."""

    def test_every_class_has_a_rule(self):
        rules = (pathlib.Path(__file__).resolve().parent / "dune").read_text()
        named = set(re.findall(r"\b([A-Z][A-Za-z]*Tests)\b", rules))
        classes = {name for name, value in globals().items()
                   if isinstance(value, type) and issubclass(value, unittest.TestCase)
                   and unittest.defaultTestLoader.getTestCaseNames(value)}
        self.assertEqual(sorted(classes - named), [], "classes no rule in tests/cli/dune runs")


class BoundaryTests(unittest.TestCase):
    """A fault is an internal error, never a crash or a refusal; control has statuses of its own."""
    def run_probe(self, fault):
        return subprocess.run([PROBE, fault], capture_output=True, text=True, timeout=PATIENCE, env=PLAIN)

    def test_a_broken_invariant_is_an_internal_error(self):
        run = self.run_probe("violated")
        self.assertEqual((run.returncode, run.stderr),
                         (3, "command_probe: internal error: internal invariant violated: an injected fault\n"))

    def test_a_refusal_is_not_an_internal_error(self):
        run = self.run_probe("refused")
        self.assertEqual((run.returncode, run.stderr), (1, "command_probe: an injected refusal\n"))

    def test_an_interruption_has_the_interrupt_status(self):
        for control in ("cancelled", "interrupted"):
            run = self.run_probe(control)
            self.assertEqual((run.returncode, run.stderr), (130, "command_probe: interrupted\n"), control)

    def test_an_exhausted_budget_is_neither_a_refusal_nor_a_fault(self):
        run = self.run_probe("exhausted")
        self.assertEqual((run.returncode, run.stderr), (4, "command_probe: the injected budget is exhausted\n"))


if __name__ == "__main__":
    # With no named tests, run the default CLI suites.
    unittest.main(defaultTest=[name for name, value in list(globals().items())
                               if isinstance(value, type) and issubclass(value, unittest.TestCase)
                               and unittest.defaultTestLoader.getTestCaseNames(value)
                               and name not in ("CorpusTests", "HybridCorpusTests", "LibraryExportTests", "SmtlibCertificateTests")])
