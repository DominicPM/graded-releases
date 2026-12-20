"""Coverage ranking must preserve graph direction and terminate on cycles."""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("sail_coverage", Path(__file__).parents[1] / "coverage.py")
coverage = importlib.util.module_from_spec(spec)
spec.loader.exec_module(coverage)


class CoverageTest(unittest.TestCase):
    def test_shared_dependency_and_cycle(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for kind in ("functions", "constants", "types", "registers"):
                (root / f"{kind}.tsv").write_text("# sail\tstatus\tdetail\n")
            (root / "functions.tsv").write_text(
                "# sail\tstatus\tdetail\nA\trefused\tcallee\nB\trefused\tcallee\n"
                "Family\tspecialized\tfamily_8, family_16\n"
                "Unused\tnot_selected\tnot attempted\n")
            (root / "constants.tsv").write_text("# sail\tstatus\tdetail\nC\trefused\tsqrt\n")
            (root / "dependencies.tsv").write_text(
                "# kind\tsail\tdependency_kind\tdependency\n"
                "function\tA\tconstant\tC\nfunction\tB\tconstant\tC\n"
                "function\tA\tfunction\tB\nfunction\tB\tfunction\tA\n")
            counts, ranking = coverage.report(root, ["A", "B", "A"])
            self.assertEqual(counts["function", "not_selected"], 1)
            self.assertEqual(counts["function", "specialized"], 1)
            self.assertEqual(ranking[0], (2, ("constant", "C"), "sqrt", ["A", "B"]))
            self.assertTrue(all(row[0] == 2 for row in ranking))
            with self.assertRaisesRegex(ValueError, "unknown roots"):
                coverage.report(root, ["Missing"])
            (root / "types.tsv").write_text("wrong header\n")
            with self.assertRaisesRegex(ValueError, "unexpected report header"):
                coverage.report(root, [])


if __name__ == "__main__":
    unittest.main()
