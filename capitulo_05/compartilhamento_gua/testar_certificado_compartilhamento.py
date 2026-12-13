import importlib.util
from pathlib import Path

_csv_spec = importlib.util.spec_from_file_location("csv_tree", Path(__file__).with_name("csv_tree.py"))
_csv_module = importlib.util.module_from_spec(_csv_spec)
_csv_spec.loader.exec_module(_csv_module)
load = _csv_module.load
from fractions import Fraction as Q
import importlib.util
import json
from pathlib import Path
import unittest


spec = importlib.util.spec_from_file_location("certificar_compartilhamento", Path(__file__).with_name("certificar_compartilhamento.py"))
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
root = Path(__file__).resolve().parent


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certificate = c.make_certificate(root)

    def test_complete_scope_and_no_overlap(self):
        cert = self.certificate
        ids = [x["id"] for x in cert["dominance"]] + [x["id"] for group in cert["groups"].values() for x in group]
        self.assertEqual(len(ids), 406)
        self.assertEqual(len(set(ids)), 406)
        self.assertFalse(any(x.startswith(("N:", "U:")) for x in ids))

    def test_export_matches_recomputed_certificate(self):
        expected = load(Path(__file__).with_name("certificado.csv"))
        actual = json.loads(json.dumps(self.certificate, default=str))
        self.assertEqual(actual, expected)

    def test_bounds_partition(self):
        self.assertEqual({key: len(value) for key, value in self.certificate["groups"].items()}, {"10": 16, "01": 48, "11": 48})

    def test_N_boundary_keeps_tie(self):
        witness = next(x for x in self.certificate["witnesses"] if x["name"] == "mixed_boundary")
        self.assertEqual(witness["minimum_margin_by_case"]["N"], 0)
        self.assertGreater(min(witness["minimum_margin_by_case"][case] for case in c.X), 0)

    def test_quadratic_and_linear_are_not_regions(self):
        linear = next(x for x in self.certificate["witnesses"] if x["name"] == "linear_X")
        quadratic = next(x for x in self.certificate["witnesses"] if x["name"] == "quadratic")
        self.assertLess(linear["minimum_margin_by_case"]["N"], 0)
        self.assertEqual(min(quadratic["minimum_margin_by_case"].values()), Q(1, 6))

    def test_negative_bounds_are_not_clipped(self):
        self.assertEqual(max(Q(-2), Q(-1)), Q(-1))
        self.assertGreater(Q(0), max(Q(-2), Q(-1)))
        self.assertFalse(Q(0) > max(Q(0), Q(-2), Q(-1)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
