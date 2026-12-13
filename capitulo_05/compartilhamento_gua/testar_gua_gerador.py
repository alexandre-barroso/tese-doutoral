from copy import deepcopy
from fractions import Fraction as Q
import importlib.util
from pathlib import Path
import unittest


spec = importlib.util.spec_from_file_location("gua_gerador", Path(__file__).with_name("gua_gerador.py"))
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)
root = Path(__file__).resolve().parent


def generate():
    return [row for case in g.SPECS for row in g.generate(case)]


class GuaGeneratorTests(unittest.TestCase):
    def test_product_complete_and_frozen_binding(self):
        data = g.bind_frozen(generate(), g.read_frozen(root))
        self.assertEqual(len(data), 452)
        self.assertEqual(sum(x["case"] in ("T1", "T2", "I", "A", "D", "J") and not x["correct"] for x in data.values()), 406)

    def test_maximal_atr_and_phrase_boundary(self):
        self.assertEqual(g.blocks([0, 0, 1, 1, 0], [0] * 5), [[0, 1], [2, 3], [4]])
        self.assertEqual(g.blocks([0, 0, 0], [0, 0, 1]), [[0, 1], [2]])

    def test_options_from_input_and_lexical_initial_condition(self):
        self.assertEqual(g.origins("A")[2]["options"], set(g.MIDDLE))
        self.assertEqual(g.origins("N")[2]["options"], set(g.MIDDLE))
        self.assertEqual(g.origins("J")[2]["options"], set("eɛ"))

    def test_nonmaximal_partition_rejected(self):
        raw = g.read_frozen(root)
        row = next(x for x in raw if len(x["ATR_nodes"][0]) > 1)
        first = row["ATR_nodes"].pop(0)
        row["ATR_nodes"] = [[first[0]], first[1:]] + row["ATR_nodes"]
        with self.assertRaisesRegex(ValueError, "ATR_nodes"):
            g.bind_frozen(generate(), raw)

    def test_origin_option_change_rejected(self):
        raw = g.read_frozen(root)
        raw[0]["origins"][0]["options"] = []
        with self.assertRaisesRegex(ValueError, "opcoes"):
            g.bind_frozen(generate(), raw)

    def test_phrase_change_rejected(self):
        raw = g.read_frozen(root)
        row = next(x for x in raw if x["case"] == "T2")
        row["phrases"] = [0, 0, 0, 0]
        with self.assertRaisesRegex(ValueError, "frases"):
            g.bind_frozen(generate(), raw)

    def test_cost_change_rejected(self):
        raw = g.read_frozen(root)
        raw[0]["Id+g"] = "1/7"
        with self.assertRaisesRegex(ValueError, "leitores"):
            g.bind_frozen(generate(), raw)

    def test_missing_candidate_rejected(self):
        with self.assertRaisesRegex(ValueError, "cobertura"):
            g.bind_frozen(generate(), g.read_frozen(root)[:-1])

    def test_dominance_corruption_rejected(self):
        bases = {"F": g.vector(F=1)}
        lhs = g.vector(F=1, g=2)
        certificate = g.domination(lhs, bases)
        self.assertTrue(g.verify_domination(lhs, certificate, bases))
        broken = deepcopy(certificate)
        broken["residual"][0] = "1"
        with self.assertRaisesRegex(ValueError, "identidade"):
            g.verify_domination(lhs, broken, bases)

    def test_dominance_negative_multiplier_rejected(self):
        with self.assertRaisesRegex(ValueError, "sinal"):
            g.verify_domination(g.vector(F=1), {"basis": ["F"], "multipliers": ["-1"], "residual": ["0"] * 10}, {"F": g.vector(F=1)})

    def test_alternative_reader_scope(self):
        for row in generate():
            if row["case"] == "N":
                self.assertEqual(row["alternative"], 0)
            elif row["case"] != "U":
                self.assertEqual(row["alternative"], row["vector"][-1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
