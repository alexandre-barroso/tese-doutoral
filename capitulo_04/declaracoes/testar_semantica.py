from fractions import Fraction as Q
import importlib.util
from itertools import product
from pathlib import Path
import unittest


spec = importlib.util.spec_from_file_location("semantica_finita", Path(__file__).with_name("semantica_finita.py"))
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)


def locus(key, activation=s.TRUE, consequence=s.FALSE):
    return {"scheme": "k", "key": key, "activation": activation, "consequence": consequence}


class SemanticaTests(unittest.TestCase):
    def test_kleene_truth_tables(self):
        expected_and = [[0, 0, 0], [0, 1, 1], [0, 1, 2]]
        expected_or = [[0, 1, 2], [1, 1, 2], [2, 2, 2]]
        self.assertEqual([[s.conjunction(a, b) for b in s.TRUTH_VALUES] for a in s.TRUTH_VALUES], expected_and)
        self.assertEqual([[s.disjunction(a, b) for b in s.TRUTH_VALUES] for a in s.TRUTH_VALUES], expected_or)
        self.assertEqual([s.negation(a) for a in s.TRUTH_VALUES], [2, 1, 0])

    def test_pressure_does_not_identify_definedness(self):
        self.assertEqual(s.indicators(s.TRUE, s.TRUE)[3], s.indicators(s.TRUE, s.UNDEFINED)[3])
        self.assertNotEqual(s.indicators(s.TRUE, s.TRUE)[1], s.indicators(s.TRUE, s.UNDEFINED)[1])

    def test_current_undefined_activation_is_zero(self):
        self.assertEqual(s.indicators(s.UNDEFINED, s.FALSE), (0, 1, 0, 1, 0))

    def test_four_contribution_cells(self):
        self.assertEqual([s.contribution(8, Q(1, 8), a, c, 1) for a, c in ((1, 1), (1, 0), (0, 1), (0, 0))], [8, 8, 1, 0])

    def test_lambda_one_retains_pressure(self):
        self.assertEqual(s.contribution(8, 1, 1, 0, 1), 8)
        self.assertEqual(8 * 0 * 1, 0)

    def test_shared_registry_but_count_per_locus(self):
        initial = s.registry([locus(("a",)), locus(("a",))])
        self.assertEqual(initial, {"k": {("a",)}})
        self.assertEqual(s.evaluate(initial, [locus(("a",)), locus(("a",))], {"k": 8}, Q(1, 8)), 16)

    def test_subject_key_change_and_other_locus(self):
        initial = s.registry([locus(("a",)), locus(("b",), consequence=s.TRUE)])
        self.assertEqual(s.evaluate(initial, [locus(("b",))], {"k": 8}, Q(1, 8)), 1)
        self.assertEqual(s.evaluate(initial, [locus(("a",))], {"k": 8}, Q(1, 8)), 8)

    def test_same_locus_not_same_subject(self):
        initial = s.registry([locus(("a", "b"))])
        self.assertEqual(s.evaluate(initial, [locus(("a", "c"))], {"k": 8}, Q(1, 8)), 1)

    def test_bit_policy_under_fixed_unique_key(self):
        for ar, cr, ac, cc in product(s.TRUTH_VALUES, repeat=4):
            initial = s.registry([locus(("a",), ar, cr)])
            old = s.indicators(ar, cr)[4]
            current, _, _, pressure, _ = s.indicators(ac, cc)
            self.assertEqual(s.evaluate(initial, [locus(("a",), ac, cc)], {"k": 3}, Q(1, 2)), s.contribution(3, Q(1, 2), old, current, pressure))

    def test_inheritance_policies(self):
        self.assertEqual(s.inheritance([], ["a", "b"]), (0, 0, 0))
        self.assertEqual(s.inheritance(["a"], ["a", "b"]), (1, 1, 1))
        self.assertEqual(s.inheritance(["a", "c"], ["a", "b"]), (1, 0, 0))
        self.assertEqual(s.inheritance(["a", "b"], ["a", "b"]), (1, 1, 0))

    def test_minimizers_keep_ties_and_fiber_representatives(self):
        costs = {"ta1": 0, "ta2": 2, "da": 1, "ta3": 0}
        self.assertEqual(s.minimizers(costs), {"ta1", "ta3"})
        self.assertNotIn("ta2", s.minimizers(costs))
        with self.assertRaisesRegex(ValueError, "vazio"):
            s.minimizers({})

    def test_product_minimizers_with_ties(self):
        left, right = {"a": 0, "b": 0, "c": 1}, {"d": 2, "e": 2, "f": 3}
        joint = {(x, y): left[x] + right[y] for x, y in product(left, right)}
        self.assertEqual(s.minimizers(joint), set(product(s.minimizers(left), s.minimizers(right))))

    def test_query_factor_and_operation_domain(self):
        states = [(0, 0), (0, 1), (1, 0), (1, 1)]
        reduction = lambda x: x[0]
        self.assertIsNotNone(s.factor_query(states, reduction, reduction))
        self.assertIsNone(s.factor_query(states, reduction, lambda x: x[1]))
        self.assertIsNone(s.factor_partial_operation(states, reduction, lambda x: None if x[1] else x))

    def test_operation_value_in_same_fiber(self):
        states = [(0, 0), (0, 1), (1, 0), (1, 1)]
        reduction = lambda x: x[0]
        self.assertIsNone(s.factor_partial_operation(states, reduction, lambda x: (x[1], x[0])))
        self.assertIsNotNone(s.factor_partial_operation(states, reduction, lambda x: (1 - x[0], x[1])))

    def test_forbidden_parameters(self):
        with self.assertRaises(ValueError):
            s.contribution(-1, 1, 1, 0, 1)
        with self.assertRaises(ValueError):
            s.contribution(1, -1, 1, 0, 1)

    def test_operation_closed_state_space(self):
        with self.assertRaisesRegex(ValueError, "fora"):
            s.factor_partial_operation([0, 1], lambda x: x, lambda x: 2)
        with self.assertRaisesRegex(ValueError, "reservado"):
            s.factor_partial_operation([None], lambda x: x, lambda x: None)

    def test_bijection_preserves_all_ties(self):
        self.assertEqual(s.transport_bijective({"a": 0, "b": 0, "c": 1}, {"a": "x", "b": "y", "c": "z"}, {"x": 0, "y": 0, "z": 1}), {"x", "y"})

    def test_unmatched_competitor_rejected(self):
        with self.assertRaisesRegex(ValueError, "incompleta"):
            s.transport_bijective({"a": 1, "b": 3}, {"a": "x", "b": "y"}, {"x": 1, "y": 3, "z": 0})

    def test_changed_cost_rejected(self):
        with self.assertRaisesRegex(ValueError, "nao conservado"):
            s.transport_bijective({"a": 1}, {"a": "x"}, {"x": 2})


if __name__ == "__main__":
    unittest.main(verbosity=2)
