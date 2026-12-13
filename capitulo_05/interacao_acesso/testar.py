import importlib.util
from fractions import Fraction as Q
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location("lardil", Path(__file__).with_name("verificar.py"))
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)

class Controls(unittest.TestCase):
    def test_omission(self):
        reference = g.inputs()[0][1]
        with self.assertRaises(AssertionError):
            g.verify_product(reference,g.generate(reference)[:-1])

    def test_duplicate(self):
        reference = g.inputs()[1][1]
        rows = g.generate(reference)
        rows[-1] = rows[0]
        with self.assertRaises(AssertionError):
            g.verify_product(reference,rows)

    def test_fixed_apical(self):
        reference = g.inputs()[0][1]
        rows = g.generate(reference)
        changed = list(rows[0]); changed[4] = None; rows[0] = tuple(changed)
        with self.assertRaises(AssertionError):
            g.verify_product(reference,rows)

    def test_subject_is_not_locus(self):
        reference = g.inputs()[2][1]
        state = list(reference);state[3] = None
        baseline = g.coefficients(reference,tuple(state),("D","R"),False)
        subject = g.coefficients(reference,tuple(state),("D","R"),True)
        self.assertEqual(baseline[:2],(1,0))
        self.assertEqual(subject[:2],(0,1))

    def test_created_contexts(self):
        reference = g.inputs()[2][1]
        apo = reference[:-1]+(None,)
        both = reference[:-2]+(None,None)
        self.assertFalse(g.reader(reference,6,"K","R")[0])
        self.assertTrue(g.reader(apo,6,"K","R")[0])
        self.assertFalse(g.reader(apo,5,"A","R")[0])
        self.assertTrue(g.reader(both,5,"A","R")[0])

    def test_absence_satisfies_deletion(self):
        reference = g.inputs()[1][1]
        state = reference[:-1]+(None,)
        self.assertFalse(g.reader(state,len(state)-1,"K","R")[1])

    def test_point_and_strict_boundaries(self):
        _,reference,target = g.inputs()[2]
        cf = g.coefficients(reference,reference[:-2]+(None,None),("R","R"))
        self.assertEqual(g.score(cf,Q(1,4),(Q(1),Q(2),Q(1,2),Q(1,16))),Q(13,16))
        self.assertFalse(g.positive_interior((0,0,0)))
        self.assertFalse(g.positive_interior((1,-5,0)))

if __name__ == "__main__":
    unittest.main()
