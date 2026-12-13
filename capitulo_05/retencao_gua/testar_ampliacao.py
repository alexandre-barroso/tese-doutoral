import importlib.util
from pathlib import Path
import unittest

spec=importlib.util.spec_from_file_location("ampliacao",Path(__file__).with_name("verificar_ampliacao.py"))
g=importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)

class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        products,observations=g.v.products()
        cls.p=products["C24ei"];cls.target=observations["C24ei"]
        cls.records,_,_=g.terminal_nodes(cls.p,cls.target,True)

    def test_declared_alphabet(self):
        self.assertEqual(g.ALPHABET,("∅","a","ɜ","ɛ","e","ɪ","i","ɔ","o","ʊ","u","j","w"))
        self.assertEqual(len(set(g.ALPHABET)),13)

    def test_complete_certificate(self):
        counts=g.verify_certificate(self.p,self.target,True,self.records)
        self.assertEqual(counts["covered"],2197)

    def test_missing_branch(self):
        with self.assertRaises(AssertionError):
            g.verify_certificate(self.p,self.target,True,self.records[:-1])

    def test_overlapping_branch(self):
        with self.assertRaises(AssertionError):
            g.verify_certificate(self.p,self.target,True,[self.records[0]]+self.records)

    def test_wrong_multiplicity(self):
        rows=list(self.records);i=next(i for i,r in enumerate(rows) if r[1]=="prune")
        prefix,kind,margin,size=rows[i];rows[i]=(prefix,kind,margin,size+1)
        with self.assertRaises(AssertionError):
            g.verify_certificate(self.p,self.target,True,rows)

    def test_unjustified_pruning(self):
        rows=list(self.records);i=next(i for i,r in enumerate(rows) if r[1]=="prune")
        prefix,kind,margin,size=rows[i];rows[i]=(prefix,kind,(0,0),size)
        with self.assertRaises(AssertionError):
            g.verify_certificate(self.p,self.target,True,rows)

    def test_corrupt_leaf(self):
        rows=list(self.records);i=next(i for i,r in enumerate(rows) if r[1]=="leaf")
        prefix,kind,margin,size=rows[i];rows[i]=(prefix,kind,(margin[0]+1,margin[1]),size)
        with self.assertRaises(AssertionError):
            g.verify_certificate(self.p,self.target,True,rows)

    def test_wrong_observation(self):
        rows=list(self.records);i=next(i for i,r in enumerate(rows) if r[1]=="correct")
        prefix,kind,margin,size=rows[i];rows[i]=(prefix,"leaf",margin,size)
        with self.assertRaises(AssertionError):
            g.verify_certificate(self.p,self.target,True,rows)

    def test_additive_fidelity_against_readers(self):
        products,_=g.v.products()
        for p in products.values():
            for q in g.eligible(p):
                for symbol in g.ALPHABET:
                    state=list(p.reference);state[q]=symbol
                    cs=g.v.coefficients(p,tuple(state),True)
                    for fixed in (False,True):
                        expected=(8*sum(g.g.WEIGHTS[i]*cs[i][0] for i in g.FAITH),0) if fixed else tuple(sum(weights[i]*cs[i][0] for i in g.FAITH) for weights in (g.W0,g.W1))
                        self.assertEqual(g.fidelity(p,q,symbol,fixed),expected)

    def test_observer_fibers_derived(self):
        products,observations=g.v.products()
        self.assertEqual([len(g.correct_states(p,observations[name])) for name,p in products.items()],[1,1,1,1,1,2,2,1])

    def test_necessary_rivals_in_expanded_generator(self):
        products,observations=g.v.products()
        expected=[[(0,0),(1,0),(0,0),(0,0),(0,-1),(0,0),(0,0),(0,0),(0,0)],[(0,0),(-1,0),(0,0),(0,0),(1,-1),(0,0),(0,0),(0,0),(0,0)]]
        for (name,good,bad),wanted in zip((("G34b",957,1126),("G37c",1584,1571)),expected):
            p=products[name];states=[]
            for index in (good,bad):
                digits=[]
                for _ in p.focal:
                    digits.append(index%13);index//=13
                self.assertEqual(index,0)
                state=g.state_from_prefix(p,p.focal,tuple(reversed(digits)))
                expanded_code=tuple(g.ALPHABET.index(state[q]) for q in g.eligible(p))
                self.assertEqual(g.state_from_prefix(p,g.eligible(p),expanded_code),state)
                states.append(state)
            self.assertEqual(g.correct_states(p,observations[name]),[states[0]])
            self.assertNotEqual(p.observe(states[1]),observations[name])
            for subject in (False,True):
                left=g.v.coefficients(p,states[1],subject);right=g.v.coefficients(p,states[0],subject)
                self.assertEqual([(a-c,b-d) for (a,b),(c,d) in zip(left,right)],wanted)

    def test_zero_boundary(self):
        self.assertTrue(g.positive((1,-2)))
        self.assertFalse(g.positive((0,1)))
        self.assertFalse(g.positive((1,-3)))

if __name__=="__main__":
    unittest.main()
