from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import runpy
here = Path(__file__).resolve().parent
data, witness = runpy.run_path(str(here / 'ler_tabelas.py'))['load'](here)
vectors = {x['input']: x['vectors'] for x in data['cases'] if x['variant'] == 'S32'}
assert witness['lambda'] == Q(1)
assert witness['weights_in_log2_units'] == [[1, 3, 0, 0, 12, 4, 0, 2], [1, 1, 32, 0, 42, 10, 0, 0]]
assert witness['mixture_weights'] == [Q(1, 2), Q(1, 2)]
expected = {''.join(x) for x in product('1234', repeat=3)}
verified = []
for index, weights in enumerate(witness['weights_in_log2_units']):
    g, c, r, f, w, d, h, j = weights
    coefficients = [g, c, r, f, w, w, h, h, j, j, d, d]
    assert w > c + r and d > c and (g > 0) and (c + f > 0)
    component = {}
    for u in ('333', '323'):
        assert set(vectors[u]) == expected
        assert all((len(v) == 12 for v in vectors[u].values()))
        exponents = {s: sum((a * b for a, b in zip(v, coefficients))) for s, v in vectors[u].items()}
        assert all((isinstance(v, int) and v >= 0 for v in exponents.values()))
        margin = min((v - exponents['223'] for s, v in exponents.items() if s != '223'))
        assert margin == 1
        terms = {s: Q(1, 2 ** v) for s, v in exponents.items()}
        z = sum(terms.values())
        a, b = (terms['223'] / z, terms['323'] / z)
        component[u] = {'Z': z, 'A': a, 'B': b, 'E': a + b, 'p': a / (a + b)}
        assert exponents == witness['components'][index][u]['cost_exponents']
        for name, value in component[u].items():
            assert value == Q(witness['components'][index][u][name])
        print('component', index + 1, u, '64 terms; unique margin/log2 =', margin, 'Z =', z, 'p =', component[u]['p'])
    assert component['333']['p'] == component['323']['p']
    verified.append(component)
mixed = {}
for u in ('333', '323'):
    a = sum((k[u]['A'] for k in verified)) / 2
    b = sum((k[u]['B'] for k in verified)) / 2
    mixed[u] = {'A': a, 'B': b, 'E': a + b, 'p': a / (a + b), 'odds': a / b}
    for name, value in mixed[u].items():
        assert value == Q(witness['mixed'][u][name])
    print('mixture', u, {name: float(value) for name, value in mixed[u].items()})
det = mixed['333']['A'] * mixed['323']['B'] - mixed['323']['A'] * mixed['333']['B']
gap = mixed['333']['p'] - mixed['323']['p']
assert det == Q(witness['determinant']) and det > 0
assert gap == Q(witness['conditional_gap']) and gap > Q(107, 1000)
q = [k['323']['E'] / sum((v['323']['E'] for v in verified)) for k in verified]
ratios = [k['333']['E'] / k['323']['E'] for k in verified]
p = [k['333']['p'] for k in verified]
er = sum((a * b for a, b in zip(q, ratios)))
ep = sum((a * b for a, b in zip(q, p)))
cov = sum((a * b * c for a, b, c in zip(q, ratios, p))) - er * ep
loss = sum((a * (k['323']['p'] - k['333']['p']) for a, k in zip(q, verified)))
assert gap == cov / er - loss
assert ratios[1] > ratios[0] and p[1] > p[0]
print('pair mass ratios', ratios)
print('determinant =', det)
print('conditional gap =', gap)
print('PASS: 256 exact terms; four unique optima; certificate matches; positive determinant; covariance identity.')
