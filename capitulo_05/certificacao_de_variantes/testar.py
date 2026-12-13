import argparse
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificar import produce
from entrada import read_certificate, write_table
from transportar import bound
from verificar import verify

def check(condition, label):
    if not condition:
        raise AssertionError(label)
    print('PASS', label)

def rejected(operation, label):
    try:
        operation()
    except (ValueError, MemoryError):
        print('PASS', label)
        return
    raise AssertionError(label)

def run(directory):
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=directory) as location:
        base = Path(location)
        source, certificate = (base / 'entrada.csv', base / 'certificado.csv')

        def fixture(first, second):
            dimension = len(first[0][1])
            rows = []
            for group, terms in [('A', first), ('B', second)]:
                for i, (mass, costs) in enumerate(terms):
                    rows.append([group, f'r{i}', 1, mass] + list(costs))
                rows.append([group, 'd', 0, 1] + [0] * dimension)
            write_table(source, ['input', 'candidate', 'event', 'base'] + [f'c{i}' for i in range(dimension)], rows)
        fixture([(1, (0,)), (4, (2,))], [(4, (1,))])
        check(produce(source, certificate) == ('certified_strict', F(2), 3), 'conservative multiplier is two')
        check(verify(source, certificate) == ('certified_strict', F(2), 3), 'independent inverse reconstruction')
        produce(source, certificate, F(1), (F(1, 2),))
        check(verify(source, certificate)[0] == 'inconclusive', 'nonnegative square is not falsely refuted')
        fixture([(1, (2, 0)), (1, (0, 2))], [(1, (1, 1))])
        produce(source, certificate)
        check(verify(source, certificate) == ('inconclusive', None, 9), 'zero coefficient obstruction remains inconclusive')
        fixture([(1, (0,))], [(2, (0,))])
        produce(source, certificate, F(1), (F(1),))
        check(verify(source, certificate)[0] == 'refuted', 'admissible exact witness refutes false bound')
        produce(source, certificate)
        check(verify(source, certificate) == ('certified_weak', F(2), 1), 'degree zero and equality at zero weights')
        check(dict(bound(F(2), 'certified_weak', F(1, 3), F(1, 2)))['common_law'] == 'not_excluded_by_this_certificate', 'weak equality does not prove incompatibility')
        check(dict(bound(F(2), 'certified_strict', F(1, 3), F(1, 2)))['common_law'] == 'excluded_by_strictness', 'strict equality excludes common law')
        transport = dict(bound(F(1), 'certified_strict', F(39, 100), F(56, 100)))
        check(transport['total_variation_lower'] == F(17, 100), 'linear transport has exact root')
        transport = dict(bound(F(2), 'certified_strict', F(87, 2000), F(1627, 2000)))
        low, high = (transport['common_mass_root_lower'], transport['common_mass_root_upper'])
        a, b = (F(87, 2000), F(1627, 2000))
        polynomial = lambda c: c * c - (1 + a - b) * c - a * (1 - b)
        check(polynomial(low) <= 0 <= polynomial(high) and high - low <= F(1, 10 ** 8), 'nonlinear transport encloses the root exactly')
        rejected(lambda: bound(F(1, 2), 'certified_strict', a, b), 'transport rejects unsupported concavity domain')
        rejected(lambda: bound(F(2), 'inconclusive', a, b), 'transport rejects an inconclusive certificate')
        fixture([(1, (0,)), (1, ('1/2',))], [(1, ('1/3',))])
        produce(source, certificate)
        check(verify(source, certificate) == ('certified_strict', F(1), 4), 'nonconstant fractional costs preserve common scaling')
        data = read_certificate(certificate)
        check(data['scale', '0'] == '6' and data['degree', '0'] == '3', 'fractional costs become the declared integer exponents')
        fixture([(1, (1,))], [(1, (2,))])
        produce(source, certificate)
        check(verify(source, certificate) == ('certified_weak', F(1), 2), 'common monomial removal is reconstructed')
        check(read_certificate(certificate)['common', '0'] == '1', 'nontrivial removed common factor is recorded')
        fractional = [['A', 'r', 1, '2/3', '1/2', 3], ['A', 'd', 0, '1/5', '1/2', 3], ['B', 'r', 1, '1/3', '1/3', 4], ['B', 'd', 0, 1, '1/3', 4]]
        fields = ['input', 'candidate', 'event', 'base', 'c0', 'c1']
        write_table(source, fields, fractional)
        produce(source, certificate)
        check(verify(source, certificate) == ('certified_strict', F(1), 1), 'rational costs and base masses with constant columns')
        data = read_certificate(certificate)
        check(data['scale', '0'] == '6' and data['scale', '1'] == '1', 'joint denominator scales')
        corrupted = base / 'corrompido.csv'
        for target in [('bu', '0,0'), ('u', '0,0'), ('r_a', '0,0'), ('status', '')]:
            changed = dict(data)
            changed[target] = 'refuted' if target[0] == 'status' else str(F(changed[target]) + 1)
            write_table(corrupted, ['section', 'index', 'value'], [(section, index, value) for (section, index), value in changed.items()])
            rejected(lambda: verify(source, corrupted), f'certificate corruption rejected: {target[0]}')
        swapped = [list(row) for row in fractional]
        swapped[0][2], swapped[1][2] = (0, 1)
        write_table(source, fields, swapped)
        rejected(lambda: verify(source, certificate), 'changed event rejected by source reconstruction')
        invalid = [('duplicate candidate', fractional + [fractional[0]]), ('empty event', [row[:2] + [0] + row[3:] for row in fractional]), ('negative cost', [fractional[0][:4] + ['-1', 3]] + fractional[1:]), ('zero base', [fractional[0][:3] + [0] + fractional[0][4:]] + fractional[1:])]
        for label, rows in invalid:
            write_table(source, fields, rows)
            rejected(lambda: produce(source, certificate), f'invalid input rejected: {label}')
        fixture([(1, (0,)), (4, (2,))], [(4, (1,))])
        rejected(lambda: produce(source, certificate, max_coefficients=2), 'resource cap cannot truncate certificate')
        rejected(lambda: produce(source, certificate, F(1), (F(0),)), 'zero parameter is not a finite-weight witness')
        rejected(lambda: produce(source, certificate, F(1, 2)), 'external multiplier below one is outside contract')
        fixture([(2, (1, 0)), (1, (0, 1))], [(1, (1, 0)), (1, (0, 1))])
        produce(source, certificate)
        check(verify(source, certificate) == ('certified_strict', F(1), 4), 'multivariate certificate reconstructed independently')
        produce(source, certificate, F(2))
        rejected(lambda: verify(source, certificate, max_coefficients=3), 'verifier enforces its resource cap')
    print('All registered program controls completed; no empirical or novelty claim follows.')
if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--diretorio', type=Path, required=True)
    run(parser.parse_args().diretorio)
