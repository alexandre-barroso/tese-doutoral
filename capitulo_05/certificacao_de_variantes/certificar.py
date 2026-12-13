import argparse
import sys
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from entrada import read_input, write_table

def multiply(first, second):
    result = {}
    for a, x in first.items():
        for b, y in second.items():
            index = tuple((i + j for i, j in zip(a, b)))
            result[index] = result.get(index, F(0)) + x * y
    return result

def prepare(path):
    names, groups, rows, scales = read_input(path)
    dimension = len(names)
    shifts = {group: tuple((min((row[4][j] for row in rows if row[0] == group)) for j in range(dimension))) for group in groups}
    masses = {(group, event): {} for group in groups for event in (0, 1)}
    for group, identifier, event, base, costs in rows:
        exponent = tuple((int((cost - shift) * scale) for cost, shift, scale in zip(costs, shifts[group], scales)))
        bucket = masses[group, event]
        bucket[exponent] = bucket.get(exponent, F(0)) + base
    u = multiply(masses[groups[0], 1], masses[groups[1], 0])
    v = multiply(masses[groups[1], 1], masses[groups[0], 0])
    common = tuple((min((index[j] for index in tuple(u) + tuple(v))) for j in range(dimension)))

    def reduce(polynomial):
        return {tuple((i - j for i, j in zip(index, common))): value for index, value in polynomial.items()}
    u, v = (reduce(u), reduce(v))
    degree = tuple((max((index[j] for index in tuple(u) + tuple(v))) for j in range(dimension)))
    return (names, groups, scales, shifts, common, degree, u, v, masses)

def bernstein(polynomial, degree):
    indices = tuple(product(*(range(d + 1) for d in degree)))
    values = {index: polynomial.get(index, F(0)) for index in indices}
    for axis, d in enumerate(degree):
        updated = {}
        for origin in indices:
            if origin[axis]:
                continue
            line = [origin[:axis] + (k,) + origin[axis + 1:] for k in range(d + 1)]
            for j, target in enumerate(line):
                updated[target] = sum((values[line[k]] * F(comb(j, k), comb(d, k)) for k in range(j + 1)), F(0))
        values = updated
    return values

def evaluate(polynomial, point):
    return sum((coefficient * prod((t ** e for t, e in zip(point, index))) for index, coefficient in polynomial.items()), F(0))

def produce(source, destination, multiplier=None, point=None, max_coefficients=200000):
    names, groups, scales, shifts, common, degree, u, v, masses = prepare(source)
    count = prod((d + 1 for d in degree))
    if max_coefficients < 1 or count > max_coefficients:
        raise MemoryError(f'Coefficient limit: required={count}, permitted={max_coefficients}')
    if multiplier is not None and (not isinstance(multiplier, F) or multiplier < 1):
        raise ValueError('The external multiplier must be rational and at least one')
    if point is not None and (len(point) != len(names) or any((t <= 0 or t > 1 for t in point))):
        raise ValueError('The witness must correspond to finite nonnegative weights')
    bu, bv = (bernstein(u, degree), bernstein(v, degree))
    obstruction = any((bu[index] == 0 and bv[index] > 0 for index in bu))
    mode = 'automatic' if multiplier is None else 'external'
    if multiplier is None and (not obstruction):
        multiplier = max(F(1), max((bv[index] / bu[index] for index in bu if bu[index] > 0)))
    status = 'inconclusive'
    if multiplier is not None:
        differences = {index: multiplier * bu[index] - bv[index] for index in bu}
        if min(differences.values()) >= 0:
            status = 'certified_strict' if differences[degree] > 0 else 'certified_weak'
        elif point is not None and multiplier * evaluate(u, point) - evaluate(v, point) < 0:
            status = 'refuted'
    records = [('status', '', status), ('mode', '', mode)]
    records += [('input', str(i), group) for i, group in enumerate(groups)]
    records += [('constraint', str(i), name) for i, name in enumerate(names)]
    for section, values in [('scale', scales), ('degree', degree), ('common', common), ('shift_a', shifts[groups[0]]), ('shift_b', shifts[groups[1]])]:
        records += [(section, str(i), str(value)) for i, value in enumerate(values)]
    for section, values in [('u', u), ('v', v), ('bu', bu), ('bv', bv)]:
        records += [(section, ','.join(map(str, index)), str(value)) for index, value in sorted(values.items())]
    for section, key in [('r_a', (groups[0], 1)), ('d_a', (groups[0], 0)), ('r_b', (groups[1], 1)), ('d_b', (groups[1], 0))]:
        records += [(section, ','.join(map(str, index)), str(value)) for index, value in sorted(masses[key].items())]
    if multiplier is not None:
        records.append(('multiplier', '', str(multiplier)))
    if point is not None:
        records += [('point', str(i), str(t)) for i, t in enumerate(point)]
    write_table(destination, ['section', 'index', 'value'], records)
    return (status, multiplier, count)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--entrada', type=Path, required=True)
    parser.add_argument('--saida', type=Path, required=True)
    parser.add_argument('--multiplicador', type=F)
    parser.add_argument('--ponto')
    parser.add_argument('--max-coeficientes', type=int, default=200000)
    args = parser.parse_args()
    point = None if args.ponto is None else tuple((F(x) for x in args.ponto.split(',')))
    print(produce(args.entrada, args.saida, args.multiplicador, point, args.max_coeficientes))
if __name__ == '__main__':
    main()
