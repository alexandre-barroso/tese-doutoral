import argparse
import sys
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from entrada import read_certificate, read_input

def require(condition, message):
    if not condition:
        raise ValueError(message)

def recover_power(values, degree):
    indices = tuple(product(*(range(d + 1) for d in degree)))
    require(set(values) == set(indices), 'Missing or additional Bernstein index')
    result = dict(values)
    for axis, d in enumerate(degree):
        updated = {}
        for origin in indices:
            if origin[axis] != 0:
                continue
            line = [origin[:axis] + (j,) + origin[axis + 1:] for j in range(d + 1)]
            for k in range(d + 1):
                difference = sum(((-1) ** (k - j) * comb(k, j) * result[line[j]] for j in range(k + 1)), F(0))
                updated[line[k]] = comb(d, k) * difference
        result = updated
    return {index: value for index, value in result.items() if value}

def verify(source, certificate, max_coefficients=200000):
    names, groups, rows, scales = read_input(source)
    data = read_certificate(certificate)
    allowed = {'status', 'mode', 'input', 'constraint', 'scale', 'degree', 'common', 'shift_a', 'shift_b', 'u', 'v', 'bu', 'bv', 'r_a', 'd_a', 'r_b', 'd_b', 'multiplier', 'point'}
    require(all((section in allowed for section, index in data)), 'Unknown certificate section')

    def scalar(section):
        require({index for name, index in data if name == section} == {''}, 'Invalid scalar field')
        return data[section, '']

    def vector(section, count):
        require({index for name, index in data if name == section} == {str(i) for i in range(count)}, 'Invalid vector field')
        return tuple((data[section, str(i)] for i in range(count)))
    dimension = len(names)
    require(vector('input', 2) == tuple(groups), 'Input identity differs')
    require(vector('constraint', dimension) == tuple(names), 'Constraint identity differs')
    require(tuple(map(int, vector('scale', dimension))) == scales, 'Cost scales differ')
    degree = tuple(map(int, vector('degree', dimension)))
    require(all((d >= 0 for d in degree)), 'Negative degree')
    require(max_coefficients >= 1 and prod((d + 1 for d in degree)) <= max_coefficients, 'Coefficient resource limit')
    common = tuple(map(int, vector('common', dimension)))
    require(all((e >= 0 for e in common)), 'Negative common factor')
    shifts = [tuple(map(F, vector(section, dimension))) for section in ('shift_a', 'shift_b')]
    for group, shift in zip(groups, shifts):
        require(shift == tuple((min((row[4][j] for row in rows if row[0] == group)) for j in range(dimension))), 'Input shift differs')
    removed = tuple((int((a + b) * s) + c for a, b, s, c in zip(*shifts, scales, common)))

    def read_polynomial(section, limit=True):
        result = {}
        for (name, key), value in data.items():
            if name != section:
                continue
            index = tuple(map(int, key.split(',')))
            require(len(index) == dimension and all((e >= 0 and (not limit or e <= d) for e, d in zip(index, degree))), 'Invalid polynomial index')
            require(index not in result, 'Duplicate normalized index')
            result[index] = F(value)
        require(bool(result), 'Empty polynomial')
        return result
    u, v, bu, bv = (read_polynomial(section) for section in ('u', 'v', 'bu', 'bv'))
    require(all((value > 0 for value in tuple(u.values()) + tuple(v.values()))), 'Nonpositive mass coefficient')
    for section, group, event, shift in [('r_a', groups[0], 1, shifts[0]), ('d_a', groups[0], 0, shifts[0]), ('r_b', groups[1], 1, shifts[1]), ('d_b', groups[1], 0, shifts[1])]:
        expected = {}
        for row in rows:
            if row[0] == group and row[2] == event:
                index = tuple((int((x - y) * s) for x, y, s in zip(row[4], shift, scales)))
                expected[index] = expected.get(index, F(0)) + row[3]
        require(read_polynomial(section, False) == expected, 'Source mass identity failed')
    originals = []
    for first_event, second_event in ((1, 0), (0, 1)):
        original = {}
        for a in rows:
            if a[0] != groups[0] or a[2] != first_event:
                continue
            for b in rows:
                if b[0] != groups[1] or b[2] != second_event:
                    continue
                index = tuple((int((x + y) * s) for x, y, s in zip(a[4], b[4], scales)))
                original[index] = original.get(index, F(0)) + a[3] * b[3]
        originals.append(original)
    for reduced, original in zip((u, v), originals):
        reconstructed = {tuple((e + r for e, r in zip(index, removed))): value for index, value in reduced.items()}
        require(reconstructed == original, 'Source polynomial identity failed')
    require(all((min((index[j] for index in tuple(u) + tuple(v))) == 0 for j in range(dimension))), 'Common factor was not fully removed')
    require(degree == tuple((max((index[j] for index in tuple(u) + tuple(v))) for j in range(dimension))), 'Degree differs from the registered rule')
    require(recover_power(bu, degree) == u and recover_power(bv, degree) == v, 'Inverse basis reconstruction failed')
    require(all((x >= 0 for x in tuple(bu.values()) + tuple(bv.values()))), 'Invalid mass basis coefficient')
    mode, status = (scalar('mode'), scalar('status'))
    require(mode in ('automatic', 'external'), 'Unknown selection mode')
    obstruction = any((bu[index] == 0 and bv[index] > 0 for index in bu))
    multiplier = F(scalar('multiplier')) if any((name == 'multiplier' for name, index in data)) else None
    if mode == 'automatic':
        selected = None if obstruction else max(F(1), max((bv[index] / bu[index] for index in bu if bu[index])))
        require(multiplier == selected, 'Automatic multiplier differs')
    else:
        require(multiplier is not None and multiplier >= 1, 'Invalid external multiplier')
    point = tuple(map(F, vector('point', dimension))) if any((name == 'point' for name, index in data)) else None
    if point is not None:
        require(all((0 < t <= 1 for t in point)), 'Witness is outside the finite domain')
    expected = 'inconclusive'
    if multiplier is not None:
        gap = {index: multiplier * bu[index] - bv[index] for index in bu}
        if all((value >= 0 for value in gap.values())):
            expected = 'certified_strict' if gap[degree] > 0 else 'certified_weak'
        elif point is not None:
            values = [sum((coefficient * prod((t ** e for t, e in zip(point, index))) for index, coefficient in polynomial.items()), F(0)) for polynomial in (u, v)]
            if multiplier * values[0] < values[1]:
                expected = 'refuted'
    require(status == expected, 'Conclusion does not follow from certificate')
    return (status, multiplier, len(bu))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--entrada', type=Path, required=True)
    parser.add_argument('--certificado', type=Path, required=True)
    parser.add_argument('--max-coeficientes', type=int, default=200000)
    args = parser.parse_args()
    print(verify(args.entrada, args.certificado, args.max_coeficientes))
if __name__ == '__main__':
    main()
