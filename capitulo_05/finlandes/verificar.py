import argparse
import csv
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
NAMES = ('WSP/VV', 'WSP', 'PP', '*X.H', '*REV', '*FLAT', 'ALIGN-L', 'FTBIN')
CODES = ('LIII', 'LAII', 'HHII', 'LHII')
ROWS = {'LIII': range(57, 63), 'LAII': range(21, 27), 'HHII': range(171, 177), 'LHII': range(75, 81)}

def mono(exponents):
    return {tuple(exponents): 1}

def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] = result.get(exponent, 0) + coefficient
    return {key: value for key, value in result.items() if value}

def neg(polynomial):
    return {key: -value for key, value in polynomial.items()}

def mul(*polynomials):
    result = mono([0] * 8)
    for polynomial in polynomials:
        current = {}
        for left, a in result.items():
            for right, b in polynomial.items():
                exponent = tuple((x + y for x, y in zip(left, right)))
                current[exponent] = current.get(exponent, 0) + a * b
        result = {key: value for key, value in current.items() if value}
    return result

def extract_csv(source):
    with source.open(encoding='utf-8', newline='') as stream:
        reader = csv.DictReader(stream)
        assert tuple(reader.fieldnames) == ('type', 'source_row', 'candidate', 'event', 'selected', 'blank_cells', *NAMES)
        rows = list(reader)
    assert [(r['type'], int(r['source_row'])) for r in rows] == [(name, i) for name in CODES for i in ROWS[name]]
    records = []
    for r in rows:
        label = r['candidate']
        segmental = label.translate(str.maketrans('', '', '().'))
        event = 'R' if segmental.endswith('ta') else 'D' if segmental.endswith('ja') else None
        index = int(r['source_row']) - ROWS[r['type']].start
        assert event == r['event'] == ('R' if index < 4 else 'D')
        assert r['selected'] == str(int(index in (0, 5)))
        costs = [int(r[name]) for name in NAMES]
        assert all(v >= 0 for v in costs)
        records.append(dict(type=r['type'], row=int(r['source_row']), candidate=label, event=event, selected=bool(int(r['selected'])), costs=costs, blanks=r['blank_cells'].split(',') if r['blank_cells'] else []))
    assert len(records) == 24 and sum(len(r['blanks']) for r in records) == 65
    return records

def extract(source):
    if source.suffix.lower() == ".csv":
        return extract_csv(source)
    import xlrd
    book = xlrd.open_workbook(str(source), on_demand=True)
    sheet = book.sheet_by_name('Sheet1')
    assert (sheet.nrows, sheet.ncols) == (254, 11)
    assert tuple(sheet.row_values(0)[3:11]) == NAMES
    assert tuple(sheet.row_values(1)[3:11]) == NAMES
    found = {name: [] for name in CODES}
    current = None
    for index in range(2, sheet.nrows):
        name = sheet.cell_value(index, 0)
        if name:
            current = name
        if current in found:
            found[current].append(index + 1)
    assert found == {name: list(ROWS[name]) for name in CODES}
    records = []
    for name in CODES:
        for index, row in enumerate(ROWS[name]):
            label = sheet.cell_value(row - 1, 1).split(' =')[0]
            segmental = label.translate(str.maketrans('', '', '().'))
            event = 'R' if segmental.endswith('ta') else 'D' if segmental.endswith('ja') else None
            assert event == ('R' if index < 4 else 'D')
            costs, blanks = ([], [])
            for column in range(3, 11):
                cell = sheet.cell(row - 1, column)
                if cell.ctype == xlrd.XL_CELL_EMPTY and cell.value == '':
                    costs.append(0)
                    blanks.append(chr(65 + column) + str(row))
                else:
                    assert cell.ctype == xlrd.XL_CELL_NUMBER
                    assert cell.value >= 0 and int(cell.value) == cell.value
                    costs.append(int(cell.value))
            records.append({'type': name, 'row': row, 'candidate': label, 'event': event, 'selected': index in (0, 5), 'costs': costs, 'blanks': blanks})
    book.release_resources()
    assert len(records) == 24 and sum((len(row['blanks']) for row in records)) == 65
    return records

def symbolic(groups):
    one = mono([0] * 8)
    t = [mono([int(i == j) for i in range(8)]) for j in range(8)]
    x = mul(t[0], t[1])
    z, d, e, f, g, h = t[2:]
    k = mono([0, 0, 0, 0, 1, 1, 4, -1])
    ell = mul(x, d, add(one, h))
    sign = add(k, x, neg(ell))
    qs = (g, mul(f, g), mul(x, z, f, g), mul(x, z, d, f, g))
    totals, numerators = ({}, {})
    for name, q in zip(CODES, qs):
        reference = groups[name][-1]['costs']
        masses = [mono([a - b for a, b in zip(row['costs'], reference)]) for row in groups[name]]
        assert masses == [k, mul(x, d, q, h), mul(x, d, q), x, q, one]
        totals[name] = add(*masses)
        assert totals[name] == add(one, k, x, mul(add(one, ell), q))
        numerators[name] = (masses[0], masses[-1], add(*masses[:4]), add(*masses[4:]))
    count = 0
    for index in range(3):
        left, right = CODES[index:index + 2]
        gap = add(qs[index], neg(qs[index + 1]))
        factors = (mul(k, add(one, ell)), add(one, ell), sign, neg(sign))
        for j, factor in enumerate(factors):
            cross = add(mul(numerators[right][j], totals[left]), neg(mul(numerators[left][j], totals[right])))
            assert cross == mul(factor, gap)
            count += 1
    assert count == 12
    print('PASS: 24 source masses and 12 polynomial identities')

def evaluate(rows, factors):
    masses = [prod((t ** v for t, v in zip(factors, row['costs']))) for row in rows]
    total = sum(masses)
    return (masses[0] / total, masses[-1] / total, sum(masses[:4]) / total, sum(masses[4:]) / total)

def odds(p):
    return p / (1 - p)

def bound(p):
    return 2 * p / (1 + p)

def numerical(groups):
    half, three = (F(1, 2), F(3, 4))
    points = {'positive': (half,) * 8, 'negative': (half, half, half, three, half, half, half, three), 'equal': (half, half, half, three, F(10, 27), half, three, three), 'zero_weights': (F(1),) * 8}
    for denominator in (10, 100, 1000):
        epsilon = F(1, denominator)
        points[f'path_{denominator}'] = (epsilon, 1 - epsilon, 1 - epsilon, 1 - epsilon, half, 1 - epsilon, 1 - epsilon, 1 - epsilon)
    values, output = ({}, [])
    for name, factors in points.items():
        values[name] = tuple((evaluate(groups[code], factors) for code in CODES))
        for code, result in zip(CODES, values[name]):
            assert result[2] + result[3] == 1
            output.append((name, code, *map(str, result)))
        for left, right in combinations(range(4), 2):
            pa, pb = (values[name][left][2], values[name][right][2])
            assert odds(pb) / odds(pa) < 2 and pb < bound(pa)
    assert values['positive'][1] == (F(2, 101), F(64, 101), F(21, 101), F(80, 101))
    assert values['positive'][2] == (F(16, 675), F(512, 675), F(49, 225), F(176, 225))
    assert values['positive'][1][3] - values['positive'][2][3] == F(224, 22725)
    assert all((value[2:] == (F(21, 85), F(64, 85)) for value in values['equal']))
    assert all((values['negative'][i][2] > values['negative'][i + 1][2] for i in range(3)))
    mixtures = ((('positive', F(1, 3)), ('negative', F(2, 3))), (('equal', F(1, 4)), ('zero_weights', F(1, 4)), ('path_1000', F(1, 2))))
    for components in mixtures:
        assert sum((weight for _, weight in components)) == 1
        ps = tuple((sum((weight * values[name][i][2] for name, weight in components)) for i in range(4)))
        for left, right in combinations(range(4), 2):
            mean_bound = sum((weight * bound(values[name][left][2]) for name, weight in components))
            assert ps[right] < mean_bound <= bound(ps[left])
    assert bound(F(43, 1000)) == F(86, 1043)
    assert bound(F(87, 2000)) == F(174, 2087) < F(1627, 2000)
    assert F(1627, 2000) - F(174, 2087) == F(3047549, 4174000)
    print('PASS: 7 fixed points, 6 ordered pairs per point, 2 fixed common mixtures and rounding bounds')
    print('Finite checks accompany the proof; no fitting or population inference.')
    return output

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--source', type=Path, default=Path(__file__).resolve().with_name('candidatos.csv'))
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError(args.output)
    records = extract(args.source)
    groups = {name: [row for row in records if row['type'] == name] for name in CODES}
    symbolic(groups)
    probabilities = numerical(groups)
    args.output.mkdir(parents=True)
    with (args.output / 'candidatos.csv').open('w', encoding='utf-8', newline='') as stream:
        writer = csv.writer(stream, delimiter=',')
        writer.writerow(('type', 'source_row', 'candidate', 'event', 'selected', 'blank_cells', *NAMES))
        for row in records:
            writer.writerow((row['type'], row['row'], row['candidate'], row['event'], int(row['selected']), ','.join(row['blanks']), *row['costs']))
    with (args.output / 'probabilidades.csv').open('w', encoding='utf-8', newline='') as stream:
        writer = csv.writer(stream, delimiter=',')
        writer.writerow(('point', 'type', 'selected_retention', 'selected_deletion', 'retention', 'deletion'))
        writer.writerows(probabilities)
    print('PASS: source extraction and exact probabilities written to the requested output directory')
if __name__ == '__main__':
    main()
