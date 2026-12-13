import argparse
import csv
from fractions import Fraction as F
from math import prod
from pathlib import Path
NAMES = ('WSP/VV', 'WSP', 'PP', '*X.H', '*REV', '*FLAT', 'ALIGN-L', 'FTBIN')
CODES = ('LIII', 'LAII', 'HHII', 'LHII')
ROWS = ((57, 63), (21, 27), (171, 177), (75, 81))

def read_rows(source):
    with source.open(encoding='utf-8', newline='') as stream:
        reader = csv.DictReader(stream, delimiter=',')
        expected = ('type', 'source_row', 'candidate', 'event', 'selected', 'blank_cells', *NAMES)
        if tuple(reader.fieldnames or ()) != expected:
            raise ValueError('Unexpected extraction schema')
        records = list(reader)
    if len(records) != 24:
        raise ValueError('Expected the 24 extracted candidates')
    groups = {}
    for name, bounds in zip(CODES, ROWS):
        rows = [row for row in records if row['type'] == name]
        if tuple((int(row['source_row']) for row in rows)) != tuple(range(*bounds)):
            raise ValueError('Unexpected source rows or order')
        if tuple((row['event'] for row in rows)) != ('R', 'R', 'R', 'R', 'D', 'D'):
            raise ValueError('Unexpected observation classes')
        groups[name] = [tuple((int(row[column]) for column in NAMES)) for row in rows]
        if any((value < 0 for row in groups[name] for value in row)):
            raise ValueError('Costs must be nonnegative integers')
    return groups

def odds(value):
    return value / (1 - value)

def evaluate(groups, factors, multiplier):
    assert len(factors) == 8 and all((0 < value <= 1 for value in factors))
    assert 0 <= multiplier <= 1
    t1, t2, z, d, e, f, g, h = factors
    x = t1 * t2
    k = e * f * g ** 4 / h
    intercept = k + multiplier * x
    slope = x * d * (h + multiplier)
    qs = (g, f * g, x * z * f * g, x * z * d * f * g)
    penalties = (F(1), F(1), multiplier, multiplier, F(1), F(1))
    values = []
    for name, q in zip(CODES, qs):
        masses = [u * prod((t ** v for t, v in zip(factors, row))) for row, u in zip(groups[name], penalties)]
        value = sum(masses[:4]) / sum(masses)
        assert odds(value) == (intercept + slope * q) / (1 + q)
        values.append(value)
    for left in range(4):
        for right in range(left + 1, 4):
            ratio = odds(values[right]) / odds(values[left])
            assert ratio <= (1 + qs[left]) / (1 + qs[right]) < 2
    return tuple(values)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--candidates', type=Path, required=True)
    args = parser.parse_args()
    groups = read_rows(args.candidates)
    factors = (F(1, 2), F(3, 4), F(2, 3), F(4, 5), F(1, 3), F(3, 5), F(5, 7), F(7, 8))
    multipliers = (F(1, 5), F(1, 100), F(0))
    weights = (F(1, 3), F(1, 4), F(5, 12))
    profiles = [evaluate(groups, factors, value) for value in multipliers]
    assert sum(weights) == 1
    mixed = [sum((weight * profile[i] for weight, profile in zip(weights, profiles))) for i in range(4)]
    for left in range(4):
        for right in range(left + 1, 4):
            assert mixed[right] < 2 * mixed[left] / (1 + mixed[left])
    print('Shared mixture with varying focal penalties: passed')
    for multiplier in multipliers:
        ratios = []
        for denominator in (100, 1000, 10000):
            epsilon = F(1, denominator)
            values = (epsilon, 1 - epsilon, 1 - epsilon, 1 - epsilon, F(1, 2), 1 - epsilon, 1 - epsilon, 1 - epsilon)
            probabilities = evaluate(groups, values, multiplier)
            ratios.append(odds(probabilities[2]) / odds(probabilities[1]))
        assert ratios[0] < ratios[1] < ratios[2] < 2
        print(f'factor={multiplier} ratios=' + ','.join((f'{float(value):.12f}' for value in ratios)))
    print('Exact finite checks of the focal repair; zero is a separate limiting domain.')
    print('No fitting, population inference or proof by numerical sampling.')
if __name__ == '__main__':
    main()
