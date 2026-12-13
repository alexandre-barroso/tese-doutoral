from fractions import Fraction as Q
from pathlib import Path
import csv
from itertools import product


def main():
    rows = list(csv.DictReader((Path(__file__).parent / 'lituano.csv').open()))
    assert len(rows) == 24
    target = {'PG': 6, 'PB': 3, 'TT': 1}
    for values in product((Q(0), Q(1), Q(2), Q(4)), repeat=5):
        c, r, d, a, n = values
        for lam in (Q(0), Q(1, 8), Q(1, 2), Q(1)):
            weights = (c, r, d, a, n, lam * a, lam * n)
            costs = {tag: [] for tag in target}
            for row in rows:
                cost = sum(Q(row[k]) * w for k, w in zip(('c', 'r', 'd', 'a', 'n', 'lambda_a', 'lambda_n'), weights))
                costs[row['input']].append(cost)
            won = all(all(costs[tag][index] < other for j, other in enumerate(costs[tag]) if j != index) for tag, index in target.items())
            region = 0 < c < d and c < r and d < a and d < n and d < c + lam * n and d < c + lam * a
            assert won == region
    witnesses = [((1, 3, 2, 4, 4, 0), (1, -1, -1)), ((2, 3, 1, 4, 4, 0), (-1, 1, 1)), ((1, 4, 2, 16, 16, Q(1, 8)), (1, 1, 1))]
    for (c, r, d, a, n, lam), expected in witnesses:
        weights = (c, r, d, a, n, lam * a, lam * n)
        margins = []
        for tag, index in target.items():
            costs = [sum(Q(row[k]) * w for k, w in zip(('c', 'r', 'd', 'a', 'n', 'lambda_a', 'lambda_n'), weights)) for row in rows if row['input'] == tag]
            margins.append(min(cost - costs[index] for j, cost in enumerate(costs) if j != index))
        assert tuple(margins) == expected
    print('PASS: 24 celulas, sete condicoes e testemunhas exatas; quantificacao real em lituano.wls')


if __name__ == '__main__':
    main()
