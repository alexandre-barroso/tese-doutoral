from fractions import Fraction as Q
from itertools import product
import csv
from pathlib import Path


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def verify():
    for w, eta in product(map(Q, (-2, -1, 0, 1, 2)), (Q(1, 10), Q(1, 2), Q(3, 4))):
        exact = ((1 - eta) * w, (1 - eta) ** 2 * w ** 2)
        euler = ((1 - eta) * w, (1 - 2 * eta) * w ** 2)
        assert exact[1] == exact[0] ** 2
        assert exact[1] - euler[1] == eta ** 2 * w ** 2
        assert (euler[1] == euler[0] ** 2) == (w == 0)
    for d, w, g, eta in product((Q(1, 2), Q(2), Q(3)), (Q(0), Q(1)), (Q(-4), Q(-1), Q(2)), (Q(1, 10), Q(1))):
        u = w / d
        target = max(Q(0), w + eta * g) / d
        translated = max(Q(0), u + eta / d ** 2 * (d * g))
        assert target == translated
    j = [[Q(1), Q(0)], [Q(0), Q(1)], [Q(2), Q(3)]]
    jt = transpose(j)
    g = [[Q(1)], [Q(2)], [Q(4)]]
    assert multiply(j, multiply(jt, g)) == multiply(multiply(j, jt), g)
    rows = list(csv.DictReader((Path(__file__).parent / 'passo_curva.csv').open()))
    for row in rows:
        w, eta = Q(row['w']), Q(row['eta'])
        assert Q(row['exato_1']) == (1 - eta) * w
        assert Q(row['exato_2']) == (1 - eta) ** 2 * w ** 2
        assert Q(row['euler_2']) == (1 - 2 * eta) * w ** 2
    print('PASS: transporte linear projetado, curvatura e contas exatas declaradas')


if __name__ == '__main__':
    verify()
