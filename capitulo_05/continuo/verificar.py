from fractions import Fraction as Q
import csv
from pathlib import Path


def profile(n, h, m):
    c = m / (2 * h)
    k = 1
    while c * k * (k + 1) / 2 < 1:
        k += 1
    if n < k:
        drops = [c * (n - i + 1) for i in range(1, n + 1)]
        multiplier = Q(0)
    else:
        drops = [Q(1, k) + c * (Q(k + 1, 2) - i) for i in range(1, k + 1)] + [Q(0)] * (n - k)
        multiplier = m * Q(2 * n - k + 1, 2) - 2 * h / k
    return drops, multiplier


def verify():
    for n in range(1, 15):
        for h, m in ((Q(5), Q(1)), (Q(1), Q(1)), (Q(7, 3), Q(2, 3))):
            drops, eta = profile(n, h, m)
            assert all(x >= 0 for x in drops) and sum(drops) <= 1 and eta >= 0
            assert eta * (sum(drops) - 1) == 0
            for i, x in enumerate(drops, 1):
                mu = 2 * h * x - m * (n - i + 1) + eta
                assert mu >= 0 and mu * x == 0
            current = [1 - sum(drops[:i]) for i in range(1, n + 1)]
            if n >= 4 and h == 5 and m == 1:
                assert current[:4] == [Q(3, 5), Q(3, 10), Q(1, 10), 0]
    x, y = Q(2, 5), Q(1, 5)
    energy = (1 - x) ** 2 + (x - y) ** 2 + x ** 2 + y ** 2
    assert energy == Q(3, 5)
    assert (1 - Q(1, 2)) ** 2 + (Q(1, 2) - Q(1, 4)) ** 2 + Q(1, 2) ** 2 + Q(1, 4) ** 2 == Q(5, 8)
    rows = list(csv.DictReader((Path(__file__).parent / 'perfis.csv').open()))
    for row in rows:
        xs = [Q(v) for v in row['perfil'].split(';')]
        e = Q(5) * sum(max(xs[i - 1] - xs[i], 0) ** 2 for i in range(1, len(xs))) + sum(xs)
        cat, ident = min(xs[0], 1 - xs[0]), abs(Q(4, 5) - xs[0])
        assert Q(row['custo']) == 30 * cat + 10 * ident + e
    print('PASS: certificados KKT racionais e custos dos perfis declarados')


if __name__ == '__main__':
    verify()
