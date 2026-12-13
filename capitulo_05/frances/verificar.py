from fractions import Fraction as Q
from itertools import product
import csv
from pathlib import Path


def weights(aw, ak, beta, gamma, lam):
    if gamma < 0 or not 0 <= lam <= 1 or lam == 1 and aw > ak:
        raise ValueError('parametros fora da familia')
    if lam < 1:
        c = max(0, -beta, aw, (aw - lam * ak)/(1 - lam ** 2))
        s = max(0, lam * c - ak)
        return c, beta + c, gamma, s, ak - lam * c + s, c - lam * s - aw
    c = max(0, -beta, aw)
    return c, beta + c, gamma, c - aw, ak - aw, Q(0)


def logits(ws, lam, x, y):
    c, b, g, s, m, d = ws
    return c * (1 - x) + b * x + g * y - lam * s - d, lam * (c * (1 - x) + b * x + g * y) + m - s


def verify():
    for aw, ak, beta, gamma, lam in product(map(Q, (-2, 0, 2)), map(Q, (-3, 0, 3)), map(Q, (-1, 0, 1)), map(Q, (0, 1)), (Q(0), Q(1, 2), Q(9, 10), Q(1))):
        if lam == 1 and aw > ak:
            continue
        ws = weights(aw, ak, beta, gamma, lam)
        assert all(w >= 0 for w in ws)
        cells = {xy: logits(ws, lam, *xy) for xy in product((0, 1), repeat=2)}
        for (x, y), (word, clitic) in cells.items():
            assert word == aw + beta * x + gamma * y
            assert clitic == ak + lam * beta * x + lam * gamma * y
        for u, v in product(cells, repeat=2):
            assert cells[v][1] - cells[u][1] == lam * (cells[v][0] - cells[u][0])
    for x, y in product((0, 1), repeat=2):
        for vector in ((-1, x, y, 0, -1, 1-x), (-1, x, y, 1, 0, 1-x)):
            assert sum(v * v for v in vector) == 3 + y
    rows = list(csv.DictReader((Path(__file__).parent / 'oito_contextos.csv').open()))
    ws = weights(Q(-1), Q(0), Q(2), Q(1), Q(1, 2))
    for row in rows:
        word, clitic = logits(ws, Q(1, 2), int(row['x']), int(row['y']))
        assert word == Q(row['palavra']) and clitic == Q(row['clitico'])
    assert Q(13, 7) != 2
    print('PASS: oito contextos, construcao dos pesos nao negativos e variancias NHG')


if __name__ == '__main__':
    verify()
