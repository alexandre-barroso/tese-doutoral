from fractions import Fraction as F
import math

def exp_bounds(x, n=60):
    if x < 0:
        lo, hi = exp_bounds(-x, n)
        return (1 / hi, 1 / lo)
    total = term = F(1)
    for k in range(1, n + 1):
        term *= x / k
        total += term
    ratio = x / F(n + 2)
    if ratio >= 1:
        raise ValueError('Argumento fora da cota de resto')
    return (total, total + term * x / F(n + 1) / (1 - ratio))

def log_normalizer_bounds(variance):

    def atan_bounds(x):
        s = sum(((-1) ** k * x ** (2 * k + 1) / F(2 * k + 1) for k in range(20)))
        return (s, s + x ** 41 / F(41))
    a, b = (atan_bounds(F(1, 5)), atan_bounds(F(1, 239)))
    plo, phi = (16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0])
    ylo, yhi = (2 * variance * plo, 2 * variance * phi)
    proposal = F(str(math.log(float((ylo + yhi) / 2))))
    lo, hi = (proposal - F(1, 10 ** 12), proposal + F(1, 10 ** 12))
    if not (exp_bounds(lo)[1] < ylo and exp_bounds(hi)[0] > yhi):
        raise ValueError('Logaritmo sem certificacao separada')
    return (lo / 2, hi / 2)

def value(q, u):
    h, g, c = q
    return sum((u[i] * h[i][j] * u[j] for i in range(len(u)) for j in range(len(u)))) - 2 * sum((a * b for a, b in zip(g, u))) + c

def minimum(q):
    h, g, c = q
    n = len(g)
    if n == 1:
        if h[0][0] > 0:
            return c - g[0] ** 2 / h[0][0]
        if h[0][0] == 0 and g[0] == 0:
            return c
        return None
    if n != 2 or h[0][1] != h[1][0]:
        raise ValueError('Forma nao simetrica1D/2D')
    a, b, d = (h[0][0], h[0][1], h[1][1])
    det = a * d - b * b
    if a < 0 or d < 0 or det < 0:
        return None
    if det > 0:
        return c - (d * g[0] ** 2 - 2 * b * g[0] * g[1] + a * g[1] ** 2) / det
    if a > 0 and a * g[1] == b * g[0]:
        return c - g[0] ** 2 / a
    if d > 0 and d * g[0] == b * g[1]:
        return c - g[1] ** 2 / d
    if a == b == d == g[0] == g[1] == 0:
        return c
    return None

def mix(qs, weights):
    if len(qs) != len(weights) or any((x < 0 for x in weights)) or sum(weights) != 1:
        raise ValueError('Multiplicadores inadmissiveis')
    n = len(qs[0][1])
    return ([[sum((w * q[0][i][j] for q, w in zip(qs, weights))) for j in range(n)] for i in range(n)], [sum((w * q[1][i] for q, w in zip(qs, weights))) for i in range(n)], sum((w * q[2] for q, w in zip(qs, weights))))

def certificate(qs, weights):
    try:
        bound = minimum(mix(qs, weights))
    except ValueError:
        return (False, None)
    return (bound is not None and bound >= 0, bound)

def interval(q):
    h, g, c = q
    a = float(h[0][0])
    b = -2 * float(g[0])
    c = float(c)
    if a == 0:
        if b == 0:
            return (-math.inf, math.inf) if c < 0 else None
        return (-math.inf, -c / b) if b > 0 else (-c / b, math.inf)
    disc = b * b - 4 * a * c
    if a < 0:
        raise ValueError('Quadratica nao convexa')
    if disc <= 0:
        return None
    x1 = (-b - math.sqrt(disc)) / (2 * a)
    x2 = (-b + math.sqrt(disc)) / (2 * a)
    return (x1, x2)

def tests():
    q = lambda h, g, c: ([[F(h)]], [F(g)], F(c))
    a = q(1, 0, -1)
    b = q(1, F(1, 2), F(-3, 4))
    assert value(a, [F(0)]) < 0 and value(b, [F(0)]) < 0
    left = q(1, 0, -1)
    right = q(1, 3, 8)
    assert interval(left) and interval(right)
    ok, bound = certificate([left, right], [F(1, 2), F(1, 2)])
    assert ok and bound == F(5, 4)
    impossible = q(1, 0, 1)
    assert interval(impossible) is None and certificate([impossible], [F(1)])[0]
    touch = q(1, 2, 3)
    assert interval(left)[1] == interval(touch)[0]
    assert certificate([left, touch], [F(1, 2), F(1, 2)]) == (True, F(0))
    qc = ([[F(1), F(0)], [F(0), F(0)]], [F(0), F(0)], F(-1))
    qd = ([[F(0), F(0)], [F(0), F(1)]], [F(0), F(3)], F(8))
    assert value(qc, [F(0), F(3)]) < 0 and value(qd, [F(0), F(3)]) < 0
    assert not certificate([left, right], [F(-1), F(2)])[0]
    assert not certificate([a], [F(1)])[0]
    y = [F(1), F(3)]
    x = [F(1), F(2)]
    u = F(1)
    w = [F(1, 2), F(1, 2)]
    qq = ([[sum((wi * xi * xi for wi, xi in zip(w, x)))]], [sum((wi * xi * yi for wi, xi, yi in zip(w, x, y)))], sum((wi * yi * yi for wi, yi in zip(w, y))))
    assert value(qq, [u]) == sum((wi * (yi - u * xi) ** 2 for wi, xi, yi in zip(w, x, y)))
    lo, hi = log_normalizer_bounds(F(1, 40))
    assert lo < F(str(math.log(2 * math.pi / 40) / 2)) < hi
    return 9
