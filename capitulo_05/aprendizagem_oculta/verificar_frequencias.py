import math
import platform
from decimal import Decimal, localcontext
INTERIOR = ((2, 1, 3, 1), (1, 2, 1, 3), (1, 1, 3, 1), (4, 2, 1, 2))
BOUNDARY = ((0, 0, 0, 0), (0, 2, 3, 0), (2, 0, 0, 3))
ALPHAS = (0.1, 0.3, 0.45, 0.5, 0.7, 0.9)

def lse(xs):
    m = max(xs)
    return m + math.log(math.fsum((math.exp(x - m) for x in xs)))

def tables(c):
    return ((((0, -1, 0, 0), (-1, 0, 0, 0)), (1,)), (((0, -1, -c, 0), (-1, 0, -c, 0), (0, -1, 0, -1), (-1, 0, 0, -1)), (1, 2)))

def direct(w, alpha, c):
    value = 0.0
    grad = [0.0] * 4
    probs, events, posts = ([], [], [])
    for frequency, (rows, target) in zip((alpha, 1 - alpha), tables(c)):
        h = [math.fsum((a * b for a, b in zip(row, w))) for row in rows]
        logz = lse(h)
        loge = lse([h[j] for j in target])
        p = [math.exp(v - logz) for v in h]
        post = [math.exp(v - loge) if j in target else 0.0 for j, v in enumerate(h)]
        value += frequency * (loge - logz)
        for j in range(4):
            grad[j] += frequency * math.fsum(((post[i] - p[i]) * rows[i][j] for i in range(len(rows))))
        probs.extend(p)
        posts.extend(post)
        events.append(math.exp(loge - logz))
    return (value, grad, probs, events, posts)

def logistic_pair(x):
    if x >= 0:
        e = math.exp(-x)
        return (1 / (1 + e), e / (1 + e))
    e = math.exp(x)
    return (e / (1 + e), 1 / (1 + e))

def factored(w, alpha, c):
    p, pb = logistic_pair(w[1] - w[0])
    q, qb = logistic_pair(w[3] - c * w[2])
    s = p * q + pb * qb
    gx = alpha * pb + (1 - alpha) * p * pb * (q - qb) / s
    gy = (1 - alpha) * (p - pb) * q * qb / s
    return (alpha * math.log(p) + (1 - alpha) * math.log(s), [-gx, gx, -c * gy, gy], [pb, p, pb * q, p * q, pb * qb, p * qb], [p, s])

def main():
    print('PYTHON', platform.python_version())
    print('TABLES c=1', tables(1))
    equivalence_error = 0.0
    fd_error = 0.0
    fd_count = 0
    for alpha in ALPHAS:
        for c in (1, 2):
            for w in INTERIOR + BOUNDARY:
                a = direct(w, alpha, c)
                b = factored(w, alpha, c)
                diffs = [abs(a[0] - b[0])]
                for j in (1, 2, 3):
                    diffs.extend((abs(u - v) for u, v in zip(a[j], b[j])))
                equivalence_error = max(equivalence_error, *diffs)
                assert max(diffs) <= 2e-12
                assert abs(sum(a[2][:2]) - 1) <= 2e-12 and abs(sum(a[2][2:]) - 1) <= 2e-12
                assert abs(sum(a[4][:2]) - 1) <= 2e-12 and abs(sum(a[4][2:]) - 1) <= 2e-12
                if w in INTERIOR:
                    for step in (0.0001, 1e-05, 1e-06):
                        for j in range(4):
                            plus, minus = (list(w), list(w))
                            plus[j] += step
                            minus[j] -= step
                            fd = (direct(plus, alpha, c)[0] - direct(minus, alpha, c)[0]) / (2 * step)
                            error = abs(fd - a[1][j])
                            fd_error = max(fd_error, error)
                            fd_count += 1
                            assert error <= 2e-08 + 1e-06 * abs(a[1][j]), (w, alpha, c, step, j, fd, a[1][j])
    print('PASS sum_factorization 84 points max_error', format(equivalence_error, '.17g'))
    print('PASS central_differences', fd_count, 'max_error', format(fd_error, '.17g'))
    for alpha in ALPHAS[:3]:
        y = math.log(1 - 2 * alpha)
        q = (1 - 2 * alpha) / (2 * (1 - alpha))
        hxx = -alpha / (4 * (1 - alpha))
        hxy = (1 - 2 * alpha) / (4 * (1 - alpha))
        det = -hxy * hxy
        assert det < 0
        for c in (1, 2):
            for label, w in (('interior', (1, 1, (1 - y) / c, 1)), ('boundary', (0, 0, -y / c, 0))):
                grad = direct(w, alpha, c)[1]
                assert max((abs(z) for z in grad)) <= 2e-12
                print('SADDLE', alpha, c, label, 'w', w, 'q', format(q, '.17g'), 'g_inf', max((abs(z) for z in grad)), 'Hxx', hxx, 'Hxy', hxy, 'det', det)
    for c in (2, 1):
        result = direct((1, 1, 3, 1), 0.45, c)
        with localcontext() as context:
            context.prec = 60
            alpha = Decimal(9) / 20
            q = 1 / (1 + Decimal(3 * c - 1).exp())
            gx = alpha - Decimal('0.5') + (1 - alpha) * q
            expected = (-gx, gx, Decimal(0), Decimal(0))
            assert max((abs(Decimal.from_float(u) - v) for u, v in zip(result[1], expected))) <= Decimal('1e-14')
            assert (gx < 0) == (c == 2)
            print('INITIAL_TABLE', 10 if c == 2 else 11, 'c', c, 'q', str(q), 'gx', str(gx))
        print('INITIAL_PROBS', result[2], 'EVENTS', result[3], 'POSTERIOR', result[4], 'L', result[0], 'GRAD', result[1])
    print('PASS initializations Decimal60 signs and all six probabilities')
    print('PASS no trajectories, no external code, no statistical tests')
if __name__ == '__main__':
    main()
