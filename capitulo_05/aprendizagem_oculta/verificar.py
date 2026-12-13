import csv
import argparse
import math
import platform
from decimal import Decimal, localcontext
from pathlib import Path
TABLES = ((((0, -1, -1, 0), (-1, -1, 0, 0)), (0,)), (((0, 0, -1, -1), (-1, -1, 0, 0), (-1, 0, 0, -1), (0, -1, -1, 0)), (0, 1)))
POINTS = ((1, 1, 1, 10), (1, 1, 1, 3), (0, 0, 0, 0), (2, 0, 0, 3), (0, 2, 3, 0), (4, 5, 2, 1))

def lse(values):
    top = max(values)
    return top + math.log(math.fsum((math.exp(x - top) for x in values)))

def direct(w):
    parts = []
    for rows, target in TABLES:
        harmonies = [math.fsum((a * b for a, b in zip(row, w))) for row in rows]
        logz = lse(harmonies)
        logevent = lse([harmonies[i] for i in target])
        p = [math.exp(h - logz) for h in harmonies]
        post = [math.exp(h - logevent) if i in target else 0.0 for i, h in enumerate(harmonies)]
        expected = [math.fsum((p[i] * row[j] for i, row in enumerate(rows))) for j in range(4)]
        observed = [math.fsum((post[i] * row[j] for i, row in enumerate(rows))) for j in range(4)]
        parts.append(dict(h=harmonies, p=p, post=post, expected=expected, observed=observed, lp=logevent - logz))
    gradient = [math.fsum((z['observed'][j] - z['expected'][j] for z in parts)) / 2 for j in range(4)]
    return (math.fsum((z['lp'] for z in parts)) / 2, gradient, parts)

def logistic_pair(x):
    if x >= 0:
        e = math.exp(-x)
        return (1 / (1 + e), e / (1 + e))
    e = math.exp(x)
    return (e / (1 + e), 1 / (1 + e))

def factored(w):
    p, pb = logistic_pair(w[0] - w[2])
    q, qb = logistic_pair(w[1] - w[3])
    s = p * q + pb * qb
    gx = (pb + p * pb * (q - qb) / s) / 2
    gy = (p - pb) * q * qb / (2 * s)
    return ((math.log(p) + math.log(s)) / 2, [gx, gy, -gx, -gy], [[p, pb], [p * q, pb * qb, pb * q, p * qb]])

def check():
    max_fd = 0.0
    max_equivalence = 0.0
    for w in POINTS:
        value, grad, parts = direct(w)
        val2, grad2, probs2 = factored(w)
        errors = [abs(value - val2)] + [abs(a - b) for a, b in zip(grad, grad2)]
        for part, probs in zip(parts, probs2):
            assert abs(math.fsum(part['p']) - 1) <= 2e-12
            assert abs(math.fsum(part['post']) - 1) <= 2e-12
            errors.extend((abs(a - b) for a, b in zip(part['p'], probs)))
        max_equivalence = max(max_equivalence, *errors)
        assert max(errors) <= 2e-12
        for step in (0.0001, 1e-05, 1e-06):
            for j in range(4):
                plus, minus = (list(w), list(w))
                plus[j] += step
                minus[j] -= step
                fd = (direct(plus)[0] - direct(minus)[0]) / (2 * step)
                error = abs(fd - grad[j])
                max_fd = max(max_fd, error)
                assert error <= 2e-08 + 1e-06 * abs(grad[j]), (w, step, j, fd, grad[j])
        print('POINT', w, 'L', format(value, '.17g'), 'g', [format(v, '.17g') for v in grad])
    print('PASS equivalence', format(max_equivalence, '.17g'))
    print('PASS central_differences 72 comparisons max_error', format(max_fd, '.17g'))

def precise(afr):
    with localcontext() as context:
        context.prec = 60
        w = tuple((Decimal(x) for x in (1, 1, 1, afr)))
        deltas = []
        for rows, target in TABLES:
            mass = [sum((Decimal(a) * b for a, b in zip(row, w))).exp() for row in rows]
            p = [a / sum(mass) for a in mass]
            eventmass = sum((mass[i] for i in target))
            post = [a / eventmass if i in target else Decimal(0) for i, a in enumerate(mass)]
            expv = [sum((p[i] * row[j] for i, row in enumerate(rows))) for j in range(4)]
            obsv = [sum((post[i] * row[j] for i, row in enumerate(rows))) for j in range(4)]
            deltas.append([a - b for a, b in zip(obsv, expv)])
            print('DECIMAL_TABLE', afr, 'p', [str(x) for x in p], 'post', [str(x) for x in post])
            print('DECIMAL_VIOLATIONS', afr, 'obs', [str(x) for x in obsv], 'exp', [str(x) for x in expv])
        g = [(a + b) / 2 for a, b in zip(*deltas)]
        q = 1 / (1 + Decimal(afr - 1).exp())
        theoretical = [q / 2, Decimal(0), -q / 2, Decimal(0)]
        assert max((abs(a - b) for a, b in zip(g, theoretical))) < Decimal('1e-57')
        print('DECIMAL_GRADIENT', afr, [str(x) for x in g])
        print('DECIMAL_UPDATE100', afr, [str(max(Decimal(0), a + 100 * b)) for a, b in zip(w, g)])
        gnorm = max((abs(x) for x in g))
        print('INITIAL_TOLERANCE_ONLY', afr, [(v, gnorm <= Decimal(v)) for v in ('1e-4', '1e-6', '1e-8')])

def run(writer, afr, rate):
    w = [1.0, 1.0, 1.0, float(afr)]
    decreases = 0
    biggest_drop = 0.0
    lastvalue = None
    minimum_gradient = math.inf
    for epoch in range(10001):
        value, g, parts = direct(w)
        value2, g2, _ = factored(w)
        assert max(abs(value - value2), *(abs(a - b) for a, b in zip(g, g2))) <= 2e-12
        probabilities = [math.exp(part['lp']) for part in parts]
        nextw = [max(0.0, a + rate * b) for a, b in zip(w, g)]
        increment = max((abs(a - b) for a, b in zip(w, nextw)))
        norm = max((abs(a) for a in g))
        minimum_gradient = min(minimum_gradient, norm)
        assert all((math.isfinite(x) and x >= 0 for x in w))
        if lastvalue is not None and value < lastvalue - 1e-12:
            decreases += 1
            biggest_drop = max(biggest_drop, lastvalue - value)
        success = all((p > 0.9 for p in probabilities))
        writer.writerow([afr, rate, epoch, *w, *probabilities, value, *g, norm, increment, success])
        if epoch in (0, 1, 2, 10, 100, 1000, 10000) or success:
            print('TRACE', afr, rate, epoch, 'w', [format(x, '.17g') for x in w], 'p', [format(x, '.17g') for x in probabilities], 'L', format(value, '.17g'), 'g_inf', format(norm, '.17g'))
        if success or epoch == 10000:
            print('END', afr, rate, 'epoch', epoch, 'status', 'SUCCESS' if success else 'BUDGET', 'decreases', decreases, 'largest_drop', format(biggest_drop, '.17g'), 'min_g_inf', format(minimum_gradient, '.17g'))
            return (epoch, w, success)
        lastvalue = value
        w = nextw

def decimal_run(afr, rate, reference):
    with localcontext() as context:
        context.prec = 60
        w = [Decimal(x) for x in (1, 1, 1, afr)]
        for epoch in range(10001):
            p = 1 / (1 + (w[2] - w[0]).exp())
            q = 1 / (1 + (w[3] - w[1]).exp())
            s = p * q + (1 - p) * (1 - q)
            gx = (1 - p + p * (1 - p) * (2 * q - 1) / s) / 2
            gy = (2 * p - 1) * q * (1 - q) / (2 * s)
            success = p > Decimal('0.9') and s > Decimal('0.9')
            if success or epoch == 10000:
                error = max((abs(a - Decimal.from_float(b)) for a, b in zip(w, reference[1])))
                assert (epoch, success) == (reference[0], reference[2])
                assert error <= Decimal('1e-8')
                print('PASS DECIMAL_TRAJECTORY', afr, rate, epoch, 'p', str(p), str(s), 'max_weight_error', str(error))
                return
            w = [max(Decimal(0), a + rate * b) for a, b in zip(w, (gx, gy, -gx, -gy))]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    folder = args.output
    folder.mkdir(parents=True, exist_ok=False)
    print('PYTHON', platform.python_version())
    print('ORDER IAMB NONFIN FNF AFR; equal frequency 1/2; signed violations', TABLES)
    check()
    for afr in (10, 3):
        precise(afr)
    with (folder / 'trajetorias.csv').open('w', newline='') as stream:
        writer = csv.writer(stream, lineterminator='\n')
        writer.writerow(['AFR_initial', 'rate', 'epoch', 'IAMB', 'NONFIN', 'FNF', 'AFR', 'p_LL1', 'p_LL1L', 'mean_log_likelihood', 'g_IAMB', 'g_NONFIN', 'g_FNF', 'g_AFR', 'g_inf', 'next_increment_inf', 'success'])
        for afr in (10, 3):
            for rate in (100, 4):
                reference = run(writer, afr, rate)
                decimal_run(afr, rate, reference)
    print('PASS trajectory domain and full trace written')
if __name__ == '__main__':
    main()
