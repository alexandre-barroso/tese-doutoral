from pathlib import Path
import json
import math
import runpy
PREVIOUS = Path(__file__).resolve().with_name('verificar_transporte.py')
evaluate = runpy.run_path(str(PREVIOUS))['evaluate']
FREQUENCIES = (0.1, 0.3, 0.45, 0.49)
SCALES = (0.5, 1, 2, 3)
RATES = (0.25, 1, 2)
HORIZONS = (1000, 10000, 50000)
TOLERANCE = 1e-10

def logistic(x):
    if x >= 0:
        return 1 / (1 + math.exp(-x))
    e = math.exp(x)
    return e / (1 + e)

def state(weights, scale, alpha):
    t, i, r, l = weights
    x, y = (i - t, l - scale * r)
    p, q, posterior = (logistic(x), logistic(y), logistic(x + y))
    gx = alpha + (1 - alpha) * posterior - p
    gy = (1 - alpha) * (posterior - q)
    return (x, y, p, q, gx, gy)

def advance(weights, scale, rate, gx, gy):
    gradient = (-gx, gx, -scale * gy, gy)
    return [max(0, w + rate * g) for w, g in zip(weights, gradient)]

def main():
    errors = dict(gradient=0.0, events=0.0)
    counts = dict(states=0, direct=0, saddle=0, projected=0)
    limits = []
    for alpha in FREQUENCIES:
        boundary = math.log1p(-2 * alpha)
        for scale in SCALES:
            for rate in RATES:
                for side in (-1, 0, 1):
                    initial_y = boundary + side
                    weights = [1, 1, max(0, -initial_y) / scale, max(0, initial_y)]
                    horizon = 50000 if side == -1 else 2000 if side == 1 else 0
                    samples = []
                    last_y = initial_y
                    first_zero = 0 if weights[3] == 0 else None
                    for epoch in range(horizon + 1):
                        x, y, p, q, gx, gy = state(weights, scale, alpha)
                        counts['states'] += 1
                        counts['projected'] += any((w == 0 for w in weights))
                        if epoch <= 1 or epoch % 1000 == 0:
                            _, events, _, gradient = evaluate(weights, scale, alpha)
                            errors['gradient'] = max(errors['gradient'], *(abs(a - b) for a, b in zip(gradient, (-gx, gx, -scale * gy, gy))))
                            errors['events'] = max(errors['events'], abs(events[0] - p), abs(events[1] - (p * q + (1 - p) * (1 - q))))
                            counts['direct'] += 1
                        if side == -1:
                            assert alpha - TOLERANCE <= p <= 0.5 + TOLERANCE
                            assert y <= last_y + TOLERANCE
                            assert y <= initial_y + TOLERANCE
                            if epoch in HORIZONS:
                                samples.append(dict(epoch=epoch, p=p, q=q, normalized_rate=epoch * q * rate * scale * scale * (1 - 2 * alpha)))
                        elif side == 1:
                            assert p >= 0.5 - TOLERANCE
                            assert y >= last_y - TOLERANCE
                            assert y >= initial_y - TOLERANCE
                        else:
                            assert abs(gx) < TOLERANCE and abs(gy) < TOLERANCE
                            counts['saddle'] += 1
                        if weights[3] == 0 and first_zero is None:
                            first_zero = epoch
                        last_y = y
                        if epoch < horizon:
                            new_weights = advance(weights, scale, rate, gx, gy)
                            nx, ny, *_ = state(new_weights, scale, alpha)
                            dx, dy = (nx - x, ny - y)
                            xbounds = sorted((rate * gx, 2 * rate * gx))
                            ybounds = sorted((rate * min(1, scale * scale) * gy, rate * (1 + scale * scale) * gy))
                            assert xbounds[0] - TOLERANCE <= dx <= xbounds[1] + TOLERANCE
                            assert ybounds[0] - TOLERANCE <= dy <= ybounds[1] + TOLERANCE
                            weights = new_weights
                    if side == -1:
                        limits.append(dict(alpha=alpha, scale=scale, rate=rate, first_L_zero=first_zero, samples=samples))
    assert max(errors.values()) < TOLERANCE, errors
    published = []
    printed = {1: {0: (1, 1, 3, 1, 0.5, 0.5), 1: (0.98, 1.02, 3, 1, 0.51, 0.49), 20: (0.92, 1.08, 2.88, 1.12, 0.54, 0.47), 60: (0, 3.01, 0.59, 3.41, 0.95, 0.9)}, 2: {0: (1, 1, 3, 1, 0.5, 0.5), 1: (1.05, 0.95, 3, 1, 0.48, 0.52), 2: (1.07, 0.93, 3, 1, 0.47, 0.53), 50000: (1.1, 0.9, 5.05, 0, 0.45, 0.55)}}
    discrepancies = []
    for scale in (1, 2):
        weights = [1, 1, 3, 1]
        horizon = max(printed[scale])
        for epoch in range(horizon + 1):
            _, events, objective, gradient = evaluate(weights, scale, 0.45)
            if epoch in printed[scale]:
                actual = weights + events
                expected = printed[scale][epoch]
                difference = max((abs(a - b) for a, b in zip(actual, expected)))
                record = dict(scale=scale, epoch=epoch, weights=weights, events=events, nll=-objective, max_printed_difference=difference)
                published.append(record)
                if difference > 0.005 + TOLERANCE:
                    discrepancies.append(record)
            if epoch < horizon:
                weights = [max(0, w + g) for w, g in zip(weights, gradient)]
    assert not discrepancies, discrepancies
    print(json.dumps(dict(status='PASS', counts=counts, errors=errors, tolerance=TOLERANCE, rates=limits, published=published, printed_discrepancies=discrepancies), indent=2))
if __name__ == '__main__':
    main()
