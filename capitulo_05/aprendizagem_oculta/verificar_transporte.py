import json
import math
COSTS = (((0, 1, 0, 0), (1, 0, 0, 0)), ((0, 1, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 0, 0, 1)))
TARGETS = ((1,), (1, 2))
INITIALS = ((1, 1, 3, 1), (0, 2, 4, 0), (2, 0, 0, 3), (0, 0, 0, 0), (3, 2, 1, 4))
FREQUENCIES = (0.3, 0.45, 0.5, 0.7)
SCALES = (0.5, 1, 2, 3)
RATES = (0.25, 1)
TOLERANCE = 1e-10

def evaluate(weights, scale, frequency):
    diagonal = (1, 1, scale, 1)
    gradient = [0.0] * 4
    objective = 0.0
    probabilities = []
    events = []
    for costs, targets, fraction in zip(COSTS, TARGETS, (frequency, 1 - frequency)):
        transformed = [tuple((x * d for x, d in zip(row, diagonal))) for row in costs]
        scores = [-sum((x * w for x, w in zip(row, weights))) for row in transformed]
        offset = max(scores)
        masses = [math.exp(x - offset) for x in scores]
        normalizer = sum(masses)
        values = [x / normalizer for x in masses]
        event = sum((values[i] for i in targets))
        objective += fraction * math.log(event)
        for j in range(4):
            expected = sum((v * row[j] for v, row in zip(values, transformed)))
            conditional = sum((values[i] * transformed[i][j] for i in targets)) / event
            gradient[j] += fraction * (expected - conditional)
        probabilities.extend(values)
        events.append(event)
    return (probabilities, events, objective, gradient)

def update(weights, gradient, rate, diagonal):
    return [max(0.0, w + rate * g / (d * d)) for w, g, d in zip(weights, gradient, diagonal)]

def difference(left, right):
    return max((abs(x - y) for x, y in zip(left, right)))

def main():
    errors = dict(weights=0.0, probabilities=0.0, gradient=0.0, objective=0.0)
    comparisons = 0
    boundary_states = 0
    for scale in SCALES:
        diagonal = (1, 1, scale, 1)
        for frequency in FREQUENCIES:
            for initial in INITIALS:
                for rate in RATES:
                    base = list(initial)
                    changed = [w / d for w, d in zip(initial, diagonal)]
                    for epoch in range(201):
                        b = evaluate(base, 1, frequency)
                        c = evaluate(changed, scale, frequency)
                        errors['weights'] = max(errors['weights'], difference(base, [w * d for w, d in zip(changed, diagonal)]))
                        errors['probabilities'] = max(errors['probabilities'], difference(b[0], c[0]))
                        errors['gradient'] = max(errors['gradient'], difference(b[3], [g / d for g, d in zip(c[3], diagonal)]))
                        errors['objective'] = max(errors['objective'], abs(b[2] - c[2]))
                        comparisons += 1
                        boundary_states += any((w == 0 for w in base))
                        if epoch < 200:
                            base = update(base, b[3], rate, (1, 1, 1, 1))
                            changed = update(changed, c[3], rate, diagonal)
    assert max(errors.values()) < TOLERANCE, errors
    initial = (1, 1, 3, 1)
    numerical = {}
    for scale in (1, 2):
        values, events, objective, gradient = evaluate(initial, scale, 0.45)
        numerical[str(scale)] = dict(probabilities=values, events=events, objective=objective, gradient=gradient)
    assert numerical['1']['gradient'][1] > 0 > numerical['2']['gradient'][1]
    assert difference(numerical['1']['events'], numerical['2']['events']) < TOLERANCE
    base = list(initial)
    changed = [1, 1, 1.5, 1]
    uncontrolled = []
    for epoch in range(201):
        b = evaluate(base, 1, 0.45)
        c = evaluate(changed, 2, 0.45)
        uncontrolled.append(difference(b[0], c[0]))
        if epoch < 200:
            base = update(base, b[3], 1, (1, 1, 1, 1))
            changed = update(changed, c[3], 1, (1, 1, 1, 1))
    assert uncontrolled[0] < TOLERANCE
    assert max(uncontrolled) > TOLERANCE
    print(json.dumps(dict(status='PASS', comparisons=comparisons, boundary_states=boundary_states, tolerance=TOLERANCE, max_errors=errors, same_numeric_initialization=numerical, matched_initialization_uncompensated_max_probability_difference=max(uncontrolled)), indent=2))
if __name__ == '__main__':
    main()
