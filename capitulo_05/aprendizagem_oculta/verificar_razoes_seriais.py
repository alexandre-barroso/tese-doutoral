import itertools
import json
from fractions import Fraction as F

def solve(matrix, right):
    n = len(matrix)
    rows = [list(matrix[i]) + list(right[i]) for i in range(n)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]))
        rows[j], rows[pivot] = (rows[pivot], rows[j])
        value = rows[j][j]
        rows[j] = [z / value for z in rows[j]]
        for i in range(n):
            if i != j:
                value = rows[i][j]
                rows[i] = [a - value * b for a, b in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]

def absorb(x, y, k):
    masses = (F(1), x, y, k * x * y)
    neighbors = ((1, 2), (0, 3), (0, 3), (1, 2))
    matrix = [[F(i == j) for j in range(4)] for i in range(4)]
    right = [[F(0) for j in range(4)] for i in range(4)]
    for i in range(4):
        total = masses[i] + sum((masses[j] for j in neighbors[i]))
        right[i][i] = masses[i] / total
        for j in neighbors[i]:
            matrix[i][j] -= masses[j] / total
    probabilities = solve(matrix, right)[0]
    assert sum(probabilities) == 1
    return probabilities

def ratio(x, y, k):
    d = k * x * y
    denominator = (x + y + d) * (1 + x + d) * (1 + y + d) - d * x * (1 + y + d) - d * y * (1 + x + d)
    return x * x * (x + y + d) * (1 + y + d) / denominator
records = []
for x, multiplier, k, fraction in itertools.product((F(1, 4), F(1), F(4)), (1, 2), (F(1, 8), F(1, 2), F(1)), (F(1), F(1, 2), F(1, 4), F(1, 16))):
    u = multiplier * max(F(1), x)
    v = u * fraction
    ratios = []
    for y in (u, v):
        probabilities = absorb(x, y, k)
        direct = probabilities[1] / probabilities[0]
        assert direct == ratio(x, y, k)
        masses = (F(1), x, y, k * x * y)
        parallel = [mass / sum(masses) for mass in masses]
        assert parallel[1] / parallel[0] == x
        ratios.append(direct)
    difference = ratios[1] - ratios[0]
    assert difference == 0 if v == u else difference > 0
    records.append({key: str(value) for key, value in dict(x=x, u=u, v=v, k=k, difference=difference).items()})
limit_checks = []
for x, y in itertools.product((F(1, 4), F(1), F(4)), (F(1, 16), F(1), F(8))):
    probabilities = absorb(x, y, F(0))
    direct = probabilities[1] / probabilities[0]
    assert direct == ratio(x, y, F(0)) == x * x / (1 + x)
    assert probabilities[3] == 0
    limit_checks.append(str(direct))
negative_difference = ratio(F(1), F(1, 32), F(1, 2)) - ratio(F(1), F(1, 64), F(1, 2))
assert negative_difference > 0
output = json.dumps({'comparisons': len(records), 'strict_comparisons': sum((row['difference'] != '0' for row in records)), 'limit_checks': len(limit_checks), 'false_global_monotonicity_counterexample': str(negative_difference), 'records': records}, indent=2)
print(output)
