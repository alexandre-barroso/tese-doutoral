import argparse
import csv
from fractions import Fraction as F
from pathlib import Path
NEIGHBORS = ((1, 2), (0, 3), (0, 3), (1, 2))
COMPONENTS = ((F(1), F(2), F(1, 100)), (F(4), F(5), F(1, 100)))
CONFIGURATIONS = {'A': (F(1, 100), F(4)), 'B': (F(1), F(1, 100))}

def serial(masses):
    matrix = [[sum((masses[j] for j in (i,) + NEIGHBORS[i])) if i == column else -masses[column] if column in NEIGHBORS[i] else F(0) for column in range(4)] for i in range(4)]
    augmented = [row[:] + [masses[i] if i == j else F(0) for j in range(4)] for i, row in enumerate(matrix)]
    for column in range(4):
        pivot = next((i for i in range(column, 4) if augmented[i][column]))
        augmented[column], augmented[pivot] = (augmented[pivot], augmented[column])
        divisor = augmented[column][column]
        augmented[column] = [value / divisor for value in augmented[column]]
        for row in range(4):
            if row != column:
                factor = augmented[row][column]
                augmented[row] = [a - factor * b for a, b in zip(augmented[row], augmented[column])]
    solution = [row[4:] for row in augmented]
    for i in range(4):
        assert sum(solution[i]) == 1 and min(solution[i]) > 0
        for j in range(4):
            assert sum((matrix[i][k] * solution[k][j] for k in range(4))) == (masses[i] if i == j else 0)
    return solution[0]

def parallel(masses):
    return [mass / sum(masses) for mass in masses]

def conditional(probabilities):
    return probabilities[1] / (probabilities[0] + probabilities[1])

def serial_ratio(x, y, k):
    d = k * x * y
    denominator = (x + y + d) * (1 + x + d) * (1 + y + d) - d * x * (1 + y + d) - d * y * (1 + x + d)
    return x * x * (x + y + d) * (1 + y + d) / denominator

def main():
    parser = argparse.ArgumentParser(description='Verify exact conditional contrasts under shared mixtures.')
    parser.add_argument('--output', type=Path, required=True)
    destination = parser.parse_args().output
    destination.mkdir(parents=True, exist_ok=False)
    rows = []
    contrasts = []
    for name, values in CONFIGURATIONS.items():
        for architecture, evaluator in (('serial', serial), ('parallel', parallel)):
            probabilities = {}
            for context in ('me', 'te'):
                for index, (x, u, k) in enumerate(COMPONENTS):
                    v = values[index]
                    assert u > max(F(1), x) and 0 < v < u and (0 < k < 1)
                    y = u if context == 'me' else v
                    masses = (F(1), x, y, k * x * y)
                    p = evaluator(masses)
                    assert sum(p) == 1 and min(p) > 0
                    expected = serial_ratio(x, y, k) if architecture == 'serial' else x
                    assert p[1] / p[0] == expected
                    probabilities[context, index] = p
                    rows.append([name, architecture, context, str(index + 1)] + p + [p[0] + p[1], conditional(p)])
                pooled = [(probabilities[context, 0][j] + probabilities[context, 1][j]) / 2 for j in range(4)]
                probabilities[context, 'pooled'] = pooled
                rows.append([name, architecture, context, 'pooled'] + pooled + [pooled[0] + pooled[1], conditional(pooled)])
            component_gaps = [conditional(probabilities['te', i]) - conditional(probabilities['me', i]) for i in range(2)]
            assert all((gap > 0 for gap in component_gaps)) if architecture == 'serial' else all((gap == 0 for gap in component_gaps))
            gap = conditional(probabilities['te', 'pooled']) - conditional(probabilities['me', 'pooled'])
            standard_gap = sum(component_gaps) / 2
            selected = {}
            for context in ('me', 'te'):
                masses = [sum(probabilities[context, i][:2]) for i in range(2)]
                selected[context] = [mass / sum(masses) for mass in masses]
                assert sum((selected[context][i] * conditional(probabilities[context, i]) for i in range(2))) == conditional(probabilities[context, 'pooled'])
            within = sum((selected['te'][i] * component_gaps[i] for i in range(2)))
            composition = sum(((selected['te'][i] - selected['me'][i]) * conditional(probabilities['me', i]) for i in range(2)))
            assert gap == within + composition
            contrasts.append([name, architecture] + component_gaps + [gap, standard_gap, within, composition] + selected['me'] + selected['te'])
            print(f'{name},{architecture}\tpooled_gap={gap}\tdecimal={float(gap):.12f}\tstandardized_gap={standard_gap}\tdecimal={float(standard_gap):.12f}')
    with (destination / 'distribuicoes.csv').open('x', newline='', encoding='utf-8') as stream:
        writer = csv.writer(stream, delimiter=',', lineterminator='\n')
        writer.writerow(['configuration', 'architecture', 'context', 'component', 'p00', 'p10', 'p01', 'p11', 'retained_mass', 'conditional_p10'])
        writer.writerows(rows)
    with (destination / 'contrastes.csv').open('x', newline='', encoding='utf-8') as stream:
        writer = csv.writer(stream, delimiter=',', lineterminator='\n')
        writer.writerow(['configuration', 'architecture', 'component_1_gap', 'component_2_gap', 'pooled_gap', 'standardized_gap', 'within_term', 'composition_term', 'me_component_1', 'me_component_2', 'te_component_1', 'te_component_2'])
        writer.writerows(contrasts)
    print(f'PASS\t{len(rows)}_distributions\t{len(contrasts)}_contrast_decompositions\texact_arithmetic')
if __name__ == '__main__':
    main()
