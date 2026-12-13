import itertools
import json
import math

def solve(matrix, right):
    size = len(matrix)
    width = len(right[0])
    rows = [list(matrix[i]) + list(right[i]) for i in range(size)]
    for column in range(size):
        pivot = max(range(column, size), key=lambda i: abs(rows[i][column]))
        rows[column], rows[pivot] = (rows[pivot], rows[column])
        scale = rows[column][column]
        assert abs(scale) > 1e-14
        rows[column] = [value / scale for value in rows[column]]
        for i in range(size):
            if i != column:
                factor = rows[i][column]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[column])]
    return [row[size:size + width] for row in rows]

def build_graph(kind, varied_base=False):
    size = 4
    if kind == 'voicing':
        targets = ((0, 1, 2), (1, 0, 3), (2, 3), (3, 2))
        voiced = (2, 1, 1, 0)
        medial_voiceless = (0, 1, 0, 1)
        costs = lambda source, target: (int(source != target), voiced[target], medial_voiceless[target])
    else:
        targets = ((0, 1, 2), (1, 0, 3), (2, 0, 3), (3, 1, 2))
        present = ((1, 1), (0, 1), (1, 0), (0, 0))
        costs = lambda source, target: (int(target == 3), int(kind == 'schwa_te' and present[target][1] == 0), sum(present[target]), 1 - present[target][0])
    graph = []
    edge_index = 0
    for source, row_targets in enumerate(targets):
        row = []
        for target in row_targets:
            destination = size + target if source == target else target
            base = 1 + edge_index % 3 if varied_base else 1
            row.append((destination, costs(source, target), base))
            edge_index += 1
        graph.append(row)
    return graph

def absorb(graph, weights):
    size = len(graph)
    dimension = len(weights)
    transient = [[0.0] * size for _ in range(size)]
    terminal = [[0.0] * size for _ in range(size)]
    dt = [[[0.0] * size for _ in range(size)] for _ in weights]
    da = [[[0.0] * size for _ in range(size)] for _ in weights]
    for source, edges in enumerate(graph):
        logits = [math.log(base) - sum((w * v for w, v in zip(weights, cost))) for _, cost, base in edges]
        shift = max(logits)
        masses = [math.exp(value - shift) for value in logits]
        total = sum(masses)
        probabilities = [mass / total for mass in masses]
        mean = [sum((p * edge[1][k] for p, edge in zip(probabilities, edges))) for k in range(dimension)]
        for probability, (destination, cost, _) in zip(probabilities, edges):
            target = destination % size
            (transient if destination < size else terminal)[source][target] += probability
            for k in range(dimension):
                derivative = probability * (mean[k] - cost[k])
                (dt if destination < size else da)[k][source][target] += derivative
    matrix = [[float(i == j) - transient[i][j] for j in range(size)] for i in range(size)]
    values = solve(matrix, terminal)
    gradients = []
    for k in range(dimension):
        right = [[da[k][i][j] + sum((dt[k][i][s] * values[s][j] for s in range(size))) for j in range(size)] for i in range(size)]
        gradients.append(solve(matrix, right))
    return (values, gradients)

def compile_forests(graph):
    size = len(graph)
    dimension = len(graph[0][0][1])
    forests = []
    all_choices = []
    for choices in itertools.product(*graph):
        cost = tuple((sum((edge[1][k] for edge in choices)) for k in range(dimension)))
        log_base = sum((math.log(edge[2]) for edge in choices))
        all_choices.append((cost, log_base))
        roots = []
        for start in range(size):
            state = start
            seen = set()
            while state < size and state not in seen:
                seen.add(state)
                state = choices[state][0]
            if state < size:
                break
            roots.append(state - size)
        if len(roots) == size:
            forests.append((cost, log_base, tuple(roots)))
    assert forests
    return (forests, all_choices)

def finite_model(forests, weights, size=4):
    logits = [base - sum((w * v for w, v in zip(weights, cost))) for cost, base, _ in forests]
    shift = max(logits)
    masses = [math.exp(value - shift) for value in logits]
    total = sum(masses)
    probabilities = [mass / total for mass in masses]
    mean = [sum((p * forest[0][k] for p, forest in zip(probabilities, forests))) for k in range(len(weights))]
    values = [[0.0] * size for _ in range(size)]
    gradients = [[[0.0] * size for _ in range(size)] for _ in weights]
    for probability, (cost, _, roots) in zip(probabilities, forests):
        for start, root in enumerate(roots):
            values[start][root] += probability
            for k in range(len(weights)):
                gradients[k][start][root] += probability * (mean[k] - cost[k])
    return (values, gradients)

def objective(values, gradients, weights):
    size = len(values)
    penalty = sum((w * w for w in weights)) / 200000
    loss = -sum((math.log(values[i][i]) for i in range(size))) / size + penalty
    gradient = [-sum((gradients[k][i][i] / values[i][i] for i in range(size))) / size + weights[k] / 100000 for k in range(len(weights))]
    return (loss, gradient)

def maximum_error(left, right):
    if isinstance(left, (int, float)):
        return abs(left - right)
    return max((maximum_error(a, b) for a, b in zip(left, right)))

def run():
    tolerance = 2e-11
    source_weights = {'voicing': (1.5, 3.0, 2.0), 'schwa_me': (4.7, 3.6, 1.98, 1.84), 'schwa_te': (4.7, 3.6, 1.98, 1.84)}
    report = {'tolerance': tolerance, 'cases': [], 'source_values': {}, 'maximum_errors': {key: 0.0 for key in ('probability', 'derivative', 'loss', 'loss_derivative', 'normalization')}}
    for kind, printed_weights in source_weights.items():
        for varied_base in (False, True):
            graph = build_graph(kind, varied_base)
            forests, all_choices = compile_forests(graph)
            grid = list(itertools.product((0.0, 0.5, 2.0), repeat=len(printed_weights)))
            grid.append(printed_weights)
            for weights in grid:
                values, derivatives = absorb(graph, weights)
                compiled, compiled_derivatives = finite_model(forests, weights)
                loss, loss_gradient = objective(values, derivatives, weights)
                other_loss, other_gradient = objective(compiled, compiled_derivatives, weights)
                errors = {'probability': maximum_error(values, compiled), 'derivative': maximum_error(derivatives, compiled_derivatives), 'loss': abs(loss - other_loss), 'loss_derivative': maximum_error(loss_gradient, other_gradient), 'normalization': max((abs(sum(row) - 1.0) for row in values + compiled))}
                for name, error in errors.items():
                    assert error <= tolerance, (kind, varied_base, weights, name, error)
                    report['maximum_errors'][name] = max(report['maximum_errors'][name], error)
            zero_valid_mass = sum((math.exp(base) for _, base, _ in forests))
            zero_total_mass = sum((math.exp(base) for _, base in all_choices))
            missing_mass = 1.0 - zero_valid_mass / zero_total_mass
            assert missing_mass > tolerance
            report['cases'].append({'graph': kind, 'varied_base': varied_base, 'weight_vectors': len(grid), 'forests': len(forests), 'all_edge_selections': len(all_choices), 'negative_control_missing_mass': missing_mass})
            if not varied_base:
                values, _ = absorb(graph, printed_weights)
                report['source_values'][kind] = {'weights_as_printed': printed_weights, 'absorption': values}
    report['weight_vectors_checked'] = sum((item['weight_vectors'] for item in report['cases']))
    report['kernel_entries_checked'] = 16 * report['weight_vectors_checked']
    report['source_values']['voicing']['published_figure_6'] = [[0.16, 0.02, 0.48, 0.34], [0.0, 0.18, 0.05, 0.77], [0.0, 0.0, 0.64, 0.36], [0.0, 0.0, 0.05, 0.95]]
    report['source_values']['voicing']['rounded_to_2_matches'] = [[round(p, 2) for p in row] for row in report['source_values']['voicing']['absorption']] == report['source_values']['voicing']['published_figure_6']
    report['source_values']['schwa_me']['published_table_13_first_input'] = [0.125, 0.075, 0.8, 0.0]
    report['source_values']['schwa_te']['published_table_13_first_input'] = [0.605, 0.374, 0.02, 0.0]
    report['status'] = 'all_registered_identity_checks_passed'
    print(json.dumps(report, indent=2, sort_keys=True))
if __name__ == '__main__':
    run()
