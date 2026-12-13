import csv
from fractions import Fraction
from itertools import product
from pathlib import Path
import re

def integer(value):
    if not re.fullmatch('0|[1-9][0-9]*', value):
        raise ValueError('Expected a nonnegative integer: ' + value)
    return int(value)

def rational(value):
    if not re.fullmatch('-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?', value):
        raise ValueError('Expected an exact rational: ' + value)
    return Fraction(value)

def tone(value):
    if not re.fullmatch('[1234]{3}', value):
        raise ValueError('Expected a three-tone string: ' + value)
    return value

def text(value):
    if not value or value.strip() != value:
        raise ValueError('Expected a nonempty label')
    return value

def rows(path, schema):
    with Path(path).open(newline='', encoding='utf-8') as stream:
        reader = csv.DictReader(stream, delimiter=',')
        if reader.fieldnames != list(schema):
            raise ValueError('Unexpected columns: ' + str(path))
        result = []
        for row in reader:
            if None in row or any((value is None for value in row.values())):
                raise ValueError('Malformed row: ' + str(path))
            result.append({key: convert(row[key]) for key, convert in schema.items()})
        return result

def unique(mapping, key, value):
    if key in mapping:
        raise ValueError('Duplicate key: ' + str(key))
    mapping[key] = value

def load(directory):
    directory = Path(directory)
    columns = ['g', 'c', 'r', 'f', 'w33', 'lambda_w33', 'w11', 'lambda_w11', 'w44', 'lambda_w44', 'd', 'lambda_d']
    numeric = {key: integer for key in columns}
    case_schema = {'input': tone, 'variant': text}
    cases = {}
    for row in rows(directory / 'alvos.csv', case_schema | numeric):
        unique(cases, (row['input'], row['variant']), {'input': row['input'], 'variant': row['variant'], 'target': [row[key] for key in columns], 'minimal_competitors': [], 'vectors': {}, 'dominance_witnesses': {}})
    for row in rows(directory / 'vetores.csv', case_schema | {'candidate': tone} | numeric):
        case = cases[row['input'], row['variant']]
        unique(case['vectors'], row['candidate'], [row[key] for key in columns])
    groups = {}
    for row in rows(directory / 'concorrentes.csv', case_schema | {'group': integer, 'candidate': tone} | numeric):
        key = (row['input'], row['variant'])
        if key not in cases:
            raise ValueError('Unknown case')
        group_key = (*key, row['group'])
        vector = [row[key] for key in columns]
        if group_key not in groups:
            groups[group_key] = {'candidates': [], 'vector': vector}
        group = groups[group_key]
        if group['vector'] != vector or row['candidate'] in group['candidates']:
            raise ValueError('Inconsistent competitor group')
        group['candidates'].append(row['candidate'])
    expected = {''.join(value) for value in product('1234', repeat=3)}
    for row in rows(directory / 'dominancia.csv', case_schema | {'candidate': tone, 'witness': tone}):
        case = cases[row['input'], row['variant']]
        unique(case['dominance_witnesses'], row['candidate'], row['witness'])
    for key, case in cases.items():
        assert set(case['vectors']) == expected
        assert set(case['dominance_witnesses']) == expected - {'223'}
        assert all((value in expected for value in case['dominance_witnesses'].values()))
        indices = sorted((index for u, v, index in groups if (u, v) == key))
        assert indices == list(range(len(indices)))
        case['minimal_competitors'] = [groups[*key, index] for index in indices]
        for group in case['minimal_competitors']:
            assert all((case['vectors'][candidate] == group['vector'] for candidate in group['candidates']))
    counts = {}
    for row in rows(directory / 'contagens.csv', {'quantity': text, 'value': integer}):
        unique(counts, row['quantity'], row['value'])
    assert set(counts) == {'checked_vectors', 'checked_competitors'}
    assert counts['checked_vectors'] == sum((len(case['vectors']) for case in cases.values()))
    assert counts['checked_competitors'] == sum((len(case['vectors']) - 1 for case in cases.values()))
    data = {'columns': columns, 'cases': list(cases.values()), **counts}
    weight_columns = ['g', 'c', 'r', 'f', 'w', 'd', 'w11', 'w44']
    weights = {}
    for row in rows(directory / 'pesos.csv', {'component': integer} | {key: integer for key in weight_columns} | {'mixture_weight': rational}):
        unique(weights, row['component'], ([row[key] for key in weight_columns], row['mixture_weight']))
    assert set(weights) == {0, 1}
    assert all((value[1] > 0 for value in weights.values()))
    assert sum((value[1] for value in weights.values())) == 1
    witness = {'weights_columns': weight_columns, 'weights_in_log2_units': [weights[i][0] for i in range(2)], 'mixture_weights': [weights[i][1] for i in range(2)]}
    scalars = {}
    for row in rows(directory / 'escalares.csv', {'quantity': text, 'value': rational}):
        unique(scalars, row['quantity'], row['value'])
    assert set(scalars) == {'lambda', 'determinant', 'conditional_gap'}
    witness.update(scalars)
    components = [{}, {}]
    names = ['Z', 'A', 'B', 'E', 'p']
    for row in rows(directory / 'componentes.csv', {'component': integer, 'input': tone} | {key: rational for key in names}):
        assert row['component'] in (0, 1)
        unique(components[row['component']], row['input'], {key: row[key] for key in names} | {'cost_exponents': {}})
    assert all((set(component) == {'333', '323'} for component in components))
    for row in rows(directory / 'expoentes.csv', {'component': integer, 'input': tone, 'candidate': tone, 'exponent': integer}):
        assert row['component'] in (0, 1)
        unique(components[row['component']][row['input']]['cost_exponents'], row['candidate'], row['exponent'])
    assert all((set(value['cost_exponents']) == expected for component in components for value in component.values()))
    witness['components'] = components
    mixed = {}
    names = ['A', 'B', 'E', 'p', 'odds']
    for row in rows(directory / 'mistura.csv', {'input': tone} | {key: rational for key in names}):
        unique(mixed, row['input'], {key: row[key] for key in names})
    assert set(mixed) == {'333', '323'}
    witness['mixed'] = mixed
    return (data, witness)
