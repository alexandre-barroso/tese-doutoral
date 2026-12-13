import csv
from fractions import Fraction as F
from math import lcm
from pathlib import Path

def read_input(path):
    with Path(path).open(newline='') as stream:
        reader = csv.DictReader(stream, delimiter=',')
        fields = reader.fieldnames or []
        if len(fields) != len(set(fields)) or fields[:4] != ['input', 'candidate', 'event', 'base'] or len(fields) < 5:
            raise ValueError('Invalid input schema')
        names = fields[4:]
        rows, groups, identifiers = ([], [], set())
        for row in reader:
            if None in row or any((value is None for value in row.values())):
                raise ValueError('Invalid field count')
            key = (row['input'], row['candidate'])
            if not all(key) or key in identifiers or row['event'] not in ('0', '1'):
                raise ValueError('Invalid identifier or event')
            identifiers.add(key)
            base = F(row['base'])
            costs = tuple((F(row[name]) for name in names))
            if base <= 0 or any((cost < 0 for cost in costs)):
                raise ValueError('Invalid base mass or cost')
            if row['input'] not in groups:
                groups.append(row['input'])
            rows.append((row['input'], row['candidate'], int(row['event']), base, costs))
    if len(groups) != 2 or any(({row[2] for row in rows if row[0] == group} != {0, 1} for group in groups)):
        raise ValueError('Two inputs and nonempty event complements are required')
    scales = tuple((lcm(*(row[4][j].denominator for row in rows)) for j in range(len(names))))
    return (names, groups, rows, scales)

def read_certificate(path):
    result = {}
    with Path(path).open(newline='') as stream:
        reader = csv.DictReader(stream, delimiter=',')
        if reader.fieldnames != ['section', 'index', 'value']:
            raise ValueError('Invalid certificate schema')
        for row in reader:
            key = (row['section'], row['index'])
            if key in result or None in row or any((v is None for v in row.values())):
                raise ValueError('Invalid certificate record')
            result[key] = row['value']
    return result

def write_table(path, fields, rows):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('w', newline='') as stream:
        writer = csv.writer(stream, delimiter=',', lineterminator='\n')
        writer.writerow(fields)
        writer.writerows(rows)
