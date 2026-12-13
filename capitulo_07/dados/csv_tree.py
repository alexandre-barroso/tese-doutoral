import csv
from pathlib import Path

def load(path):
    path = Path(path).with_suffix('.csv')
    with path.open(encoding='utf-8', newline='') as stream:
        rows = list(csv.DictReader(stream))
    nodes = {r['id']: r for r in rows}
    if len(nodes) != len(rows) or '0' not in nodes:
        raise ValueError('arvore CSV invalida')
    children = {}
    for row in rows[1:]:
        if row['parent'] not in nodes:
            raise ValueError('pai ausente')
        children.setdefault(row['parent'], []).append(row)
    visited = set()

    def walk(node):
        if node in visited:
            raise ValueError('ciclo CSV')
        visited.add(node)
        row = nodes[node]
        kind, value = (row['kind'], row['value'][2:])
        parts = children.get(node, [])
        if kind == 'dict':
            result = {}
            for item in parts:
                key = item['edge'][2:]
                if key in result:
                    raise ValueError('chave repetida')
                result[key] = walk(item['id'])
            return result
        if kind == 'list':
            if [int(x['edge'][2:]) for x in parts] != list(range(len(parts))):
                raise ValueError('indices CSV invalidos')
            return [walk(x['id']) for x in parts]
        if parts:
            raise ValueError('folha com filhos')
        if kind == 'str':
            return value
        if kind == 'int':
            return int(value)
        if kind == 'float':
            return float(value)
        if kind == 'bool':
            return value == '1'
        if kind == 'null':
            return None
        raise ValueError('tipo CSV invalido')
    result = walk('0')
    if len(visited) != len(nodes):
        raise ValueError('nos CSV sem acesso')
    return result
