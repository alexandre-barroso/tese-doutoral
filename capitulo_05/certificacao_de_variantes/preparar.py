import argparse
import csv
import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from entrada import read_input, write_table

def prepare(source, destination):
    columns = ['WSP/VV', 'WSP', 'PP', '*X.H', '*REV', '*FLAT', 'ALIGN-L', 'FTBIN']
    with source.open(encoding='utf-8', newline='') as stream:
        reader = csv.DictReader(stream, delimiter=',')
        required = ['type', 'source_row', 'candidate', 'event', 'selected', 'blank_cells'] + columns
        if reader.fieldnames != required:
            raise ValueError('Unexpected Finnish extraction schema')
        original = list(reader)
    expected = [('LIII', range(57, 63)), ('LAII', range(21, 27)), ('HHII', range(171, 177)), ('LHII', range(75, 81))]
    identifiers = [(label, str(index)) for label, indices in expected for index in indices]
    if [(row['type'], row['source_row']) for row in original] != identifiers:
        raise ValueError('Expected all 24 extracted candidates in source order')
    for row in original:
        if row['event'] not in ('R', 'D') or any((Fraction(row[name]) < 0 for name in columns)):
            raise ValueError('Invalid event or cost')
    rows = []
    for group, label in [('A', 'LAII'), ('B', 'HHII')]:
        selected = [row for row in original if row['type'] == label]
        if [row['event'] for row in selected] != ['R', 'R', 'R', 'R', 'D', 'D']:
            raise ValueError('Unexpected retention partition')
        rows.extend(([group, row['source_row'], int(row['event'] == 'R'), 1] + [row[name] for name in columns] for row in selected))
    if destination.exists():
        raise FileExistsError(destination)
    write_table(destination, ['input', 'candidate', 'event', 'base'] + columns, rows)
    read_input(destination)
    print('Prepared 12 candidates from the complete 24-row extraction; no selected-row filtering')
if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--candidatos', type=Path, required=True)
    parser.add_argument('--saida', type=Path, required=True)
    arguments = parser.parse_args()
    prepare(arguments.candidatos, arguments.saida)
