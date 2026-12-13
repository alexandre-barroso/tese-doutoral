import argparse
import csv
import math
from pathlib import Path

def read_table(path):
    with path.open(encoding='utf-8') as stream:
        return list(csv.DictReader(stream, delimiter=','))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    rows = read_table(args.input / 'consultas_textuais.csv')
    assert {r['query'] for r in rows} == {f'C{i}' for i in range(1, 7)} | {'K1', 'K2'} | {f'W{i}' for i in range(1, 5)}
    assert len(rows) == 12
    for row in rows:
        gain, lower, upper, fraction = map(float, [row['gain_bits'], row['lower95'], row['upper95'], row['positive_fraction']])
        assert all((math.isfinite(v) for v in (gain, lower, upper, fraction)))
        assert lower <= upper and 0 <= fraction <= 1
        assert (int(row['speakers']), int(row['tokens'])) == (175, 525561)
        decision = 'above' if lower > 0.01 and fraction >= 0.8 else 'below' if upper < 0.01 else 'undetermined'
        assert decision == row['decision'], row['query']
        if row['denominator']:
            assert math.isclose(gain / float(row['denominator']), float(row['ratio']), rel_tol=1e-14)
    assert next((r for r in rows if r['query'] == 'C5'))['decision'] == 'undetermined'
    assert next((r for r in rows if r['query'] == 'C6'))['decision'] == 'below'
    pairs = read_table(args.input / 'pares_textuais.csv')
    assert len(pairs) == 12 and len({r['pair'] for r in pairs}) == 6
    for row in pairs:
        assert math.isclose(float(row['display_lower']) / float(row['denominator']), float(row['ratio_lower']), rel_tol=1e-14)
        assert math.isclose(float(row['display_upper']) / float(row['denominator']), float(row['ratio_upper']), rel_tol=1e-14)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('w', encoding='utf-8', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=['query', 'source', 'target', 'condition', 'gain_bits', 'decision'], delimiter=',', lineterminator='\n', extrasaction='ignore')
        writer.writeheader()
        writer.writerows(rows)
    print('PASS: twelve frozen query decisions and six pair summaries; no bootstrap or score refitting')
if __name__ == '__main__':
    main()
