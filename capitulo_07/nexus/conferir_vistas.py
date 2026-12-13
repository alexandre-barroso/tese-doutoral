import argparse
import csv
from pathlib import Path

def mark_stress(rows, minimum, alpha):
    lexical = sorted((row for row in rows if row['view'] == 'lexical_stress' and row['vowel'] in {'a', 'e', 'o'}), key=lambda row: float(row['p_value_above_minimum']))
    passed_previous = True
    decisions = {}
    for rank, row in enumerate(lexical):
        p_value = float(row['p_value_above_minimum'])
        passed_previous = passed_previous and p_value <= alpha / (len(lexical) - rank)
        gain = float(row['gain_nats'])
        passes_control = gain > float(row['permutation_p95']) and row['leakage_flag'] == 'False'
        decisions[row['vowel']] = passed_previous and gain > minimum and passes_control
    return decisions

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', type=Path, default=Path(__file__).with_name('vistas_do_timbre.csv'))
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.input.resolve() == args.output.resolve():
        parser.error('Input and output must be different files')
    with args.input.open(encoding='utf-8', newline='') as source:
        rows = list(csv.DictReader(source, delimiter=','))
    vowels = {'a', 'e', 'i', 'o', 'u'}
    views = {'lexical_stress', 'audio_stress', 'dependency', 'head', 'word_class'}
    if len(rows) != 25 or {(r['vowel'], r['view']) for r in rows} != {(v, w) for v in vowels for w in views}:
        parser.error('Expected one row for every vowel and view')
    minimum = 0.01
    stress = mark_stress(rows, minimum, 0.05)
    results = []
    for row in rows:
        vowel, view = (row['vowel'], row['view'])
        if view == 'lexical_stress' and vowel in stress:
            result = 'above_minimum' if stress[vowel] else 'unresolved'
        elif view in {'lexical_stress', 'audio_stress'}:
            continue
        else:
            upper = float(row['one_sided_simultaneous_upper_nats'])
            result = 'below_minimum' if upper < minimum else 'unresolved'
        results.append((vowel, view, row['gain_nats'], result))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('w', encoding='utf-8', newline='') as output:
        writer = csv.writer(output, delimiter=',', lineterminator='\n')
        writer.writerow(('vowel', 'view', 'gain_nats', 'decision'))
        writer.writerows(results)
if __name__ == '__main__':
    main()
