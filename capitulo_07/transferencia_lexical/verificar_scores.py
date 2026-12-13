from collections import defaultdict
import csv
import math
from pathlib import Path
import sys
import numpy as np

def points(predictions):
    result = {}
    contrasts = [('global', 'R0', None), ('incremental', 'R1', None), ('flexible_noninferiority', 'R3', None)] + [(v, 'R0', v) for v in 'aeiou']
    for key, baseline, vowel in contrasts:
        subset = [p for p in predictions if vowel is None or p['vowel'] == vowel]
        groups = defaultdict(list)
        for p in subset:
            groups[p['speaker']].append(p['R2'] - p[baseline])
        person_means = [float(np.mean(scores)) for scores in groups.values()]
        result[key] = dict(rows=len(subset), speakers=len(groups), forms=len({p['form'] for p in subset}), mean=float(np.mean(person_means)) if person_means else None, speaker_means=dict(sorted(((person, float(np.mean(scores))) for person, scores in groups.items()))))
    enough = all((value['speakers'] >= 20 for value in result.values()))
    result['retained_point_conditions_satisfied'] = bool(enough and result['global']['mean'] > 0.01 and (result['incremental']['mean'] > 0.01) and (result['flexible_noninferiority']['mean'] > -0.01) and all((result[v]['mean'] > -0.01 for v in 'aeiou')))
    result['meaning'] = 'FINITE_POINT_COMPARISON_NOT_A_CONFIRMATORY_DECISION'
    return result

def verify(rows, reference):
    result = points(rows)
    for key, expected in reference.items():
        for field in ('rows', 'speakers', 'forms'):
            assert result[key][field] == int(expected[field]), (key, field)
        assert math.isclose(result[key]['mean'], float(expected['mean']), rel_tol=1e-12, abs_tol=1e-12), key
    assert result['retained_point_conditions_satisfied']
    return result

def read():
    base = Path(__file__).with_name('dados')
    with (base / 'scores.csv').open() as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 45380
    assert set(rows[0]) == {'speaker', 'form', 'clip', 'vowel', 'fold', 'R0', 'R1', 'R2', 'R3'}
    for row in rows:
        for model in ('R0', 'R1', 'R2', 'R3'):
            row[model] = float(row[model])
            assert math.isfinite(row[model])
    with (base / 'referencia.csv').open() as stream:
        reference = {r['contrast']: r for r in csv.DictReader(stream)}
    assert set(reference) == {'global', 'incremental', 'flexible_noninferiority', *'aeiou'}
    return (rows, reference)

def main():
    rows, reference = read()
    result = verify(rows, reference)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['contrast', 'mean', 'margin', 'passed'])
    for key in reference:
        margin = 0.01 if key in ('global', 'incremental') else -0.01
        writer.writerow([key, result[key]['mean'], margin, result[key]['mean'] > margin])
    for model in ('R0', 'R1', 'R2', 'R3'):
        groups = defaultdict(list)
        for row in rows:
            groups[row['speaker']].append(-row[model])
        loss = float(np.mean([np.mean(values) for values in groups.values()]))
        writer.writerow(['loss_' + model, loss, '', ''])
    print('FINITE_POINT_COMPARISON_NOT_CONFIRMATORY')
if __name__ == '__main__':
    main()
