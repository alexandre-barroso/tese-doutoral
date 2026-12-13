import csv
import importlib.util
import math
from pathlib import Path
import sys
import numpy as np
spec = importlib.util.spec_from_file_location('modelo_h', Path(__file__).with_name('modelo_h.py'))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

def verify(rows, reference, table):
    w = m.weights(rows)
    assert np.allclose(w, [r['weight'] for r in rows], atol=1e-15, rtol=1e-12)
    profile = m.profile(rows)
    for key, expected in reference.items():
        assert math.isclose(profile[key], expected, rel_tol=1e-12, abs_tol=1e-12), key
    assert not profile['finite_conditions_satisfied']
    means = {}
    for model in m.MODELS:
        for group in ('C', 'D', 'balanced'):
            mask = np.array([group == 'balanced' or r['group'] == group for r in rows])
            value = float(np.sum(w[mask] * np.array([r[model] for r, keep in zip(rows, mask) if keep])) / w[mask].sum())
            assert math.isclose(value, table[model, group], rel_tol=1e-12, abs_tol=1e-12), (model, group)
            means[model, group] = value
    return (profile, means)

def read():
    base = Path(__file__).with_name('dados')
    with (base / 'scores.csv').open() as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 2073
    assert set(rows[0]) == {'speaker', 'recording', 'group', 'relation', 'weight', *m.MODELS}
    for row in rows:
        for key in ('weight', *m.MODELS):
            row[key] = float(row[key])
            assert math.isfinite(row[key])
    with (base / 'referencia.csv').open() as stream:
        ref = {r['contrast']: float(r['mean']) for r in csv.DictReader(stream)}
    with (base / 'perdas_referencia.csv').open() as stream:
        table = {(r['model'], r['group']): float(r['logscore']) for r in csv.DictReader(stream)}
    return (rows, ref, table)

def main():
    rows, reference, table = read()
    profile, means = verify(rows, reference, table)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['contrast', 'mean', 'margin', 'passed'])
    for key in reference:
        margin = 0.01 if key in ('rel_seq_D', 'rel_base') else -0.01
        writer.writerow([key, profile[key], margin, profile[key] > margin])
    for (model, group), value in means.items():
        writer.writerow(['loss_' + model + '_' + group, -value, '', ''])
    print('FINITE_RETAINED_SCORES_NO_POPULATION_INFERENCE')
if __name__ == '__main__':
    main()
