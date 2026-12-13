from pathlib import Path
from collections import defaultdict, Counter
from itertools import combinations
import argparse
import csv
import math
import numpy as np
from scipy.special import expit

BASE = Path(__file__).resolve().parent
ORDER = ('unraised_old', 'unraised_opposite', 'raised_old', 'raised_opposite')
GROUP = ('analysis_variant', 'information_protocol', 'approximation', 'model', 'regularization_view')
MODELS = ('retention_bounded', 'retention_nonnegative', 'current_only', 'input_plus_surface', 'HU_plus_surface', 'retention_bounded_plus_HU')
HU = {'HU_plus_surface', 'retention_bounded_plus_HU'}
PARAMETERS = ('A', 'B', 'C', 'HU', 'input', 'surface')

def require(value, context):
    if not value:
        raise ValueError(context)

def read(path):
    require(path.is_file() and not path.is_symlink(), str(path))
    with path.open(newline='', encoding='utf-8') as f:
        return list(csv.DictReader(f))

def unique(rows, fields):
    result = {tuple(r[k] for k in fields): r for r in rows}
    require(len(result) == len(rows), ('duplicate', fields))
    return result

def integer(value):
    x = float(value)
    require(math.isfinite(x) and x >= 0 and x.is_integer(), ('count', value))
    return int(x)

def logsum(xs):
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))

def energies(model, theta, d, q, old_back, opposed):
    previous = not old_back if opposed else old_back
    result = []
    for raised, suffix in ((False, old_back), (False, not old_back), (True, old_back), (True, not old_back)):
        current = previous if raised else old_back
        cost = d * raised
        if model.startswith('retention_'):
            for direction in (False, True):
                initial, present, violates = old_back == direction, current == direction, suffix != direction
                cost += theta['A'] * initial * violates + theta['B'] * (not initial) * present * violates
        elif model == 'current_only':
            cost += theta['C'] * (suffix != current)
        elif model == 'input_plus_surface':
            cost += theta['input'] * (suffix != old_back) + theta['surface'] * (suffix != current)
        elif model == 'HU_plus_surface':
            cost += theta['surface'] * (suffix != current)
        else:
            raise ValueError(model)
        if model in HU:
            cost += theta['HU'] * (1 - q if suffix else q)
        result.append(cost)
    return result

def relative_energies(model, theta, d, q, old_back, opposed):
    parameters = dict(theta)
    if model in HU:
        parameters['HU'] = 0.0
    harmonic = np.asarray(energies(model, parameters, 0.0, q, old_back, opposed))
    if model in HU:
        hu = np.array([1 - q if suffix else q for suffix in (old_back, not old_back, old_back, not old_back)])
        harmonic += theta['HU'] * (hu - hu.min())
    harmonic -= harmonic.min()
    return harmonic + np.array([max(-d, 0.0)] * 2 + [max(d, 0.0)] * 2)

def raising_logs(model, theta, d, q, old_back, opposed):
    h = relative_energies(model, theta, 0.0, q, old_back, opposed)
    odds = logsum(-h[2:]) - logsum(-h[:2]) - d
    return np.array([-np.logaddexp(0.0, odds), -np.logaddexp(0.0, -odds)])

def contribution(counts, model, theta, d, q, old_back, opposed, predicted, reported):
    e = relative_energies(model, theta, d, q, old_back, opposed)
    e = [v - min(e) for v in e]
    z = logsum([-v for v in e])
    lp = np.array([-v - z for v in e])
    require(np.all(np.isfinite(predicted)) and np.all(predicted >= 0), 'invalid probabilities')
    require(np.max(abs(np.exp(lp) - predicted)) < 1e-10, 'prediction/parameter mismatch')
    require(abs(float(sum(predicted)) - 1) < 1e-10, 'probability mass')
    require(np.all(np.isfinite(reported)) and np.max(abs(lp - reported)) < 1e-9, 'log prediction mismatch')
    rl = raising_logs(model, theta, d, q, old_back, opposed)
    hl = np.array([logsum(lp[[0, 2]]), logsum(lp[[1, 3]])])
    c = np.array([float(counts @ lp), float(np.array([sum(counts[:2]), sum(counts[2:])]) @ rl), float(np.array([counts[0] + counts[2], counts[1] + counts[3]]) @ hl), float(sum(counts))])
    return c

def metadata(base):
    root_rows = read(base / 'raizes.csv')
    roots = {r['root']: r for r in root_rows}
    require(len(roots) == len(root_rows) == 524, 'outer root coverage')
    for r in roots.values():
        require(r['root'].startswith('r') and 0 <= int(r['outer_fold']) < 5, 'root/fold')
    for stratum in {(r['template'], r['unrounded'].lower()) for r in root_rows}:
        counter = Counter(int(r['outer_fold']) for r in root_rows if (r['template'], r['unrounded'].lower()) == stratum)
        require(max(counter[i] for i in range(5)) - min(counter[i] for i in range(5)) <= 1, 'outer stratification')
    inner = read(base / 'particoes_internas.csv')
    require(len(inner) == 2096, 'inner coverage')
    for fold in range(5):
        rr = [r for r in inner if int(r['outer_fold']) == fold]
        ids = {r['root']: int(r['inner_fold']) for r in rr}
        expect = {k for k, r in roots.items() if int(r['outer_fold']) != fold}
        require(len(ids) == len(rr) and set(ids) == expect and set(ids.values()) <= {0, 1, 2}, 'inner/test overlap')
        for stratum in {(roots[k]['template'], roots[k]['unrounded'].lower()) for k in ids}:
            n = Counter(ids[k] for k in ids if (roots[k]['template'], roots[k]['unrounded'].lower()) == stratum)
            require(max(n[i] for i in range(3)) - min(n[i] for i in range(3)) <= 1, 'inner stratification')
    cells = unique(read(base / 'celulas.csv'), ('root', 'morphology', 'source'))
    cells = {k: [integer(r[label]) for label in ORDER] for k, r in cells.items()}
    require(len({k[0] for k in cells}) == 515 and sum(sum(v) for v in cells.values()) == 58577, 'panel totals')
    for k, root in roots.items():
        require(sum(sum(v) for cell, v in cells.items() if cell[0] == k) == integer(root['target_covered_incidences']), 'root cell count')
    grammar = unique(read(base / 'gramaticas.csv'), ('setting', 'fit'))
    beta = unique(read(base / 'beta.csv'), ('setting', 'beta', 'vowel'))
    hu = unique(read(base / 'hu.csv'), ('setting', 'hu'))
    offsets = unique(read(base / 'offsets.csv'), ('setting', 'offset'))
    training = defaultdict(set)
    seen_training = set()
    for r in read(base / 'treino.csv'):
        key = (r['setting'], r['beta'])
        full = key + (r['root'],)
        require(full not in seen_training and r['root'] in roots, 'training root')
        seen_training.add(full)
        training[key].add(r['root'])
    return roots, cells, grammar, beta, hu, offsets, training

def access(row, config, meta, checked):
    roots, cells, grammars, betas, hus, offsets, training = meta
    setting, root = config['setting'], row['root']
    r = roots[root]
    g = grammars[setting, row['grammar_fit_key']]
    require(g['model'] == row['model'] and g['variant'] == row['analysis_variant'], 'fit/model/variant')
    require(g['block'] == row['training_block_key'] and float(g['alpha']) == float(row['fit_alpha']), 'fit alpha/block')
    require(g['gate'] == g['converged'] == '1', 'archived fit status')
    theta = {p: float(row['parameters_' + p]) for p in PARAMETERS if row['parameters_' + p] != ''}
    require(theta == {p: float(g[p]) for p in PARAMETERS if g[p] != ''}, 'archived parameters')
    require(all(math.isfinite(v) and v >= -1e-10 for v in theta.values()), 'parameter domain')
    if row['model'].startswith('retention_bounded'):
        require(theta['B'] <= theta['A'] + 1e-10, 'bounded retention')
    b = betas[setting, g['beta'], r['final_low_vowel']]
    require(b['prior'] == config['rho_prior'] and b['block'] == g['block'], 'baseline prior/block')
    key = (setting, g['beta'], row['outer_fold'], row['analysis_variant'])
    if key not in checked:
        expected = {k for k, x in roots.items() if x['outer_fold'] != row['outer_fold'] and (row['analysis_variant'] != 'unrounded_strict' or x['unrounded'].lower() == 'true')}
        require(training[setting, g['beta']] == expected, 'training/test partition')
        checked.add(key)
    require(root not in training[setting, g['beta']], 'test root in training')
    require(row['information_protocol'] in {'side_informed', 'wholly_unseen'}, 'information protocol')
    k = integer(r['acc_neutral']) if row['information_protocol'] == 'side_informed' else 0
    n = k + integer(r['acc_unraised']) if row['information_protocol'] == 'side_informed' else 0
    a, bb = float(b['alpha']), float(b['beta_shape'])
    rho = (k + a) / (n + a + bb)
    d = math.log((1 - rho) / rho)
    if g['offset']:
        o = offsets[setting, g['offset']]
        require(o['beta'] == g['beta'] and row['analysis_variant'] == 'all_agreeing_offsets', 'offset reference')
        d += float(o[row['morphology']])
    else:
        require(row['analysis_variant'] != 'all_agreeing_offsets', 'missing offset')
    require(abs(d - float(row['d'])) < 1e-10, 'nuisance d')
    q = float(row['q_HU'])
    if g['hu']:
        h = hus[setting, g['hu']]
        require(h['beta'] == g['beta'] and h['block'] == g['block'] and h['converged'] == '1', 'HU reference')
        require(float(h['tau']) == float(config['hu_tau']), 'HU tau')
        f = float(r['last_F'])
        ell = (math.log1p(n) - float(h['mean'])) / float(h['sd'])
        x = np.array([1, f, ell, rho, f * ell, f * rho, ell * rho, f * ell * rho, float(r['name']), float(r['ane']), float(r['che'])])
        qnew = float(expit(x @ np.array([float(h[f'coef_{i}']) for i in range(11)])))
        require(math.isfinite(q) and 0 <= q <= 1 and abs(qnew - q) < 1e-12, 'nuisance q')
    else:
        require(math.isnan(q), 'unexpected q')
    return theta

def score_export(base, config, meta):
    roots, cells = meta[:2]
    rows = read(base / config['file'])
    require(len(rows) == 63616, 'prediction row coverage')
    scores = defaultdict(lambda: defaultdict(lambda: np.zeros(4)))
    seen, checked, parameter_folds = defaultdict(set), set(), {}
    for row in rows:
        root = row['root']
        require(root in roots and row['outer_fold'] == roots[root]['outer_fold'], 'prediction/fold')
        group = tuple(row[k] for k in GROUP)
        require(row['model'] in MODELS and row['regularization_view'] == config['regularization_view'], 'model/view')
        cell = (root, row['morphology'], row['source'])
        require(cell in cells and cell not in seen[group], 'missing or duplicate prediction cell')
        seen[group].add(cell)
        counts = np.array([integer(row['observed_' + k]) for k in ORDER])
        require(counts.tolist() == cells[cell], 'independent panel counts')
        theta = access(row, config, meta, checked)
        d, q = float(row['d']), float(row['q_HU'])
        require(math.isfinite(d), 'nonfinite d')
        value = contribution(counts, row['model'], theta, d, q, roots[root]['template'][-1] == 'B', roots[root]['template'] in {'BF', 'FB'}, np.array([float(row['predicted_' + k]) for k in ORDER]), np.array([float(row['log_predicted_' + k]) for k in ORDER]))
        scores[group][root] += value
        key = group + (row['outer_fold'],)
        params = {k: row[k] for k in ('fit_alpha', 'selected_alpha', 'training_block_key', 'grammar_fit_key', *('parameters_' + p for p in PARAMETERS))}
        require(key not in parameter_folds or parameter_folds[key] == params, 'parameters vary inside fold')
        parameter_folds[key] = params
    expected = set()
    for variant in ('all_strict', 'all_agreeing_offsets', 'unrounded_strict'):
        for protocol in ('side_informed', 'wholly_unseen'):
            for model in MODELS:
                for approx in (('laplace', 'gh80') if model in HU else ('not_applicable',)):
                    expected.add((variant, protocol, approx, model, config['regularization_view']))
    require(set(seen) == expected, 'comparison coverage')
    for group, actual in seen.items():
        expect = {c for c in cells if group[0] != 'unrounded_strict' or roots[c[0]]['unrounded'].lower() == 'true'}
        require(actual == expect, 'complete cell coverage')
    summaries = []
    per_root = {}
    for group, data in sorted(scores.items()):
        matrix = np.array(list(data.values()))
        require(np.all(matrix[:, 3] > 0), 'zero root mass')
        summaries.append({'setting': config['setting'], **dict(zip(GROUP, group)), 'roots': len(data), 'incidences': int(matrix[:, 3].sum()), 'root_balanced_joint': float(np.mean(matrix[:, 0] / matrix[:, 3])), 'incidence_weighted_joint': float(matrix[:, 0].sum() / matrix[:, 3].sum()), 'root_balanced_raising': float(np.mean(matrix[:, 1] / matrix[:, 3])), 'root_balanced_harmony_old_vs_opposite': float(np.mean(matrix[:, 2] / matrix[:, 3]))})
        per_root[group] = {k: v[:3] / v[3] for k, v in sorted(data.items())}
    return summaries, per_root

def bootstrap(x):
    require(x.ndim == 2 and x.shape[1] == 6 and len(x) > 0 and np.all(np.isfinite(x)), 'paired score matrix')
    rng = np.random.default_rng(2026092007)
    boot = np.empty((5000, 6))
    for lo in range(0, 5000, 250):
        indices = rng.integers(0, len(x), size=(min(250, 5000 - lo), len(x)))
        boot[lo:lo + len(indices)] = x[indices].mean(axis=1)
    return boot

def contrasts(config, per_root):
    result = []
    for metric_index, metric in enumerate(('joint', 'raising', 'harmony')):
        for variant in ('all_strict', 'all_agreeing_offsets', 'unrounded_strict'):
            for protocol in ('side_informed', 'wholly_unseen'):
                for approx in ('laplace', 'gh80'):
                    columns = [per_root[variant, protocol, approx if m in HU else 'not_applicable', m, config['regularization_view']] for m in MODELS]
                    roots = sorted(columns[0])
                    require(all(set(c) == set(roots) for c in columns), 'paired root sets')
                    x = np.array([[c[k][metric_index] for c in columns] for k in roots])
                    boot = bootstrap(x)
                    for i, j in combinations(range(6), 2):
                        delta = x[:, i] - x[:, j]
                        interval = np.quantile(boot[:, i] - boot[:, j], [0.025, 0.975], method='linear')
                        result.append({'setting': config['setting'], 'metric': metric, 'analysis_variant': variant, 'information_protocol': protocol, 'approximation': approx, 'regularization_view': config['regularization_view'], 'model_a': MODELS[i], 'model_b': MODELS[j], 'roots': len(roots), 'mean_log_score_a_minus_b': float(delta.mean()), 'root_wins_a': int((delta > 0).sum()), 'root_ties': int((delta == 0).sum()), 'replicates': 5000, 'seed': 2026092007, 'conditional_95_lower': float(interval[0]), 'conditional_95_upper': float(interval[1])})
    return result

def equal_tables(actual, expected):
    require(len(actual) == len(expected), ('reference row count', len(actual), len(expected)))
    max_error = 0.0
    for i, (a, b) in enumerate(zip(actual, expected)):
        require(set(a) == set(b), ('reference columns', i))
        for k in a:
            left, right = str(a[k]), str(b[k])
            if left == right:
                continue
            try:
                x, y = float(left), float(right)
            except ValueError:
                raise ValueError(('reference text/order', i, k, left, right))
            require(math.isfinite(x) and math.isfinite(y) and math.isclose(x, y, rel_tol=1e-10, abs_tol=1e-10), ('reference numeric', i, k, x, y))
            max_error = max(max_error, abs(x - y))
    return max_error

def write(path, rows):
    with path.open('x', newline='', encoding='utf-8') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
        w.writeheader()
        w.writerows(rows)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output-dir', type=Path)
    args = parser.parse_args()
    if args.output_dir:
        require(not args.output_dir.exists(), 'output directory already exists')
    meta = metadata(BASE)
    configs = read(BASE / 'configuracoes.csv')
    require([(r['setting'], r['view']) for r in configs] == [(s, v) for s in ('uniform20', 'uniform50', 'half20', 'half50') for v in ('selected', 'alpha0')], 'configuration order')
    scores, comparisons = [], []
    for config in configs:
        summary, per_root = score_export(BASE, config, meta)
        scores.extend(summary)
        comparisons.extend(contrasts(config, per_root))
        print('PASS', config['setting'], config['view'], len(summary), 540, flush=True)
    require(len(scores) == 384 and len(comparisons) == 4320, 'final coverage')
    error_score = equal_tables(scores, read(BASE / 'escores_referencia.csv'))
    error_contrast = equal_tables(comparisons, read(BASE / 'contrastes_referencia.csv'))
    if args.output_dir:
        args.output_dir.mkdir(parents=True)
        write(args.output_dir / 'escores.csv', scores)
        write(args.output_dir / 'contrastes.csv', comparisons)
    print('PASS 8 exports, 384 joint/marginal scores, 4320 paired contrasts; fixed fits/folds; 5000 root resamples; seed 2026092007; linear quantiles')
    print('max_absolute_errors', error_score, error_contrast)

if __name__ == '__main__':
    main()
