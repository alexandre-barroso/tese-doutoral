from collections import Counter, defaultdict
import math
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import lsmr
MODELS = ('base', 'sequential', 'relational', 'joint')
CATEGORIES = ('speaker', 'group', 'relation', 'side', 't_form', 'g_form', 's_form', 't_lemma', 'g_lemma', 's_lemma', 't_upos', 'g_upos', 's_upos', 't_feats', 'g_feats', 's_feats', 't_prev', 't_next', 'g_prev', 'g_next', 's_prev', 's_next')
CONTINUOUS = ('log_duration_t', 'log_duration_g', 'log_duration_s', 'log_gap_g', 'log_gap_s', 'log_ordinal_g', 'log_ordinal_s', 'log_centre_g', 'log_centre_s', 'position_t', 'g_tree_distance', 's_tree_distance')
RIDGE = 0.01
VARIANCE_FLOOR = 0.0001

def weights(rows):
    people = defaultdict(set)
    recordings = defaultdict(set)
    counts = Counter()
    for row in rows:
        g, s, r = (row['group'], row['speaker'], row['recording'])
        if g not in ('C', 'D'):
            raise ValueError('Grupo desconhecido')
        people[g].add(s)
        recordings[g, s].add(r)
        counts[g, s, r] += 1
    if not people['C'] or not people['D']:
        raise ValueError('Obrigacao conjunta sem um dos grupos')
    result = np.array([1 / (2 * len(people[row['group']]) * len(recordings[row['group'], row['speaker']]) * counts[row['group'], row['speaker'], row['recording']]) for row in rows])
    if not np.isclose(result.sum(), 1):
        raise AssertionError('Pesos nao somam um')
    return result

def numeric(rows):
    result = np.array([[float(row[key]) for key in CONTINUOUS] for row in rows])
    if not np.isfinite(result).all():
        raise ValueError('Controle continuo nao finito')
    return result

def pitches(rows):
    values = np.array([[float(row['z_s']), float(row['z_g'])] for row in rows])
    if not np.isfinite(values).all():
        raise ValueError('Pista ausente nao pode ser zero')
    for row, (zs, zg) in zip(rows, values):
        if row['group'] == 'C' and zs != zg:
            raise ValueError('Portador coincidente deve reutilizar a MESMA medida')
    return values

class Encoder:

    def __init__(self, rows):
        keys = sorted({(field, str(row[field])) for row in rows for field in CATEGORIES})
        self.codes = {key: i + 1 for i, key in enumerate(keys)}
        x = numeric(rows)
        self.center = x.mean(axis=0)
        self.scale = np.maximum(x.std(axis=0), 1e-08)
        self.knots = np.quantile((x - self.center) / self.scale, [0.1, 0.3, 0.5, 0.7, 0.9], axis=0)
        self.offset = len(self.codes) + 1
        self.width = self.offset + 6 * len(CONTINUOUS)

    def transform(self, rows):
        rr, cc, vv = ([], [], [])
        x = (numeric(rows) - self.center) / self.scale
        for i, row in enumerate(rows):
            rr.append(i)
            cc.append(0)
            vv.append(1.0)
            for field in CATEGORIES:
                key = (field, str(row[field]))
                if key in self.codes:
                    rr.append(i)
                    cc.append(self.codes[key])
                    vv.append(1.0)
            for axis in range(len(CONTINUOUS)):
                vals = np.r_[x[i, axis], np.maximum(x[i, axis] - self.knots[:, axis], 0)]
                for j, value in enumerate(vals):
                    if value:
                        rr.append(i)
                        cc.append(self.offset + 6 * axis + j)
                        vv.append(float(value))
        return sparse.csr_matrix((vv, (rr, cc)), shape=(len(rows), self.width))

def focal(values, model, center):
    zs, zg = (values[:, 0] - center, values[:, 1] - center)
    if model == 'base':
        return np.empty((len(values), 0))
    if model == 'sequential':
        return zs[:, None]
    if model == 'relational':
        return zg[:, None]
    if model == 'joint':
        return np.c_[zs, zg - zs]
    raise ValueError('Classe desconhecida')

class Reader:

    def __init__(self, rows, y, name, encoder=None, base=None):
        if name not in MODELS:
            raise ValueError('Leitor desconhecido')
        y = np.asarray(y, float)
        if y.shape != (len(rows),) or not np.isfinite(y).all():
            raise ValueError('Alvo invalido')
        self.name = name
        self.encoder = encoder if encoder is not None else Encoder(rows)
        base = self.encoder.transform(rows) if base is None else base
        w = weights(rows)
        values = pitches(rows)
        self.center = float(np.sum(w * (values[:, 0] + values[:, 1]) / 2))
        f = focal(values, name, self.center)
        x = sparse.hstack([base, sparse.csr_matrix(f)], format='csr')
        penalty = np.r_[np.full(self.encoder.width, RIDGE), np.zeros(f.shape[1])]
        penalty[0] = 0
        system = sparse.vstack([x.multiply(np.sqrt(w)[:, None]), sparse.diags(np.sqrt(penalty))], format='csr')
        solved = lsmr(system, np.r_[y * np.sqrt(w), np.zeros(x.shape[1])], atol=1e-09, btol=1e-09, maxiter=3000)
        if solved[1] not in (0, 1, 2, 4, 5):
            raise RuntimeError('Ajuste H nao convergiu')
        self.beta = solved[0][:self.encoder.width]
        coef = solved[0][self.encoder.width:]
        if name == 'base':
            self.a, self.b = (0.0, 0.0)
        elif name == 'sequential':
            self.a, self.b = (float(coef[0]), 0.0)
        elif name == 'relational':
            self.a, self.b = (float(coef[0]), float(coef[0]))
        else:
            self.a, self.b = map(float, coef)
        self.variance = float(np.sum(w * (y - self.mean(rows, base=base)) ** 2) + VARIANCE_FLOOR)
        self.fit_status = dict(stop=solved[1], iterations=solved[2], residual_norm=float(solved[3]))

    def mean(self, rows, base=None, compiled=False):
        base = self.encoder.transform(rows) if base is None else base
        values = pitches(rows)
        zs, zg = (values[:, 0] - self.center, values[:, 1] - self.center)
        extra = (self.a - self.b) * zs + self.b * zg if compiled else self.a * zs + self.b * (zg - zs)
        return np.asarray(base @ self.beta).ravel() + extra

    def score(self, rows, y, base=None):
        error = np.asarray(y) - self.mean(rows, base=base)
        return -0.5 * (math.log(2 * math.pi * self.variance) + error ** 2 / self.variance)

    def expected_score(self, rows, true_mean, true_variance, base=None):
        error = np.asarray(true_mean) - self.mean(rows, base=base)
        return -0.5 * (math.log(2 * math.pi * self.variance) + (np.asarray(true_variance) + error ** 2) / self.variance)

    def expected_joint_score(self, rows, means, covariances, base=None):
        base = self.encoder.transform(rows) if base is None else base
        means = np.asarray(means)
        covariances = np.asarray(covariances)
        if means.shape != (len(rows), 3) or covariances.shape != (len(rows), 3, 3):
            raise ValueError('Momentos conjuntos incompatíveis')
        coefficients = np.array([1.0, -(self.a - self.b), -self.b])
        residual_mean = means @ coefficients - np.asarray(base @ self.beta).ravel() + self.a * self.center
        residual_variance = np.einsum('i,nij,j->n', coefficients, covariances, coefficients)
        if np.min(residual_variance) < -1e-10:
            raise ValueError('Variancia residual conjunta negativa')
        return -0.5 * (math.log(2 * math.pi * self.variance) + (np.maximum(residual_variance, 0) + residual_mean ** 2) / self.variance)

def evaluate(train, ty, test, ey, truth=None, joint_truth=None):
    if truth is not None and joint_truth is not None:
        raise ValueError('Escolher um unico estimando de risco sintetico')
    training_recordings = {r['recording'] for r in train}
    if training_recordings & {r['recording'] for r in test}:
        raise ValueError('Gravacao compartilhada com avaliacao')
    if not {r['speaker'] for r in test} <= {r['speaker'] for r in train}:
        raise ValueError('Pessoa de avaliacao sem treino')
    weights(test)
    encoder = Encoder(train)
    bx, bt = (encoder.transform(train), encoder.transform(test))
    scores = {}
    expected = {}
    fits = {}
    for name in MODELS:
        reader = Reader(train, ty, name, encoder=encoder, base=bx)
        scores[name] = reader.score(test, ey, base=bt)
        np.testing.assert_allclose(reader.mean(test, base=bt), reader.mean(test, base=bt, compiled=True), atol=1e-12, rtol=1e-12)
        if truth is not None:
            expected[name] = reader.expected_score(test, *truth, base=bt)
        if joint_truth is not None:
            expected[name] = reader.expected_joint_score(test, *joint_truth, base=bt)
        fits[name] = dict(a=reader.a, b=reader.b, variance=reader.variance, center=reader.center, **reader.fit_status)
    result = [dict(index=i, speaker=r['speaker'], recording=r['recording'], group=r['group'], relation=r['relation'], **{name: float(scores[name][i]) for name in MODELS}, **{'true_' + name: float(expected[name][i]) for name in MODELS} if truth is not None or joint_truth is not None else {}) for i, r in enumerate(test)]
    return (result, fits)

def span_diagnostic(rows):
    encoder = Encoder(rows)
    base = encoder.transform(rows)
    w = weights(rows)
    values = pitches(rows)
    center = float(np.sum(w * (values[:, 0] + values[:, 1]) / 2))
    zs, zg = (values[:, 0] - center, values[:, 1] - center)
    result = {}
    for name, column, response in (('delta_given_B_zS', zs, zg - zs), ('zS_given_B_zG', zg, zs)):
        x = sparse.hstack([base, sparse.csr_matrix(column[:, None])], format='csr').multiply(np.sqrt(w)[:, None])
        y = response * np.sqrt(w)
        solved = lsmr(x, y, atol=1e-09, btol=1e-09, maxiter=3000)
        residual = float(np.linalg.norm(x @ solved[0] - y))
        reference = float(np.linalg.norm(y))
        result[name] = dict(residual_norm=residual, reference_norm=reference, relative_residual=residual / reference if reference else 0.0, stop=solved[1], iterations=solved[2], tolerance=1e-08, interpretation='NUMERICAL_DESIGN_DIAGNOSTIC_NOT_EFFECT_OR_CLASS_IMPOSSIBILITY')
    return result

def profile(rows, prefix=''):
    w = weights(rows)
    result = {}
    for key, left, right, group in (('rel_seq_D', 'relational', 'sequential', 'D'), ('rel_seq_C', 'relational', 'sequential', 'C'), ('rel_base', 'relational', 'base', None), ('rel_joint_C', 'relational', 'joint', 'C'), ('rel_joint_D', 'relational', 'joint', 'D')):
        mask = np.array([group is None or r['group'] == group for r in rows])
        differences = np.array([r[prefix + left] - r[prefix + right] for r in rows])
        result[key] = float(np.sum(w[mask] * differences[mask]) / w[mask].sum())
    result['finite_conditions_satisfied'] = bool(result['rel_seq_D'] > 0.01 and result['rel_seq_C'] > -0.01 and (result['rel_base'] > 0.01) and (result['rel_joint_C'] > -0.01) and (result['rel_joint_D'] > -0.01))
    result['scope'] = 'FINITE_RETAINED_SCORES_NO_POPULATION_INFERENCE'
    return result
