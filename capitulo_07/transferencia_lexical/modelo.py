from collections import Counter, defaultdict
import hashlib
import math
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import lsmr
from scipy.sparse.linalg import splu
from scipy.stats import t
VOWELS = 'aeiou'
MODELS = ('R0', 'R1', 'R2', 'R3')
ALPHA = 0.01
SALT = 'D447-formas-20261130-v0'

def fold(form, k=5):
    return int(hashlib.sha256((SALT + '\x00' + form).encode()).hexdigest(), 16) % k

def lexicon(rows):
    words = defaultdict(set)
    for r in rows:
        if r.get('source') != 'A':
            raise ValueError('O indutor aceita somente A')
        try:
            si, nv = (int(r['stress_index']), int(r['nv']))
            if not r.get('complete'):
                si = -1
        except (ValueError, TypeError, KeyError):
            si, nv = (-1, -1)
        words[r['clip'], r['word']].add((r['speaker'], r['form'], si, nv))
    total, own = (defaultdict(Counter), defaultdict(Counter))
    rejected = 0
    for signatures in words.values():
        if len(signatures) != 1:
            rejected += 1
            continue
        speaker, form, si, nv = next(iter(signatures))
        if nv < 2 or not 1 <= si <= nv or (not form):
            rejected += 1
            continue
        total[form][si] += 1
        own[form, speaker][si] += 1
    return (total, own, {'word_votes': sum((sum(x.values()) for x in total.values())), 'rejected_words': rejected})

def label(row, lex):
    counts = lex[0][row['form']] - lex[1][row['form'], row['speaker']]
    n = sum(counts.values())
    if n < 5:
        return None
    pos, count = counts.most_common(1)[0]
    if count / n < 0.9:
        return None
    if not 1 <= pos <= int(row['nv']):
        return None
    return pos

def metadata_ok(r):
    try:
        return r['vowel'] in tuple(VOWELS) and r['complete'] and r['form'] and (1 <= int(r['j']) <= int(r['nv'])) and (int(r['nv']) >= 2) and (float(r['duration']) > 0) and (float(r['rate']) > 0) and math.isfinite(float(r['duration'])) and math.isfinite(float(r['rate'])) and (not (r['gender'].upper().startswith('M') and float(r['ceiling']) == 4500))
    except (ValueError, TypeError, KeyError):
        return False

def normalizers(rows, y):
    groups = defaultdict(lambda: defaultdict(list))
    for r, target in zip(rows, y):
        if r['source'] != 'A':
            raise ValueError('Normalizacao deve usar A')
        if metadata_ok(r) and np.isfinite(target).all() and np.all(target > 0):
            groups[r['speaker']][r['vowel']].append(target)
    out = {}
    for speaker, vowels in groups.items():
        if any((len(vowels[v]) < 2 for v in VOWELS)):
            continue
        means = np.array([np.mean(vowels[v], axis=0) for v in VOWELS])
        within = np.array([np.var(vowels[v], axis=0, ddof=1) for v in VOWELS])
        center = means.mean(axis=0)
        scale = np.sqrt(means.var(axis=0, ddof=0) + within.mean(axis=0))
        if np.isfinite(scale).all() and np.all(scale > 0):
            out[speaker] = (center, scale)
    return out

def eligible(rows, y, lex, norm, domain_max):
    kept, targets, jacobians, indices = ([], [], [], [])
    for i, (r, target) in enumerate(zip(rows, y)):
        if not metadata_ok(r) or r['speaker'] not in norm or int(r['nv']) > domain_max:
            continue
        if not np.isfinite(target).all() or np.any(target <= 0):
            continue
        pos = label(r, lex)
        if pos is None:
            continue
        item = dict(r, lexical_position=pos, s=int(int(r['j']) == pos))
        center, scale = norm[r['speaker']]
        kept.append(item)
        targets.append((target - center) / scale)
        jacobians.append(np.log(scale).sum())
        indices.append(i)
    return (kept, np.asarray(targets).reshape(-1, 2), np.asarray(jacobians), indices)

def terms(r, model, compiled=False):
    v = r['vowel']
    items = [('vowel', v), ('speaker_vowel', r['speaker'] + ':' + v)]
    for name in ('prev', 'next', 'j', 'nv', 'position', 'upos', 'cls', 'deprel', 'head'):
        items.append((name, str(r[name]) + ':' + v))
    if model != 'R0':
        items.append(('lexical_position', str(r['lexical_position']) + ':' + v))
    if model == 'R2':
        s = int(int(r['j']) == r['lexical_position']) if compiled else r['s']
        if s:
            items.append(('prosody', v))
    if model == 'R3':
        items.append(('pair', f'{r['lexical_position']}:{int(r['j'])}:{v}'))
    return items

def numeric(rows):
    return np.array([[math.log(float(r['duration'])), math.log(float(r['rate']))] for r in rows])

class Encoder:

    def __init__(self, rows, model, domain_max):
        self.model = model
        domain = {(name, str(i) + ':' + v) for name in ('j', 'nv') for i in range(1, domain_max + 1) for v in VOWELS}
        if model != 'R0':
            domain |= {('lexical_position', str(i) + ':' + v) for i in range(1, domain_max + 1) for v in VOWELS}
        if model == 'R2':
            domain |= {('prosody', v) for v in VOWELS}
        if model == 'R3':
            domain |= {('pair', f'{l}:{j}:{v}') for l in range(1, domain_max + 1) for j in range(1, domain_max + 1) for v in VOWELS}
        keys = sorted({key for r in rows for key in terms(r, model)} | domain)
        self.codes = {key: i + 1 for i, key in enumerate(keys)}
        x = numeric(rows)
        self.center = x.mean(axis=0)
        self.scale = np.maximum(x.std(axis=0), 1e-08)
        self.knots = np.quantile((x - self.center) / self.scale, [0.1, 0.3, 0.5, 0.7, 0.9], axis=0)
        self.offset = len(self.codes) + 1
        self.width = self.offset + 2 * 6 * len(VOWELS)

    def transform(self, rows, compiled=False):
        rr, cc, values = ([], [], [])
        x = (numeric(rows) - self.center) / self.scale
        for i, r in enumerate(rows):
            rr.append(i)
            cc.append(0)
            values.append(1.0)
            for key in terms(r, self.model, compiled):
                if key in self.codes:
                    rr.append(i)
                    cc.append(self.codes[key])
                    values.append(1.0)
            for axis in range(2):
                vals = np.r_[x[i, axis], np.maximum(x[i, axis] - self.knots[:, axis], 0)]
                start = self.offset + (VOWELS.index(r['vowel']) * 2 + axis) * 6
                for j, value in enumerate(vals):
                    if value:
                        rr.append(i)
                        cc.append(start + j)
                        values.append(float(value))
        return sparse.csr_matrix((values, (rr, cc)), shape=(len(rows), self.width))

def balanced_weights(rows):
    counts = Counter((r['speaker'] for r in rows))
    return np.array([1 / (len(counts) * counts[r['speaker']]) for r in rows])

class Reader:

    @staticmethod
    def prepare(rows, model, domain_max):
        encoder = Encoder(rows, model, domain_max)
        x = encoder.transform(rows)
        w = balanced_weights(rows)
        penalties = np.full(x.shape[1], ALPHA)
        penalties[0] = 0
        gram = (x.T @ x.multiply(w[:, None]) + sparse.diags(penalties)).tocsc()
        return (encoder, x, w, splu(gram))

    def __init__(self, rows, y, model, domain_max, prepared=None, reference_lsmr=False):
        self.encoder, x, w, factor = prepared if prepared is not None else self.prepare(rows, model, domain_max)
        if reference_lsmr:
            penalties = np.full(x.shape[1], ALPHA)
            penalties[0] = 0
            system = sparse.vstack([x.multiply(np.sqrt(w)[:, None]), sparse.diags(np.sqrt(penalties))], format='csr')
            coeff = []
            for j in range(2):
                b = np.r_[y[:, j] * np.sqrt(w), np.zeros(x.shape[1])]
                result = lsmr(system, b, atol=1e-08, btol=1e-08, maxiter=2000)
                if result[1] not in (0, 1, 2, 4, 5):
                    raise RuntimeError('Ajuste sem convergencia')
                coeff.append(result[0])
            self.beta = np.array(coeff).T
        else:
            rhs = x.T @ (y * w[:, None])
            self.beta = factor.solve(rhs)
            residual_equation = x.T @ (x @ self.beta * w[:, None]) - rhs
            residual_equation[1:] += ALPHA * self.beta[1:]
            if np.max(np.abs(residual_equation)) > 1e-08 * (1 + np.max(np.abs(rhs))):
                raise RuntimeError('Sistema ridge sem residuo numerico aceitavel')
        residual = y - x @ self.beta
        self.cov = {}
        for v in VOWELS:
            ix = np.array([r['vowel'] == v for r in rows])
            if ix.sum() < 3:
                raise ValueError('Pouco treino por vogal')
            wi = w[ix] / w[ix].sum()
            e = residual[ix]
            self.cov[v] = (e * wi[:, None]).T @ e + 0.0001 * np.eye(2)

    def embedded_r3(self, training_rows, domain_max):
        if self.encoder.model != 'R2':
            raise ValueError('Origem deve ser R2')
        target = object.__new__(Reader)
        target.encoder = Encoder(training_rows, 'R3', domain_max)
        target.beta = np.zeros((target.encoder.width, 2))
        target.beta[0] = self.beta[0]
        for key, i in self.encoder.codes.items():
            if key[0] == 'prosody':
                for j in range(1, domain_max + 1):
                    target.beta[target.encoder.codes['pair', f'{j}:{j}:{key[1]}']] = self.beta[i]
            else:
                target.beta[target.encoder.codes[key]] = self.beta[i]
        target.beta[target.encoder.offset:] = self.beta[self.encoder.offset:]
        target.cov = {v: c.copy() for v, c in self.cov.items()}
        return target

    def score(self, rows, y, jacobians, compiled=False):
        residual = y - self.encoder.transform(rows, compiled) @ self.beta
        ans = np.empty(len(rows))
        for v in VOWELS:
            ix = np.array([r['vowel'] == v for r in rows])
            e = residual[ix]
            c = self.cov[v]
            sign, logdet = np.linalg.slogdet(c)
            if sign != 1:
                raise ValueError('Covariancia invalida')
            ans[ix] = -0.5 * (2 * np.log(2 * np.pi) + logdet + np.einsum('ij,jk,ik->i', e, np.linalg.inv(c), e))
        return ans - jacobians

    def expected_score(self, rows, means, covariances, jacobians):
        residual = means - self.encoder.transform(rows) @ self.beta
        ans = np.empty(len(rows))
        for v in VOWELS:
            ix = np.array([r['vowel'] == v for r in rows])
            c = self.cov[v]
            inverse = np.linalg.inv(c)
            e = residual[ix]
            ans[ix] = -0.5 * (2 * np.log(2 * np.pi) + np.linalg.slogdet(c)[1] + np.einsum('ij,nji->n', inverse, covariances[ix]) + np.einsum('ij,jk,ik->i', e, inverse, e)) - jacobians[ix]
        return ans

def evaluate(a_rows, a_y, b_rows, b_y, k=5, truth=None, design_cache=None):
    if len(a_rows) != len(a_y) or len(b_rows) != len(b_y):
        raise ValueError('Linhas e alvos incompatíveis')
    lex = lexicon(a_rows)
    domain_max = max((int(r['nv']) for r in a_rows if metadata_ok(r)))
    predictions, audit = ([], [])
    for outer in range(k):
        train_idx = [i for i, r in enumerate(a_rows) if fold(r['form'], k) != outer]
        eval_idx = [i for i, r in enumerate(b_rows) if fold(r['form'], k) == outer]
        tr = [a_rows[i] for i in train_idx]
        ev = [b_rows[i] for i in eval_idx]
        if not tr or not ev:
            raise ValueError('Dobra vazia')
        assert {r['form'] for r in tr}.isdisjoint((r['form'] for r in ev))
        norm = normalizers(tr, np.asarray(a_y)[train_idx])
        train, ty, _, _ = eligible(tr, np.asarray(a_y)[train_idx], lex, norm, domain_max)
        test, ey, jac, kept = eligible(ev, np.asarray(b_y)[eval_idx], lex, norm, domain_max)
        if not train or not test:
            raise ValueError('Dobra sem cobertura comum')
        scores = {}
        true_scores = {}
        signature = hashlib.sha256(repr(train).encode()).hexdigest() if design_cache is not None else None
        if truth is not None:
            means, covs = ([], [])
            for i, r in enumerate(test):
                original = eval_idx[kept[i]]
                center, scale = norm[r['speaker']]
                means.append((truth[0][original] - center) / scale)
                covs.append(truth[1][original] / np.outer(scale, scale))
        for name in MODELS:
            prepared = None
            if design_cache is not None:
                key = (signature, name, domain_max)
                if key not in design_cache:
                    design_cache[key] = Reader.prepare(train, name, domain_max)
                prepared = design_cache[key]
            reader = Reader(train, ty, name, domain_max, prepared=prepared)
            scores[name] = reader.score(test, ey, jac)
            if truth is not None:
                true_scores[name] = reader.expected_score(test, np.asarray(means), np.asarray(covs), jac)
            if name == 'R2':
                assert np.max(np.abs(scores[name] - reader.score(test, ey, jac, compiled=True))) < 1e-12
                embedded = reader.embedded_r3(train, domain_max)
                assert np.max(np.abs(scores[name] - embedded.score(test, ey, jac))) < 1e-10
        for i, r in enumerate(test):
            predictions.append({'index': eval_idx[kept[i]], 'speaker': r['speaker'], 'vowel': r['vowel'], 'fold': outer, 'form': r['form'], 'clip': r['clip'], **{m: float(scores[m][i]) for m in MODELS}, **({'true_' + m: float(true_scores[m][i]) for m in MODELS} if truth is not None else {})})
        audit.append({'fold': outer, 'training_rows': len(train), 'evaluation_rows': len(test), 'training_forms': len({r['form'] for r in train}), 'evaluation_forms': len({r['form'] for r in test}), 'normalizers': len(norm)})
    if len({p['index'] for p in predictions}) != len(predictions):
        raise AssertionError('Pontuacao externa duplicada')
    return (predictions, {'folds': audit, 'lexicon': lex[2]})

def decision(predictions, method='speaker_form'):
    if method not in ('speaker_t', 'speaker_form'):
        raise ValueError('Estimador de incerteza desconhecido')
    if method == 'speaker_form':
        owners = defaultdict(set)
        for p in predictions:
            owners[p['clip']].add(p['speaker'])
        if any((len(x) != 1 for x in owners.values())):
            raise ValueError('Recorte nao aninhado em falante; candidato de dois agrupamentos inaplicavel')

    def summary(vowel=None, baseline='R0'):
        per = defaultdict(list)
        subset = [p for p in predictions if vowel is None or p['vowel'] == vowel]
        for p in subset:
            per[p['speaker']].append(p['R2'] - p[baseline])
        vals = np.array([np.mean(x) for x in per.values()])
        n = len(vals)
        if n < 20:
            return {'speakers': n, 'status': 'INSUFICIENTE'}
        mean = float(vals.mean())
        se = float(vals.std(ddof=1) / np.sqrt(n))
        df = n - 1
        components = {}
        if method == 'speaker_form':
            aggregates = [defaultdict(float) for _ in range(3)]
            for p in subset:
                u = (p['R2'] - p[baseline] - mean) / (n * len(per[p['speaker']]))
                for group, key in zip(aggregates, (p['speaker'], p['form'], (p['speaker'], p['form']))):
                    group[key] += u
            counts = [len(group) for group in aggregates]
            if min(counts) < 2:
                return {'speakers': n, 'status': 'INSUFICIENTE'}
            vs, vf, vsf = [float(sum((u * u for u in group.values())) * len(group) / (len(group) - 1)) for group in aggregates]
            variance = max(vs, vf, vs + vf - vsf, 0.0)
            se = math.sqrt(variance)
            df = min(counts[0], counts[1]) - 1
            components = dict(speaker_variance=vs, form_variance=vf, cell_variance=vsf, chosen_variance=variance, forms=counts[1], df=df)
        return {'speakers': n, 'mean': mean, 'lower': mean - float(t.ppf(1 - 0.05 / 8, df)) * se, 'status': 'CALCULADO', **components}
    result = {'global': summary(), 'incremental': summary(baseline='R1'), 'flexible_noninferiority': summary(baseline='R3'), **{v: summary(v) for v in VOWELS}}
    valid = all((r['status'] == 'CALCULADO' for r in result.values()))
    result['positive'] = bool(valid and result['global']['lower'] > 0.01 and (result['incremental']['lower'] > 0.01) and (result['flexible_noninferiority']['lower'] > -0.01) and all((result[v]['lower'] > -0.01 for v in VOWELS)))
    result['scope'] = 'CANDIDATE_RULE_REQUIRES_END_TO_END_CALIBRATION'
    result['uncertainty_method'] = method
    return result

def true_gains(predictions):
    result = {}
    for key, baseline, vowel in [('global', 'R0', None), ('incremental', 'R1', None), ('flexible_noninferiority', 'R3', None)] + [(v, 'R0', v) for v in VOWELS]:
        groups = defaultdict(list)
        for p in predictions:
            if vowel is None or p['vowel'] == vowel:
                groups[p['speaker']].append(p['true_R2'] - p['true_' + baseline])
        result[key] = float(np.mean([np.mean(x) for x in groups.values()]))
    return result
