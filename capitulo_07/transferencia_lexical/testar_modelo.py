import importlib.util
from pathlib import Path
import numpy as np
spec = importlib.util.spec_from_file_location('modelo', Path(__file__).with_name('modelo.py'))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

def generated(seed=447, speakers=24, forms=30, world='null', amplitude=0.0, with_truth=False):
    rng = np.random.default_rng(seed)
    rows = {'A': [], 'B': []}
    ys = {'A': [], 'B': []}
    offsets = np.array([[15 * np.sin(i), 25 * np.cos(i)] for i in range(speakers)])
    means_b, covs_b = ([], [])
    for source in rows:
        clustered = world == 'clustered'
        speaker_sd = np.array([8.0, 12.0]) if clustered else np.zeros(2)
        form_sd = np.array([10.0, 15.0]) if clustered else np.zeros(2)
        speaker_noise = rng.uniform(-np.sqrt(3), np.sqrt(3), (speakers, 2)) * speaker_sd
        form_noise = rng.uniform(-np.sqrt(3), np.sqrt(3), (forms, 2)) * form_sd
        for si in range(speakers):
            for fi in range(forms):
                true_l = fi % 2 + 1
                vote_l = 3 - true_l if world == 'label_noise' and rng.random() < 0.15 else true_l
                clip = f'{source}-clip-{si}-{fi}'
                for j in (1, 2):
                    vi = (fi + j) % 5
                    vowel = m.VOWELS[vi]
                    s = int(j == true_l)
                    logdur = -2.4 + 0.2 * s + rng.uniform(-np.sqrt(3) * 0.25, np.sqrt(3) * 0.25)
                    rate = float(np.exp(1.4 + rng.uniform(-np.sqrt(3) * 0.1, np.sqrt(3) * 0.1)))
                    r = dict(source=source, speaker=f's{si}', form=f'f{fi}', clip=clip, word='1', vowel=vowel, j=j, nv=2, stress_index=vote_l if source == 'A' else 'DO_NOT_USE', complete=True, gender='F', ceiling=5200, duration=float(np.exp(logdur)), rate=rate, prev='p' if fi % 2 else 't', next='n', position='demais', upos='NOUN', cls='conteudo', deprel='dep', head='nao')
                    mean = np.array([400 + vi * 65, 1250 + vi * 150], float) + offsets[si]
                    mean += [35 * (logdur + 2.4), -40 * (logdur + 2.4)]
                    if world == 'duration_only':
                        mean += [(vi + 1) * 80 * (logdur + 2.4) ** 2, -vi * 30 * (logdur + 2.4) ** 2]
                    if world == 'lexical_only':
                        mean += [30 * (true_l - 1.5), 25 * (true_l - 1.5)]
                    if world in ('prosody', 'label_noise', 'clustered', 'negative_vowel'):
                        signal = amplitude * (s - 0.5) * (1 + 0.15 * np.sin(si))
                        if world == 'negative_vowel' and vowel == 'u':
                            signal = 0
                        mean += [signal, 0]
                    if world == 'clustered':
                        mean += [10 * np.sin(fi), 15 * np.cos(fi)]
                    sd = np.array([25.0, 45.0])
                    y = mean + rng.uniform(-np.sqrt(3), np.sqrt(3), 2) * sd + speaker_noise[si] + form_noise[fi]
                    if np.any(y <= 0):
                        raise ValueError('Gerador fora do dominio positivo; nao truncar silenciosamente')
                    rows[source].append(r)
                    ys[source].append(y)
                    if source == 'B':
                        means_b.append(mean.copy())
                        covs_b.append(np.diag(sd ** 2 + speaker_sd ** 2 + form_sd ** 2))
    data = (rows['A'], np.array(ys['A']), rows['B'], np.array(ys['B']))
    return (*data, (np.array(means_b), np.array(covs_b))) if with_truth else data

def controls():
    r = dict(source='A', speaker='one', form='f', clip='c', word='w', stress_index=1, nv=2, complete=True)
    lex = m.lexicon([dict(r) for _ in range(8)])
    assert lex[2]['word_votes'] == 1
    assert m.label(dict(form='f', speaker='other', nv=2), lex) is None
    words = [dict(r, word=str(i)) for i in range(6)]
    lex = m.lexicon(words)
    assert m.label(dict(form='f', speaker='one', nv=2), lex) is None
    assert m.label(dict(form='f', speaker='other', nv=2), lex) == 1
    assert m.label(dict(form='f', speaker='other', nv=0), lex) is None
    conflict = words + [dict(words[0], stress_index=2)]
    assert m.lexicon(conflict)[2]['rejected_words'] == 1
    try:
        m.lexicon([dict(r, source='B')])
    except ValueError:
        pass
    else:
        raise AssertionError('B entrou no lexico')
    p = [dict(speaker=str(s), form=str(s), clip=str(s), vowel=v, R0=-1.0, R1=-0.9, R2=-0.9, R3=-0.9) for s in range(24) for v in m.VOWELS]
    assert not m.decision(p)['positive']
    for item in p:
        item['R1'] = -0.97
        item['R2'] = -0.9
        item['R3'] = -0.9
    assert m.decision(p)['positive']
    for item in p:
        if item['vowel'] == 'u':
            item['R2'] = -1.2
    assert not m.decision(p)['positive']
    a, ay, b, by = generated()
    outer = m.fold(b[0]['form'])
    ix = [i for i, row in enumerate(a) if m.fold(row['form']) != outer]
    norm = m.normalizers([a[i] for i in ix], ay[ix])
    changed = ay.copy()
    for i, row in enumerate(a):
        if m.fold(row['form']) == outer:
            changed[i] += 10000
    norm2 = m.normalizers([a[i] for i in ix], changed[ix])
    assert norm.keys() == norm2.keys()
    assert all((np.array_equal(norm[s][0], norm2[s][0]) and np.array_equal(norm[s][1], norm2[s][1]) for s in norm))
    a, ay, b, by, truth = generated(with_truth=True)
    pred, audit = m.evaluate(a, ay, b, by, truth=truth)
    assert len(pred) == len(b) and len(audit['folds']) == 5
    assert all((x['training_rows'] > 0 and x['evaluation_rows'] > 0 for x in audit['folds']))
    assert all(np.isfinite(list(m.true_gains(pred).values())))
    row = dict(b[0], lexical_position=1, s=int(b[0]['j'] == 1))
    train = [dict(x, lexical_position=1, s=int(x['j'] == 1)) for x in a]
    reader = m.Reader(train, ay, 'R2', 2)
    reference = m.Reader(train, ay, 'R2', 2, reference_lsmr=True)
    np.testing.assert_allclose(reader.score(train, ay, np.zeros(len(train))), reference.score(train, ay, np.zeros(len(train))), atol=1e-05, rtol=1e-06)
    nodes, weights = np.polynomial.legendre.leggauss(3)
    draws = np.array([truth[0][0] + np.sqrt(3) * np.array([25 * x, 45 * y]) for x in nodes for y in nodes])
    quadrature = np.dot(np.outer(weights, weights).ravel() / 4, reader.score([row] * 9, draws, np.zeros(9)))
    analytic = reader.expected_score([row], truth[0][:1], truth[1][:1], np.zeros(1))[0]
    assert abs(quadrature - analytic) < 1e-08
    cache = {}
    cached, _ = m.evaluate(a, ay, b, by, truth=truth, design_cache=cache)
    cached_again, _ = m.evaluate(a, ay, b, by, truth=truth, design_cache=cache)
    assert len(cache) == 20 and cached == cached_again
    for p, q in zip(pred, cached, strict=True):
        assert all((abs(p[name] - q[name]) < 1e-10 for name in m.MODELS))
    assert set(m.terms(row, 'R1')).issubset(m.terms(row, 'R2'))
    assert all((key[0] != 'prosody' for key in m.terms(dict(row, s=0), 'R2')))
    crossed = [dict(speaker=str(s), form=str(f), clip=str(s), vowel=v, R0=0.0, R1=0.0, R2=0.1 + 0.04 * np.sin(f), R3=0.0) for s in range(24) for f in range(10) for v in m.VOWELS]
    two = m.decision(crossed)
    one = m.decision(crossed, method='speaker_t')
    assert two['global']['lower'] < one['global']['lower'] - 0.01
    assert two['global']['chosen_variance'] >= two['global']['form_variance']
    try:
        m.decision(crossed + [dict(crossed[0], speaker='other')])
    except ValueError:
        pass
    else:
        raise AssertionError('Clip cruzado foi tratado como aninhado')
    return {'status': 'PASS_FUNCTIONAL_NOT_CALIBRATION', 'synthetic_predictions': len(pred), 'checks': ['unique_word_votes', 'speaker_exclusion', 'conflicting_word', 'A_only_lexicon', 'incremental_obligation', 'five_vowel_noninferiority', 'receiver_coordinate_domain', 'no_held_form_normalization', 'five_outer_folds', 'compiled_identity', 'embedded_R2_in_R3', 'conditional_truth_weighting', 'expected_logscore_exact_quadrature', 'ridge_direct_vs_lsmr', 'cache_identity_20_designs', 'literal_R1_preserved', 'shared_form_uncertainty_not_iid_speakers', 'clip_nesting_required']}
if __name__ == '__main__':
    print(controls())
