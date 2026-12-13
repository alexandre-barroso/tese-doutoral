import importlib.util
import json
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('d447_h_test', HERE / 'modelo_h.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

def fixture():
    rows = []
    for speaker in range(8):
        for recording in range(4):
            for word in range(12):
                group = 'C' if word % 2 == 0 else 'D'
                zs = 7 + 0.3 * np.sin(word + 3 * recording + speaker)
                zg = zs if group == 'C' else 7 + 0.3 * np.cos(word - 2 * recording + speaker)
                row = {field: 'fixed' for field in m.CATEGORIES}
                row.update({field: float(word % 3) for field in m.CONTINUOUS})
                row.update(speaker=str(speaker), recording=f'p{speaker}r{recording}', group=group, relation='amod' if word % 3 == 0 else 'nmod', z_s=zs, z_g=zg)
                rows.append(row)
    return rows

def main():
    rows = fixture()
    w = m.weights(rows)
    assert abs(w.sum() - 1) < 1e-12
    assert abs(sum((x for x, r in zip(w, rows) if r['group'] == 'C')) - 0.5) < 1e-12
    joint = m.Reader(rows, np.array([0.2 + 0.8 * r['z_s'] + 0.3 * (r['z_g'] - r['z_s']) for r in rows]), 'joint')
    np.testing.assert_allclose(joint.mean(rows), joint.mean(rows, compiled=True), atol=1e-12)
    assert abs(joint.a - 0.8) < 1e-05 and abs(joint.b - 0.3) < 1e-05
    c = [r for r in rows if r['group'] == 'C']
    before = joint.mean(c)
    old_b = joint.b
    joint.b += 5
    np.testing.assert_array_equal(before, joint.mean(c))
    joint.b = old_b
    for name in ('sequential', 'relational'):
        r = m.Reader(rows, np.array([0.4 + 0.5 * x['z_s' if name == 'sequential' else 'z_g'] for x in rows]), name)
        assert r.b == (0.0 if name == 'sequential' else r.a)
    row = next((r for r in rows if r['group'] == 'D'))
    mu = np.array([7.3, 7.1, 7.4])
    factor = np.array([[0.2, 0, 0], [0.1, 0.3, 0], [0, 0.05, 0.4]])
    nodes, qw = np.polynomial.legendre.leggauss(3)
    samples = []
    qweights = []
    for i, x in enumerate(nodes):
        for j, y in enumerate(nodes):
            for k, z in enumerate(nodes):
                samples.append(mu + factor @ (np.sqrt(3) * np.array([x, y, z])))
                qweights.append(qw[i] * qw[j] * qw[k] / 8)
    samples = np.array(samples)
    toy = [dict(row, z_s=x[1], z_g=x[2]) for x in samples]
    numeric = float(np.dot(qweights, joint.score(toy, samples[:, 0])))
    analytic = joint.expected_joint_score([row], mu[None, :], (factor @ factor.T)[None, :, :])[0]
    assert abs(numeric - analytic) < 1e-09
    try:
        m.pitches([dict(rows[0], z_g=rows[0]['z_g'] + 0.001)])
    except ValueError:
        pass
    else:
        raise AssertionError('C permitiu duas medidas distintas')
    try:
        m.weights([r for r in rows if r['group'] == 'C'])
    except ValueError:
        pass
    else:
        raise AssertionError('Massa do grupo ausente redistribuida')
    train = [r for r in rows if r['recording'].endswith(('r0', 'r1', 'r2'))]
    test = [r for r in rows if r['recording'].endswith('r3')]
    ty = np.array([0.5 + 0.5 * r['z_g'] for r in train])
    ey = np.array([0.5 + 0.5 * r['z_g'] for r in test])
    predictions, fits = m.evaluate(train, ty, test, ey, truth=(ey, np.full(len(ey), 0.01)))
    assert all((np.isfinite(v) for p in predictions for k, v in p.items() if k in m.MODELS))
    profile = m.profile(predictions)
    assert len([k for k in profile if k.startswith('rel_')]) == 5
    try:
        m.evaluate(train, ty, [dict(test[0], recording=train[0]['recording'])], ey[:1])
    except ValueError:
        pass
    else:
        raise AssertionError('Gravacao partilhada com teste')
    out = dict(status='PASS_H1_SYNTHETIC_ONLY', checks=['hierarchical_weights', 'half_mass_each_group', 'joint_known_parameters', 'compiled_identity', 'C_insensitive_b_fixed_beta_a', 'restricted_embeddings', 'one_measure_C', 'missing_group_blocks', 'held_recordings_known_people', 'five_finite_obligations', 'shared_recording_rejected', 'joint_Y_pistas_moments_exact_quadrature'])
    print(json.dumps(out, indent=2))
if __name__ == '__main__':
    main()
