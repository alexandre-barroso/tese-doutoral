import csv
from fractions import Fraction as F
import importlib.util
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
STATE = HERE / 'dados'
data_spec = importlib.util.spec_from_file_location('c7_csv', HERE.parent / 'dados/csv_tree.py')
data = importlib.util.module_from_spec(data_spec)
data_spec.loader.exec_module(data)
spec = importlib.util.spec_from_file_location('verify_math', HERE / 'focal_math.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

def decode(q):
    return ([[F(x) for x in r] for r in q[0]], [F(x) for x in q[1]], F(q[2]))

def argmin(q):
    h, g, c = q
    if len(g) == 1:
        return [g[0] / h[0][0]]
    a, b, d = (h[0][0], h[0][1], h[1][1])
    det = a * d - b * b
    if a <= 0 or det <= 0:
        raise ValueError('Caso de certificado diferente do contrato verificador')
    return [(d * g[0] - b * g[1]) / det, (a * g[1] - b * g[0]) / det]

def direct_mse(rows, u, center, variance):
    total = sum((F(float(r['weight'])) for r in rows))
    value = F(0)
    for r in rows:
        zs, zg = (F(float(r['z_s'])), F(float(r['z_g'])))
        focal = u[0] * (zg - center) if len(u) == 1 else u[0] * (zs - center) + u[1] * (zg - zs)
        error = F(float(r['target'])) - F(float(r['base_mean_rel_reproduced'])) - focal
        value += F(float(r['weight'])) / total * error ** 2 / (2 * variance)
    return value

def main():
    statpath = HERE / 'dados/estatisticas_focais.csv'
    resultpath = HERE / 'dados/certificado_focal.csv'
    stats = data.load(statpath)
    result = data.load(resultpath)
    loglo, loghi = m.log_normalizer_bounds(F(stats['variance']))
    if [str(loglo), str(loghi)] != stats['log_normalizer_bounds']:
        raise ValueError('Intervalo logaritmico divergente')
    with (STATE / 'base_avaliacao.csv').open(newline='') as f:
        rows = list(csv.DictReader(f, delimiter=','))
    verified = {}
    table = stats['reference_tableau']
    for name, s in stats['sections'].items():
        q = [decode(x) for x in s['lower']]
        answer = result['sections'][name]
        multipliers = [F(x) for x in answer['lambda_CD']]
        yes, bound = m.certificate(q[:2], multipliers)
        if not yes or bound != F(answer['lower_bound']):
            raise ValueError('Certificado invalido')
        if multipliers != [F(0), F(1)]:
            raise ValueError('Certificado exige outro relato')
        mse = [decode(x) for x in s['mse']]
        u = argmin(mse[1])
        scores = {}
        for i, group in enumerate(('C', 'D')):
            direct = direct_mse([r for r in rows if r['group'] == group], u, F(stats['center']), F(stats['variance']))
            if direct != m.value(mse[i], u):
                raise ValueError('Soma direta nao coincide com quadratica')
            scores[group] = (-loghi - direct, -loglo - direct)
        scores['balanced'] = tuple(((scores['C'][i] + scores['D'][i]) / 2 for i in range(2)))
        obligations = {}
        for key, base, group, margin in (('rel_seq_D', 'sequential', 'D', F(1, 100)), ('rel_seq_C', 'sequential', 'C', F(-1, 100)), ('rel_base', 'base', 'balanced', F(1, 100)), ('rel_joint_C', 'joint', 'C', F(-1, 100)), ('rel_joint_D', 'joint', 'D', F(-1, 100))):
            ref = F(str(table[base][group]))
            lo, hi = (x - ref for x in scores[group])
            status = 'PASS_AT_D_OPTIMUM' if lo > margin else 'FAIL_AT_D_OPTIMUM' if hi <= margin else 'UNRESOLVED'
            obligations[key] = dict(lower=str(lo), upper=str(hi), margin=str(margin), status=status)
        conservative = F(bound.numerator * 10 ** 9 // bound.denominator, 10 ** 9)
        assert conservative > 0 and bound >= conservative
        h, g, c = q[1]
        residual = [sum((h[i][j] * u[j] for j in range(len(u)))) - g[i] for i in range(len(u))]
        if any(residual):
            raise ValueError('Ponto nao completa quadrado exatamente')
        verified[name] = dict(status='EXACT_CERTIFICATE_D_ALONE_INFEASIBLE', certificate_lambda=multipliers, positive_lower_bound=bound, conservative_positive_lower_bound=conservative, d_optimum=u, score_bounds=scores, obligations_at_D_optimum=obligations, individual_sum_equals_quadratic_exactly=True)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['section', 'status', 'positive_lower_bound', 'conservative_lower_bound'])
    for name, row in verified.items():
        writer.writerow([name, row['status'], str(row['positive_lower_bound']), str(row['conservative_positive_lower_bound'])])
if __name__ == '__main__':
    main()
