import importlib.util
from pathlib import Path

_csv_spec = importlib.util.spec_from_file_location("csv_tree", Path(__file__).with_name("csv_tree.py"))
_csv_module = importlib.util.module_from_spec(_csv_spec)
_csv_spec.loader.exec_module(_csv_module)
load = _csv_module.load
                                                                                        

                          
                                                                       
   
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent / 'dados'
FILES = {
    'states': 'gua_fibras/candidatos.csv',
    'fibers': 'gua_recuperacao/compilacao15/fibras_compiladas.csv',
    'groups': 'gua_recuperacao/compilacao15/grupos.csv',
    'rows': 'gua_recuperacao/construcao14/linhas14.csv',
    'formal': 'gua_recuperacao/construcao14/certificado_formal.csv',
    'zero': 'gua_recuperacao/construcao14/tipos_e_zero.csv',
}
W = ['MAX', 'IDENT_ATR', 'IDENT_QUAL', 'IDENT_NUC', 'H', 'A', 'GL', 'D', 'INITIAL_FEATURE']
J = [1, 2, 3, 4, 5, 6, 8]
H = [f'h{i}' for i in range(1, 7)]


def require(condition, description):
    if not condition:
        raise ValueError(description)


def vector(values):
    return [Q(x) for x in values]


def indexed(items, key):
    result = {x[key]: x for x in items}
    require(len(result) == len(items), f'identificadores repetidos: {key}')
    return result


def check(data):
    states = indexed(data['states'], 'index')
    fibers = indexed(data['fibers'], 'surface')
    rows = indexed(data['rows']['rows'], 'surface')
    groups = indexed(data['groups'], 'id')
    certificates = indexed(data['formal']['surface_certificates'], 'surface')
    require(len(states) == 169 and len(fibers) == 157, 'cardinalidades')
    require(set(states) == set(range(169)), 'IDs originais')
    require(set(rows) == set(fibers) == set(certificates), 'superfícies')
    require(set(groups) == set(range(6)), 'seis grupos declarados')
    require(data['rows']['columns'] == ['t_star'] + [W[j] for j in J] + H, 'ordem das 14 colunas')
    formal = data['formal']
    require(formal['formal_variables'] == W + H + ['c'], 'variáveis formais')
    t = [Q(0)] * 16
    t[0], t[7], t[9], t[15] = Q(1), Q(-1, 2), Q(1), Q(1)
    common = [Q(0)] * 16
    common[7], common[9] = Q(-1), Q(2)
    common[10:15] = [Q(1)] * 5
    require(vector(formal['translation_t_star']) == t, 'tradução t*')
    require(vector(formal['common_cost_difference']) == common, 'fator de custo')
    require(vector(formal['mass_factor_exponent']) == [-v for v in common], 'sinal do fator de massa')
    require(formal['c_definition'] == 'log(2)', 'constante c')
    require(formal['origin'] == ['log(2)'] + ['0'] * 13, 'origem da tradução')
    require(vector(groups[0]['delta']) == [Q(0)] * 7 + [Q(1, 2)] * 2, 'grupo h1')
    for i, group in groups.items():
        require(group['label'] == H[i] and len(group['delta']) == 9, 'nome/dimensão do grupo')
        require(any(vector(group['delta'])), 'grupo não nulo')
    for state in states.values():
        v = vector(state['vector'])
        require(len(v) == 9 and all(x >= 0 for x in v), 'vetor original')
        require(v == [Q(state['old_new'][w][0]) + Q(state['old_new'][w][1], 8) for w in W], 'old+new/8')
        require(state['subject_old_new'] == state['old_new'], 'ponte por sujeito declarada')
    covered, types, bases, probabilities = [], Counter(), Counter(), {}
    assigned = {g: [] for g in groups}
    for surface, fiber in fibers.items():
        row, cert = rows[surface], certificates[surface]
        ids = fiber['members']
        require(len(ids) in (1, 2) and len(set(ids)) == len(ids), f'membros: {surface}')
        require(all(i in states for i in ids), 'membro desconhecido')
        covered.extend(ids)
        vs = [vector(states[i]['vector']) for i in ids]
        require(all(states[i]['surface'] == surface for i in ids), 'observador superficial')
        require(fiber['states'] == [states[i]['state'] for i in ids] == row['states'], 'estados')
        require(vector_rows(fiber['vectors']) == vs, 'cópia dos vetores')
        m = [sum(v[j] for v in vs) / len(ids) for j in range(9)]
        require(m == vector(fiber['mean']) == vector(row['mean']), 'média declarada')
        inc = vector(fiber['incidence'])
        require(len(inc) == 6 and all(v in (0, 1) for v in inc), 'incidência binária')
        require(inc == vector(row['incidence']), 'incidência copiada')
        if len(ids) == 2:
            g = fiber['group']
            require(g in groups and inc == [Q(i == g) for i in range(6)], 'grupo/incidência')
            delta = [(vs[0][j] - vs[1][j]) / 2 for j in range(9)]
            declared = vector(groups[g]['delta'])
            require(delta == declared or delta == [-v for v in declared], 'semidiferença até sinal')
            require(vector(fiber['delta']) == delta, 'semidiferença registrada')
            assigned[g].append(surface)
        else:
            require(fiber['group'] is None and inc == [0] * 6, 'fibra unitária')
        k = m[0]
        require(k in (0, 1, 2) and m[7] == 1 - k / 2, 'tipagem k/m_D')
        require((k == 1) == (len(ids) == 2), 'multiplicidade/tipo')
        require(row['members'] == ids and row['k'] == k and Q(row['mean_D']) == m[7], 'campos de tipagem')
        nu = len(ids)
        require(row['nu'] == fiber['base'] == nu, 'base de partida')
        expected_line = [k] + [m[j] for j in J] + [2 - k - inc[0]] + [1 - x for x in inc[1:]]
        line = vector(row['line'])
        require(len(line) == 14 and line == expected_line and all(x >= 0 for x in line), 'linha14')
        beta = Q(row['beta'])
        require(beta == nu * 2 ** int(k) and beta in (1, 4), 'base beta')
        e0 = m + [-x for x in inc] + [Q(0)]
        expanded = [k * x for x in t]
        for column, j in enumerate(J, 1):
            expanded[j] += line[column]
        for g in range(6):
            expanded[9 + g] += line[8 + g]
        difference = [x - y for x, y in zip(expanded, e0)]
        after = difference.copy()
        after[15] -= k
        require(after == common, 'identidade formal comum')
        expected = {'original_exponent': e0, 'expanded_exponent': expanded,
                    'difference_before_base': difference, 'difference_after_base': after,
                    'residual': [Q(0)] * 16}
        for field, value in expected.items():
            require(vector(cert[field]) == value, f'certificado: {field}')
        require(Q(cert['log_base_ratio_coefficient_c']) == k, 'log beta/nu')
        require(Q(cert['mass_at_zero']) == beta / 2 ** int(k) == nu, 'massa na origem')
        types[str(int(k))] += 1
        bases[str(beta)] += 1
        probabilities[surface] = str(Q(nu, 169))
    require(sorted(covered) == list(range(169)), 'partição cobre cada estado uma vez')
    for g in groups:
        require(sorted(assigned[g]) == sorted(groups[g]['surfaces']), 'superfícies do grupo')
    require(dict(types) == {'0': 144, '1': 12, '2': 1}, 'partição tipada')
    zero = data['zero']
    require(zero['types'] == dict(types) and zero['bases'] == dict(bases), 'tipos/bases na origem')
    require(Q(zero['normalizer_at_zero']) == sum(len(f['members']) for f in fibers.values()) == 169, 'Z na origem')
    require(zero['probabilities_at_zero'] == probabilities, 'probabilidades na origem')
    require(zero['translation_fixes_zero'] is False, 'Psi não fixa zero')
    return {'states': 169, 'fibers': 157, 'coordinates': 14, 'formal_identities': 157,
            'types': dict(types), 'bases': dict(bases), 'normalizer_at_zero': 169}


def vector_rows(rows):
    return [vector(row) for row in rows]




def main():
    data = {key: load(ROOT / rel) for key, rel in FILES.items()}
    result = check(data)
    negatives = []
    for field, expected_error in [('line', 'linha14'), ('beta', 'base beta')]:
        broken = deepcopy(data)
        row = broken['rows']['rows'][0]
        if field == 'line':
            row['line'][0] = str(Q(row['line'][0]) + 1)
        else:
            row['beta'] = str(Q(row['beta']) + 1)
        try:
            check(broken)
        except ValueError as error:
            require(str(error) == expected_error, 'teste negativo falhou por causa inesperada')
            negatives.append({'field': field, 'rejected': str(error)})
        else:
            raise ValueError('corrupção não detectada')
    print(json.dumps({'status': 'PASS', 'checked': result, 'negative_tests': negatives,
                      
                      'limits': 'Certificado finito, não geração, posto, integração, demonstração de logcosh ou validação empírica. Igualdade global depende da prova no domínio imagem.'},
                     ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
