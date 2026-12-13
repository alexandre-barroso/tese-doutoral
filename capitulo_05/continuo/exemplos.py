from fractions import Fraction as Q
import json
out = []

def check(name, actual, expected):
    if actual != expected:
        raise ValueError((name, actual, expected))
    out.append(dict(conta=name, obtido=str(actual), esperado=str(expected), status='PASS'))
check('dois seguidores', 5 * Q(1, 5) ** 2 + 5 * Q(1, 10) ** 2 + Q(4, 5) + Q(7, 10), Q(7, 4))
check('completamento dois seguidores', [Q(7, 4) + 5 * Q(1, 5) ** 2 + 5 * Q(1, 10) ** 2, -10 * Q(1, 5), -10 * Q(1, 10), Q(5), Q(5)], [Q(2), Q(-2), Q(-1), Q(5), Q(5)])
check('completamento um seguidor', [5 * Q(9, 10) ** 2 + Q(19, 20), -10 * Q(9, 10), Q(5)], [Q(5), Q(-9), Q(5)])
check('somas livres inscritas', [sum((Q(j, 10) for j in range(1, k + 1))) for k in range(1, 5)], [Q(1, 10), Q(3, 10), Q(6, 10), Q(1)])
d = [Q(2, 5), Q(3, 10), Q(1, 5), Q(1, 10)]
check('atividades por subtração', [1 - sum(d[:i]) for i in range(5)], [Q(1), Q(3, 5), Q(3, 10), Q(1, 10), Q(0)])
profiles = [[Q(0)] * 5, [Q(1), Q(3, 5), Q(3, 10), Q(1, 10), Q(0)], [Q(1), Q(3, 5), Q(3, 10), Q(1, 10), Q(1, 10)]]
rows = []
for x in profiles:
    cat = min(x[0], 1 - x[0])
    ident = abs(Q(4, 5) - x[0])
    h = sum((max(x[i - 1] - x[i], Q(0)) ** 2 for i in range(1, 5)))
    m = sum(x)
    rows.append([cat, ident, h, m, 30 * cat + 10 * ident + 5 * h + m])
check('tableau três linhas', rows, [[Q(0), Q(4, 5), Q(0), Q(0), Q(8)], [Q(0), Q(1, 5), Q(3, 10), Q(2), Q(11, 2)], [Q(0), Q(1, 5), Q(29, 100), Q(21, 10), Q(111, 20)]])
check('economia H e gasto M', [5 * (rows[2][2] - rows[1][2]), rows[2][3] - rows[1][3], rows[2][4] - rows[1][4]], [Q(-1, 20), Q(1, 10), Q(1, 20)])
u = Q(27, 40)
check('empate dos ramos', 10 * u, 10 * (1 - u) + Q(7, 2))
check('comparação em duas entradas', [10 * u > 10 * (1 - u) + Q(7, 2) for u in [Q(4, 5), Q(1)]], [True, True])
tv = (abs(Q(7, 10) - Q(4, 10)) + abs(Q(3, 10) - Q(6, 10))) / 2
check('TV binária', tv, Q(3, 10))
check('acerto equiprovável', (1 + tv) / 2, Q(13, 20))
bounds = [Q(1, 2) * Q(1, 2) ** i for i in range(4)]
check('tetos ilustrativos', bounds, [Q(1, 2), Q(1, 4), Q(1, 8), Q(1, 16)])
check('condição necessária, sem suficiência', [v >= 2 * Q(1, 16) for v in bounds], [True, True, True, False])
print(json.dumps(dict(status='PASS', contas=out, quantidade=len(out), limite='Substituições e identidades polinomiais declaradas; não otimização global, classificação de mínimos locais, integração ou prova de contração.'), ensure_ascii=False, indent=2))
