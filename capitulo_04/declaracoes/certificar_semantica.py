from fractions import Fraction as Q
import importlib.util
from itertools import product
import json
from pathlib import Path


spec = importlib.util.spec_from_file_location("semantica_finita", Path(__file__).with_name("semantica_finita.py"))
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)
checks = []


def check(label, condition):
    if not condition:
        raise ValueError(label)
    checks.append({"label": label, "status": "PASS", "kind": "certificado finito exato"})


for a, c in product(s.TRUTH_VALUES, repeat=2):
    current, defined, satisfied, pressure, marked = s.indicators(a, c)
    check("indicadores/" + str((a, c)), current == int(a == s.TRUE) and defined == int(c != s.UNDEFINED) and satisfied == int(c == s.TRUE) and pressure == int(c == s.FALSE) and marked == int(a == s.TRUE and c == s.FALSE))
for old, act, pressure in product((0, 1), repeat=3):
    actual = s.contribution(8, Q(1, 8), old, act, pressure)
    expected = (8 if old else (1 if act else 0)) * pressure
    check("tab:construcao-celulas/" + str((old, act, pressure)), actual == expected)
check("lambda-um-nao-e-corrente", s.contribution(8, 1, 1, 0, 1) == 8)
check("heranca/origem-vazia", s.inheritance([], ["a", "b"]) == (0, 0, 0))
check("heranca/mista", s.inheritance(["a", "c"], ["a", "b"]) == (1, 0, 0))
check("heranca/duas-marcadas", s.inheritance(["a", "b"], ["a", "b"]) == (1, 1, 0))
check("saturacao/exemplo", 3 * 2 == 6 and 3 + 1 == 4 and 3 * min(2, 1) == 3 and 3 * min(1, 1) + 1 == 4)
check("transporte/bijeccao", s.transport_bijective({"a": 1, "b": 1, "c": 3}, {"a": "x", "b": "y", "c": "z"}, {"x": 1, "y": 1, "z": 3}) == {"x", "y"})
left, right = {0: Q(0), 1: Q(1)}, {0: Q(0), 1: Q(2)}
costs = {(a, b): left[a] + right[b] for a, b in product(left, right)}
check("composicao/produto-2x2", s.minimizers(costs) == set(product(s.minimizers(left), s.minimizers(right))))
states = [(0, 0), (0, 1), (1, 0), (1, 1)]
reduction = lambda state: state[0]
check("consulta/fatoracao-finita", s.factor_query(states, reduction, reduction) == {0: 0, 1: 1})
check("consulta/contraexemplo", s.factor_query(states, reduction, lambda state: state[1]) is None)
check("operacao/aplicabilidade-nao-conservada", s.factor_partial_operation(states, reduction, lambda state: None if state[1] else state) is None)
check("operacao/imagem-nao-conservada", s.factor_partial_operation(states, reduction, lambda state: (state[1], state[0])) is None)
print(json.dumps({"status": "PASS", "count": len(checks), "checks": checks, "limits": "Tabelas logicas e instancias finitas construidas. Nao prova fatoracao para dominios arbitrarios, invariancia por todas as operacoes, produtividade, complexidade ou adequacao linguistica."}, ensure_ascii=False, indent=2))
