import importlib.util
from pathlib import Path

_csv_spec = importlib.util.spec_from_file_location("csv_tree", Path(__file__).with_name("csv_tree.py"))
_csv_module = importlib.util.module_from_spec(_csv_spec)
_csv_spec.loader.exec_module(_csv_module)
load = _csv_module.load
from fractions import Fraction as Q
import importlib.util
import json
from pathlib import Path


spec = importlib.util.spec_from_file_location("algebra_exata", Path(__file__).with_name("algebra_exata.py"))
a = importlib.util.module_from_spec(spec)
spec.loader.exec_module(a)
root = Path(__file__).resolve().parent / "dados/gua_fibras"
names = ["matriz.csv", "fatoracao.csv", "menor_posto_total.csv"]
data, factor, minor = [load(root / n) for n in names]
matrix = a.matrix(data["matrix"])
left, right = a.matrix(factor["B"]), a.matrix(factor["R"])
a.require(len(matrix) == len(data["rows"]) == 156 and len(matrix[0]) == len(data["columns"]) == 54, "dimensao da matriz")
a.require(len(set(data["rows"])) == 156, "identificadores de linha")
a.require(len(left) == 156 and len(left[0]) == len(right) == 14 and len(right[0]) == 54, "dimensao da fatoracao")
a.require(a.multiply(left, right) == matrix, "fatoracao racional")
rows, cols = minor["row_indices"], minor["column_indices"]
a.require(len(set(rows)) == len(set(cols)) == minor["size"] == 14, "indices do menor")
selected = [[matrix[i][j] for j in cols] for i in rows]
a.require(selected == a.matrix(minor["rational_matrix"]), "menor ligado a matriz")
det = a.determinant(selected)
a.require(det == Q(minor["determinant"]) == Q(1, 134217728), "determinante racional")
denominators = list(map(Q, minor["row_denominators"]))
integer = [[x * d for x in row] for row, d in zip(selected, denominators)]
a.require(integer == a.matrix(minor["integer_matrix"]), "limpeza dos denominadores")
integer_det = a.determinant(integer)
a.require(integer_det == minor["integer_determinant"] == 1048576, "determinante inteiro")
product = Q(1)
for d in denominators:
    product *= d
a.require(integer_det == det * product, "escala do determinante")
a.require(a.rank(matrix) == 14, "posto por eliminacao independente")
broken = [row.copy() for row in selected]
broken[0] = broken[1].copy()
a.require(a.determinant(broken) == 0, "controle negativo do menor")
print(json.dumps({"status": "PASS", "matrix_shape": [156, 54], "factorization_entries": 8424, "rank": 14, "minor_determinant": str(det), "integer_determinant": str(integer_det), "negative_control": "linha repetida tem determinante zero", "limits": "Posto exato do certificado congelado. O limite inferior de dimensao funcional depende da ligacao analitica demonstrada na tese; nao identifica parametros livres ou mecanismos cognitivos."}, ensure_ascii=False, indent=2))
