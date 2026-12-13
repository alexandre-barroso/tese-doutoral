import importlib.util
from pathlib import Path

_csv_spec = importlib.util.spec_from_file_location("csv_tree", Path(__file__).with_name("csv_tree.py"))
_csv_module = importlib.util.module_from_spec(_csv_spec)
_csv_spec.loader.exec_module(_csv_module)
load = _csv_module.load
import argparse
import csv
from fractions import Fraction as Q
import importlib.util
import json
from pathlib import Path


spec = importlib.util.spec_from_file_location("gua_gerador", Path(__file__).with_name("gua_gerador.py"))
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)
X = ("T1", "T2", "I", "A", "D", "J")


def bits(row):
    return "".join(str(int(v in g.POSITIVE)) for v in row["vowels"])


def make_certificate(root):
    data = g.bind_frozen([row for case in g.SPECS for row in g.generate(case)], g.read_frozen(root))
    targets = {case: next(row for row in data.values() if row["case"] == case and row["correct"]) for case in g.SPECS}
    g.require(targets["A"]["vector"] == g.vector(F=1, kappa=1, g=Q(3, 4)), "custo correto A")
    g.require(targets["D"]["vector"] == g.vector(F=1, z4=1), "custo correto D")
    deltas = g.margins(data, g.SPECS)
    basis = {}

    def pick(name, value, cases):
        selected = next((key for key, delta in deltas.items() if data[key]["case"] in cases and delta == value), None)
        g.require(selected is not None, "base sem concorrente " + name)
        basis[name] = {"id": selected, "vector": value}

    c_values = {"C/F": g.vector(F=1), "C/kappa": g.vector(kappa=1), "C/z1": g.vector(z1=1, F=-1), "C/z3": g.vector(z3=1, F=-1), "C/loss": g.vector(kappa=1, g=Q(1, 2), F=-1), "C/z2": g.vector(z2=1, kappa=1, F=-1)}
    for name, value in c_values.items():
        pick(name, value, ("T1", "T2"))
    i_values = {"I/0011": g.vector(z2=1, F=-1, z3=-1), "I/1111": g.vector(F=1, b=1, z3=-1), "I/0010": g.vector(kappa=1, z1=1, F=-1, z3=-1), "I/0001": g.vector(kappa=1, g=Q(3, 4), b=1, F=-1, z3=-1), "I/1001": g.vector(kappa=1, g=Q(1, 2), z3=-1), "I/1101": g.vector(F=1, kappa=1, z3=-1)}
    for name, value in i_values.items():
        pick(name, value, ("I",))
    a_values = {"A/lower": g.vector(b=1, g=Q(1, 12), F=-1), "A/upper": g.vector(F=1, g=Q(-1, 4))}
    d_values = {"D/z2": g.vector(kappa=1, z2=1, z4=-1), "D/z3": g.vector(kappa=1, z3=1, z4=-1), "D/fb": g.vector(F=1, b=1, z4=-1)}
    for name, value in a_values.items():
        pick(name, value, ("A",))
    for name, value in d_values.items():
        pick(name, value, ("D",))
    pick("X/q", g.vector(q=1), ("A",))
    proof_rows = []

    def certify(row, selected):
        values = {name: basis[name]["vector"] for name in selected}
        cert = g.domination(deltas[row["id"]], values)
        g.verify_domination(deltas[row["id"]], cert, values)
        proof_rows.append({"id": row["id"], **cert})

    core = {"A": [], "D": []}
    groups = {"10": [], "01": [], "11": []}
    for row in data.values():
        if row["correct"] or row["case"] not in X:
            continue
        case = row["case"]
        if case in ("T1", "T2"):
            certify(row, c_values)
        elif case in ("I", "J"):
            certify(row, list(c_values) + list(i_values))
        elif not row["vector"][7] and not row["vector"][8]:
            core[case].append(row["id"])
            certify(row, a_values if case == "A" else d_values)
        else:
            counts = tuple(map(int, row["vector"][7:9]))
            key = "".join(map(str, counts))
            g.require(key in groups, "groupe p/q invalido")
            base = list(row["vector"])
            base[7:9] = [Q(0), Q(0)]
            bound = g.subtract(targets[case]["vector"], base)
            g.require(g.subtract(row["vector"], targets[case]["vector"]) == g.subtract(g.vector(p=counts[0], q=counts[1]), bound), "ligacao do maximo")
            groups[key].append({"id": row["id"], "bound": bound})
    g.require(len(proof_rows) == 294 and {k: len(v) for k, v in groups.items()} == {"10": 16, "01": 48, "11": 48}, "particao das 406 comparacoes")
    g.require(all(len(core[k]) == 7 for k in core), "nucleo A/D")
    a_table = [g.vector(b=1, g=Q(1, 12), F=-1), g.vector(b=1, g=Q(1, 20)), g.vector(b=1), g.vector(F=1, b=1), g.vector(), g.vector(F=1, g=Q(-1, 12)), g.vector(F=1, g=Q(-1, 4)), g.vector(F=2, g=Q(-1, 4))]
    d_table = [g.vector(kappa=2, g=1, z2=1, z4=-1), g.vector(kappa=1, z2=1, z4=-1), g.vector(kappa=1, z3=1, z4=-1), g.vector(), g.vector(F=1, b=1, kappa=2, g=1, z4=-1), g.vector(F=1, b=1, kappa=1, z4=-1), g.vector(F=1, b=1, kappa=1, z4=-1), g.vector(F=1, b=1, z4=-1)]
    for case, expected in (("A", a_table), ("D", d_table)):
        actual = sorted((row for row in data.values() if row["case"] == case and row["vector"][7:9] == (0, 0)), key=lambda row: tuple(int(row["vowels"][i] in g.POSITIVE) for i in (1, 4, 5)))
        g.require([g.subtract(row["vector"], targets[case]["vector"]) for row in actual] == expected, "tabela central A/D")
    g.require(len(set(x["id"] for x in proof_rows) | {x["id"] for items in groups.values() for x in items}) == 406, "cobertura sem duplicacao")
    i_costs = [g.vector(kappa=2, g=Q(8, 5), b=1), g.vector(kappa=1, g=Q(3, 4), b=1), g.vector(kappa=1, z1=1), g.vector(z2=1), g.vector(F=1, kappa=2, g=1, z1=1), g.vector(F=1, kappa=1, z1=1), g.vector(F=1, kappa=1, z2=1), g.vector(F=1, z3=1), g.vector(F=1, kappa=2, g=Q(4, 3)), g.vector(F=1, kappa=1, g=Q(1, 2)), g.vector(F=1, kappa=1, z1=1), g.vector(F=1, z2=1), g.vector(F=2, kappa=2, g=1), g.vector(F=2, kappa=1), g.vector(F=2, kappa=1, b=1), g.vector(F=2, b=1)]
    j_costs = [g.vector(kappa=2, g=Q(3, 2)), g.vector(kappa=1, g=Q(2, 3)), g.vector(z1=1, kappa=1), g.vector(z2=1), g.vector(F=1, kappa=2, g=1), g.vector(F=1, kappa=1), g.vector(F=1, kappa=1), g.vector(F=1)]
    u_costs = [g.vector(b=1), g.vector(F=1, z1=1), g.vector(F=1, z1=1), g.vector(F=2, z2=1), g.vector(F=1), g.vector(F=2, z1=1), g.vector(F=2), g.vector(F=3, b=1)]
    for case, expected in (("I", i_costs), ("J", j_costs), ("U", u_costs)):
        actual = sorted((row for row in data.values() if row["case"] == case), key=bits)
        g.require([x["vector"] for x in actual] == expected, "tabela integral " + case)
    for row in data.values():
        if row["case"] != "T2":
            continue
        x = [int(v in g.POSITIVE) for v in row["vowels"]][1:4]
        y = [int(v in g.POSITIVE) for v in row["vowels"]][4:]
        av = g.vector(F=sum(x))
        if not x[0] and x[1]:
            av = g.add(av, g.vector(**{"z" + str(1 + x[2]): 1}))
        blocks = g.blocks(y, [0] * 5)
        node = {i: block for block in blocks for i in block}
        bv = g.vector(F=y[0] + y[1], kappa=sum(1 - x for x in y[2:]), g=sum((1 - Q(1, len(node[i])) for i in range(2, 5) if not y[i]), Q(0)))
        if not y[1] and y[2]:
            length = next((i for i, value in enumerate(y[2:]) if not value), 3)
            bv = g.add(bv, g.vector(**{"z" + str(length): 1}))
        g.require(row["vector"] == g.add(av, bv), "decomposicao T2")
    negative, positive = [], []
    for row in data.values():
        if row["case"] != "N":
            continue
        g.require(row["vector"][5] == row["vector"][6] == 0, "N sem perda positiva")
        if any(v in g.POSITIVE for v in row["vowels"]):
            g.require(all(x >= 0 for x in g.subtract(row["vector"], g.vector(F=1))), "limite inferior F em N")
            positive.append(row["id"])
        else:
            negative.append(row["id"])
    g.require(len(negative) == 2 and len(positive) == 30, "particao N")
    g.require({data[key]["vector"] for key in negative} == {g.vector(b=1), g.vector(b=1, q=1)}, "duas linhas negativas N")
    n_focal = next(x["id"] for x in data.values() if x["case"] == "N" and x["vector"] == g.vector(F=1))
    for row in data.values():
        if row["case"] == "U" and any(v in g.POSITIVE for v in row["vowels"]):
            g.require(all(x >= 0 for x in g.subtract(row["vector"], g.vector(F=1))), "limite inferior F em U")
    with (root / "compartilhamento_alternativo.csv").open(encoding="utf-8", newline="") as stream:
        alternate = list(csv.DictReader(stream, delimiter=","))
    g.require(len(alternate) == len({x["id"] for x in alternate}) == 444, "escopo S alternativo")
    for entry in alternate:
        row = data[entry["id"]]
        g.require(row["case"] != "U" and Q(entry["S_orig+"]) == row["alternative"] and Q(entry["S"]) == row["vector"][-1], "ligacao S alternativo")
        g.require(row["alternative"] == (0 if row["case"] == "N" else row["vector"][-1]), "invariancia S alternativo")
    witnesses = []
    for name, power, weights in (("linear_X", 1, dict(F=1, kappa=10, g=0, p=20, q=20, b=4)), ("quadratic", 2, dict(F=4, kappa=3, g=14, p=20, q=20, b=3)), ("mixed_boundary", 2, dict(F=4, kappa=3, g=14, p=20, q=20, b=4))):
        h = 12 if power == 1 else 54
        w = g.vector(**weights, **{"z" + str(k): Q(h, k ** power) for k in range(1, 5)})
        values = {case: min(sum(a * b for a, b in zip(delta, w)) for key, delta in deltas.items() if data[key]["case"] == case) for case in g.SPECS}
        if name == "linear_X":
            g.require([values[c] for c in X] == [9, 1, 1, 1, 2, 5], "testemunha linear X")
        elif name == "quadratic":
            g.require(min(values.values()) == Q(1, 6) and values["N"] == values["U"] == 1, "testemunha quadratica")
        else:
            g.require(min(values[c] for c in X) > 0 and values["N"] == 0, "fronteira fraca versus estrita")
        witnesses.append({"name": name, "weights": w, "minimum_margin_by_case": values, "maxima": {key: max(sum(a * b for a, b in zip(row["bound"], w)) for row in items) for key, items in groups.items()}})
    stable_rows = []
    point = tuple(map(Q, (54, 4, 3, 14, 20, 20, 3)))
    for key, delta in deltas.items():
        if data[key]["case"] not in X + ("N",):
            continue
        reduced = (sum(delta[i] / (i + 1) ** 2 for i in range(4)),) + delta[4:]
        stable_rows.append({"id": key, "coefficients": reduced, "norm_l1": sum(map(abs, reduced)), "margin": sum(a * b for a, b in zip(reduced, point))})
    maximum = max(x["norm_l1"] for x in stable_rows)
    minimum = min(x["margin"] for x in stable_rows)
    g.require(len(stable_rows) == 437 and minimum == Q(1, 6) and maximum > 0, "estabilidade finita")
    stability = {"columns": ("h",) + g.COLUMNS[4:], "point": point, "rows": stable_rows, "minimum_margin": minimum, "maximum_l1": maximum, "radius": minimum / (2 * maximum)}
    return {"columns": g.COLUMNS, "specs": g.SPECS, "rows": [{key: row[key] for key in ("id", "case", "vowels", "vector", "alternative", "correct")} for row in data.values()], "basis": basis, "dominance": proof_rows, "groups": groups, "N": {"negative": negative, "positive": positive, "focal": n_focal}, "tables": {"I": i_costs, "J": j_costs, "U": u_costs, "A_central": a_table, "D_central": d_table}, "witnesses": witnesses, "stability": stability}


def main():
    root = Path(__file__).resolve().parent
    actual = make_certificate(root)
    expected = load(root / "certificado.csv")
    g.require(json.loads(json.dumps(actual, default=str)) == expected, "certificado CSV divergente")
    print(json.dumps({"status": "PASS", "candidatos": len(actual["rows"]), "comparacoes_X": 406, "dominancias": len(actual["dominance"]), "N": [2, 30]}, indent=2))


if __name__ == "__main__":
    main()
