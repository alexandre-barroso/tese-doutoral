import importlib.util
from pathlib import Path

_csv_spec = importlib.util.spec_from_file_location("csv_tree", Path(__file__).with_name("csv_tree.py"))
_csv_module = importlib.util.module_from_spec(_csv_spec)
_csv_spec.loader.exec_module(_csv_module)
load = _csv_module.load
from collections import Counter
import csv
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path


POSITIVE = frozenset("eiou")
HIGH = frozenset("iɪuʊ")
MIDDLE = frozenset("eɛoɔ")
PAIRS = {"a": "a", "e": "eɛ", "ɛ": "eɛ", "o": "oɔ", "ɔ": "oɔ", "i": "iɪ", "ɪ": "iɪ", "u": "uʊ", "ʊ": "uʊ"}
QUALITY = {v: i for i, values in enumerate(("a", "eɛ", "oɔ", "iɪ", "uʊ")) for v in values}
COLUMNS = ("z1", "z2", "z3", "z4", "F", "kappa", "g", "p", "q", "b")
SPECS = {
    "T1": {"words": [[("t", "ʊ")], [("h", "e")]], "phrases": [0, 0], "target": ["u", "e"], "prefix": "t", "count": 4},
    "T2": {"words": [[("", "a"), ("ɲ", "ɛ")], [("k", "ɔ"), ("", "ɔ")], [("k", "ɪ"), ("t", "ɛ")], [("b", "o"), ("k", "i"), ("t", "i")]], "phrases": [0, 0, 1, 1], "target": list("aɛɔɔɪeoii"), "prefix": "b", "count": 256},
    "I": {"words": [[("", "a"), ("d", "ɛ")], [("s", "ɔ")], [("s", "i"), ("s", "i")]], "phrases": [0, 0, 0], "target": list("aɛoii"), "prefix": "s", "count": 16},
    "A": {"words": [[("", "a"), ("h", "ɛ")], [("t", "e")], [("", "ɔ"), ("kp", "ʊ"), ("k", "ɔ")]], "phrases": [0, 0, 0], "target": list("aeɔɔʊɔ"), "prefix": "c", "count": 64},
    "D": {"words": [[("", "a"), ("f", "ɪ")], [("s", "ɛ")], [("", "o"), ("h", "i"), ("l", "i")]], "phrases": [0, 0, 0], "target": list("aɪooii"), "prefix": "d", "count": 64},
    "J": {"words": [[("", "a"), ("tɕ", "ɪ")], [("j", "e"), ("l", "i")]], "phrases": [0, 0], "target": list("aiei"), "prefix": "j", "count": 8},
    "N": {"words": [[("", "a"), ("ɲ", "ɛ")], [("s", "ɔ")], [("", "ɛ"), ("d", "ɛ")]], "phrases": [0, 0, 0], "target": list("aɛɛɛɛ"), "prefix": "n", "count": 32},
    "U": {"words": [[("t", "ɛ")], [("t", "ɛ")], [("t", "ɛ")]], "phrases": [0, 0, 0], "target": list("ɛɛɛ"), "prefix": "u", "count": 8},
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def vector(**values):
    require(not set(values) - set(COLUMNS), "coordenada desconhecida")
    return tuple(Q(values.get(key, 0)) for key in COLUMNS)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def subtract(left, right):
    return tuple(a - b for a, b in zip(left, right))


def scaled(value, values):
    return tuple(Q(value) * x for x in values)


def origins(case):
    spec = SPECS[case]
    result = []
    for word, entries in enumerate(spec["words"]):
        for before, vowel in entries:
            result.append({"word": word, "before": before, "input": vowel, "id": spec["prefix"] + str(len(result) + 1), "options": set(PAIRS[vowel])})
    for left, right in zip(result, result[1:]):
        if left["word"] + 1 == right["word"] and spec["phrases"][left["word"]] == spec["phrases"][right["word"]] and not right["before"] and left["input"] in MIDDLE and right["input"] in MIDDLE:
            left["options"] = set(MIDDLE)
    return result


def blocks(values, phrase_ids):
    result = []
    for i, value in enumerate(values):
        if not result or value != values[i - 1] or phrase_ids[i] != phrase_ids[i - 1]:
            result.append([])
        result[-1].append(i)
    return result


def generate(case):
    spec = SPECS[case]
    org = origins(case)
    phrase_ids = [spec["phrases"][o["word"]] for o in org]
    output = []
    for vowels in product(*(sorted(o["options"]) for o in org)):
        atr = blocks([v in POSITIVE for v in vowels], phrase_ids)
        quality = blocks([QUALITY[v] for v in vowels], phrase_ids)
        node = {i: block for block in atr for i in block}
        histogram = Counter()
        audits = []
        hiatus = 0
        for i in range(len(org) - 1):
            if org[i]["word"] == org[i + 1]["word"]:
                continue
            eligible = phrase_ids[i] == phrase_ids[i + 1]
            activity = Q(1, len(node[i + 1]))
            violated = eligible and vowels[i] not in POSITIVE and vowels[i + 1] in POSITIVE
            if violated:
                histogram[len(node[i + 1])] += 1
            audits.append({"H_a": str(activity if violated else Q(0)), "eligible": eligible, "left": org[i]["id"], "right": org[i + 1]["id"], "trigger_activity": str(activity), "violation": violated})
            hiatus += int(eligible and not org[i + 1]["before"] and vowels[i] not in HIGH and vowels[i + 1] not in HIGH and vowels[i] != vowels[i + 1])
        negative_to_positive = sum(o["input"] not in POSITIVE and v in POSITIVE for o, v in zip(org, vowels))
        losses = [i for i, (o, v) in enumerate(zip(org, vowels)) if o["input"] in POSITIVE and v not in POSITIVE]
        gradient = sum((1 - Q(1, len(node[i])) for i in losses), Q(0))
        initial = sum(not o["before"] and (i == 0 or org[i - 1]["word"] != o["word"]) and o["input"] != vowels[i] for i, o in enumerate(org))
        snodes = [{"ATR": vowels[block[0]] in POSITIVE, "S": max(0, len({org[i]["word"] for i in block}) - 2), "origins": [org[i]["id"] for i in block], "words": sorted({org[i]["word"] for i in block})} for block in atr]
        sharing = sum(x["S"] for x in snodes)
        alternative = sum(x["S"] for block, x in zip(atr, snodes) if any(org[i]["input"] in POSITIVE for i in block))
        surface = ["".join(o["before"] + v for o, v in zip(org, vowels) if o["word"] == word) for word in range(len(spec["words"]))]
        output.append({"case": case, "vowels": list(vowels), "vector": tuple(Q(histogram.get(k, 0)) for k in range(1, 5)) + tuple(map(Q, (negative_to_positive, len(losses), gradient, initial, hiatus, sharing))), "ATR_nodes": atr, "other_nodes": quality, "S_nodes": snodes, "boundary_audit": audits, "surface": surface, "alternative": Q(alternative), "correct": list(vowels) == spec["target"]})
    require(len(output) == spec["count"] and sum(x["correct"] for x in output) == 1, "produto incorreto " + case)
    return output


def read_frozen(root):
    return load(root / "candidatos.csv")


def bind_frozen(generated, raw):
    lookup = {(x["case"], tuple(x["vowels"])): x for x in raw}
    require(len(lookup) == len(raw) == len(generated) == 452, "cobertura congelada")
    ids = set()
    for row in generated:
        key = row["case"], tuple(row["vowels"])
        require(key in lookup, "candidato ausente")
        original = lookup[key]
        row["id"] = original["id"]
        require(row["id"] not in ids, "id repetido")
        ids.add(row["id"])
        org = origins(row["case"])
        recorded = original["origins"]
        require(len(org) == len(recorded), "origens alteradas")
        for wanted, found in zip(org, recorded):
            require(all(wanted[k] == found[k] for k in ("id", "word", "before", "input")) and wanted["options"] == set(found["options"]), "origem/opcoes alteradas")
        require(original["phrases"] == SPECS[row["case"]]["phrases"], "frases alteradas")
        for key in ("ATR_nodes", "other_nodes", "S_nodes", "boundary_audit", "surface", "correct"):
            require(row[key] == original[key], "estrutura alterada " + key)
        v = row["vector"]
        require(tuple(Q(original[k]) for k in ("Id-", "L+", "Id+g", "Id#V", "Hiato", "S")) == v[4:], "leitores alterados")
        require(Q(original["LATR"]) == v[4] + v[5], "fidelidade simetrica")
        require({int(k): Q(value) for k, value in original["H_histogram"].items()} == {i + 1: x for i, x in enumerate(v[:4]) if x}, "histograma alterado")
    return {row["id"]: row for row in generated}


def margins(data, cases):
    targets = {case: next(x for x in data.values() if x["case"] == case and x["correct"]) for case in cases}
    return {x["id"]: subtract(x["vector"], targets[x["case"]]["vector"]) for x in data.values() if x["case"] in cases and not x["correct"]}


def domination(lhs, bases):
    for size in (1, 2):
        for chosen in combinations(bases, size):
            residual = subtract(lhs, add(*(bases[key] for key in chosen)))
            if all(x >= 0 for x in residual):
                return {"basis": list(chosen), "multipliers": ["1"] * size, "residual": list(map(str, residual))}
    raise ValueError("dominacao nao certificada " + str(lhs))


def verify_domination(lhs, certificate, bases):
    require(len(certificate["basis"]) == len(certificate["multipliers"]) and bool(certificate["basis"]), "certificado vazio")
    multipliers = list(map(Q, certificate["multipliers"]))
    residual = tuple(map(Q, certificate["residual"]))
    require(all(x >= 0 for x in multipliers) and any(x > 0 for x in multipliers) and all(x >= 0 for x in residual), "sinal do certificado")
    total = add(*(scaled(value, bases[key]) for key, value in zip(certificate["basis"], multipliers)), residual)
    require(total == lhs, "identidade de dominacao")
    return True
