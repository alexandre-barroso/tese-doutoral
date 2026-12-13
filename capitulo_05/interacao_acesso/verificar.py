import csv
import itertools
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODES = {"D": (True, True), "R": (False, False), "L": (True, False), "T": (False, True)}
VOWELS = frozenset(("a", "i", "u"))
NONAPICAL = frozenset(("w", "th", "ŋ"))
ZERO = (0, 0, 0, 0, 0, 0)

def require(value, label):
    if not value:
        raise AssertionError(label)

def inputs():
    with (HERE / "inputs_lardil.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    result = []
    for row in rows:
        require(frozenset(row["vowels"].split()) == VOWELS and frozenset(row["nonapical"].split()) == NONAPICAL, "inventario")
        result.append((row["id"], tuple(row["input"].split()), tuple(row["output"].split())))
    require([x[1] for x in result] == [("w","i","w","a","l","a"),("th","u","r","a","r","a","ŋ"),("ŋ","a","w","u","ŋ","a","w","u")], "tres inputs e th atomico")
    return result

def generate(reference):
    return list(itertools.product(*[(x, None) if x in VOWELS | NONAPICAL else (x,) for x in reference]))

def surface(state):
    return tuple(x for x in state if x is not None)

def reader(state, target, rule, mode):
    previous = [i for i in range(target) if state[i] in VOWELS]
    second = previous[-2] if len(previous) >= 2 else None
    following = next((i for i in range(target+1, len(state)) if state[i] is not None), None)
    left = second is not None if rule == "A" else True
    right = following is None
    cl, cr = MODES[mode]
    active = state[target] in (VOWELS if rule == "A" else NONAPICAL) and left and right
    pressure = state[target] is not None and (left or not cl) and (right or not cr)
    subject = ((second,) if cl and rule == "A" else ()) + ((following,) if cr else ()) + (target,)
    return active, pressure, subject

def coefficients(reference, state, modes, by_subject=True):
    result = []
    for rule, mode in zip(("A", "K"), modes):
        initial = [reader(reference, i, rule, mode) for i in range(len(reference))]
        registry = {s for active, pressure, s in initial if active and pressure}
        old = new = 0
        for i in range(len(reference)):
            active, pressure, subject = reader(state, i, rule, mode)
            retained = subject in registry if by_subject else initial[i][0] and initial[i][1]
            old += int(pressure and retained)
            new += int(pressure and not retained and active)
        result.extend((old, new))
    result.extend(sum(x in cls and state[i] is None for i, x in enumerate(reference)) for cls in (VOWELS, NONAPICAL))
    return tuple(result)

def add(a, b):
    return tuple(x+y for x,y in zip(a,b))

def subtract(a, b):
    return tuple(x-y for x,y in zip(a,b))

def unit(i, n=1):
    return tuple(n if j == i else 0 for j in range(6))

def score(vector, lam, weights):
    a,k,v,c = weights
    return vector[0]*a + vector[1]*lam*a + vector[2]*k + vector[3]*lam*k + vector[4]*v + vector[5]*c

def witness_polynomial(vector):
    return (Q(vector[0]) + 2*vector[2] + Q(vector[4],2), Q(vector[1]) + 2*vector[3] + Q(vector[5],2), -Q(vector[5]))

def positive_interior(poly):
    a,b,c = poly
    bernstein = (a,4*a+b,4*a+2*b+c)
    return all(x >= 0 for x in bernstein) and any(x > 0 for x in bernstein)

def bounds(which):
    a,la,k,lk,v,c = [unit(i) for i in range(6)]
    return ((a,unit(4,2),add(v,c)), (k,add(v,c),add(la,unit(5,2))), (a,add(v,lk),add(unit(4,2),c),add(add(v,unit(5,2)),la)))[which]

def classify(which, state, vector):
    if which == 0:
        return 0 if state[-1] is not None else 1 if vector[4] >= 2 else 2
    if which == 1:
        return 0 if state[-1] is not None else 1 if vector[4] else 2
    return 0 if state[-1] is not None else 1 if state[-2] is not None else 2 if vector[4] >= 2 else 3

def legacy():
    with (HERE / "coeficientes_regiao_lardil.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    nodes = {r["no"]: r for r in rows}
    children = {}
    for row in rows[1:]:
        children.setdefault(row["pai"], []).append(row)
    def walk(key):
        row = nodes[key]
        if row["tipo"] == "mapa": return {r["chave"]:walk(r["no"]) for r in children.get(key,[])}
        if row["tipo"] == "lista": return [walk(r["no"]) for r in children.get(key,[])]
        if row["tipo"] == "inteiro": return int(row["valor"])
        if row["tipo"] == "booleano": return row["valor"] == "true"
        if row["tipo"] == "nulo": return None
        return row["valor"]
    return walk("0")

def verify_product(reference, candidates):
    eligible = [i for i,x in enumerate(reference) if x in VOWELS | NONAPICAL]
    require(len(candidates) == len(set(candidates)) == 2**len(eligible), "produto cartesiano exaustivo")
    codes = set()
    for state in candidates:
        require(len(state) == len(reference), "aridade")
        require(all(x in (reference[i],None) if i in eligible else x == reference[i] for i,x in enumerate(state)), "escolha admissivel")
        codes.add(tuple(int(state[i] is None) for i in eligible))
    require(codes == set(itertools.product((0,1), repeat=len(eligible))), "todos vetores binarios")

def main():
    data = inputs()
    frozen = legacy()
    checked = classes = changes = 0
    for modes in itertools.product(MODES, repeat=2):
        for which, (name,reference,target) in enumerate(data):
            candidates = generate(reference)
            verify_product(reference,candidates)
            old = frozen["".join(modes)][which]
            require(tuple(old["input"]) == reference and tuple(old["target"]) == target, "input congelado")
            fiber = [i for i,s in enumerate(candidates) if surface(s) == target]
            require(fiber == old["fiber"] and len(fiber) == 1, "fibra derivada")
            for i,state in enumerate(candidates):
                saved = old["rows"][i]
                require(tuple(saved["state"]) == state and saved["i"] == i and tuple(saved["surface"]) == surface(state), "candidato congelado")
                got = []
                for by_subject,key in ((False,"baseline"),(True,"subject")):
                    cf = coefficients(reference,state,modes,by_subject)
                    require(list(cf) == [x for pair in saved[key] for x in pair][:4]+[pair[0] for pair in saved[key][2:]], "coeficientes reconstruidos")
                    got.append(cf);checked+=1
                changes += got[0] != got[1]
            if MODES[modes[0]][0]:
                continue
            for by_subject in (False,True):
                goal = coefficients(reference,candidates[fiber[0]],modes,by_subject)
                require(goal == (unit(4),add(unit(1),unit(5)),add(add(unit(4),unit(5)),unit(1)))[which], "custo alvo")
                counts = Counter()
                for i,state in enumerate(candidates):
                    if i in fiber: continue
                    cf = coefficients(reference,state,modes,by_subject)
                    cls = classify(which,state,cf); bound=bounds(which)[cls]
                    require(all(x>=0 for x in subtract(cf,bound)), "classe domina limite em cone nao negativo")
                    require(positive_interior(witness_polynomial(subtract(bound,goal))), "margem da classe positiva em todo intervalo")
                    require(positive_interior(witness_polynomial(subtract(cf,goal))), "margem individual positiva em todo intervalo")
                    counts[cls]+=1;classes+=1
                require(sum(counts.values()) == len(candidates)-1 and set(counts)==set(range(len(bounds(which)))), "particao de incorretos")
                if modes == ("R","R") and by_subject:
                    print("classes",name,dict(sorted(counts.items())),"fibra",fiber)
                if which == 1:
                    rival = list(candidates[fiber[0]]);rival[-2] = None
                    require(subtract(coefficients(reference,tuple(rival),modes,by_subject),goal)==subtract(unit(4),unit(1)), "necessidade mV-lambdaA")
                if which == 2:
                    only_w=list(reference);only_w[-2]=None
                    only_v=list(reference);only_v[-1]=None
                    require(subtract(coefficients(reference,tuple(only_w),modes,by_subject),goal)==subtract(subtract(unit(0),unit(1)),unit(4)), "necessidade (1-lambda)A-mV")
                    require(subtract(coefficients(reference,tuple(only_v),modes,by_subject),goal)==subtract(subtract(unit(3),unit(1)),unit(5)), "necessidade lambdaK-lambdaA-mK")
    require(checked==10240 and changes==256 and classes==5072, "cobertura total")
    for _,reference,_ in data:
        try:
            verify_product(reference,generate(reference)[:-1])
        except AssertionError:
            pass
        else:
            raise AssertionError("candidato omitido aceito")
    require(not positive_interior((0,0,0)) and not positive_interior((1,-5,0)), "controles de sinal")
    for lam in (Q(0),Q(1,2)):
        weights=(Q(1),Q(2),Q(1,2),lam*(1-2*lam)/2)
        _,reference,target=data[2];candidates=generate(reference)
        goal=next(s for s in candidates if surface(s)==target)
        values=[score(coefficients(reference,s,("R","R")),lam,weights) for s in candidates]
        require(any(surface(s)!=target and value<=score(coefficients(reference,goal,("R","R")),lam,weights) for s,value in zip(candidates,values)), "fronteira nao estrita")
    print("PASS Lardil: 3 inputs/320 candidatos,16 modos,10240 comparacoes de coeficientes,5072 margens gerais; necessidade e suficiencia 0<lambda<1/2, controles negativos")

if __name__ == "__main__":
    main()
