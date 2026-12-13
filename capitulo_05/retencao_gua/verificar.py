import csv
import importlib.util
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("leitores", ROOT / "leitores.py")
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)
W0 = (3, 1, 1, 2, 2, 4, 4, 4, 4)
W1 = (-4, 0, -2, -2, 0, 0, 0, 0, 0)
GOALS = {"G34a": 774, "G34b": 957, "N7": 82, "G37c": 1584, "C24ei": 63, "OR38": 1261, "C21b": 117, "C23UE": 159}
MINIMA8 = {"G34a": 24, "G34b": 20, "N7": 8, "G37c": 28, "C24ei": 16, "OR38": 172, "C21b": 160, "C23UE": 16}

def read(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))

def products():
    grouped = {}
    observations = {}
    for row in read("origens.csv"):
        grouped.setdefault(row["product"], []).append(row)
    result = {}
    for name, rows in grouped.items():
        assert [int(r["origin"]) for r in rows] == list(range(len(rows)))
        words = [int(r["word"]) for r in rows]
        phrases = {int(r["word"]): int(r["phrase"]) for r in rows}
        result[name] = g.Product(name, [r["reference"] for r in rows], words, [phrases[k] for k in range(max(words)+1)], [int(r["origin"]) for r in rows if int(r["focal"])])
        assert len({r["observation"] for r in rows}) == 1
        observations[name] = rows[0]["observation"]
    assert set(result) == set(GOALS)
    return result, observations

def coefficients(product, state, subject=False):
    initial = product.activation_bits()
    result = product.coefficients(state, initial)
    if subject:
        c, d, good = product.readers(state)
        live = product.live(state)
        nxt = dict(zip(live, live[1:]))
        old = new = 0
        for q in range(product.n):
            n = nxt.get(q)
            defined = n is not None and product.words[n] == product.words[q]+1 and product.phrase(n) == product.phrase(q)
            pressure = defined and not good[5][q]
            retained = initial[5][q] and n == q+1
            old += int(pressure and retained)
            new += int(pressure and not retained and c[5][q])
        result[5] = (old, new)
    return result

def score(cs, weights=g.WEIGHTS, lam=F(1, 8)):
    return sum(F(w)*(old+lam*new) for w, (old, new) in zip(weights, cs))

def polynomial(row, goal):
    delta = [(a-c, b-d) for (a,b),(c,d) in zip(row,goal)]
    return (sum(a*w for (a,b),w in zip(delta,W0)), sum(a*w1+b*w0 for (a,b),w0,w1 in zip(delta,W0,W1)), sum(b*w for (a,b),w in zip(delta,W1)))

def positive(poly):
    a,b,c = poly
    return a > 0 and 4*a+b >= 0 and 4*a+2*b+c >= 0

def main():
    prods, obs = products()
    frozen = {(r["product"],int(r["index"])): r for r in read("focal.csv")}
    assert len(frozen) == 9464
    total = comparisons = changes = 0
    allrows = {}
    for name,p in prods.items():
        rows = []
        for coords,state in p.states():
            index = p.index_of(coords)
            cf = [coefficients(p,state,subject) for subject in (False,True)]
            saved = frozen[name,index]
            assert saved["surface"] == p.observe(state)
            for variant, values in zip(("locus","subject"),cf):
                assert values == [(int(saved[f"{variant}{k}_old"]),int(saved[f"{variant}{k}_new"])) for k in range(9)]
            rows.append((index,state,p.observe(state)==obs[name],cf))
        assert len(rows) == 13**len(p.focal)
        goal = rows[GOALS[name]]
        assert goal[2]
        for variant in (0,1):
            values = [score(r[3][variant]) for r in rows]
            assert [i for i,x in enumerate(values) if x==min(values)] == [GOALS[name]]
            assert 8*min(values) == MINIMA8[name]
            for row in rows:
                if not row[2]:
                    assert positive(polynomial(row[3][variant],goal[3][variant]))
                    delta = [(a-c,b-d) for (a,b),(c,d) in zip(row[3][variant],goal[3][variant])]
                    old = sum(w*a for w,(a,b) in zip(g.WEIGHTS,delta))
                    new = sum(w*b for w,(a,b) in zip(g.WEIGHTS,delta))
                    assert old > 0 and 4*old+new >= 0
                    comparisons += 1
        total += len(rows)
        changes += sum(r[3][0] != r[3][1] for r in rows)
        allrows[name] = rows
    assert total == 9464 and comparisons == 18908 and changes == 312
    deltas=[]
    for name,correct,rival in (("G34b",957,1126),("G37c",1584,1571)):
        for variant in (0,1):
            delta=[(a-c,b-d) for (a,b),(c,d) in zip(allrows[name][rival][3][variant],allrows[name][correct][3][variant])]
            assert delta == ([(0,0),(1,0),(0,0),(0,0),(0,-1),(0,0),(0,0),(0,0),(0,0)] if name=="G34b" else [(0,0),(-1,0),(0,0),(0,0),(1,-1),(0,0),(0,0),(0,0),(0,0)])
            if variant==1: deltas.append(delta)
    assert [tuple(a+b for a,b in zip(x,y)) for x,y in zip(*deltas)] == [(0,0)]*4+[(1,-2)]+[(0,0)]*4
    for mode in ("appendix","subject"):
        rows = read(f"ampliado_{mode}.csv")
        grouped = {}
        for row in rows:
            name=row["product"];p=prods[name]
            state=tuple(row[f"s{i}"] for i in range(p.n))
            cf=coefficients(p,state,mode=="subject")
            assert cf == [(int(row[f"c{k}_old"]),int(row[f"c{k}_new"])) for k in range(9)]
            correct=p.observe(state)==obs[name]
            assert correct == bool(int(row["correct"])) and int(row["multiplicity"])>0
            grouped.setdefault(name,[]).append((cf,correct,int(row["multiplicity"])))
        count=0
        for name,records in grouped.items():
            p=prods[name]
            eligible=sum(g.nuclear(x) or x in ("j","w") for x in p.reference)
            assert sum(r[2] for r in records)==13**eligible
            count += 13**eligible
            goal=min((r[0] for r in records if r[1]),key=lambda cs:score(cs,W0,F(0)))
            for cf,correct,multiplicity in records:
                if not correct:
                    a,b,c=polynomial(cf,goal)
                    assert a>0 and 2*a+b>=0 and c==0
        assert count==15967796
        print("PASS ampliado",mode,len(rows),"representantes",count,"multiplicidades congeladas")
    for policy in ("removed","current"):
        for name,index,expected in (("C23UE",159,(3,)),("C23UE",3,(0,)),("C21b",161,(3,)),("C21b",117,(0,)),("C21b",9,(0,2,8))):
            cs=list(allrows[name][index][3][1]);cs[7]=(0,0)
            target=[(int(k in expected),0) for k in range(9)]
            if policy=="current":
                p=prods[name];c,d,h=p.readers(allrows[name][index][1]);initial=p.activation_bits()
                cs[7]=(sum(c[7][q] and d[7][q] and not h[7][q] and initial[7][q] for q in range(p.n)),sum(c[7][q] and d[7][q] and not h[7][q] and not initial[7][q] for q in range(p.n)))
            assert cs==target
    assert not positive((0,0,0)) and not positive((1,-5,0))
    print("PASS focal",total,"comparacoes",comparisons,"mudancas sujeito",changes,"necessidade lambda<1/2 e ablacoes D")

if __name__ == "__main__":
    main()
