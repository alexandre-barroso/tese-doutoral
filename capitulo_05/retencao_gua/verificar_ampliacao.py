import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("gua", Path(__file__).with_name("verificar.py"))
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
g = v.g
ALPHABET = g.ALPHABET
W0 = v.W0
W1 = v.W1
FAITH = (0,1,2,3,8)

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def polynomial(cs,fixed=False):
    require(all(new==0 for i,(_,new) in enumerate(cs) if i in FAITH), "fidelidade ordinaria")
    require(all(W1[i]==0 for i in range(9) if i not in FAITH), "marcacao com peso constante")
    if fixed:
        return (sum(w*(8*a+b) for w,(a,b) in zip(g.WEIGHTS,cs)),0)
    return (sum(w*a for w,(a,b) in zip(W0,cs)),sum(w1*a+w0*b for w0,w1,(a,b) in zip(W0,W1,cs)))

def plus(x,y):
    return x[0]+y[0],x[1]+y[1]

def minus(x,y):
    return x[0]-y[0],x[1]-y[1]

def positive(poly):
    a,b=poly
    return a>0 and 2*a+b>=0

def eligible(p):
    return tuple(i for i,x in enumerate(p.reference) if g.nuclear(x) or x in ("j","w"))

def fidelity(p,q,current,fixed=False):
    reference=p.reference[q]
    present=g.present(current)
    nuclear=g.nuclear(current)
    quality=g.quality(current)
    initial=g.nuclear(reference) and (q==0 or p.words[q-1]!=p.words[q])
    values=(int(not present),int(nuclear and g.nuclear(reference) and g.atr(current)!=g.atr(reference)),int(present and quality is not None and g.quality(reference) is not None and quality!=g.quality(reference)),int(present and nuclear!=g.nuclear(reference)),int(initial and present and quality is not None and not(quality==g.quality(reference) and (not nuclear or g.atr(current)==g.atr(reference)))))
    if fixed:
        return (8*sum(values[j]*g.WEIGHTS[i] for j,i in enumerate(FAITH)),0)
    return tuple(sum(values[j]*weights[i] for j,i in enumerate(FAITH)) for weights in (W0,W1))

def state_from_prefix(p,slots,prefix):
    state=list(p.reference)
    require(len(prefix)<=len(slots) and all(isinstance(d,int) and 0<=d<13 for d in prefix), "prefixo admissivel")
    for q,d in zip(slots,prefix):
        state[q]=ALPHABET[d]
    return tuple(state)

def correct_states(p,target):
    slots=set(eligible(p))
    solutions=[]
    def walk(q,offset,prefix):
        if q==p.n:
            if offset==len(target): solutions.append(tuple(prefix))
            return
        for segment in ALPHABET if q in slots else (p.reference[q],):
            realized=segment if g.present(segment) else ""
            if target.startswith(realized,offset):
                walk(q+1,offset+len(realized),prefix+[segment])
    walk(0,0,[])
    require(solutions and len(set(solutions))==len(solutions), "fibra ampliada nao vazia")
    require(all(p.observe(s)==target for s in solutions), "observador da fibra")
    return solutions

def get_goal(p,target,by_subject,fixed=False):
    solutions=correct_states(p,target)
    goal=min(solutions,key=lambda s:polynomial(v.coefficients(p,s,by_subject),fixed))
    return goal,polynomial(v.coefficients(p,goal,by_subject),fixed),solutions

def terminal_nodes(p,target,by_subject,fixed=False):
    slots=eligible(p)
    goal,gpoly,solutions=get_goal(p,target,by_subject,fixed)
    good_codes=[tuple(ALPHABET.index(s[q]) for q in slots) for s in solutions]
    choices=[[fidelity(p,q,x,fixed) for x in ALPHABET] for q in slots]
    require(all(a>=0 and 2*a+b>=0 for table in choices for a,b in table), "fidelidades nao negativas no intervalo fechado")
    records=[]
    def walk(prefix,lower):
        margin=minus(lower,gpoly)
        if positive(margin) and not any(code[:len(prefix)]==prefix for code in good_codes):
            records.append((prefix,"prune",margin,13**(len(slots)-len(prefix))))
            return
        if len(prefix)==len(slots):
            state=state_from_prefix(p,slots,prefix)
            cs=v.coefficients(p,state,by_subject)
            faithful=(8*sum(g.WEIGHTS[i]*cs[i][0] for i in FAITH),0) if fixed else tuple(sum(weights[i]*cs[i][0] for i in FAITH) for weights in (W0,W1))
            require(faithful==lower, "fidelidade por origem versus leitores completos")
            margin=minus(polynomial(cs,fixed),gpoly)
            correct=p.observe(state)==target
            require(correct or positive(margin), "folha incorreta nao superada")
            records.append((prefix,"correct" if correct else "leaf",margin,1))
            return
        for digit in range(13):
            walk(prefix+(digit,),plus(lower,choices[len(prefix)][digit]))
    walk((),(0,0))
    return records,goal,solutions

def verify_certificate(p,target,by_subject,records,fixed=False):
    slots=eligible(p)
    goal,gpoly,solutions=get_goal(p,target,by_subject,fixed)
    good_codes=[tuple(ALPHABET.index(s[q]) for q in slots) for s in solutions]
    cursor=0
    counts={"prune":0,"leaf":0,"correct":0,"covered":0,"nodes":0}
    def walk(prefix):
        nonlocal cursor
        require(cursor<len(records), "certificado incompleto")
        counts["nodes"]+=1
        record=records[cursor]
        if record[0]==prefix:
            _,kind,margin,size=record
            state=state_from_prefix(p,slots,prefix)
            if kind=="prune":
                lower=(0,0)
                for q in slots[:len(prefix)]: lower=plus(lower,fidelity(p,q,state[q],fixed))
                require(margin==minus(lower,gpoly) and positive(margin), "poda sem margem positiva")
                require(not any(code[:len(prefix)]==prefix for code in good_codes), "fibra correta podada")
                require(size==13**(len(slots)-len(prefix)), "multiplicidade da subarvore")
            else:
                require(kind in ("leaf","correct") and len(prefix)==len(slots) and size==1, "folha completa")
                actual=minus(polynomial(v.coefficients(p,state,by_subject),fixed),gpoly)
                require(margin==actual, "margem de folha corrompida")
                require((p.observe(state)==target)==(kind=="correct"), "fibra de folha")
                require(kind=="correct" or positive(actual), "folha incorreta sem margem")
            counts[kind]+=1;counts["covered"]+=size;cursor+=1
            return size
        require(len(prefix)<len(slots) and record[0][:len(prefix)]==prefix, "ramo omitido ou sobreposto")
        sizes=[walk(prefix+(digit,)) for digit in range(13)]
        require(sum(sizes)==13**(len(slots)-len(prefix)), "inducao da cobertura por filhos")
        return sum(sizes)
    total=walk(())
    require(cursor==len(records) and total==13**len(slots), "exaustao sem sobreposicao")
    require(counts["covered"]==total and counts["correct"]==len(solutions), "toda fibra e todo produto")
    return counts

def main():
    products,observations=v.products()
    for fixed in (False,True):
        totals={False:0,True:0}
        for name,p in products.items():
            for subject in (False,True):
                records,goal,solutions=terminal_nodes(p,observations[name],subject,fixed)
                counts=verify_certificate(p,observations[name],subject,records,fixed)
                totals[subject]+=counts["covered"]
                print("fixed" if fixed else "parametric",name,"subject" if subject else "locus",counts,"correct_fiber",len(solutions),flush=True)
        require(totals=={False:15967796,True:15967796}, "oito produtos ampliados")
    print("PASS: cobertura derivada de todas as subarvores e folhas, duas leituras,15967796 candidatos por leitura; regiao parametrica e ponto fixo; nenhuma multiplicidade congelada usada")

if __name__=="__main__":
    main()
