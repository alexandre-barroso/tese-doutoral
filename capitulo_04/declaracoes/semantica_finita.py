from fractions import Fraction as Q


FALSE, UNDEFINED, TRUE = 0, 1, 2
TRUTH_VALUES = (FALSE, UNDEFINED, TRUE)


def truth(value):
    if value not in TRUTH_VALUES:
        raise ValueError("valor logico invalido")
    return value


def negation(value):
    return 2 - truth(value)


def conjunction(left, right):
    return min(truth(left), truth(right))


def disjunction(left, right):
    return max(truth(left), truth(right))


def indicators(activation, consequence):
    truth(activation)
    truth(consequence)
    defined = int(consequence != UNDEFINED)
    satisfied = int(consequence == TRUE)
    pressure = defined * (1 - satisfied)
    current = int(activation == TRUE)
    return current, defined, satisfied, pressure, current * pressure


def registry(loci):
    result = {}
    for locus in loci:
        if indicators(locus["activation"], locus["consequence"])[4]:
            result.setdefault(locus["scheme"], set()).add(tuple(locus["key"]))
    return result


def contribution(weight, attenuation, old, activation, pressure):
    weight, attenuation = Q(weight), Q(attenuation)
    if weight < 0 or attenuation < 0 or any(x not in (0, 1) for x in (old, activation, pressure)):
        raise ValueError("dominio da contribuicao")
    return weight * (old * pressure + attenuation * (1 - old) * activation * pressure)


def evaluate(initial, current_loci, weights, attenuation, faithfulness=0):
    total = Q(faithfulness)
    if total < 0:
        raise ValueError("fidelidade negativa")
    for locus in current_loci:
        current, _, _, pressure, _ = indicators(locus["activation"], locus["consequence"])
        scheme = locus["scheme"]
        old = int(tuple(locus["key"]) in initial.get(scheme, set()))
        total += contribution(weights[scheme], attenuation, old, current, pressure)
    return total


def minimizers(costs):
    if not costs:
        raise ValueError("gerador vazio")
    minimum = min(map(Q, costs.values()))
    return {key for key, value in costs.items() if Q(value) == minimum}


def factor_query(states, reduction, query):
    result = {}
    for state in states:
        key, value = reduction(state), query(state)
        if key in result and result[key] != value:
            return None
        result[key] = value
    return result


def factor_partial_operation(states, reduction, operation):
    states = tuple(states)
    if None in states:
        raise ValueError("None reservado para indefinicao da operacao")
    result = {}
    for state in states:
        key = reduction(state)
        image = operation(state)
        if image is not None and image not in states:
            raise ValueError("imagem fora do dominio de estados")
        value = (False, None) if image is None else (True, reduction(image))
        if key in result and result[key] != value:
            return None
        result[key] = value
    return result


def transport_bijective(costs, translation, target_costs):
    if set(translation) != set(costs) or len(set(translation.values())) != len(costs) or set(translation.values()) != set(target_costs):
        raise ValueError("bijeccao incompleta")
    if any(Q(costs[state]) != Q(target_costs[translation[state]]) for state in costs):
        raise ValueError("custo nao conservado")
    expected = {translation[state] for state in minimizers(costs)}
    actual = minimizers(target_costs)
    if expected != actual:
        raise ValueError("minimos nao conservados")
    return actual


def inheritance(origins, initially_marked):
    origins, marked = set(origins), set(initially_marked)
    return (int(bool(origins & marked)), int(bool(origins) and origins <= marked), int(len(origins) == 1 and origins <= marked))
