from fractions import Fraction as Q


def normalize(values):
    if not values or any(x < 0 for x in values) or sum(values) <= 0:
        raise ValueError("dominio invalido")
    return [x / sum(values) for x in values]


assert normalize([Q(3,2), Q(3,8)]) == [Q(4,5), Q(1,5)]
assert normalize([Q(1), Q(1,4)]) == [Q(4,5), Q(1,5)]
assert sum([Q(3,2),Q(3,8)]) != sum([Q(1),Q(1,4)])
assert normalize([Q(1),Q(1)]) != normalize([Q(1),Q(2)])
for values in ([], [Q(0)], [Q(-1),Q(2)]):
    try:
        normalize(values)
    except ValueError:
        pass
    else:
        raise AssertionError("dominio nao rejeitado")
print("PASS: normalizacao racional, fator comum e dominios")
