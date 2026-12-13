from fractions import Fraction as Q


def require(condition, message):
    if not condition:
        raise ValueError(message)


def matrix(values):
    result = [[Q(x) for x in row] for row in values]
    require(bool(result) and bool(result[0]), "matriz vazia")
    require(all(len(row) == len(result[0]) for row in result), "matriz irregular")
    return result


def multiply(a, b):
    a, b = matrix(a), matrix(b)
    require(len(a[0]) == len(b), "dimensoes incompativeis")
    return [[sum((x * y for x, y in zip(row, col)), Q(0)) for col in zip(*b)] for row in a]


def determinant(values):
    a = matrix(values)
    require(len(a) == len(a[0]), "determinante nao quadrado")
    result = Q(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            result = -result
        value = a[j][j]
        result *= value
        for i in range(j + 1, len(a)):
            factor = a[i][j] / value
            a[i] = [x - factor * y for x, y in zip(a[i], a[j])]
    return result


def rank(values):
    a = matrix(values)
    current = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(current, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[current], a[pivot] = a[pivot], a[current]
        value = a[current][col]
        a[current] = [x / value for x in a[current]]
        for i in range(current + 1, len(a)):
            factor = a[i][col]
            a[i] = [x - factor * y for x, y in zip(a[i], a[current])]
        current += 1
        if current == len(a):
            break
    return current


class Polynomial:
    def __init__(self, terms=None):
        merged = {}
        for monomial, value in (terms or {}).items():
            key = tuple(sorted(monomial))
            merged[key] = merged.get(key, Q(0)) + Q(value)
        self.terms = {k: v for k, v in merged.items() if v}

    @classmethod
    def constant(cls, value):
        return cls({(): Q(value)})

    @classmethod
    def variable(cls, name):
        return cls({(name,): Q(1)})

    @classmethod
    def coerce(cls, value):
        return value if isinstance(value, cls) else cls.constant(value)

    def __add__(self, other):
        terms = self.terms.copy()
        for monomial, value in self.coerce(other).terms.items():
            terms[monomial] = terms.get(monomial, Q(0)) + value
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        terms = {}
        for a, x in self.terms.items():
            for b, y in self.coerce(other).terms.items():
                key = tuple(sorted(a + b))
                terms[key] = terms.get(key, Q(0)) + x * y
        return Polynomial(terms)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        require(isinstance(exponent, int) and exponent >= 0, "expoente nao natural")
        result = Polynomial.constant(1)
        for _ in range(exponent):
            result = result * self
        return result

    def __eq__(self, other):
        return self.terms == self.coerce(other).terms

    def evaluate(self, values):
        total = Q(0)
        for monomial, coefficient in self.terms.items():
            term = coefficient
            for variable in monomial:
                term *= Q(values[variable])
            total += term
        return total


def normalized(masses):
    masses = [Q(x) for x in masses]
    require(bool(masses) and all(x >= 0 for x in masses), "massas nao negativas requeridas")
    total = sum(masses)
    require(total > 0, "normalizador nao positivo")
    return [x / total for x in masses]


def aggregate(masses, observations):
    require(len(masses) == len(observations), "observador incompativel")
    result = {}
    for mass, observation in zip(masses, observations):
        result[observation] = result.get(observation, Q(0)) + Q(mass)
    return result
