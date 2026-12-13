from decimal import Decimal, localcontext
from fractions import Fraction as Q

def display(value):
    with localcontext() as context:
        context.prec = 45
        return str(Decimal(value.numerator) / Decimal(value.denominator))

def frontier(value):
    return 2 * value / (1 + value)

def polynomial(common, first, second):
    return common ** 2 - (first + 1 - second) * common - first * (1 - second)

def root_interval(first, second):
    assert 0 < first < 1 and frontier(first) < second < 1
    lower, upper = (first, Q(1))
    assert polynomial(lower, first, second) < 0
    assert polynomial(upper, first, second) > 0
    for _ in range(100):
        middle = (lower + upper) / 2
        if polynomial(middle, first, second) < 0:
            lower = middle
        else:
            upper = middle
    assert polynomial(lower, first, second) < 0
    assert polynomial(upper, first, second) >= 0
    return (lower, upper)

def probabilities(factors):
    assert len(factors) == 8 and all((0 < item <= 1 for item in factors))
    x = factors[0] * factors[1]
    z, d, e, f, g, h = factors[2:]
    k = e * f * g ** 4 / h
    slope = x * d * (1 + h)
    values = []
    for q in (f * g, x * z * f * g):
        values.append((k + x + slope * q) / (1 + k + x + (1 + slope) * q))
    return tuple(values)

def witnesses(common, epsilon, first):
    h = Q(1, 2)
    low = 2 * epsilon / (1 + 2 * epsilon)
    high = (1 + epsilon) ** 2 / (1 + 4 * epsilon + epsilon ** 2)
    r = (first - (1 - common) * low) / common
    amplitude = 2 * r / (1 - r) - epsilon * (2 + h)
    t_common = (epsilon, Q(1), Q(1), Q(1), amplitude * h, Q(1), Q(1), h)
    t_low = (epsilon, Q(1), Q(1), Q(1), epsilon, Q(1), Q(1), Q(1))
    t_high = (Q(1), Q(1), Q(1), Q(1), Q(1), Q(1), Q(1), epsilon)
    assert len({t_common, t_low, t_high}) == 3
    r_common, s_common = probabilities(t_common)
    assert probabilities(t_low) == (low, low)
    assert probabilities(t_high) == (high, high)
    assert r_common == r
    assert s_common < frontier(r_common)
    mu, nu = ((common, 1 - common, Q(0)), (common, Q(0), 1 - common))
    distance = sum((abs(left - right) for left, right in zip(mu, nu))) / 2
    assert distance == 1 - common
    observed_first = common * r_common + (1 - common) * low
    observed_second = common * s_common + (1 - common) * high
    assert observed_first == first
    assert observed_second < 1 - common + 2 * first * common / (first + common)
    return observed_second

def solution_interval(epsilon, first, second):
    lower, upper = (Q(1, 5), Q(3, 10))
    assert witnesses(lower, epsilon, first) > second
    assert witnesses(upper, epsilon, first) < second
    for _ in range(100):
        middle = (lower + upper) / 2
        if witnesses(middle, epsilon, first) > second:
            lower = middle
        else:
            upper = middle
    below = witnesses(upper, epsilon, first)
    above = witnesses(lower, epsilon, first)
    assert below <= second <= above
    assert upper - lower < Q(1, 10 ** 30)
    return (lower, upper, below, above)

def main():
    first, second = (Q(43, 1000), Q(814, 1000))
    lower, upper = root_interval(first, second)
    assert Q(7402132146408, 10 ** 13) < 1 - upper
    assert 1 - lower < Q(7402132146409, 10 ** 13)
    print('Central rates:', first, second)
    print('TV infimum interval:', display(1 - upper), display(1 - lower))
    rounded_first, rounded_second = (Q(435, 10000), Q(8135, 10000))
    round_lower, round_upper = root_interval(rounded_first, rounded_second)
    assert Q(7389255326896, 10 ** 13) < 1 - round_upper
    assert 1 - round_lower < Q(7389255326897, 10 ** 13)
    assert upper < round_lower
    print('Rounding-conservative TV infimum interval:', display(1 - round_upper), display(1 - round_lower))
    previous = Q(0)
    for epsilon in (Q(1, 1000), Q(1, 10000), Q(1, 100000)):
        common_lower, common_upper, value_lower, value_upper = solution_interval(epsilon, first, second)
        assert previous < common_lower < common_upper < lower
        previous = common_lower
        print('epsilon:', epsilon)
        print('Common mass interval:', display(common_lower), display(common_upper))
        print('Second mean interval:', display(value_lower), display(value_upper))
        print('First mean exact:', first)
        print('TV interval:', display(1 - common_upper), display(1 - common_lower))
    print('Finite checks passed; universal proof and independent review remain separate.')
    print('EXIT_CODE=0')
if __name__ == '__main__':
    main()
