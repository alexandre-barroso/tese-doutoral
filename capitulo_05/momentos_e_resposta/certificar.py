from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN, getcontext, Inexact
from sys import version
getcontext().prec = 50
getcontext().traps[Inexact] = True
down = Context(prec=50, rounding=ROUND_FLOOR)
up = Context(prec=50, rounding=ROUND_CEILING)
near = Context(prec=50, rounding=ROUND_HALF_EVEN)
N = 32768
step = D(20) / D(N)

def exp_bounds(x):
    y = near.exp(x)
    return (near.next_minus(y), near.next_plus(y))

def energy(y):
    return y * y * (D(50) if y < 0 else D('0.125'))

def integrate(mlo, mhi):
    lower = [D(0)] * 6
    upper = [D(0)] * 6
    for i in range(N):
        a = D(i) * step
        b = a + step
        ya, yb = (a - mhi, b - mlo)
        ea, eb = (energy(ya), energy(yb))
        emin = D(0) if ya <= 0 <= yb else min(ea, eb)
        emax = max(ea, eb)
        flo, fhi = (exp_bounds(-emax)[0], exp_bounds(-emin)[1])
        za, zb = (a - 10, b - 10)
        p2lo = D(0) if za <= 0 <= zb else min(za * za, zb * zb)
        p2hi = max(za * za, zb * zb)
        minus = (max(-zb, D(0)) ** 3, max(-za, D(0)) ** 3)
        plus = (max(za, D(0)) ** 3, max(zb, D(0)) ** 3)
        polynomials = ((D(1), D(1)), (za, zb), (p2lo, p2hi), minus, plus, (za ** 3, zb ** 3))
        for k, (plo, phi) in enumerate(polynomials):
            lo = min((down.multiply(q, p) for q in (flo, fhi) for p in (plo, phi)))
            hi = max((up.multiply(q, p) for q in (flo, fhi) for p in (plo, phi)))
            lower[k] = down.add(lower[k], lo)
            upper[k] = up.add(upper[k], hi)
    return tuple(((down.multiply(lo, step), up.multiply(hi, step)) for lo, hi in zip(lower, upper)))

def show(label, result):
    print(label, flush=True)
    for name, interval in zip(('Z', 'I1_centered10', 'I2_centered10', 'I3_left', 'I3_right', 'I3_centered'), result):
        print(name, *map(str, interval), flush=True)

def ratio(numerator, denominator):
    assert denominator[0] > 0
    return (min((down.divide(n, z) for n in numerator for z in denominator)), max((up.divide(n, z) for n in numerator for z in denominator)))

def main():
    print('MOMENT AND RESPONSE CERTIFICATE; domain(0,20); no tails.', flush=True)
    print('PYTHON', version, flush=True)
    print('N', N, 'step', step, 'Decimal50; global context requires exactness.', flush=True)
    for name, m, sign in (('root_lower_endpoint', D('8.48'), -1), ('root_upper_endpoint', D('8.49'), 1)):
        result = integrate(m, m)
        show(name, result)
        assert result[1][1] < 0 if sign < 0 else result[1][0] > 0
    result = integrate(D('8.48'), D('8.49'))
    show('uniform_intervals_at_exact_root', result)
    variance = ratio(result[2], result[0])
    response1 = ratio(result[3], result[0])
    response2 = ratio(result[4], result[0])
    third = ratio(result[5], result[0])
    print('COMMON_VARIANCE', *map(str, variance), flush=True)
    print('R1', *map(str, response1), flush=True)
    print('R2_BY_EXACT_REFLECTION', *map(str, response2), flush=True)
    print('R2_MINUS_R1_BY_THIRD_CENTERED_MOMENT', *map(str, third), flush=True)
    assert third[0] > 0 and response2[0] > response1[1]
    endpoint = D('1e-8')
    denominator = down.subtract(D(1), up.multiply(D(100), endpoint))
    second_bound = up.divide(D(200000), denominator)
    drift = up.multiply(up.multiply(D(2), second_bound), endpoint)
    derivative_gap = down.subtract(third[0], drift)
    assert derivative_gap > 0
    assert down.subtract(response1[0], up.multiply(second_bound, endpoint)) > 0
    print('THETA_MAX', endpoint, 'ABS_SECOND_MEAN_DERIVATIVE_BOUND', second_bound, flush=True)
    print('UNIFORM_DERIVATIVE_GAP_MIN', derivative_gap, flush=True)
    print('DISPLACEMENT_GAP_AT_THETA_MAX_MIN', down.multiply(endpoint, derivative_gap), flush=True)
    print('EQUALITIES: Z1=Z2; mu1=mu2=10; var1=var2 by the reflection proof, not by tolerance.', flush=True)
    print('PASS: root in the finite domain, positive third centered moment, distinct local and finite responses.', flush=True)
    print('LIMITS: mathematical construction guided by earlier exploration; artificial bounded domain; no empirical validation, minimality or categorical identity.', flush=True)
    print('EXIT_CODE 0', flush=True)
if __name__ == '__main__':
    main()
