import argparse
import sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from entrada import write_table
from verificar import verify

def bound(multiplier, status, a, b, places=8):
    if status not in ('certified_weak', 'certified_strict') or multiplier is None or multiplier < 1:
        raise ValueError('A verified odds certificate with multiplier at least one is required')
    if not isinstance(a, F) or not isinstance(b, F) or (not (0 < a < 1 and 0 < b < 1)) or (not 1 <= places <= 100):
        raise ValueError('Invalid rational targets or numerical precision')
    frontier = multiplier * a / (1 + (multiplier - 1) * a)
    rows = [('a', a), ('b', b), ('multiplier', multiplier), ('point_certificate', status), ('frontier', frontier)]
    if b > frontier:
        if multiplier == 1:
            lower = upper = 1 + a - b
        else:
            lower, upper = (a, F(1))

            def polynomial(c):
                return c * c - (1 + a - b) * c - (multiplier - 1) * a * (1 - b)
            if not polynomial(lower) < 0 < polynomial(upper):
                raise ArithmeticError('Root bracket failed')
            while upper - lower > F(1, 10 ** places):
                middle = (lower + upper) / 2
                value = polynomial(middle)
                if value == 0:
                    lower = upper = middle
                    break
                if value < 0:
                    lower = middle
                else:
                    upper = middle
            if polynomial(lower) > 0 or polynomial(upper) < 0:
                raise ArithmeticError('Root enclosure failed')
        rows += [('common_law', 'excluded'), ('common_mass_root_lower', lower), ('common_mass_root_upper', upper), ('total_variation_lower', 1 - upper)]
    elif b == frontier and status == 'certified_strict':
        rows += [('common_law', 'excluded_by_strictness'), ('total_variation_lower', 0)]
    else:
        rows += [('common_law', 'not_excluded_by_this_certificate'), ('total_variation_lower', 0)]
    return rows

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--entrada', type=Path, required=True)
    parser.add_argument('--certificado', type=Path, required=True)
    parser.add_argument('--a', type=F, required=True)
    parser.add_argument('--b', type=F, required=True)
    parser.add_argument('--casas', type=int, default=8)
    parser.add_argument('--saida', type=Path, required=True)
    args = parser.parse_args()
    status, multiplier, count = verify(args.entrada, args.certificado)
    rows = bound(multiplier, status, args.a, args.b, args.casas)
    write_table(args.saida, ['quantity', 'value'], rows)
    for key, value in rows:
        print(key, str(value))
if __name__ == '__main__':
    main()
