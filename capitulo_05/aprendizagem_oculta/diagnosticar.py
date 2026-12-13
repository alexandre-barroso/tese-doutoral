import argparse
import csv
from fractions import Fraction
from pathlib import Path
import sys

def rational(value):
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError('Expected a finite rational number.') from error

def classify(frequency, lower, upper, scale, rate, target, initial_x):
    if not 0 < frequency < Fraction(1, 2):
        raise ValueError('Frequency must be strictly between zero and one half.')
    if not 0 < lower <= upper < 1:
        raise ValueError('Posterior bounds must satisfy 0 < lower <= upper < 1.')
    if scale <= 0 or not 0 < rate <= 2:
        raise ValueError('Scale must be positive; rate must satisfy 0 < rate <= 2.')
    if not Fraction(1, 2) < target < 1:
        raise ValueError('The success threshold must be strictly between one half and one.')
    if initial_x != 0:
        raise ValueError('This result requires initial IAMB minus TROCHEE equal to zero.')
    boundary = (1 - 2 * frequency) / (2 * (1 - frequency))
    regime = 'undetermined'
    limits = ('undetermined', 'undetermined')
    asymptotic = 'not_determined'
    if upper < boundary:
        regime = 'lower'
        limits = (frequency, 1 - frequency)
        asymptotic = 1 / (rate * scale * scale * (1 - 2 * frequency))
    elif lower > boundary:
        regime = 'upper'
        limits = (1, 1)
    elif lower == upper == boundary:
        regime = 'saddle'
        limits = (Fraction(1, 2), Fraction(1, 2))
    success = 'undetermined'
    if upper <= boundary:
        success = 'no'
    elif lower > boundary:
        success = 'yes'
    status = 'classified'
    if regime == 'undetermined':
        status = 'partially_determined' if success == 'no' else 'undetermined'
    return {'model': 'two_input_stress_tableau', 'update': 'projected_exact_simultaneous_gradient', 'regularization': 'none', 'initial_x': initial_x, 'frequency': frequency, 'initial_q_lower': lower, 'initial_q_upper': upper, 'scale': scale, 'rate': rate, 'success_threshold': target, 'boundary_q': boundary, 'status': status, 'regime': regime, 'both_above_threshold_eventually': success, 'limit_disyllabic_probability': limits[0], 'limit_trisyllabic_probability': limits[1], 'asymptotic_n_q': asymptotic, 'finite_epoch_bound': 'not_provided'}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--frequency', type=rational, required=True)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--posterior', type=rational)
    group.add_argument('--posterior-range', type=rational, nargs=2)
    parser.add_argument('--scale', type=rational, required=True)
    parser.add_argument('--rate', type=rational, required=True)
    parser.add_argument('--target', type=rational, required=True)
    parser.add_argument('--initial-x', type=rational, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    lower, upper = args.posterior_range or (args.posterior, args.posterior)
    try:
        result = classify(args.frequency, lower, upper, args.scale, args.rate, args.target, args.initial_x)
    except ValueError as error:
        parser.error(str(error))
    rows = [(key, str(value)) for key, value in result.items()]
    if args.output is None:
        writer = csv.writer(sys.stdout, delimiter=',', lineterminator='\n')
        writer.writerow(('quantity', 'value'))
        writer.writerows(rows)
    else:
        try:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            with args.output.open('x', encoding='utf-8', newline='') as stream:
                writer = csv.writer(stream, delimiter=',', lineterminator='\n')
                writer.writerow(('quantity', 'value'))
                writer.writerows(rows)
        except OSError as error:
            parser.error(str(error))
if __name__ == '__main__':
    main()
