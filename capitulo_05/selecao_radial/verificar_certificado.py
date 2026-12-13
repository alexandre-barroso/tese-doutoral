from fractions import Fraction as F
import csv
import sys

def matrix(rows, denominator=1):
    return [[F(v, denominator) for v in row] for row in rows]

def transpose(M):
    return [list(row) for row in zip(*M)]

def multiply(A, B):
    return [[sum((a * b for a, b in zip(row, col))) for col in transpose(B)] for row in A]

def subtract(A, B):
    return [[a - b for a, b in zip(row_a, row_b)] for row_a, row_b in zip(A, B)]

def determinant(M):
    return sum((M[0][j] * (M[1][(j + 1) % 3] * M[2][(j + 2) % 3] - M[1][(j + 2) % 3] * M[2][(j + 1) % 3]) for j in range(3)))
H1 = matrix([[1, 1, 2], [0, 1, 2], [1, 0, 2]])
H2 = matrix([[1, 0, 0], [1, -1, 0], [0, -1, -2]])
b1 = matrix([[-1], [19], [-18]])
b2 = matrix([[-3], [14], [15]])
certificates = [(F(1), 1147, [[103, 570, -990], [1110, 185, 222], [270, -978, -535]], [[1471, 282, 919], [303, 1347, 424], [287, 356, 1030]]), (F(1, 2), 2437817, [[1822279, 323904, 2243808], [-202944, -2324039, 1000608], [1136016, -467376, -1710265]], [[1044537, 2846830, 88057], [20258, 2048830, 1209961], [4071824, 22487, 588361]])]
results = []
for tau, denominator, rows_T, rows_L in certificates:
    T, L = (matrix(rows_T, denominator), matrix(rows_L, denominator))
    D = [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), tau]]
    assert multiply(multiply(T, D), transpose(T)) == D
    assert determinant(T) == 1
    assert multiply(H1, T) == multiply(L, H2)
    assert all((x > 0 for row in L for x in row))
    margins = subtract(multiply(L, b2), b1)
    assert all((row[0] > 0 for row in margins))
    delta = margins[1][0]
    z = [[F(0)], [F(19) + delta / 2], [F(0)]]
    Hz = multiply(H1, z)
    assert all((row[0] > 0 for row in subtract(Hz, b1)))
    assert Hz[1][0] < F(19) + delta
    results.append({'tau': str(tau), 'denominator': denominator, 'T_numerator': rows_T, 'Lambda_numerator': rows_L, 'margins': [str(row[0]) for row in margins], 'gap_witness': [str(row[0]) for row in z], 'exact_checks': 'PASS: covariance, determinant, matrix identity, strict positive coefficients and margins, strict open-gap witness'})
writer = csv.writer(sys.stdout, delimiter=',', lineterminator='\n')
writer.writerow(['tau', 'quantity', 'row', 'column', 'value'])
for result in results:
    for name in ['T_numerator', 'Lambda_numerator']:
        for i, row in enumerate(result[name]):
            for j, value in enumerate(row):
                writer.writerow([result['tau'], name, i, j, value])
    for name in ['margins', 'gap_witness']:
        for i, value in enumerate(result[name]):
            writer.writerow([result['tau'], name, i, 0, value])
    writer.writerow([result['tau'], 'denominator', 0, 0, result['denominator']])
    writer.writerow([result['tau'], 'exact_checks', 0, 0, result['exact_checks']])
