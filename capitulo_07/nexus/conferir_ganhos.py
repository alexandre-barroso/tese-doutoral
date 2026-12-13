import argparse
import csv
import math
from pathlib import Path
import numpy as np
from scipy.stats import t

def read_table(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter=','))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', type=Path, default=Path(__file__).with_name('ganhos_por_falante.csv'))
    parser.add_argument('--reference', type=Path, default=Path(__file__).with_name('contrastes_referencia.csv'))
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    rows = read_table(args.input)
    reference = {row['contrast']: row for row in read_table(args.reference)}
    assert len(rows) == 50 and len({row['speaker'] for row in rows}) == 50
    assert sum((int(row['targets']) for row in rows)) == 1108
    assert all((math.isclose(float(row['weight']), 1 / len(rows), rel_tol=1e-12, abs_tol=1e-12) for row in rows))
    results = []
    for name in ('additional', 'relational', 'descriptive'):
        values = np.array([float(row[name]) for row in rows])
        assert np.isfinite(values).all()
        mean = float(values.mean())
        standard_error = float(values.std(ddof=1) / np.sqrt(len(values)))
        result = dict(contrast=name, mean_bits=mean, standard_error=standard_error, speakers=len(values), lower95=mean - t.ppf(0.975, len(values) - 1) * standard_error, upper95=mean + t.ppf(0.975, len(values) - 1) * standard_error, lower_one_sided95=mean - t.ppf(0.95, len(values) - 1) * standard_error)
        for key, value in result.items():
            if key != 'contrast':
                assert math.isclose(value, float(reference[name][key]), rel_tol=1e-12, abs_tol=1e-12), (name, key)
        results.append(result)
    for row in rows:
        assert math.isclose(float(row['additional']) - float(row['descriptive']), float(row['relational']), abs_tol=1e-12)
    assert results[0]['lower_one_sided95'] > 0 and results[1]['lower_one_sided95'] < 0
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(results[0]), delimiter=',', lineterminator='\n')
        writer.writeheader()
        writer.writerows(results)
    print('PASS: frozen speaker summaries reproduce the three contrasts and intervals; joint criterion not met')
if __name__ == '__main__':
    main()
