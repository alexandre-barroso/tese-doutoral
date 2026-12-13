import copy
import importlib.util
from pathlib import Path
spec = importlib.util.spec_from_file_location('scores', Path(__file__).with_name('verificar_scores.py'))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
args = list(m.read())
m.verify(*args)
bad = copy.deepcopy(args)
first = next(iter(bad[1]))
if isinstance(bad[1][first], dict):
    bad[1][first]['mean'] = str(float(bad[1][first]['mean']) + 1)
else:
    bad[1][first] += 1
try:
    m.verify(*bad)
except AssertionError:
    pass
else:
    raise AssertionError('Referencia corrompida aceita')
print('PASS: frozen scores and corrupted-reference rejection; no fit or calibration')
