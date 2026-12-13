import importlib.util
from pathlib import Path
p = Path(__file__).with_name('focal_math.py')
s = importlib.util.spec_from_file_location('focal_math', p)
m = importlib.util.module_from_spec(s)
s.loader.exec_module(m)
assert m.tests() == 9
print('PASS: 9 controles racionais; sem corpus ou ajuste')
