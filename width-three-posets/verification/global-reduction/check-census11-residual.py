import importlib.util
from pathlib import Path
import independent

spec = importlib.util.spec_from_file_location("census", "census-dual.py")
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)
candidates = Path("codex-census-11-residual.txt").read_text().splitlines()
good = bad = 0
for down in census.input_rows(candidates):
    certified, _, _ = census.certified_pair(down)
    control = independent.analyse(list(down))
    assert bool(certified) == control["some_certified_pair"], down
    if certified:
        assert certified[2] == "fork-certified", down
        good += 1
    else:
        bad += 1
assert (good, bad) == (655,199)
print(f"Independent enumeration: {good} certified and {bad} uncertified among {good+bad} residual class rows.")
