"""Check branch identifiers in the completed computational proof ledger."""
import json
from pathlib import Path
from cases import cases
from weighted import possibilities
P=Path(__file__).resolve().parent
G=P.parent.parent/'close'
rows=json.loads((P/'stage3-exits.json').read_text())
got={(r['a'],r['case'],r['b']) for r in rows}
expected={(a,i,b) for a,i in [tuple(map(int,line.split()))
          for line in (G/'missing-parents.txt').read_text().splitlines()]
          for b,_ in possibilities(a,list(cases(a))[i])}
assert len(rows)==len(got)==16 and got==expected
assert all(r['result']=='unsat_lrat_checked' for r in rows)
assert all(len(r['raw_sha256'])==len(r['input_sha256'])==64 for r in rows)
print('16 checked branch verdicts cover the 15 remaining original patterns.')
