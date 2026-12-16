"""Recompute unmarked and marked inequalities with the identical rounded witnesses."""
import json,sys,subprocess
from fractions import Fraction
from pathlib import Path
import marked,polynomial
from rounding import verify
if not __debug__:raise RuntimeError('Assertions required')
work=Path(sys.argv[1]).resolve()
knots=(20,35,50,80,110)
def cert(k):return 'a%03d.json'%k
for k in knots:
    name=cert(k)
    d=json.loads(Path(name).read_text(),parse_float=Fraction)
    assert d['t']==Fraction(k,1000)
    verify(d)
    f=work/'slack.txt'
    polynomial.run(name,f)
    with f.open() as inp:
        subprocess.run([work/'unmarked'],stdin=inp,check=True)
    print("PASS unmarked",name,flush=True)
for l,h in zip(knots,knots[1:]):
    marked.run(cert(l)+','+cert(h),marked.Q(l,1000),marked.Q(h,1000),0,exe=work/'marked')
print("PASS [0.02,0.11] requires a common contact")
