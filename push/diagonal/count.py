from pathlib import Path
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
def rows(f):
    b=(base/f).read_bytes().splitlines(keepends=True)
    assert len(set(b))==len(b) and all(len(r)==37 for r in b)
    return b
def degree(row):
    d=[0]*21
    for i in range(21):
        for j in range(i):
            q=i*(i-1)//2+j
            if (row[1+q//6]-63)>>(5-q%6)&1:d[i]+=1;d[j]+=1
    return max(d)
def show(f):
    b=rows(f)
    counts=Counter(('batch'if r in batch else 'six' if r in six else 'stress',degree(r))for r in b)
    print(f,len(b),dict(counts))
    return b
batch=set(rows('../batch/union.g6')); six=set(rows('../six/r4.g6'))
assert rows('after3.g6')[:181]==rows('../batch/union.g6')
assert len(rows('after3.g6'))==223
s=rows('after3.g6')+rows('../six/r4.g6')
for f in ['total5.g6','pass5.g6','../order/pass6.g6','../order/pass7.g6','../order/pass8.g6','../order/pass9.g6','../order/pass10.g6','../ten/pass11.g6']:
    if (base/f).is_file():
        c=show(f)
        assert [r for r in s if r in set(c)]==c
        s=c
