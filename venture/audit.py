"""Exact labelled polynomial comparisons on the current two-event domains."""
from pathlib import Path
import json,sys,itertools
from fractions import Fraction as Q
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
tree=here.parent
sys.path.insert(0,str(tree))
from stability.verify import Z,P,A,pairs,ball,codec,check16

data=json.loads((tree/'flux/live.json').read_text())
box=data['envelope']
perms=data['permutations']
def move(e,p):return tuple(sorted(p[i] for i in e))
def orbit(e):return sorted({move(e,p) for p in perms})
groups=[orbit(e) for e in [(8,14),(3,12),(0,15),(6,15)]]
assert [len(g) for g in groups]==[8,8,4,4] and len(set(itertools.chain(*groups)))==24
assert set(itertools.chain(*groups))<={e for e,(l,h) in zip(pairs,box,strict=True) if l>=440000}
for p in perms:
    assert sorted(p)==list(range(21))
    assert [box[pairs.index(move(e,p))] for e in pairs]==box
    assert all({move(e,p) for e in g}==set(g) for g in groups)

def verify(name,floors,coefficient,goal):
    assert len(box)==len(pairs)==210 and len(perms)==8
    ct=codec.unpack(here/(name+'.xz'))
    assert ct.N==21 and ct.sizes==[1]*21 and set(ct.edges)==set(pairs)
    price,centers=check16.penalty_form(ct)
    price=check16.as_fraction(price)
    assert price==Q(coefficient)>0
    special={e:v for g,v in zip(groups,floors,strict=True) for e in g}
    for e,(l,h) in zip(pairs,box,strict=True):
        l=max(l,special.get(e,-10**6))
        lo,hi=Q(l,10**6),Q(h,10**6)
        c=ct.pair[e]
        assert check16.as_fraction(c['lo'])<=lo<hi<=check16.as_fraction(c['hi'])
        assert abs(ball(centers[e])-Z[e])<A('1e-9')
        assert P[e]>ball(lo) and P[e]<ball(hi)
    print('PASS.',name,'all 210 intervals, floors',floors,flush=True)
    B=check16.as_fraction(check16.verify(ct)['bound'])
    lower=check16.dec_floor(B,18)
    print(name,'strict lower',lower,'price',price,flush=True)
    assert Q(lower)<B
    assert Q('.001')<=Q(goal)<=Q('.6462')
    assert Q('167.6416224')-B<price*(Q(goal)-Q('0.00000002'))**2
    print('PASS. Gram distance <',goal,'and hence entry.')
    return B
