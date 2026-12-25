"""One-sided entry on the 24 spokes in joint/events.json. Verify every pair and triple."""
import sys,json
from pathlib import Path
from fractions import Fraction as Q
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
tree=here.parent
sys.path.insert(0,str(tree))
from stability.verify import Z,P,A,pairs,C,star,groups,ball,codec,check16

# (file stem, floors in millionths, negative quadratic price, Gram bound)
tests=[('reach8',[559000,611000,624000,643000],'.010','.543')]
data=json.loads((tree/'joint/events.json').read_text())
envelope=data['envelope']
assert len(envelope)==len(pairs)==210
assert {tuple(e) for e in data['graph']}==set(C)
assert {tuple(e[:2]) for e in data['spokes']}==star
edges=[tuple(b['edge']) for b in data['branches']]
assert edges==[(0,15),(8,14),(6,15),(3,12)]
def image(e,p):return tuple(sorted(p[i] for i in e))

def verify(name,floors,coef,radius):
    lower={e:L for G,L in zip(groups[:4],floors,strict=True) for e in G}
    assert set(lower)==star
    for e,G in zip(edges,groups[:4],strict=True):
        assert {image(e,p) for p in data['permutations']}==set(G)
    for p in data['permutations']:
        assert sorted(p)==list(range(21))
        assert {image(e,p):L for e,L in lower.items()}==lower
        assert [envelope[pairs.index(image(e,p))] for e in pairs]==envelope
    ct=codec.unpack(here/(name+'.xz'))
    assert ct.N==21 and ct.sizes==[1]*21 and set(ct.edges)==set(pairs)
    c,centers=check16.penalty_form(ct)
    c=check16.as_fraction(c)
    assert c==Q(coef)
    for e,(l,h) in zip(pairs,envelope,strict=True):
        assert abs(Z[e]-ball(centers[e]))<A('1e-9')
        lo,hi=(check16.as_fraction(ct.pair[e][key]) for key in ('lo','hi'))
        if e in star:
            assert l<=lower[e]<h
            l=lower[e]
            assert min(P[e].lower(),Z[e].lower())>A(l)/10**6
        assert lo<=Q(l,10**6) and hi>=Q(h,10**6)
    print('PASS. All 210 product domains, 24 spokes and four orbits, floors',floors,flush=True)
    B=check16.as_fraction(check16.verify(ct)['bound'])
    assert Q(check16.dec_floor(B,18))<B
    print(name,'strict lower',check16.dec_floor(B,18),'coefficient',c,flush=True)
    assert Q('167.6416224')-B<c*(Q(radius)-Q('0.00000002'))**2
    assert Q(radius)<=Q('.6462')
    print('PASS. Gram distance to Z below',radius,'and thus entry.')
    return lower

if __name__=='__main__':
    for test in tests:verify(*test)
