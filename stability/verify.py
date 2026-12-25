"""Rigorous entry from products on the 52-edge exchange graph."""
import itertools,json,sys
from fractions import Fraction as Q
from pathlib import Path
from flint import arb as A,ctx
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
tree=here.parent
sys.path.insert(0,str(tree/'push'/'entry'))
import check16,codec
check16.use_gmpy2()
ctx.prec=180
pairs=list(itertools.combinations(range(21),2))
def gram(path):
    rows=[list(map(int,l.split())) for l in path.read_text().splitlines()]
    assert len(rows)==21 and all(len(r)==3 for r in rows)
    X=[[A(v)/A(sum(w*w for w in row)).sqrt() for v in row] for row in rows]
    return {e:sum(u*v for u,v in zip(X[e[0]],X[e[1]])) for e in pairs}
def ball(q):
    v=check16.as_fraction(q)
    return A(v.numerator)/v.denominator
P=gram(tree/'local/reference.txt')
Z=gram(tree/'bridge/saddle.txt')
C=[e for e in pairs if Z[e]>A('.55')]
assert len(C)==52 and all(Z[e]>A('.607') if e in C else Z[e]<A('.51') for e in pairs)
chart=json.loads((tree/'continuum/remaining.json').read_text())
common=set(map(tuple,chart['coordinates']+chart['remaining_common']))
assert common==set(C)|{(1,5),(6,7),(6,20)}
def level(e):
    if e not in C: return 4
    for i,cut in enumerate(('.61','.642','.65','.68','.72')):
        if Z[e]<A(cut):return i
        assert Z[e]>A(cut)
    raise AssertionError(e)
groups=[[e for e in C if level(e)==j] for j in range(5)]
assert list(map(len,groups))==[4,8,4,8,28]
star=set(sum(groups[:4],[]))
assert star=={e for e in C if any(v in (12,13,14,15) for v in e)}
envelope=[(min(r[i][0] for r in chart['intervals'].values()),max(r[i][1] for r in chart['intervals'].values())) for i in range(210)]
assert [list(p) for p in envelope]==chart['envelope']
assert set(chart['intervals'])=={'3','7','8'} and chart['scale']==10**6
def verify(name,widths,coefficient,target,family=False,lower_only=False):
    ct=codec.unpack(here/(name+'.xz'))
    assert ct.N==21 and ct.sizes==[1]*21 and set(ct.edges)==set(pairs)
    c,centers=check16.penalty_form(ct)
    c=check16.as_fraction(c)
    assert c==Q(coefficient)
    for e in pairs:
        assert abs(Z[e]-ball(centers[e]))<A('1e-9')
        lo,hi=(check16.as_fraction(ct.pair[e][key]) for key in ('lo','hi'))
        if e in C and widths[level(e)]:
            w=widths[level(e)]
            if lower_only:
                assert family
                assert lo<=Q(w,1000) and hi>=Q(envelope[pairs.index(e)][1],10**6)
                assert P[e]>A(w)/1000
            else:
                width=A(w)/1000
                assert ball(lo)<Z[e]-width and (hi>=Q('.792') or ball(hi)>Z[e]+width)
                assert abs(P[e]-Z[e])<width
        elif family:
            l,r=envelope[pairs.index(e)]
            assert lo<=Q(l,10**6) and hi>=Q(r,10**6)
        else:
            assert lo<=-1 and hi>=Q('.792')
    B=check16.as_fraction(check16.verify(ct)['bound'])
    print(name,'strict lower',check16.dec_floor(B,18),'coefficient',c,flush=True)
    assert Q('167.6416224')-B<c*(Q(target)-Q('0.00000002'))**2
    assert Q(target)<=Q('.5542')
    print('PASS.', ('Floors' if lower_only else 'Half-widths'),widths,'in thousandths, Gram distance to Z <',target)
widths={'core52':[22]*5,'orbit':[20,20,20,28,45],'uniform':[20,20,20,20,0]}
floors=[587,631,641,662,0]
if __name__=='__main__':
    verify('core52',widths['core52'],'.0075','.522')
    verify('orbit',widths['orbit'],'.010','.536')
    verify('uniform',widths['uniform'],'.010','.355',family=True)
    verify('floors',floors,'.010','.524',family=True,lower_only=True)
