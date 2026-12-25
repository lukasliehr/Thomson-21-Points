"""Conservative sufficient tests for interval boxes in the joint chart."""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from math import isqrt
import json
if __package__:
    from .bounds import limits,strongest
else:
    from bounds import limits,strongest

tree=Path(__file__).resolve().parents[1]
pairs=list(combinations(range(21),2))
scale=10**6
@lru_cache(None)
def tables():
    raw=(tree/'bridge/saddle.txt').read_text().splitlines()
    X=[list(map(int,line.split())) for line in raw]
    dot=lambda i,j:sum(x*y for x,y in zip(X[i],X[j],strict=True))
    def center(i,j):
        # Truncation toward zero in trillionths, with error strictly below one unit.
        d=dot(i,j)
        return (1 if d>=0 else -1)*isqrt((d*d*scale**4)//(dot(i,i)*dot(j,j)))
    centers=[center(i,j) for i,j in pairs]
    weights=next(r['linear'] for r in json.loads((tree/'push/projector/cuts.json').read_text()) if r['tag']=='Z')
    envelope=json.loads((tree/'joint/events.json').read_text())['envelope']
    return centers,weights,envelope,limits(),strongest()

def scores(box):
    """Assume E<=U. Return the sufficient tests passed on every point of the box."""
    if len(box)!=210 or any(not(type(l) is type(h) is int and -scale<=l<=h<=scale) for l,h in box):
        raise ValueError('Use 210 integer endpoint pairs in millionths')
    centers,weights,envelope,L,floors=tables()
    out=[]
    errors=[1+max(z-l*scale,h*scale-z) for (l,h),z in zip(box,centers,strict=True)]
    if sum(u*u for u in errors)<=(scale*L['gram'])**2:
        out.append('gram')
    if all(h<=792000 for _,h in box) and sum(u*u for u,z in zip(errors,centers,strict=True) if z>550000*scale)<=L['aggregate']*scale**3:
        out.append('aggregate')
    proj=sum(max(w*l,w*h) for (l,h),w in zip(box,weights,strict=True))
    if proj<=(L['projector']-18*scale)*2**42:
        out.append('projector')
    if all(max(a,floors.get(e,-scale))<=l<=h<=b for e,(l,h),(a,b) in zip(pairs,box,envelope,strict=True)):
        out.append('floors')
    return out

def check():
    if __package__:
        from .spokes import P,Z,A,C
    else:
        from spokes import P,Z,A,C
    from stability.verify import gram
    centers,_,envelope,_,floors=tables()
    assert all(abs(Z[e]*scale**2-z)<1 for e,z in zip(pairs,centers,strict=True))
    assert {e for e,z in zip(pairs,centers,strict=True) if z>550000*scale}==set(C)
    def box(G):
        def low(x):return int((x*scale).lower().floor().unique_fmpz())
        return [[low(G[e]),-low(-G[e])] for e in pairs]
    tau=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
    Q={e:P[tuple(sorted(tau[i] for i in e))] for e in pairs}
    for G in [P,Z,Q]:
        assert set(scores(box(G)))=={'gram','projector','floors','aggregate'}
    assert scores(envelope)==[]
    assert scores(box(gram(tree/'push/stationary/second.txt')))==[]
    floorbox=[[max(l,floors.get(e,-scale)),h] for e,(l,h) in zip(pairs,envelope,strict=True)]
    assert scores(floorbox)==['floors']
    for e in floors:
        q=[p.copy() for p in floorbox]
        q[pairs.index(e)][0]-=1
        assert scores(q)==[]
    print('PASS. Integer interval tests, three controls, two negative controls and each floor boundary.')

if __name__=='__main__':check()
