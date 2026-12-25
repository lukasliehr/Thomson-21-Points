"""Intersect a 58-row exterior event with the additional sufficient conditions."""
from pathlib import Path
import json,itertools,sys
here=Path(__file__).resolve().parent
tree=here.parent
sys.path.insert(0,str(tree))
live=json.loads((tree/'flux/live.json').read_text())
cover=json.loads((here/'cover.json').read_text())
direct=json.loads((here/'complete.json').read_text())
pairs=list(itertools.combinations(range(21),2))
def condition(box):
    """The input is a product box in event order, already inside the common envelope."""
    if len(box)!=210 or any(not(type(l) is type(h) is int and a<=l<=h<=b)
                     for (l,h),(a,b) in zip(box,live['envelope'],strict=True)):
        raise ValueError('Intersect the 210 integer intervals with the current envelope first')
    data=dict(zip(pairs,box,strict=True))
    for rep,v in zip([(8,14),(3,12)],cover['floors'][:2],strict=True):
        if any(data[tuple(sorted(p[i] for i in rep))][0]<v for p in live['permutations']):
            return None
    tests=[[i,j,v] for i,j,v in cover['if_trigger_at_least_require_any_below'] if data[i,j][0]<v]
    return dict(any_below=tests,signed_totals=cover['signed_totals'],
                one_center_Z=cover['one_center_Z'],distinct_changes_Z=cover['distinct_changes_Z'])

def entry(box):
    """Sufficient under the preceding global-minimum hypotheses, conservative on closed endpoints."""
    row=condition(box)
    if row is not None and not row['any_below']:return True
    data=dict(zip(pairs,box,strict=True))
    if all(data[tuple(sorted(p[i] for i in rep))][0]>=v
           for rep,v in zip([(8,14),(3,12)],direct['floors'][:2],strict=True)
           for p in live['permutations']):return True
    if __package__:
        from .deficit import groups,alternatives,cost,S,SP,A,rings,pair
    else:
        from deficit import groups,alternatives,cost,S,SP,A,rings,pair
    from radii.turn import Zprices,Pprices
    tests=[]
    for name,T,prices in [('Z',S,Zprices),('P',SP,Pprices)]:
        beta,down,up,_=prices
        limits={}
        for k,r in rings.items():
            h=2*A(beta)*sum((A(data[pair(i,k)][1])/10**6-T[pair(i,k)]).max(A(0)) for i in r)
            for i,j in zip(r,r[1:]+r[:1]):
                e=pair(i,j)
                x=T[e]-A(data[e][0])/10**6
                h+=(A(down)*x).max(A(up)*x)
            limits[k]=h
        fixed={e:data[e][1] for g in groups for e in g if A(data[e][1])/10**6<T[e]}
        tests.append((T,limits,fixed))
    # Each possible combination of failed floors must fail a test before entry follows.
    for cases in alternatives():
        for r in cases:
            if any(data[e][0]>=v for e,v in r.items()):continue
            for T,limits,fixed in tests:
                caps={e:min(v,data[e][1]) for e,v in r.items()}
                losses=cost(T,fixed|caps)
                if any(limits[j]<v for j,v in losses.items()):break
            else:return False
    return True

if __name__=='__main__':
    assert not entry(live['envelope'])
    for n,ev in enumerate(live['pivot_cases']):
        e=tuple(ev['edge']); i=pairs.index(e)
        box=[s.copy() for s in ev['intervals']]
        assert not entry(box)
        box[i][0]=cover['trigger'][n][2]
        for j,k,a,b,c in ev['inequalities']:
            ix=pairs.index((j,k))
            box[ix][0]=max(box[ix][0],(c+b*box[i][0])//a)
        assert len(condition(box)['any_below'])==4 and not entry(box)
        for j,k,v in condition(box)['any_below']:
            ix=pairs.index((j,k));box[ix][0]=max(box[ix][0],v)
        assert entry(box)
        box=[s.copy() for s in ev['intervals']]
        box[i][0]=direct['strict_old_trigger_ceilings'][n][2]
        for j,k,a,b,c in ev['inequalities']:
            ix=pairs.index((j,k))
            box[ix][0]=max(box[ix][0],(c+b*box[i][0])//a)
        assert entry(box)
    print('PASS. Both pivot cuts activate the extended test, with four low-product alternatives.')
