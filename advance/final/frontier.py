"""Reproduce the 25 labelled domains with graph masks, common-neighbor bounds and flip maps."""
from pathlib import Path
import itertools,json,sys
from math import isqrt
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
tree=here.parents[1]
sys.path[:0]=[str(here.parent/'change'),str(tree/'push/structure')]
from orbits import edges,adj
from domains import bounds
def rows(p):return (tree/p).read_bytes().splitlines(keepends=True)
T=rows('advance/compact/open.g6')
assert len(T)==25
D=json.loads((tree/'advance/change/allowed.json').read_text())
maps=json.loads((tree/'advance/difficult/map14-30.json').read_text())
refs=rows('hinges/after.g6')
allpairs=list(itertools.combinations(range(21),2))
P=10**6
def ordered_pair(a,b):return tuple(sorted((a,b)))
def form(j):
    r=T[j];data=D[j];anchor,path,perm=maps[j]
    assert data['index']==j and r[:-1].decode()==data['record']
    G=adj(r);E=edges(r)
    W=set(data['weak']);M=set(data['marked'])
    assert len(E)==57 and W|M<=set(range(57))
    R=[sum(1<<v for v in ns)for ns in G]
    other=[tuple(sorted(G[u]&G[v]))for u,v in E]
    assert all(len(q)==2 and q not in E for q in other)
    may={other[k]for k in M}
    mask=R.copy()
    for u,v in may:mask[u]|=1<<v;mask[v]|=1<<u
    L={e:299272 if i in W else 440000 for i,e in enumerate(E)}
    U={e:791500 if e in L else 545800 if e in may else 440000 for e in allpairs}
    def edge_low(x,y):return L[ordered_pair(x,y)]
    pairs=[]
    for u,v in allpairs:
        low,hi=bounds(R,u,v,0)
        low=max(low,L.get((u,v),-P));hi=min(hi,U[u,v])
        if (u,v)not in L and not(mask[u]&mask[v]):hi=min(hi,20000)
        # Cauchy against the sum of all common T neighbors, now using forced contacts.
        C=G[u]&G[v]
        if C and (u,v)not in L:
            d=len(C)*P+2*sum(U[a,b]for a,b in itertools.combinations(sorted(C),2))
            l=sum(edge_low(u,k)+edge_low(v,k)for k in C)
            low=max(low,l*l//(2*d)-P)
        assert low<=hi
        pairs.append([low,hi])
    F=[t for t in itertools.combinations(range(21),3)if all(y in G[x]for x,y in itertools.combinations(t,2))]
    assert len(F)==38
    incidence=[[i for i,t in enumerate(F) if set(e)<=set(t)]for e in E]
    assert all(len(v)==2 for v in incidence)
    # Check every path by exact edge-set identities.
    s=set(edges(refs[anchor]))
    assert sorted(perm)==list(range(21)) and len(path)<=2 and anchor in [14,30]
    for i,k,a,b in path:
        assert (i,k)in s and (a,b)not in s
        assert all(ordered_pair(u,v)in s for u in [i,k]for v in [a,b])
        s.remove((i,k));s.add((a,b))
    assert {ordered_pair(perm[i],perm[k])for i,k in s}==set(E)
    return dict(index=j,record=data['record'],faces=F,edges=E,weak=sorted(W),marked=sorted(M),
                opposite=other,incident_faces=incidence,intervals=pairs,anchor=anchor,flips=path,anchor_to_record=perm)
out=[form(i)for i in range(len(T))]
assert len(maps)==len(D)==25 and T[8]==refs[14]
# Check the stricter coordinate bounds against the normalized candidate table.
p14=[20,17,11,12,19,18,7,6,8,10,14,5,13,4,9,15,0,1,16,3,2]
assert sorted(p14)==list(range(21))
X=[list(map(int,l.split()))for l in (tree/'local/reference.txt').read_text().splitlines()]
def dot(a,b):return sum(u*v for u,v in zip(a,b))
for i,k in allpairs:
    s=dot(X[i],X[k]);q=isqrt(dot(X[i],X[i])*dot(X[k],X[k]))
    x,y=ordered_pair(p14[i],p14[k])
    a,b=out[8]['intervals'][allpairs.index((x,y))]
    assert a*(q+(s>=0))<=s*P<=b*(q+(s<0))
    if (x,y)in out[8]['edges']:assert s*P>440000*(q+1)
    else:assert s*P<440000*q
payload=json.dumps(dict(scale=P,candidate=8,reference_to_record=p14,cases=out),separators=(',',':'))+'\n'
f=here/'frontier.json'
if '--save' in sys.argv:f.write_text(payload)
else:assert f.read_text()==payload
print('PASS labelled domains',len(T),'pair intervals',sum(len(t['intervals']) for t in out))
print('anchors',Counter(t['anchor']for t in out),'path lengths',Counter(len(t['flips'])for t in out))
print('possible weak',sum(len(t['weak'])for t in out),'possible marked',sum(len(t['marked'])for t in out))
print('Candidate ordering in the 25-list at index 8 checked by integer bounds')
