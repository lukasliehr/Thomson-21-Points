"""Verify 24 affine sufficient tests on triangulation edges, using Arb."""
from algebra import *
base=root.parent
def load(path):return json.loads((base/path).read_text())
front=load('advance/final/frontier.json')
chart=load('advance/final/chart.json')
layout=load('continuum/labels.json')
claims=load('extend21/edges.json')
labels=front['reference_to_record']
assert sorted(labels)==list(range(n)) and front['candidate']==8
assert set(layout)==set(map(str,(2,3,4,5,7,8,12,20,21)))
def edges(j,perm):
    assert sorted(perm)==list(range(n))
    graph={tuple(sorted(e)) for e in front['cases'][j]['edges']}
    assert len(graph)==57
    return {e for e in pairs if tuple(sorted((perm[e[0]],perm[e[1]]))) in graph}
supports={j:edges(int(j),p) for j,p in layout.items()}
supports['layout']=set.intersection(*supports.values())
assert len(supports['layout'])==52
assert len(chart['permutations'])==25
supports['chart']=set.intersection(*(edges(j,p) for j,p in enumerate(chart['permutations'])))
assert len(supports['chart'])==49
tau=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
assert sorted(tau)==list(range(n))
P=normalize(read(base/'local/reference.txt'))
W=X*(T(X)*X).inv()*T(X)
def verify(c):
    tag=c['scope']
    rows=list(map(tuple,c['edges']))
    assert sorted(set(rows))==rows and set(rows)<=supports[tag]
    assert all(type(u) is int for u in [c['limit'],c['width'],c['z']]+c['d']+c['w'])
    assert len(c['d'])==21 and c['width']>0 and c['z']>0
    assert c['center'] in ('P','tau')
    cols=tau if c['center']=='tau' else list(range(n))
    L=Mat([P.tolist()[i] for i in cols])
    G=L*T(L)
    lookup={tuple(sorted((labels.index(i),labels.index(j)))):v for (i,j),v in zip(rows,c['w'],strict=True)}
    assert len(lookup)==len(rows)
    scale=10**8
    C=A(0)
    S=diag([A(d)/scale for d in c['d']])
    for i,j in pairs:
        t=G[i,j]
        y=1/(2-2*t).sqrt()
        S[i,j]=S[j,i]=(y**3+A(lookup.get((i,j),0))/scale)/2
        C+=y-y**3*t
    z=A(c['z'])/scale
    pd(S-z*(eye(n)-W))
    C-=A(sum(c['d']))/scale
    assert C+z*A('.03629')-A(c['limit'])/scale>A('167.6416224')
    # A nonempty product box always satisfies this row, including its center.
    score=sum(v*G[i,j] for (i,j),v in lookup.items())
    assert score+A(c['width'])*sum(map(abs,c['w']))/10**6<c['limit']
    print(tag,c['center'],len(rows),'half-width in millionths',c['width'])
    return tag,c['center'],len(rows)
expected={('chart','P',d) for d in (44,49)}
expected.update(('layout',x,d) for d in (44,52) for x in ('P','tau'))
expected.update((j,x,57) for j in layout for x in ('P','tau'))
assert len(claims)==24 and {verify(c) for c in claims}==expected
print('PASS. Each signed edge score <= limit at E <= 167.6416224 gives D_Z < .03629.')
