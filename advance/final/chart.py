"""One common set of 39 coordinates for all remaining completions."""
import sys,json,itertools
from collections import Counter
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
tree=here.parents[1]
sys.path.insert(0,str(tree/'advance/change'))
from orbits import edges
cases=json.loads((here/'frontier.json').read_text())['cases']
rows=(tree/'advance/compact/open.g6').read_bytes().splitlines(keepends=True)
labels=json.loads((here/'reach.json').read_text())
assert len(labels)==len(rows)==len(cases)==25
assert labels[8]==list(range(21))
P=list(itertools.combinations(range(21),2))
def ord2(a,b):return tuple(sorted([a,b]))
def mapped(p,e):return ord2(p[e[0]],p[e[1]])
def triangles(E):
    return {f for f in itertools.combinations(range(21),3)if set(itertools.combinations(f,2))<=E}
def sides(f):return [(f[0],f[1]),(f[1],f[2]),(f[2],f[0])]
def oriented(E,root):
    # Every edge receives two opposite boundary directions.
    F=triangles(E);assert len(F)==38 and root in F
    ordered={root:root}
    while len(ordered)<38:
        n=len(ordered)
        directed={e for g in ordered.values()for e in sides(g)}
        for f in sorted(F-ordered.keys()):
            if any(e in directed for e in sides(f)):ordered[f]=f[::-1]
            elif any((b,a)in directed for a,b in sides(f)):ordered[f]=f
        assert n<len(ordered)
    oriented_edges=Counter(e for g in ordered.values() for e in sides(g))
    assert len(oriented_edges)==114 and set(oriented_edges.values())=={1}
    assert set(oriented_edges)=={v for i,j in E for v in [(i,j),(j,i)]}
    return ordered
Gs=[];intervals=[];forced=[];contacts=[]
for i,(p,r,case)in enumerate(zip(labels,rows,cases)):
    assert sorted(p)==list(range(21))and r[:-1].decode()==case['record']
    es=edges(r)
    assert len(es)==57
    Gs.append({e for e in P if mapped(p,e)in es})
    intervals.append([case['intervals'][P.index(mapped(p,e))]for e in P])
    force=set(es[j]for j in range(57)if j not in case['weak'])
    forced.append({e for e in P if mapped(p,e)in force})
    can=set(es)|{tuple(case['opposite'][j])for j in case['marked']}
    contacts.append({e for e in P if mapped(p,e)in can})
common=set.intersection(*Gs);union=set.union(*Gs)
F=triangles(common)
assert (len(common),len(union),len(F))==(49,65,22)
quads=[]
for u,v in sorted(Gs[8]-common):
    a,b=sorted(k for k in range(21) if ord2(u,k)in common and ord2(v,k)in common)
    assert (a,b)in union-common
    quads.append(((u,v),(a,b)))
assert len({e for quad in quads for e in quad})==16
words=[]
for E in Gs:
    assert all((u in E)+(v in E)==1 for u,v in quads)
    s=''.join('1' if v in E else '0'for u,v in quads)
    assert E==common|{u[int(z)]for u,z in zip(quads,s)}
    words.append(s)
assert len(set(words))==25
# Breadth layers make a short dependency path.
def plan(r):
    covered=set(r);layers=[]
    while len(covered)<21:
        add={}
        for f in sorted(F):
            if len(set(f)-covered)==1:add[next(iter(set(f)-covered))]=f
        if not add:break
        covered.update(add)
        layers.append(add)
    return 21-len(covered),len(layers),r,layers
missing,height,r,layers=min(plan(t)for t in F)
assert not missing
O=oriented(Gs[8],r)
for E in Gs:
    other=oriented(E,r)
    assert all(other[f]==O[f]for f in F)
steps=[];used=list(itertools.combinations(r,2));done=set(r)
for j,add in enumerate(layers):
    for k,f in add.items():
        t=O[f];a,b=next((x,y)for x,y in sides(t)if k not in [x,y])
        assert a in done and b in done and k not in done
        steps.append([j+1,a,b,k])
        used+=[ord2(a,k),ord2(b,k)]
    done.update(add)
assert len(done)==21 and len(set(used))==len(used)==39 and set(used)<=common
# Cube determinant lower bound, in billionths.
det=min(10**9+2*a*b*c-1000*(a*a+b*b+c*c)for a,b,c in itertools.product([299,792],repeat=3))
assert det>31000000
envelope=[[min(v[i][0]for v in intervals),max(v[i][1]for v in intervals)]for i in range(210)]
sure=set.intersection(*forced);maybe=set.union(*contacts)
payload=dict(scale=10**6,root=r,steps=steps,coordinates=used,remaining_common=sorted(common-set(used)),oriented_faces=[O[f]for f in sorted(F)],quadrilaterals=quads,words=words,permutations=labels,common_intervals=envelope,required_contacts=sorted(sure),possible_contacts=sorted(maybe))
s=json.dumps(payload,separators=(',',':'))+'\n'
if '--save'in sys.argv:(here/'chart.json').write_text(s)
else:assert (here/'chart.json').read_text()==s
print('PASS per-case graph identities. 49 edges and 22 oriented faces in common. Eight diagonal choices, 25 distinct words.')
print('Root',r,'layer sizes',list(map(len,layers)),'height',height)
print('Independent input slots',len(used),'additional common constraints',len(common-set(used)))
print('All true triangle determinants at least',det,'billionths')
print('Universal forced contacts',len(sure),'universal possible contacts',len(maybe))
print('Hamming weights from candidate',sorted(Counter(t.count('1')for t in words).items()))
