"""Cross-check the illustrative labellings. Print all 36 outer targets."""
from pathlib import Path
import lzma,json
from flint import arb as A,ctx
from itertools import combinations
if not __debug__: raise RuntimeError('Assertions required')
ctx.prec=180
here=Path(__file__).resolve().parent
tree=here.parent.parent
pairs=list(combinations(range(21),2))
def rows(name):
    t=[[int(v) for v in row.split()] for row in name.read_text().splitlines()]
    assert len(t)==21 and all(len(r)==3 for r in t)
    return t
def products(t):
    x=[[A(w)/A(sum(v*v for v in r)).sqrt() for w in r] for r in t]
    return [sum(a*b for a,b in zip(x[i],x[j])) for i,j in pairs]
def graph(r,i,j):
    i,j=sorted([i,j]);u=j*(j-1)//2+i
    return ((r[1+u//6]-63)>>(5-u%6))&1
graphs=(tree/'hinges'/'after.g6').read_bytes().splitlines()
assert len(graphs)==36
p14=[20,17,11,12,19,18,7,6,8,10,14,5,13,4,9,15,0,1,16,3,2]
p9=[0,4,12,13,1,5,8,15,9,11,7,14,6,19,10,2,20,16,3,18,17]
tau=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
P=rows(tree/'local'/'reference.txt')
Z=rows(tree/'bridge'/'saddle.txt')
B=rows(here/'second.txt')
for perm in [p14,p9,tau]:assert sorted(perm)==list(range(21))
for v,(i,j) in zip(products(P),pairs):
    assert (v>A('.44') if graph(graphs[14],p14[i],p14[j]) else v<A('.44'))
for v,(i,j) in zip(products(B),pairs):
    edge=graph(graphs[9],p9[i],p9[j])
    if (i,j) in [(6,7),(7,16),(10,17),(11,17)]:
        assert abs(v-A('.43219'))<A('.00001')
        assert edge==int((i,j) in [(6,7),(11,17)])
    else:assert (v>A('.44') if edge else v<A('.44'))
a=products(P);b=products([P[i] for i in tau]);z=products(Z)
for v in [a,b]:assert sum((x-y)**2 for x,y in zip(v,z))<A('.141738')**2
assert sum(((x+y)/2-w)**2 for x,y,w in zip(a,b,z))<A('.006786')**2
assert A('.43035')**2+A('.141738')**2+2*A('.43035')*A('.006786')<A('.4595')**2
with lzma.open(here/'balls.xz','rt') as f:tests=json.load(f)
assert [v['index'] for v in tests]==[i for i in range(36) if i not in (9,14)]
for v in tests:
    print(v['index'],v['rad'],v['margin'],sum(w!=0 for w in v['weights']))
print('Verified labellings and the 0.43035 Gram radius at the exchange table.')

