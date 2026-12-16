"""Finite first-violation cover. The exported inequalities are search targets."""
from index import *
from collections import Counter
sys.path.insert(0,str(tree/'push'/'structure'))
from domains import bounds
gr=adj(forced)
group=list(cl.maps(gr,gr))
assert len(group)==8
def act(h,e):return tuple(sorted(h[i] for i in e))
def images(h,src):return {act(h,e) for e in src}
templates=[forced|{e[x]for x,e in zip(m,links)}for m in itertools.product(range(2),repeat=5)]
k=10**10
raw={e:int((g[e[0],e[1]]*k+A('.5')).lower().floor().unique_fmpz())for e in p}
ref={e:min(raw[act(h,e)]for h in group)for e in p}
assert all(abs(g[e[0],e[1]]-A(ref[e])/k)<A('1e-9')for e in p)
assert all(images(h,possible)==possible and all(images(h,a) in templates for a in templates) for h in group)
def domain(edges):
    mat=[sum(1<<j for j in c)for c in adj(edges)]
    return {e:tuple(i*(k//10**6) for i in bounds(mat,*e))for e in p}
D=[domain(edges) for edges in templates]
orbits=sorted({min(act(h,e)for h in group)for e in p})
assert all(ref[e]==ref[act(h,e)]for e in p for h in group)
# All entries are rational multiples of 10^-10. Each permitted slab
# includes the endpoint and any ties for the largest coordinate.
threshold=1199999990
branches=[]
for e in orbits:
    for s in [-1,1]:
        ids=[]
        for i,b in enumerate(D):
            hi=s*(b[e][int(s>0)]-ref[e])
            lower=max(threshold,max(max(u-ref[q],ref[q]-v)for q,(u,v)in b.items()))
            if hi>=lower and all(u<=v for u,v in b.values()):ids.append(i)
        if ids:
            branches.append([list(e),s,ids])
print('Symmetric pair orbits',len(orbits),'possible signed maxima',len(branches),'of',2*len(orbits))
print('Before grouping by signed pair, admissible incidence count',sum(len(q[-1])for q in branches))
print('Active signed maxima by reference product band',Counter('strong'if tuple(e) in forced else 'diagonal' if tuple(e) in swing else 'other' for e,sgn,t in branches))
payload={'denominator':k,'endpoint':threshold,'center':[ref[e] for e in p],'branches':branches}
s=json.dumps(payload,separators=(',',':'))+'\n'
f=here/'outside.json'
if '--generate' in sys.argv:f.write_text(s)
else:assert f.read_text()==s
