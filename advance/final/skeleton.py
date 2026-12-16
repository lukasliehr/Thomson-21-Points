"""Find a common spanning subgraph by choosing labels on every surviving triangulation."""
import sys,json,time,itertools
from pathlib import Path
from collections import defaultdict,Counter
here=Path(__file__).resolve().parent
tree=here.parents[1]
sys.path.insert(0,str(tree/'push/core'))
from index import cl,exact,sig
def read(f):return [cl.g6(r)for r in (tree/f).read_bytes().splitlines()]
def flips(a):
    for i in range(21):
        if len(a[i])<=4:continue
        for j in sorted(a[i]):
            if i>=j or len(a[j])<=4:continue
            u,v=sorted(a[i]&a[j])
            if v in a[u] or (a[u]&a[v])!={i,j}:continue
            b=list(a)
            b[i]=a[i]-{j};b[j]=a[j]-{i}
            b[u]=a[u]|{v};b[v]=a[v]|{u}
            yield [i,j,u,v],b
def gen(t):
    yield t
    for m,b in flips(t):
        yield b
        for n,c in flips(b):
            if m[:2]!=n[2:] and (m[0]<n[0]or set(m)&set(n)):yield c
ts=read('advance/compact/open.g6')
a=exact[14]
edges=[(i,j)for i in range(21)for j in range(i+1,21)if j in a[i]]
Q=defaultdict(list)
start=time.monotonic()
for b in gen(a):Q[sig(b)].append(b)
data=[]
for i,t in enumerate(ts):
    opts={}
    for b in gen(t):
        for c in Q.get(sig(b),[]):
            for m in cl.maps(c,b):
                loss=sum(1<<j for j,(u,v)in enumerate(edges)if m[u]not in t[m[v]])
                opts[loss]=m
    sm=[]
    for v in sorted(opts,key=int.bit_count):
        if not any(w&v==w for w in sm):sm.append(v)
    print(i,len(opts),len(sm),round(time.monotonic()-start,1),flush=True)
    data.append({k:opts[k]for k in sm})
Path('options.json').write_text(json.dumps(data))
