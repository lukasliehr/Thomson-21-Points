"""Cross-reference survivors and validate previously supplied two-flip assignments on them."""
import sys,json
from collections import Counter
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
tree=base.parents[1]
def rows(p):return (tree/p).read_bytes().splitlines()
def graph(r):
    bits=''.join(format(t-63,'06b')for t in r[1:])
    return {(i,j)for j in range(21)for i in range(j) if bits[j*(j-1)//2+i]=='1'}
start=rows('push/force/reduced.g6')+rows('push/one/bits/open.g6')
end=rows(base/'six.g6')+rows(base/'one.g6')
exact=rows('hinges/after.g6')
ids=[start.index(r)for r in end]
assert ids==sorted(set(ids))
print('Combined indices',ids)
print('Exact input rows in order', [exact.index(r) if r in exact else None for r in end])
assert all(r in end for r in rows('push/hard/left.g6'))
for fname,centers in [('free',{9,14,29}),('both',{9,11,13,14,30}),('map14-30',{14,30})]:
    h=Counter();w=Counter()
    if fname=='map14-30':
        data=json.loads((base/'map14-30.json').read_text())
        assert len(data)==len(end)
        which=range(len(end))
    else:
        data=json.loads((tree/f'push/core/{fname}.json').read_text())
        which=ids
    for i,r in zip(which,end):
        t,path,q=data[i]
        assert t in centers and len(path)<=2 and sorted(q)==list(range(21))
        b=graph(exact[t])
        def adj(j):return {v for a in b if j in a for v in a if v!=j}
        for a,c,d,e in path:
            assert a<c and d<e and (a,c) in b and (d,e)not in b and len(adj(a))>4 and len(adj(c))>4
            assert adj(a)&adj(c)=={d,e} and adj(d)&adj(e)=={a,c}
            b.remove((a,c));b.add((d,e))
        assert {tuple(sorted((q[a],q[c])))for a,c in b}==graph(r)
        h[t]+=1;w[len(path)]+=1
    print('PASS',fname,'centers',dict(sorted(h.items())),'path lengths',dict(sorted(w.items())))
