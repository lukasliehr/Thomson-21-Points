"""Find short explicit paths for the entire open stream."""
import sys,json,itertools
from pathlib import Path
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
tree=here.parents[1]
sys.path.insert(0,str(tree/'push/core'))
from index import sig,cl,exact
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
def prove(data):
    count=0;h=Counter();H=Counter()
    for j,item in enumerate(data):
        assert item is not None
        idx,path,q=item
        assert 0<=idx<36 and sorted(q)==list(range(21))
        b=exact[idx]
        for move in path:
            choices=[graph for name,graph in flips(b)if move==name]
            assert len(choices)==1
            b=choices[0]
        assert all({q[v] for v in b[i]}==pending[j][q[i]] for i in range(21))
        h[len(path)]+=1;H[idx]+=1
        count+=1
    print('Exact endpoint isomorphisms checked',count,'path lengths',h,'anchors',H)
    print('Still without a short path',[j for j,t in enumerate(data) if t is None])
pending=read(sys.argv[1])
out=Path(sys.argv[2])
if '--fit' in sys.argv:
    data=[{} for _ in pending]
    index={}
    for i,b in enumerate(pending):index.setdefault(sig(b),[]).append(i)
    def match(j,path,a):
        for v in index.get(sig(a),[]):
            if j in data[v]:continue
            q=next(cl.maps(a,pending[v]),None)
            if q is not None:data[v][j]=[j,path,q]
    for j,a in enumerate(exact):
        match(j,[],a)
        for move,b in flips(a):match(j,[move],b)
        for move,b in flips(a):
            for m2,c in flips(b):
                match(j,[move,m2],c)
    print('To 14 in two',sum(14 in o for o in data))
    print('To 9 in two',sum(9 in o for o in data))
    sets={}
    allids=list(range(36));few=[8,9,10,11,13,14,18,29,30]
    for d,tag,ids in [(1,'one',allids),(2,'two',allids),(1,'core1',few),(2,'core2',few),(2,'free',[14,9,29]),(2,'pair',[14,9]),(2,'paired',[14,30])]:
        reduced=[{j:t for j,t in row.items()if j in ids and len(t[1])<=d}for row in data]
        if not all(reduced):
            print(tag,'outside',[i for i,t in enumerate(reduced)if not t])
            continue
        masks=[sum(1<<j for j,d in enumerate(reduced) if i in d) for i in range(36)]
        full=(1<<len(reduced))-1
        best=list(range(36));seen={}
        def search(r,sel):
            global best
            if not r:
                if len(sel)<len(best):best=sel
                return
            if len(sel)>=len(best)-1 or seen.get(r,100)<=len(sel):return
            seen[r]=len(sel)
            j=min((i for i in range(len(reduced))if (r>>i)&1),key=lambda i:len(reduced[i]))
            for v in sorted(reduced[j],key=lambda v:-(r&masks[v]).bit_count()):
                search(r&~masks[v],sel+[v])
        search(full,[])
        cover=[min((d[k]for k in best if k in d),key=lambda t:(len(t[1]),t[0]))for d in reduced]
        sets[tag]=cover
    out.write_text(json.dumps(sets,separators=(',',':'))+'\n')
sets=json.loads(out.read_text())
for name,q in sets.items():
    assert len(q)==len(pending)
    print(name,end=' ')
    prove(q)
