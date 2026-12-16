"""Find short diagonal-flip paths from the 36 exact-contact anchors to the 145 open families.
Only the final permutations and paths, never a distance claim, are used for coverage."""
from index import *
from collections import Counter
import lzma
six=read('push/force/reduced.g6')
one=read('push/one/bits/open.g6')
pending=six+one
assert len(pending)==145
dest=here/'atlas.json'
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
        if item is None:continue
        idx,path,q=item
        assert 0<=idx<36 and sorted(q)==list(range(21))
        b=exact[idx]
        for move in path:
            choices=[graph for name,graph in flips(b)if move==name]
            assert len(choices)==1
            b=choices[0]
        assert all({q[v] for v in b[i]}==pending[j][q[i]] for i in range(21))
        h[len(path)]+=1;H[(j<57,len(path))]+=1
        count+=1
    print('Exact endpoint isomorphisms checked',count,'path lengths',h,'split by degree six',H)
    print('Still without a short path',[j for j,t in enumerate(data) if t is None])
if '--generate' in sys.argv:
    data=[None]*len(pending)
    index={}
    for i,b in enumerate(pending):index.setdefault(sig(b),[]).append(i)
    def match(j,path,a):
        perm=sig(a)
        for v in index.get(perm,[]):
            if data[v] is not None:continue
            q=next(cl.maps(a,pending[v]),None)
            if q is not None:data[v]=[j,path,q]
    for j,a in enumerate(exact):match(j,[],a)
    for j,a in enumerate(exact):
        for move,b in flips(a):match(j,[move],b)
    for j,a in enumerate(exact):
        for move,b in flips(a):
            for m2,c in flips(b):
                if len(max(c,key=len))<=7 and sum(len(y)==7 for y in c)<=1:match(j,[move,m2],c)
    print('Families covered by paths of length at most two',len(data)-data.count(None))
    dest.write_text(json.dumps(data,separators=(',',':'))+'\n')
data=json.loads(dest.read_text())
assert len(data)==145
prove(data)
