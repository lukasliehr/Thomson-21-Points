"""Find short explicit paths to a single template by meeting in the middle."""
from atlas import flips,exact,pending,prove,sig,cl,here,sys,json
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
out=here/'single.json'
def paths(a,r):
    yield [],a
    if r:
        for x,b in flips(a):
            yield [x],b
            if r>=2:
                for y,c in flips(b):
                    if x[:2]!=y[2:]:yield [x,y],c
def join(idx,a,table,depth):
    for back,b in paths(a,depth):
        for start,path,c in table.get(sig(b),[]):
            v=next(cl.maps(c,b),None)
            if v is not None:
                h=[v.index(i)for i in range(21)]
                p2=[sorted([h[k],h[l]])+sorted([h[i],h[j]]) for i,j,k,l in reversed(back)]
                return [start,path+p2,v]
if '--fit' in sys.argv:
    table={}
    for idx in [14]:
        for path,c in paths(exact[idx],2):table.setdefault(sig(c),[]).append((idx,path,c))
    data=[join(i,a,table,2)for i,a in enumerate(pending)]
    print('Not found at radius 4',[i for i,t in enumerate(data) if t is None])
    out.write_text(json.dumps(data,separators=(',',':'))+'\n')
data=json.loads(out.read_text());assert len(data)==145
assert all(t and t[0]==14 and len(t[1])<=4 for t in data)
prove(data)
