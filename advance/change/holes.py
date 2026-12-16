"""Check the pentagon implications on the remaining pairs of weak edges."""
from verify import *
from orbits import actions,pentagons
def verifyhole(item):
    j,e,k,vec=item
    row=rows[j];names=edges(row)
    x=[1]*57
    for i in allowed[j]:x[i]=0
    assert e<k and (e,k) in possible[j] and not x[e] and not x[k]
    x[e]=x[k]=2
    for i in possible[j][e,k]:x[i]=1
    # In R, both weak diagonals are removed. A vertex at degree 3
    # already cannot lose another edge, weak or retained marked.
    deg=[len(q)for q in adj(row)]
    for eid in (e,k):
        for v in names[eid]:deg[v]-=1
    assert min(deg)>=3
    for i,(u,v)in enumerate(names):
        if x[i]!=2 and min(deg[u],deg[v])==3:x[i]=1
    s=time.process_time()
    b=[c.assess(row,z,b'')for z in vec]
    ok,val,d=run(c.faces(row),b,x)
    assert ok,(j,e,k)
    return time.process_time()-s
def readholes(name):
    b=lzma.decompress((here/(name+'.xz')).read_bytes());i=0
    while i<len(b):
        j,e,k=b[i:i+3];i+=3
        n=1
        if name!='penta':n=b[i];i+=1
        assert n in (1,2)
        vec=[b[t:t+5336]for t in range(i,i+n*5336,5336)]
        i+=5336*n
        yield j,e,k,vec
    assert len(b)==i
if __name__=='__main__':
    c.init()
    data=json.loads((here/'allowed.json').read_text())
    assert [t['index']for t in data]==list(range(len(rows)))
    allowed=[t['weak']for t in data]
    possible=[pentagons(r,[int(v not in WW) for v in range(57)])for r,WW in zip(rows,allowed)]
    assert sum(map(len,possible))==158
    available={(j,e,k)for j,D in enumerate(possible)for e,k in D}
    trivial=set()
    for j,e,k in available:
        E=edges(rows[j])
        root,=set(E[e])&set(E[k])
        if len(adj(rows[j])[root])<5:trivial.add((j,e,k))
    print('Initial classes',len(available),'ruled out by degree',len(trivial))
    excluded=set()
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',10)))as pool:
        for name in ['penta','retry']:
            jobs=[job for job in readholes(name)if job[:3]not in trivial]
            start=time.monotonic()
            cost=sum(pool.map(verifyhole,jobs,chunksize=1))
            for j,e,k,vec in jobs:
                assert (j,e,k)in available and (j,e,k)not in excluded
                excluded.add((j,e,k))
            print(name,len(jobs),'CPU %.2f wall %.2f'%(cost,time.monotonic()-start),flush=True)
    left=sorted(available-trivial-excluded)
    print('Remaining',len(left),left)
    if '--save' in sys.argv:(here/'holes.json').write_text(json.dumps(left)+'\n')
    else:assert json.loads((here/'holes.json').read_text())==[list(t)for t in left]
