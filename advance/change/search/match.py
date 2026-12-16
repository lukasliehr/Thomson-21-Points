from closing import *
from orbits import edges,adj
import test
def masks(r,D):
    f=[int(i not in D['weak'])for i in range(57)]
    a=adj(r);E=edges(r)
    b=[1]*210
    ps=list(itertools.combinations(range(21),2))
    for k in D['marked']:
        u,v=E[k];p,q=sorted(a[u]&a[v])
        b[ps.index((p,q))]=0
    return f,b
def strict_bound(r,x):
    val,tb=c.assess(r,x,b'')
    for row in tb:
        m=min(row)
        for k in [3,5,6]:row[k]+=1<<60
        val+=min(row)-m
    return val,tb
def op(j):
    r=rows[j];idx=full.index(r);fs=c.faces(r)
    D=json.loads(Path('allowed.json').read_text())[j];f,m=masks(r,D)
    b=np.array(m,'i')
    for lib in [test.lib,c.lib]:lib.setforbid(b.ctypes.data)
    test.lib.setprice(0,0,1)
    pool=[];vec=[]
    y=np.load(f'../difficult/ref/{idx:03d}.npy')[-1].copy();y[988]=0
    for h in [[500,1250,950,520,0],[0,900,1750,1450,450]]:
        rep=np.zeros(6);z=np.array(f,'i');steps=np.array(h,'i4')
        test.lib.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,z.ctypes.data,rep.ctypes.data)
        y[988]=0;x=vector(y)
        pool.append(strict_bound(r,x));vec.append(x)
        ok,v,d=run(fs,pool,f)
        print(j,len(pool),ok,round(v/2**52,8),round(float(rep[-1]),8),f.count(1),f.count(2),flush=True)
        if ok:break
    Path(f'match/j{j}').write_bytes(b''.join(vec));np.save(f'match/y{j}',y)
if __name__=='__main__':
    setup()
    with mp.get_context('fork').Pool(10)as team:team.map(op,range(25),chunksize=1)
