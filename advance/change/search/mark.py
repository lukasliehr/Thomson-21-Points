from test import *
import test,lzma
from orbits import orbits,adj,edges
def flags(r,e):
    a=adj(r);E=edges(r)
    i,j=E[e];p,q=sorted(a[i]&a[j])
    U=a[p]&a[q]
    if len(U)>=4 or any(not(a[k]&U)for k in U):return None
    t=sorted((k,l)for k,l in E if k in [i,j,p,q]and l in [i,j,p,q])
    assert len(t)==5
    return [E.index(pair)for pair in t]
def task(arg):
    j,e=arg;r=rows[j];idx=full.index(r)
    f=np.array(fixes[j],'i4')
    fs=flags(r,e);assert fs
    for i in fs:f[i]=1
    test.lib.setmark(e);c.lib.setmark(e)
    test.lib.setprice(0,0,1)
    y=np.load(f'../difficult/ref/{idx:03d}.npy')[-1].copy();y[988]=0
    start=time.process_time()
    steps=np.array([410,360,0,0,0],'i4');rep=np.zeros(6)
    test.lib.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,f.ctypes.data,rep.ctypes.data)
    y[988]=0
    x=vector(y);vc=c.assess(r,x,b'')
    fixed=f.tolist();ok,val,d=run(c.faces(r),[vc],fixed)
    print(j,e,ok,round(val/2**52,6),round(float(rep[-1]),6),round(time.process_time()-start,2),flush=True)
    return bytes([j,e])+x if ok else b''
if __name__=='__main__':
    test.lib=ct.CDLL('./mopt.so');test.lib.warm.argtypes=[ct.c_void_p]*5;test.lib.warm.restype=ct.c_int
    test.lib.config_fast.argtypes=[ct.c_void_p];test.lib.config_fast.restype=None
    test.lib.init_warm.restype=None
    params=np.array([.025,.135,.42,.55,.048,0.,.005,.00024,.000055,24,1.,0.,1.,-1.,.000015,1.])
    test.lib.config_fast(params.ctypes.data);test.lib.init_warm()
    os.chdir('marked');c.init();os.chdir('..')
    for lib in [c.lib,test.lib]:
        lib.setmark.argtypes=[ct.c_int];lib.setmark.restype=None
    obs=[orbits(r)for r in rows];fixes=[[0]*57 for r in rows];closed=set()
    for name in sys.argv[2:]:
        for line in Path(name+'.txt').read_text().splitlines():
            j,e=map(int,line.split())
            if e==-1:closed.add(j)
            else:
                for u in obs[j][e]:fixes[j][u]=1
    jobs=[(j,e)for j,r in enumerate(rows)if j not in closed for e in obs[j]if flags(r,e)]
    if sys.argv[1]=='pilot':jobs=jobs[::20]
    print('Jobs',len(jobs),flush=True)
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',14)))as team:
        w=team.map(task,jobs,chunksize=1)
    print('Proved',sum(bool(a)for a in w),flush=True)
    Path(sys.argv[1]+'.xz').write_bytes(lzma.compress(b''.join(w)))
