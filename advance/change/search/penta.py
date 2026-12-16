from campaign import *
from orbits import pentagons
def job(arg):
    j,e,k=arg; r=rows[j]; idx=full.index(r)
    start=time.process_time()
    test.lib.setprice(0,0,1);c.lib.setprice(0,0,1)
    y=np.load(f'../difficult/ref/{idx:03d}.npy')[-1].copy();y[988]=0
    z=np.array(fi[j],'i4');z[e]=z[k]=2
    for i in pairs[j][e,k]:z[i]=1
    steps=np.array([530,490,0,0,0],'i4');rep=np.zeros(6)
    test.lib.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,z.ctypes.data,rep.ctypes.data)
    y[988]=0
    x=vector(y)
    vc=c.assess(r,x,b'')
    fixed=z.tolist();ok,val,d=run(c.faces(r),[vc],fixed)
    print(j,e,k,ok,round(val/2**52,6),round(float(rep[-1]),6),round(time.process_time()-start,2),flush=True)
    return bytes([j,e,k])+x if ok else b''
if __name__=='__main__':
    init()
    obs=[orbits(r)for r in rows];fi=[[0]*57 for r in rows];closed=set()
    for name in ['early','late']:
        for line in Path(name+'.txt').read_text().splitlines():
            j,e=map(int,line.split())
            if e==-1:closed.add(j)
            else:
                for u in obs[j][e]:fi[j][u]=1
    pairs=[pentagons(r,f)for r,f in zip(rows,fi)]
    jobs=[(j,e,k)for j,D in enumerate(pairs)if j not in closed for e,k in D]
    print('Jobs',len(jobs),flush=True)
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',12)))as team:w=team.map(job,jobs,chunksize=1)
    print('Proved',sum(bool(a)for a in w),flush=True)
    Path('penta.xz').write_bytes(lzma.compress(b''.join(w)))
