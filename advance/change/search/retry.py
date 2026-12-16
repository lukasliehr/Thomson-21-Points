from penta import *
from orbits import edges,adj
def case(arg):
    j,e,k=arg; r=rows[j]; idx=full.index(r)
    start=time.process_time()
    test.lib.setprice(0,0,1);c.lib.setprice(0,0,1)
    y=np.load(f'../difficult/ref/{idx:03d}.npy')[-1].copy();y[988]=0
    z=np.array(fi[j],'i4');z[e]=z[k]=2
    for i in pairs[j][e,k]:z[i]=1
    E=edges(r)
    root=next(iter(set(E[e])&set(E[k])))
    if len(adj(r)[root])==4:
        print(j,e,k,'topological',flush=True)
        return b''
    for i in range(21):
        if len(adj(r)[i])-int(i in E[e])-int(i in E[k])==3:
            for a,h in enumerate(E):
                if i in h and z[a]!=2:z[a]=1
    rep=np.zeros(6)
    out=[];Q=[];fixed=z.tolist();fs=c.faces(r)
    for it in [[700,1550,1310,500,0],[0,900,1650,1200,0]]:
        steps=np.array(it,'i4')
        z=np.array(fixed,'i4')
        test.lib.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,z.ctypes.data,rep.ctypes.data)
        y[988]=0
        x=vector(y)
        vc=c.assess(r,x,b'')
        Q.append(vc);out.append(x)
        ok,val,d=run(fs,Q,fixed)
        print(j,e,k,len(Q),ok,round(val/2**52,6),round(float(rep[-1]),6),round(time.process_time()-start,2),flush=True)
        if ok:return bytes([j,e,k,len(out)])+b''.join(out)
    np.save(f'pen{j}-{e}-{k}',y)
    return b''
if __name__=='__main__':
    init()
    obs=[orbits(r)for r in rows];fi=[[0]*57 for r in rows]
    for name in ['early','late']:
        for line in Path(name+'.txt').read_text().splitlines():
            j,e=map(int,line.split())
            for u in obs[j][e]:fi[j][u]=1
    pairs=[pentagons(r,f)for r,f in zip(rows,fi)]
    jobs=[tuple(map(int,l.split()[:3]))for l in Path('penta.log').read_text().splitlines()if 'False'in l]
    print('Jobs',len(jobs),flush=True)
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',10)))as team:w=team.map(case,jobs,chunksize=1)
    print('Proved',sum(bool(a)for a in w),flush=True)
    Path('retry.xz').write_bytes(lzma.compress(b''.join(w)))
