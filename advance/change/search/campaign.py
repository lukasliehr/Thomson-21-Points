"""Numerical proposal experiment. All retained vectors require ordinary scalar verification."""
from test import *
import test,lzma
from orbits import orbits
def evaluate(job):
    j,e=job
    row=rows[j]; idx=full.index(row)
    start=time.process_time()
    test.lib.setprice(0,0,1);c.lib.setprice(0,0,1)
    y=np.load(f'../difficult/ref/{idx:03d}.npy')[-1].copy()
    y[988]=0
    fixed=np.array(fixes[j],'i4')
    if e>=0:fixed[e]=2
    steps=np.array(schedule,'i4');rep=np.zeros(6)
    test.lib.warm(ct.create_string_buffer(row),steps.ctypes.data,y.ctypes.data,fixed.ctypes.data,rep.ctypes.data)
    y[988]=0
    x=vector(y)
    vc=c.assess(row,x,b'')
    fixed=fixed.tolist();ok,val,d=run(c.faces(row),[vc],fixed)
    print(j,e,ok,round(val/2**52,6),round(float(rep[-1]),6),round(time.process_time()-start,2),flush=True)
    return (j,e,x if ok else b'',val)
def read_previous(name):
    for line in Path(name+'.txt').read_text().splitlines():
        j,e=map(int,line.split())
        if e==-1:closed.add(j)
        else:
            for u in obs[j][e]:fixes[j][u]=1
if __name__=='__main__':
    init()
    obs=[orbits(r)for r in rows];fixes=[[0]*57 for r in rows];closed=set()
    target=sys.argv[1]
    for name in sys.argv[2:]:read_previous(name)
    schedule={'early':[340,310,0,0,0],'late':[520,690,290,0,0],'end':[0,1200,1700,600,0]}[target]
    jobs=[]
    for j,r in enumerate(rows):
        if j in closed:continue
        if target!='early':jobs.append((j,-1))
        jobs.extend((j,e) for e in obs[j]if not fixes[j][e])
    print('Jobs',len(jobs),flush=True)
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',16)))as pool:out=pool.map(evaluate,jobs,chunksize=1)
    good=[(j,e,x)for j,e,x,v in out if x]
    w=b''.join(bytes([j,e+1])+x for j,e,x in good)
    Path(target+'.xz').write_bytes(lzma.compress(w))
    Path(target+'.txt').write_text(''.join(f'{j} {e}\n'for j,e,x in good))
    read_previous(target)
    print('Accepted',len(good),'closed',sorted(closed),'forced',sum(sum(f)for f in fixes),[sum(f)for f in fixes],flush=True)
