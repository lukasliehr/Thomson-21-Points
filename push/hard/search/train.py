"""Generate and score multi-term hinge witnesses. Numerical, requires separate verification."""
import ctypes as C,time,numpy as np,sys,json
from pathlib import Path
from multiprocessing import get_context
lib=C.CDLL('./opt.so')
lib.start()
lib.run.argtypes=[C.c_void_p]*6;lib.run.restype=C.c_int
records=np.fromfile('cases.g6',dtype='u1').reshape(-1,37)
def prior():
    orig=Path('../../spectral/recorded-refined-left.g6').read_bytes().splitlines()
    result=[]
    for r in records:
        i=orig.index(r.tobytes()[:-1])
        f=Path('../../hinges')/f'gap44-{i}.json'
        sol=json.loads(f.read_text());assert sol['g6'].encode()==orig[i]
        x=np.array(sol['x'])/2**24
        z=np.random.default_rng(i).normal(size=(44,21))*.0018
        j=k=0
        for a,b in zip([9,3,4,3,2,4],[9,6,6,5,4,4]):
            z[k:k+a]=x[:525].reshape(-1,21)[j:j+a]
            j+=a;k+=b
        result.append(np.r_[z.ravel(),x[525:],np.zeros(114)])
    return np.array(result)
def solve(j,wt,sched=(300,500,700,780,650,1),b=None):
    if b is None:b=np.tile(np.array([[0.,1.]]),(210,1))
    rep=np.empty(6)
    p=np.zeros_like(b)
    x=wt.copy()
    steps=np.array(sched,'i4')
    n=lib.run(*[q.ctypes.data for q in (records[j],steps,b,x,rep,p)])
    assert len(x)==n
    return rep,x,p
def one(j):
    t=time.process_time();r,x,p=solve(j,pri[j])
    print(j,np.round(r,7),round(time.process_time()-t,3),'pivot',np.argsort(-p[:,0])[:3],p[p[:,0].argmax()],flush=True)
    np.savez(f'new{j}',x=x,p=p,r=r)
if __name__=='__main__':
    pri=prior()
    with get_context('fork').Pool(int(sys.argv[1])) as pool:
        pool.map(one,list(reversed(range(36))))
