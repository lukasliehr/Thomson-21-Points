"""Reproduce the screened schedules and retain just the confirming integers."""
import os,multiprocessing as mp,ctypes as ct,sys,lzma
from pathlib import Path
import numpy as np
from time import process_time,monotonic
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions and little endian required')
def rows(name):return Path(name).read_bytes().splitlines(keepends=True)
tunes=[
  (.020,.85,.001,.00020,.000032,0),
  (.020,.7,.001,.00019,.000027,0),
  (.020,.7,.001,.00019,.000027,0),
  (.010,.54,.00085,.00018,.000027,-.00015),
  (.020,.7,.001,.00019,.000027,0),(.020,.7,.001,.00019,.000027,0),(.010,.6,.00075,.00017,.000027,0)]
scripts=['../diagonal/opt','../diagonal/fine','../order/opt','../order/opt','../order/relax','../order/repair','../order/repair']
def init(j):
    global opt,sched,size
    size=1163 if j<2 else 1220
    opt=ct.CDLL(scripts[j]+'.so')
    opt.suggest.argtypes=[ct.c_void_p]*3;opt.suggest.restype=ct.c_int
    opt.config_fast.argtypes=[ct.c_void_p];opt.config_fast.restype=None
    opt.init_fast.restype=None
    params=np.array([.025,.135,.42,.08,.048,0.,.005,.00024,.000055,19,1.,0.,1.,-1.,.000015,1.])
    params[[5,3,7,8,14,11]]=tunes[j]
    opt.config_fast(params.ctypes.data);opt.init_fast()
    sched=np.array([36,12,950,1050,1300,1,1] if j==0 else [54 if j==4 else 36,32 if j==4 else 12,1350,1900,2400,1,1],'i')
    if j==5:sched[:5]=[36,12,780,1100,1680]
    if j==6:sched[:5]=[36,12,1350,2500,4200]
def suggest(r):
    start=process_time()
    b=np.frombuffer(r,'u1');x=np.zeros(1220)
    opt.suggest(b.ctypes.data,sched.ctypes.data,x.ctypes.data)
    assert np.isfinite(x).all() and np.abs(x).max()<50
    x[987:991]**=2;x[1106:]**=2
    amp=max(1.,np.abs(x[:525]).max()**2,np.abs(x[525:]).max(),(x[:525].reshape(25,21)**2).sum(0).max()/6)
    x[991]=1
    x[:525]/=np.sqrt(amp);x[525:]/=amp
    assert np.abs(x).max()<=1.00000001
    v=np.rint(x*(1<<24)).astype('<i4')
    return r+v.tobytes(),process_time()-start
if __name__=='__main__':
    os.chdir(Path(__file__).resolve().parent)
    pool=rows('../diagonal/after3.g6')+rows('../six/r4.g6')
    assert len(set(pool))==len(pool)==559
    files=['../diagonal/total5.g6','../diagonal/pass5.g6','../order/pass6.g6','../order/pass7.g6','../order/pass8.g6','../order/pass9.g6','../order/pass10.g6']
    for j,f in enumerate(files):
        left=rows(f);inp=[r for r in pool if r not in left]
        assert [r for r in pool if r in left]==left
        if j<int(os.getenv('START','0')):
            pool=left;continue
        start=monotonic()
        with mp.get_context('fork').Pool(int(os.getenv('WORKERS',8)),initializer=init,initargs=(j,)) as team:
            data=team.map(suggest,inp,chunksize=1)
        out=b''.join(b for b,t in data)
        print(j,len(inp),'CPU %.2f wall %.2f'%(sum(t for b,t in data),monotonic()-start),flush=True)
        Path(f'data{j}.xz').write_bytes(lzma.compress(out))
        pool=left
