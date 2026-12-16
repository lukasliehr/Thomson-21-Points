import numpy as np
import ctypes as ct
from pathlib import Path
import sys,time
lib=ct.CDLL(str(Path(__file__).with_name('check.so').resolve()))
lib.proof.restype=ct.c_int64;lib.proof.argtypes=[ct.c_void_p,ct.c_void_p]
lib.read_table.restype=None;lib.read_table.argtypes=[ct.c_char_p]
lib.read_boundary.restype=None;lib.read_boundary.argtypes=[ct.c_char_p]
def check(rows,x):
    x=np.ascontiguousarray(x,dtype=float)
    x[:,987:991]**=2
    amp=np.maximum.reduce([np.ones(len(x)),np.abs(x[:,:525]).max(1)**2,np.abs(x[:,525:1106]).max(1),(x[:,:525].reshape(-1,25,21)**2).sum(1).max(1)/6])
    x[:,991]=1
    x[:,:525]/=np.sqrt(amp[:,None]);x[:,525:]/=amp[:,None]
    xi=np.ascontiguousarray(np.rint(x*(1<<24)),dtype=np.int32)
    return np.array([lib.proof(r.ctypes.data,v.ctypes.data)for r,v in zip(rows,xi)],float)/(1<<52)
if __name__=='__main__':
    for fn in sys.argv[1:]:
        data=np.load(fn); rows=data['rows']; vals=data['vals']; scores=data['score']
        print('---',fn,flush=True)
        for t in (12,18,24,36):
            lib.read_table(str(next(Path('.').glob(f'tab{t}-*.bin'))).encode())
            lib.read_boundary(f"bd{t}.bin".encode())
            for s in (2,3,4):
                tt=time.process_time()
                sc=check(rows,vals[:,s].copy())
                dt=(time.process_time()-tt)*1000/len(rows)
                print(t,s,'ms',round(dt,3),'rate',np.mean(sc>0).round(3),'q',np.percentile(sc,[1,5,50,95]).round(3),'median loss',round(float(np.median(scores[:,s]-sc)),3),flush=True)
