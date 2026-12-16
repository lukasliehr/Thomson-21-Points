"""Directed verification on all 36 remaining triangulations and any nonedge subboxes."""
import numpy as np,ctypes as ct,sys,time,json
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
lib=ct.CDLL('./strict.so')
lib.prove.argtypes=[ct.c_void_p]*3
lib.prove.restype=ct.c_int64
lib.init_checker.argtypes=[ct.c_int]
lib.init_checker.restype=None
lib.init_checker(192)
data=np.fromfile('cases.g6',dtype='u1').reshape(-1,37)
assert len(data)==36
def asint(x):
    assert x.shape==(1458,) and np.all(np.isfinite(x))
    a=np.rint(x*(1<<26))
    assert np.abs(a).max()<2**31
    return a.astype('i4')
def check(j,ix,box=None):
    if box is None:box=np.tile([[0,2048]],(210,1))
    v=np.ascontiguousarray(ix,dtype='i4')
    assert v.shape==(1458,) and np.array_equal(ix,v)
    box=np.ascontiguousarray(box,'i4')
    assert box.shape==(210,2)
    return lib.prove(data[j].ctypes.data,v.ctypes.data,box.ctypes.data)
if __name__=='__main__':
    n=0
    for j in range(36):
        f=np.load(f'new{j}.npz');x=asint(f['x'])
        start=time.process_time()
        margin=check(j,x)
        print(j,'margin',round(margin/2**54,9),'estimate',round(f['r'][-1],8),'ms',round(1000*(time.process_time()-start),3),flush=True)
        if margin>0:
            n+=1
            np.save(f'base{j}',x)
    print('PASS',n)
