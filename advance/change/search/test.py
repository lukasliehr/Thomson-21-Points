from pathlib import Path
import numpy as np,ctypes as ct,os,sys,time,itertools,multiprocessing as mp
sys.path.insert(0,str(Path('../difficult').resolve()))
import checker as c
from price import run
from do import vector
def init():
    global lib
    lib=ct.CDLL('./cap.so');lib.warm.argtypes=[ct.c_void_p]*5;lib.warm.restype=ct.c_int
    lib.config_fast.argtypes=[ct.c_void_p];lib.config_fast.restype=None
    lib.init_warm.restype=None
    params=np.array([.025,.135,.42,.55,.048,0.,.005,.00024,.000055,24,1.,0.,1.,-1.,.000015,1.])
    lib.config_fast(params.ctypes.data);lib.init_warm()
    c.init()
    for f in [lib,c.lib]:
        f.setprice.argtypes=[ct.c_int]*3;f.setprice.restype=None
def solve(item):
    j,u,v,k=item
    row=rows[j]
    idx=full.index(row)
    start=time.process_time()
    lib.setprice(u,v,k);c.lib.setprice(u,v,k)
    z=np.load(f'../difficult/ref/{idx:03d}.npy')[-1]
    y=z.copy();y[988]=.00015
    fixed=np.zeros(57,'i4')
    steps=np.array([0,1450,1250,440,0],'i4');rep=np.zeros(6)
    lib.warm(ct.create_string_buffer(row),steps.ctypes.data,y.ctypes.data,fixed.ctypes.data,rep.ctypes.data)
    x=vector(y)
    vc=c.assess(row,x,b'')
    fixed=[0]*57;ok,val,d=run(c.faces(row),[vc],fixed)
    print(j,u,v,k,ok,round(val/2**52,6),'coeff',round(float(y[988]),6),'raw',round(float(rep[-1]),6),round(time.process_time()-start,2),flush=True)
rows=Path('../compact/end/open.g6').read_bytes().splitlines(keepends=True)
full=Path('../difficult/in.g6').read_bytes().splitlines(keepends=True)
if __name__=='__main__':
    init()
    with mp.get_context('fork').Pool(9)as pool:pool.map(solve,[(j,u,v,k)for j in [8,4,0,24]for u,v,k in [(1,1,6),(1,0,4),(0,1,3)]],chunksize=1)
