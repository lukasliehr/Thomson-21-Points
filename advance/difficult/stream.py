"""Numerical proposal and integer comparison on another .g6 stream, using prepared scratch libraries."""
import sys,os,ctypes as ct,time,lzma,multiprocessing as mp
from pathlib import Path
import numpy as np
import importlib.util
spec=importlib.util.spec_from_file_location("difficult_check",Path(__file__).with_name("check.py"))
c=importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
base=Path(__file__).resolve().parent
src=Path(sys.argv[1]).absolute();dest=Path(sys.argv[2]).absolute()
dest.mkdir(exist_ok=True,parents=True)
sys.path.insert(0,str(base.parents[1]/'push/tail'))
import record
from price import run
os.chdir(os.getenv('DIFLIB',base))
def launch():
    global model
    model=ct.CDLL('./model.so')
    model.warm.argtypes=[ct.c_void_p]*5;model.warm.restype=ct.c_int
    model.config_fast.argtypes=[ct.c_void_p];model.config_fast.restype=None
    model.init_warm.restype=None
    params=np.array([.025,.135,.42,.55,.048,0.,.005,.00024,.000055,24,1.,0.,1.,-1.,.000015,1.])
    model.config_fast(params.ctypes.data);model.init_warm()
def warm(r,x,f,schedule=(0,1500,1300,650,0)):
    y=np.zeros(1391)
    y[:len(x)]=x
    steps=np.array(schedule,'i4')
    report=np.zeros(6)
    fixed=np.array(f,'i4')
    n=model.warm(ct.create_string_buffer(r),steps.ctypes.data,y.ctypes.data,fixed.ctypes.data,report.ctypes.data)
    return y,report
def vector(x):
    assert np.isfinite(x).all() and np.abs(x).max()<50
    y=x[:1334].copy()
    amp=max(1.,np.abs(y[:525]).max()**2,np.abs(y[525:]).max(),(y[:525].reshape(25,21)**2).sum(0).max()/6)
    y[:525]/=np.sqrt(amp);y[525:]/=amp
    return np.rint(y*(1<<24)).astype('<i4').tobytes()

def setup():
    os.chdir('strict');c.init();os.chdir('..')
    launch()
    j=6 if os.getenv('LONG') else 5
    record.scripts[j]='./opt';record.init(j)
    if os.getenv('MSG'):
        global msglib
        msglib=ct.CDLL('./msg.so')
        for f,name in [(msglib.read_table,b'tab96-640.bin'),(msglib.read_boundary,b'bd96.bin'),(msglib.read_extra,b'extra96.bin')]:
            f.argtypes=[ct.c_char_p];f.restype=None;f(name)
        msglib.discovery.argtypes=[ct.c_void_p]*3+[ct.c_int,ct.c_void_p,ct.c_int];msglib.discovery.restype=ct.c_int
def job(pair):
    i,r=pair;t=time.process_time()
    fn=dest/f'{i:06d}.xz'
    if fn.exists():
        d=lzma.decompress(fn.read_bytes());assert d[:37]==r;return d
    fs=c.faces(r)
    x=record.suggest(r)[0][37:];a=np.frombuffer(x,'i4')/2**24
    a[:525]/=np.sqrt(a[991]);a[525:]/=a[991]
    f=[0]*57;vc=[];vec=[]
    it=(0,2600,1700,690,0)if os.getenv('LONG')else (0,1450,1250,440,0)
    y,rep=warm(r,a,f,it)
    def test(y,h=b''):
        x=vector(y);v=c.assess(r,x,h)
        vc.append(v);vec.append((x,h))
        return run(fs,vc,f)
    ok,v,d=test(y)
    if not ok and os.getenv('MSG'):
        x=vector(y);sh=np.zeros((57,96),'i4');z=np.array(f,'i4')
        msglib.discovery(ct.create_string_buffer(r),ct.create_string_buffer(x),z.ctypes.data,15,sh.ctypes.data,4)
        ok,v,d=test(y,sh.tobytes())
    if not ok and any(f):
        y1,rep=warm(r,y,f,(500,950,1300,600,0))
        ok,v,d=test(y1)
    if ok:
        for j in range(len(vec)):
            if c.test(fs,[vc[j]],[]):vec=[vec[j]];break
        else:assert c.test(fs,vc,[])
    else:vec=[]
    out=r+bytes([len(vec),0])
    for x,h in vec:out+=bytes([int(bool(h))])+x+h
    print(i,ok,round(v/2**52,7),f.count(1),f.count(2),'cpu',round(time.process_time()-t,3),flush=True)
    tmp=fn.with_suffix('.tmp');tmp.write_bytes(lzma.compress(out,preset=1));os.replace(tmp,fn)
    return out
if __name__=='__main__':
    rows=src.read_bytes().splitlines(keepends=True)
    assert all(len(r)==37 for r in rows)
    t=time.monotonic();setup()
    with mp.get_context('fork').Pool(int(os.getenv('WORKERS',8)))as team:
        data=team.map(job,enumerate(rows),chunksize=1)
    (dest/'cert.xz').write_bytes(lzma.compress(b''.join(data)))
    left=[d[:37]for d in data if not d[37]]
    (dest/'open.g6').write_bytes(b''.join(left))
    print(len(rows),'->',len(left),'wall',round(time.monotonic()-t,3))
