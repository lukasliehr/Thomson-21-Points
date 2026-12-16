"""One family per input. The integer check is the only success criterion."""
import os,hashlib
assert 'TUNE' not in os.environ
from fast import *
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions required')
cfg=config.copy();cfg[[10,5,3,13,9,7,8,14]]=[1.,.008,.55,-1,12,.00048,.00011,.00007]
cfg[12]=.5
opt.config_fast(cfg.ctypes.data)
def phase(src,dest,n,a,b,c,workers):
    raw=Path(src).read_bytes()
    assert len(raw)%37==0
    data=np.frombuffer(raw,'u1').reshape(-1,37)
    assert np.all(data[:,0]==84) and np.all(data[:,36]==10)
    if len(data):left=run(data,src,[0,0,a,b,c,2,1],n,workers)
    else:left=data
    body=left.tobytes()
    it=iter(raw.splitlines(keepends=True))
    assert all(r in it for r in body.splitlines(keepends=True))
    print(src,hashlib.sha256(raw).hexdigest(),'->',dest,hashlib.sha256(body).hexdigest(),flush=True)
    Path(dest).write_bytes(body)
if __name__=='__main__':
    w=int(os.getenv('WORKERS',16))
    phase('../degrees/grouped.g6','m1.g6',24,64,22,0,w)
    phase('m1.g6','m2.g6',36,64,22,0,w)
    phase('m2.g6','m3.g6',36,140,110,115,w)
