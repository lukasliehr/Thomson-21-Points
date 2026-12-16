from fast import *
def sample(job):
    j,r=job
    cfg=config.copy();cfg[11]=j
    opt.config_fast(cfg.ctypes.data)
    x=np.zeros((5,1163));report=np.zeros(6)
    opt.propose(r.ctypes.data,sched.ctypes.data,x.ctypes.data,report.ctypes.data)
    return report[4],(x[-1,1106:]**2).max()
opt.propose.argtypes=[ct.c_void_p]*4;opt.propose.restype=None
sched=np.array([36,12,620,740,1060,1,1],'i')
rows=np.fromfile('challenge.g6','u1').reshape(-1,37)
with mp.get_context('fork').Pool(8) as pool:
    out=np.array(pool.map(sample,[(j,r)for j in [-1,0]for r in rows],chunksize=1)).reshape(2,-1,2)
print(np.c_[out[0,:,0],out[1,:,0],out[1,:,0]-out[0,:,0],out[1,:,1]].round(6))
