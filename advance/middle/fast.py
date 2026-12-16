from bench import *
import multiprocessing as mp
opt=ct.CDLL('./opt.so')
opt.suggest.argtypes=[ct.c_void_p]*3;opt.suggest.restype=ct.c_int
import os
config=np.array([.025,.135,.42,.08,.048,0.,.005,.00024,.000055,15,0.,0.,1.,.04,.000015,1.])
for s in os.getenv('TUNE','').split():
    j,v=s.split('=');config[int(j)]=float(v)
opt.config_fast.argtypes=[ct.c_void_p];opt.config_fast.restype=None;opt.config_fast(config.ctypes.data)
opt.init_fast.restype=None;opt.init_fast()
def load(n):
    lib.read_table(str(next(Path('.').glob(f'tab{n}-*.bin'))).encode())
    lib.read_extra.argtypes=[ct.c_char_p];lib.read_extra.restype=None
    lib.read_extra(f'extra{n}.bin'.encode())
    lib.read_boundary(f'bd{n}.bin'.encode())
def propose(raw,sched):
    x=np.zeros((len(raw),1220)); v=0
    for r,f in zip(raw,x):v+=opt.suggest(r.ctypes.data,sched.ctypes.data,f.ctypes.data)
    return v,x
def part(raw):
    t0=time.process_time();vis,x=propose(raw,SCHED)
    t1=time.process_time()
    eligible=np.isfinite(x).all(axis=1)&(np.max(np.abs(x),axis=1)<50)
    score=np.full(len(x),-2048.,dtype=float)
    score[eligible]=check(raw[eligible],x[eligible])
    t2=time.process_time()
    return score,vis,t1-t0,t2-t1
def run(rows,fn,sched,n,workers):
    global SCHED
    load(n);SCHED=np.array(sched,'i')
    assert SCHED.shape==(7,)
    t=time.monotonic()
    with mp.get_context('fork').Pool(workers) as pool:
        out=pool.map(part,np.array_split(rows,min(len(rows),workers*16)),chunksize=1)
    elapsed=time.monotonic()-t
    score=np.concatenate([q[0]for q in out]); count=len(score)
    v,p,c=np.sum([q[1:]for q in out],axis=0)/count
    print(fn,'n',n,'sched',sched,'vis',round(v,1),'CPU ms',round(p*1000,3),round(c*1000,3),'wall',round(elapsed,2),'size',count,'passed',(score>0).sum(),'reject',(score<=-2000).sum(),'rate',round(float(np.mean(score>0)),4),'q',np.percentile(score[score>-2000],[.5,2,10,50,90]).round(4),flush=True)
    return rows[score<=0]
if __name__=='__main__':
    source,dest=sys.argv[1:3];m,n,w=map(int,sys.argv[3:6])
    rows=np.fromfile(source,'u1').reshape(-1,37);rows=rows[:m] if m else rows
    run(rows,source,list(map(int,sys.argv[6:])),n,w).tofile(dest)
