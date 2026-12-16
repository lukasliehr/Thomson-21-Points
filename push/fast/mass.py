"""Restartable family screen. Resume trusts job caches. --verify recomputes them."""
from pathlib import Path
import argparse,ctypes as ct,os,time,fcntl,subprocess,sys,json,hashlib,multiprocessing as mp
import numpy as np
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions and little endian required')
PARTS=1000
def digest(b):return hashlib.sha256(b).hexdigest()
def file_digest(p):return digest(Path(p).read_bytes())
def write(path,b):
    tmp=path.with_name(path.name+f'.tmp.{os.getpid()}')
    tmp.write_bytes(b);os.replace(tmp,path)
def obj(path,record):
    write(path,json.dumps(record,separators=(',',':'),sort_keys=True).encode()+b'\n')
def load(p):return json.loads(Path(p).read_text())
def domain(rows):
    assert rows.ndim==2 and rows.shape[1]==37
    assert np.all(rows[:,0]==84) and np.all(rows[:,-1]==10)
    bits=rows[:,1:-1]-63
    assert np.all(bits<64)
    A=np.zeros((len(rows),21,21),dtype='i1')
    A[:,*np.tril_indices(21,-1)]=np.unpackbits(bits[:,:,None],axis=-1)[:,:,2:].reshape(len(rows),210)
    A+=A.transpose(0,2,1)
    D=A.sum(1)
    assert np.all((D>=4)&(D<=8)) and np.all(D.sum(1)==114)
    return D.max(1)
def inputs(j,source):
    if source:data=Path(source).read_bytes()
    else:data=subprocess.run(['./tri','-c4g','21',f'{j}/{PARTS}'],capture_output=True,check=True).stdout
    assert len(data)%37==0
    rows=np.frombuffer(data,'u1').reshape(-1,37)
    d=domain(rows)
    census=[int(np.sum(d==k))for k in (6,7,8)]
    return rows[d>=MINDEG],census,digest(data)
def config(stage):
    par=[.025,.135,.42,.08,.048,0.,.005,.00024,.000055,15,0.,0.,1.,.04,.000015,1.]
    par[10]=1.;par[5]=.018 if stage==1 else .02;par[3]=.145 if stage==1 else .85
    if stage>1:par[13]=-1.
    if stage>=3:par[9]=19;par[7]=.00085;par[8]=.00018
    return np.array(par)
class Stage:
    def __init__(self,j):
        n,m,steps=[(24,192,[36,12,74,40,0,1,1]),(36,256,[36,12,180,140,70,1,1]),(66,512,[36,12,360,340,350,1,1])][j-1]
        here=Path('v3' if j==1 else '.')
        self.size=992 if j==1 else 1106
        self.steps=np.array(steps,dtype='i')
        opt=ct.CDLL(str((here/'opt.so').resolve()))
        lib=ct.CDLL(str((here/'check.so').resolve()))
        opt.suggest.argtypes=[ct.c_void_p]*3;opt.suggest.restype=ct.c_int
        opt.config_fast.argtypes=[ct.c_void_p];opt.config_fast.restype=None
        opt.init_fast.restype=None
        lib.proof.restype=ct.c_int64;lib.proof.argtypes=[ct.c_void_p,ct.c_void_p]
        lib.read_table.restype=None;lib.read_table.argtypes=[ct.c_char_p]
        lib.read_boundary.restype=None;lib.read_boundary.argtypes=[ct.c_char_p]
        par=config(j)
        opt.config_fast(par.ctypes.data)
        if j<3 or SINGLE:opt.init_fast()
        lib.read_table(f'tab{n}-{m}.bin'.encode())
        lib.read_boundary(f'bd{n}.bin'.encode())
        self.opt=opt;self.lib=lib
    def exclude(self,rows):
        x=np.zeros((len(rows),self.size))
        tm=time.process_time()
        for r,v in zip(rows,x):
            self.opt.suggest(r.ctypes.data,self.steps.ctypes.data,v.ctypes.data)
        tm1=time.process_time()
        ids=np.where(np.isfinite(x).all(1)&(np.max(np.abs(x),axis=1)<50))[0]
        x=x[ids]
        x[:,987:991]**=2
        amp=np.maximum.reduce([np.ones(len(x)),np.abs(x[:,:525]).max(1)**2,np.abs(x[:,525:]).max(1),(x[:,:525].reshape(-1,25,21)**2).sum(1).max(1)/6])
        x[:,991]=1.
        x[:,:525]/=np.sqrt(amp[:,None]);x[:,525:]/=amp[:,None]
        assert np.isfinite(x).all() and np.abs(x).max(initial=0)<2
        ints=np.ascontiguousarray(np.rint(x*(1<<24)),dtype=np.int32)
        keep=np.ones(len(rows),dtype=bool)
        for i,v in zip(ids,ints):
            keep[i]=self.lib.proof(rows[i].ctypes.data,v.ctypes.data)<=0
        return rows[keep],tm1-tm,time.process_time()-tm1
def runchunk(job):
    j,index,src=job
    path=OUT/f'{j:04}'/f'{LEVEL}-{index:04}.json'
    h=digest(src.tobytes());record=None
    if path.exists():
        record=load(path)
        assert record['key']==KEY and record['source']==h and len(src)==record['n']
        b=record['remaining'].encode('ascii')
        assert len(b)%37==0 and digest(b)==record['sha']
        if not VERIFY:return b,0.,0.,len(src)
    rows,t,u=STAGE.exclude(src)
    b=rows.tobytes()
    if VERIFY:
        assert record and b==record['remaining'].encode('ascii')
    else:
        obj(path,dict(key=KEY,source=h,n=len(src),remaining=b.decode('ascii'),sha=digest(b),search=t,check=u))
    return b,t,u,0
def process(j,source,pool):
    root=OUT/f'{j:04}';root.mkdir(parents=True,exist_ok=True)
    with (root/'job.lock').open('a') as lock:
        fcntl.flock(lock.fileno(),fcntl.LOCK_EX)
        begin=time.monotonic()
        rows,counts,h=inputs(j,source)
        if LEVEL>1:
            before=root/f'{LEVEL-1}.json'
            assert before.is_file()
            meta=load(before)
            assert meta['key']==KEY and meta['input']==h
            data=(root/f'{LEVEL-1}.g6').read_bytes()
            assert digest(data)==meta['output']
            rows=np.frombuffer(data,'u1').reshape(-1,37)
        step=min(CHUNK,(256,16,2)[LEVEL-1])
        jobs=[(j,k,rows[i:i+step]) for k,i in enumerate(range(0,len(rows),step))]
        results=pool.map(runchunk,jobs,chunksize=1) if jobs else []
        remain=b''.join(r[0]for r in results)
        search=sum(r[1] for r in results);check=sum(r[2] for r in results);cached=sum(r[3] for r in results)
        summary=dict(key=KEY,shard=j,input=h,census=counts,n=len(rows),remaining=len(remain)//37,output=digest(remain))
        manifest=root/f'{LEVEL}.json';openfile=root/f'{LEVEL}.g6'
        if VERIFY:assert load(manifest)==summary and openfile.read_bytes()==remain
        else:write(openfile,remain);obj(manifest,summary)
        dt=time.monotonic()-begin
        print('shard',j,'stage',LEVEL,'n',len(rows),'remaining',len(remain)//37,'cached',cached,'CPU search %.4f check %.4f wall %.4f'%(search,check,dt),flush=True)
def version():
    inputs=['mass.py','tri','all.c','tables.py','boundary.py','graph.hpp','verify.cpp','optimize.cpp','v3/graph.hpp','v3/verify.cpp','v3/optimize.cpp']
    inputs+=['tab24-192.bin','tab36-256.bin','tab66-512.bin','bd24.bin','bd36.bin','bd66.bin']
    return digest(json.dumps([MINDEG,CHUNK,PARTS,[(p,file_digest(p))for p in inputs]]).encode())
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int)
    p.add_argument('--stride',type=int,default=1)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--chunk',type=int,default=256)
    p.add_argument('--min-degree',type=int,choices=[6,7,8],default=7,help='Lower cutoff on maximum degree')
    p.add_argument('--source',help='Use a single graph6 file in place of generator shards')
    p.add_argument('--stage',type=int,choices=[1,2,3],help='Only this stage. By default run all three.')
    p.add_argument('--verify',action='store_true',help='Replay all cached exact tests and require byte equality.')
    args=p.parse_args()
    OUT=args.output;CHUNK=args.chunk;MINDEG=args.min_degree;VERIFY=args.verify;SINGLE=args.stage is not None
    assert CHUNK>0 and args.workers>0 and 0<=args.start<PARTS and args.stride>0
    if args.source:assert args.stop is None;shards=[args.start]
    else:assert args.stop is not None and args.start<args.stop<=PARTS;shards=range(args.start,args.stop,args.stride)
    KEY=version();OUT.mkdir(parents=True,exist_ok=True)
    print('version',KEY,'min-max-degree',MINDEG,'shards',len(shards),'mode','verify' if VERIFY else 'resume',flush=True)
    for LEVEL in ([args.stage] if SINGLE else [1,2,3]):
        STAGE=Stage(LEVEL)
        with mp.get_context('fork').Pool(args.workers) as pool:
            for j in shards:process(j,args.source,pool)
