"""Resumable family test. Recheck all stored certificates on every invocation."""
from pathlib import Path
import hashlib,ctypes as ct,os,time,sys,multiprocessing as mp,lzma,argparse,fcntl
import record
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions and little endian required')
def score(key,coef):
    assert len(key)==37 and len(coef)==4880
    return lib.proof(ct.create_string_buffer(key),(ct.c_int32*1220).from_buffer_copy(coef))
def run(job):
    key,known=job
    if known is not None:
        if known:assert score(key,known)>0
        return known,0.,0.
    data,t=record.suggest(key)
    assert data[:37]==key
    start=time.process_time()
    x=data[37:] if score(key,data[37:])>0 else b''
    return x,t,time.process_time()-start
def put(path,data):
    temp=path.with_name(path.name+f'.tmp.{os.getpid()}')
    temp.write_bytes(data);os.replace(temp,path)
def check_chunk(file,src,team):
    raw=None
    if file.exists():raw=lzma.decompress(file.read_bytes())
    if args.verify:assert raw is not None, file
    pos=0; jobs=[]
    for r in src:
        known=None
        if raw is not None:
            assert raw[pos:pos+37]==r; pos+=37
            flag=raw[pos];assert flag in (0,1);pos+=1
            known=raw[pos:pos+flag*4880];pos+=flag*4880
        jobs.append((r,known))
    if raw is not None:assert pos==len(raw)
    out=team.map(run,jobs,chunksize=1)
    if raw is None:
        encoded=b''.join(r+bytes([int(bool(x))])+x for r,(x,t,u) in zip(src,out))
        put(file,lzma.compress(encoded,preset=2))
    return [r for r,(x,t,u) in zip(src,out) if not x],sum(x[1] for x in out),sum(x[2] for x in out)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--sequence',default='5,6',help='Comma separated zero-based proposal schedules')
    p.add_argument('--workers',type=int,default=8)
    p.add_argument('--verify',action='store_true')
    args=p.parse_args()
    src=args.source.absolute(); dest=args.output.absolute(); dest.mkdir(exist_ok=True,parents=True)
    os.chdir(Path(__file__).resolve().parent)
    seq=list(map(int,args.sequence.split(',')))
    assert seq and all(j in range(7) for j in seq) and args.workers>0
    b=src.read_bytes();rows=b.splitlines(keepends=True)
    assert all(len(r)==37 and r[0]==84 and r[-1]==10 and all(63<=k<127 for k in r[1:-1])for r in rows)
    # Accept only validated completion streams from the previous stages.
    desc=(hashlib.sha256(b).hexdigest()+' '+args.sequence+'\n').encode()
    lock=(dest/'job.lock').open('a');fcntl.flock(lock.fileno(),fcntl.LOCK_EX)
    if not args.verify and not (dest/'key').exists():put(dest/'key',desc)
    assert (dest/'key').read_bytes()==desc
    lib=ct.CDLL('./check.so')
    for f,name in [(lib.read_table,b'tab96-640.bin'),(lib.read_boundary,b'bd96.bin'),(lib.read_extra,b'extra96.bin')]:
        f.argtypes=[ct.c_char_p];f.restype=None;f(name)
    lib.proof.restype=ct.c_int64;lib.proof.argtypes=[ct.c_void_p,ct.c_void_p]
    for k,j in enumerate(seq):
        begin=time.monotonic();rest=[];a=b=0.
        init={} if args.verify else dict(initializer=record.init,initargs=(j,))
        if not args.verify:assert Path(record.scripts[j]+'.so').exists()
        with mp.get_context('fork').Pool(args.workers,**init) as team:
            for i in range(0,len(rows),256):
                r,t,u=check_chunk(dest/f'{k}-{i//256:06}.xz',rows[i:i+256],team)
                rest+=r;a+=t;b+=u
        print('fit',j,'input',len(rows),'open',len(rest),'fresh CPU sec %.4f %.4f wall %.4f'%(a,b,time.monotonic()-begin),flush=True)
        rows=rest
    data=b''.join(rows)
    if args.verify:assert (dest/'open.g6').read_bytes()==data
    else:put(dest/'open.g6',data)
    print('Remaining',len(rows),'SHA-256',hashlib.sha256(data).hexdigest(),flush=True)
