"""One more forcing screen for an arbitrary surviving stream, retaining integer witnesses."""
import sys,multiprocessing as mp,itertools,os,time,ctypes as ct,lzma,argparse
from pathlib import Path
from price import run
from probe import init,graph,assess,train
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Assertions and little endian required')
def fit(pair):
    r,known=pair;ee,fs=graph(r)
    fixed=[0]*57;vc=[];vec=[]
    if known is not None:
        if not known:return b'',0.
        assert len(known)%4880==0
        for k in range(0,len(known),4880):
            vc.append(assess(r,known[k:k+4880]))
        assert run(fs,vc,fixed)[0]
        return known,0.
    t=time.process_time()
    for j in [5,6,6]:
        x=train(j,r,fixed);vec.append(x)
        vc.append(assess(r,x))
        ok,value,d=run(fs,vc,fixed)
        if ok:return b''.join(vec),time.process_time()-t
        if not any(fixed):break
    return b'',time.process_time()-t
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path);p.add_argument('dest',type=Path)
    p.add_argument('--verify',action='store_true');p.add_argument('--workers',type=int,default=8)
    args=p.parse_args()
    src=args.source.absolute(); dest=args.dest.absolute(); dest.mkdir(exist_ok=True,parents=True)
    os.chdir(Path(__file__).resolve().parent)
    init()
    inp=src.read_bytes().splitlines(keepends=True)
    assert all(len(r)==37 and r[0]==84 and r[-1]==10 and all(63<=k<127 for k in r[1:-1])for r in inp)
    start=time.monotonic();cpu=0.;left=[]
    with mp.get_context('fork').Pool(args.workers,maxtasksperchild=1) as team:
        for i in range(0,len(inp),128):
            rows=inp[i:i+128];jobs=[];fn=dest/f'{i//128:06}.xz'
            cached=fn.exists()
            if args.verify:assert cached
            if cached:data=lzma.decompress(fn.read_bytes());k=0
            for r in rows:
                known=None
                if cached:
                    assert data[k:k+37]==r
                    n=data[k+37]; k+=38
                    assert n<=3
                    known=data[k:k+n*4880];k+=n*4880
                jobs.append((r,known))
            if cached:assert k==len(data)
            out=team.map(fit,jobs,chunksize=1)
            if not cached:
                raw=b''.join(r+bytes([len(x)//4880])+x for r,(x,t)in zip(rows,out))
                temp=fn.with_suffix('.tmp');temp.write_bytes(lzma.compress(raw,preset=2));os.replace(temp,fn)
            left.extend(r for r,(x,t)in zip(rows,out)if not x)
            cpu+=sum(t for x,t in out)
            print('Covered',i+len(rows),'remaining',len(left),'CPU fresh %.3f wall %.3f'%(cpu,time.monotonic()-start),flush=True)
    if args.verify:assert (dest/'open.g6').read_bytes()==b''.join(left)
    else:(dest/'open.g6').write_bytes(b''.join(left))
    print('PASS conditional comparisons, open',len(left))
