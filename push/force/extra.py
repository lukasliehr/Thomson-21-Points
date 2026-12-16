"""Look for short unconditional implications from several score tables."""
from probe import *
from price import run
from pathlib import Path
import lzma, time
def verify_one(item):
    i,r=item
    ee,fs=graph(r);fx=[0]*57;rows=[];xs=[]
    last=0
    for j in [5,6]:
        x=train(j,r,fx);v,c=assess(r,x)
        rows.append((v,c))
        xs.append(x)
        ok,value,d=run(fs,rows,fx)
        if ok:
            print('Excluded',i,'witnesses',len(xs),'value',value,flush=True)
            return r+b''.join(xs),len(xs)
        if not any(fx):break
    print(i,round(value/2**52,6),fx.count(1),fx.count(2),flush=True)
    return r,0
if __name__=='__main__':
    init()
    inp=Path('../tail/six.g6').read_bytes().splitlines(keepends=True)
    start=time.monotonic()
    with mp.get_context('fork').Pool(7,maxtasksperchild=1) as team:
        pairs=team.map(verify_one,enumerate(inp),chunksize=1)
    left=b''.join(r for r,n in pairs if not n)
    Path('reduced.g6').write_bytes(left)
    Path('supplement.xz').write_bytes(lzma.compress(b''.join(bytes([n])+r for r,n in pairs if n)))
    print('Remaining',len(left)//37,'wall',round(time.monotonic()-start,2))
