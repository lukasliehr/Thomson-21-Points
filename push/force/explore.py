from probe import *
from price import run
import lzma
def path(job):
    i,r,split=job
    ee,fs=graph(r);fixed=[0]*57;vc=[];vec=[]
    if split:fixed[split[0]]=split[1]
    trace=[]
    for j in [5,6,6]:
        x=train(j,r,fixed);vec.append(x)
        v,c=assess(r,x)
        vc.append((v,c))
        ok,value,delta=run(fs,vc,fixed)
        trace.append((round(v/2**52,6),round(value/2**52,6),fixed.count(1),fixed.count(2),ok))
        if ok:break
    print(i,split,trace,flush=True)
    label=str(i)+(''if not split else '-%s-%s'%split)
    Path('case'+label+'.xz').write_bytes(lzma.compress(r+b''.join(vec)))
if __name__=='__main__':
    init()
    rows=Path('../order/pass10.g6').read_bytes().splitlines(keepends=True)
    with mp.get_context('fork').Pool(6,maxtasksperchild=1) as team:
        team.map(path,[(j,rows[j],None) for j in [0,1,3,4]]+[(0,rows[0],(i,k))for i in [3,6,9,21]for k in [1,2]],chunksize=1)
