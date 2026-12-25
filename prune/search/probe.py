"""Numerical branch experiments on exact contact assignments, outside proof."""
import sys, os, time, json, lzma, multiprocessing as mp
from pathlib import Path
import numpy as np
root=Path(__file__).resolve().parents[1]
src=root.parent/'continuum'
sys.path[:0]=[str(src/'search'),str(src)]
from contacts import inputs,exact,images,pairs
import kernel,branches,testfit as fit
from grow import template
from weak import candidates
data=inputs()
reps={int(j):v['changes']for j,v in json.loads((src/'open_patterns.json').read_text()).items()}
def assignment(j,i):
    d,b,_=data[j]
    return d,exact(d,b,reps[j][i])
def seed(j,i):
    return np.load(src/'build/enclosure'/f'{j}.{i}.npy')
def prefix(i):
    j=3
    d,b=assignment(j,i)
    T=template(j)
    S=reps[j][i]
    assert tuple(S)==candidates[i-211]
    cuts=[(t,505000 if T[t]<.55 else 540000)for t in sorted(d.edges,key=lambda p:T[p])if T[t]<.6 and t not in S][:4]
    for t,v in cuts:b=branches.children(d,b,t,v)[1]
    return d,b,cuts
def fitbox(d,c,y,schedule=(0,0,800,860,420),check=False):
    u,r=fit.optimize(d.j,y,c,schedule)
    val=None
    if check:
        x=fit.vector(u)
        val=d.score(c,x,100,check==2)/(2**28*int(x[991]))
    return u,r[0],val
def test(item):
    j,i=item
    t=time.process_time()
    d,b=assignment(j,i)
    y=seed(j,i)
    for k,c in enumerate([b,prefix(i)[1]]):
        for s in [(0,0,1000,880,380),(0,0,0,1540,1280),(0,0,0,0,2400)]:
            y,q,v=fitbox(d,c,y,s,2)
            print(i,k,s,round(q,7),round(v,7),round(time.process_time()-t,2),flush=True)
            np.save(f'test/{i}-{k}-{s[-1]}',y)
if __name__=='__main__':
    Path('test').mkdir(exist_ok=True)
    fit.setup();kernel.init();kernel.init_fine()
    with mp.get_context('fork').Pool(2)as pool:pool.map(test,[(3,212),(3,213)])
