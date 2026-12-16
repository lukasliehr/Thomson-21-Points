"""Sharpen every nonedge that cannot be an omitted crossing diagonal."""
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
import multiprocessing,sys,time
from decode8 import decode8
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'spectral'))
import label
from replay import ii,jj
def intervals(name):
    a=Q(299,1000);b=Q(792,1000)
    return [(2*c*a*a/(1+(c-1)*b)-1,hi) for hi in [Q(44,100),Q(583,1000)] for c in range(9)]+[(a,b)]
def piece(raw):
    a,d=decode8(raw)
    assert (d.max(1)==8).all()
    # Opposite pairs in the distinct faces on each edge. Every edge
    # has exactly two common neighbors in an eligible triangulation.
    allowed=np.zeros_like(a)
    for k,g in enumerate(a):
        u,v=np.where(np.triu(g,1))
        assert len(u)==57
        c=g[u]&g[v]
        assert (c.sum(1)==2).all()
        w,z=np.nonzero(c)[1].reshape(-1,2).T
        assert (g[w,z]==0).all()
        allowed[k,w,z]=allowed[k,z,w]=1
    types=np.where(a[:,ii,jj],18,(a@a)[:,ii,jj]+9*allowed[:,ii,jj]).astype('u1')
    start=time.process_time()
    keep=[]
    for i,typ in enumerate(types):
        if not full(typ,(105,130,135))[1]:keep.append(i)
    return raw[keep],time.process_time()-start
if __name__=='__main__':
    raw=np.fromfile('simple-left.g6',dtype='u1').reshape(-1,37)
    assert len(raw)==12701
    label.lookup=intervals
    full=label.setup('full',6,5)
    with multiprocessing.get_context('fork').Pool(int(sys.argv[1])) as pool:
        out=pool.map(piece,np.array_split(raw,120))
    left=np.concatenate([q[0]for q in out])
    print('Initial',len(raw),'excluded',len(raw)-len(left),'remaining',len(left),'CPU s',round(sum(q[1]for q in out),2))
    left.tofile('sharp-left.g6')
