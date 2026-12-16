"""First-pass degree-8 experiment on all records in a fixed plantri shard."""
from pathlib import Path
import sys,time,multiprocessing
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'spectral'))
from decode8 import decode8
from fractions import Fraction as Q
import numpy as np
from replay import ii,jj
import label
def ranges(name):
    a=Q(299,1000);b=Q(792,1000)
    return [(2*c*a*a/(1+(c-1)*b)-1,Q(583,1000))for c in range(9)]+[(a,b)]
def piece(raw):
    a,d=decode8(raw)
    assert (d.max(1)==8).all()
    types=np.where(a[:,ii,jj],9,(a@a)[:,ii,jj]).astype('u1')
    stages=[(fast,(32,35,22)),(full,(105,130,135))]
    counts=[0,0]
    start=time.process_time()
    keep=[]
    for i,typ in enumerate(types):
        for j,(fn,ks) in enumerate(stages):
            if fn(typ,ks)[1]:
                counts[j]+=1
                break
        else:keep.append(i)
    return raw[keep],counts,time.process_time()-start
if __name__=='__main__':
    raw=np.fromfile('stratum.g6',dtype='u1').reshape(-1,37)
    assert len(raw)==32182
    label.lookup=ranges
    fast=label.setup('full',6,3)
    full=label.setup('full',6,5)
    with multiprocessing.get_context('fork').Pool(int(sys.argv[1])) as pool:
        out=pool.map(piece,np.array_split(raw,120))
    left=np.concatenate([q[0]for q in out])
    counts=np.sum([q[1]for q in out],axis=0)
    assert sum(counts)+len(left)==len(raw)
    print('Initial',len(raw),'excluded first',counts[0],'second',counts[1],'remaining',len(left),'CPU s',round(sum(q[2]for q in out),2))
    left.tofile('simple-left.g6')
