"""Generate and check one angular trial per graph left after the contact and gap screens."""
import multiprocessing as mp
from label import lookup, ct
from replay import decode, ii, jj
from pathlib import Path
import sys
import numpy as np
import angles_exact as exact
import json
from fractions import Fraction as Q
def run_one(job):
    from joint import optimize
    j,r=job
    path=Path(f'angular44/{j:03}.json')
    A,D=decode(r[None]); A=A[0]
    types=np.where(A[ii,jj],8,(A@A)[ii,jj]).astype('u1')
    B=np.array(lookup('gap44'),float)[types]
    lib=ct.CDLL('./lib21_6_stable.so')
    fast=lib.minimize; fast.restype=ct.c_double;fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    F=np.empty((25,21))
    fast(B.ctypes.data,F.ctypes.data,190,260,330,.025,3)
    x,rep,val=optimize(A,B,F,115)
    item=dict(g6=r.tobytes().decode('ascii').strip(),x=np.rint(x*exact.F).astype(int).tolist())
    path.write_text(json.dumps(item,separators=(',',':'))+'\n')
    return j,round(val,6),int(D.max())
def check_one(job):
    j,r=job
    path=Path(f'angular44/{j:03}.json')
    assert json.loads(path.read_text())['g6'].encode('ascii')+b'\n'==r.tobytes()
    return exact.check(path,tab)
if __name__=='__main__':
    data=np.fromfile('gap44-left.g6','u1').reshape(-1,37)
    n=int(sys.argv[2])
    if sys.argv[1]=='generate':
        Path('angular44').mkdir(exist_ok=True)
        with mp.get_context('fork').Pool(n) as pool:
            for j,val,d in pool.imap_unordered(run_one,enumerate(data)):
                print('graph',j,'maxdeg',d,'estimate',val,flush=True)
    else:
        exact.ASSUME_GAP=True
        exact.LO=exact.NON=Q(44,100)
        tab=exact.tables(int(sys.argv[3]),1024)
        with mp.get_context('fork').Pool(n) as pool:
            accepted=np.array(pool.map(check_one,enumerate(data)))
        A,D=decode(data)
        for k in [6,7]:
            mask=D.max(1)==k
            print('max degree',k,'passed',accepted[mask].sum(),'of',mask.sum(),flush=True)
        print('remaining',len(accepted)-accepted.sum(),'of',len(data))
        data[~accepted].tofile('angular44-left.g6')
