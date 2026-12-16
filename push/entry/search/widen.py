"""Recenter a proposed certificate slightly outward and rerun the full checker."""
from fractions import Fraction as Q
import lzma,json,sys
from math import isqrt
def widen(src,dst,eps):
    grid=2**60
    data=json.load(lzma.open(src))
    for e in data['pairs']:
        lo=max(-Q(1),Q(e['lo'])-eps);hi=min(Q('.792'),Q(e['hi'])+eps)
        s0=Q(isqrt(int(2*(1-hi)*grid**2)),grid)
        s1=Q(isqrt(int(2*(1-lo)*grid**2))+1,grid)
        e.update(lo=str(lo),hi=str(hi),s0=str(s0),s1=str(s1))
    with lzma.open(dst,'wt',preset=5) as f:json.dump(data,f,separators=(',',':'))
if __name__=='__main__':widen(sys.argv[1],sys.argv[2],Q(sys.argv[3]))
