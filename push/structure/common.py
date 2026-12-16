"""Small integer Gram tests for common neighbors in the completed triangulation."""
from itertools import product
from functools import lru_cache

N=10**9
A=440_000_000
B=791_500_000
L=110_000_000
M=583_000_000
R=(A,B)
S=(A,M)

def det3(t,u,v):
    return N**3+2*t*u*v-N*(t*t+u*u+v*v)
def exclude(t,u,v,x,y,w,same=False):
    # same: the larger root is >w, opposite: the smaller root is <w.
    # Extreme values at four corners separately for (u,v) and (x,y).
    lo,hi=t
    for p,q,r,h in product(u,v,x,y):
        d=min(det3(a,p,q) for a in t)
        e=min(det3(a,r,h) for a in t)
        assert d>0 and e>0
        # Determine sign of (w- projected product)*(1-t^2).
        if same:
            g=w*(N*N-lo*lo)-N*(p*r+q*h)+hi*(p*h+q*r)
        else:
            g=N*(p*r+q*h)-lo*(p*h+q*r)-(w if w is not None else lo)*(N*N-hi*hi)
        if g>=0 and d*e<=g*g:return False
    return True

@lru_cache(maxsize=100000)
def impossible(t,u,v):
    return exclude(t,u,v,R,R,None)

def split(boxes):
    i=max(range(len(boxes)),key=lambda i:boxes[i][1]-boxes[i][0])
    x,y=boxes[i]; z=(x+y)//2
    if not x<z<y:raise ValueError(boxes)
    return [boxes[:i]+(k,)+boxes[i+1:] for k in ((x,z),(z,y))]

def single(t,u,v):
    if impossible(t,u,v) or exclude(t,u,v,(L,A),R,A,True):
        return 1
    return sum(single(*x) for x in split((t,u,v)))

def double(t,u,v,x,y):
    if impossible(u,v,t) or impossible(y,x,t) or exclude(t,u,v,x,y,L):
        return 1
    return sum(double(*z) for z in split((t,u,v,x,y)))

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    print("single determinant leaves",single(S,R,R),flush=True)
    print("double determinant leaves",double(R,S,R,R,S),flush=True)
