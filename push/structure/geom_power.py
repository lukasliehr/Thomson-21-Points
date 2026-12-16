from common import *
from functools import lru_cache

@lru_cache(maxsize=100000)
def W(x):
    return int(10**6*(x-A)**12//(B-A)**12)
LIMIT=2_081_000
def single(t,u,v,d,k,l):
    if (sum(W(p[0]) for p in (t,t,u,v,d,k,l))>LIMIT or
        exclude(t,u,v,k,l,None) or exclude(t,u,v,(L,A),d,A,True)):
        return 1
    return sum(single(*x) for x in split((t,u,v,d,k,l)))

G=(A,720000000,735000000,750000000,760000000,770000000,775000000,780000000,785000000,B)
@lru_cache(maxsize=100000)
def crosscost(t,u,v):
    # A necessary tail budget for the two other sides of a marked face
    if impossible(t,u,v):return LIMIT+1
    def search(x,y):
        if exclude(t,u,v,(G[x],G[y]),R,None):return LIMIT+1
        if x+1<y:
            z=(x+y)//2
            return min(search(x,z),search(z,y))
        for i in range(len(G)-1):
            if not exclude(t,u,v,(G[x],G[y]),(G[i],G[i+1]),None):
                return W(G[x])+W(G[i])
        return LIMIT+1
    return search(0,len(G)-1)
def double(t,u,v,x,y):
    if (impossible(u,v,t) or impossible(y,x,t) or exclude(t,u,v,x,y,L) or
        sum(W(p[0]) for p in (t,u,u,v,x,y,y))+crosscost(u,v,t)+crosscost(y,x,t)>LIMIT):
        return 1
    return sum(double(*z) for z in split((t,u,v,x,y)))
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    L=20000000
    print('single',single(S,R,R,R,R,R),flush=True)
    print('double',double(R,S,R,R,S),flush=True)
