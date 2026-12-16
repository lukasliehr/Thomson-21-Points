"""One common triangulation neighbor implies a long path in its link.
Exact lower bounds for the angles along that path use integer min-plus products.
"""
from math import isqrt, factorial
import numpy as np

ANGLE=20000
UNIT=10**6
A=440000
B=791500
H2=649636
LO=2*H2-UNIT
# Bin nodes are products in millionths. A first, broad edge bin costs zero.

def cosine_table():
    # The Taylor polynomial through x^30 is a lower bound on [0,pi].
    last=ANGLE*31415//10000
    den=factorial(30)*ANGLE**30
    c=[(-1)**k*(den//(factorial(2*k)*ANGLE**(2*k))) for k in range(16)]
    out=[]
    for i in range(last+1):
        v=0
        for ck in reversed(c):v=v*(i*i)+ck
        out.append((v*UNIT)//den)
    assert all(x>=y for x,y in zip(out,out[1:]))
    return np.array(out,dtype=np.int64)
def weight(u):
    return UNIT*max(0,int(u)-A)**12//(B-A)**12

def angular_dp(cosines,H,C,L,step=2000,m=1):
    # lambda=L/1000, C is a bound for the sum of weights in thousandths.
    grid=sorted(set([LO,A,B]+list(range(300000,A,step))+list(range(A,B,step))))
    lo=np.array(grid[:-1],dtype=np.int64)
    hi=np.array(grid[1:],dtype=np.int64)
    radial=np.array([weight(k) for k in lo],dtype=np.int64)
    # The strong cap h=.806 bounds any face with a weak radial edge.
    def cap(i,j):
        if i==j:return B
        if i>j:i,j=j,i
        if lo[i]>=A:return B
        x=int(hi[i])-H2;y=int(lo[j])-H2;d=UNIT-H2
        return min(B,H2+(x*y+isqrt((d*d-x*x)*(d*d-y*y))+1+d-1)//d)
    emax=np.array([[cap(i,j) for i in range(len(lo))] for j in range(len(lo))],dtype=np.int64)
    # cos at the corners, monotone in the opposite edge product. Integer
    # square roots are rounded according to the sign of the numerator.
    bounds=[]
    for a in (lo,hi):
        for b in (lo,hi):
            den=np.array([[isqrt((UNIT**2-int(i)**2)*(UNIT**2-int(j)**2)) for i in a] for j in b],dtype=np.int64)
            bounds.append((a*b[:,None],den))
    nodes=list(range(660000,B,max(500,step//2)))+[B]
    edgeLo=LO
    best=np.full((len(lo),len(lo)),1000000,dtype=np.int64)
    for edgeHi in nodes:
        upper=np.minimum(emax,edgeHi)
        cs=np.full(best.shape,-UNIT,dtype=np.int64)
        for ab,den in bounds:
            num=upper*UNIT-ab
            cs=np.maximum(cs,-((-num*UNIT)//(den+(num<0))))
        angle=np.maximum(0,np.searchsorted(-cosines,-cs,side='right')-1)
        cost=angle+(L*ANGLE*weight(edgeLo))//(1000*UNIT)
        best=np.minimum(best,cost)
        edgeLo=edgeHi
    if not H:
        weak=lo<A
        best[weak[:,None]&weak]=1000000
    add=L*ANGLE*radial//(1000*UNIT)
    costs=best+add[:,None]
    total=costs.copy()
    # Find upper bounds on endpoint product using lower bounds on angles.
    ab,lower=bounds[-1]
    _,upper=bounds[0]
    out=[]
    for k in range(2,6):
        total=np.minimum.reduce([np.min(total[:,sl,None]+costs[None,sl,:],axis=1) for sl in np.array_split(np.arange(len(lo)),5)])
        if k<3:continue
        angle=total+(m-1)*add[:,None]+m*add[None,:]-(L*ANGLE*C+999999)//1000000
        assert angle.min()>=0
        # The omitted cosine tail at pi is below one millionth, as is
        # the grid rounding, so adding two units gives an upper bound.
        cs=cosines[np.minimum(angle,len(cosines)-1)]+2
        ub=ab-((-cs*np.where(cs<0,lower,upper+1))//UNIT)
        # Angles above pi cannot realize this shorter path.
        ub[angle*7>22*ANGLE]=-UNIT**2
        j=np.unravel_index(ub.argmax(),ub.shape)
        out.append(int(ub[j]))
        print('H',H,'sectors',k,'upper product in trillionths',out[-1],'end bins',lo[j[0]],lo[j[1]],flush=True)
    return max(out)
if __name__=="__main__":
    if not __debug__:raise RuntimeError('Assertions required')
    assert UNIT*22**32<7**32*factorial(32)
    co=cosine_table()
    for H,C,L in [(0,2081,200),(1,1696,195)]:
        for i,lam in enumerate((L,175,165),1):
            bound=angular_dp(co,H,C,lam,1500,i)
            assert bound < ( (388,334,306), (398,351,325) )[H][i-1]*10**9
            print('isolated common neighbors',i,'bound',bound,flush=True)
