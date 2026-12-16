"""Integer angular bounds on the span of common neighbors at two anchors."""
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

def build(cosines,L,step=5000,n=2,H=1):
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
        cost=angle+(L*ANGLE*weight(edgeLo))//(2000*UNIT)
        best=np.minimum(best,cost)
        edgeLo=edgeHi
    add=L*ANGLE*radial//(1000*UNIT)
    if not H:
        weak=lo<A
        best[weak[:,None]&weak]=10**6
    costs=best+add[:,None]
    total=costs.copy()
    mins=(total+add[None,:] if n==1 else 10**8)
    for k in range(2,8):
        total=mul(total,costs)
        if k>=n:mins=np.minimum(mins,total+add[None,:])
    return lo,hi,mins

def mul(X,Y):
    return np.min(X[:,:,None]+Y[None,:,:],axis=1)

def F(cosines,r,t,upper):
    P=r[:,None]
    den=np.array([isqrt(UNIT*UNIT-int(k)**2) for k in r],dtype=np.int64)
    tden=isqrt(UNIT*UNIT-t*t)
    num=UNIT*(r*UNIT-P*t)
    D0=(den*tden)[:,None]
    D1=((den+1)*(tden+1))[:,None]
    if upper:
        c=num//np.where(num>=0,D1,D0)
        g=np.searchsorted(-cosines-2,-c,side='left')
        g=np.where(g<len(cosines),g,(ANGLE*22+6)//7)
    else:
        c=-((-num)//np.where(num>=0,D0,D1))
        g=np.maximum(0,np.searchsorted(-cosines,-c,side='right')-1)
    return g+g.T

def test(step,L,C=2081,H=1,lower=-821000,n=2):
    co=cosine_table()
    lo,hi,D=build(co,L,step,n,H)
    def residual(t0,t1):
        m=F(co,hi,t0,False)
        b=F(co,lo,t1,True)
        score=mul(mul(D,m),D.T)-b
        i,j=np.unravel_index(score.argmin(),score.shape)
        return int(score[i,j])-(ANGLE*L*C+999999)//1000000
    def verify(t0,t1):
        r=residual(t0,t1)
        if r>0:return 1
        if t1-t0<2000:raise ValueError((t0,t1,r))
        mid=(t1+t0)//2
        return verify(t0,mid)+verify(mid,t1)
    print("spans",step,L,verify(lower,546000))
if __name__=="__main__":
    if not __debug__:raise RuntimeError('Assertions required')
    assert UNIT*22**32<7**32*factorial(32)
    assert 2*LO**2>(UNIT-821000)*UNIT
    test(3000,145)

def opposite(n,L,t,step=4000,H=1):
    co=cosine_table()
    lo,hi,D=build(co,L,step,n,H)
    E=-F(co,lo,t,True)
    score=mul(mul(D,E),D.T)+E
    return int(score.min())-(ANGLE*L*(1696 if H else 2081)+999999)//1000000

if __name__=="__main__":
    # The upper root for t on the entire radial rectangle exceeds .546.
    # This also ensures the required derivative sign of A+B in a radial coordinate.
    assert (546000*UNIT-LO*B)**2 < (UNIT**2-LO**2)*(UNIT**2-B**2)
    assert 546000*UNIT + B*(B-LO)<UNIT**2
    for H in range(2):
        for n,L,t in [(2,100,-730000),(3,150,-454000),(4,175,(230000,290000)[H])]:
            slack=opposite(n,L,t,H=H)
            assert slack>0,(H,n,slack)
            print("PASS H",H,"span >=",n,"sectors implies product above",t,"millionths, slack",slack)
    # An adjacent pair of common neighbors. At most one of the two faces
    # can contain two weak links. A face with two weak links has support
    # above .806, hence the radial sum is bounded below as follows.
    minimum=710000
    assert (2*H2-minimum)**2 > 2*(UNIT-H2)*(UNIT+B-2*H2)
    for H,total,bound in [(0,2*(LO+A),-696000),(1,LO+A+minimum,-707000)]:
        assert total**2>4*(UNIT+bound)*(UNIT+B)
        print("PASS adjacent common pair H",H,"product above",bound,"millionths")
    # Three common neighbors give a pair on a single side. Four give
    # two disjoint pairs, one on each side, so one costs at most C/2.
    for H,C,L,t in [(0,2081,125,485000),(1,1696,170,460000),
                    (0,1041,270,400000),(1,848,330,380000)]:
        test(3000,L,C,H,t,1)
        print("PASS H",H,"one-side moment budget",C,"thousandths, product below",t,"millionths")
