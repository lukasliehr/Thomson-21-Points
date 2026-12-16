"""Marked-triple inequalities for the rounded threepoint/odd.py SDP.
Use python-flint and the C++20 checker marked.cpp, compiled to ./marked.
Only marked triples are tested here. Ordinary triples and PSD checks
use the same input JSON in ../threepoint.
"""
from pathlib import Path
from fractions import Fraction as F
import json,sys,subprocess
from math import comb,lcm,isqrt
from flint import fmpq as Q, fmpq_mpoly_ctx
from time import perf_counter as clock


ctx=fmpq_mpoly_ctx.get(['X','Y','Z'])
X,Y,Z=ctx.gens()
one=X*0+1

def check(ok,msg):
    if not ok: raise ValueError(msg)

def rat(x):
    y=F(x)
    return Q(y.numerator,y.denominator)

def fl(x):
    return int(x.numerator)/int(x.denominator)

def sqrtlo(x,d=10**10):
    return Q(isqrt(int(x.numerator)*d*d//int(x.denominator)),d)

def cheb(t,n):
    p=[one,t]
    while len(p)<=n:p.append(2*t*p[-1]-p[-2])
    return p

def leg(t,n):
    p=[one,t]
    for k in range(2,n+1):
        p.append(((2*k-1)*t*p[-1]-(k-1)*p[-2])*Q(1,k))
    return p

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def tensor(p,d):
    """For X,Y in [0,1] and Z in [-1,1], enclose each tensor Bernstein
    coefficient in X,Y by using +/- sum of all absolute coefficients in Z.
    """
    raw=p.to_dict()
    den=lcm(*(int(v.denominator) for v in raw.values()))
    v={tuple(map(int,k)):int(y.numerator)*(den//int(y.denominator)) for k,y in raw.items()}
    mult=lcm(*(comb(d,k) for k in range(d+1)))
    A=[[mult*comb(i,j)//comb(d,j) for i in range(d+1)] for j in range(d+1)]
    for axis in range(2):
        cols={}
        for (i,j,k),value in v.items():
            check(i<=d,'degree')
            cols.setdefault((j,k),[]).append((i,value))
        v={}
        for (j,k),a in cols.items():
            arr=[0]*(d+1)
            for i,y in a:
                for h in range(i,d+1):arr[h]+=A[i][h]*y
            for h,y in enumerate(arr):
                if y:v[j,k,h]=y
    m=(d+1)**2
    layers=[[0]*m for j in range(5)]
    rad=[0]*m
    for (k,i,j),value in v.items():
        ix=i*(d+1)+j
        if k<5:layers[k][ix]=value
        else:rad[ix]+=abs(value)*12
    # Degree-four Bernstein layers on [-1,1], with a uniform remainder.
    mid=[]
    for i in range(5):
        weights=[sum((-1)**(k-r)*comb(i,r)*comb(4-i,k-r) for r in range(k+1))*12//comb(4,k) for k in range(5)]
        mid.extend(dot(weights,row) for row in zip(*layers))
    return [x-y for x,y in zip(mid,rad*5)],[x+y for x,y in zip(mid,rad*5)],12*den*mult**2

def polynomial(data,tlo,thi,common):
    unit=2**52
    Qd=lambda x:Q(x,unit)
    N,K,H=data['N'],data['K'],data['H']
    ntri=comb(N,3)
    M=N-2
    top=rat(data['top']);theta=rat(data['theta']);tref=rat(data['t'])
    check(-1<theta<top<1 and -1<tlo<=thi<=top and -1<tref<1,'range')
    check(data['common'] in (0,1) and 0<=common<=data['common'],'number of common neighbors')
    ck=sqrtlo(2-2*top)
    ca=sqrtlo(2-2*theta)
    cb=ca+Q(1,10**10)
    r=ck+(cb-ck)*X if common else ca+(2-ca)*X
    s=ck+(cb-ck)*Y if common else ck+(2-ck)*Y
    clo=sqrtlo(2-2*thi)
    chi=sqrtlo(2-2*tlo)+Q(1,10**10)
    c=((clo+chi)+(chi-clo)*Z)*Q(1,2)
    a=1-r*r*Q(1,2);b=1-s*s*Q(1,2);t=1-c*c*Q(1,2)
    W=[a,b,t]; chords=[r,s,c]
    det=1+2*a*b*t-a*a-b*b-t*t
    B=[cheb((2*u+1-top)/(1+top),max(K,H)) for u in W]
    scale=r**3*s**3*c**3
    F3=[(s*c)**3,(r*c)**3,(r*s)**3]
    F1=[x*x*v for x,v in zip(chords,F3)]
    F=[Qd(v) for v in data['force']]
    L=[Qd(v) for v in data['leg']]
    check(len(F)==H,'H')
    V=[dot(g,F) for g in B]
    # Global rows. Contributions including the marked costs are added below.
    P=scale*(-Qd(data['bound'])+Qd(data['tau'])*(Q(ntri,M)-1)-Q(N,ntri)*sum(L))
    P+=sum(F1)*Q(1,M)
    for i in range(3):
        j=(i+1)%3; k=(i+2)%3
        P-=scale*Q(2,M)*dot(leg(W[i],len(L))[1:],L)
        P-=Q(2,M)*(1-W[i]**2)*V[i]*F3[i]
        P-=(W[k]-W[i]*W[j])*(F3[i]*V[j]+F3[j]*V[i])
    P+=Qd(data['opening'])*((b-t*a)*F3[0]+(a-t*b)*F3[1]+(1+t)*Q(1,M)*F1[2])
    P+=scale*Qd(data['charge'])*(common-Q(data['common'],M))
    # A congruence by diag(I, dk*(1-t*t)^(k/2), dk*(1-t*t)^(k/2))
    # leaves the unmarked blocks unchanged. The exterior tangent force uses
    # the same scaling at k=1. All irrational factors now reduce to sqrt(det).
    base=sqrtlo(1/(1-tref*tref),10**15)
    R=Qd(data['normal'])*base*(F3[0]+F3[1])
    re=[one,one]; im=[X*0,X*0]
    prev=[X*0]*3
    cur=[one]*3
    check(len(data['blocks'])==K+1,'blocks')
    for k,raw in enumerate(data['blocks']):
        G=[[Qd(x) for x in row] for row in raw]
        m=K+1-k
        sz=m+1+int(k>0)
        check(len(G)==sz and all(len(row)==sz for row in G),'block shape')
        dk=base**k
        for i in range(3):
            j=(i+1)%3; z=(i+2)%3
            row=[dot(G[l][:m],B[i][:m]) for l in range(m)]
            P-=2*scale*(cur[i]*dot(row,B[j][:m])+Q(1,M)*(1-W[i]**2)**k*dot(row,B[i][:m]))
            nextq=(1 if k==0 else 2)*(W[z]-W[i]*W[j])*cur[i]-(1-W[i]**2)*(1-W[j]**2)*prev[i]
            prev[i],cur[i]=cur[i],nextq
        for i,x in enumerate((b-t*a,a-t*b)):
            P+=2*scale*dk*dot(G[m][:m],B[i])*re[i]
            if k:R+=2*scale*dk*dot(G[m+1][:m],B[i])*im[i]
            re[i],im[i]=x*re[i]-det*im[i],re[i]+x*im[i]
        P+=scale*Q(2,M)*(1-t**2)**k*(2*dk*dot(G[m][:m],B[2])-dk**2*(G[m][m]+(G[m+1][m+1] if k else 0)))
    return P,R,det,t

def run(path,tlo,thi,common,exe='./marked'):
    t0=clock()
    data=[json.loads(Path(p).read_text(),parse_float=F) for p in path.split(",")]
    P,R,D,t=polynomial(data[0],tlo,thi,common)
    if len(data)==2:
        check(all(data[0][q]==data[1][q] for q in ["N","K","H","top","theta","common"]),"compatible")
        l,h=map(lambda d:rat(d["t"]),data)
        check(l<=tlo<=thi<=h and l<h,"convex weights")
        PP,RR,DD,tt=polynomial(data[1],tlo,thi,common)
        check(tt==t and DD==D,"coordinates")
        P=((h-t)*P+(t-l)*PP)/(h-l)
        R=((h-t)*R+(t-l)*RR)/(h-l)
    else:check(len(data)==1,"one or two data sets")
    deg=max(max(int(q) for q in p.degrees()[:2]) for p in (P,R,D))
    print('degree',deg,'terms',len(P),len(R),'polynomial seconds',clock()-t0,flush=True)
    lo,hi,den=tensor(P,deg)
    rlo,rhi,rden=tensor(R,deg)
    dlo,dhi,dden=tensor(D,deg)
    e=46
    while (max(map(abs,lo))<<e)>(den<<56) or (max(map(abs,rhi+rlo))<<e)>(rden<<56):e-=1
    check(e>=22,'accuracy')
    p=[(x<<e)//den for x in lo]
    dl=[(x<<30)//dden for x in dlo]
    dh=[-((-x<<30)//dden) for x in dhi]
    print('scale',e,'tensor seconds',clock()-t0,flush=True)
    for sign,rr in [(1,rlo)]+([] if common else [(-1,rhi)]):
        q=[(sign*x<<e)//rden for x in rr]
        output=subprocess.run([exe],input=' '.join(map(str,[deg+1]+p+q+dl+dh)),text=True,capture_output=True)
        print(path,tlo,thi,common,sign,output.returncode,output.stdout.strip(),clock()-t0,flush=True)
        check(output.returncode==0,'marked sign')
if __name__=='__main__':
    lo,hi=map(rat,sys.argv[2:4])
    for h in map(int,sys.argv[4:] or ['0','1']):run(sys.argv[1],lo,hi,h)
