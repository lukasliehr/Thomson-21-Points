"""Verified exclusion regions about approximations to constrained minima.
Only the explicitly priced .44 comparisons need be imposed on the input."""
import json,time
from pathlib import Path
import sys,lzma
from math import comb
root=Path(__file__).resolve().parent
from itertools import combinations
from math import factorial
from flint import arb as A, arb_mat as Mat, ctx
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=135
base=root.parent.parent/'local'
n,m,p,s=21,63,210,60
pairs=list(combinations(range(n),2))
def T(a): return a.transpose()
def eye(k):
    z=Mat(k,k)
    for i in range(k): z[i,i]=1
    return z
def diag(d):
    z=Mat(len(d),len(d))
    for i,x in enumerate(d): z[i,i]=x
    return z
def scale(a,v):
    assert a.nrows()==len(v)
    return Mat([[w*x for x in row] for row,w in zip(a.tolist(),v)])
def hcat(*args):
    return Mat([sum(row,[]) for row in zip(*(a.tolist() for a in args))])
def cols(a,start,end):
    return Mat([row[start:end] for row in a.tolist()])
def pd(B):
    # Symmetric interval LDL using the lower triangle.
    n=B.nrows()
    assert n==B.ncols()
    v=B.tolist()
    for i in range(n):
        diag=v[i][i]
        assert diag>0,('not verified PD',n,i,diag)
        for j in range(i+1,n):
            c=v[j][i]/diag
            for k in range(i+1,j+1): v[j][k]-=c*v[k][i]
def products(a,b,dots):
    # For columns u of a and v of b, D_i(u,v)=u_i.v_i and Q_ij(u,v).
    ax=a.tolist(); bx=b.tolist()
    left=[T(Mat(ax[3*i:3*i+3])) for i in range(n)]
    right=[Mat(bx[3*i:3*i+3]) for i in range(n)]
    on=[x*y for x,y in zip(left,right)]
    cross=[((left[i]*right[j]+left[j]*right[i]-(on[i]+on[j])*v)/2).entries()
           for (i,j),v in zip(pairs,dots)]
    return Mat([x.entries() for x in on]),Mat(cross)
def cross3(X):
    W=Mat(3,m); U=Mat(n,m)
    for i,row in enumerate(X.tolist()):
        for j,w in enumerate(row):
            U[i,3*i+j]=w
            W[(j+1)%3,3*i+j]=row[(j+2)%3]
            W[(j+2)%3,3*i+j]=-row[(j+1)%3]
    return U,W
def vcat(*args):
    return Mat([row for a in args for row in a.tolist()])
def rowblock(A,start,end):return Mat(A.tolist()[start:end])
def normed(rows):
    assert len(rows)==n and all(len(r)==3 for r in rows)
    return Mat([[A(x)/A(sum(t*t for t in r)).sqrt() for x in r] for r in rows])
def new(raw):
    assert raw[0]==84 and len(raw)==36
    bits=[(v-63)>>k&1 for v in raw[1:] for k in range(5,-1,-1)]
    return [bits[j*(j-1)//2+i] for i,j in pairs]
def block(V,a,b,c,d):
    return Mat([r[c:d] for r in V.tolist()[a:b]])
def repeated(v,w):
    return Mat([[a*b for a in vr for b in wr] for vr,wr in zip(v.tolist(),w.tolist(),strict=True)])
def check(one,graph,target):
    r=A(one['r'])/10000
    rad=A(one['rad'])/10000
    shift=A(one['shift'])/10**9
    gamma=A(one['gamma'])/10**9
    margin=A(one['margin'])/10**8
    rho=A(one['lower'])/10000
    assert 0<r and r<A('.4') and margin>0 and shift>0 and gamma>0
    X=normed(one['shape'])
    xx=X*T(X)
    U,W=cross3(X)
    pd(W*T(W));pd(T(X)*X-eye(3)*rho)
    sd=A('.999999')*r*r
    assert rho>6 and sd<rho and rad>0 and 3*rad*rad<rho*rho and rad*rad<sd*(rho-sd/2)
    I=eye(m);J=I-T(U)*U
    A0=Mat(m,m);L=Mat(p,m);g=Mat(m,1)
    dots=[];b=[];energy=A(0)
    assert len(one['weights'])==p
    for ix,(i,j) in enumerate(pairs):
        a=xx[i,j]
        w=A(one['weights'][ix])/10**9
        assert (w<=0 if graph[ix] else w>=0)
        assert a<A('.767')
        z=1/(2-2*a).sqrt();v=z**3+w
        energy+=z+w*(a-A('.44'))
        dots.append(a);b.append(z)
        for k in range(3):
            for h,l in ((i,j),(j,i)):
                f=3*h+k
                L[ix,f]=X[l,k]
                g[f,0]+=v*(X[l,k]-a*X[h,k])
                A0[f,f]-=v*a/2
                A0[f,3*l+k]+=v/2
    assert energy-(T(g)*g)[0,0].sqrt()*r-shift*r*r>target+margin
    k=A('5.8')
    pd(U*A0*T(U)+k*eye(n))
    BF=k*U-U*A0*J
    l=scale(L*J,[v**2 for v in b])
    H=J*A0*J+k*T(U)*U+A('1.5')*T(l)*scale(l,b)
    raw=one['basis']
    assert len(raw)==64 and all(len(row)==39 for row in raw)
    lam=[A(x)/10**9 for x in raw[0]]+[k+shift]*n
    assert all(v>0 for v in lam)
    rootlam=[v.sqrt() for v in lam]
    V=(J-T(W)*(W*T(W)).inv()*W)*Mat(raw[1:])/(10**9)
    M=hcat(V,T(U))
    Z=M*diag([1/v for v in rootlam])
    pd(T(M)*M-eye(s)*A('.999999'))
    pd(T(Z)*(H+I*shift)*Z-eye(s)*A('.999999'))
    mx=l*M
    assert all(sum(x*x for x in row)<4 for row in mx.tolist())
    D,Q=products(M,Z,dots)
    Q=scale(Q,[v**2*v.sqrt() for v in b])
    xu=scale(l*Z,[v.sqrt() for v in b])
    X1=repeated(mx,xu)
    F=(T(BF*Z)*D+T(xu)*(3*Q+A('2.5')*X1)).tolist()
    inv=[1/t for t in lam]
    P=[[[F[i][j*s+h]/rootlam[j] for h in range(s)] for j in range(s)] for i in range(s)]
    C=T(Mat([[(P[i][j][h]+P[j][h][i]+P[h][i][j])/(2*rootlam[i]*(inv[i]+inv[j]+inv[h])) for h in range(s)]
              for i in range(s) for j in range(s)]))
    V=vcat(Q,X1,C)
    del Q,X1,D,C,F,P
    G=V*T(V)
    # gamma W^{-1} + VV^T on the first two blocks
    i0=eye(p)
    mu=A('.74')
    det=-r*mu*(1-r/mu)-A('2.25')
    assert det<0
    left=block(G,0,p,0,p)+i0*(gamma*(1-r/mu)/det)
    mix=block(G,0,p,p,2*p)-i0*(A('1.5')*gamma/det)
    right=block(G,p,2*p,p,2*p)+i0*(-gamma*r*mu/det)
    ri=right.inv()
    sch=left-mix*ri*T(mix)
    pd(-sch)
    v=block(G,2*p,2*p+s,p,2*p)
    u=block(G,2*p,2*p+s,0,p)-v*ri*T(mix)
    q=block(G,2*p,2*p+s,2*p,2*p+s)
    loss=(q-v*ri*T(v)-u*sch.inv()*T(u))/gamma
    pd(eye(s)*(A('.999999')-gamma*r*r)-loss)
    print(one['index'],'Gram',float(rad),'excess',float(margin),'constraints',sum(x!=0 for x in one['weights']),flush=True)
rows=(root.parent.parent/'hinges'/'after.g6').read_bytes().splitlines()
assert len(rows)==36
P=normed([[int(v) for v in row.split()] for row in (base/'reference.txt').read_text().splitlines()])
G=P*T(P)
target=sum(1/(2-2*G[i,j]).sqrt() for i,j in pairs)
with lzma.open(root/'balls.xz','rt') as f:tests=json.load(f)
assert [v['index'] for v in tests]==[i for i in range(36) if i not in (9,14)]
if len(sys.argv)>1:
    subset=set(map(int,sys.argv[1:]))
    assert subset.issubset({v['index'] for v in tests})
    tests=[v for v in tests if v['index'] in subset]
start=time.perf_counter()
for v in tests:check(v,new(rows[v['index']]),target)
print('Verified',len(tests),'comparisons in',round(time.perf_counter()-start,1),'seconds')
