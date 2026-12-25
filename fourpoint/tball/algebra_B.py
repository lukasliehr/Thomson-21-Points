"""Ball-arithmetic operations shared by the exchange comparisons.
Adapted from push/stationary/check.py.
"""
import json
from pathlib import Path
import sys,lzma
from math import comb
root=Path(__file__).resolve().parent
from itertools import combinations
from math import factorial
from flint import arb as A, arb_mat as Mat, ctx
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=120
repo=root.parents[1]
base=repo/'bridge'
n,m,p,s=21,63,210,57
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
    if n>64:
        k=n//2
        a=B.tolist()
        P=Mat([r[:k] for r in a[:k]])
        V=Mat([r[:k] for r in a[k:]])
        pd(P)
        pd(Mat([r[k:] for r in a[k:]])-V*P.inv()*T(V))
        return
    v=B.tolist()
    for i in range(n):
        diag=v[i][i]
        assert diag>0,('not verified PD',n,i,diag)
        for j in range(i+1,n):
            c=v[j][i]/diag
            for k in range(i+1,j+1): v[j][k]-=c*v[k][i]
def cap(M,t):
    # Strict upper bound on the matrix 2-norm.
    if M.nrows()>M.ncols(): M=T(M)
    pd(eye(M.nrows())*(A(t)**2)-M*T(M))
def small(M,t):
    assert sum(x*x for x in M.entries())<A(t)**2
def rowmax(M,t):
    assert all(sum(x*x for x in row)<A(t)**2 for row in M.tolist())
def read(name):
    return [[A(int(w)) for w in row.split()] for row in (base/name).read_text().splitlines()]
def products(a,b):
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
def raw(X):
    U,W=cross3(X)
    a=X*T(X); b=[]; dots=[]
    g=Mat(m,1); L=Mat(p,m); stress=Mat(m,m)
    for index,(i,j) in enumerate(pairs):
        t=a[i,j]
        assert 2-2*t>A('.5')
        z=1/(2-2*t).sqrt()
        dots.append(t); b.append(z)
        for col in range(3):
            for r,l in ((i,j),(j,i)):
                f=3*r+col
                g[f,0]+=z**3*(X[l,col]-t*X[r,col])
                L[index,f]=X[l,col]
                stress[f,f]-=z**3*t/2
                stress[f,3*l+col]+=z**3/2
    return U,W,stress,L,b,dots,g
def normalize(rows):
    assert len(rows)==n and all(len(r)==3 for r in rows)
    return Mat([[a/sum(b*b for b in r).sqrt() for a in r] for r in rows])

CENTRE=next((a[7:] for a in sys.argv if a.startswith('centre=')),'second')
X=normalize([[A(int(w)) for w in row.split()] for row in ((repo/'push/stationary/second.txt') if CENTRE=='second' else root/(CENTRE+'.txt')).read_text().splitlines()])
U,W,stress,L,b,dots,g0=raw(X)

base_energy=sum(b)-A('167.6416224')
import numpy as _np
GMIN=A('%.5f'%(float(_np.linalg.eigvalsh(_np.array([[float(v.mid()) for v in r] for r in (T(X)*X).tolist()]))[0])-.0001))      # verified lower bound for the eigenvalues of X'X
pd(T(X)*X-eye(3)*GMIN);pd(W*T(W))
I=eye(m); J=I-T(U)*U
TJ=L*J
K=A('5.5')
AF=J*stress*J+T(U)*U*K
BF=U*K-U*stress*J
Kr=U*stress*T(U)+eye(n)*K
pd(Kr); pd(eye(n)*A('5.501')-Kr)
b2=[w**2 for w in b]; bb=[w.sqrt() for w in b]
Bpair=scale(TJ,b2)
metric=AF+T(Bpair)*scale(Bpair,b)*A('1.5')
def vcat(*args):
    return Mat([row for a in args for row in a.tolist()])
def rowblock(A,start,end):return Mat(A.tolist()[start:end])
def repeated(v,w):
    return Mat([[a*b for a in vr for b in wr] for vr,wr in zip(v.tolist(),w.tolist(),strict=True)])

