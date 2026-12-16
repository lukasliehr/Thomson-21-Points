"""Numerical proposal only. The interval checker does not use this script."""
from pathlib import Path
from itertools import combinations
import os,lzma,struct
for var in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[var]='1'
import numpy as np
from scipy.linalg import null_space

case=Path(__file__).resolve().parent
pairs=list(combinations(range(21),2))
def rot(C,V,W,Z):
    return np.einsum('abc,ai,bj,ck->ijk',C,V,W,Z,optimize=True)
def generate(anchor,filename):
    X=np.loadtxt(case/anchor)
    X/=np.linalg.norm(X,axis=1)[:,None]
    n=len(X);m=3*n;N=len(pairs)
    I=np.eye(m)
    D=np.eye(m).reshape(n,3,m); U=np.einsum('ij,ijk->ik',X,D)
    W=np.cross(X[:,:,None],D,axis=1).sum(axis=0)
    i,j=np.triu_indices(n,1)
    a=(X@X.T)[i,j]; b=1/np.sqrt(2-2*a)
    L=(X[i,None]@D[j]+X[j,None]@D[i])[:,0]
    F=D.transpose(0,2,1)@D
    Q=D.transpose(0,2,1)[i]@D[j]
    Q=(Q+Q.transpose(0,2,1))/2
    A=np.einsum('p,pij->ij',b**3,Q-a[:,None,None]*(F[i]+F[j])/2)
    H=A+1.5*(L.T*b**5)@L
    J=I-U.T@U
    WT=null_space(W)
    C0=np.einsum('pi,pj,pk->ijk', (2.5*b**7)[:,None]*L,L,L,optimize=True)

    T=np.zeros((3,len(pairs)))
    for row,edges in enumerate([[(0,2),(1,5)],
                                 [(7,8),(7,19),(10,20),(11,20)],
                                 [(6,11),(6,19),(8,16),(10,16)]]):
        for index,pair in enumerate(edges):
            T[row,pairs.index(pair)]=1 if index<len(edges)//2 else -1
    nu=T.T@np.diag([.55/2,.55/4,.55/4])@T
    k,mu,steps=20,.22,180
    err=nu[:,None]*L if nu.ndim==1 else nu@L
    G=H+L.T@err
    B=J@G@J+k*U.T@U
    e,R=np.linalg.eigh(WT.T@B@WT)
    assert min(e)>mu
    V=WT@R
    C=C0+np.einsum('pi,pjk->ijk', (3*b**5)[:,None]*L+2*err,Q,optimize=True)-np.einsum('pi,pjk->ijk',U@G@J,F,optimize=True)
    C=(C+C.transpose(1,2,0)+C.transpose(2,0,1))/3
    d=e-mu
    c=rot(C,V,V,V)
    c/=np.sqrt(d[:,None,None]*d[None,:,None]*d[None,None,:])
    S=np.diag(d**(-.5))
    S/=S.trace()
    best=1.e30
    for step in range(steps):
        # Weighted least squares over the three choices of first index.
        w,P=np.linalg.eigh(np.sqrt(d[:,None]*d[None,:])*S)
        f=rot(c,P,P,P)
        h=1/np.maximum(w,1e-14)
        y=3*h[:,None,None]*f/(h[:,None,None]+h[None,:,None]+h[None,None,:])
        t=P*np.sqrt(d[:,None])
        v=t@y.reshape(len(w),-1)
        M=v@v.T
        lam,Q0=np.linalg.eigh(M)
        sig=np.sqrt(max(lam))
        if sig<best:
            best=sig
            witness=(y,t,P)
        # Exponential update to the weight on the largest directions.
        v,U0=np.linalg.eigh(S)
        M=U0@np.diag(np.log(np.maximum(v,1.e-14)))@U0.T+.055*M/max(lam)
        v,U0=np.linalg.eigh(M)
        S=U0@np.diag(np.exp(v))@U0.T
        S/=S.trace()
    y,t,P=witness
    M=V@(P*np.sqrt(d[:,None]))
    result=rot(y,M.T,M.T,M.T)
    print(anchor,'estimated contraction norm',best)
    data=struct.pack('<%di'%result.size,*np.rint(result.ravel()*2**20).astype(int))
    (case/filename).write_bytes(lzma.compress(data,preset=5))
if __name__=='__main__':
    generate('reference.txt','proposal.xz')
    generate('saddle.txt','central.xz')
