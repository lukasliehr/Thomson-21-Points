import numpy as np, json, os
BASE=os.environ.get('BASE', os.path.expanduser('~/thomson21-finish.uF4MuBsW/base/Thomson21-bend'))
def load(n):
    x=np.loadtxt(n); return x/np.linalg.norm(x,axis=1)[:,None]
P=load(BASE+'/local/reference.txt'); Z=load(BASE+'/bridge/saddle.txt')
n=21; I,J=np.triu_indices(n,1)
slot={(int(a),int(b)):k for k,(a,b) in enumerate(zip(I,J))}
gZ=(Z@Z.T)[I,J]; gP=(P@P.T)[I,J]
C=[k for k in range(210) if gZ[k]>.55]
live=json.load(open(BASE+'/bend/live.json'))
perms=[np.array(p) for p in live['permutations']]
def E(X):
    t=(X@X.T)[I,J]; return np.sum((2-2*t)**-.5)
def Egrad(X):
    d=X[I]-X[J]; r2=(d*d).sum(1); r=r2**-.5
    g=np.zeros_like(X); f=-(r**3)[:,None]*d
    np.add.at(g,I,f); np.add.at(g,J,-f)
    return r.sum(),g
def tang(X,G): return G-(G*X).sum(1)[:,None]*X
def hess(X):
    # Riemannian Hessian in tangent basis (42x42)
    B=np.zeros((n,3,2))
    for i in range(n):
        u,s,vt=np.linalg.svd(X[i][None]); B[i]=vt[1:].T
    H=np.zeros((2*n,2*n)); e,g=Egrad(X)
    for a in range(n):
        for b in range(n):
            if a==b: continue
            d=X[a]-X[b]; r2=d@d; r=r2**.5
            K=(3*np.outer(d,d)/r2-np.eye(3))/r**3
            H[2*a:2*a+2,2*a:2*a+2]+=B[a].T@K@B[a]
            H[2*a:2*a+2,2*b:2*b+2]-=B[a].T@K@B[b]
        H[2*a:2*a+2,2*a:2*a+2]-=np.eye(2)*(g[a]@X[a])
    return H,B
def align(Y,X):
    u,s,vt=np.linalg.svd(Y.T@X); O=u@vt
    return Y@O
def dist(Y,X): return np.linalg.norm(align(Y,X)-X)
