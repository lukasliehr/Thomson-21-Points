"""Numerical search of negative slack by multistart constrained minimization.
The three side lengths in radians have linear constraints. Feature-cut sides
are held fixed during each solve, so both sides are searched at jumps.
"""
import ctypes as C
import numpy as np
_lib=C.CDLL('./slack.so')
arr=np.ctypeslib.ndpointer(np.float64,flags='C_CONTIGUOUS')
_lib.compute.argtypes=[C.c_int]*7+[C.c_double]*3+[arr,C.c_int,arr,arr,arr,arr,C.c_int]
_lib.compute.restype=None
class Eval:
    def __init__(self,m,x):
        self.m=m
        self.mode=int(hasattr(m,'theta'))
        self.theta=getattr(m,'theta',0.)
        P=getattr(m,'nleg',m.lpdeg)
        self.args=[m.N,m.K,m.H,P,getattr(m,'local',0),self.mode,len(getattr(m,'aux',[])),m.lo,m.tmax,self.theta]
        arrays=[x[:1+m.H]]
        for k,M in enumerate(m.blocks(x)):
            arrays.append(M.ravel())
        if self.mode:
            for k,aux in enumerate(m.aux,start=m.K+1):
                M=np.zeros((m.nk[k],m.nk[k]))
                i,j=m._iu[k];a=x[m.off[k]:m.off[k+1]]/np.where(i==j,1,np.sqrt(2))
                M[i,j]=M[j,i]=a
                arrays.extend([np.array(aux),M.ravel()])
        arrays.append(x[m.offlp:m.offlp+P])
        if self.mode:
            T=np.array([[-.7,-.7,-.7],[-.7,-.7,.5],[-.7,.5,.5],[.5,.5,.5]])
            A,b=m.rows(*T.T)
            arrays.append(A[:,m.offlp+P:]@x[m.offlp+P:])
        self.args.append(np.ascontiguousarray(np.concatenate(arrays)))
    def compute(self,T,rounds=0):
        a=np.ascontiguousarray(np.arccos(np.clip(T,-1,1)))
        I=np.ascontiguousarray((T>=self.theta).astype(float))
        val,grad=np.empty(len(T)),np.empty_like(a)
        _lib.compute(*self.args,len(T),a,I,val,grad,rounds)
        U=np.cos(a)
        if self.mode:
            U=np.where(I>0,np.maximum(U,self.theta+1e-13),np.minimum(U,self.theta-1e-13))
        return val,grad,U
def separate(m,x,S,z,rng,it):
    e=Eval(m,x)
    R=m.random(9500,rng)
    if e.mode:
        # Seed the endpoints of both sides of each discontinuity.
        extra=[]
        for s in [-1,1]:
            U=R[:1500].copy()
            U[np.arange(len(U)),rng.integers(3,size=len(U))]=e.theta+s*1e-10
            U.sort(axis=1)
            extra.append(U[m.in_domain(U)])
        R=np.vstack([R,*extra])
    vals=e.compute(R)[0]
    starts=np.argsort(vals)[:max(125,min(750,(vals<0).sum()))]
    S1=S[z>max(1e-7,z.max()*1e-5)]
    if len(S1)>800:
        S1=S[np.argsort(-z)[:800]]
    T=np.vstack([R[starts],S1,R[:90]])
    V,G,U=e.compute(T,rounds=28)
    U.sort(axis=1)
    l=np.argsort(V)
    # Prefer different local minima.
    _,p=np.unique(np.round(U[l],5),axis=0,return_index=True)
    p=l[np.sort(p)]
    U,V=U[p],V[p]
    ok=m.in_domain(U)
    U,V=U[ok],V[ok]
    if len(U)==0:raise ValueError("No candidate")
    A,b=m.rows(*U[:250].T)
    err=np.max(abs(A@x+b-V[:250]))
    if err>1e-8: raise ValueError(f"mismatch {err}")
    return U[:900],V[:900]
