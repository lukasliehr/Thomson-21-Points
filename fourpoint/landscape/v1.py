# the soft valley about Z in the gnomonic horizontal chart Y=normalize(Z+M(S y+V v)): floor v*(y), energy e(y), stiff spectrum along the floor (exploration)
from common import *
from scipy.optimize import minimize
import sys,time,pickle
E0=167.64162239927044
H,Bt=hess(Z); w,Q=np.linalg.eigh(H); M=np.zeros((63,42))
for i in range(n): M[3*i:3*i+3,2*i:2*i+2]=Bt[i]
rot=np.array([np.cross(np.eye(3)[a],Z).ravel() for a in range(3)]).T; Rq=np.linalg.qr(M.T@rot)[0]
Hh=Q[:,[i for i in range(42) if np.linalg.norm(Rq.T@Q[:,i])<1e-3]]; wh=np.array([w[i] for i in range(42) if np.linalg.norm(Rq.T@Q[:,i])<1e-3]); B=M@Hh   # 63x39, first three soft
def chart(c): X=Z+(B@c).reshape(n,3); r=np.linalg.norm(X,axis=1); return X/r[:,None],r
def EG(c):
    Y,r=chart(c); e,g=Egrad(Y); g=tang(Y,g)/r[:,None]; return e-E0,B.T@g.ravel()
def coords(X):
    """chart coordinates of a configuration (labels as given): align, then solve the horizontal gauge by Newton"""
    Y=align(X,Z)
    for _ in range(30):
        U=Y/(Y*Z).sum(1)[:,None]-Z; a=rot.T@U.ravel()
        if np.abs(a).max()<1e-13: break
        a=np.linalg.solve(rot.T@rot,a); K=np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]]); 
        from scipy.linalg import expm
        Y=Y@expm(-K).T
    return B.T@(Y/(Y*Z).sum(1)[:,None]-Z).ravel()
def floor(y,v0=None):
    f=lambda v:EG(np.r_[y,v]); 
    def fun(v): e,g=f(v); return e,g[3:]
    r=minimize(fun,np.zeros(36) if v0 is None else v0,jac=True,method='BFGS',options=dict(gtol=1e-8,maxiter=400)); return r.fun,r.x
if __name__=='__main__':
    cp=pickle.load(open('copies.pkl','rb')); print('eig',np.round(wh[:9],3))
    tau=[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6]
    for nm,X in [('P',P),('tauP',P[tau])]+[('T%d'%i,Y) for i,Y in enumerate(cp['T'][:4])]+[("Z'%d"%i,Y) for i,Y in enumerate([X for X in cp['Z'] if dist(X,Z)>.1])]:
        c=coords(X); print(nm,np.round(c[:3],3),'|y| %.3f |v| %.3f'%(np.linalg.norm(c[:3]),np.linalg.norm(c[3:])),'chart err %.1e'%np.linalg.norm(np.abs((chart(c)[0]@chart(c)[0].T)[I,J]-(X@X.T)[I,J])))
    # floor on rays
    rng=np.random.default_rng(1)
    for ax in ([1,0,0],[0,1,0],[0,0,1],[0,.7071,.7071],[-.51,.70,-.07],[.7071,.7071,0]):
        ax=np.array(ax,float); ax/=np.linalg.norm(ax); v=None; out=[]
        for s in np.arange(.1,.71,.1):
            e,v=floor(s*ax,v); Y,_=chart(np.r_[s*ax,v]); out.append('%.1f: e %.5f |v| %.3f'%(s,e,np.linalg.norm(v)))
        print(np.round(ax,2),' | '.join(out),flush=True)
