"""Numerical proposals for the graph comparison. Independent checker uses only saved integers."""
from generic import *
import json,lzma
def propose(t,Y):
    G=graphs[t];y=Y[t]
    a=(y@y.T)[i,j];b1=1/np.sqrt(2-2*a)
    L=(y[i,None]@D[j]+y[j,None]@D[i])[:,0]
    U=np.einsum('ij,ijk->ik',y,D)
    TJ=(L@(I-U.T@U))*b1[:,None]**2
    En,g,e,Kr,P=mode_data(y,G,k=5.8)
    en=En-b.sum()
    lo,hi=constrain(G)
    wgt=1000*(np.minimum(a-lo,0)+np.maximum(a-hi,0))
    assert np.min(np.linalg.eigvalsh(Kr))>.01
    def trial(r):
        lam0=round((.963*en-r*g)/(r*r),9)
        out=P(lam0)
        if out is None:return None
        lam,Z,H3,xm,Q=out
        M=Z*np.sqrt(lam)
        X=flat(outer(TJ@M,TJ@Z))*np.sqrt(b1)[:,None]
        V=np.vstack((Q,X))
        K=H3.reshape(-1,60)
        h=r
        J=np.array([[-.74*h,1.5],[1.5,1-h/.74]])
        A=V@V.T;B=V@K; C=K.T@K
        B0=np.kron(np.linalg.inv(J),np.eye(p))
        # Search normalized quartic cost, only successful tests become candidates.
        for amt in [.68,.6,.73,.77,.53,.81,.85,.88,.92,.95,.97]:
            gamma=round(amt/(r*r),9)
            T=gamma*B0+A
            try:
                TT=T[p:,p:]
                R=T[:p,p:]
                S=T[:p,:p]-R@np.linalg.solve(TT,R.T)
                np.linalg.cholesky(-S)
            except np.linalg.LinAlgError: continue
            loss=(C-B.T@np.linalg.solve(T,B))/(4*gamma)
            score=1-amt-np.linalg.eigvalsh(loss)[-1]
            if score>.005:
                rho=int(10000*np.linalg.eigvalsh(y.T@y)[0]-1)
                radius=int(10000*r*np.sqrt(rho/1e4-.5*r*r)-1)
                proposed=dict(index=t,lower=rho,rad=radius,r=int(round(1e4*r)),shift=int(round(1e9*lam0)),gamma=int(round(1e9*gamma)),
                              weights=np.rint(wgt*1e9).astype('int64').tolist(),shape=np.rint(y*1e11).astype('int64').tolist(),
                              margin=int(en*.035*1e8),basis=np.rint(np.vstack((lam[:39],M[:,:39]))*1e9).astype('int64').tolist())
                return proposed
        return None
    r0=.1;best=trial(.1)
    assert best
    for step in [.08,.04,.02,.01,.005,.0025]:
        while r0+step<.35:
            v=trial(r0+step)
            if v is None:break
            r0+=step;best=v
    return best
