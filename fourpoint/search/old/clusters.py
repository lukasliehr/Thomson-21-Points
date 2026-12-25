"""Nodal description of point clusters (4 or 5 points) in a labelled box: real sample configurations, unisolvent nodes, bases, localizing weights, shared moments."""
import numpy as np, itertools, hashlib, pickle, os
from math import comb
from pathlib import Path
import scipy.linalg as la
CH=np.polynomial.chebyshev
def expo(d,v):
    if v==1: return [(a,) for a in range(d+1)]
    return [(a,)+r for a in range(d+1) for r in expo(d-a,v-1)]
def expsorted(d,v): return sorted(expo(d,v),key=lambda e:(sum(e),e))
def sample(X0,ed,lo,hi,N,rng,orient,sweeps=40):
    """real configurations of the cluster inside the box: random vertex moves with rejection"""
    k=len(X0); p=np.array(ed); B=X0[None]+rng.normal(size=(6*N,k,3))*rng.uniform(.01,.3,size=(6*N,1,1)); B/=np.linalg.norm(B,axis=2)[:,:,None]
    def ok(B):
        t=np.einsum('bei,bei->be',B[:,p[:,0]],B[:,p[:,1]]); q=((t>=lo)&(t<=hi)).all(1)
        for a,b,c,d in orient: q&=np.einsum('bi,bi->b',np.cross(B[:,a],B[:,b]),B[:,c])*np.einsum('bi,bi->b',np.cross(B[:,a],B[:,b]),B[:,d])<=0
        return q
    A=B[ok(B)]
    if len(A)==0: A=X0[None]
    A=A[rng.integers(len(A),size=N)].copy()
    for s in range(sweeps):
        j=s%k; C=A.copy(); C[:,j]+=rng.normal(size=(N,3))*10**rng.uniform(-1.5,-.2,size=(N,1)); C[:,j]/=np.linalg.norm(C[:,j],axis=1)[:,None]; q=ok(C); A[q]=C[q]
    return A
class Cluster:
    """verts sorted; h: half degree; bounds(e)->(lo,hi); X0: reference positions of the vertices"""
    def __init__(s,verts,h,bounds,X0,orient=(),seed=0,cache=None):
        s.v=tuple(verts); s.h=h; k=len(s.v); s.ed=list(itertools.combinations(range(k),2)); nv=len(s.ed); s.lo=np.array([bounds((s.v[a],s.v[b]))[0] for a,b in s.ed],float); s.hi=np.array([bounds((s.v[a],s.v[b]))[1] for a,b in s.ed],float); s.orient=[tuple(o) for o in orient]
        key=hashlib.md5(repr((s.v,h,np.round(s.lo,7).tolist(),np.round(s.hi,7).tolist(),s.orient,4)).encode()).hexdigest(); fn=Path(cache)/(key+'.npz') if cache else None
        if fn and fn.exists():
            try: d=np.load(fn); s.Xn=d['Xn']; s._finish(d['R'],d['keep']); return
            except Exception: pass
        rng=np.random.default_rng(seed); ex=expsorted(2*h,nv); E=np.array(ex); nm=len(ex); s.rank=None
        X=sample(X0,s.ed,s.lo,s.hi,int(2.2*nm)+400,rng,s.orient); M=s.vander(X,E)*np.sqrt(2.)**((E>0).sum(1)); M/=np.sqrt(len(X))
        # orthonormal polynomials on the sample; rank by the sharp drop
        Q,Rr,pv=la.qr(M,mode='economic',pivoting=True); d=np.abs(np.diag(Rr)); r=int((d>1e-9*d[0]).sum()); s.gapinfo=(d[r-1]/d[0],d[r]/d[0] if r<len(d) else 0.)
        Q=Q[:,:r]; _,_,pn=la.qr(Q.T,mode='economic',pivoting=True); s.Xn=X[np.sort(pn[:r])]
        # basis of degree <= h, orthonormal on the sample
        nb=sum(1 for e in ex if sum(e)<=h); dh=np.abs(np.diag(np.linalg.qr(M[:,:nb])[1])); good=np.where(dh>1e-9*dh.max())[0]; q=len(good)
        # keep graded structure: orthonormalise in graded order instead of pivoted order
        keep=[];Rg=None
        if q==nb: keep=np.arange(nb); Rg=np.linalg.qr(M[:,:nb])[1]
        else: keep=good; Rg=np.linalg.qr(M[:,keep])[1]
        if fn: np.savez(fn,Xn=s.Xn,R=Rg,keep=keep)
        s._finish(Rg,keep)
    def scaled(s,X):
        p=np.array(s.ed); t=np.einsum('bei,bei->be',X[:,p[:,0]],X[:,p[:,1]]); return t,(2*t-s.lo-s.hi)/(s.hi-s.lo)
    def vander(s,X,E):
        t,u=s.scaled(X); T=CH.chebvander(u,int(E.max()) if E.size else 0); out=np.ones((len(X),len(E)))
        for q in range(E.shape[1]): out*=T[:,q][:,E[:,q]]
        return out
    def _finish(s,R,keep):
        h=s.h; nv=len(s.ed); s.N=len(s.Xn); k_=len(s.v); F=[(0,)*nv]; seen=set(F)     # order the nodes: the first ones determine the shared moments
        for a,b,c in itertools.combinations(range(k_),3):
            es=[s.ed.index((a,b)),s.ed.index((a,c)),s.ed.index((b,c))]
            for e in expsorted(2*h,3):
                f=[0]*nv
                for q,v in zip(es,e): f[q]=v
                if tuple(f) not in seen: seen.add(tuple(f)); F.append(tuple(f))
        F=np.array(F); V_=(s.vander(s.Xn,F)*np.sqrt(2.)**((F>0).sum(1))).T; _,_,pv=la.qr(V_,mode='economic',pivoting=True); m_=len(F); s.Xn=s.Xn[np.r_[np.sort(pv[:m_]),np.sort(pv[m_:])]]
        ex=expsorted(h,nv); E=np.array(ex); s.keep=keep; s.R=R; s.Eh=E; deg=E.sum(1)[keep]
        Ph=la.solve_triangular(R,(s.vander(s.Xn,E)*np.sqrt(2.)**((E>0).sum(1)))[:,keep].T,trans='T').T; s.deg=deg
        t,u=s.scaled(s.Xn); s.w=[np.ones(s.N)]; s.names=['one']; s.Phi=[Ph]
        c1=int((deg<=h-1).sum())
        for q in range(nv): s.w.append(1-u[:,q]**2); s.names.append(('box',q)); s.Phi.append(Ph[:,:c1])
        k=len(s.v); X=s.Xn; det=lambda a,b,c:np.einsum('bi,bi->b',np.cross(X[:,a],X[:,b]),X[:,c]); c2=int((deg<=(2*h-3)//2).sum())
        for a,b,c in itertools.combinations(range(k),3): d=det(a,b,c)**2; s.w.append(d/d.max()); s.names.append(('det',(a,b,c))); s.Phi.append(Ph[:,:c2])
        if 2*h>=4:
            c3=int((deg<=(2*h-4)//2).sum())
            for a,b,c,d in s.orient: z=-det(a,b,c)*det(a,b,d); s.w.append(z/z.max()); s.names.append(('or',(a,b,c,d))); s.Phi.append(Ph[:,:c3])
        # shared moments: constant, pure pair and three-point monomials of degree <= 2h
        sh=[]; seen=set()
        for a,b,c in itertools.combinations(range(k),3):
            es=[s.ed.index((a,b)),s.ed.index((a,c)),s.ed.index((b,c))]
            for e in expsorted(2*h,3):
                if sum(e)==0: continue
                f=[0]*nv
                for q,v in zip(es,e): f[q]=v
                f=tuple(f)
                if f not in seen: seen.add(f); sh.append((f,(a,b,c),e))
        s.shared=sh; F=np.array([(0,)*nv]+[f for f,_,_ in sh]); s.scv=np.sqrt(2.)**((F>0).sum(1)); s.V=(s.vander(s.Xn,F)*s.scv).T; s.Ec=np.linalg.inv(s.V[:,:len(F)]); s.Cc=-s.Ec@s.V[:,len(F):]   # V: ns1 x N, scaled by scv
    def dims(s): return tuple(p.shape[1] for p in s.Phi)
