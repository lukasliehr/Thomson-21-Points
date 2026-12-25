"""Reduced-feature labelled three-point SDP for 21 points, no symmetry assumed. Numerical proposals only."""
import os,sys,json,time,ctypes as ct,itertools,pickle
from pathlib import Path
import numpy as np, scipy.linalg as la
from numpy.polynomial import chebyshev as CH
HERE=Path(__file__).resolve().parent
lib=ct.CDLL(str(HERE/'loc.so')); blas=ct.CDLL('libopenblas.so')
NTH=int(os.environ.get('NTHREAD','8')); lib.set_threads(NTH)
P=lambda a:a.ctypes.data_as(ct.c_void_p)
lib.loc_alpha.restype=ct.c_double
S2=np.sqrt(2.)
n=21; I,J=np.triu_indices(n,1); PAIRS=list(zip(I.tolist(),J.tolist())); SLOT=np.full((n,n),-1); SLOT[I,J]=SLOT[J,I]=np.arange(210)
TRI=np.array(list(itertools.combinations(range(n),3))); NT_=len(TRI); PID=np.stack([SLOT[TRI[:,0],TRI[:,1]],SLOT[TRI[:,0],TRI[:,2]],SLOT[TRI[:,1],TRI[:,2]]],1)
E0=167.64162239927044; U=167.6416224
def c64(a): return np.ascontiguousarray(a,dtype=np.float64)
def mexps(d): return sorted((e for e in itertools.product(range(d+1),repeat=3) if sum(e)<=d),key=lambda e:(sum(e),e))
class Grid:
    """unisolvent points and matrices for degree D"""
    cache={}
    def __new__(cls,D):
        if D in cls.cache: return cls.cache[D]
        g=object.__new__(cls); cls.cache[D]=g; g.D=D; d=D//2
        x=np.cos((np.arange(D+1)+.5)*np.pi/(D+1)); X=np.array(list(itertools.product(x,repeat=3)))
        E=mexps(D); pure=[tuple(k if a==ax else 0 for a in range(3)) for ax in range(3) for k in range(1,D+1)]
        mixed=[e for e in E if sum(v>0 for v in e)>1]; g.exps=[(0,0,0)]+pure+mixed; g.N=len(g.exps); g.nl=len(mixed)
        def vand(X,ex,D): T=[CH.chebvander(X[:,a],D) for a in range(3)]; return np.stack([T[0][:,i]*T[1][:,j]*T[2][:,k] for i,j,k in ex],1)
        nor=np.array([S2**sum(v>0 for v in e) for e in g.exps]); A=vand(X,g.exps,D)*nor
        _,_,piv=la.qr(A.T,pivoting=True,mode='economic'); g.pts=X[np.sort(piv[:g.N])]; V=vand(g.pts,g.exps,D); g.W=c64(np.linalg.inv(V).T); g.cond=np.linalg.cond(V*nor)
        B=[mexps(d),mexps(d-1),mexps((D-3)//2)]; ph=lambda b:vand(g.pts,b,d)*np.array([S2**sum(v>0 for v in e) for e in b])
        g.basis=B; g.Phi=[ph(B[0]),ph(B[1]),ph(B[1]),ph(B[1]),ph(B[2])]; g.nb=np.array([p.shape[1] for p in g.Phi],np.int32); g.PhiF=np.concatenate([p.ravel() for p in g.Phi]); g.bs=int((g.nb.astype(int)**2).sum())
        g.T=[CH.chebvander(g.pts[:,a],D) for a in range(3)]
        # pairs: variable xi of the chord, 2D+2 points
        N1=2*D+2; g.N1=N1; g.xi=np.cos((np.arange(N1)+.5)*np.pi/N1); g.V1=CH.chebvander(g.xi,N1-1); g.V1i=np.linalg.inv(g.V1).T
        p1=CH.chebvander(g.xi,D)*np.r_[1,np.full(D,S2)]; g.nb1=np.array([D+1,D+1],np.int32); g.PhiF1=np.concatenate([p1.ravel(),p1.ravel()]); g.bs1=2*(D+1)**2
        return g
def coord(slo,shi,lo,hi,D):
    p=2*D+2; xi=np.cos((np.arange(p)+.5)*np.pi/p); s=(slo+shi)/2+(shi-slo)/2*xi; t=1-s*s/2
    T=CH.chebvander(xi,p-1).T*(np.where(np.arange(p)==0,1.,2.)/p)[:,None]; F=T@(s[:,None]*CH.chebvander((2*t-lo-hi)/(hi-lo),D))
    Q,R=la.qr(F); W=Q.copy(); W[:,:D+1]=Q[:,:D+1]@np.linalg.inv(R[:D+1,:].T); return W
def nk_(D,k): d=D//2; return d if k==0 else d-k+1
def rebox(lo0,hi0,lo1,hi1,D):
    """matrix G with T_a(s0)=sum_b G[a,b] T_b(s1)"""
    d=D//2; x=np.cos((np.arange(d+1)+.5)*np.pi/(d+1)); t=(lo1+hi1)/2+(hi1-lo1)/2*x; s0=(2*t-lo0-hi0)/(hi0-lo0); A=CH.chebvander(s0,d); B=CH.chebvander(x,d); return np.linalg.solve(B,A).T
class Feat:
    """feature spaces: V[r][k] array (21,nk,rank), Vg[r] (rank0,) in the Chebyshev bases of a given box"""
    def __init__(s,D,lo,hi,V,Vg,tails=()): s.D,s.lo,s.hi,s.V,s.Vg,s.tails=D,lo.copy(),hi.copy(),V,Vg,list(tails)   # tails: list of Feat whose columns carry fixed weights
    def to(s,D,lo,hi):
        d0,d1=s.D//2,D//2; V=[];Vg=[]
        G=[rebox(s.lo[k],s.hi[k],lo[k],hi[k],2*max(d0,d1)) for k in range(210)]
        for r in range(n):
            row=[]; g=s.Vg[r].copy()
            for k in range(d1+1):
                nn=nk_(D,k)
                if k>d0: row.append(np.zeros((n,nn,0))); continue
                A=s.V[r][k]; out=np.zeros((n,nn,A.shape[2]))
                for j in range(n):
                    if j==r: continue
                    g0=G[SLOT[r,j]]
                    if k==0:
                        a=A.shape[1]; m=min(nn,d1); full=g0[1:a+1].T@A[j]; g+=full[0]; q=min(nn,a); out[j,:q]=full[1:1+q]
                    else:
                        a=A.shape[1]; full=g0[:a].T@A[j]; q=min(nn,a); out[j,:q]=full[:q]
                row.append(out)
            V.append(row); Vg.append(g)
        return Feat(D,lo,hi,V,Vg,[t.to(D,lo,hi) for t in s.tails])
def orth(M,keep,tol=1e-7):
    """orthonormal basis (column space) with at most keep columns of a weighted stack M (features x cols)"""
    if M.shape[1]==0: return M
    u,s,_=la.svd(M,full_matrices=False); q=min(keep,int((s>tol*s[0]).sum())) if len(s) and s[0]>0 else 0; return u[:,:q]
class Lean:
    def __init__(z,lo,hi,D,feat,lam=0.,c=None,w=None,lin=None,angles=None,prow=None,verbose=True):
        """lam,w: penalty -lam*w_e (t-c)^2 ; lin: extra -lin_e t_e ; angles: (coef array nT x 3 x N of the angle functionals, tolerance per root) ; prow: list of (coef 210, const): sum coef*t+const>=0"""
        t0=time.time(); z.D=D; z.g=g=Grid(D); z.lo,z.hi=lo.copy(),hi.copy(); z.d=d=D//2; z.verbose=verbose
        z.mid,z.rad=(lo+hi)/2,(hi-lo)/2; z.nc=3*D; z.nl=g.nl; z.nk=d+1; z.lam=lam; z.c=c
        t=z.mid[PID][:,:,None]+z.rad[PID][:,:,None]*g.pts.T[None]          # nT x 3 x N
        det=1+2*t[:,0]*t[:,1]*t[:,2]-(t**2).sum(1); det=det/np.abs(det).max(1)[:,None]
        one=np.ones((NT_,g.N)); wt=np.stack([one]+[np.broadcast_to(1-g.pts[:,a]**2,(NT_,g.N)) for a in range(3)]+[det],1); z.wt=c64(wt)
        z._features(feat); z._functionals(t,angles); z._direct(prow); z._pairs(lam,c,w,lin)
        z.nu=int(NT_*g.nb.sum()+210*g.nb1.sum()+z.rk.sum()+z.n1)
        if verbose: print('built %.1fs: rows %d, roots %d, functionals %d, points %d (cond %.0f)'%(time.time()-t0,z.m,z.mr,z.nf,g.N,g.cond),flush=True)
        z.init()
    # ---- features and aggregation tables
    def _features(z,feat):
        z.F=F=feat.to(z.D,z.lo,z.hi); D,d=z.D,z.d; nk=z.nk; z.rk=np.zeros((n,nk),int)
        for r in range(n):
            for k in range(nk):
                A=F.V[r][k]; nn=A.shape[1]; M=A.reshape(n*nn,-1)
                if k==0: M=np.vstack((F.Vg[r][None],M))
                sc=np.linalg.norm(M,axis=0)
                M=M/np.maximum(sc,1e-300)
                # normalise: orthonormal columns
                if M.shape[1]: M=np.linalg.qr(M)[0]
                if k==0: F.Vg[r]=M[0].copy(); M=M[1:]
                F.V[r][k]=M.reshape(n,nn,-1); z.rk[r,k]=M.shape[1]
        rows=z.rk*(z.rk+1)//2; z.angk=nk; z.ntl=len(F.tails); z.nkk=nk+1+nk*z.ntl   # after the free blocks: angle rows (two per root), then one row per fixed tail
        z.rows=np.zeros((n,z.nkk),np.int32); z.rows[:,:nk]=rows; z.tsc={}
        for q,tl in enumerate(F.tails):
            for r in range(n):
                for k in range(nk):
                    A=tl.V[r][k]; w=np.sqrt((A**2).sum()+((tl.Vg[r]**2).sum() if k==0 else 0))
                    if A.shape[2] and w>1e-9:
                        z.rows[r,nk+1+q*nk+k]=1; z.tsc[r,q,k]=w; tl.V[r][k]=A/w
                        if k==0: tl.Vg[r]=tl.Vg[r]/w
    def _functionals(z,t,angles):
        g,D,d,nk=z.g,z.D,z.d,z.nk; T=g.T; axes=[(0,1,2),(0,2,1),(1,2,0)]; z.axes=axes
        fk=[nk_(D,k)**2 for k in range(nk)]+[1]; F1=sum(fk); fo=[[q*F1+sum(fk[:k]) for k in range(nk+1)]*1+[q*F1+sum(fk[:k]) for _ in range(z.ntl) for k in range(nk)] for q in range(3)]; fk=fk+fk[:nk]*z.ntl; z.fk=np.array(fk,np.int32); z.fo=np.array(fo,np.int32).ravel().astype(np.int32); z.F1=F1; z.nf=nf=3*F1
        psi=np.zeros((NT_,nf,g.N))
        for q,(a1,a2,a3) in enumerate(axes):
            u,v,w=t[:,a1],t[:,a2],t[:,a3]; A=w-u*v; W_=(1-u*u)*(1-v*v); Q=[np.ones_like(u),A]
            for k in range(2,nk): Q.append(2*A*Q[k-1]-W_*Q[k-2])
            for k in range(nk):
                nn=nk_(D,k); s0=1 if k==0 else 0; base=(T[a1][:,s0:s0+nn,None]*T[a2][:,None,s0:s0+nn]).reshape(g.N,-1).T  # nn^2 x N
                o=fo[q][k]; psi[:,o:o+nn*nn]=base[None]*Q[k][:,None,:]
        z.ang=angles
        if angles is not None:
            coef,tol,mask=angles
            for q in range(3): psi[:,fo[q][nk]]=coef[:,q]
            z.rows[mask,nk]=2; z.angtol=tol
        Fall=psi@g.W                                                     # nT x nf x N moments
        z.F0,z.Fp,z.Fq=Fall[:,:,0].copy(),Fall[:,:,1:1+z.nc].copy(),c64(Fall[:,:,1+z.nc:])
        # offsets
        z.ro=np.zeros((n,z.nkk),np.int64); o=0
        for r in range(n):
            for k in range(z.nkk): z.ro[r,k]=o; o+=z.rows[r,k]
        z.mr=o; z.roots=TRI.astype(np.int32).ravel().copy()
        eo=np.zeros((NT_,3,z.nkk),np.int64); o=0
        for q in range(3):
            for k in range(z.nkk):
                sz=z.rows[TRI[:,q],k].astype(int)*fk[k]; eo[:,q,k]=o+np.r_[0,np.cumsum(sz)[:-1]]; o+=int(sz.sum())
        z.eo=eo; z.E=np.zeros(o)
        z.tix={r:[np.where(TRI[:,q]==r)[0] for q in range(3)] for r in range(n)}
        for r in range(n):
            for k in range(nk):
                rk=z.rk[r,k]
                if rk==0: continue
                tt,ss=np.tril_indices(rk); cc=np.where(ss==tt,1.,S2); V=z.F.V[r][k]; nn=V.shape[1]     # svec order (s<=t): index t(t+1)/2+s
                for q in range(3):
                    ts=z.tix[r][q]
                    if not len(ts): continue
                    oth=[TRI[ts,a] for a in range(3) if a!=q]; V1,V2=V[oth[0]],V[oth[1]]
                    M=(V1[:,:,None][:,:,:,ss]*V2[:,None][:,:,:,tt]+V1[:,:,None][:,:,:,tt]*V2[:,None][:,:,:,ss])*cc    # items x nn x nn x rows
                    M=M.reshape(len(ts),nn*nn,-1).transpose(0,2,1).reshape(len(ts),-1); ix=eo[ts,q,k][:,None]+np.arange(M.shape[1]); z.E[ix]=M
            for ti,tl in enumerate(z.F.tails):
                for k in range(nk):
                    kk=nk+1+ti*nk+k
                    if not z.rows[r,kk]: continue
                    V=tl.V[r][k]; nn=V.shape[1]
                    for q in range(3):
                        ts=z.tix[r][q]
                        if not len(ts): continue
                        oth=[TRI[ts,a] for a in range(3) if a!=q]; M=2*np.einsum('tas,tbs->tab',V[oth[0]],V[oth[1]],optimize=True).reshape(len(ts),-1); z.E[eo[ts,q,kk][:,None]+np.arange(nn*nn)]=M
            if z.rows[r,nk]:
                for q in range(3):
                    ts=z.tix[r][q]; z.E[eo[ts,q,nk]]=1.; z.E[eo[ts,q,nk]+1]=-1.
        z.eof=eo.ravel().copy(); z.rowsf=z.rows.ravel().astype(np.int32).copy(); z.rof=z.ro.ravel().copy()
    # ---- direct pair parts of the root blocks, extra pair rows
    def _direct(z,prow):
        D,d,nk=z.D,z.d,z.nk; np_=210*D; z.prow=prow or []; z.n1=int(z.rows[:,nk:].sum())+len(z.prow); z.m=z.mr+len(z.prow); b=np.zeros(z.m); R=np.zeros((z.m,np_))
        z.Pjj=[[None]*nk for _ in range(210)]
        for e in range(210):
            one_t2=CH.chebsub([1.],CH.chebmul([z.mid[e],z.rad[e]],[z.mid[e],z.rad[e]])); w=np.array([1.])
            for k in range(nk):
                nn=nk_(D,k); s0=1 if k==0 else 0; M=np.zeros((nn,nn,D+1))
                for a in range(nn):
                    for c in range(nn):
                        p=CH.chebmul(CH.chebmul(np.eye(a+s0+1)[a+s0],np.eye(c+s0+1)[c+s0]),w); M[a,c,:min(len(p),D+1)]=p[:D+1]
                z.Pjj[e][k]=M; w=CH.chebmul(w,one_t2)
        for r in range(n):
            for k in range(nk):
                rk=z.rk[r,k]
                if rk==0: continue
                tt,ss=np.tril_indices(rk); cc=np.where(ss==tt,1.,S2); o=z.ro[r,k]; V=z.F.V[r][k]
                for j in range(n):
                    if j==r: continue
                    e=SLOT[r,j]; X=np.einsum('as,abd,bt->std',V[j],z.Pjj[e][k],V[j],optimize=True)[ss,tt]*cc[:,None]
                    b[o:o+len(ss)]+=X[:,0]; R[o:o+len(ss),e*D:(e+1)*D]+=X[:,1:]
                    if k==0:
                        vg=z.F.Vg[r]; Y=(vg[ss][:,None]*V[j][:,tt].T+vg[tt][:,None]*V[j][:,ss].T)*cc[:,None]; R[o:o+len(ss),e*D:e*D+d]+=Y
                if k==0: vg=z.F.Vg[r]; b[o:o+len(ss)]+=vg[ss]*vg[tt]*cc
            for ti,tl in enumerate(z.F.tails):
                for k in range(nk):
                    kk=nk+1+ti*nk+k
                    if not z.rows[r,kk]: continue
                    o=z.ro[r,kk]; V=tl.V[r][k]
                    for j in range(n):
                        if j==r: continue
                        e=SLOT[r,j]; X=np.einsum('as,abd,bs->d',V[j],z.Pjj[e][k],V[j],optimize=True); b[o]+=X[0]; R[o,e*D:(e+1)*D]+=X[1:]
                        if k==0: R[o,e*D:e*D+d]+=2*V[j]@tl.Vg[r]
                    if k==0: b[o]+=(tl.Vg[r]**2).sum()
            if z.rows[r,nk]: o=z.ro[r,nk]; tl=z.angtol[r]; b[o]+=tl-2*np.pi; b[o+1]+=tl+2*np.pi
        for q,(cf,cst) in enumerate(z.prow): b[z.mr+q]=cst+cf@z.mid; R[z.mr+q,np.arange(210)*D]=cf*z.rad
        # pure-pair and constant parts of the triple functionals
        tmp=np.zeros((z.m,1)); z._fwd(z.F0[:,:,None],tmp); b+=tmp[:,0]
        X=z.Fp; lib.agg_P(NT_,z.nkk,P(z.roots),P(z.rowsf),P(z.rof),ct.c_long(z.m),P(z.fk),P(z.fo),z.nf,P(z.E),P(z.eof),P(c64(X)),D,P(PID32),ct.c_long(np_),P(R))
        z.br=b; z.Rdir=R
    def _fwd(z,u,out):
        u=c64(u); lib.agg_fwd(NT_,z.nkk,P(z.roots),P(z.rowsf),P(z.rof),ct.c_long(z.m),P(z.fk),P(z.fo),z.nf,P(z.E),P(z.eof),P(u),P(out),u.shape[2])
    def _adj(z,y):
        u=np.zeros((NT_,z.nf)); y=c64(y); lib.agg_adj(NT_,z.nkk,P(z.roots),P(z.rowsf),P(z.rof),ct.c_long(z.m),P(z.fk),P(z.fo),z.nf,P(z.E),P(z.eof),P(y),P(u)); return u
    def _pairs(z,lam,c,w,lin):
        g,D=z.g,z.D; z.nl1=D+1; Wp=np.zeros((210,g.N1,g.N1)); z.cp=np.zeros((210,D)); z.cex=np.zeros((210,D+1)); z.f0=0.; w1=np.zeros((2,g.N1)); w1[0]=1+g.xi; w1[1]=1-g.xi; z.wt1=c64(w1)
        for e in range(210):
            Qc=coord(np.sqrt(2-2*z.hi[e]),np.sqrt(2-2*z.lo[e]),z.lo[e],z.hi[e],D); Wp[e]=g.V1i@Qc
            z.f0+=Qc[0,0]; z.cp[e]+=Qc[0,1:D+1]; z.cex[e]=Qc[0,D+1:]
            x=[z.mid[e],z.rad[e]]; ex=np.zeros(3)
            if lam: q=CH.chebsub(x,[c[e]]); ex-=lam*(1. if w is None else w[e])*CH.chebmul(q,q)
            if lin is not None: ex[:2]-=lin[e]*np.array(x)
            z.f0+=ex[0]; z.cp[e,:2]+=ex[1:3]
        z.Wp=c64(Wp)
    # ---- operators
    def init(z,zz=.25):
        g=z.g; z.p=np.zeros((210,z.D)); z.q=np.zeros((NT_,z.nl)); z.ex=np.zeros((210,z.nl1))
        def eye(nI,nb,s): return np.tile(np.concatenate([np.eye(k).ravel()*s for k in nb]),(nI,1))
        z.S=[eye(NT_,g.nb,1.),eye(210,g.nb1,1.),z.geye(1.)]; z.Z=[eye(NT_,g.nb,zz),eye(210,g.nb1,zz),z.geye(zz)]; z.tm={}
    def geye(z,s):
        y=np.zeros(z.m)
        for r in range(n):
            for k in range(z.nk):
                rk=z.rk[r,k]; o=z.ro[r,k]; y[o+np.arange(rk)*(np.arange(rk)+3)//2]=s
        q=z.lps(); y[q]=s; return y
    def A(z,p,q,ex,const=False):
        g=z.g; M=np.empty((NT_,g.N)); M[:,0]=1. if const else 0.; M[:,1:1+z.nc]=p[PID].reshape(NT_,-1); M[:,1+z.nc:]=q; X=c64(M@g.W.T); S=np.empty((NT_,g.bs)); lib.loc_forward(NT_,g.N,5,P(g.nb),P(g.PhiF),P(z.wt),5*g.N,P(X),P(S))
        M1=np.empty((210,g.N1)); M1[:,0]=1. if const else 0.; M1[:,1:1+z.D]=p; M1[:,1+z.D:]=ex; X1=c64(np.einsum('eij,ej->ei',z.Wp,M1)); S1=np.empty((210,g.bs1)); lib.loc_forward(210,g.N1,2,P(g.nb1),P(g.PhiF1),P(z.wt1),0,P(X1),P(S1))
        u=np.einsum('tfl,tl->tf',z.Fq,q,optimize=True); y=np.zeros((z.m,1)); z._fwd(u[:,:,None],y); y=y[:,0]+z.Rdir@p.ravel()
        if const: y=y+z.br
        return [S,S1,y]
    def At(z,Z):
        g=z.g; G=np.empty((NT_,g.N)); lib.loc_adjoint(NT_,g.N,5,P(g.nb),P(g.PhiF),P(z.wt),5*g.N,P(Z[0]),P(G)); G=G@g.W
        G1=np.empty((210,g.N1)); lib.loc_adjoint(210,g.N1,2,P(g.nb1),P(g.PhiF1),P(z.wt1),0,P(Z[1]),P(G1)); G1=np.einsum('eij,ei->ej',z.Wp,G1)
        u=z._adj(Z[2]); q=G[:,1+z.nc:]+np.einsum('tfl,tf->tl',z.Fq,u,optimize=True); p=G1[:,1:1+z.D].copy()
        np.add.at(p,PID.ravel(),G[:,1:1+z.nc].reshape(-1,z.D)); p+=(z.Rdir.T@Z[2]).reshape(210,z.D); return p,q,G1[:,1+z.D:]
    @staticmethod
    def dot(a,b): return sum(float((x.ravel()@y.ravel())) for x,y in zip(a,b))
    # ---- global (root) blocks
    def gb(z):
        for r in range(n):
            for k in range(z.nk):
                rk=z.rk[r,k]
                if rk: yield z.ro[r,k],rk
    def mat(z,y,o,rk): M=np.zeros((rk,rk)); t,s=np.tril_indices(rk); v=y[o:o+len(t)]*np.where(s==t,1.,1/S2); M[t,s]=v; M[s,t]=v; return M
    def svec(z,M): rk=len(M); t,s=np.tril_indices(rk); return (M[t,s]+M[s,t])*.5*np.where(s==t,1.,S2)
    def lps(z): return np.concatenate([np.arange(z.ro[r,k],z.ro[r,k]+z.rows[r,k]) for r in range(n) for k in range(z.nk,z.nkk)]+[np.arange(z.mr,z.m)]).astype(int)
    def scale(z):
        g=z.g; z.sc=[]; mn=1e300
        for (nI,nb,bs),S,Z in (((NT_,g.nb,g.bs),z.S[0],z.Z[0]),((210,g.nb1,g.bs1),z.S[1],z.Z[1])):
            C,Y,D=(np.empty((nI,bs)) for _ in range(3)); v=np.empty((nI,int(nb.sum()))); mv=ct.c_double(); bad=lib.loc_scale(nI,len(nb),P(nb),P(S),P(Z),P(C),P(Y),P(D),P(v),ct.byref(mv))
            if bad: raise ValueError('scale %d'%bad)
            z.sc.append((C,Y,D,v))
        z.gs=[]
        for o,rk in z.gb():
            s,zz=z.mat(z.S[2],o,rk),z.mat(z.Z[2],o,rk); L=np.linalg.cholesky(s); w,Q=np.linalg.eigh(L.T@zz@L)
            if w[0]<=0: raise ValueError('scale root')
            v=np.sqrt(w); C=L@Q; Y=la.solve_triangular(L.T,Q,lower=False); z.gs.append((o,rk,C,Y,(Y*v)@Y.T,v,(C/v)@C.T))
        q=z.lps(); z.lp=(q,np.sqrt(z.S[2][q]*z.Z[2][q]),z.Z[2][q]/z.S[2][q])
    def nr(z,X):
        g=z.g; o0,o1=np.empty_like(X[0]),np.empty_like(X[1]); lib.loc_nr(NT_,5,P(g.nb),P(z.sc[0][2]),P(X[0]),P(o0)); lib.loc_nr(210,2,P(g.nb1),P(z.sc[1][2]),P(X[1]),P(o1)); y=np.zeros(z.m)
        for o,rk,C,Y,D,v,W in z.gs: y[o:o+rk*(rk+1)//2]=z.svec(D@z.mat(X[2],o,rk)@D)
        q,_,d=z.lp; y[q]=d*X[2][q]; return [o0,o1,y]
    def alpha(z,dX,prim):
        g=z.g; am=min(lib.loc_alpha(NT_,5,P(g.nb),P(z.sc[0][0]),P(z.sc[0][1]),P(z.sc[0][3]),P(dX[0]),int(prim)),lib.loc_alpha(210,2,P(g.nb1),P(z.sc[1][0]),P(z.sc[1][1]),P(z.sc[1][3]),P(dX[1]),int(prim)))
        for o,rk,C,Y,D,v,W in z.gs: Q=Y.T if prim else (C/v).T; am=min(am,np.linalg.eigvalsh(Q@z.mat(dX[2],o,rk)@Q.T)[0])
        q=z.lp[0]
        if len(q): am=min(am,(dX[2][q]/(z.S if prim else z.Z)[2][q]).min())
        return -1/min(am,-1e-12)
    def correct(z,mu,ds,dz):
        g=z.g; o0,o1=np.empty_like(ds[0]),np.empty_like(ds[1])
        for i,(nI,nb,o) in enumerate(((NT_,g.nb,o0),(210,g.nb1,o1))): C,Y,D,v=z.sc[i]; lib.loc_correct(nI,len(nb),P(nb),P(C),P(Y),P(v),P(ds[i]),P(dz[i]),ct.c_double(mu),P(o))
        y=np.zeros(z.m)
        for o,rk,C,Y,D,v,W in z.gs:
            K=Y.T@z.mat(ds[2],o,rk)@Y; Jm=C.T@z.mat(dz[2],o,rk)@C; T=K@(Jm/v[:,None]); R=-(T+T.T)/(v[:,None]+v[None]); y[o:o+rk*(rk+1)//2]=z.svec((Y*v)@R@(Y*v).T+mu*(Y@Y.T))
        q,v,_=z.lp
        if len(q): y[q]=(mu-ds[2][q]*dz[2][q])/z.S[2][q]
        return [o0,o1,y]
    def factor(z,reg):
        g,D=z.g,z.D; nc,nl,nf=z.nc,z.nl,z.nf; t0=time.time()
        if not hasattr(z,'Ls'): z.Ls=np.empty((NT_,nl,nl)); z.B=np.empty((NT_,nc+nf,nl)); z.CT=np.empty((NT_,nf,nf))
        Hc=np.empty((NT_,nc,nc)); Rc=np.empty((NT_,nf,nc))
        bad=lib.loc_asm(NT_,g.N,5,P(g.nb),P(g.PhiF),P(z.wt),5*g.N,P(g.W),1,nc,nl,nf,P(z.Fq),P(z.sc[0][2]),ct.c_double(reg),P(Hc),P(z.Ls),P(z.B),P(z.CT),P(Rc))
        if bad: raise ValueError('local factor %d'%bad)
        Hc1=np.empty((210,D,D)); z.L1=np.empty((210,z.nl1,z.nl1)); z.B1=np.empty((210,D,z.nl1)); dum=np.empty(1)
        bad=lib.loc_asm(210,g.N1,2,P(g.nb1),P(g.PhiF1),P(z.wt1),0,P(z.Wp),210,D,z.nl1,0,P(dum),P(z.sc[1][2]),ct.c_double(reg),P(Hc1),P(z.L1),P(z.B1),P(dum),P(dum))
        if bad: raise ValueError('pair factor %d'%bad)
        z.t('asm',t0); t0=time.time(); N=210*D; H=np.zeros((N,N)); Hv=H.reshape(210,D,210,D)
        for a in range(3):
            for b in range(3): np.add.at(Hv.transpose(0,2,1,3),(PID[:,a],PID[:,b]),Hc[:,a*D:(a+1)*D,b*D:(b+1)*D])
        for e in range(210): Hv[e,:,e]+=Hc1[e]
        Rp=z.Rdir.copy(); lib.agg_P(NT_,z.nkk,P(z.roots),P(z.rowsf),P(z.rof),ct.c_long(z.m),P(z.fk),P(z.fo),nf,P(z.E),P(z.eof),P(Rc),D,P(PID32),ct.c_long(N),P(Rp))
        S=np.zeros((z.m,z.m)); lib.agg_C(NT_,z.nkk,P(z.roots),P(z.rowsf),P(z.rof),ct.c_long(z.m),P(z.fk),P(z.fo),nf,P(z.E),P(z.eof),P(z.CT),P(S))
        for o,rk,C,Y,Dm,v,W in z.gs:
            t,s=np.tril_indices(rk); cc=np.where(s==t,1.,S2); M=(W[t][:,t]*W[s][:,s]+W[t][:,s]*W[s][:,t])*.5*cc[:,None]*cc[None]; m=len(t); S[o:o+m,o:o+m]+=M
        q,_,dg=z.lp; S[q,q]+=1/dg
        z.t('agg',t0); t0=time.time(); blas.openblas_set_num_threads(NTH)
        try:
            z.gp=1/np.sqrt(np.diag(H)); H*=z.gp[:,None]; H*=z.gp[None]; H[np.arange(N),np.arange(N)]+=reg
            z.Lp=la.cholesky(H,lower=True,overwrite_a=True,check_finite=False); z.X=la.solve_triangular(z.Lp,(Rp*z.gp[None]).T,lower=True,check_finite=False); z.Rp=Rp
            S+=z.X.T@z.X; z.gy=1/np.sqrt(np.diag(S)); S*=z.gy[:,None]; S*=z.gy[None]; S[np.arange(z.m),np.arange(z.m)]+=reg
            z.Ly=la.lapack.dpotrf(S.T,lower=0,overwrite_a=1,clean=0)
            if z.Ly[1]: raise ValueError('global factor %d'%z.Ly[1])
            z.Ly=z.Ly[0]
        finally: blas.openblas_set_num_threads(1)
        z.t('chol',t0)
    def t(z,k,t0): z.tm[k]=z.tm.get(k,0)+time.time()-t0
    def solve0(z,rp,rq,rx):
        nc=z.nc; a=c64(rq).copy(); lib.loc_sub(NT_,z.nl,P(z.Ls),P(a),0); a1=c64(rx).copy(); lib.loc_sub(210,z.nl1,P(z.L1),P(a1),0)
        w=np.einsum('trl,tl->tr',z.B,a,optimize=True); r=rp-np.einsum('erl,el->er',z.B1,a1); r=r.copy(); np.add.at(r,PID.ravel(),-w[:,:nc].reshape(-1,z.D)); y=np.zeros((z.m,1)); z._fwd(w[:,nc:,None],y); ry=-y[:,0]
        v=la.solve_triangular(z.Lp,r.ravel()*z.gp,lower=True,check_finite=False); h=z.X.T@v-ry
        dy=z.gy*la.lapack.dpotrs(z.Ly,z.gy*h,lower=0)[0]
        dp=(z.gp*la.solve_triangular(z.Lp,v-z.X@dy,lower=True,trans='T',check_finite=False)).reshape(210,z.D)
        u=np.concatenate([dp[PID].reshape(NT_,-1),z._adj(dy)],1); a-=np.einsum('trl,tr->tl',z.B,u,optimize=True); lib.loc_sub(NT_,z.nl,P(z.Ls),P(a),1)
        a1-=np.einsum('erl,er->el',z.B1,dp); lib.loc_sub(210,z.nl1,P(z.L1),P(a1),1); return dp,a,a1
    def solve(z,rhs,nref=3):
        x=z.solve0(*rhs); nb=np.sqrt(sum((v**2).sum() for v in rhs)); tol=1e-11*max(1,nb)
        def res(x): g=z.At(z.nr(z.A(*x))); return [r-h for r,h in zip(rhs,g)]
        e=res(x); ne=np.sqrt(sum((v**2).sum() for v in e))
        for _ in range(nref):
            if ne<tol: break
            d=z.solve0(*e); y=[a+b for a,b in zip(x,d)]; e2=res(y); n2=np.sqrt(sum((v**2).sum() for v in e2))
            if n2>=.7*ne:
                if n2<ne: x,e,ne=y,e2,n2
                break
            x,e,ne=y,e2,n2
        z.lsres=ne/max(1e-300,nb); return x
    def iter(z,step=.98,reg=2e-14):
        mu=z.dot(z.S,z.Z)/z.nu; t0=time.time(); z.scale(); z.t('scale',t0); z.factor(reg); t0=time.time()
        rp=[a-s for a,s in zip(z.A(z.p,z.q,z.ex,True),z.S)]; R=[np.zeros_like(s) for s in z.S]; nrp=z.nr(rp)
        for j in range(2):
            g=z.At([r-h for r,h in zip(R,nrp)]); dx=z.solve([g[0]-z.cp,g[1],g[2]-z.cex]); ds=[a+b for a,b in zip(z.A(*dx),rp)]; h=z.nr(ds); dz=[r-zz-hh for r,zz,hh in zip(R,z.Z,h)]
            ap,ad=z.alpha(ds,True),z.alpha(dz,False)
            if j==0:
                ap1,ad1=min(ap,1/step),min(ad,1/step); mu2=z.dot([s+ap1*d for s,d in zip(z.S,ds)],[s+ad1*d for s,d in zip(z.Z,dz)])/z.nu; sig=min(.9,max(.001,(mu2/mu)**3)); R=z.correct(sig*mu,ds,dz)
        ap,ad=min(1,step*ap),min(1,step*ad)
        z.S=[s+ap*d for s,d in zip(z.S,ds)]; z.Z=[s+ad*d for s,d in zip(z.Z,dz)]; z.p=z.p+ap*dx[0]; z.q=z.q+ap*dx[1]; z.ex=z.ex+ap*dx[2]; z.t('step',t0); return ap,ad,sig
    def cost(z):
        pp=z.f0+(z.cp*z.p).sum()+(z.cex*z.ex).sum(); dd=z.f0-z.dualb(); g=z.At(z.Z); r2=np.sqrt(((g[0]-z.cp)**2).sum()+(g[1]**2).sum()+((g[2]-z.cex)**2).sum()); r1=np.sqrt(sum(((a-s)**2).sum() for a,s in zip(z.A(z.p,z.q,z.ex,True),z.S)))
        return pp,dd,z.dot(z.S,z.Z)/z.nu,r1,r2
    def dualb(z):
        if not hasattr(z,'b0'): z.b0=z.A(np.zeros_like(z.p),np.zeros_like(z.q),np.zeros_like(z.ex),True)
        return z.dot(z.b0,z.Z)
    def run(z,iters=60,rel=.004,absg=1e-6,name=None,every=4):
        t0=time.time(); best=-1e30
        for i in range(iters):
            if name and Path(name+'.stop').exists(): break
            try: a=z.iter()
            except (ValueError,np.linalg.LinAlgError) as e: print('stop',e); break
            pp,dd,gap,r1,r2=z.cost()
            if z.verbose and (i%every==every-1 or i>30): print('%d %.0fs pp %.6f dd %.6f gap %.1e r %.1e %.1e step %.2f %.2f ls %.0e'%(i+1,time.time()-t0,pp-E0,dd-E0,gap,r1,r2,a[0],a[1],z.lsres),flush=True)
            if r2<1e-4 and dd>best: best=dd; z.best=(dd,[x.copy() for x in z.Z])
            if r2<1e-6 and r1<1e-5 and (pp-dd<absg or (pp-E0<-.0003 and pp-dd<rel*abs(pp-E0))): break
        z.bound=best-E0; return z.bound
    # ---- pseudo-moments
    def pairstat(z): m1=z.mid+z.rad*z.p[:,0]; return m1,z.rad*np.sqrt(np.maximum((1+z.p[:,1])/2-z.p[:,0]**2,0))
    def fullroot(z):
        """full moment matrices of all rooted blocks: dict (r,k)-> matrix over features ([g],(j,a))"""
        u=z.F0+np.einsum('tfc,tc->tf',z.Fp,z.p[PID].reshape(NT_,-1),optimize=True)+np.einsum('tfl,tl->tf',z.Fq,z.q,optimize=True); out={}
        for r in range(n):
            for k in range(z.nk):
                nn=nk_(z.D,k); s0=1 if k==0 else 0; M=np.zeros((n*nn+s0,n*nn+s0))
                for q in range(3):
                    ts=z.tix[r][q]; oth=[TRI[ts,a] for a in range(3) if a!=q]; o=z.fo[q*z.nkk+k]; B=u[ts,o:o+nn*nn].reshape(-1,nn,nn)
                    for x,j,l in zip(B,*oth): M[s0+j*nn:s0+(j+1)*nn,s0+l*nn:s0+(l+1)*nn]=x; M[s0+l*nn:s0+(l+1)*nn,s0+j*nn:s0+(j+1)*nn]=x.T
                for j in range(n):
                    if j==r: continue
                    e=SLOT[r,j]; M[s0+j*nn:s0+(j+1)*nn,s0+j*nn:s0+(j+1)*nn]=z.Pjj[e][k][:,:,0]+z.Pjj[e][k][:,:,1:]@z.p[e]
                    if k==0: M[0,s0+j*nn:s0+(j+1)*nn]=M[s0+j*nn:s0+(j+1)*nn,0]=z.p[e,:nn]
                if k==0: M[0,0]=1
                out[r,k]=M
        return out
PID32=PID.astype(np.int32).copy()
def rootdual(z,Zs=None):
    """full dual matrices of the rooted blocks over the features ([g],(j,a)) in the raw basis"""
    y=(z.Z if Zs is None else Zs)[2]; out={}
    for r in range(n):
        for k in range(z.nk):
            nn=nk_(z.D,k); s0=1 if k==0 else 0; N=n*nn+s0; A=np.zeros((N,N)); rk=z.rk[r,k]
            def col(F):
                B=np.zeros((N,F.V[r][k].shape[2])); B[s0:]=F.V[r][k].reshape(n*nn,-1)
                if k==0: B[0]=F.Vg[r]
                return B
            if rk: B=col(z.F); A+=B@z.mat(y,z.ro[r,k],rk)@B.T
            for ti,tl in enumerate(z.F.tails):
                kk=z.nk+1+ti*z.nk+k
                if z.rows[r,kk]: B=col(tl); A+=y[z.ro[r,kk]]*B@B.T
            out[r,k]=A
    return out
