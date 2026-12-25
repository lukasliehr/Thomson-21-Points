"""NT solver with native assembly/elimination, conjugate gradients on the normal equations and threaded block operations.
Drop-in replacement of core.NT for the symmetric models (Reduced plus quad.addquads); numerical proposals only."""
import os,ctypes as ct,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import core
from core import NT,bt,mat,svec
HERE=Path(__file__).resolve().parent; kl=ct.CDLL(str(HERE/'kern.so')); kl.k_new.restype=ct.c_void_p; cho=ct.CDLL(str(HERE/'chol.so')) if (HERE/'chol.so').exists() else ct.CDLL('./chol.so')
NTH=int(os.environ.get('NTHREAD','8')); POOL=ThreadPoolExecutor(NTH); P=lambda a:ct.c_void_p(a.ctypes.data)
I32=lambda a:np.ascontiguousarray(a,dtype=np.int32); I64=lambda a:np.ascontiguousarray(a,dtype=np.int64)
def view(M,a,b):
    """rows a..b of a csr matrix without copying the entries"""
    import scipy.sparse as sp
    p,q=M.indptr[a],M.indptr[b]; V=sp.csr_matrix((b-a,M.shape[1])); V.data,V.indices,V.indptr=M.data[p:q],M.indices[p:q],M.indptr[a:b+1]-p; return V
def small(k):
    """zeroed storage without huge pages: only one triangle of every matrix is touched"""
    a=np.zeros(k)
    try:
        lib=ct.CDLL(None,use_errno=True); p0=(a.ctypes.data+4095)//4096*4096; ln=(a.ctypes.data+a.nbytes-p0)//4096*4096
        if ln>0: lib.madvise(ct.c_void_p(p0),ct.c_size_t(ln),15)
    except Exception as e: print('madvise',e)
    return a
class FNT(NT):
    def __init__(z,f,init=.25,eps=2e-13):
        z.f=f; z.nu=f.nu; z.n=f.n; z.eps=eps; A=f.A; corei=f.coreid; ng=z.ng=len(f.core); sc=A.indices.copy(); dims=[];grp=[];first=[];w=[ng];off=[0];pp=[ng];ci=[I32(np.arange(ng))];pr=[np.zeros(0,int)]; live=ng*ng; where={}
        for kind,t,_ in f.local:
            bs=f.by[kind,t]; b=bs[0]['off']; end=bs[-1]['off']+bs[-1]['n']*(bs[-1]['n']+1)//2; a,e=A.indptr[b],A.indptr[end]; act=np.unique(sc[a:e]); k=corei[act]; y=act[k>=0]; v=act[k<0]; u=np.r_[y,v]; mp=np.empty(z.n,np.int32); mp[u]=np.arange(len(u)); sc[a:e]=mp[sc[a:e]]; g=len(w); w.append(len(u)); off.append(live); pp.append(len(y)); ci.append(I32(corei[y])); pr.append(v); live+=len(u)**2
            for bb in bs: where[bb['off']]=g
        doff=0; z.group=f.groups; ds=[]; z.dpos={}
        for n,ix in f.groups.items():
            z.dpos[n]=doff
            for j in ix[:,0]:
                j=int(j); g=where.get(j,0); dims.append(n); grp.append(g); first.append(j); ds.append(doff); doff+=n*n
                if g==0: x=slice(A.indptr[j],A.indptr[j+n*(n+1)//2]); sc[x]=corei[sc[x]]; assert (sc[x]>=0).all()
        z.tD=doff; z.aux=[I32(dims),I32(grp),I64(first),I64(ds),I32(A.indptr),I32(sc),np.ascontiguousarray(A.data,dtype=float),I32(w),I64(off),I32(pp)]; z.ci,z.pr=ci,pr; cp=(ct.c_void_p*len(ci))(*[a.ctypes.data for a in ci])
        z.h=kl.k_new(len(dims),*[P(a) for a in z.aux[:7]],len(w),P(z.aux[7]),P(z.aux[8]),P(z.aux[9]),cp,NTH); z.tot=live; z.big=small(live); nv=[len(v) for v in pr]; z.voff=I64(np.r_[0,np.cumsum(nv)][:-1]); z.scal=np.zeros(max(1,sum(nv))); z.prall=np.concatenate(pr).astype(int); assert np.array_equal(np.sort(np.r_[z.prall,f.core]),np.arange(z.n))
        z.s=np.zeros(len(f.b)); z.z=z.s.copy()
        for n,ix in z.group.items(): dg=np.arange(n); id_=ix[:,dg*(dg+3)//2]; z.s[id_]=1.; z.z[id_]=init
        z.x=np.zeros(z.n); z.tm=core.defaultdict(float); z.At=A.T.tocsr(); z.cg=0; z.lsr=0.
        # equality constraints of the clusters: f.eqs[key]=(R (m x k), variables, rho): R x[vars] + rho = 0
        eqs=getattr(f,'eqs',{}); z.me=np.zeros(len(w),np.int32); z.R=[np.zeros(1)]*len(w); z.eq=[]; key={(kind,t):g for g,(kind,t,_) in enumerate(f.local,1)}
        for k_,(Rm,vs,rho) in eqs.items():
            g=key[k_]; W=w[g]; pos={int(v):i for i,v in enumerate(np.r_[z.f.core[ci[g]],pr[g]])}; M=np.zeros((Rm.shape[0],W)); ix=np.array([pos[int(v)] for v in vs]); np.add.at(M.T,ix,Rm.T); z.me[g]=Rm.shape[0]; z.R[g]=np.ascontiguousarray(M.T); p_=pp[g]; Rv=M[:,p_:]; z.eq.append((g,M,np.r_[z.f.core[ci[g]],pr[g]].astype(int),p_,np.linalg.inv(Rv@Rv.T),rho))
        z.Yq=[np.zeros((w[g]-pp[g],max(1,z.me[g]))) if z.me[g] else np.zeros(1) for g in range(len(w))]; z.Wq=[np.zeros((max(1,z.me[g]),pp[g])) if z.me[g] else np.zeros(1) for g in range(len(w))]; z.Lq=[np.zeros((max(1,z.me[g]),)*2) for g in range(len(w))]; z.moff=I64(np.r_[0,np.cumsum(z.me)][:-1]); z.gq=np.zeros(max(1,int(z.me.sum())))
        pt=lambda L:(ct.c_void_p*len(L))(*[a.ctypes.data for a in L]); z.pR,z.pYq,z.pWq,z.pLq=pt(z.R),pt(z.Yq),pt(z.Wq),pt(z.Lq); z.fixeq()
        # rows of A split for threaded products
        z.cutA=np.linspace(0,A.shape[0],NTH+1).astype(int); z.pA=[view(A,a,b) for a,b in zip(z.cutA[:-1],z.cutA[1:])]; z.cutT=np.linspace(0,z.n,NTH+1).astype(int); z.pT=[view(z.At,a,b) for a,b in zip(z.cutT[:-1],z.cutT[1:])]; z.aux[4:7]=[None]*3
    def fixeq(z):
        for g,M,vs,p_,Ki,rho in z.eq: e=M@z.x[vs]+rho; z.x[vs[p_:]]-=M[:,p_:].T@(Ki@e)
    def canon(z,r):
        """remove the best multiple of the equality constraints from a functional; returns the reduced functional and the multipliers"""
        if not z.eq: return r,[]
        r=r.copy(); q=[]
        for g,M,vs,p_,Ki,rho in z.eq: l=Ki@(M[:,p_:]@r[vs[p_:]]); np.add.at(r,vs,-(M.T@l)); q.append(l)
        return r,q
    def Ax(z,x): return np.concatenate(list(POOL.map(lambda M:M@x,z.pA)))
    def Aty(z,y): return np.concatenate(list(POOL.map(lambda M:M@y,z.pT)))
    def chunks(z):
        if not hasattr(z,'_ch'):
            z._ch=[]
            for n,ix in z.group.items():
                k=max(1,min(len(ix),int(np.ceil(len(ix)*n**3/6e6)))); z._ch+=[(n,c) for c in np.array_split(np.arange(len(ix)),k)]
            z._ch.sort(key=lambda a:-len(a[1])*a[0]**3)
        return z._ch
    def pmap(z,fn): return list(POOL.map(fn,z.chunks()))
    def scale(z):
        z.D=np.empty(z.tD); z.inf={}
        def one(a):
            n,c=a; ix=z.group[n][c]; s=mat(z.s[ix],n); q=mat(z.z[ix],n); L=np.linalg.cholesky(s); vals,U=np.linalg.eigh(bt(L)@q@L)
            if vals.min()<=0: raise ValueError(('negval',vals.min()))
            v=np.sqrt(vals); C=L@U; Y=bt(np.linalg.inv(C)); Zm=Y*v[:,None,:]; D=Zm@bt(Y); z.inf[n,int(c[0])]=(C,Y,Zm,v,D); z.D[z.dpos[n]+int(c[0])*n*n:z.dpos[n]+(int(c[-1])+1)*n*n]=D.ravel()
        z.pmap(one)
    def nr(z,v):
        r=np.empty_like(v)
        def one(a): n,c=a; ix=z.group[n][c]; D=z.inf[n,int(c[0])][4]; r[ix]=svec(D@mat(v[ix],n)@D)
        z.pmap(one); return r
    def alpha(z,d,prim):
        def one(a):
            n,c=a; ix=z.group[n][c]; C,Y,_,v,_=z.inf[n,int(c[0])]; Q=bt(Y) if prim else bt(C)/v[:,:,None]; return np.linalg.eigvalsh(Q@mat(d[ix],n)@bt(Q)).min()
        return -1/min(-1e-12,min(z.pmap(one)))
    def correct(z,mu,ds,dz):
        r=np.empty_like(z.s)
        def one(a):
            n,c=a; ix=z.group[n][c]; C,Y,Zm,v,_=z.inf[n,int(c[0])]; K=bt(Y)@mat(ds[ix],n)@Y; J=bt(C)@mat(dz[ix],n)@C; T=K@(J/v[:,None,:]); R=-(T+bt(T))/(v[:,:,None]+v[:,None,:]); r[ix]=svec(Zm@R@bt(Zm)+mu*(Y@bt(Y)))
        z.pmap(one); return r
    def spread(z,mu,ds,dz,ap,ad,lo=.1,hi=10.,cap=None):
        """right-hand side of a further corrector: moves the outlying complementarity products of the trial point (steps ap, ad) back into [lo mu, hi mu]"""
        r=np.empty_like(z.s)
        def one(a):
            n,c=a; ix=z.group[n][c]; C,Y,Zm,v,_=z.inf[n,int(c[0])]; q=np.sqrt(v); K=bt(Y)@mat(ds[ix],n)@Y*q[:,:,None]*q[:,None,:]; J=bt(C)@mat(dz[ix],n)@C/q[:,:,None]/q[:,None,:]; e=np.arange(n)
            S_=ap*K; S_[:,e,e]+=v; Z_=ad*J; Z_[:,e,e]+=v; T=S_@Z_; w,Q=np.linalg.eigh((T+bt(T))/2); t=np.clip(w,lo*mu,hi*mu)-w; t=np.maximum(t,-(hi if cap is None else cap)*mu); M=(Q*t[:,None,:])@bt(Q); X=2*M/(v[:,:,None]+v[:,None,:])/q[:,:,None]/q[:,None,:]; r[ix]=svec(Zm@X@bt(Zm))
        z.pmap(one); return r
    def build(z):
        t=time.time(); kl.k_asm(ct.c_void_p(z.h),P(z.D),P(z.big)); z.tm['asm']+=time.time()-t; t=time.time(); bad=kl.k_elim(ct.c_void_p(z.h),P(z.big),ct.c_double(z.eps),P(z.voff),P(z.scal),P(z.me),z.pR,z.pYq,z.pWq,z.pLq)
        if bad: raise ValueError(('local',bad))
        z.tm['elim']+=time.time()-t; t=time.time(); g=z.ng; G=z.big[:g*g].reshape(g,g); z.gre=1/np.sqrt(np.maximum(np.diag(G),1e-20)); c=np.linspace(0,g,4*NTH+1).astype(int)
        def sc(k): a,b=c[k],c[k+1]; G[a:b,:b]*=z.gre[a:b,None]*z.gre[None,:b]
        list(POOL.map(sc,range(4*NTH))); err=cho.chol(g,int(os.environ.get('BLOCK','512')),NTH,P(z.big)); z.tm['factor']+=time.time()-t
        if err: raise ValueError(('core',err,g))
    def kkt0(z,r):
        from scipy.linalg.blas import dtrsv
        rl=r[z.prall].copy() if len(z.prall) else np.zeros(1); yc=r[z.f.core].copy(); kl.k_fwd(ct.c_void_p(z.h),P(z.big),P(z.voff),P(z.scal),P(rl),P(yc),P(z.me),z.pYq,z.pWq,z.pLq,P(z.moff),P(z.gq)); g=z.ng; F=z.big[:g*g].reshape(g,g).T   # column-major upper factor
        t=z.gre*yc; t=z.tri(F,t,True); t=z.tri(F,t,False); xc=z.gre*t; kl.k_back(ct.c_void_p(z.h),P(z.big),P(z.voff),P(z.scal),P(rl),P(xc),P(z.me),z.pYq,z.pWq,z.pLq,P(z.moff),P(z.gq)); out=np.empty_like(r); out[z.f.core]=xc
        if len(z.prall): out[z.prall]=rl
        return out
    def tri(z,F,t,trans,nb=1024):
        """blocked triangular solve with the upper factor F (Fortran order), U' t = b or U t = b"""
        from scipy.linalg.blas import dtrsv
        g=len(t); t=t.copy(); cut=list(range(0,g,nb))+[g]; bl=list(zip(cut[:-1],cut[1:]))
        if trans:
            for a,b in bl:
                if a: t[a:b]-=np.sum(list(POOL.map(lambda s:F[s[0]:s[1],a:b].T@t[s[0]:s[1]],[(c,min(c+4096,a)) for c in range(0,a,4096)])),0)
                t[a:b]=dtrsv(F[a:b,a:b],t[a:b],lower=0,trans=1)
        else:
            for a,b in bl[::-1]:
                if b<g: t[a:b]-=np.sum(list(POOL.map(lambda s:F[a:b,s[0]:s[1]]@t[s[0]:s[1]],[(c,min(c+4096,g)) for c in range(b,g,4096)])),0)
                t[a:b]=dtrsv(F[a:b,a:b],t[a:b],lower=0,trans=0)
        return t
    def solve(z,rhs,itmax=8,tol=1e-11):
        H=lambda u:z.canon(z.Aty(z.nr(z.Ax(u))))[0]; rhs=z.canon(rhs)[0]; n0=max(1.,np.linalg.norm(rhs)); u=np.zeros_like(rhs); r=rhs.copy(); d=z.kkt0(r); rz=r@d; p=d; best=(np.linalg.norm(rhs),u); slow=0
        for k in range(itmax):
            Hp=H(p); pp=p@Hp
            if not pp>0 or not rz>0: break
            t=rz/pp; u=u+t*p; r=r-t*Hp; z.cg+=1; nr=np.linalg.norm(r); slow=slow+1 if nr>.4*best[0] else 0
            if nr<best[0]: best=(nr,u)
            if nr<=tol*n0 or slow>=2: break
            d=z.kkt0(r); rn=r@d; p=d+rn/rz*p; rz=rn
        z.lsr=best[0]/n0; return best[1]
    def iter(z,step=.98):
        f=z.f; mu=z.s@z.z/z.nu; t=time.time(); z.scale(); z.tm['scale']+=time.time()-t; z.build(); t=time.time(); z.cg=0; rp=z.Ax(z.x)+f.b-z.s; R=np.zeros_like(z.z); n0=z.nr(rp)
        for j in range(2):
            dx=z.solve(z.Aty(R-n0)-f.c); ds=z.Ax(dx)+rp; dz=R-z.z-z.nr(ds); ap,ad=z.alpha(ds,True),z.alpha(dz,False)
            if j==0: z.ds0,z.dz0=ds,dz; a1,a2=min(ap,1/step),min(ad,1/step); mu2=(z.s+a1*ds)@(z.z+a2*dz)/z.nu; sig=min(.9,max(.001,(mu2/mu)**3)); sig=max(sig,.3) if min(getattr(z,'last',(1,1)))<.2 else sig; R=z.correct(sig*mu,ds,dz)
        # candidates with the same factorisation: damped second-order term, limited further correctors, a smaller target.  Merit: predicted gap and infeasibility after the step
        z.extra=0; nc=int(os.environ.get('CORR','3')); ip,id_=np.linalg.norm(rp)>1e-7,getattr(z,'dres',1.)>1e-7
        def direction(R): dx=z.solve(z.Aty(R-n0)-f.c); ds=z.Ax(dx)+rp; dz=R-z.z-z.nr(ds); return R,dx,ds,dz,z.alpha(ds,True),z.alpha(dz,False)
        def merit(c):
            p,q=min(1.,step*c[4]),min(1.,step*c[5]); m=(z.s+p*c[2])@(z.z+q*c[3])/z.nu/mu; return np.log(max(m,1e-9))+(.5*np.log(1.02-p) if ip else 0.)+(.5*np.log(1.02-q) if id_ else 0.)
        def correctors(c,sg,k):
            v=merit(c)
            for _ in range(k):
                if min(c[4],c[5])>=.95: break
                e=direction(c[0]+z.spread(sg*mu,c[2],c[3],min(1.,c[4]+.1),min(1.,c[5]+.1),.1,3.,.5)); w=merit(e)
                if w>v-.03: break
                c,v=e,w; z.extra+=1
            return c,v
        if nc:
            c=(R,dx,ds,dz,ap,ad); th=1.
            if min(ap,ad)<.7:
                e=direction(z.correct(sig*mu,.3*z.ds0,z.dz0))
                if merit(e)<merit(c): c=e; th=.3; z.extra+=10
            c,v=correctors(c,sig,nc)
            if min(c[4],c[5])>.5 and sig>.02 and z.cg<30:
                sg=max(.01,sig/4); e,w=correctors(direction(z.correct(sg*mu,th*z.ds0,z.dz0)),sg,nc)
                if w<v: c=e; sig=sg; z.extra+=100
            R,dx,ds,dz,ap,ad=c
        ap,ad=min(1.,step*ap),min(1.,step*ad); z.s=z.s+ap*ds; z.x=z.x+ap*dx; z.fixeq(); z.z=z.z+ad*dz; z.last=(ap,ad); z.tm['step']+=time.time()-t; return ap,ad,sig
    def cost(z):
        f=z.f; r,q=z.canon(f.c-z.Aty(z.z)); return f.f0+z.x@f.c,f.f0-z.z@f.b-sum(l@e[5] for l,e in zip(q,z.eq)),z.s@z.z/z.nu,np.linalg.norm(z.Ax(z.x)+f.b-z.s),np.linalg.norm(r)
