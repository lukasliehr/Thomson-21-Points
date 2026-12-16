"""Dense NT conic solver for small sampled three-point calculations.
Maximize x[0] subject to b+A x >=0. x contains free variables, svec PSD
blocks (upper triangle in column order) and nonnegative variables, in order.
Numerical exploration only. Require OPENBLAS_NUM_THREADS=1 for parallel runs.
"""
import numpy as np
from scipy.linalg import cho_factor, cho_solve, blas
from time import perf_counter as clock
def step(a,d):
    return 1/max(1.,np.max(-d/a,initial=0))
class Semidefinite:
    def __init__(self,n,offset):
        i,j=np.tril_indices(n)
        self.i,self.j,self.v,self.n,self.sl=i,j,np.where(i==j,1,np.sqrt(2)),n,slice(offset,offset+len(i))
        self.eye=np.eye(n)
        self.bi,self.bj=i[:,None],j[:,None]
        self.h=.5*np.outer(self.v,self.v)
    def vec(self,F):
        return F[self.i,self.j]*self.v
    def mat(self,v):
        M=np.empty_like(self.eye)
        M[self.i,self.j]=M[self.j,self.i]=v/self.v
        return M
    def nt(self,x,z,M):
        X=self.mat(x[self.sl]); Z=self.mat(z[self.sl])
        L=np.linalg.cholesky(X)
        R=np.linalg.cholesky(Z)
        U,d,V=np.linalg.svd(L.T@R)
        rinv=(L@U)/np.sqrt(d)
        r=(V@R.T)/np.sqrt(d[:,None])
        W=r.T@r
        i,j,k,l=self.bi,self.bj,self.i,self.j
        vecW=(W[i,k]*W[j,l]+W[i,l]*W[j,k])*self.h
        M[self.sl,self.sl]+=vecW
        self.r,self.ri,self.d,self.vecW=r,rinv,d,vecW
        self.xx=self.vec(r.T@(r/d[:,None]))
    def predictor(self,dx,dz):
        r,ri,d=self.r,self.ri,self.d
        sx=r@self.mat(dx[self.sl])@r.T
        sz=ri.T@self.mat(dz[self.sl])@ri
        product=sx@sz
        self.cr=self.vec(r.T@((product+product.T)/(d[None,:]+d[:,None]))@r)
        rt=np.sqrt(d[:,None]*d[None,:])
        return 1/max(1,-np.linalg.eigvalsh(sx/rt)[0]),1/max(1,-np.linalg.eigvalsh(sz/rt)[0])
def solve(A,b,nk,lp,verbose=False,tol=2e-10,maxiter=85,reg=1e-8):
    t0=clock()
    m,n=A.shape
    off=n-lp-sum(i*(i+1)//2 for i in nk)
    free=off
    blocks=[]
    for j in nk:
        blocks.append(Semidefinite(j,off));off+=j*(j+1)//2
    tail=slice(off,None)
    assert off+lp==n
    x=np.zeros(n); y=np.zeros(n)
    x[0]=b.min()-.05
    x[tail]=.002
    y[tail]=.1
    for p in blocks:
        x[p.sl]=p.vec(.003*p.eye)
        y[p.sl]=p.vec(1.*p.eye)
    s=np.full(m,.002)
    z=np.full(m,1./m)
    c=np.zeros(n);c[0]=1
    nu=m+lp+sum(nk)
    best=np.inf
    for it in range(maxiter):
        rp=A@x+b-s
        rd=c+A.T@z+y
        gap=x@y+s@z
        mu=gap/nu
        err=max(gap, np.linalg.norm(rp,np.inf), np.linalg.norm(rd,np.inf))
        bound=b@z
        if verbose:
            print(f"{it:2d} {x[0]:.10g} {bound:.10g} gap {gap:.1e} rp {np.linalg.norm(rp,np.inf):.1e} rd {np.linalg.norm(rd,np.inf):.1e} t {clock()-t0:.3f}",flush=True)
        if gap<best and np.linalg.norm(rp,np.inf)<1e-8 or err<best:
            best=gap if np.linalg.norm(rp,np.inf)<1e-8 else err;out=(x.copy(),z.copy(),it,gap,err,bound)
        if (gap<tol and err<1e-5) or (it>20 and err>best*1e4): break
        D=z/s
        Dp=y[tail]/x[tail]
        F=A*np.sqrt(D[:,None])
        M=blas.dsyrk(1.,F.T,lower=1)
        M.flat[off*(n+1)::n+1]+=Dp
        try:
            for p in blocks: p.nt(x,y,M)
        except np.linalg.LinAlgError: break
        for add in (reg,1e-6,1e-4,1e-2,1.):
            try:
                M.flat[::n+1]+=add
                L=cho_factor(M,lower=True,check_finite=False)
                break
            except np.linalg.LinAlgError: continue
        else: return out
        def direction(tau=0.,corrector=None):
            h=-D*rp
            h2=np.zeros(n)
            if corrector is not None:
                dxp,dyp,dsp,dzp=corrector
                h+=(tau-dsp*dzp)/s
                h2[tail]=(tau-dxp[tail]*dyp[tail])/x[tail]
                for p in blocks: h2[p.sl]=tau*p.xx-p.cr
            rhs=c+A.T@h+h2
            dx=cho_solve(L,rhs,check_finite=False)
            ds=A@dx+rp
            dz=h-z-D*(ds-rp)
            dy=h2-y
            dy[tail]-=Dp*dx[tail]
            for p in blocks: dy[p.sl]-=p.vecW@dx[p.sl]
            ap=min(step(s,ds),step(x[tail],dx[tail]))
            ad=min(step(z,dz),step(y[tail],dy[tail]))
            for p in blocks:
                ap2,ad2=p.predictor(dx,dy)
                ap=min(ap,ap2);ad=min(ad,ad2)
            return dx,dy,ds,dz,ap,ad
        dx,dy,ds,dz,ap,ad=direction()
        ratio=((x+ap*dx)@(y+ad*dy)+(s+ap*ds)@(z+ad*dz))/gap
        sigma=np.clip(ratio,0.,1.)**3
        dx,dy,ds,dz,ap,ad=direction(sigma*mu,(dx,dy,ds,dz))
        ap*=.993;ad*=.993
        x+=ap*dx;s+=ap*ds;z+=ad*dz;y+=ad*dy
    return out
if __name__=="__main__":
    import tp,sys
    K=int(sys.argv[1])
    m=tp.TP(18,K,tmax=.8,lpdeg=30)
    S=m.grid(K+8,K+3)
    A,b=m.rows(*S.T)
    print("n",K,A.shape)
    x,z,it,gap,err,bd=solve(A,b,m.nk,30,verbose=True)
    print(K,x[0]*m.ntri,bd*m.ntri,it,gap,err)
