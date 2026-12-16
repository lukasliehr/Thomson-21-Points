"""One marked vertex, grouped 3-point SDP pilot. Computations are floating-point only."""
import os
for s in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','RAYON_NUM_THREADS'): os.environ[s]='1'
import numpy as np
import time, sys
from itertools import product
from math import comb
cheb=np.polynomial.chebyshev.chebvander
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'threepoint'))
import dense

def update(m,p,a,w,x,i,ng=20):
    k=[62,94,83,115][p]
    side=np.linspace(0,1,ng)
    f=np.array(np.meshgrid(side,side,side)).reshape(3,-1).T
    f=np.concatenate([f,m.initial(p,1100)])
    active=w>5e-5; active[:170]=True; active[np.argsort(w)[-[150,240,220,350][p]:]]=True
    support=a[active]
    if len(support):
        rng=np.random.default_rng(i+111*p)
        offsets=rng.normal(size=(5,len(support),3))*max(.001,.08*.73**i)
        inp=np.clip(support[None]+offsets,0,1).reshape(-1,3)
        f=np.concatenate([f,inp])
    u,v,t=m.coordinates(p,f)
    mask=t<=m.b+1e-10
    if p==3: mask&=(u<=v+1e-10)&(v<=t+1e-10)
    if p<3 and p!=1: mask&=u<=v+1e-10
    f=f[mask]
    def val(f):
        A,b=m.data(p,f)
        return b-A@x
    y=val(f)
    idx=y.argsort()
    # Diverse violations. Reduce grid resolution for selection only.
    pick=[]
    for j in idx[:1500]:
        if y[j]>-3e-10 or len(pick)>=k: break
        if not pick or np.min(np.sum((f[pick]-f[j])**2,axis=1))>max(.00002,.005*.80**i):
            pick.append(j)
    # improve these samples in parallel
    h=f[pick]; yi=y[pick]
    if len(h):
        d=np.vstack([np.eye(3),-np.eye(3)])
        for eps in [.032,.016,.008,.004,.002,.001,.0005]:
            trial=np.clip(h[:,None]+eps*d[None,:,:],0,1).reshape(-1,3)
            vals=val(trial)
            vals[m.coordinates(p,trial)[2]>m.b+1e-10]=1000.
            vals=vals.reshape(len(h),6)
            best=vals.argmin(axis=1)
            upd=vals[np.arange(len(h)),best]<yi
            yi[upd]=vals[np.arange(len(h)),best][upd]
            h[upd]=trial.reshape(len(h),6,3)[np.arange(len(h)),best][upd]
    yy=min(y.min(),np.min(yi,initial=0))
    return np.vstack([support,h]),yy

class Strong:
    def block(self,u):
        self.n+=u
        return slice(self.n-u,self.n)

    def coordinates(self,P,arr):
        i,j=self.pair[P]
        a,b=self.int[i]; u=a+(b-a)*arr[:,0]
        a,b=self.int[j]; v=a+(b-a)*arr[:,1]
        rad=np.sqrt(np.maximum(0,(1-u*u)*(1-v*v)))
        t=u*v-rad+arr[:,2]*np.maximum(0,np.minimum(2*rad,self.b-u*v+rad))
        return u,v,t
    def initial(self,p,n):
        rng=np.random.default_rng(1081+p)
        a=rng.uniform(size=(n,3))
        edge=np.where(rng.uniform(size=(n,3))<.32)
        a[edge]=rng.integers(2,size=len(edge[0]))
        a=np.vstack([np.array(list(product([0.,.5,1.],repeat=3))),a])
        u,v,t=self.coordinates(p,a)
        return a[t<=self.b+1e-10]
    def __init__(self,N,d,theta,b,D,G,F,H,Z,eq,extra=0,extraP=0):
        self.N=N; self.kl=[d,N-1-d]; self.b=b
        self.int=[(theta if eq or d>4 or d in (1,2) else -1,b),(-1,theta if eq or d==3 else b),(-1,b)]
        self.D,self.G,self.F,self.H,self.Z=D,G,F,H,Z
        self.pair=[(0,0),(0,1),(1,1),(2,2)]
        self.w=np.array([comb(d,2),d*(N-1-d),comb(N-1-d,2),comb(N-1,3)])
        self.n=4; self.lin={}; self.nk=[]; self.extra=[extraP,extra]
        for name,c in [('a',H),('b',H),('h',H),('r',F),('s',F),('w',F),('o',F)]:
            self.lin[name]=self.block(c)
        self.L=self.n
        self.psd=[]
        for i,de in enumerate([D,G]):
            bank=[]
            for j in range(de+1):
                u=de+1-j
                u+=min(u,self.extra[i],max(0,self.extra[i]+3-j))
                q,p=np.tril_indices(u)
                m=np.where(p==q,1,np.sqrt(2.))
                bank.append((self.block(len(q)),u,p,q,m))
                self.nk.append(u)
            self.psd.append(bank)
        self.typed=min(12,Z)
        self.lin['z']=self.block(self.typed*6)
        self.nk.extend([3]*self.typed)
        self.lin['zt']=self.block(Z-self.typed)
        self.coeffs=np.zeros(self.n)
        self.coeffs[:4]=self.w
        self.diag=np.zeros(self.n)
        for bank in self.psd:
            for loc,u,p,q,m in bank:
                self.diag[loc]=(p==q)
        self.diag[self.lin['z']]=np.tile(np.array([1.,0.,1.,0.,0.,1.]),self.typed)
    def data(self,P,arr):
        i,j=self.pair[P]; N=self.N
        u,v,t=self.coordinates(P,arr)
        z=[u,v,t]
        deg=max(self.D,self.G,self.H,self.F)
        T=[cheb((2*x+1-self.b)/(1+self.b),deg) for x in z]
        f=[(2-2*x)**(-.5) for x in z]
        A=np.zeros((len(arr),self.n))
        A[:,P]=1.
        if P==3:
            B=[np.ones(len(arr))/(N-3) for h in range(3)]
            for h in range(3): A[:,self.lin['h']]+=T[h][:,1:self.H+1]/(N-3)
            roots=[(0,0,1,2),(0,0,2,1),(0,1,2,0)]
        else:
            B=[np.ones(len(arr))/(N-2),np.ones(len(arr))/(N-2),np.zeros(len(arr))]
            for h,(s,l) in enumerate([(i,j),(j,i)]):
                a,b=self.int[s]
                A[:,self.lin['ab'[s]]]+=cheb((2*z[h]-a-b)/(b-a),self.H)[:,1:]*((self.kl[1]-(s==1)) if l==0 else -(self.kl[0]-(s==0)))/(N-2)
            A[:,self.lin['h']]-=T[2][:,1:self.H+1]
            roots=[(1,0,1,2),(0,0,2,1),(0,1,2,0)]
        R=sum(b*x for b,x in zip(B,f))
        # Nonpole common baseline z_BB plus class-specific excess placed on the pole triple.
        if self.Z:
            L=[np.polynomial.legendre.legvander(x,self.Z)[:,1:] for x in z]; da=self.typed
            Z=A[:,self.lin['z']].reshape(len(arr),da,6)
            rr=1/(N-1); w=np.sqrt(.5)
            if P==3:
                for h in range(3): Z[:,:,2]+=B[h][:,None]*(L[h][:,:da]+rr)
            else:
                for h,s in enumerate([i,j]):
                    Z[:,:,3+s]+=w*B[h][:,None]*L[h][:,:da]
                    Z[:,:,5]+=B[h][:,None]*rr*.5
                    Z[:,:,2*s]+=B[h][:,None]*rr*.5
                Z[:,:,i+j]+=(1 if i==j else w)*L[2][:,:da]
                Z[:,:,2]-=L[2][:,:da]+rr
                Z[:,:,2*i]+=rr*.5
                Z[:,:,2*j]+=rr*.5
            for h in range(3):
                A[:,self.lin['zt']]+=B[h][:,None]*(L[h][:,da:]+1/(N-1))
        for pole,a,b,c in roots:
            x,y,z0=z[a],z[b],z[c]
            g=z0-x*y
            r=1-x*x; s=1-y*y
            if self.F>0:
                for h,l,r0 in [(a,b,r),(b,a,s)]:
                    name=('r' if (i,j)[h]==0 else 'o') if pole else 's' if P==3 or h==2 else 'w'
                    A[:,self.lin[name]]+=(g*f[l]**3+B[h]*r0*f[h]**3)[:,None]*T[h][:,:self.F]
            curr=np.ones(len(arr)); prev=np.zeros(len(arr))
            for k,(loc,n,p,q,m) in enumerate(self.psd[1-pole]):
                base=(self.D if pole else self.G)+1-k
                def basis(h):
                    if n==base:return T[h]
                    ind=((i,j)[h]==0) if pole else (P!=3 and h!=2)
                    return np.column_stack([T[h][:,:base],T[h][:,:n-base]*ind])
                ta,tb=basis(a),basis(b)
                U=ta[:,p].T*(B[a]*r**k) + tb[:,p].T*(2*curr)
                V=tb[:,p].T*(B[b]*s**k)
                W=(U*ta[:,q].T+V*tb[:,q].T)
                if n>1:
                    W+=(tb[:,q]*ta[:,p]-tb[:,p]*ta[:,q]).T*curr
                A[:,loc]+=W.T*m
                prev,curr=curr,g if k==0 else 2*g*curr-r*s*prev
        return A,R
    def solve(self,sets,reg=1e-4,quiet=True):
        st=time.time()
        mats=[self.data(i,a) for i,a in enumerate(sets)]
        A=np.vstack([M[0] for M in mats]); b=np.hstack([M[1] for M in mats])
        f0=self.coeffs
        # Maximize a common lower bound offset x[0] with zero weighted sum among remaining class offsets.
        scale=sum(self.w)
        A[:,:3]-=A[:,3:4]*(self.w[:3]/self.w[3])
        A[:,1:4]=A[:,:3].copy(); A[:,0]=1.
        A+=reg/self.w.sum()*self.diag[None,:]
        aux=np.eye(self.n)[4:self.L,:]*.001
        A=np.vstack([A,aux,-aux])
        bb=np.r_[b,np.ones(2*len(aux))*.001]
        x,z,it,gap,err,bd=dense.solve(-A,bb,self.nk,self.Z-self.typed,tol=4e-10,verbose=not quiet)
        dual=np.split(scale*z[:len(b)],np.cumsum([len(z) for z in sets])[:-1])
        x[:4]=x[0]+np.r_[x[1:4],-x[1:4]@self.w[:3]/self.w[3]]+reg/scale*(self.diag@x)
        print('solve',it,'nvar',self.n,'ncon',len(b),round(time.time()-st,3),'value',round(f0@x,9),'trace',round(self.diag@x,5),'max',round(np.max(np.abs(x[4:])),5),'gap',f'{gap:.3g}','err',f'{err:.3g}',flush=True)
        return x,dual

if __name__=='__main__':
    args=[float(s) for s in sys.argv[1:]]
    N,d,t,b,D,G,F,H,Z,eq,ex,ep,n,niter=args[:14]
    M=Strong(int(N),int(d),t,b,*map(int,[D,G,F,H,Z,eq,ex,ep]))
    S=[M.initial(p,int(n)*(2 if p==3 else 1)) for p in range(4)]
    for i in range(int(niter)):
        x,dual=M.solve(S,reg=1e-4)
        st=time.time()
        ret=[update(M,p,a,w,x,i) for p,(a,w) in enumerate(zip(S,dual))]
        S=[a for a,y in ret]
        loss=[y for a,y in ret]
        print('it',i,'support',[len(a) for a in S], 'loss',np.round(np.array(loss)*M.w,6),'est',round(M.coeffs@x+np.array(loss)@M.w,8),'update',round(time.time()-st,3),flush=True)
        np.savez('search-'+'-'.join(sys.argv[1:13])+'.npz',x=x,args=np.array(args),**{'s%d'%p:a for p,a in enumerate(S)})
