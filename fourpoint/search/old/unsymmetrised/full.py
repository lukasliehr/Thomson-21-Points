"""Python driver of the complete first-order solver (admm.cpp)."""
import ctypes as ct,pickle
from cellrun import *
al=ct.CDLL(str(HERE/'admm.so')); al.admm_new.restype=ct.c_void_p; al.admm_rtot.restype=ct.c_long
def i64(a): return np.ascontiguousarray(a,dtype=np.int64)
def i32(a): return np.ascontiguousarray(a,dtype=np.int32)
class Full:
    def __init__(z,lo,hi,D,lam,c,sol=None,w=None,lin=None,sig=None):
        """sol: saved primal-dual pair used for block weights and as a warm start"""
        e=[[np.zeros((n,nk_(D,k),0)) for k in range(D//2+1)] for _ in range(n)]
        z.s=s=Lean(lo,hi,D,Feat(D,lo,hi,e,[np.zeros(0)]*n),lam,c,w,lin,verbose=False); g=s.g; z.D=D; z.nk=nk=s.nk; z.lo,z.hi=lo,hi
        nns=[nk_(D,k) for k in range(nk)]; F1=sum(v*v for v in nns); keep=np.concatenate([np.arange(q*s.F1,q*s.F1+F1) for q in range(3)]); z.F=c64(np.concatenate((s.F0[:,:,None],s.Fp,s.Fq),2)[:,keep]); z.nf=3*F1
        z.fo=i32([q*F1+sum(v*v for v in nns[:k]) for q in range(3) for k in range(nk)]); z.nn=i32(nns)
        z.Pj=[];z.pjo=np.zeros((210,nk),np.int64);o=0
        for e_ in range(210):
            for k in range(nk): z.pjo[e_,k]=o; z.Pj.append(s.Pjj[e_][k].ravel()); o+=s.Pjj[e_][k].size
        z.Pj=c64(np.concatenate(z.Pj)); z.pjo=i64(z.pjo)
        z.fso=np.zeros((n,nk),np.int64); fs=[]; o=0; z.sz={}
        for r in range(n):
            for k in range(nk):
                z.fso[r,k]=o; v=[1.]*(k==0)
                for j in range(n):
                    if j!=r: v+=[1/np.sqrt(s.Pjj[SLOT[r,j]][k][a,a,0]) for a in range(nns[k])]
                fs.append(np.array(v)); o+=len(v); z.sz[r,k]=len(v)
        z.fsl=fs; z.fs=c64(np.concatenate(fs)); z.fso=i64(z.fso)
        z.sT=np.full((NT_,5),1e-4); z.sP=np.full((210,2),1e-3); z.sR=np.full((n,nk),.03)
        if sig is not None: z.sT,z.sP,z.sR=[c64(v) for v in sig]
        elif sol is not None: z.weights(sol)
        # sigma A'b of the local blocks
        ones=np.zeros((NT_,g.N)); ones[:]=g.W[:,0]; SB=np.empty((NT_,g.bs)); lib.loc_forward(NT_,g.N,5,P(g.nb),P(g.PhiF),P(s.wt),5*g.N,P(ones),P(SB)); z.bT=SB
        o1=c64(s.Wp[:,:,0]); SB1=np.empty((210,g.bs1)); lib.loc_forward(210,g.N1,2,P(g.nb1),P(g.PhiF1),P(s.wt1),0,P(o1),P(SB1)); z.b1=SB1
        z.setup(); z.rho=1.; z.zero()
    def split(z,A,nb):
        o=0; out=[]
        for v in nb: out.append(A[:,o:o+v*v]); o+=v*v
        return out
    def raw2(z,M,r,k):
        nn=int(z.nn[k]); s0=1 if k==0 else 0; ix=np.r_[np.arange(s0),np.concatenate([s0+j*nn+np.arange(nn) for j in range(n) if j!=r])]; return M[np.ix_(ix,ix)]
    def weights(z,sol):
        g=z.s.g; r=[np.linalg.norm(a,axis=1)/np.linalg.norm(b,axis=1) for a,b in zip(z.split(sol['ZT'],g.nb),z.split(sol['ST'],g.nb))]; z.sT=np.stack(r,1)
        z.sT=np.clip(z.sT,np.median(z.sT,0)*.1,None); r=[np.linalg.norm(a,axis=1)/np.linalg.norm(b,axis=1) for a,b in zip(z.split(sol['Z1'],g.nb1),z.split(sol['S1'],g.nb1))]; z.sP=np.stack(r,1); z.sP=np.clip(z.sP,np.median(z.sP,0)*.1,None)
        for q in range(n):
            for k in range(z.nk): fs=z.fsl[q*z.nk+k]; a=z.raw2(sol['ZR'][q,k],q,k)/fs[:,None]/fs; b=z.raw2(sol['SR'][q,k],q,k)*fs[:,None]*fs; z.sR[q,k]=np.linalg.norm(a)/np.linalg.norm(b)
    def setup(z):
        s,g=z.s,z.s.g; z.sT,z.sP,z.sR=c64(z.sT),c64(z.sP),c64(z.sR); D=z.D
        w=np.repeat(z.sT,np.array(g.nb)**2,axis=1); G=np.empty((NT_,g.N)); lib.loc_adjoint(NT_,g.N,5,P(g.nb),P(g.PhiF),P(s.wt),5*g.N,P(c64(z.bT*w)),P(G)); G=G@g.W; bp=np.zeros((210,D)); np.add.at(bp,PID.ravel(),G[:,1:1+3*D].reshape(-1,D)); bq=G[:,1+3*D:]
        w=np.repeat(z.sP,np.array(g.nb1)**2,axis=1); G1=np.empty((210,g.N1)); lib.loc_adjoint(210,g.N1,2,P(g.nb1),P(g.PhiF1),P(s.wt1),0,P(c64(z.b1*w)),P(G1)); G1=np.einsum('eij,ei->ej',s.Wp,G1); bp+=G1[:,1:1+D]; be=G1[:,1+D:]
        z.cvec=c64(np.concatenate([s.cp.ravel(),s.cex.ravel(),bp.ravel(),be.ravel(),bq.ravel()])); z.dims=i64([NT_,g.N,5,210,D,g.N1,z.nf,z.nk,g.nl,s.nl1,NTH])
        z.h=al.admm_new(P(z.dims),P(g.nb),P(g.PhiF),P(s.wt),P(g.W),P(z.F),P(z.TRI32),P(PID32),P(z.nn),P(z.fo),P(g.PhiF1),P(s.wt1),P(s.Wp),P(z.Pj),P(z.pjo),P(z.fs),P(z.fso),P(z.cvec),P(z.sT),P(z.sP),P(z.sR)); z.rt=al.admm_rtot(); t=time.time(); bad=al.admm_factor(ct.c_void_p(z.h)); z.tf=time.time()-t
        if bad: raise ValueError('factor %d'%bad)
    TRI32=i32(TRI)
    def zero(z):
        g=z.s.g; z.ST=np.zeros((NT_,g.bs)); z.VT=np.zeros_like(z.ST); z.S1=np.zeros((210,g.bs1)); z.V1=np.zeros_like(z.S1); z.SR=np.zeros(z.rt); z.VR=np.zeros(z.rt); z.xp=np.zeros((210,z.D)); z.xe=np.zeros((210,z.s.nl1)); z.xq=np.zeros((NT_,g.nl))
    def roff(z):
        o=0
        for r in range(n):
            for k in range(z.nk): yield r,k,o,z.sz[r,k]; o+=z.sz[r,k]**2
    def warm(z,sol):
        g=z.s.g; same=(np.abs(sol['lo']-z.lo)<1e-9)&(np.abs(sol['hi']-z.hi)<1e-9); ok=same[PID].all(1); wT=np.repeat(z.sT,np.array(g.nb)**2,axis=1); w1=np.repeat(z.sP,np.array(g.nb1)**2,axis=1)
        z.ST[ok]=sol['ST'][ok]; z.VT[ok]=(sol['ZT']/wT/z.rho)[ok]; z.S1[same]=sol['S1'][same]; z.V1[same]=(sol['Z1']/w1/z.rho)[same]
        o1=np.array([rebox(sol['lo'][e],sol['hi'][e],z.lo[e],z.hi[e],z.D) for e in range(210)])
        for r,k,o,sz in z.roff():
            fs=z.fsl[r*z.nk+k]; nn=int(z.nn[k]); s0=1 if k==0 else 0; Zf=sol['ZR'][r,k]; T=np.zeros((n*nn+s0,)*2)      # new coefficients = T' old
            if k==0: T[0,0]=1
            for j in range(n):
                if j==r: continue
                G=o1[SLOT[r,j]]
                if k==0: T[1+j*nn:1+(j+1)*nn,1+j*nn:1+(j+1)*nn]=G[1:nn+1,1:nn+1]; T[1+j*nn:1+(j+1)*nn,0]=G[1:nn+1,0]
                else: T[j*nn:(j+1)*nn,j*nn:(j+1)*nn]=G[:nn,:nn]
            Zn=T.T@Zf@T; a=z.raw2(Zn,r,k)/fs[:,None]/fs/z.sR[r,k]/z.rho; z.VR[o:o+sz*sz]=a.ravel()
            z.SR[o:o+sz*sz]=(z.raw2(sol['SR'][r,k],r,k)*fs[:,None]*fs).ravel() if same.all() else 0
    def run(z,iters,alpha=1.6,chunk=25,adapt=True,verbose=True,tmax=1e9):
        t0=time.time(); st=np.zeros(3); hist=[]
        for i in range(0,iters,chunk):
            al.admm_run(ct.c_void_p(z.h),chunk,ct.c_double(alpha),ct.c_double(z.rho),P(z.ST),P(z.VT),P(z.S1),P(z.V1),P(z.SR),P(z.VR),P(z.xp),P(z.xe),P(z.xq),P(st))
            nS=np.sqrt(z.wn(z.ST,z.S1,z.SR)); nV=np.sqrt(z.wn(z.VT,z.V1,z.VR)); pr,du=st[0]/nS,st[1]/max(nV,1e-300); d=z.dual(); hist.append((i+chunk,z.s.f0+st[2]-E0,d-E0))
            if verbose: print('%d %.0fs rho %.3g primal obj %.5f dual obj %.5f res %.1e %.1e'%(i+chunk,time.time()-t0,z.rho,z.s.f0+st[2]-E0,d-E0,pr,du),flush=True)
            if adapt and i+chunk<iters:
                q=np.sqrt(pr/du) if du>0 and pr>0 else 1.
                if q>1.5 or q<1/1.5: q=min(max(q,.2),5.); z.rho*=q; z.VT/=q; z.V1/=q; z.VR/=q
            if time.time()-t0>tmax: break
        z.hist=hist; return hist
    def wn(z,A,B,C):
        g=z.s.g; t=sum((np.sum(a*a,1)*z.sT[:,b]).sum() for b,a in enumerate(z.split(A,g.nb)))+sum((np.sum(a*a,1)*z.sP[:,b]).sum() for b,a in enumerate(z.split(B,g.nb1))); return t+sum(z.sR[r,k]*(C[o:o+sz*sz]**2).sum() for r,k,o,sz in z.roff())
    def dual(z):
        """dual objective (meaningful once the dual equations hold)"""
        g=z.s.g; w=np.repeat(z.sT,np.array(g.nb)**2,axis=1); d=(z.bT*z.VT*w).sum(); w=np.repeat(z.sP,np.array(g.nb1)**2,axis=1); d+=(z.b1*z.V1*w).sum(); u=z.F[:,:,0]
        for r,k,o,sz in z.roff():
            nn=int(z.nn[k]); s0=1 if k==0 else 0; V=z.VR[o:o+sz*sz].reshape(sz,sz); fs=z.fsl[r*z.nk+k]; B=z.rootconst(r,k); d+=z.sR[r,k]*(V*B).sum()
        return z.s.f0-z.rho*d
    def rootconst(z,r,k):
        if not hasattr(z,'rc'): z.rc={}
        if (r,k) not in z.rc:
            nn=int(z.nn[k]); s0=1 if k==0 else 0; sz=z.sz[r,k]; B=np.zeros((sz,sz)); pos=lambda j:s0+(j-(j>r))*nn
            for q in range(3):
                ts=z.s.tix[r][q]; oth=[TRI[ts,a] for a in range(3) if a!=q]; o=z.fo[q*z.nk+k]
                for t,j,l in zip(ts,*oth): X=z.F[t,o:o+nn*nn,0].reshape(nn,nn); B[pos(j):pos(j)+nn,pos(l):pos(l)+nn]=X; B[pos(l):pos(l)+nn,pos(j):pos(j)+nn]=X.T
            for j in range(n):
                if j!=r: B[pos(j):pos(j)+nn,pos(j):pos(j)+nn]=z.s.Pjj[SLOT[r,j]][k][:,:,0]
            if k==0: B[0,0]=1
            fs=z.fsl[r*z.nk+k]; z.rc[r,k]=B*fs[:,None]*fs
        return z.rc[r,k]
    def rootZ(z,r,k):
        o=[a for a in z.roff() if a[0]==r and a[1]==k][0][2]; sz=z.sz[r,k]; fs=z.fsl[r*z.nk+k]; return z.VR[o:o+sz*sz].reshape(sz,sz)*z.rho*z.sR[r,k]*fs[:,None]*fs
    def feat(z,ranks,tail=True):
        """leading eigenvectors of the rooted duals (relative to the primal scale) as free features, the rest as one tail"""
        d=z.nk-1; V=[[None]*z.nk for _ in range(n)]; Vg=[None]*n; W=[[None]*z.nk for _ in range(n)]; Wg=[None]*n; off={(r,k):(o,sz) for r,k,o,sz in z.roff()}
        for (r,k),(o,sz) in off.items():
            nn=int(z.nn[k]); s0=1 if k==0 else 0; fs=z.fsl[r*z.nk+k]; w,Q=np.linalg.eigh(z.VR[o:o+sz*sz].reshape(sz,sz)*z.rho*z.sR[r,k]); w,Q=np.maximum(w[::-1],0),Q[:,::-1]; q=min(ranks[k],sz); A=Q*np.sqrt(w)*fs[:,None]
            def fill(B):
                a=np.zeros((n,nn,B.shape[1])); 
                for j in range(n):
                    if j!=r: a[j]=B[s0+(j-(j>r))*nn:s0+(j-(j>r)+1)*nn]
                return a,(B[0].copy() if k==0 else None)
            m=int((w>1e-9*max(w[0],1e-30)).sum()); V[r][k],g1=fill((Q*fs[:,None])[:,:q]); W[r][k],g2=fill(A[:,q:max(m,q)])
            if k==0: Vg[r],Wg[r]=g1,g2
        return Feat(z.D,z.lo,z.hi,V,Vg,[Feat(z.D,z.lo,z.hi,W,Wg)] if tail else [])
if __name__=='__main__':
    name=sys.argv[1]; spec=json.loads(sys.argv[2]); D=8; lo,hi=box(spec); sol=pickle.load(open(spec.get('sol','K1.sol'),'rb')); lam=spec.get('lam',.0002)
    t0=time.time(); f=Full(lo,hi,D,lam,gZ,sol); print('setup %.1fs factor %.1fs'%(time.time()-t0,f.tf),'weights: triple medians',np.median(f.sT,0),'pair',np.median(f.sP,0),'root',np.median(f.sR,0),flush=True)
    if spec.get('typed'):   # one weight per block type instead of one per block
        f.sT[:]=np.exp(np.log(f.sT).mean(0)); f.sP[:]=np.exp(np.log(f.sP).mean(0)); f.sR[:]=np.exp(np.log(f.sR).mean(0)); f.setup()
    elif spec.get('soft'):  # geometric mean of the two choices
        f.sT[:]=np.sqrt(f.sT*np.exp(np.log(f.sT).mean(0))); f.sP[:]=np.sqrt(f.sP*np.exp(np.log(f.sP).mean(0))); f.setup()
    if spec.get('warm',1): f.warm(sol)
    f.rho=spec.get('rho',1.); f.run(spec.get('iters',300),tmax=spec.get('tmax',100))
    if spec.get('ranks'): pickle.dump(f.feat(spec['ranks']),open(name+'.feat','wb')); print('features saved')
