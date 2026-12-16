"""Numerical, sampled Cohn-Woo bound with an optional force-balance identity.
Usage: python sweep.py N K stationary t_max rounds [lo]
Candidate input cand_d3_s1_N{N}.npz must have Y (N x 3 points), E (energy).
"""
import numpy as np
import sys,time,tp,os,dense
from itertools import combinations
def cand(n):
    from pathlib import Path
    assert n==21
    return np.loadtxt(Path(__file__).resolve().parents[3]/"data"/"points.txt"),167.64162239927043
class Model(tp.TP):
    def __init__(self,N,K,tmax,stationary,lo=-1,lpdeg=40):
        super().__init__(N,K,tmax=tmax,lpdeg=lpdeg,lo=lo)
        # 0 = no force-balance, 1 = degree K-1, L>1 = degree L-1
        self.H=K if stationary==1 else stationary
        self.off=[x+self.H for x in self.off]
        self.offlp+=self.H
        self.nvar+=self.H
        self.mid=(self.lo+self.tmax)*.5
        self.scale=2/(self.tmax-self.lo)
    def radial(self,w):
        return tp.cheb((w-self.mid)*self.scale,max(self.K,self.H-1))
    def rows(self,u,v,t):
        N,K,H=self.N,self.K,self.H
        W=np.asarray([u,v,t]); B=[self.radial(w) for w in W]
        A=np.zeros((len(u),self.nvar)); A[:,0]=-1
        b=np.sum(tp.fpot(W,1.),axis=0)/(N-2)
        roots=((0,1,2),(1,2,0),(2,0,1))
        Q=[tp.Qk(W[i],W[j],W[l],K,3) for i,j,l in roots]
        for k in range(K+1):
            n=self.nk[k]; mat=np.zeros((len(u),n,n))
            for z,(i,j,l) in enumerate(roots):
                mat+=np.einsum("ip,jp,p->pij",B[i][:n],B[j][:n],Q[z][k])
                mat+=np.einsum("ip,jp,p->pij",B[i][:n],B[i][:n],(1-W[i]**2)**k/(N-2))
            A[:,self.off[k]:self.off[k+1]]=-self._svec(mat+np.transpose(mat,(0,2,1)),k)
        if H:
            # At root i, dot the tangent force sum f'(u)(y-u x)
            # with sum B_l(v)(z-v x). Large index roots include the diagonal.
            F=tp.fpot(W,3.)
            for z,(i,j,l) in enumerate(roots):
                A[:,1:1+H]-=((F[i]*B[j][:H]+F[j]*B[i][:H])*Q[z][1]).T
                A[:,1:1+H]-=(2*B[i][:H]*F[i]*(1-W[i]**2)/(N-2)).T
        if self.lpdeg:
            P=tp.gegen_norm(W,self.lpdeg,3)
            A[:,self.offlp:]=-(P[1:].sum(axis=1).T*2/(N-2)+N/self.ntri)
        return A,b
def run(N,K,st,top,rounds,lo=-1,fast=False):
    m=Model(N,K,top,st,lo)
    Y,E=cand(N)
    p=np.unique(np.round(np.sort(tp.triples_of(Y),axis=1),8),axis=0)
    p=p[m.in_domain(p) | (np.max(p,axis=1)<=top+1e-10)&(np.min(p,axis=1)>=lo-1e-10)]
    grid=m.grid(K+7,K+2)
    S=np.vstack([p,grid])
    rng=np.random.default_rng(108)
    print("job",N,K,st,top,lo,E,len(p),len(grid),flush=True)
    for it in range(rounds):
        tt=time.time()
        A,b=m.rows(*S.T)
        x,z,j,gap,err,bd=dense.solve(A,b,m.nk,m.lpdeg,tol=5e-10,verbose=bool(os.environ.get("DEBUG")))
        d0=E-x[0]*m.ntri
        if not fast:
            print(f"{it} rows {len(S)} j {j} gap {d0:.9f} dual {E-bd*m.ntri:.9f} err {err:.1e} compl {gap:.1e} secs {time.time()-tt:.2f}",flush=True)
        if gap>1e-6 or err>1e-3: break
        if fast:
            import cut
            pts,slack=cut.separate(m,x,S,z,rng,it)
            bad=slack<-2e-10
            print(f"{it} rows {len(S)} j {j} gap {d0:.9f} dual {E-bd*m.ntri:.9f} err {err:.1e} compl {gap:.1e} slack {slack.min():.2e} corr {d0-m.ntri*slack.min():.9f} add {bad.sum()} secs {time.time()-tt:.2f}",flush=True)
            np.savez(f"run_{N}_{K}_{st}_{top}_{lo}.npz",S=S,x=x,z=z,slack=slack,pts=pts,N=N,K=K,st=st,top=top,lo=lo,E=E)
            if not bad.sum():break
            keep=z>max(z.max()*2e-7,1e-10)
            keep[:len(p)]=True
            if it<2: keep[:len(p)+len(grid)]=True
            S=np.vstack([S[keep],pts[bad]])
        else:
            R=m.random(12000,rng)
            Ar,br=m.rows(*R.T)
            val=Ar@x+br
            bad=np.argsort(val)[:min(600,(val<0).sum())]
            S=np.vstack([S,R[bad]])
if __name__=="__main__":
    N,K,st=map(int,sys.argv[1:4])
    top,rounds=float(sys.argv[4]),int(sys.argv[5])
    lo=float(sys.argv[6]) if len(sys.argv)>6 else -1.
    run(N,K,st,top,rounds,lo,fast=os.path.exists("slack.so"))
