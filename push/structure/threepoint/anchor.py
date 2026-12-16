"""Experimental stronger marked-pair three-point inequalities.
A global Cohn-Woo multiplier is augmented by a Schur column per angular
frequency. The columns complete the two anchored root norms in the direction
of the other anchor. Force multipliers can be active globally and per anchor.
"""
import numpy as np,sys,sweep,dense,tp,time,os
from cut import separate
class Anchor:
    def __init__(self,N,K,top,theta,t,common,stationary=1):
        self.m=m=sweep.Model(N,K,top,stationary,lpdeg=int(os.environ.get("LEG",40)))
        self.t,self.theta,self.common=t,theta,common
        self.nk=[i+1 for i in m.nk]
        self.off=[1+3+m.H]
        self.iu=[]
        self.normal=[];self.special=[]
        for n in self.nk:
            k=n*(n+1)//2
            j,i=np.tril_indices(n)
            self.iu.append((i,j))
            self.off.append(self.off[-1]+k)
            self.normal.extend(range(self.off[-2],self.off[-1]-n))
            self.special.extend(range(self.off[-1]-n,self.off[-1]))
        self.map=[0]+list(range(4,4+m.H))+self.normal+list(range(self.off[-1],self.off[-1]+m.lpdeg))
        self.nvar=self.off[-1]+m.lpdeg
    def grid(self,n):
        t=self.t;l=self.theta;top=self.m.tmax
        g=np.unique(np.r_[np.linspace(-1,top,n),l])
        p,q=np.meshgrid(g,g)
        a,b=p.ravel(),q.ravel()
        angle=np.linspace(0,2*np.pi,4*n)
        a,b=np.r_[a,np.cos(angle)],np.r_[b,np.cos(angle+np.arccos(t))]
        return self.domain(a,b)
    def domain(self,a,b):
        t=self.t;l=self.theta;top=self.m.tmax
        use=(a<=b+1.e-10)&(a>=-1)&(b<=top+1.e-10)&((1-a*a)*(1-b*b)>=(t-a*b)**2-1.e-12)
        a=a[use];b=b[use]
        common=a>=l-1.e-11
        free=a<=l+1.e-11
        out=np.c_[a[free],b[free],np.zeros(free.sum())]
        if self.common:
            out=np.vstack([out,np.c_[a[common],b[common],np.ones(common.sum())]])
        return np.unique(out,axis=0)
    def rows(self,S,V):
        m=self.m;N,K=m.N,m.K;M=N-2
        t=self.t;a,b,h=V.T
        W=np.r_[S,np.c_[a,b,np.full(len(a),t)]]
        G,f=m.rows(*W.T)
        A=np.zeros((len(W),self.nvar))
        A[:,self.map]=G
        # The unrestricted base constant is x0 + tau. On marked rows, pay the
        # whole ntri*tau budget, divided between the M marked triangles.
        A[:,1]=-1
        T=A[len(S):]
        T[:,1]+=m.ntri/M
        T[:,2]=(b-t*a)*tp.fpot(a,3)+(a-t*b)*tp.fpot(b,3)+(1+t)*tp.fpot(t,1)/M
        T[:,3]=h-self.common/M
        qa=tp.Qk(a,t,b,K,3);qb=tp.Qk(b,t,a,K,3)
        pa,pb,pt=m.radial(a),m.radial(b),m.radial(np.array([t]))
        for k,n in enumerate(self.nk):
            r=n-1
            q=(qa[k]*pa[:r]+qb[k]*pb[:r])/(1-t*t)**(k/2)+2*pt[:r]*(1-t*t)**(k/2)/M
            T[:,self.off[k+1]-n:self.off[k+1]-1]=np.sqrt(2.)*q.T
            T[:,self.off[k+1]-1]=-2./M
        return A,f
    def refine(self,V,z,it):
        act=V[np.argsort(-z)[:min(40,(z>1.e-7).sum())],:2]
        step=.024/(2.4**min(it,6))
        d,e=np.meshgrid([-step,0,step],[-step,0,step])
        a,b=act.T
        R=self.domain((a[:,None]+d.ravel()).ravel(),(b[:,None]+e.ravel()).ravel())
        return np.unique(np.r_[V,R],axis=0)
def run(N,K,top,theta,t,common,rounds):
    a=Anchor(N,K,top,theta,t,common)
    m=a.m
    Y,E=sweep.cand(N)
    p=np.unique(np.round(np.sort(tp.triples_of(Y),axis=1),8),axis=0)
    S=np.r_[p,m.grid(K+7,K+2)]
    V=a.grid(37)
    rng=np.random.default_rng(108)
    print("job",N,K,top,theta,t,common,E,len(p),len(S),len(V),flush=True)
    for it in range(rounds):
        tt=time.time()
        A,b=a.rows(S,V)
        x,z,j,gap,err,bd=dense.solve(A,b,a.nk,m.lpdeg,tol=5.e-10,verbose=bool(os.environ.get("DEBUG")),maxiter=95)
        d0=E-x[0]*m.ntri
        xx=x[a.map];xx[0]+=x[1]
        print(f"{it} rows {len(S)}+{len(V)} j {j} gap {d0:.9f} dual {E-bd*m.ntri:.9f} err {err:.1e} compl {gap:.1e} secs {time.time()-tt:.2f}",flush=True)
        if gap>1e-6 or err>1e-3:break
        pts,slack=separate(m,xx,S,z[:len(S)],rng,it)
        bad=slack<-2e-10
        V=a.refine(V,z[len(S):],it)
        print(f"slack {slack.min():.2e} corr {d0-m.ntri*slack.min():.9f} add {bad.sum()} secs {time.time()-tt:.2f}",flush=True)
        keep=z[:len(S)]>max(z.max()*1e-7,1e-10)
        keep[:len(p)]=True
        if it<2:keep[:]=True
        S=np.vstack([S[keep],pts[bad]])
if __name__=="__main__":
    N,K=map(int,sys.argv[1:3])
    top,theta,t=map(float,sys.argv[3:6])
    common,rounds=map(int,sys.argv[6:8])
    run(N,K,top,theta,t,common,rounds)
