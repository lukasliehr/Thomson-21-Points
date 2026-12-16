"""Generate and independently scan the anchor equations of a numerical witness."""
from odd import Odd
from anchor import Anchor
import sys,sweep,time,dense,numpy as np,cut,os,json
def record(a,x):
    m=a.m;blocks=[]
    for k,n in enumerate(a.nk):
        F=np.zeros((n,n));i,j=np.tril_indices(n)
        F[i,j]=F[j,i]=x[a.off[k]:a.off[k+1]]/np.where(i==j,1,np.sqrt(2.))
        blocks.append(F.tolist())
    return dict(N=m.N,K=m.K,H=m.H,top=m.tmax,theta=a.theta,t=a.t,common=a.common,
                bound=x[0],tau=x[1],opening=x[2],charge=x[3],normal=x[4] if a.common else 0,
                force=x[a.map][1:1+m.H].tolist(),blocks=blocks,leg=x[a.map][m.offlp:].tolist())
def assess(a,x,V):
    m=a.m;xx=x[a.map];xx[0]+=x[1]
    ev=cut.Eval(m,xx);d=record(a,x)
    t=a.t;M=m.N-2;v,w,common=V.T[:3]
    W=np.r_[np.c_[v,w,np.full(len(V),t)]]
    lam=ev.compute(W)[0]+m.ntri*x[1]/M
    A=(w-t*v)/np.sqrt(1-t*t);B=(v-t*w)/np.sqrt(1-t*t)
    sign=V[:,3] if a.common else 1
    Z=sign*np.sqrt(np.maximum(0,(1-v*v)-A**2))
    A=A+1j*Z; B=B+1j*Z
    Fv=(2-2*v)**-1.5;Fw=(2-2*w)**-1.5
    lam+=d["opening"]*((w-t*v)*Fv+(v-t*w)*Fw+(1+t)/M/np.sqrt(2-2*t))
    lam+=d["normal"]*Z*(Fv+Fw)+d["charge"]*(common-a.common/M)
    pv,pw,pt=m.radial(v),m.radial(w),m.radial(np.array([t]))
    for k,G in enumerate(d["blocks"]):
        r=m.K+1-k;G=np.asarray(G)
        lam+=2*((G[r,:r]@pv[:r])*(A**k).real+(G[r,:r]@pw[:r])*(B**k).real)
        lam+=4*(1-t*t)**(k/2)*(G[r,:r]@pt[:r])/M-2*G[r,r]/M
        if k and a.common:
            lam+=2*((G[r+1,:r]@pv[:r])*(A**k).imag+(G[r+1,:r]@pw[:r])*(B**k).imag)-2*G[r+1,r+1]/M
    return lam
def run(N,K,top,theta,t,common,rounds,name):
    a=(Odd if common else Anchor)(N,K,top,theta,t,common)
    m=a.m;Y,E=sweep.cand(N)
    p=np.unique(np.round(np.sort(sweep.tp.triples_of(Y),axis=1),8),axis=0)
    g=np.linspace(.25,top,71)
    p=np.r_[p,np.c_[g, np.full(len(g),top), np.full(len(g),top)],np.c_[g,g,np.full(len(g),top)]]
    S=np.r_[p,m.grid(K+7,K+2)];V=a.grid(37)
    rng=np.random.default_rng(108)
    R=a.grid(135)
    if os.environ.get("BOUNDARY"):
        g=np.arange(.54,.59,.002)
        p=np.r_[p,np.c_[g,g,np.full(len(g),top)]]
        S=np.r_[p,m.grid(K+7,K+2)]
    print("job",N,K,top,theta,t,common,m.lpdeg,E,len(p),len(S),len(V),flush=True)
    for it in range(rounds):
        tt=time.time()
        A,b=a.rows(S,V)
        x,z,j,gap,err,bd=dense.solve(A,b,a.nk,m.lpdeg,tol=7.e-10,maxiter=96)
        d0=E-x[0]*m.ntri
        xx=x[a.map];xx[0]+=x[1]
        print(f"{it} rows {len(S)}+{len(V)} j {j} gap {d0:.9f} dual {E-bd*m.ntri:.9f} err {err:.1e} compl {gap:.1e} secs {time.time()-tt:.2f}",flush=True)
        if gap>1e-6 or err>1e-3:break
        pts,slack=cut.separate(m,xx,S,z[:len(S)],rng,it)
        bad=slack<-2e-10
        lam=assess(a,x,R)
        if np.max(abs(assess(a,x,V)-(A[len(S):]@x+b[len(S):])))>1e-8: raise ValueError("anchor mismatch")
        if it>1:
            keepV=z[len(S):]>max(2e-8,z.max()*1e-5)
        else:
            keepV=np.ones(len(V),dtype=bool)
        V=a.refine(V[keepV],z[len(S):][keepV],it)
        V=np.unique(np.r_[V,R[np.argsort(lam)[:90]]],axis=0)
        print(f"slack {slack.min():.2e} anchor {lam.min():.2e} corr {d0-m.ntri*slack.min()-(N-2)*lam.min():.9f} add {bad.sum()} secs {time.time()-tt:.2f}",flush=True)
        json.dump(record(a,x),open(name+".json","w"),indent=1)
        keep=z[:len(S)]>max(z.max()*1e-6,1e-8)
        keep[:len(p)]=True
        if it<2:keep[:]=True
        S=np.vstack([S[keep],pts[bad]])
if __name__=="__main__":
    N,K=map(int,sys.argv[1:3])
    top,theta,t=map(float,sys.argv[3:6])
    common,rounds=map(int,sys.argv[6:8])
    run(N,K,top,theta,t,common,rounds,sys.argv[8])
