"""Angle sums in the labelled three-point SDP: for every vertex i with cyclic H-neighbours N, sum of the angles between consecutive neighbours = 2 pi.
Each angle is replaced by a polynomial fit on the box of its triple; tolerance = tolf * sum of sup errors (sampled)."""
from cell import *
from angles import cyc,theta
CH=np.polynomial.chebyshev
def wfit(box,cen,sd,D,rng,N=9000):
    lo,hi=np.array(box).T; mid,rad=(lo+hi)/2,(hi-lo)/2
    A=mid+rad*np.cos(np.pi*rng.random((4*N,3))); B=np.clip(cen+rng.normal(size=(4*N,3))*np.maximum(1.5*sd,.02),lo,hi); T=np.vstack((A,B))
    p,q,r=T.T; d=1+2*p*q*r-p*p-q*q-r*r; ok=d>.004; T=T[ok]
    w=np.exp(-(((T-cen)/np.maximum(sd,.02))**2).sum(1)/(2*2.0**2))+.01
    x=(T-mid)/rad; E3=tb2.mexps(D); V=[CH.chebvander(x[:,a],D) for a in range(3)]
    M=np.stack([V[0][:,i]*V[1][:,j]*V[2][:,k] for i,j,k in E3],1); y=theta(*T.T); sw=np.sqrt(w)
    c=np.linalg.lstsq(M*sw[:,None],y*sw,rcond=1e-11)[0]; e=np.abs(M@c-y); n1=len(T)
    pdfw=np.exp(-(((T-cen)/np.maximum(sd,.02))**2).sum(1)/2); 
    return c,e.max(),float((pdfw*e).sum()/pdfw.sum())
def addangles(f,m,G,opt,mu,sd):
    D=opt.get('D',m.D); tolf=opt.get('tol',0.); rng=np.random.default_rng(1)
    idx={t:ids for kind,t,ids in f.full.local if kind=='gram'}
    mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; pos={e:i for i,e in enumerate(mixed)}
    pr=lambda a,b:(min(a,b),max(a,b)); E3=tb2.mexps(D); seen=set(); rows=[]; info=[]; need=set(); cache={}
    for i in range(21):
        if i in seen: continue
        seen|={p[i] for p in G}; N=cyc[i]; row=defaultdict(float); const=-2*np.pi; sup=0.; av=0.
        for a in range(len(N)):
            j,k=N[a],N[(a+1)%len(N)]; t=tuple(sorted((i,j,k))); prs=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]
            e3=[pr(i,j),pr(i,k),pr(j,k)]; order=[prs.index(e) for e in e3]; kk=[slot[e] for e in e3]
            c,e1,e2=wfit([m.bounds[e] for e in e3],mu[kk],sd[kk],D,rng); sup+=e1; av+=e2
            for q,ex0 in enumerate(E3):
                if c[q]==0: continue
                ex=[0,0,0]
                for ax in range(3): ex[order[ax]]=ex0[ax]
                ex=tuple(ex); nz=[u for u in range(3) if ex[u]]
                if not nz: const+=c[q]
                elif len(nz)==1: row[f.rev[f.full.eid[prs[nz[0]]]+ex[nz[0]]-1]]+=c[q]
                else: row[f.rev[idx[t][pos[ex]]]]+=c[q]
        rows.append((row,const,tolf*sup+opt.get('avtol',0.)*av+1e-9)); info.append((i,len(N),sup,av)); need|=set(row)
    data=[];ri=[];ci=[];b=[]
    for q,(row,c,t) in enumerate(rows):
        for r,sg in ((2*q,1),(2*q+1,-1)):
            for v,w in row.items(): ri.append(r);ci.append(v);data.append(sg*w)
            b.append(t+sg*c)
    n=f.n; base=len(f.b); f.core=np.unique(np.r_[f.core,np.array(sorted(need))]); f.coreid=np.full(n,-1,dtype=int); f.coreid[f.core]=np.arange(len(f.core))
    f.A=sp.vstack((f.A,sp.csr_matrix((data,(ri,ci)),shape=(len(b),n))),format='csr'); f.A.sum_duplicates(); f.A.sort_indices(); f.b=np.r_[f.b,b]; f.nu+=len(b)
    ids=(base+np.arange(len(b)))[:,None]; f.groups[1]=np.vstack([f.groups[1],ids]) if 1 in f.groups else ids
    f.angles=(info,base,[t for _,_,t in rows])
    return info
