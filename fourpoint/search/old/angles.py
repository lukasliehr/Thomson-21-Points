"""Pseudo-expectation of the angle sum around each vertex for a saved SDP iterate (exploration)."""
from cell import *
import itertools
TH=.55
H=sorted([pairs[k] for k in range(210) if g(Z)[k]>TH]+[(6,7),(6,20)])
def nbrs(i): return [b if a==i else a for a,b in H if i in (a,b)]
def frame(X,i):
    z=X[i]; a=np.cross(z,[.3,.5,.81]); a/=np.linalg.norm(a); b=np.cross(z,a); return a,b
cyc={}
for i in range(21):
    a,b=frame(Z,i); N=nbrs(i); ang=[np.arctan2(Z[j]@b,Z[j]@a) for j in N]; N=[N[k] for k in np.argsort(ang)]
    cyc[i]=N
def theta(p,q,r):  # angle at the root between products p,q with opposite product r
    return np.arccos(np.clip((r-p*q)/np.sqrt((1-p*p)*(1-q*q)),-1,1))
def fit(box,cen,D,rng,sig=.09,N=6000):
    """least-squares Chebyshev fit of the root angle on the feasible part of the box; returns coefficients, error quantiles"""
    lo,hi=np.array(box).T; mid,rad=(lo+hi)/2,(hi-lo)/2
    T=mid+rad*np.cos(np.pi*rng.random((40*N,3)))
    p,q,r=T.T; d=1+2*p*q*r-p*p-q*q-r*r; ok=d>.02; T=T[ok][:N]
    w=np.exp(-((T-cen)**2).sum(1)/(2*(3*sig)**2))+.02
    x=(T-mid)/rad; E3=tb2.mexps(D); V=[np.polynomial.chebyshev.chebvander(x[:,a],D) for a in range(3)]
    A=np.stack([V[0][:,i]*V[1][:,j]*V[2][:,k] for i,j,k in E3],1); y=theta(*T.T)
    c=np.linalg.lstsq(A*w[:,None],y*w,rcond=1e-12)[0]; e=A@c-y; near=np.abs(T-cen).max(1)<.12
    return c,np.abs(e).max(),np.abs(e[near]).max() if near.any() else 0
def tri_moments(f,h):
    """full pseudo-moments E T_i T_j T_k for every triple"""
    x=h[f.rev]; m=f.full.m; out={}
    idx={t:ids for kind,t,ids in f.full.local if kind=='gram'}
    mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; pos={e:i for i,e in enumerate(mixed)}
    def get(t):
        a,b,c=t; prs=[(a,b),(a,c),(b,c)]; v=np.zeros(len(m.exps))
        for i,e in enumerate(m.exps):
            nz=[j for j in range(3) if e[j]]
            if not nz: v[i]=1
            elif len(nz)==1: v[i]=x[f.full.eid[prs[nz[0]]]+e[nz[0]]-1]
            else: v[i]=x[idx[t][pos[e]]]
        return v
    return get
if __name__=='__main__':
    name=sys.argv[1]; cfg=json.loads(Path(name+'.json').read_text()); compact_classes()
    _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); get=tri_moments(f,np.load(name+'x.npy'))
    rng=np.random.default_rng(0); c0=g(Z); seen=set()
    for i in range(21):
        key=min(p[i] for p in perm8)
        if key in seen: continue
        seen.add(key); tot=0.; errs=[]
        N=cyc[i]; s0=0.
        for a in range(len(N)):
            j,k=N[a],N[(a+1)%len(N)]; t=tuple(sorted((i,j,k))); prs=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]
            pr=lambda u,v:(min(u,v),max(u,v)); order=[prs.index(pr(i,j)),prs.index(pr(i,k)),prs.index(pr(j,k))]
            e3=[pr(i,j),pr(i,k),pr(j,k)]; box=[m.bounds[e] for e in e3]; cen=np.array([c0[slot[e]] for e in e3])
            c,e1,e2=fit(box,cen,cfg['D'],rng); errs.append((e1,e2)); s0+=theta(*cen)
            v=get(t); E3=tb2.mexps(cfg['D']); pos={e:q for q,e in enumerate(E3)}
            # coefficient of T_a(ij)T_b(ik)T_c(jk) corresponds to exponent in triple order
            tot+=sum(c[q]*v[pos[tuple(e[order.index(ax)] for ax in range(3))]] for q,e in enumerate(E3))
        print('vertex',i,'degree',len(N),'Z angle sum -2pi %.1e'%(s0-2*np.pi),'pseudo angle sum - 2pi = %.5f'%(tot-2*np.pi),'fit errors max/near %.4f %.5f'%(max(e[0] for e in errs),max(e[1] for e in errs)),flush=True)
