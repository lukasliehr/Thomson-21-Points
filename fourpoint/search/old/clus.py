"""First-order value of cluster inequalities: minimum over real clusters of the summed local slacks of a saved dual solution (exploration).
usage: clus.py RUN kind(rhombus|star|penta) seconds part/parts"""
from cell import *
from angles import cyc,H as HE
from scipy.optimize import minimize
import multiprocessing as mp
CH=np.polynomial.chebyshev
def load(name):
    cfg=json.loads(Path(name+'.json').read_text()); compact_classes(); _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); z=np.load(name+'.npy'); nb=len(f.b); F=f.full; zz=f.expand(z[:nb]); return cfg,m,f,F,zz,z
def slackpolys(m,F,zz):
    """S_T coefficient arrays (D+1)^3 in the Chebyshev bases of the three pair boxes; S_e as chord polynomials"""
    D=m.D; idx={t:ids for kind,t,ids in F.local if kind=='gram'}; mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; rowsT=defaultdict(list); rowsE=defaultdict(list)
    for b in m.psd:
        r=range(b['off'],b['off']+b['n']*(b['n']+1)//2)
        if b['kind']=='gram': rowsT[b['tr']].extend(r)
        elif b['kind']=='minor': rowsE[b['edge']].extend(r)
    A=F.A.tocsr(); ST={};SE={}
    for t,r in rowsT.items():
        v=A[r].T@zz[r]; c=np.zeros((D+1,)*3); prs=[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])]; c[0,0,0]=zz[r]@F.b[r]
        for ax in range(3):
            for a in range(1,D+1): ex=[0,0,0]; ex[ax]=a; c[tuple(ex)]=v[F.eid[prs[ax]]+a-1]
        for e,i in zip(mixed,idx[t]): c[e]=v[i]
        ST[t]=c
    for e,r in rowsE.items():
        v=A[r].T@zz[r]; nr=2*D+2; Qc=__import__('forms').coord(*m.eq_by[f"M_{e[0]}_{e[1]}"]["sbox"],*m.bounds[e],D); k=F.eid[e]; q=v[k:k+nr-1]; cst=zz[r]@F.b[r]
        # value = cst + q.x with Q[:,0]+Q[:,1:]x = T(xi)  -> x = pinv(Q1)(T-Q0)
        Pi=np.linalg.pinv(Qc[:,1:]); w=q@Pi; SE[e]=(w,cst-w@Qc[:,0],m.eq_by[f"M_{e[0]}_{e[1]}"]["sbox"])
    return ST,SE
class Cluster:
    def __init__(s,verts,m,ST,SE):
        s.v=list(verts); s.k=len(s.v); s.tr=[tuple(sorted(t)) for t in combinations(s.v,3)]; s.ed=[tuple(sorted(e)) for e in combinations(s.v,2)]; s.p=np.array([[s.v.index(a),s.v.index(b)] for a,b in s.ed]); s.lo=np.array([m.bounds[e][0] for e in s.ed]); s.hi=np.array([m.bounds[e][1] for e in s.ed])
        s.S=[(ST[t],[s.ed.index((t[0],t[1])),s.ed.index((t[0],t[2])),s.ed.index((t[1],t[2]))]) for t in s.tr]; s.E=[SE[e] for e in s.ed]; s.D=m.D
    def val(s,X):
        X=X/np.linalg.norm(X,axis=1)[:,None]; t=(X[s.p[:,0]]*X[s.p[:,1]]).sum(1); u=np.clip((2*t-s.lo-s.hi)/(s.hi-s.lo),-1.05,1.05); T=CH.chebvander(u,s.D)
        a=sum(np.einsum('ijk,i,j,k->',c,T[e[0]],T[e[1]],T[e[2]],optimize=False) for c,e in s.S); ch=np.sqrt(np.maximum(2-2*t,1e-9)); b=0.
        for (w,c0,(sl,sh)),x in zip(s.E,ch): b+=c0+CH.chebval(np.clip((2*x-sl-sh)/(sh-sl),-1.05,1.05),w)/x
        pen=(np.maximum(s.lo-t,0)**2+np.maximum(t-s.hi,0)**2).sum(); return a+b,pen,t
    def minimise(s,bud,seed=0,sig=.12):
        rng=np.random.default_rng(seed); t0=time.time(); best=(1e9,None); n=0; X0=Z[s.v]; f=lambda x:(lambda r:1e3*r[0]+1e4*r[1])(s.val(x.reshape(-1,3)))
        while time.time()-t0<bud:
            X=X0+rng.normal(size=X0.shape)*rng.uniform(.0,sig)
            r=minimize(f,X.ravel(),method='L-BFGS-B',options=dict(maxiter=150)); v=s.val(r.x.reshape(-1,3)); n+=1
            if v[1]<1e-7 and v[0]<best[0]: best=(v[0],v[2])
        return best[0],n
def job(a):
    i,verts=a; c=Cluster(verts,*DATA); v,n=c.minimise(BUD,i); return verts,v,n
if __name__=='__main__':
    name,kind,BUD=sys.argv[1],sys.argv[2],float(sys.argv[3]); cfg,m,f,F,zz,z=load(name); ST,SE=slackpolys(m,F,zz); DATA=(m,ST,SE)
    HS={tuple(sorted(e)) for e in HE}; adj=lambda a,b:tuple(sorted((a,b))) in HS
    tris=[t for t in combinations(range(21),3) if adj(t[0],t[1]) and adj(t[0],t[2]) and adj(t[1],t[2])]
    def rep(vs): return min(tuple(sorted(p[v] for v in vs)) for p in perm8)
    if kind=='rhombus': cl=[tuple(sorted(set(a)|set(b))) for a,b in combinations(tris,2) if len(set(a)&set(b))==2]
    elif kind=='star': cl=[tuple([i]+list(cyc[i])) for i in range(21)]
    elif kind=='tri': cl=tris
    cnt=defaultdict(int)
    for c in cl: cnt[rep(c)]+=1
    # check: total slack at Z equals E(Z)-bound (minus root terms)
    t0=time.time()
    with mp.get_context('fork').Pool(int(os.environ.get('NTHREAD','6'))) as P: R=P.map(job,list(enumerate(cnt)),chunksize=1)
    tot=0
    for vs,v,n in R: tot+=v*cnt[vs]; print(kind,vs,'x%d'%cnt[vs],'min summed slack %.6f'%v,'runs',n)
    print(name,kind,'TOTAL if disjoint: %.5f over %d clusters; max single %.5f'%(tot,sum(cnt.values()),max(v for _,v,_ in R)),'%.0fs'%(time.time()-t0),flush=True)
