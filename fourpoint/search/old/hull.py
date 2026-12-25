"""Are the pseudo-moments of a saved run realizable on clusters?  Distance from the convex hull of real cluster moments, and the separating polynomial (exploration).
usage: hull.py RUN kind seconds"""
from cell import *
from angles import cyc,H as HE,tri_moments
from scipy.optimize import nnls,minimize
import multiprocessing as mp
CH=np.polynomial.chebyshev
def prep(name):
    cfg=json.loads(Path(name+'.json').read_text()); compact_classes(); _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); return cfg,m,f
class Clu:
    def __init__(s,verts,m,get,D):
        s.v=list(verts); s.tr=[tuple(sorted(t)) for t in combinations(s.v,3)]; s.ed=[tuple(sorted(e)) for e in combinations(s.v,2)]; s.p=np.array([[s.v.index(a),s.v.index(b)] for a,b in s.ed]); s.lo=np.array([float(m.bounds[e][0]) for e in s.ed]); s.hi=np.array([float(m.bounds[e][1]) for e in s.ed]); s.D=D
        ex=[e for e in m.exps if sum(v>0 for v in e)>1]; s.ex=np.array(ex); s.w=np.sqrt(2.)**(s.ex>0).sum(1); allx=[tuple(e) for e in m.exps]; ii=[allx.index(e) for e in ex]
        s.tix=[[s.ed.index((t[0],t[1])),s.ed.index((t[0],t[2])),s.ed.index((t[1],t[2]))] for t in s.tr]
        s.m0=np.concatenate([get(t)[ii]*s.w for t in s.tr]+[[get(next(t for t in s.tr if e[0] in t and e[1] in t))[allx.index(tuple(a if q==[(t[0],t[1]),(t[0],t[2]),(t[1],t[2])].index(e) else 0 for q in range(3)))]*np.sqrt(2) for t in [next(t for t in s.tr if e[0] in t and e[1] in t)] for a in range(1,D+1)] for e in s.ed])
    def mom(s,X):
        """X: B x k x 3 unit vectors -> B x M moments, and feasibility"""
        t=np.einsum('bei,bei->be',X[:,s.p[:,0]],X[:,s.p[:,1]]); ok=((t>=s.lo-1e-12)&(t<=s.hi+1e-12)).all(1); u=np.clip((2*t-s.lo-s.hi)/(s.hi-s.lo),-1,1); T=CH.chebvander(u,s.D)   # B x e x D+1
        out=[T[:,a][:,s.ex[:,0]]*T[:,b][:,s.ex[:,1]]*T[:,c][:,s.ex[:,2]]*s.w for a,b,c in s.tix]+[T[:,e,1:]*np.sqrt(2) for e in range(len(s.ed))]; return np.concatenate(out,1),ok,t
    def sample(s,rng,N,sig):
        X=Z[s.v][None]+rng.normal(size=(N,len(s.v),3))*rng.uniform(.02,sig,size=(N,1,1)); return X/np.linalg.norm(X,axis=2)[:,:,None]
def job(a):
    i,verts=a; c=Clu(verts,M_,GET,M_.D); rng=np.random.default_rng(i); t0=time.time(); cols=None; Xs=None; best=None
    # fully corrective Frank-Wolfe with random proposals around the active set
    def propose(N,act):
        X=c.sample(rng,N,.35)
        if act is not None: Y=act[rng.integers(len(act),size=N)]+rng.normal(size=(N,len(verts),3))*10**rng.uniform(-3,-.7,size=(N,1,1)); Y/=np.linalg.norm(Y,axis=2)[:,:,None]; X=np.concatenate((X,Y))
        mm,ok,_=c.mom(X); return X[ok],mm[ok]
    while Xs is None or len(Xs)<50: 
        X,mm=propose(4000,None); Xs,cols=(X,mm) if Xs is None else (np.concatenate((Xs,X)),np.concatenate((cols,mm)))
    j=np.argsort(((cols-c.m0)**2).sum(1))[:60]; Xs,cols=Xs[j],cols[j]; hist=[]; it=0
    while time.time()-t0<BUD:
        A=np.vstack((cols.T,1e2*np.ones(len(cols)))); b=np.r_[c.m0,1e2]; w,_=nnls(A,b,maxiter=20000); r=c.m0-cols.T@w; keep=w>1e-10; Xs,cols=Xs[keep],cols[keep]; w=w[keep]; hist.append(np.linalg.norm(r)); it+=1
        cur=(cols@r).max()
        for _ in range(4):
            X,mm=propose(6000,Xs); v=mm@r; j=np.argsort(-v)[:25]; j=j[v[j]>cur+1e-12]; Xs,cols=np.concatenate((Xs,X[j])),np.concatenate((cols,mm[j]))
    # separation: r.m0 - max r.m(Y)
    vm=(cols@r).max(); return verts,np.linalg.norm(c.m0),hist[-1],hist[len(hist)//2],(r@c.m0-vm)/np.linalg.norm(r),len(w),it
if __name__=='__main__':
    name,kind,BUD=sys.argv[1],sys.argv[2],float(sys.argv[3]); cfg,M_,f=prep(name); GET=tri_moments(f,np.load(name+'x.npy'))
    HS={tuple(sorted(e)) for e in HE}; adj=lambda a,b:tuple(sorted((a,b))) in HS
    tris=[t for t in combinations(range(21),3) if adj(t[0],t[1]) and adj(t[0],t[2]) and adj(t[1],t[2])]
    def rep(vs): return min(tuple(sorted(p[v] for v in vs)) for p in perm8)
    cl={'tri':tris,'rhombus':[tuple(sorted(set(a)|set(b))) for a,b in combinations(tris,2) if len(set(a)&set(b))==2],'star':[tuple([i]+list(cyc[i])) for i in range(21)]}[kind]
    cl=sorted({rep(c) for c in cl})
    with mp.get_context('fork').Pool(int(os.environ.get('NTHREAD','6'))) as P:
        for v,n0,h,h2,sep,nw,it in P.imap(job,list(enumerate(cl))): print(kind,v,'|m| %.2f distance to real hull %.4f (halfway %.4f) separation %.4f atoms %d rounds %d'%(n0,h,h2,sep,nw,it),flush=True)
