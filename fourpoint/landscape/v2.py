# min E-E* in the walled box D at stiff distance >= rho from the valley floor, or soft distance >= R (exploration)
from v1 import *
import itertools
env=np.array(json.load(open(BASE+'/flux/live.json'))['envelope'],float)/1e6; lo,hi=env[:,0].copy(),np.minimum(env[:,1],.7915)
MON=[e for e in itertools.product(range(7),repeat=3) if 2<=sum(e)<=6]
def mono(y): y=np.atleast_2d(y); return np.stack([np.prod(y**np.array(e),1) for e in MON],1)
def dmono(y):
    out=np.zeros((len(MON),3))
    for k,e in enumerate(MON):
        for a in range(3):
            if e[a]: f=list(e); f[a]-=1; out[k,a]=e[a]*np.prod(y**np.array(f))
    return out
def im(e,p): return slot[tuple(sorted((int(p[e[0]]),int(p[e[1]]))))]
walls=[]
for p in perms:
    w=(frozenset(im(e,p) for e in ((0,15),(11,13),(13,19))),frozenset(im(e,p) for e in ((0,2),(6,7),(6,20))))
    if w not in walls: walls.append(w)
W=np.zeros((len(walls),210))
for r,(a,b) in enumerate(walls): W[r,list(a)]=1; W[r,list(b)]=-1
def fit(path='floor.npz'):
    rng=np.random.default_rng(0); ys=[];vs=[];es=[]; t0=time.time()
    while time.time()-t0<25:
        ax=rng.normal(size=3); ax/=np.linalg.norm(ax); v=None
        for s in np.arange(.08,.56,.08):
            e,v=floor(s*ax,v); t=(lambda Y:(Y@Y.T)[I,J])(chart(np.r_[s*ax,v])[0])
            if e>.03 or np.linalg.norm(v)>.45: break
            ys.append(s*ax); vs.append(v.copy()); es.append(e)
    ys,vs,es=map(np.array,(ys,vs,es)); A=mono(ys); wt=1/(.02+np.linalg.norm(ys,axis=1)); K=np.linalg.lstsq(np.vstack((A*wt[:,None],1e-4*np.eye(A.shape[1]))),np.vstack((vs*wt[:,None],np.zeros((A.shape[1],36)))),rcond=None)[0]
    r=np.linalg.norm(A@K-vs,axis=1); print('floor fit points',len(ys),'max err',r.max(),'median',np.median(r)); np.savez(path,K=K,ys=ys,vs=vs,es=es)
def tj(c):
    Y,r=chart(c); D=np.zeros((210,39)); Bt3=B.reshape(n,3,39); dY=(Bt3-Y[:,:,None]*np.einsum('ia,iak->ik',Y,Bt3)[:,None])/r[:,None,None]
    return (Y@Y.T)[I,J],np.einsum('ea,eak->ek',Y[J],dY[I])+np.einsum('ea,eak->ek',Y[I],dY[J])
def solve(kind,rho,bud,seed=0,R=None,wall=True):
    K=np.load('floor.npz')['K']; rng=np.random.default_rng(seed); act=np.where((lo>-.99)|(hi<.7))[0]; res=[]; t0=time.time()
    def dev(c): return c[3:]-(mono(c[:3])@K)[0]
    def cn(c): d=dev(c); return np.array([d@d-rho**2]) if kind=='stiff' else np.array([c[:3]@c[:3]-rho**2])
    def cj(c):
        if kind!='stiff': return np.r_[2*c[:3],np.zeros(36)][None]
        d=dev(c); return np.r_[-2*(dmono(c[:3]).T@K)@d,2*d][None]
    cons=[dict(type='ineq',fun=cn,jac=cj),dict(type='ineq',fun=lambda c:(tj(c)[0]-lo)[act],jac=lambda c:tj(c)[1][act]),dict(type='ineq',fun=lambda c:(hi-tj(c)[0])[act],jac=lambda c:-tj(c)[1][act])]
    if wall: cons.append(dict(type='ineq',fun=lambda c:W@tj(c)[0],jac=lambda c:W@tj(c)[1]))
    if R: cons.append(dict(type='ineq',fun=lambda c:np.array([R**2-c[:3]@c[:3]]),jac=lambda c:np.r_[-2*c[:3],np.zeros(36)][None]))
    while time.time()-t0<bud:
        y=rng.normal(size=3); y*=rng.uniform(0,.4)/np.linalg.norm(y); d=rng.normal(size=36)/np.sqrt(wh[3:]); d*=rho*1.05/np.linalg.norm(d) if kind=='stiff' else .05/np.linalg.norm(d)
        c0=np.r_[y,(mono(y)@K)[0]+d]
        try: r=minimize(lambda c:tuple(100*x for x in EG(c)),c0,jac=True,constraints=cons,method='SLSQP',options=dict(maxiter=120,ftol=1e-8))
        except Exception: continue
        t=tj(r.x)[0]
        if (t>lo-1e-5).all() and (t<hi+1e-5).all() and (not wall or (W@t>-1e-5).all()) and cn(r.x)[0]>-1e-5: res.append((EG(r.x)[0],r.x))
    res.sort(key=lambda a:a[0]); return res
if __name__=='__main__':
    if sys.argv[1]=='fit': fit(); sys.exit()
    kind,rho,bud=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]); R=float(sys.argv[4]) if len(sys.argv)>4 else None
    r=solve(kind,rho,bud,int(rho*1000),R); 
    if not r: print(kind,rho,'none'); sys.exit()
    K=np.load('floor.npz')['K']; d=lambda c:np.linalg.norm(c[3:]-(mono(c[:3])@K)[0]); print(kind,'>= %.3f'%rho,'R',R,'runs',len(r),'min E-E* %.5f'%r[0][0],'at y',np.round(r[0][1][:3],3),'|y| %.3f stiff dev %.3f'%(np.linalg.norm(r[0][1][:3]),d(r[0][1])),'levels',sorted({round(a[0],4) for a in r})[:8],flush=True)
