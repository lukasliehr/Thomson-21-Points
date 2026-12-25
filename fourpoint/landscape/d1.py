# minimum energy above E* in the box D (with the relabelling reduction) when given spokes are forced below thresholds
from c1 import *
import json as js
cp=pickle.load(open('copies.pkl','rb')); Gp=pickle.load(open('groups.pkl','rb'))
sg=[p for p in Gp['T4'] if p not in Gp['T2']][0]
# swap pairs: leaves C: (0,15),(11,13),(13,19); enters (0,2),(6,7),(6,20); all images under the 8-group
def im(e,p): return slot[tuple(sorted((int(p[e[0]]),int(p[e[1]]))))]
walls=[]
for p in perms:
    w=(frozenset(im(e,p) for e in ((0,15),(11,13),(13,19))),frozenset(im(e,p) for e in ((0,2),(6,7),(6,20))))
    if w not in walls: walls.append(w)
def solve(lo,hi,starts,bud,seed=0,wall=True,lam=0.,c=None):
    """minimise E - lam|t-c|^2; wall: sum(leaving)>=sum(entering) imposed for every k (sufficient-side version of the reduction)"""
    rng=np.random.default_rng(seed); res=[]; t0=time.time(); c=gZ if c is None else c
    f=lambda v: E(v.reshape(n,3))-E0-lam*((tt(v)-c)**2).sum()
    gr=lambda v: Egrad(v.reshape(n,3))[1].ravel()-2*lam*(tt(v)-c)@fj(v)
    act=np.where((lo>-.99)|(hi<.6))[0]
    W=np.zeros((len(walls),210))
    for r,(a,b) in enumerate(walls): W[r,list(a)]=1; W[r,list(b)]=-1
    cons=[dict(type='eq',fun=eq,jac=eqj),dict(type='ineq',fun=lambda v:(tt(v)-lo)[act],jac=lambda v:fj(v)[act]),dict(type='ineq',fun=lambda v:(hi-tt(v))[act],jac=lambda v:-fj(v)[act])]
    if wall: cons.append(dict(type='ineq',fun=lambda v:W@tt(v),jac=lambda v:W@fj(v)))
    while time.time()-t0<bud:
        S=starts[rng.integers(len(starts))]
        d=rng.normal(size=(n,3)); d*=rng.uniform(.02,.45)/np.linalg.norm(d); X0=S+d; X0/=np.linalg.norm(X0,axis=1)[:,None]
        try: r=minimize(f,X0.ravel(),jac=gr,constraints=cons,method='SLSQP',options=dict(maxiter=150,ftol=1e-11))
        except Exception: continue
        X=r.x.reshape(n,3); X=X/np.linalg.norm(X,axis=1)[:,None]; t=g(X)
        if (t>lo-2e-6).all() and (t<hi+2e-6).all() and (not wall or (W@t>-2e-6).all()): res.append((f(X.ravel()),X))
    res.sort(key=lambda r:r[0]); return res
if __name__=='__main__':
    wells=pickle.load(open('wells.pkl','rb')); st=[Z]+[w[5] for w in wells if w[0]<.05]
    e=tuple(map(int,sys.argv[1].split(','))); out=[]
    ths=[float(x) for x in sys.argv[2].split(',')]; bud=50/len(ths)
    for th in ths:
        lo,hi=env[:,0].copy(),np.minimum(env[:,1],.7915); hi[slot[e]]=min(hi[slot[e]],th)
        r=solve(lo,hi,st,bud,wall=len(sys.argv)<4)
        if r:
            X=r[0][1]; t=g(X)
            out.append('%.3f: %.5f (dZ %.2f dT %.2f)'%(th,r[0][0],dist(X,Z),min(dist(X,Y) for Y in cp['T'][:4])))
        else: out.append('%.3f: none'%th)
    print(e,'walls',len(sys.argv)<4,' | '.join(out),flush=True)
