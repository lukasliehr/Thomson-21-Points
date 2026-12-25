# largest penalty lambda with E-U >= lambda (delta_X^2 - r^2) on a cell, X=Z (r=.6462) or T0 (r=.3962)  (exploration)
from w6 import *
from w1 import sig
T0=cp['T'][0]; gT=g(T0); T0c=coords(T0); U0=167.6416224-E0
def minpen(l,h,gc,r2,lam,bud,st,R=None,off=None,seed=0):
    rng=np.random.default_rng(seed); act=np.where((l>-.99)|(h<.7))[0]; best=(9,None); t0=time.time()
    cons=[dict(type='ineq',fun=lambda c:(tj(c)[0]-l)[act],jac=lambda c:tj(c)[1][act]),dict(type='ineq',fun=lambda c:(h-tj(c)[0])[act],jac=lambda c:-tj(c)[1][act])]
    if R is not None: cons.append(dict(type='ineq',fun=lambda c:R@tj(c)[0]+off,jac=lambda c:R@tj(c)[1]))
    def f(c): e,g_=EG(c); t,Jt=tj(c); return 100*(e-lam*((t-gc)**2).sum()),100*(g_-2*lam*(t-gc)@Jt)
    while time.time()-t0<bud:
        c0=st[rng.integers(len(st))]+rng.normal(size=39)*rng.uniform(0,.12)*(1/np.sqrt(np.maximum(wh,.06))/2)
        try: r=minimize(f,c0,jac=True,constraints=cons,method='SLSQP',options=dict(maxiter=200,ftol=1e-9))
        except Exception: continue
        t=tj(r.x)[0]
        if (t>l-1e-5).all() and (t<h+1e-5).all() and (R is None or (R@t+off>-1e-5).all()):
            v=r.fun/100+lam*r2-U0
            if v<best[0]: best=(v,r.x)
    return best
if __name__=='__main__':
    kind=sys.argv[1]; tau=float(sys.argv[2]); st=[np.zeros(39)]+[coords(X) for X in cp['T'][:4]]+[coords(X) for X in cp['Z'] if dist(X,Z)>.1]; s=lambda a,b:slot[a,b]; out=[]
    if kind=='A': l,h=cell('A',tau); gc,r2,R,off=gZ,.6462**2,None,None
    if kind[0]=='B':
        l,h=cell('B',tau); gc,r2=gT,.3962**2; R=np.zeros((1,210)); R[0,s(2,13)]=1; R[0,s(0,15)]=-1; off=np.zeros(1); st=[T0c]*3+st
        if kind=='Bn': R=np.vstack((R,np.zeros((1,210)))); R[1,s(0,15)]=1; R[1,s(0,2)]=-1; off=np.zeros(2)     # normalised by the swap: t(0,15)>=t(0,2)
    for lam in map(float,sys.argv[3].split(',')):
        v,c=minpen(l,h,gc,r2,lam,45/len(sys.argv[3].split(',')),st,R,off); out.append('lam %.4f: %+.5f (slack %.5f, delta %.2f)'%(lam,v,lam*r2,np.linalg.norm(tj(c)[0]-gc)))
    print(kind,tau,' | '.join(out),flush=True)
