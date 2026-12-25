# minimum energy in the full box D (no relabelling reduction) outside a tube around the valley system (exploration)
from w1 import *
def fitwide():
    """floor of the valley on a wider soft region: samples, smooth fit by local interpolation (nearest sample + Newton)"""
Zs=[coords(X) for X in cp['Z'] if dist(X,Z)>.1]; Ts=[coords(X) for X in cp['T'][:4]]
def stiffdev(c):
    """stiff energy above the floor at the same y: E(c)-min_v E(y,v), and the floor energy"""
    e0,v0=floor(c[:3],c[3:]); return EG(c)[0]-e0,e0,np.linalg.norm(c[3:]-v0)
def run(kind,val,bud,seed=0,l=lo,h=hi):
    rng=np.random.default_rng(seed); act=np.where((l>-.99)|(h<.7))[0]; res=[]; t0=time.time(); H0=np.diag(wh[3:])
    cons=[dict(type='ineq',fun=lambda c:(tj(c)[0]-l)[act],jac=lambda c:tj(c)[1][act]),dict(type='ineq',fun=lambda c:(h-tj(c)[0])[act],jac=lambda c:-tj(c)[1][act])]
    if kind=='soft': cons.append(dict(type='ineq',fun=lambda c:np.array([c[:3]@c[:3]-val**2]),jac=lambda c:np.r_[2*c[:3],np.zeros(36)][None]))
    if kind=='delta': cons.append(dict(type='ineq',fun=lambda c:np.array([((tj(c)[0]-gZ)**2).sum()-val**2]),jac=lambda c:(2*(tj(c)[0]-gZ)@tj(c)[1])[None]))
    st=[np.zeros(39)]+Zs+Ts
    while time.time()-t0<bud:
        c0=st[rng.integers(len(st))]+rng.normal(size=39)*rng.uniform(0,.12)*(1/np.sqrt(np.maximum(wh,.06))/2)
        try: r=minimize(lambda c:tuple(100*x for x in EG(c)),c0,jac=True,constraints=cons,method='SLSQP',options=dict(maxiter=200,ftol=1e-9))
        except Exception: continue
        t=tj(r.x)[0]
        if (t>l-1e-5).all() and (t<h+1e-5).all() and all(k['fun'](r.x).min()>-1e-5 for k in cons): res.append((EG(r.x)[0],r.x))
    res.sort(key=lambda a:a[0]); return res
if __name__=='__main__':
    kind=sys.argv[1]; out=[]
    for v in map(float,sys.argv[2].split(',')):
        r=run(kind,v,45/len(sys.argv[2].split(',')))
        if r: c=r[0][1]; s=stiffdev(c); out.append('%s>=%.2f: E %.5f (|y| %.2f |v| %.2f, stiff excess %.5f)'%(kind,v,r[0][0],np.linalg.norm(c[:3]),np.linalg.norm(c[3:]),s[0]))
        else: out.append('%s>=%.2f: none'%(kind,v))
    print(' | '.join(out),flush=True)
