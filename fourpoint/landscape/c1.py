# true (nonconvex) margins on cells: Z-cell {all D1>=c1}, T-cell {t(0,15)<=c1,t(0,2)<=c1}, Z'-cell {t(0,15)<=c1,t(0,2)>=c1}
from common import *
from b1 import autos
import pickle,sys,time
from scipy.optimize import minimize
E0=E(P); cp=pickle.load(open('copies.pkl','rb')); g=lambda X:(X@X.T)[I,J]
env=np.array(json.load(open(BASE+'/flux/live.json'))['envelope'],float)/1e6
T=cp['T'][0]
# T0 is adjacent to pair 0-15 (value .519) with partner 0-2
gT=g(T); assert abs(gT[slot[0,15]]-.519)<.01 and abs(gT[slot[0,2]]-.519)<.01
Zp=min((X for X in cp['Z'] if dist(X,Z)>.1),key=lambda X:dist(X,T)); gW=g(Zp)
D1=cp['O']['D1']
def fj(v):
    X=v.reshape(n,3); a=np.zeros((210,n,3)); r=np.arange(210); a[r,I]=X[J]; a[r,J]=X[I]; return a.reshape(210,63)
def tt(v): X=v.reshape(n,3); return (X@X.T)[I,J]
def eq(v): X=v.reshape(n,3); return (X*X).sum(1)-1
def eqj(v):
    X=v.reshape(n,3); a=np.zeros((n,63))
    for i in range(n): a[i,3*i:3*i+3]=2*X[i]
    return a
def run(c,lam,lo,hi,starts,budget,seed=0,w=1.):
    rng=np.random.default_rng(seed); res=[]; t0=time.time()
    f=lambda v: E(v.reshape(n,3))-E0-lam*(w*(tt(v)-c)**2).sum()
    gr=lambda v: Egrad(v.reshape(n,3))[1].ravel()-2*lam*(w*(tt(v)-c))@fj(v)
    act=np.where((lo>-.99)|(hi<.6))[0]
    cons=[dict(type='eq',fun=eq,jac=eqj),dict(type='ineq',fun=lambda v:(tt(v)-lo)[act],jac=lambda v:fj(v)[act]),dict(type='ineq',fun=lambda v:(hi-tt(v))[act],jac=lambda v:-fj(v)[act])]
    while time.time()-t0<budget:
        S=starts[rng.integers(len(starts))]
        d=rng.normal(size=(n,3)); d*=rng.uniform(.02,.45)/np.linalg.norm(d); X0=S+d; X0/=np.linalg.norm(X0,axis=1)[:,None]
        try: r=minimize(f,X0.ravel(),jac=gr,constraints=cons,method='SLSQP',options=dict(maxiter=150,ftol=1e-11))
        except Exception: continue
        X=r.x.reshape(n,3); X=X/np.linalg.norm(X,axis=1)[:,None]; t=g(X)
        if (t>lo-2e-6).all() and (t<hi+2e-6).all(): res.append((f(X.ravel()),X))
    res.sort(key=lambda r:r[0]); return res
if __name__=='__main__':
    kind,c1,lam=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]); bud=float(sys.argv[4]) if len(sys.argv)>4 else 45
    lo,hi=env[:,0].copy(),np.minimum(env[:,1],.7915); a,b=slot[0,15],slot[0,2]
    if kind=='Z': lo[D1]=np.maximum(lo[D1],c1); c,rs,st=gZ,[.6462,.79,.92],[Z,Z,T,P]
    if kind=='T': hi[a]=min(hi[a],c1); hi[b]=min(hi[b],c1); c,rs,st=gT,[.3962,.528,.6462],[T,T,Z,Zp]
    if kind=='W': hi[a]=min(hi[a],c1); lo[b]=max(lo[b],c1); c,rs,st=gW,[.6462,.79,.92],[Zp,Zp,T]
    r=run(c,lam,lo,hi,st,bud); f0,X=r[0]
    print('%s c1 %.3f lam %.4f runs %d  min(E-lam d2) %.6f  margins %s | E %.6f delta %.3f d %.3f | dZ %.3f dT %.3f dW %.3f'%(kind,c1,lam,len(r),f0,['r%.3f: %.5f'%(q,f0+lam*q*q) for q in rs],E(X)-E0,np.linalg.norm(g(X)-c),dist(X,{'Z':Z,'T':T,'W':Zp}[kind]),dist(X,Z),dist(X,T),dist(X,Zp)),flush=True)
