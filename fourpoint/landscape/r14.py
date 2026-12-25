# room for certificates in each pattern family when all near relabelled copies of the certified balls are used:
#   max over lam_Z, lam_c >= 0 of min over the family of E - U - sum lam (delta_c^2 - r_c^2), by alternating minimisation and an LP on sampled configurations (exploration)
from w8 import *
import pickle as pk
from scipy.optimize import linprog
fam=sys.argv[1]; bud=float(sys.argv[2]); RT=.6195; RZ=.6462; l,h=lo.copy(),hi.copy(); s=lambda a,b:slot[a,b]; op={(6,7):(8,17),(6,20):(10,17),(7,16):(11,17),(16,20):(17,19)}; q0,q2,q3=fam
def quad(e,c):
    k,o=s(*e),s(*op[e])
    if c=='R': l[k]=.44; h[o]=.44
    if c=='N': h[k]=.44; h[o]=.44
    if c=='r': l[k]=.44; h[o]=.5
    if c=='S': h[k]=.44; l[o]=.44
    if c=='X': l[k]=l[o]=.44; h[k]=h[o]=.5
f_='r' if 'r' in (q2,q3) else 'R'; quad((6,7),f_); quad((6,20),f_); quad((7,16),q2); quad((16,20),q3)
if q0=='N': h[s(0,2)]=h[s(1,5)]=.44
if q0=='1': l[s(1,5)]=.44; h[s(0,2)]=.44
if q0=='0': l[s(0,2)]=.44; h[s(1,5)]=.44
import json
R0='/home/lukas/thomson21-finish.uF4MuBsW/tball/'; PP=json.load(open(R0+'perms.json')); cent=[]
for table,fn,rad in (('Z','bridge/saddle.txt',.6462),('T','push/stationary/second.txt',.6195),('W1','push/stationary/W1.txt',float(sys.argv[3])),('W2','push/stationary/W2.txt',float(sys.argv[4]))):
    X_=np.loadtxt(R0+fn); X_/=np.linalg.norm(X_,axis=1)[:,None]; L_=[]
    for w in PP:
        g_=g(X_[w]); v=(np.maximum(l-g_,0)+np.maximum(g_-h,0)).sum()
        if not any(np.linalg.norm(g_-o[2])<1e-7 for o in L_): L_.append((v,w,g_))
    L_.sort(key=lambda o:(round(float(o[0]),6),o[1])); cent+=[(table+'#%d'%k_,o[1],o[2],rad) for k_,o in enumerate(L_) if o[0]<.45]
st=[np.zeros(39)]+[coords(X)*q for X in cp['T'][:4] for q in (.5,1.)]; act=np.where((l>-.99)|(h<.7))[0]
cons=[dict(type='ineq',fun=lambda c:(tj(c)[0]-l)[act],jac=lambda c:tj(c)[1][act]),dict(type='ineq',fun=lambda c:(h-tj(c)[0])[act],jac=lambda c:-tj(c)[1][act])]
GC=np.array([c[2] for c in cent]); R2=np.array([c[3]**2 for c in cent]); rng=np.random.default_rng(0); pts=[]; lam=np.zeros(len(cent)); lam[0]=.004; t0=time.time(); best=None
def feats(t): return ((t-GC)**2).sum(1)-R2
while time.time()-t0<bud:
    def f(c): e,g_=EG(c); t,Jt=tj(c); D=t-GC; return 100*(e-U0-lam@((D**2).sum(1)-R2)),100*(g_-2*(lam@D)@Jt)
    loc=[]
    for q in range(4):
        c0=(pts[rng.integers(len(pts))][2] if pts and rng.random()<.5 else st[rng.integers(len(st))])+rng.normal(size=39)*rng.uniform(0,.1)*(1/np.sqrt(np.maximum(wh,.06))/2)
        try: r=minimize(f,c0,jac=True,constraints=cons,method='SLSQP',options=dict(maxiter=120,ftol=1e-8))
        except Exception: continue
        t=tj(r.x)[0]
        if (t>l-1e-5).all() and (t<h+1e-5).all(): pts.append((EG(r.x)[0]-U0,feats(t),r.x)); loc.append(r.fun/100)
    if len(pts)<3: continue
    # LP: max v with E_i - lam.F_i >= v, 0<=lam<=.03
    A=np.array([np.r_[p[1],1.] for p in pts]); b=np.array([p[0] for p in pts]); r=linprog(np.r_[np.zeros(len(cent)),-1.],A_ub=A,b_ub=b,bounds=[(0,.03)]*len(cent)+[(None,.02)],method='highs')
    if loc and (best is None or min(loc)>best[0]): best=(min(loc),lam.copy())
    lam=.5*lam+.5*r.x[:-1]
print(fam,'LP value %.5f'%r.x[-1],'last verified %.5f'%best[0],[(c[0],'d(g)=%.2f'%np.linalg.norm(c[2]-gZ),round(float(v),4)) for c,v in zip(cent,r.x[:-1]) if v>1e-5],'samples',len(pts),flush=True)
