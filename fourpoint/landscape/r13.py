# room for certificates in each pattern family when all near relabelled copies of the certified balls are used:
#   max over lam_Z, lam_c >= 0 of min over the family of E - U - sum lam (delta_c^2 - r_c^2), by alternating minimisation and an LP on sampled configurations (exploration)
from w8 import *
import pickle as pk
from scipy.optimize import linprog
fam=sys.argv[1]; bud=float(sys.argv[2]); RT=float(sys.argv[3]); RZ=float(sys.argv[4]); l,h=lo.copy(),hi.copy(); s=lambda a,b:slot[a,b]; op={(6,7):(8,17),(6,20):(10,17),(7,16):(11,17),(16,20):(17,19)}; q0,q2,q3=fam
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
sw=pk.load(open('swaps.pkl','rb'))['sw']; mul=lambda a,b:tuple(a[b[i]] for i in range(21)); W={tuple(range(21))}
for _ in range(2): W|={mul(w,x) for w in list(W) for x in sw}
T0=cp['T'][0]; T_={}
for w in W:
    for p in perms:
        q=mul(w,tuple(map(int,p))); T_[g(T0[list(q)]).round(6).tobytes()]=q
cent=[('Z',w,g(Z[list(w)]),RZ) for w in W]+[('T',q,g(T0[list(q)]),RT) for q in T_.values()]
Kf=np.load('floor.npz')['K']; WC={}
if len(sys.argv)>5:
    ry=float(sys.argv[5])
    for nm,dr in (('e1',(1,0,0)),('-e1',(-1,0,0)),('e2',(0,1,0)),('-e2',(0,-1,0)),('e3',(0,0,1)),('-e3',(0,0,-1)),('e2e3',(0,.7071,.7071)),('e2-e3',(0,.7071,-.7071)),('-e2e3',(0,-.7071,.7071)),('-e2-e3',(0,-.7071,-.7071)))+tuple(('%+de1%+d%s'%(i,j,n_),tuple(np.array([.7071*i]+([.7071*j,0] if n_=='e2' else [0,.7071*j])))) for i in (1,-1) for j in (1,-1) for n_ in ('e2','e3')):
        y_=np.array(dr)*ry; e_,v_=floor(y_,(mono(y_)@Kf)[0]); cent.append((nm,None,g(chart(np.r_[y_,v_])[0]),RT))
cent=[c for c in cent if np.linalg.norm(c[2]-gZ)<2.3 and (np.maximum(l-c[2],0)+np.maximum(c[2]-h,0)).max()<.25]; print(fam,'centres considered',len(cent),flush=True)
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
print(fam,'extra' if len(sys.argv)>5 else '','rZ %.2f rT %.2f'%(RZ,RT),'LP value %.5f'%r.x[-1],'last verified %.5f'%best[0],[(c[0],'d(g)=%.2f'%np.linalg.norm(c[2]-gZ),round(float(v),4)) for c,v in zip(cent,r.x[:-1]) if v>1e-5],'samples',len(pts),flush=True)
