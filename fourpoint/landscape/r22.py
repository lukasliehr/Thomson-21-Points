# room for certificates in each pattern family when all near relabelled copies of the certified balls are used:
#   max over lam_Z, lam_c >= 0 of min over the family of E - U - sum lam (delta_c^2 - r_c^2), by alternating minimisation and an LP on sampled configurations (exploration)
from w8 import *
import pickle as pk
from scipy.optimize import linprog
fam=sys.argv[1]; BOXS=' '.join(sys.argv[5:]); bud=float(sys.argv[2]); RT=.6195; RZ=.6462; l,h=lo.copy(),hi.copy(); s=lambda a,b:slot[a,b]; op={(6,7):(8,17),(6,20):(10,17),(7,16):(11,17),(16,20):(17,19)}; q0,q2,q3=fam
def quad(e,c):
    k,o=s(*e),s(*op[e])
    if c=='R': l[k]=.44; h[o]=.44
    if c=='N': h[k]=.44; h[o]=.44
    if c=='r': l[k]=.44; h[o]=.5
    if c=='L': h[k]=.44
    if c=='S': h[k]=.44; l[o]=.44
    if c=='X': l[k]=l[o]=.44; h[k]=h[o]=.5
f_='r' if 'r' in (q2,q3) else 'R'; quad((6,7),f_); quad((6,20),f_); quad((7,16),q2); quad((16,20),q3)
if q0=='N': h[s(0,2)]=h[s(1,5)]=.44
if q0=='1': l[s(1,5)]=.44; h[s(0,2)]=.44
if q0=='0': l[s(0,2)]=.44; h[s(1,5)]=.44
if __import__('os').environ.get('HULL'):      # hull of the box and its image under the automorphism of the contact graph 1RS
    p_=[3,12,4,0,2,5,19,14,16,10,9,18,1,15,7,13,8,20,11,6,17]; q_=[slot[tuple(sorted((p_[I[k]],p_[J[k]])))] for k in range(210)]; l,h=np.minimum(l,l[q_]),np.maximum(h,h[q_])
import re
for c_ in [c_ for c_ in sys.argv[5:] if ':' in c_]:      # box restrictions a,b:lo:hi
    m_=re.match(r'(\d+),(\d+):(-?[\d.]+):(-?[\d.]+)',c_); k_=s(int(m_[1]),int(m_[2])); l[k_]=max(l[k_],float(m_[3])); h[k_]=min(h[k_],float(m_[4]))
sys.argv=[c_ for c_ in sys.argv if ':' not in c_]
import json
R0='/home/lukas/thomson21-finish.uF4MuBsW/tball/'; PP=json.load(open(R0+'perms.json')); cent=[]
for table,fn,rad in (('Z','bridge/saddle.txt',.6462),('T','push/stationary/second.txt',.6195),('W1','push/stationary/W1.txt',.593),('W2','push/stationary/W2.txt',.567),('V1','push/stationary/V1.txt',.50),('V2','push/stationary/V2.txt',.557),('V3','push/stationary/V3.txt',.592),('V4','push/stationary/V4.txt',.578),('V5','push/stationary/V5.txt',.578),('V6','push/stationary/V6.txt',.592)):
    X_=np.loadtxt(R0+fn); X_/=np.linalg.norm(X_,axis=1)[:,None]; L_=[]
    for w in PP:
        g_=g(X_[w]); v=(np.maximum(l-g_,0)+np.maximum(g_-h,0)).sum()
        if not any(np.linalg.norm(g_-o[2])<1e-7 for o in L_): L_.append((v,w,g_))
    L_.sort(key=lambda o:(round(float(o[0]),6),o[1])); cent+=[(table+'#%d'%k_,o[1],o[2],rad) for k_,o in enumerate(L_) if o[0]<.35]
st=[np.zeros(39)]+[coords(X)*q for X in cp['T'][:4] for q in (.5,1.)]; act=np.where((l>-.99)|(h<.7))[0]
CUT=[c_ for c_ in sys.argv[5:]]      # linear cuts "a,b-c,d>=v"
def lin(c_):
    import re
    m_=re.match(r'(\d+),(\d+)-(\d+),(\d+)>=(-?[\d.]+)',c_); return s(int(m_[1]),int(m_[2])),s(int(m_[3]),int(m_[4])),float(m_[5])
CUT=[lin(c_) for c_ in CUT]
cons=[dict(type='ineq',fun=lambda c:np.array([tj(c)[0][a_]-tj(c)[0][b_]-v_ for a_,b_,v_ in CUT]),jac=lambda c:np.array([tj(c)[1][a_]-tj(c)[1][b_] for a_,b_,v_ in CUT]))] if CUT else []
cons+=[dict(type='ineq',fun=lambda c:(tj(c)[0]-l)[act],jac=lambda c:tj(c)[1][act]),dict(type='ineq',fun=lambda c:(h-tj(c)[0])[act],jac=lambda c:-tj(c)[1][act])]
GRP=[perms[int(q)] for q in __import__('os').environ.get('GRP','0').split(',')]; ac_=lambda p,g_:np.array([g_[slot[tuple(sorted((int(p[I[k]]),int(p[J[k]]))))]] for k in range(210)])
IM=[[ac_(p,c[2]) for p in GRP] for c in cent]; GC=np.array([np.mean(q,0) for q in IM]); R2=np.array([c[3]**2-np.mean([((x-m_)**2).sum() for x in q]) for c,q,m_ in zip(cent,IM,GC)]); rng=np.random.default_rng(0); pts=[]; lam=np.zeros(len(cent)); lam[0]=.004; t0=time.time(); best=None
def feats(t): return ((t-GC)**2).sum(1)-R2
while time.time()-t0<bud:
    def f(c): e,g_=EG(c); t,Jt=tj(c); D=t-GC; return 100*(e-U0-lam@((D**2).sum(1)-R2)),100*(g_-2*(lam@D)@Jt)
    loc=[]
    for q in range(4):
        c0=(pts[rng.integers(len(pts))][2] if pts and rng.random()<.5 else st[rng.integers(len(st))])+rng.normal(size=39)*rng.uniform(0,.1)*(1/np.sqrt(np.maximum(wh,.06))/2)
        try: r=minimize(f,c0,jac=True,constraints=cons,method='SLSQP',options=dict(maxiter=120,ftol=1e-8))
        except Exception: continue
        t=tj(r.x)[0]
        if (t>l-1e-5).all() and (t<h+1e-5).all() and all(t[a_]-t[b_]>v_-1e-5 for a_,b_,v_ in CUT): pts.append((EG(r.x)[0]-U0,feats(t),r.x)); loc.append(r.fun/100)
    if len(pts)<3: continue
    # LP: max v with E_i - lam.F_i >= v, 0<=lam<=.03
    A=np.array([np.r_[p[1],1.] for p in pts]); b=np.array([p[0] for p in pts]); r=linprog(np.r_[np.zeros(len(cent)),-1.],A_ub=A,b_ub=b,bounds=[(0,.03)]*len(cent)+[(None,.02)],method='highs')
    if loc and (best is None or min(loc)>best[0]): best=(min(loc),lam.copy())
    lam=.5*lam+.5*r.x[:-1]
print(fam,BOXS,'LP value %.5f'%r.x[-1],'last verified %.5f'%best[0],[(c[0],'d(g)=%.2f'%np.linalg.norm(c[2]-gZ),round(float(v),4)) for c,v in zip(cent,r.x[:-1]) if v>1e-5],'samples',len(pts),flush=True)

lam_=r.x[:-1]; val=np.array([p[0]-lam_@p[1] for p in pts]); o=np.argsort(val); shown=[]
for q in o:
    c=pts[q][2]; t=tj(c)[0]
    if any(np.linalg.norm(t-w_)<.15 for w_ in shown): continue
    shown.append(t); d_=[(cent[k_][0],round(float(np.linalg.norm(t-cent[k_][2])),2)) for k_ in np.argsort([np.linalg.norm(t-x_[2])-x_[3] for x_ in cent])[:4]]
    print('   active: value %.5f E-U %.5f'%(val[q],pts[q][0]),'y',np.round(c[:3],2),d_,{str(e):round(float(t[s(*e)]),2) for e in ((0,2),(1,5),(1,14),(5,12),(0,15),(2,13),(6,7),(6,20),(7,16),(16,20),(8,17),(10,17),(11,17),(17,19),(8,14),(10,12),(12,19),(11,14))})
    if len(shown)>=4: break
