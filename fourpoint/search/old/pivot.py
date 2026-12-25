"""Penalty polynomials for one-sided or two-sided thresholds on chosen orbits.
pivot.py OUT.json RUN lam hmax "i,j:lo:v" "i,j:hi:v" ... ["ball:r2c"]
h_O >= 0 on the box, >= 1 beyond the threshold, <= hmax, degree 8, smallest expectation under the pseudo-solution RUN.  A certificate
E + sum of the added polynomials >= U - lam proves the thresholds.  "ball:kappa" adds -kappa (t-c_Z)^2 on all pairs (then the bound to reach is U-lam-kappa r^2)."""
import sys; from pathlib import Path
sys.path[:0]=[str(Path(__file__).resolve().parent)]
from cell import *
from scipy.optimize import linprog
CH=np.polynomial.chebyshev; PL=np.polynomial.polynomial
def moments(run):
    cfg=json.loads(Path(run+'.json').read_text()); compact_classes(); _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); x=np.load(run+'x.npy'); return m,f.full,x[f.rev]
def hpoly(m,F,x,e,side,v,hmax,box=None,deg=8,mix=.15,wl=1.):
    """coefficients in t; box: interval on which the polynomial is used (the pseudo-solution may live on a larger one)"""
    k=slot[e]; l0,h0=map(float,m.bounds[e]); lo,hi=box or (l0,h0); mom0=np.r_[1,x[F.eid[e]:F.eid[e]+8]]; t=np.unique(np.r_[(lo+hi)/2-(hi-lo)/2*np.cos(np.linspace(0,np.pi,500)),np.linspace(lo,hi,700),v]); s=lambda u:(2*u-lo-hi)/(hi-lo); V=CH.chebvander(s(t),deg); bad=t<=v+1e-12 if side=='lo' else t>=v-1e-12
    # moments of T_a in the new variable from those in the old one
    xs=np.cos((np.arange(deg+1)+.5)*np.pi/(deg+1)); T0=CH.chebvander(xs,deg); T1=CH.chebvander(s((l0+h0)/2+(h0-l0)/2*xs),deg); mom=(np.linalg.solve(T0,T1)).T@mom0
    g_=t[~bad]; c=float(g(Z)[k]); wt=np.exp(-((g_-c)/.06)**2/2); uni=(CH.chebvander(s(g_),deg)*wt[:,None]).sum(0)/wt.sum()
    r=linprog((1-mix)*mom+mix*uni,A_ub=np.vstack((-V,V)),b_ub=np.r_[-np.where(bad,1+1e-4,1e-5),np.full(len(t),hmax)],bounds=[(None,None)]*(deg+1),method='highs')
    if r.status: raise SystemExit('LP failed for %s'%(e,))
    p=CH.Chebyshev(r.x,domain=[lo,hi]).convert(kind=np.polynomial.Polynomial,domain=[-1,1],window=[-1,1]).coef; return p,float(r.x@mom),float(uni@r.x)
if __name__=='__main__':
    out,run,lam,hmax=sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]); m,F,x=moments(run); poly={}; tot=0; tg=[]
    for a in sys.argv[5:]:
        if a.startswith('ball:'): continue
        e,side,v=a.split(':'); e=tuple(map(int,e.split(','))); p,val,u=hpoly(m,F,x,e,side,float(v),hmax); M=len(orbit(slot[e],perm8)); tot+=M*val; key='%d,%d'%e; q=-lam*p; poly[key]=list(map(float,PL.polyadd(poly[key],q) if key in poly else q)); tg.append([key,side,float(v)]); print(a,'x%d expectation %.4f, under a narrow distribution %.4f'%(M,M*val,M*u))
    kap=0.
    for a in sys.argv[5:]:
        if a.startswith('ball:'):
            kap=float(a[5:]); c=g(Z); seen=set()
            for k in range(210):
                o=orbit(k,perm8)
                if o[0] in seen: continue
                seen.add(o[0]); cc=round(float(c[o].mean()),10); key=next((q for q in poly if slot[tuple(map(int,q.split(',')))] in o),'%d,%d'%pairs[o[0]]); q=np.array([-kap*cc*cc,2*kap*cc,-kap]); poly[key]=list(map(float,PL.polyadd(poly.get(key,[0.]),q)))
    Path(out).write_text(json.dumps(dict(lam=lam,ball=kap,poly=poly,targets=tg))); print('total expectation %.4f'%tot)
