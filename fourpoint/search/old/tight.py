"""Penalty polynomials for simultaneous interval tightening.
tight.py OUT.json RUN lam grow w12-logs... : targets are the cost intervals of w12.py widened by the factor grow about the value at Z;
h_O >= 0 on the box of the orbit, h_O >= 1 outside the target interval, degree 8, smallest expectation under the pseudo-solution RUN (quad.py/qnt)"""
import sys,re; from pathlib import Path
sys.path[:0]=[str(Path(__file__).resolve().parent)]
from cell import *
from scipy.optimize import linprog
CH=np.polynomial.chebyshev
out,run,lam,grow=sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]); cfg=json.loads(Path(run+'.json').read_text()); compact_classes(); _,m=make('case',cfg['D'],cfg); f=Reduced(m,perm8); F=f.full; x=np.load(run+'x.npy')[f.rev]; c0=g(Z); T={}
for fn in sys.argv[5:]:
    for l in open(fn):
        a=re.match(r'(\d+),(\d+) x(\d+) (lo|hi) level at (-?[\d.]+)',l)
        if a: T.setdefault((int(a[1]),int(a[2])),{})[a[4]]=float(a[5])
        a=re.match(r'(\d+),(\d+) x(\d+) (lo|hi) end',l)
        if a: T.setdefault((int(a[1]),int(a[2])),{})
res={}; tot=0; rows=[]
for e,d in sorted(T.items()):
    k=slot[e]; lo,hi=map(float,m.bounds[e]); mult=len(orbit(k,perm8)); z=c0[k]; a=z-(z-d['lo'])*grow if 'lo' in d else lo; b=z+(d['hi']-z)*grow if 'hi' in d else hi
    if a<lo+.02*(hi-lo): a=lo
    if b>hi-.02*(hi-lo): b=hi
    if a==lo and b==hi: continue
    a,b=round(a,3),round(b,3); mom=np.r_[1,x[F.eid[e]:F.eid[e]+8]]; s=lambda t:(2*t-lo-hi)/(hi-lo); t=np.unique(np.r_[(lo+hi)/2-(hi-lo)/2*np.cos(np.linspace(0,np.pi,400)),np.linspace(lo,hi,800),a,b]); V=CH.chebvander(s(t),8); out_=(t<=a if a>lo else np.zeros(len(t),bool))|(t>=b if b<hi else np.zeros(len(t),bool)); tt=np.linspace(a,b,200); uni=CH.chebvander(s(tt),8).mean(0)
    rhs=np.where(out_,1+2e-4,2e-5); r=linprog(.9*mom+.1*uni,A_ub=-V,b_ub=-rhs,bounds=[(None,None)]*9,method='highs')
    if r.status: print(e,'LP failed'); continue
    val=float(r.x@mom); tot+=mult*val; pol=np.polynomial.polynomial.Polynomial([0.]); 
    p=CH.Chebyshev(r.x,domain=[lo,hi]).convert(kind=np.polynomial.Polynomial,domain=[-1,1],window=[-1,1]).coef; rows.append((mult*val,e,mult,lo,hi,a,b,float(V@r.x@np.ones(1)) if False else float((V@r.x).max()))); res['%d,%d'%e]=[-lam*float(v) for v in p]
rows.sort(reverse=True); print('expected total penalty %.3f'%tot); print([('%d,%d'%e,'x%d'%mu,'%.4f'%v,'[%.2f,%.2f]->[%.3f,%.3f]'%(lo,hi,a,b),'max %.1f'%mx) for v,e,mu,lo,hi,a,b,mx in rows])
Path(out).write_text(json.dumps(dict(lam=lam,poly=res,targets={'%d,%d'%e:[a,b,lo,hi] for v,e,mu,lo,hi,a,b,mx in rows})))
