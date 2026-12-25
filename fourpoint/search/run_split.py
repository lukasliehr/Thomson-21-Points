"""run_split.py NAME JSON: D, h, L, cuts {"i,j":[..]} (states of triples and clusters), sub {"i,j":[..]} (pair level only), box {"i,j":[lo,hi]}, clusters (rhombi, allstars | list),
lam (about Z), pen, hyps, iters, target, warm, mid, broken [["i,j",v],..] (at least one product of these orbits is <= v), outZ r (delta_Z>=r)"""
from split import *
import snt
ROOT=Path.home()/'thomson21-finish.uF4MuBsW'; BASE=ROOT/'base/Thomson21-bend'; env=np.array(json.loads((BASE/'flux/live.json').read_text())['envelope'],float)/1e6; perm8=json.loads((BASE/'bend/live.json').read_text())['permutations']; Z=np.loadtxt(BASE/'bridge/saddle.txt'); Z/=np.linalg.norm(Z,axis=1)[:,None]; gZ=(Z@Z.T)[I,J]; key=lambda s:int(SLOT[tuple(map(int,s.split(',')))])
STAR=json.loads((Path(__file__).resolve().parent/'clusters35.json').read_text())
def orbit(k,G=perm8): return sorted({int(SLOT[p[I[k]],p[J[k]]]) for p in G})
def scanlist(q):
    """'file.json:n' : the first n quadruples of a scan (qscan.py) that are not yet among the 35 standard orbits"""
    fn,k=q.split(':'); have={min(tuple(sorted(p[a] for a in v)) for p in perm8) for w in STAR.values() for v in w}; out=[]
    for r in json.loads(Path(fn).read_text()):
        v=min(tuple(sorted(p[a] for a in r[1])) for p in perm8)
        if v not in have: have.add(v); out.append(v)
        if len(out)>=int(k): break
    return out
def make(s):
    lo,hi=env[:,0].copy(),np.minimum(env[:,1],.7915)
    for e,(a,b) in s.get('box',{}).items():
        for k in orbit(key(e)): lo[k]=max(lo[k],a); hi[k]=min(hi[k],b)
    c=gZ.copy()
    for k in range(210): c[k]=round(float(gZ[orbit(k)].mean()),10)
    ex={}; lam=s.get('lam',0.)
    if lam:
        for k in range(210):
            if min(orbit(k))==k: ex[k]=np.array([-lam*c[k]**2,2*lam*c[k],-lam])
    if s.get('pen'):
        for e,p in json.loads(Path(s['pen']).read_text())['poly'].items(): k=min(orbit(key(e))); ex[k]=np.polynomial.polynomial.polyadd(ex.get(k,[0.]),p)
    cl=[]; 
    for q in s.get('clusters',[]): cl+=scanlist(q) if isinstance(q,str) and ':' in q else [tuple(v) for v in STAR[q]] if isinstance(q,str) else [tuple(q)]
    cons=[]; sub={key(e):list(v) for e,v in s.get('sub',{}).items()}; cuts={key(e):v for e,v in s.get('cuts',{}).items()}
    if s.get('broken'):
        for e,v in s['broken']:
            o=orbit(key(e)); o0=o[0]
            if not any(abs(v-q)<1e-9 for k_,vv in list(sub.items())+list(cuts.items()) if k_ in o for q in vv): sub.setdefault(next((k_ for k_ in sub if k_ in o),key(e)),[]).append(v)
        cons.append(dict(terms=[(len(orbit(key(e))),key(e),('lo',v)) for e,v in s['broken']],ge=1.,name='broken'))
    if s.get('outZ'): cons.append(dict(terms=[(len(orbit(k)),k,[c[k]**2,-2*c[k],1.]) for k in range(210) if min(orbit(k))==k],ge=s['outZ']**2,name='outZ'))
    return Model(s.get('D',6),lo,hi,perm8,cuts,ex,cl,s.get('h',3),s.get('hyps',()),roots=s.get('roots',True),L=s.get('L',12),sub=sub,cons=cons,caps=s.get('caps'),match=s.get('match','all'))
if __name__=='__main__':
    name=sys.argv[1]; s=json.loads(sys.argv[2]); Path(name+'.spec').write_text(json.dumps(s)); m=make(s); snt.solve(name,m,s)
