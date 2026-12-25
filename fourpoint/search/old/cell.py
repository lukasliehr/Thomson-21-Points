"""Labelled SDP on a box cell with a quadratic penalty about a chosen centre (numerical proposals only).
usage: cell.py NAME JSON
 JSON keys: D, L, lam, center (Z|T), group (list of permutations, or "8", "T4", "T2", "1"),
            box {"i,j": [lo,hi]} applied to whole group orbits, own {"i,j": [lo,hi]} applied to that pair and its orbit under the group,
            hull (bool: make the envelope invariant under the group by taking the hull), iters
"""
from central import *
import tile, pickle
ROOT=Path.home()/'thomson21-finish.uF4MuBsW'
BASE=ROOT/'base/Thomson21-bend'
env=np.array(json.loads((BASE/'flux/live.json').read_text())['envelope'],float)/1e6
perm8=[list(map(int,p)) for p in json.loads((BASE/'bend/live.json').read_text())['permutations']]
g=lambda X:(X@X.T)[I,J]
slot={(int(a),int(b)):k for k,(a,b) in enumerate(zip(I,J))}
cp=pickle.load(open(ROOT/'num/copies.pkl','rb'))
E0=167.64162239927044; U=167.6416224
def act(p,k): a,b=int(p[I[k]]),int(p[J[k]]); return slot[min(a,b),max(a,b)]
def orbit(k,G): return sorted({act(p,k) for p in G})
def caps(hi,lo,thr=.30):
    """total degree (tangent order + radial degree) allowed for rooted features, by size of the product at the centre"""
    def fdeg(m,a,b,k): return (hi if CEN[slot[min(a,b),max(a,b)]]>thr else lo)-k
    QuickModel.fdeg=fdeg
def setup(name,s):
    global CEN
    G={'8':perm8,'1':[list(range(21))]}.get(s['group']) if isinstance(s['group'],str) else s['group']
    if G is None: G=pickle.load(open(ROOT/'num/groups.pkl','rb'))[s['group']]
    X={'Z':Z,'T':cp['T'][0]}[s['center']] if isinstance(s['center'],str) else np.array(s['center'])
    c=g(X); CEN=c
    lo,hi=env[:,0].copy(),env[:,1].copy()
    if s.get('hull'):
        for k in range(210):
            o=orbit(k,G); lo[k]=env[o,0].min(); hi[k]=env[o,1].max()
    for key,(l,h) in s.get('box',{}).items():
        for k in orbit(slot[tuple(map(int,key.split(',')))],G if not s.get('box8') else perm8):
            lo[k]=max(lo[k],l); hi[k]=min(hi[k],h)
    for key,(l,h) in s.get('own',{}).items():
        for k in orbit(slot[tuple(map(int,key.split(',')))],G): lo[k]=max(lo[k],l); hi[k]=min(hi[k],h)
    hi=np.minimum(hi,.7915)
    # exact symmetry of centres and boxes
    cc=c.copy()
    for k in range(210): cc[k]=c[orbit(k,G)].mean()
    assert np.abs(cc-c).max()<1e-6,('centre not symmetric',np.abs(cc-c).max())
    cf.centers=[Q(int(round(t*1e10)),10**10) for t in cc]
    bounds=[(Q(int(np.floor(a*1e6+1e-6)),10**6),Q(int(np.ceil(b*1e6-1e-6)),10**6)) for a,b in zip(lo,hi)]
    cfg=cf.config(name,bounds,s['lam'],s['L'],s['D']); cfg['box_products']=True
    if s.get('w'):   # per-pair weights multiply lam: list of 210
        for k,(a,b) in enumerate(pairs):
            C=Q(str(round(s['lam']*s['w'][k],9))); t=cf.centers[k]
            cfg['pair_extra'][f'{a},{b}']=[float(v) for v in (-C*t*t,2*C*t,-C)]
    if s.get('lin'): # extra linear term  -mu*(coef . t) added to the potential
        for k,(a,b) in enumerate(pairs):
            v=cfg['pair_extra'].setdefault(f'{a},{b}',[0.,0.,0.]); v[1]-=s['lin'][k]
    if s.get('pen'):  # penalty polynomials (coefficients in t) for whole orbits, see tight.py
        for key,pol in json.loads(Path(s['pen']).read_text())['poly'].items():
            for k in orbit(slot[tuple(map(int,key.split(',')))],G): cfg['pair_extra']['%d,%d'%pairs[k]]=[float(v) for v in pol]
    Path(name+'.json').write_text(json.dumps(cfg))
    compact_classes()
    if s.get('caps'): caps(*s['caps'])
    return cfg,G,cc,lo,hi
def means(f,h,lo,hi):
    x=h.x[f.rev]; mid,rad=(lo+hi)/2,(hi-lo)/2
    m1=np.array([x[f.full.eid[e]] for e in pairs]); m2=np.array([x[f.full.eid[e]+1] for e in pairs])
    return mid+rad*m1, rad*np.sqrt(np.maximum((1+m2)/2-m1**2,0))
if __name__=='__main__':
    name=sys.argv[1]; s=json.loads(sys.argv[2]) if sys.argv[2][0]=='{' else json.loads(Path(sys.argv[2]).read_text())
    cfg,G,c,lo,hi=setup(name,s); t0=time.monotonic()
    _,m=make('case',s['D'],cfg); f=Reduced(m,G); h=NT(f)
    print(name,'group',len(G),'shapes',f.n,h.ng,len(f.b),len(f.local),'build %.0f'%(time.monotonic()-t0),flush=True)
    best=-1e30; r2q=s.get('r2')
    for i in range(s.get('iters',70)):
        if Path(name+'.stop').exists(): break
        try: h.iter()
        except (ValueError,np.linalg.LinAlgError) as e: print('stop',str(e)); break
        pp,dd,gap,r1,r2=h.cost()
        if i%4==3 or i>30: print('%d %.0f pp %.7f dd %.7f gap %.1e %.1e %.1e'%(i+1,time.monotonic()-t0,pp-E0,dd-E0,gap,r1,r2),flush=True)
        if r2<1e-4 and dd>best: best=dd; np.save(name+'.npy',h.z); np.save(name+'x.npy',h.x)
        if r2<1e-6 and r1<1e-5 and (pp-dd<1e-6 or (pp-E0<-.0003 and pp-dd<.004*abs(pp-E0))): break
    mu,sd=means(f,h,lo,hi)
    np.savez(name+'.res.npz',best=best-E0,mean=mu,sd=sd,c=c,lo=lo,hi=hi,lam=s['lam'])
    d2=((mu-c)**2+sd**2).sum(); e=f.f0
    print('RESULT %s bound-E0 %.6f  -> radius %.4f | pseudo delta2 %.4f (mean part %.4f) pseudo energy %.6f | time %s'%(name,best-E0,np.sqrt(max(0,(U-best)/s['lam'])) if s['lam'] else 0,d2,((mu-c)**2).sum(),pp-E0+s['lam']*d2,{k:round(v) for k,v in h.tm.items()}),flush=True)
    k=np.argsort(-np.abs(mu-c))[:14]; print('largest shifts',[(int(I[i]),int(J[i]),round(float(c[i]),3),round(float(mu[i]),3),round(float(sd[i]),3)) for i in k])
