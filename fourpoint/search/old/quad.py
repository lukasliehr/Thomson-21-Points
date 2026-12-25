"""Four-point moment blocks for clusters {i,j,k,l} in the symmetric labelled SDP (numerical proposals only).
Moments of degree <= 2h in the six products; pure and three-point moments are the variables of the old model, genuinely four-point ones are new local variables."""
from cell import *
from functools import lru_cache
from angles import cyc,H as HE
ED=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; TR4=[(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
@lru_cache(None)
def mono(d,v=6):
    if v==0: return [()]
    return sorted((e for e in _gen(d,v)),key=lambda e:(sum(e),e))
def _gen(d,v):
    if v==1:
        for a in range(d+1): yield (a,)
        return
    for a in range(d+1):
        for r in _gen(d-a,v-1): yield (a,)+r
def pmul(p,q):
    out=defaultdict(float)
    for a,x in p.items():
        for b,y in q.items():
            T=[((),x*y)]
            for u,v in zip(a,b):
                if u and v: T=[(e+(abs(u-v),),c/2) for e,c in T]+[(e+(u+v,),c/2) for e,c in T]
                else: T=[(e+(u+v,),c) for e,c in T]
            for e,c in T: out[e]+=c
    return out
def padd(*ps):
    out=defaultdict(float)
    for c,p in ps:
        for e,v in p.items(): out[e]+=c*v
    return out
O6=(0,)*6; nrm=lambda e:np.sqrt(2.)**sum(v>0 for v in e)
@lru_cache(None)
def genrows(h,w):
    """sparse rows (svec of basis^2 * weight) over the generic monomials of degree <= 2h; w=None or an edge index for 1-s_e^2"""
    B=mono(h if w is None else h-1); M={e:i for i,e in enumerate(mono(2*h))}; ri=[];ci=[];da=[]; r=0
    W={O6:1.} if w is None else {O6:.5,tuple(2 if q==w else 0 for q in range(6)):-.5}
    for a in range(len(B)):
        for b in range(a+1):
            p=pmul({B[a]:nrm(B[a])*nrm(B[b])*(1. if a==b else np.sqrt(2.))},{B[b]:1.})
            if w is not None: p=pmul(p,W)
            for e,c in p.items(): ri.append(r);ci.append(M[e]);da.append(c)
            r+=1
    return sp.csr_matrix((da,(ri,ci)),shape=(r,len(M))),len(B)
def weighted(h,W,deg):
    """same for a box-dependent polynomial weight W of degree deg"""
    k=(2*h-deg)//2; B=mono(k); M={e:i for i,e in enumerate(mono(2*h))}; ri=[];ci=[];da=[]; r=0; sc=1/sum(abs(v) for v in W.values())
    for a in range(len(B)):
        for b in range(a+1):
            p=pmul(pmul({B[a]:sc*nrm(B[a])*nrm(B[b])*(1. if a==b else np.sqrt(2.))},{B[b]:1.}),W)
            for e,c in p.items(): ri.append(r);ci.append(M[e]);da.append(c)
            r+=1
    return sp.csr_matrix((da,(ri,ci)),shape=(r,len(M))),len(B)
def prods(m,vs):
    """the six products as polynomials in the scaled variables; vs sorted vertices"""
    out=[]
    for q,(a,b) in enumerate(ED):
        lo,hi=map(float,m.bounds[(vs[a],vs[b])]); out.append({O6:(lo+hi)/2,tuple(1 if z==q else 0 for z in range(6)):(hi-lo)/2})
    return out
def det4(t):
    one={O6:1.}; G=[[one if a==b else t[ED.index((min(a,b),max(a,b)))] for b in range(4)] for a in range(4)]
    def det(M):
        if len(M)==1: return M[0][0]
        return padd(*[((-1)**c,pmul(M[0][c],det([r[:c]+r[c+1:] for r in M[1:]]))) for c in range(len(M))])
    return det(G),lambda T:det([[G[a][b] for b in T] for a in T])
def hyppoly(hyp,vs,t):
    """hypothesis polynomial {name, terms [[c,[[i,j],..]],..]} in the scaled products of the cluster"""
    P={}
    for c,prs in hyp['terms']:
        M={O6:float(__import__('fractions').Fraction(str(c)))}
        for i,j in prs: M=pmul(M,t[ED.index(tuple(sorted((vs.index(i),vs.index(j)))))])
        P=padd((1,P),(1,M))
    return P
def addquads(f,m,clusters,h,orient=None,verbose=True,equal='mult',hyps=()):
    """clusters: list of sorted 4-tuples; orient: dict cluster -> (i,j,k,l) with k,l on opposite sides of the edge ij"""
    idx={t:ids for kind,t,ids in f.full.local if kind=='gram'}; mixed=[e for e in m.exps if sum(v>0 for v in e)>1]; pos={e:i for i,e in enumerate(mixed)}; MM=mono(2*h); base=len(f.b); n=f.n; off=base; blocksA=[f.A]; bs=[f.b]; need=set(); newn=0; todo=[]; todoR=[]; big=0.; start=time.time()
    assert 2*h<=m.D
    for vs in clusters:
        t=prods(m,vs); dt,minor=det4(t); lab=[]; new={}   # variable of each generic monomial
        for e in MM:
            nz=[q for q in range(6) if e[q]]
            if not nz: lab.append(('c',0)); continue
            if len(nz)==1: a,b=ED[nz[0]]; lab.append(('v',f.rev[f.full.eid[(vs[a],vs[b])]+e[nz[0]]-1])); continue
            T=[T for T in TR4 if all(set(ED[q])<=set(T) for q in nz)]
            if T: T=T[0]; tr=tuple(vs[a] for a in T); pr=[(T[0],T[1]),(T[0],T[2]),(T[1],T[2])]; ex=tuple(e[ED.index(p)] for p in pr); lab.append(('v',f.rev[idx[tr][pos[ex]]])); continue
            new[e]=len(new); lab.append(('n',new[e]))
        loc=list(new); nl=len(loc); El=None
        if equal=='mult':   # keep the relations as explicit equality constraints
            K={e:i for i,e in enumerate(MM)}; R=np.zeros((len(mono(2*h-4)),len(MM)))
            for r,e in enumerate(mono(2*h-4)):
                for e2,c in pmul(dt,{e:nrm(e)}).items(): R[r,K[e2]]+=c
            R/=np.linalg.norm(R,axis=1)[:,None]; todoR.append((vs,R,lab))
        elif equal:   # eliminate one new moment per multiple of the vanishing determinant
            rel=[]
            for e in mono(2*h-4): rel.append(pmul(dt,{e:nrm(e)}))
            K={e:i for i,e in enumerate(MM)}; R=np.zeros((len(rel),len(MM)))
            for r,p in enumerate(rel):
                for e,c in p.items(): R[r,K[e]]+=c
            cols=np.array([K[e] for e in loc]); sc=np.array([nrm(e) for e in loc]); _,_,pv=__import__('scipy.linalg',fromlist=['qr']).qr(R[:,cols]/sc,pivoting=True,mode='economic'); pv=pv[:len(rel)]; pc=cols[pv]; rest=np.setdiff1d(np.arange(len(MM)),pc); X=-np.linalg.solve(R[:,pc],R[:,rest]); El=(pc,rest,X); big=max(big,np.abs(X).max())
        # map: generic monomial moments = Cst + Q * (variables)
        ri=[];ci=[];da=[];cst=np.zeros(len(MM)); priv=[i for i in range(nl)] if El is None else [i for i in range(nl) if i not in set(pv.tolist())]; pid={i:n+newn+q for q,i in enumerate(priv)}
        def put(r,i,c):
            k,v=lab[i]
            if k=='c': cst[r]+=c
            elif k=='v': ri.append(r);ci.append(v);da.append(c);need.add(v)
            else: ri.append(r);ci.append(pid[v]);da.append(c)
        skip=set() if El is None else set(El[0].tolist())
        for i in range(len(MM)):
            if i not in skip: put(i,i,1.)
        if El is not None:
            for r,i in enumerate(El[0]):
                for q,c in zip(El[1],El[2][r]):
                    if abs(c)>1e-13: put(i,q,c)
        if equal=='mult': todoR[-1]=todoR[-1]+(pid,)
        newn+=len(priv); todo.append((vs,t,minor,ri,ci,da,cst))
    N=n+newn; f.A=sp.csr_matrix((f.A.data,f.A.indices,f.A.indptr),shape=(f.A.shape[0],N)); blocksA=[f.A]; f.c=np.r_[f.c,np.zeros(newn)]; info=[]
    for vs,t,minor,ri,ci,da,cst in todo:
        Mp=sp.csr_matrix((da,(ri,ci)),shape=(len(MM),N)); gens=[genrows(h,None)]+[genrows(h,q) for q in range(6)]+[weighted(h,minor(T),3) for T in TR4]
        if orient and vs in orient and 2*h>=4:
            i,j,k,l=[vs.index(v) for v in orient[vs]]; g_=lambda a,b:t[ED.index((min(a,b),max(a,b)))]; P=lambda a,b:padd((1,g_(a,b)),(-1,pmul(g_(i,a),g_(i,b)))); w=padd((1,pmul(P(k,j),P(l,j))),(-1,pmul(padd((1,{O6:1.}),(-1,pmul(g_(i,j),g_(i,j)))),P(k,l)))); gens.append(weighted(h,w,4))
        kinds=['one']+[['box',q] for q in range(6)]+[['minor',list(T)] for T in TR4]+(['orient'] if len(gens)>11 else [])
        for q,hy in enumerate(hyps):
            used={v for _,prs in hy['terms'] for e in prs for v in e}
            if used<=set(vs): W=hyppoly(hy,vs,t); d_=max(len(prs) for _,prs in hy['terms']); gens.append(weighted(h,W,d_)); kinds.append(['hyp',q])
        key=('clus',vs); lst=[]
        for (G,sz),kd in zip(gens,kinds):
            blocksA.append((G@Mp).tocsr()); bs.append(G@cst); lst.append(dict(kind='clus',n=sz,off=off,w=kd)); ln=sz*(sz+1)//2; f.ps.append((sz,slice(off,off+ln))); f.nu+=sz; ids=(off+np.arange(ln))[None]; f.groups[sz]=np.vstack([f.groups[sz],ids]) if sz in f.groups else ids; off+=ln
        f.by[key]=lst; f.local.append((key[0],vs,None)); info.append((vs,lst))
    f.core=np.unique(np.r_[f.core,np.array(sorted(need),dtype=int)]); f.n=N; f.coreid=np.full(N,-1,dtype=int); f.coreid[f.core]=np.arange(len(f.core)); f.A=sp.vstack(blocksA,format='csr'); f.A.sum_duplicates(); f.A.eliminate_zeros(); f.A.sort_indices(); f.b=np.concatenate(bs); assert off==len(f.b)
    f.quads=info; f.eqs=getattr(f,'eqs',{})
    for vs,R,lab,pid in todoR:
        k=[i for i,(a,_) in enumerate(lab) if a!='c']; f.eqs['clus',vs]=(R[:,k],np.array([lab[i][1] if lab[i][0]=='v' else pid[lab[i][1]] for i in k]),R[:,[i for i,(a,_) in enumerate(lab) if a=='c']].sum(1))
    if verbose: print('clusters',len(clusters),'half degree',h,'new moments',newn,'core',len(f.core),'rows',len(f.b),'largest elimination coefficient %.1f'%big,'%.0fs'%(time.time()-start),flush=True)
def rhombi():
    HS={tuple(sorted(e)) for e in HE}; adj=lambda a,b:tuple(sorted((a,b))) in HS; tris=[t for t in combinations(range(21),3) if adj(t[0],t[1]) and adj(t[0],t[2]) and adj(t[1],t[2])]; out={}
    for a,b in combinations(tris,2):
        s=set(a)&set(b)
        if len(s)==2: vs=tuple(sorted(set(a)|set(b))); i,j=sorted(s); k=(set(a)-s).pop(); l=(set(b)-s).pop(); out[vs]=(i,j,k,l)
    seen={}; 
    for vs,o in sorted(out.items()):
        r=min(tuple(sorted(p[v] for v in vs)) for p in perm8)
        if r==vs: seen[vs]=o
    return seen
def starquads(kmax=1):
    """vertex plus three neighbours that are consecutive in its cyclic order (kmax=1) or arbitrary (kmax=9)"""
    out=set()
    for v in range(21):
        N=cyc[v]; d=len(N)
        for c in combinations(range(d),3):
            gaps=sorted([(c[1]-c[0]),(c[2]-c[1]),(d-c[2]+c[0])]); 
            if kmax==1 and gaps[:2]!=[1,1]: continue
            out.add(tuple(sorted((v,)+tuple(N[q] for q in c))))
    return sorted({min(tuple(sorted(p[x] for x in vs)) for p in perm8) for vs in out})
def solve(name,s,cfg,G,c):
    t0=time.monotonic(); _,m=make('case',s['D'],cfg); f=Reduced(m,G)
    lo=np.array([m.bounds[e][0] for e in pairs]); hi=np.array([m.bounds[e][1] for e in pairs]); R=rhombi(); cl=[]
    if 'rhombi' in s['quads']: cl+=list(R)
    if 'stars' in s['quads']: cl+=[v for v in starquads(1) if v not in cl]
    if 'allstars' in s['quads']: cl+=[v for v in starquads(9) if v not in cl]
    if s.get('only'): cl=[tuple(v) for v in s['only']]
    if s.get('scan'):   # add the worst quadruples of earlier scans: [[file, count], ...]
        for fn,cnt in s['scan']: cl+=[tuple(q) for h_,q,a_,b_ in json.load(open(fn))[:cnt] if tuple(q) not in cl]
    if s.get('extra'): cl+=[tuple(v) for v in s['extra'] if tuple(v) not in cl]
    if s.get('angles'):
        from anglerows import addangles
        r=np.load(s['sdfrom']+'.res.npz'); print('angles',addangles(f,m,G,s['angles'],r['mean'],r['sd']))
    hy=s.get('hyps',[])
    for a in hy:    # every hypothesis needs a host cluster
        used={v for _,prs in a['terms'] for e in prs for v in e}
        if not any(used<=set(v) for v in cl): raise SystemExit('no cluster contains the hypothesis '+a['name'])
    if cl: addquads(f,m,cl,s['h'],None if s.get('noorient') else R,hyps=hy)
    Path(name+'.quads').write_text(json.dumps([[list(map(int,v)) for v in cl],s.get('h',3),hy]))
    if os.environ.get('FAST','1')=='1':
        from fastnt import FNT
        h=FNT(f)
    else: h=NT(f)
    print(name,'shapes',f.n,h.ng,len(f.b),'build %.0f'%(time.monotonic()-t0),flush=True); best=-1e30
    if s.get('warm'):   # start from an interior pair of a problem with the same constraints and another objective
        w=np.load(s['warm']); h.x=w['x'].copy(); h.z=w['z'].copy(); h.s=w['s'].copy(); print('warm start: pp %.5f dd %.5f gap %.1e %.1e %.1e'%tuple(v-E0 if q<2 else v for q,v in enumerate(h.cost())),flush=True)
    if s.get('resume'):   # continue from a saved primal-dual pair of the same problem
        h.x=np.load(s['resume']+'x.npy'); h.z=np.load(s['resume']+'.npy').copy(); h.s=f.A@h.x+f.b; print('resumed: pp %.7f dd %.7f gap %.1e %.1e %.1e'%tuple(v-E0 if q<2 else v for q,v in enumerate(h.cost())),flush=True)
    for i in range(s.get('iters',70)):
        if Path(name+'.stop').exists(): break
        try: h.iter()
        except (ValueError,np.linalg.LinAlgError) as e: print('stop',str(e)); break
        pp,dd,gap,r1,r2=h.cost()
        if i%6==5 or i>34: print('%d %.0f pp %.7f dd %.7f gap %.1e %.1e %.1e'%(i+1,time.monotonic()-t0,pp-E0,dd-E0,gap,r1,r2)+(' step %.2f %.2f cg %d %.0e'%(h.last[0],h.last[1],h.cg,h.lsr) if hasattr(h,'cg') else ''),flush=True)
        if s.get('mid') and not Path(name+'.mid.npz').exists() and gap<s['mid'] and r1<1e-3: np.savez(name+'.mid.npz',x=h.x,z=h.z,s=h.s)   # starting point for related problems
        if s.get('target') is not None and r2<2e-6 and dd-E0>s['target']+s.get('spare',2e-4): 
            np.save(name+'.npy',h.z); np.save(name+'x.npy',h.x); best=dd; print('target reached'); break
        if r2<1e-4 and dd>best: best=dd; np.save(name+'.npy',h.z); np.save(name+'x.npy',h.x)
        if r2<1e-6 and r1<1e-5 and (pp-dd<1e-6 or (pp-E0<-.0003 and pp-dd<.01*abs(pp-E0))): break
    mu,sd=means(f,h,lo,hi); np.savez(name+'.res.npz',best=best-E0,mean=mu,sd=sd,c=c,lo=lo,hi=hi,lam=s['lam'])
    print('RESULT %s bound-E0 %.6f pseudo delta2 %.4f | time %s'%(name,best-E0,((mu-c)**2+sd**2).sum(),{k:round(v) for k,v in h.tm.items()}),flush=True)
if __name__=='__main__':
    name=sys.argv[1]; s=json.loads(sys.argv[2])
    if s.get('reg',2e-13): import deep; deep.refine(); deep.regularize(s.get('reg',2e-13))
    cfg,G,c,lo,hi=setup(name,s); solve(name,s,cfg,G,c)
