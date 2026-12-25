"""State-split labelled SDP with four-point clusters, symmetric under a list of relabellings (numerical proposals only).
Every pair may have several states (subintervals of its box).  Triples and clusters carry one moment functional per combination of
states, in Chebyshev coordinates of the subintervals; the functionals of different objects are matched on their common parts."""
import sys,os,json,time,itertools
from pathlib import Path
from collections import defaultdict
import numpy as np, scipy.sparse as sp, scipy.linalg as la
CH=np.polynomial.chebyshev; S2=np.sqrt(2.); n=21; I,J=np.triu_indices(n,1); PAIRS=list(zip(I.tolist(),J.tolist())); SLOT=np.full((n,n),-1); SLOT[I,J]=SLOT[J,I]=np.arange(210); AX=((0,1),(0,2),(1,2))
def expo(d,v): return [(a,) for a in range(d+1)] if v==1 else [(a,)+r for a in range(d+1) for r in expo(d-a,v-1)]
def mono(d,v): return sorted(expo(d,v),key=lambda e:(sum(e),e))
def pmul(p,q):
    out=defaultdict(float)
    for a,x in p.items():
        for b,y in q.items():
            T=[((),x*y)]
            for u,v in zip(a,b): T=[(e+(abs(u-v),),c/2) for e,c in T]+[(e+(u+v,),c/2) for e,c in T] if u and v else [(e+(u+v,),c) for e,c in T]
            for e,c in T: out[e]+=c
    return out
def padd(*ps):
    out=defaultdict(float)
    for c,p in ps:
        for e,v in p.items(): out[e]+=c*v
    return out
nrm=lambda e:S2**sum(v>0 for v in e); _G={}
def genrows(d,v,k,w=None,skip=()):
    """svec rows of w * basis(k) basis(k)' over the monomials of degree <= d in v variables; w None, an axis (1-s^2) or a dict"""
    key=(d,v,k,w,tuple(skip)) if not isinstance(w,dict) else None
    if key in _G: return _G[key]
    B=[e for e in mono(k,v) if e not in skip]; M={e:i for i,e in enumerate(mono(d,v))}; O=(0,)*v; W={O:1.} if w is None else ({O:.5,tuple(2 if q==w else 0 for q in range(v)):-.5} if not isinstance(w,dict) else w); sc=1/sum(abs(x) for x in W.values()) if isinstance(w,dict) else 1.; ri=[];ci=[];da=[]; r=0
    for a in range(len(B)):
        for b in range(a+1):
            p=pmul({B[a]:sc*nrm(B[a])*nrm(B[b])*(1. if a==b else S2)},{B[b]:1.})
            if w is not None: p=pmul(p,W)
            for e,c in p.items(): ri.append(r);ci.append(M[e]);da.append(c)
            r+=1
    out=(sp.csr_matrix((da,(ri,ci)),shape=(r,len(M))),len(B))
    if key: _G[key]=out
    return out
def coord(slo,shi,lo,hi,D):
    p=2*D+2; xi=np.cos((np.arange(p)+.5)*np.pi/p); s=(slo+shi)/2+(shi-slo)/2*xi; t=1-s*s/2; T=CH.chebvander(xi,p-1).T*(np.where(np.arange(p)==0,1.,2.)/p)[:,None]; F=T@(s[:,None]*CH.chebvander((2*t-lo-hi)/(hi-lo),D)); Q,R=la.qr(F); W=Q.copy(); W[:,:D+1]=Q[:,:D+1]@np.linalg.inv(R[:D+1,:].T); return W
class Lin:
    """accumulates sparse affine rows"""
    def __init__(s): s.r,s.c,s.d,s.k=[],[],[],[]
    def add(s,row):  # row: dict var->coef with None -> constant
        q=len(s.k); s.k.append(row.get(None,0.))
        for v,x in row.items():
            if v is not None and x: s.r.append(q); s.c.append(v); s.d.append(x)
        return q
    def mat(s,nv): return sp.csr_matrix((s.d,(s.r,s.c)),shape=(len(s.k),nv)),np.array(s.k)
def lc(*t):
    out=defaultdict(float)
    for c,r in t:
        for v,x in r.items(): out[v]+=c*x
    return dict(out)
class Model:
    def __init__(m,D,lo,hi,G,cuts=None,extra=None,clusters=(),h=3,hyps=(),roots=True,verbose=True,L=12,sub=None,cons=(),caps=None,match='all',thin=None):
        """lo,hi: 210 bounds; G: permutations preserving them; cuts: {pair index: [inner cut points]} (extended to orbits); extra: {pair index: polynomial in t}
        sub: further cut points used for the pair functional only; cons: linear constraints on pair functionals (see _cons); L: two-point terms up to this degree"""
        t0=time.time(); m.D=D; m.d=d=D//2; m.G=[list(map(int,p)) for p in G]; m.lo,m.hi=np.array(lo,float),np.array(hi,float); m.E3=mono(D,3); m.N3=len(m.E3); m.i3={e:i for i,e in enumerate(m.E3)}; m.O3=(0,0,0)
        act=lambda p,k:int(SLOT[p[I[k]],p[J[k]]]); m.orb=np.array([min(act(p,k) for p in m.G) for k in range(210)]); cut={}
        for k,v in (cuts or {}).items(): cut[int(m.orb[k])]=[c for c in v if m.lo[k]+1e-9<c<m.hi[k]-1e-9]
        m.st=[[] for _ in range(210)]
        for k in range(210): z=[m.lo[k]]+cut.get(int(m.orb[k]),[])+[m.hi[k]]; m.st[k]=list(zip(z[:-1],z[1:]))
        m.ns=[len(s) for s in m.st]; m.L=L; m.Dm=max(D,L); m.caps=caps; m.match=match; m.thin=thin; m.drop={tuple(map(tuple,k)) for k in thin.get('drop',())} if thin else set(); m.keep=None; m.cons=list(cons); fine={}
        for k,v in (sub or {}).items(): fine[int(m.orb[k])]=sorted(v)
        m.fine={k:[(lambda z:list(zip(z[:-1],z[1:])))([l]+[c for c in fine.get(k,[]) if l+1e-9<c<u-1e-9]+[u]) for l,u in m.st[k]] for k in sorted(set(m.orb.tolist()))}
        m.nv=0; m.names=[]; m.extra=extra or {}; m.hyps=list(hyps); m.h=h
        m._pairs(); m._pieces()
        if thin and thin.get('table'): m._select()
        m._assemble(list(clusters),roots)
        if verbose: print('model: degree %d, pieces %d (triple orbits %d), variables %d, core %d, rows %d, clusters %d with %d pieces, %.0fs'%(D,len(m.rep),len({m.rep[q][0] for q in range(len(m.rep))}),m.n,len(m.core),len(m.b),len(m.cs),sum(len(c['pieces']) for c in m.cs),time.time()-t0),flush=True)
    def new(m,name): m.names.append(name); m.nv+=1; return m.nv-1
    # ---- pair functionals
    def _pairs(m):
        """P[k,s,a]: moments T_a in the coordinate of the state interval, assembled from the moments M[k,s,q,a] on the fine intervals"""
        m.P={}; m.X={}; m.M={}; Dm=m.Dm; xs=np.cos((np.arange(Dm+1)+.5)*np.pi/(Dm+1)); Vi=np.linalg.inv(CH.chebvander(xs,Dm))
        for k in sorted(set(m.orb.tolist())):
            idx=[(s,q) for s in range(m.ns[k]) for q in range(len(m.fine[k][s]))]
            for s,q in idx[:-1]: m.M[k,s,q,0]={m.new(('M',k,s,q,0)):1.}
            m.M[(k,)+idx[-1]+(0,)]=lc((1.,{None:1.}),*[(-1.,m.M[k,s,q,0]) for s,q in idx[:-1]])
            for s,q in idx:
                for a in range(1,Dm+1): m.M[k,s,q,a]={m.new(('M',k,s,q,a)):1.}
                for j in range(Dm+1): m.X[k,s,q,j]=m.new(('X',k,s,q,j))
            for s in range(m.ns[k]):
                F=m.fine[k][s]; l,u=m.st[k][s]
                if len(F)==1:
                    for a in range(Dm+1): m.P[k,s,a]=m.M[k,s,0,a]
                else:
                    R=[(Vi@CH.chebvander(((a+b)+(b-a)*xs-l-u)/(u-l),Dm)).T for a,b in F]
                    for a in range(Dm+1): m.P[k,s,a]=lc(*[(R[q][a,b],m.M[k,s,q,b]) for q in range(len(F)) for b in range(Dm+1) if abs(R[q][a,b])>1e-15])
    def poly(m,k,pol):
        """expectation of a polynomial in t of the pair orbit k (coefficients of t^i), as an affine form"""
        k=int(m.orb[k]); Dm=m.Dm; xs=np.cos((np.arange(Dm+1)+.5)*np.pi/(Dm+1)); Vi=np.linalg.inv(CH.chebvander(xs,Dm)); out=[]
        for s in range(m.ns[k]):
            for q,(l,u) in enumerate(m.fine[k][s]):
                co=Vi@(np.polynomial.polynomial.polyval((l+u)/2+(u-l)/2*xs,pol)*np.ones(Dm+1)); out+=[(co[a],m.M[k,s,q,a]) for a in range(Dm+1) if abs(co[a])>1e-15]
        return lc(*out)
    def mass(m,k,side,v):
        """probability that the pair orbit k is below (above) the cut point v"""
        k=int(m.orb[k]); out=[]
        for s in range(m.ns[k]):
            for q,(l,u) in enumerate(m.fine[k][s]):
                if (side=='lo' and u<=v+1e-9) or (side=='hi' and l>=v-1e-9): out.append((1.,m.M[k,s,q,0]))
        assert out,('no interval',k,side,v); return lc(*out)
    def pm(m,k,s,a): return m.P[int(m.orb[k]),s,a]
    # ---- triple functionals
    def _pieces(m):
        perm3={}
        for ax in itertools.permutations(range(3)):
            z=np.zeros(m.N3,int)
            for i,e in enumerate(m.E3): f=[0]*3; [f.__setitem__(ax[q],e[q]) for q in range(3)]; z[i]=m.i3[tuple(f)]
            perm3[ax]=z
        m.trip=list(itertools.combinations(range(n),3)); m.slots={T:tuple(int(SLOT[T[a],T[b]]) for a,b in AX) for T in m.trip}; canon={}; m.rep=[]; m.repid={}; m.can=[]; m.of={}
        def image(T,s,p):
            L=[p[v] for v in T]; U=tuple(sorted(L)); e=[tuple(sorted((L[a],L[b]))) for a,b in AX]; dst=[(U[a],U[b]) for a,b in AX]; ax=tuple(dst.index(x) for x in e); r=[0]*3
            for q in range(3): r[ax[q]]=s[q]
            return (U,tuple(r)),ax
        for T in m.trip:
            for s in itertools.product(*[range(m.ns[k]) for k in m.slots[T]]):
                best=min((image(T,s,p) for p in m.G),key=lambda a:a[0])
                if best[0] not in m.repid:
                    m.repid[best[0]]=len(m.rep); m.rep.append(best[0]); U,r=best[0]; z=np.arange(m.N3)
                    for p in m.G:
                        im,ax=image(U,r,p)
                        if im==best[0]: z=np.minimum(z,perm3[ax])
                    for _ in range(3): z=np.minimum(z,z[z])
                    m.can.append(z)
                q=m.repid[best[0]]; m.of[T,s]=(q,m.can[q][perm3[best[1]]])
        m.V={}      # free variables of representatives
        m.L3=Lin(); m.row3={}
        for q in range(len(m.rep)):
            for i in range(m.N3): m.L3.add(m.mu(q,int(m.can[q][i])))
    def fv(m,q,i):
        if (q,i) not in m.V: m.V[q,i]=m.new(('t',)+m.rep[q]+(m.E3[i],))
        return {m.V[q,i]:1.}
    def tm(m,T,s,i): q,z=m.of[T,tuple(s)]; return m.mu(q,int(z[i]))
    def mu(m,q,i):
        """affine representation of the moment i of the representative piece q"""
        if (q,i) in m.row3: return m.row3[q,i]
        T,s=m.rep[q]; e=m.E3[i]; nz=[a for a in range(3) if e[a]]; k=m.slots[T]
        if len(nz)>=2: r=m.fv(q,i)
        elif len(nz)==1:
            a=nz[0]; O=[b for b in range(3) if b!=a and m.ns[k[b]]>1]
            if not O: r=m.pm(k[a],s[a],e[a])
            elif any(s[b]<m.ns[k[b]]-1 for b in O): r=m.fv(q,i)
            else:
                t=[(1.,m.pm(k[a],s[a],e[a]))]
                for c in itertools.product(*[range(m.ns[k[b]]) for b in O]):
                    if all(x==m.ns[k[b]]-1 for x,b in zip(c,O)): continue
                    s2=list(s); [s2.__setitem__(b,x) for b,x in zip(O,c)]; t.append((-1.,m.tm(T,s2,i)))
                r=lc(*t)
        else:
            O=[b for b in range(3) if m.ns[k[b]]>1]
            if len(O)==0: r={None:1.}
            elif len(O)==1: r=m.pm(k[O[0]],s[O[0]],0)
            elif len(O)==2:
                a,b=O; la_,lb=m.ns[k[a]]-1,m.ns[k[b]]-1
                def at(x,y): s2=list(s); s2[a],s2[b]=x,y; return m.tm(T,s2,i)
                if s[a]<la_ and s[b]<lb: r=m.fv(q,i)
                elif s[a]<la_: r=lc((1.,m.pm(k[a],s[a],0)),*[(-1.,at(s[a],y)) for y in range(lb)])
                elif s[b]<lb: r=lc((1.,m.pm(k[b],s[b],0)),*[(-1.,at(x,s[b])) for x in range(la_)])
                else: r=lc((1.,{None:1.}),*[(-1.,m.pm(k[a],x,0)) for x in range(la_)],*[(-1.,m.pm(k[b],y,0)) for y in range(lb)],*[(1.,at(x,y)) for x in range(la_) for y in range(lb)])
            else: raise ValueError('three split pairs in one triple')
        m.row3[q,i]=r; return r
    def tpoly(m,k,s,v,ax): l,u=m.st[k][s]; O=(0,)*v; return {O:(l+u)/2,tuple(1 if q==ax else 0 for q in range(v)):(u-l)/2}
    # ---- blocks
    def _assemble(m,clusters,roots):
        D,d=m.D,m.d; rowsA=[]; rowsb=[]; m.blocks=[]; off=0; m.by=defaultdict(list); m.local=[]; m.f0=0.; obj=defaultdict(float)
        def push(M,c,sz,key,kind):
            nonlocal off
            rowsA.append(M); rowsb.append(c); b=dict(off=off,n=sz,kind=kind,tag=key[1] if key else None); m.blocks.append(b); off+=sz*(sz+1)//2
            if key is not None:
                if key not in m.by: m.local.append((key[0],key[1],None))
                m.by[key].append(b)
            return b
        # clusters first: their private variables must be known
        m.cs=[]; plan=[]
        for vs in clusters: plan.append(m._cluster(tuple(vs)))
        if roots: m._rootprep()
        L3,k3=m.L3.mat(m.nv); nv=m.nv
        # pair blocks and objective
        Dm=m.Dm; N1=2*Dm+2; xi=np.cos((np.arange(N1)+.5)*np.pi/N1); V1i=np.linalg.inv(CH.chebvander(xi,N1-1)).T; ph=CH.chebvander(xi,Dm)*np.r_[1,np.full(Dm,S2)]; tr,tc=np.tril_indices(Dm+1); cc=np.where(tr==tc,1.,S2)
        for k in sorted(set(m.orb.tolist())):
            mult=int((m.orb==k).sum())
            for s in range(m.ns[k]):
                for q,(l,u) in enumerate(m.fine[k][s]):
                    W=coord(np.sqrt(2-2*u),np.sqrt(2-2*l),l,u,Dm); Y=Lin(); parts=[m.M[k,s,q,a] for a in range(Dm+1)]+[{m.X[k,s,q,j]:1.} for j in range(Dm+1)]
                    for i in range(N1): Y.add(lc(*[(W[i,a],parts[a]) for a in range(N1)]))
                    Ym,Yk=Y.mat(nv)
                    for v,x in lc(*[(W[0,a],parts[a]) for a in range(N1)]).items(): obj[v]+=mult*x
                    for sg in (1.,-1.): H=np.einsum('pi,p,pj->ijp',ph,1+sg*xi,ph)[tr,tc]*cc[:,None]@V1i; push(sp.csr_matrix(H)@Ym,H@Yk,Dm+1,('pair',(k,s,q)),'pair')
            if any(int(m.orb[q])==k for q in m.extra):
                for v,x in m.poly(k,next(p for q,p in m.extra.items() if int(m.orb[q])==k)).items(): obj[v]+=mult*x
        for c in m.cons:      # sum of affine forms >= value
            r=lc(*[(float(w),m.mass(k,*a) if isinstance(a[0],str) else m.poly(k,a)) for w,k,a in c['terms']],(-float(c['ge']),{None:1.})); R=Lin(); R.add(r); M_,k_=R.mat(nv); c['off']=off; push(M_,k_,1,None,'cons')
        for q in range(1,m.L+1):     # two-point terms: the matrices P_q(t_ij) are positive semidefinite
            pq=np.polynomial.legendre.leg2poly([0]*q+[1]); E_={k:m.poly(k,pq) for k in set(m.orb.tolist())}; R=Lin()
            for i in range(n):
                for j in range(i+1): R.add({None:1.} if i==j else lc((S2,E_[int(m.orb[SLOT[i,j]])])))
            M_,k_=R.mat(nv); push(M_,k_,n,None,'zonal')
        # squares on the triple pieces
        for q,(T,s) in enumerate(m.rep):
            k=m.slots[T]; Mq,cq=L3[q*m.N3:(q+1)*m.N3],k3[q*m.N3:(q+1)*m.N3]; t=[m.tpoly(k[a],s[a],3,a) for a in range(3)]; one={m.O3:1.}; det=padd((1,one),(2,pmul(pmul(t[0],t[1]),t[2])),*[(-1,pmul(x,x)) for x in t])
            for R,sz in [genrows(D,3,d)]+[genrows(D,3,d-1,a) for a in range(3)]+[genrows(D,3,(D-3)//2,det)]: push(R@Mq,R@cq,sz,('trip',q),'trip')
        if roots: m._roots(push,L3,k3,nv)
        for c in plan: m._clusterblocks(c,push,nv)
        m.A=sp.vstack(rowsA,format='csr'); m.A.sum_duplicates(); m.A.eliminate_zeros(); m.A.sort_indices(); m.b=np.concatenate(rowsb); m.n=nv; m.c=np.zeros(nv)
        for v,x in obj.items():
            if v is None: m.f0+=x
            else: m.c[v]+=x
        m.nu=sum(b['n'] for b in m.blocks); m.groups={}
        for b in m.blocks: m.groups.setdefault(b['n'],[]).append(b['off'])
        m.groups={sz:np.array(o)[:,None]+np.arange(sz*(sz+1)//2) for sz,o in m.groups.items()}
        # core: everything outside exactly one local group
        cnt=np.zeros(nv,int); core=np.zeros(nv,bool)
        for kind,t,_ in m.local:
            bs=m.by[kind,t]; v=np.unique(m.A.indices[m.A.indptr[bs[0]['off']]:m.A.indptr[bs[-1]['off']+bs[-1]['n']*(bs[-1]['n']+1)//2]]); cnt[v]+=1
        for b in m.blocks:
            if b['kind'] in ('cons','zonal') or (b['kind']=='root' and m.thin is None): core[m.A.indices[m.A.indptr[b['off']]:m.A.indptr[b['off']+b['n']*(b['n']+1)//2]]]=True
        for c in m.cs: core[c['cv']]=True
        core|=cnt!=1; m.core=np.where(core)[0]; m.coreid=np.full(nv,-1); m.coreid[m.core]=np.arange(len(m.core))
    def typ(m,o):
        h=m.hi[o]; return 0 if h<=.03 else 1 if h<=.45 else 2
    def _select(m):
        """thin = dict(table=.npy with a weight for every labelled triple and exponent, frac=share of the occurring moments that is not shared)"""
        W=np.load(m.thin['table']); assert W.shape==(len(m.trip),m.N3); acc=np.zeros((len(m.rep),m.N3))
        for t,T in enumerate(m.trip):
            for s in itertools.product(*[range(m.ns[k]) for k in m.slots[T]]): q,z=m.of[T,s]; np.add.at(acc[q],z,W[t])
        occ=np.array([sum(v>0 for v in e)>=2 and max(e)+min(e)<=m.d for e in m.E3]); cand=[(acc[q,i],q,i) for q in range(len(m.rep)) for i in range(m.N3) if occ[i] and m.can[q][i]==i]; cand.sort(); k=int(m.thin['frac']*len(cand)); m.keep={(q,i) for _,q,i in cand[k:]}; tot=sum(c[0] for c in cand)
        print('selection: %d of %d moments shared, dropped weight %.2f%%'%(len(cand)-k,len(cand),100*sum(c[0] for c in cand[:k])/tot),flush=True)
    def matched(m,T,e):
        """is this triple moment shared between the rooted blocks, the triple and the clusters?  Moments of a single pair always are."""
        if m.thin is None or sum(v>0 for v in e)<2: return True
        if max(e)+min(e)>m.d: return False      # does not occur in the rooted blocks
        if m.keep is not None: q,z=m.of[T,(0,0,0)]; return (q,int(z[m.i3[tuple(e)]])) in m.keep
        k=m.slots[T]; return tuple(sorted(((m.typ(k[a]),e[a]) for a in range(3)),reverse=True)) not in m.drop
    def cap(m,o):
        """largest total degree (order plus degree in the product) of the rooted features of a pair; caps = [[upper bound of the box, degree],..] in increasing order"""
        for u,c in (m.caps or []):
            if m.hi[o]<=u+1e-9: return min(c,m.d)
        return m.d
    def _rootprep(m):
        D,d=m.D,m.d; x=np.cos((np.arange(D+1)+.5)*np.pi/(D+1)); XX=np.array(list(itertools.product(x,repeat=3))); vand=lambda X:np.prod([CH.chebvander(X[:,a],D)[:,[e[a] for e in m.E3]] for a in range(3)],0); A=vand(XX)*np.array([nrm(e) for e in m.E3]); piv=la.qr(A.T,pivoting=True,mode='economic')[2]; X=XX[np.sort(piv[:m.N3])]; Vi=np.linalg.inv(vand(X)); TX=[CH.chebvander(X[:,a],D) for a in range(3)]
        reps=sorted({min(p[r] for p in m.G) for r in range(n)}); Lp=Lin(); pidx={}
        for k in sorted(set(m.orb.tolist())):
            for s in range(m.ns[k]):
                for a in range(D+1): pidx[k,s,a]=Lp.add(m.P[k,s,a])
        m.rprep=[]; m.Lp=Lp; m.RV={}; xs=np.cos((np.arange(D+1)+.5)*np.pi/(D+1)); Ti=np.linalg.inv(CH.chebvander(xs,D)); Tx=CH.chebvander(xs,D); m.rootf={}
        for r in reps:
            for k in range(d+1):
                F=[('g',0,0)] if k==0 else []
                for j in range(n):
                    if j==r: continue
                    ns=m.ns[SLOT[r,j]]
                    top=m.cap(int(SLOT[r,j]))
                    if k>top: continue
                    for s in range(ns): F+=[(j,s,a) for a in range(0 if (k>0 or s<ns-1) else 1,top-k+1)]
                ix={f:i for i,f in enumerate(F)}; N=len(F); fs=np.ones(N)
                for i,(j,s,a) in enumerate(F):
                    if j!='g': l,u=m.st[SLOT[r,j]][s]; tt=(l+u)/2+(u-l)/2*xs; fs[i]=1/np.sqrt(np.mean(Tx[:,a]**2*np.maximum(1-tt*tt,0)**k))
                m.rootf[r,k]=(F,fs); ri=[];ci=[];da=[]; rp=[];cp=[];dp=[]; cst=np.zeros(N*(N+1)//2); sv=lambda i,j:(max(i,j)*(max(i,j)+1)//2+min(i,j))
                if k==0: cst[0]=1.
                for j in range(n):       # same neighbour
                    if j==r: continue
                    o=int(SLOT[r,j]); ko=int(m.orb[o])
                    for s,(l,u) in enumerate(m.st[o]):
                        tt=(l+u)/2+(u-l)/2*xs; al=[a for a in range(d-k+1) if (j,s,a) in ix]
                        for a in al:
                            if k==0: rp.append(sv(ix[j,s,a],0)); cp.append(pidx[ko,s,a]); dp.append(S2*fs[ix[j,s,a]])
                            for b in al:
                                if b>a: continue
                                co=Ti@(Tx[:,a]*Tx[:,b]*(1-tt*tt)**k); i1,i2=ix[j,s,a],ix[j,s,b]
                                for z in range(D+1):
                                    if abs(co[z])>1e-14: rp.append(sv(i1,i2)); cp.append(pidx[ko,s,z]); dp.append(co[z]*fs[i1]*fs[i2]*(1. if a==b else S2))
                for j,l in itertools.combinations([v for v in range(n) if v!=r],2):
                    T=tuple(sorted((r,j,l))); e=[(T[a],T[b]) for a,b in AX]; aj,al_,aw=(e.index(tuple(sorted(p))) for p in ((r,j),(r,l),(j,l))); kk=m.slots[T]
                    for s in itertools.product(*[range(m.ns[q]) for q in kk]):
                        t=[(m.st[kk[a]][s[a]][0]+m.st[kk[a]][s[a]][1])/2+(m.st[kk[a]][s[a]][1]-m.st[kk[a]][s[a]][0])/2*X[:,a] for a in range(3)]; u,v,w=t[aj],t[al_],t[aw]; A_=w-u*v; W_=(1-u*u)*(1-v*v); Q=[np.ones_like(u),A_]
                        for z in range(2,k+1): Q.append(2*A_*Q[-1]-W_*Q[-2])
                        fj=[a for a in range(d-k+1) if (j,s[aj],a) in ix]; fl=[b for b in range(d-k+1) if (l,s[al_],b) in ix]
                        if not fj or not fl: continue
                        q,z=m.of[T,s]
                        val=(TX[aj][:,fj][:,:,None]*TX[al_][:,fl][:,None,:]*Q[k][:,None,None]).reshape(m.N3,-1); C=(Vi@val).T
                        i1=np.array([ix[j,s[aj],a] for a in fj]); i2=np.array([ix[l,s[al_],b] for b in fl]); G1,G2=np.meshgrid(i1,i2,indexing='ij'); rr=np.maximum(G1,G2)*(np.maximum(G1,G2)+1)//2+np.minimum(G1,G2); sc=(S2*fs[G1]*fs[G2]).ravel(); nzr,nzc=np.nonzero(np.abs(C)>1e-13); ri.append(rr.ravel()[nzr]); ci.append(q*m.N3+z[nzc]); da.append(C[nzr,nzc]*sc[nzr])
                R3=sp.csr_matrix((np.concatenate(da),(np.concatenate(ri),np.concatenate(ci))),shape=(len(cst),len(m.rep)*m.N3)); Rp=sp.csr_matrix((dp,(rp,cp)),shape=(len(cst),len(Lp.k))); m.rprep.append((r,N,R3,Rp,cst))
                if m.thin is not None:      # private copies of the moments that are not shared
                    for c in np.unique(R3.indices):
                        q,i=divmod(int(c),m.N3)
                        if (r,c) not in m.RV and not m.matched(m.rep[q][0],m.E3[i]): m.RV[r,c]=m.new(('rt',r)+m.rep[q]+(m.E3[i],))
    def _roots(m,push,L3,k3,nv):
        Pm,Pk=m.Lp.mat(nv); by=defaultdict(list)
        for (r,c),v in m.RV.items(): by[r].append((c,v))
        for r,N,R3,Rp,cst in m.rprep:
            L_,k_=L3,k3
            if by[r]:
                c=np.array([a for a,_ in by[r]]); on=np.ones(L3.shape[0]); on[c]=0; L_=sp.diags(on)@L3+sp.csr_matrix((np.ones(len(c)),(c,[v for _,v in by[r]])),shape=L3.shape); k_=k3*on
            push(R3@L_+Rp@Pm,R3@k_+Rp@Pk+cst,N,('root',r) if m.thin is not None else None,'root')
        m.rprep=None
    # ---- four-point clusters
    def _cluster(m,vs):
        h=m.h; ED=list(itertools.combinations(range(4),2)); MM=mono(2*h,6); K={e:i for i,e in enumerate(MM)}; ks=[int(SLOT[vs[a],vs[b]]) for a,b in ED]; states=list(itertools.product(*[range(m.ns[k]) for k in ks])); base=[]
        for s in states: base.append(m.nv); m.nv+=len(MM); m.names+=[('c',vs,s,None)]*len(MM)
        rows=[]   # each: (dict (piece,monomial)->coef , core dict)
        polys=[]
        for q,s in enumerate(states):
            t=[m.tpoly(ks[a],s[a],6,a) for a in range(6)]; one={(0,)*6:1.}; Gm=[[one if a==b else t[ED.index((min(a,b),max(a,b)))] for b in range(4)] for a in range(4)]
            def det(M): return dict(M[0][0]) if len(M)==1 else padd(*[((-1)**c,pmul(M[0][c],det([r[:c]+r[c+1:] for r in M[1:]]))) for c in range(len(M))])
            D4=det(Gm); polys.append((t,[det([[Gm[a][b] for b in T] for a in T]) for T in itertools.combinations(range(4),3)]))
            for e in mono(2*h-4,6): p=pmul(D4,{e:1.}); z=1/np.sqrt(sum(x*x for x in p.values())); rows.append(({(q,K[f]):x*z for f,x in p.items()},{}))
        low=[i for i,e in enumerate(m.E3) if sum(e)<=2*h and (m.match=='all' or sum(v>0 for v in e)<2 or max(e)<=m.d)]      # 'core': only moments that also occur in the rooted blocks
        for T4 in itertools.combinations(range(4),3):
            T=tuple(vs[a] for a in T4); ax=[ED.index((T4[a],T4[b])) for a,b in AX]; lift={}
            low_=[i for i in low if m.matched(T,m.E3[i])]
            for i in low_: f=[0]*6; [f.__setitem__(ax[a],m.E3[i][a]) for a in range(3)]; lift[i]=K[tuple(f)]
            for sT in itertools.product(*[range(m.ns[ks[a]]) for a in ax]):
                pcs=[q for q,s in enumerate(states) if tuple(s[a] for a in ax)==sT]
                for i in low_: rows.append(({(q,lift[i]):1/np.sqrt(len(pcs)) for q in pcs},lc((-1/np.sqrt(len(pcs)),m.tm(T,sT,i)))))
        # independent rows (pivoted Cholesky of the Gram matrix of the private parts)
        W=len(MM); ri=[];ci=[];da=[]
        for r,(a,_) in enumerate(rows):
            for (q,j),x in a.items(): ri.append(r); ci.append(q*W+j); da.append(x)
        R=sp.csr_matrix((da,(ri,ci)),shape=(len(rows),W*len(states))); C=(R@R.T).toarray(); c_,piv,rank,info=la.lapack.dpstrf(C,lower=1,tol=1e-9); keep=np.sort(piv[:rank]-1); R=R[keep].tocsc(); cv=sorted({v for r in keep for v in rows[r][1] if v is not None}); pos={v:i for i,v in enumerate(cv)}; Rc=np.zeros((len(keep),len(cv))); rho=np.zeros(len(keep))
        for i,r in enumerate(keep):
            for v,x in rows[r][1].items():
                if v is None: rho[i]+=x
                else: Rc[i,pos[v]]+=x
        pcs=[]
        for q in range(len(states)): S=R[:,q*W:(q+1)*W].tocsr(); nz=np.where(np.diff(S.indptr)>0)[0]; pcs.append(dict(key=('clus',(vs,q)),vars=np.arange(base[q],base[q]+W),rows=nz,R=S[nz],Rt=S[nz].T.tocsr()))
        c=dict(verts=vs,states=states,me=len(keep),cv=np.array(cv,int),Rc=Rc,rho=rho,pieces=pcs,polys=polys,base=base); m.cs.append(c); return c
    def _clusterblocks(m,c,push,nv):
        h=m.h; W=len(mono(2*h,6))
        for q,s in enumerate(c['states']):
            t,mins=c['polys'][q]; S=sp.csr_matrix((np.ones(W),(np.arange(W),c['base'][q]+np.arange(W))),shape=(W,nv)); gens=[genrows(2*h,6,h,None,((2,0,0,0,0,2),) if h>=4 else ())]+[genrows(2*h,6,h-1,a) for a in range(6)]+[genrows(2*h,6,(2*h-3)//2,p) for p in mins]
            for hy in m.hyps:
                used={v for _,prs in hy['terms'] for e in prs for v in e}
                if used<=set(c['verts']):
                    P={}; vs=c['verts']; ED=list(itertools.combinations(range(4),2))
                    for co,prs in hy['terms']:
                        M={(0,)*6:float(co)}
                        for i,j in prs: M=pmul(M,t[ED.index(tuple(sorted((vs.index(i),vs.index(j)))))])
                        P=padd((1,P),(1,M))
                    dg=max(len(prs) for _,prs in hy['terms']); gens.append(genrows(2*h,6,(2*h-dg)//2,dict(P)))
            for R,sz in gens: push(R@S,np.zeros(R.shape[0]),sz,('clus',(c['verts'],q)),'clus')
    # ---- moments of a real configuration (averaged over the relabellings), for testing the model
    def real(m,Y):
        t=(Y@Y.T); x=np.zeros(m.n); w=np.zeros(m.n); D=m.D; state=lambda k,v:next(s for s,(l,u) in enumerate(m.st[k]) if v<=u+1e-15); T_={}
        for k in range(210): v=t[I[k],J[k]]; s=state(k,v); l,u=m.st[k][s]; T_[k]=(s,CH.chebvander(np.array([(2*v-l-u)/(u-l)]),2*max(D,m.h))[0],v)
        Dm=m.Dm
        for k in sorted(set(m.orb.tolist())):
            O=[q for q in range(210) if m.orb[q]==k]; F=[(s,q,l,u) for s in range(m.ns[k]) for q,(l,u) in enumerate(m.fine[k][s])]
            where={o:next(f for f in F if T_[o][2]<=f[3]+1e-15) for o in O}
            for s,q,l,u in F:
                W=coord(np.sqrt(2-2*u),np.sqrt(2-2*l),l,u,Dm); y=np.zeros(2*Dm+2); a,b=np.sqrt(2-2*u),np.sqrt(2-2*l)
                for o in O:
                    if where[o][:2]==(s,q): c=np.sqrt(2-2*T_[o][2]); y+=CH.chebvander(np.array([(2*c-a-b)/(b-a)]),2*Dm+1)[0]/c/len(O)
                z=np.linalg.solve(W,y)
                for j in range(Dm+1):
                    x[m.X[k,s,q,j]]=z[Dm+1+j]; r=m.M[k,s,q,j]
                    if None not in r and len(r)==1: x[next(iter(r))]=z[j]
        E=np.array(m.E3); acc=defaultdict(list)
        for (T,s),(q,z) in m.of.items():
            k=m.slots[T]; on=all(T_[k[a]][0]==s[a] for a in range(3)); mom=T_[k[0]][1][E[:,0]]*T_[k[1]][1][E[:,1]]*T_[k[2]][1][E[:,2]]*on
            for i in range(m.N3):
                if (q,int(z[i])) in m.V: v=m.V[q,int(z[i])]; x[v]+=mom[i]; w[v]+=1
        ok=w>0; x[ok]/=w[ok]
        for (r,c),v in getattr(m,'RV',{}).items(): x[v]=x[m.V[divmod(int(c),m.N3)]] if divmod(int(c),m.N3) in m.V else np.nan
        E6=np.array(mono(2*m.h,6))
        for c in m.cs:
            for q,s in enumerate(c['states']):
                a=np.zeros(len(E6))
                for p in m.G:
                    v=[p[i] for i in c['verts']]; kk=[int(SLOT[v[i],v[j]]) for i,j in itertools.combinations(range(4),2)]
                    if all(T_[k][0]==s[i] for i,k in enumerate(kk)): a+=np.prod([T_[k][1][E6[:,i]] for i,k in enumerate(kk)],0)/len(m.G)
                x[c['base'][q]:c['base'][q]+len(E6)]=a
        return x
